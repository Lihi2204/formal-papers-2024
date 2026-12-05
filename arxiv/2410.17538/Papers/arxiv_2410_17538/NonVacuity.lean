module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo
   Dai, "Primal-Dual Spectral Representation for Off-policy Evaluation", arXiv:2410.17538 (v1),
   https://arxiv.org/abs/2410.17538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17538.SampleComplexity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint Non-Vacuity Witness for SpectralDICE

Constructs a non-degenerate 4-state-action MDP (`S = Bool`, `A = Bool`, feature dimension `d = 4`,
discount $\gamma = 1/2$, non-uniform policies $\pi \ne \pi_b$, 4 distinct rewards, and a
2-element realizable candidate family $\mathcal{F} = \{\mathrm{rep}^\star, \mathrm{rep}_1\}$)
together with an explicit joint product probability space `Pm` for arbitrary positive sample sizes
`M₀, N > 0` and confidence `δ > 0`, verifying simultaneously that all standing assumptions and
the hypotheses of `spectralDICE_ols_sample_complexity_count` and
`spectralDICE_nce_sample_complexity_count` hold jointly under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_17538.spectralDICE_joint_nonvacuity`: joint consistency and non-vacuity
  witness for all standing MDP, spectral representation, regularity, Remark 1 bounded domain,
  candidate-kernel saddle realizability, and finite-sample PAC OPE theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2410_17538

private def nvSAIdx (sa : Bool × Bool) : Fin 4 :=
  if sa.1 then (if sa.2 then 3 else 2) else (if sa.2 then 1 else 0)

private def nvIdxSA (i : Fin 4) : Bool × Bool :=
  if i = 0 then (false, false)
  else if i = 1 then (false, true)
  else if i = 2 then (true, false)
  else (true, true)

private lemma nvSAIdx_nvIdxSA (i : Fin 4) : nvSAIdx (nvIdxSA i) = i := by
  fin_cases i <;> rfl

private lemma integral_count_eq_sum_nv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) : ∫ x, f x ∂Measure.count = ∑ x : α, f x := by
  rw [integral_fintype Integrable.of_finite]; simp [Measure.real]

private lemma integral_count_prod_eq_sum_nv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (f : α × β → ℝ) :
    ∫ p, f p ∂(Measure.count.prod Measure.count) = ∑ x : α, ∑ y : β, f (x, y) := by
  rw [integral_prod _ Integrable.of_finite]; simp_rw [integral_count_eq_sum_nv]

private lemma isProbDensity_count_nv {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : α → ℝ} (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    IsProbDensity Measure.count p :=
  ⟨Measurable.of_discrete, hnn, by rw [integral_count_eq_sum_nv, hsum]⟩

private noncomputable def nvP : Bool × Bool → Bool → ℝ :=
  fun sa s' ↦ if sa.2 then (if s' then 3 / 4 else 1 / 4) else (if s' then 1 / 4 else 3 / 4)

private noncomputable def nvPAlt : Bool × Bool → Bool → ℝ := fun _ _ ↦ 1 / 2

private noncomputable def nvR : Bool × Bool → ℝ :=
  fun sa ↦ if sa.1 then (if sa.2 then 1 else 1 / 2) else (if sa.2 then 1 / 4 else 0)

private noncomputable def nvMu0 : Bool → ℝ := fun _ ↦ 1 / 2

private noncomputable def nvPi : Bool → Bool → ℝ := fun _ a ↦ if a then 3 / 4 else 1 / 4

private noncomputable def nvPib : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2

private noncomputable def nvPhi : Bool × Bool → FeatureVec 4 :=
  fun sa ↦ EuclideanSpace.single (nvSAIdx sa) 1

private noncomputable def nvMuStar : Bool → FeatureVec 4 :=
  fun s' ↦ WithLp.toLp 2 (fun i ↦ 2 * nvP (nvIdxSA i) s')

private noncomputable def nvMuAlt : Bool → FeatureVec 4 :=
  fun _ ↦ WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 : ℝ))

private noncomputable def nvMuPiStar : Bool × Bool → FeatureVec 4 :=
  primalDualDualFeature nvPi nvPib nvMuStar

private noncomputable def nvMuPiAlt : Bool × Bool → FeatureVec 4 :=
  primalDualDualFeature nvPi nvPib nvMuAlt

private noncomputable def nvThetaR : FeatureVec 4 :=
  WithLp.toLp 2 (fun i ↦ nvR (nvIdxSA i))

private noncomputable def nvOmega0 : FeatureVec 4 :=
  WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 / 4 : ℝ))

private lemma nvHalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
private lemma nvHalf_lt : (1 / 2 : ℝ) < 1 := by norm_num

private lemma nvIsTrans_P : IsTransitionDensity Measure.count nvP :=
  ⟨Measurable.of_discrete, fun sa ↦ isProbDensity_count_nv
    (fun s' ↦ by rcases sa with ⟨_, _ | _⟩ <;> cases s' <;> norm_num [nvP])
    (by rcases sa with ⟨_, _ | _⟩ <;> norm_num [nvP])⟩

private lemma nvIsTrans_PAlt : IsTransitionDensity Measure.count nvPAlt :=
  ⟨Measurable.of_discrete, fun _ ↦ isProbDensity_count_nv (fun _ ↦ by norm_num [nvPAlt])
    (by norm_num [nvPAlt])⟩

private lemma nvIsBounded_R : IsBoundedReward nvR :=
  ⟨Measurable.of_discrete, fun ⟨s, a⟩ ↦ by cases s <;> cases a <;> norm_num [nvR]⟩

private lemma nvIsProb_Mu0 : IsProbDensity Measure.count nvMu0 :=
  isProbDensity_count_nv (fun _ ↦ by norm_num [nvMu0]) (by norm_num [nvMu0])

private lemma nvIsPol_Pi : IsPolicyDensity Measure.count nvPi :=
  ⟨Measurable.of_discrete, fun _ ↦ isProbDensity_count_nv
    (fun a ↦ by cases a <;> norm_num [nvPi]) (by norm_num [nvPi])⟩

private lemma nvIsPol_Pib : IsPolicyDensity Measure.count nvPib :=
  ⟨Measurable.of_discrete, fun _ ↦ isProbDensity_count_nv (fun _ ↦ by norm_num [nvPib])
    (by norm_num [nvPib])⟩

private lemma nvP_col_sum (s' : Bool) : ∑ x : Bool × Bool, nvP x s' = 2 := by
  cases s' <;> simp [Fintype.sum_prod_type, nvP] <;> norm_num

private lemma nvPAlt_col_sum (s' : Bool) : ∑ x : Bool × Bool, nvPAlt x s' = 2 := by
  simp [nvPAlt]; norm_num

private lemma nvStateStep_pib {P : Bool × Bool → Bool → ℝ}
    (hP_nn : ∀ sa s', 0 ≤ P sa s') (hsum : ∀ s', ∑ x : Bool × Bool, P x s' = 2) :
    ∀ t s, stateStepDensityENNReal Measure.count Measure.count P nvMu0 nvPib t s =
      ENNReal.ofReal (1 / 2)
  | 0, s => by simp [stateStepDensityENNReal_zero, nvMu0]
  | t + 1, s' => by
      have ih := nvStateStep_pib hP_nn hsum t
      have hnn : ∀ sa : Bool × Bool, 0 ≤ (1 / 2 : ℝ) * (nvPib sa.1 sa.2 * P sa s') := fun sa ↦
        mul_nonneg nvHalf_nn (mul_nonneg (by norm_num [nvPib]) (hP_nn sa s'))
      have hcongr : (fun sa : Bool × Bool ↦ stateStepDensityENNReal Measure.count Measure.count
          P nvMu0 nvPib t sa.1 * ENNReal.ofReal (nvPib sa.1 sa.2 * P sa s')) =
          fun sa : Bool × Bool ↦ ENNReal.ofReal ((1 / 2 : ℝ) * (nvPib sa.1 sa.2 * P sa s')) :=
        funext fun sa ↦ by rw [ih sa.1, ← ENNReal.ofReal_mul nvHalf_nn]
      rw [stateStepDensityENNReal_succ, hcongr,
        ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hnn),
        integral_count_prod_eq_sum_nv]
      have hsum2 : ∑ x : Bool, ∑ y : Bool, (1 / 2 : ℝ) * (nvPib x y * P (x, y) s') =
          (1 / 4) * ∑ z : Bool × Bool, P z s' := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp only [nvPib]; ring
      rw [hsum2, hsum s']; norm_num

private lemma nvStateOccupancy_pib {P : Bool × Bool → Bool → ℝ}
    (hP_nn : ∀ sa s', 0 ≤ P sa s') (hsum : ∀ s', ∑ x : Bool × Bool, P x s' = 2) (s : Bool) :
    stateOccupancy Measure.count Measure.count P nvMu0 (1 / 2) nvPib s = 1 / 2 := by
  have hstep := nvStateStep_pib hP_nn hsum
  have hsum_g : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) * ((1 - 1 / 2) * (1 / 2) ^ t)) :=
    ((summable_geometric_of_lt_one nvHalf_nn nvHalf_lt).mul_left _).mul_left _
  have htsum : ∑' t : ℕ, (1 / 2 : ℝ) * ((1 - 1 / 2) * (1 / 2) ^ t) = 1 / 2 := by
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one nvHalf_nn nvHalf_lt]; norm_num
  rw [stateOccupancy_def, stateOccupancyENNReal_def]
  dsimp only
  have hcongr : (fun t : ℕ ↦ ENNReal.ofReal ((1 - 1 / 2) * (1 / 2) ^ t) *
      stateStepDensityENNReal Measure.count Measure.count P nvMu0 nvPib t s) =
      fun t : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ((1 - 1 / 2) * (1 / 2) ^ t)) := funext fun t ↦ by
    rw [hstep t s, ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_g, htsum,
    ENNReal.toReal_ofReal nvHalf_nn]

private lemma nvSAOccupancy_pib {P : Bool × Bool → Bool → ℝ}
    (hP_nn : ∀ sa s', 0 ≤ P sa s') (hsum : ∀ s', ∑ x : Bool × Bool, P x s' = 2)
    (sa : Bool × Bool) :
    saOccupancy Measure.count Measure.count P nvMu0 (1 / 2) nvPib sa = 1 / 4 := by
  rw [saOccupancy_apply, nvStateOccupancy_pib hP_nn hsum sa.1, nvPib]; norm_num

private lemma nvSAOccupancy_pib_P (sa : Bool × Bool) :
    saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib sa = 1 / 4 :=
  nvSAOccupancy_pib (fun s s' ↦ (nvIsTrans_P.2 s).nonneg s') nvP_col_sum sa

private lemma nvSAOccupancy_pib_PAlt (sa : Bool × Bool) :
    saOccupancy Measure.count Measure.count nvPAlt nvMu0 (1 / 2) nvPib sa = 1 / 4 :=
  nvSAOccupancy_pib (fun s s' ↦ (nvIsTrans_PAlt.2 s).nonneg s') nvPAlt_col_sum sa

private lemma nvStateStep_pi_P :
    ∀ t s, stateStepDensityENNReal Measure.count Measure.count nvP nvMu0 nvPi t s =
      ENNReal.ofReal (if t = 0 then 1 / 2 else if s then 5 / 8 else 3 / 8)
  | 0, s => by simp [stateStepDensityENNReal_zero, nvMu0]
  | t + 1, s' => by
      have ih := nvStateStep_pi_P t
      have hnn : ∀ sa : Bool × Bool, 0 ≤ (if t = 0 then (1 / 2 : ℝ) else if sa.1 then 5 / 8 else
          3 / 8) * (nvPi sa.1 sa.2 * nvP sa s') := fun sa ↦
        mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg ((nvIsPol_Pi.2 sa.1).nonneg sa.2)
          ((nvIsTrans_P.2 sa).nonneg s'))
      have hcongr : (fun sa : Bool × Bool ↦ stateStepDensityENNReal Measure.count Measure.count
          nvP nvMu0 nvPi t sa.1 * ENNReal.ofReal (nvPi sa.1 sa.2 * nvP sa s')) =
          fun sa : Bool × Bool ↦ ENNReal.ofReal ((if t = 0 then (1 / 2 : ℝ) else if sa.1 then
            5 / 8 else 3 / 8) * (nvPi sa.1 sa.2 * nvP sa s')) :=
        funext fun sa ↦ by rw [ih sa.1, ← ENNReal.ofReal_mul (by split_ifs <;> norm_num)]
      rw [stateStepDensityENNReal_succ, hcongr,
        ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hnn),
        integral_count_prod_eq_sum_nv]
      simp only [Fintype.sum_bool, Nat.succ_ne_zero, ↓reduceIte]
      congr 1
      by_cases ht : t = 0 <;> cases s' <;> simp [ht, nvPi, nvP] <;> norm_num

private lemma nvStateOccupancy_pi_P (s : Bool) :
    stateOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPi s =
      if s then 9 / 16 else 7 / 16 := by
  have hsum_g : Summable (fun t : ℕ ↦ (1 / 4 * (if s then (5 / 8 : ℝ) else 3 / 8)) *
      (1 / 2 : ℝ) ^ t) := (summable_geometric_of_lt_one nvHalf_nn nvHalf_lt).mul_left _
  have hsum_tail : Summable (fun t : ℕ ↦ (1 - 1 / 2 : ℝ) * (1 / 2) ^ (t + 1) *
      (if s then 5 / 8 else 3 / 8)) := hsum_g.congr fun t ↦ by ring
  have hsum_f : Summable (fun t : ℕ ↦ (1 - 1 / 2 : ℝ) * (1 / 2) ^ t *
      (if t = 0 then 1 / 2 else if s then 5 / 8 else 3 / 8)) :=
    (summable_nat_add_iff 1).mp (hsum_tail.congr fun t ↦ by simp)
  have htsum_tail : ∑' t : ℕ, (1 - 1 / 2 : ℝ) * (1 / 2) ^ (t + 1) *
      (if s then 5 / 8 else 3 / 8) = (1 / 2) * (if s then 5 / 8 else 3 / 8) := by
    have hcongr : (fun t : ℕ ↦ (1 - 1 / 2 : ℝ) * (1 / 2) ^ (t + 1) *
          (if s then 5 / 8 else 3 / 8)) =
        fun t : ℕ ↦ (1 / 4 * (if s then 5 / 8 else 3 / 8)) * (1 / 2) ^ t := funext fun t ↦ by ring
    rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one nvHalf_nn nvHalf_lt]; ring
  have htsum : ∑' t : ℕ, (1 - 1 / 2 : ℝ) * (1 / 2) ^ t *
      (if t = 0 then 1 / 2 else if s then 5 / 8 else 3 / 8) = if s then 9 / 16 else 7 / 16 := by
    rw [hsum_f.tsum_eq_zero_add]
    have htail : (∑' t : ℕ, (1 - 1 / 2 : ℝ) * (1 / 2) ^ (t + 1) *
        (if t + 1 = 0 then 1 / 2 else if s then 5 / 8 else 3 / 8)) =
        (1 / 2) * (if s then 5 / 8 else 3 / 8) := by
      simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using htsum_tail
    rw [htail]; cases s <;> norm_num
  have hcongr : (fun t : ℕ ↦ ENNReal.ofReal ((1 - 1 / 2) * (1 / 2) ^ t) *
      stateStepDensityENNReal Measure.count Measure.count nvP nvMu0 nvPi t s) =
      fun t : ℕ ↦ ENNReal.ofReal ((1 - 1 / 2 : ℝ) * (1 / 2) ^ t *
        (if t = 0 then 1 / 2 else if s then 5 / 8 else 3 / 8)) := funext fun t ↦ by
    rw [nvStateStep_pi_P t s, ← ENNReal.ofReal_mul (by positivity)]
  rw [stateOccupancy_def, stateOccupancyENNReal_def]
  dsimp only
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_f, htsum,
    ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]

private lemma nvSAOccupancy_pi_P (sa : Bool × Bool) :
    saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPi sa =
      (if sa.1 then 9 / 16 else 7 / 16) * (if sa.2 then 3 / 4 else 1 / 4) := by
  rw [saOccupancy_apply, nvStateOccupancy_pi_P sa.1, nvPi]

private lemma nvStateStep_pi_PAlt :
    ∀ t s, stateStepDensityENNReal Measure.count Measure.count nvPAlt nvMu0 nvPi t s =
      ENNReal.ofReal (1 / 2)
  | 0, s => by simp [stateStepDensityENNReal_zero, nvMu0]
  | t + 1, s' => by
      have ih := nvStateStep_pi_PAlt t
      have hnn : ∀ sa : Bool × Bool, 0 ≤ (1 / 2 : ℝ) * (nvPi sa.1 sa.2 * nvPAlt sa s') :=
        fun sa ↦ mul_nonneg nvHalf_nn (mul_nonneg ((nvIsPol_Pi.2 sa.1).nonneg sa.2)
          ((nvIsTrans_PAlt.2 sa).nonneg s'))
      have hcongr : (fun sa : Bool × Bool ↦ stateStepDensityENNReal Measure.count Measure.count
          nvPAlt nvMu0 nvPi t sa.1 * ENNReal.ofReal (nvPi sa.1 sa.2 * nvPAlt sa s')) =
          fun sa : Bool × Bool ↦ ENNReal.ofReal ((1 / 2 : ℝ) * (nvPi sa.1 sa.2 * nvPAlt sa s')) :=
        funext fun sa ↦ by rw [ih sa.1, ← ENNReal.ofReal_mul nvHalf_nn]
      rw [stateStepDensityENNReal_succ, hcongr,
        ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hnn),
        integral_count_prod_eq_sum_nv]
      congr 1; simp [nvPi, nvPAlt]; norm_num

private lemma nvSAOccupancy_pi_PAlt (sa : Bool × Bool) :
    saOccupancy Measure.count Measure.count nvPAlt nvMu0 (1 / 2) nvPi sa =
      (1 / 2) * (if sa.2 then 3 / 4 else 1 / 4) := by
  have hsum_g : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) * ((1 - 1 / 2) * (1 / 2) ^ t)) :=
    ((summable_geometric_of_lt_one nvHalf_nn nvHalf_lt).mul_left _).mul_left _
  have htsum : ∑' t : ℕ, (1 / 2 : ℝ) * ((1 - 1 / 2) * (1 / 2) ^ t) = 1 / 2 := by
    rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one nvHalf_nn nvHalf_lt]; norm_num
  have hcongr : (fun t : ℕ ↦ ENNReal.ofReal ((1 - 1 / 2) * (1 / 2) ^ t) *
      stateStepDensityENNReal Measure.count Measure.count nvPAlt nvMu0 nvPi t sa.1) =
      fun t : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ((1 - 1 / 2) * (1 / 2) ^ t)) := funext fun t ↦ by
    rw [nvStateStep_pi_PAlt t sa.1, ← ENNReal.ofReal_mul (by positivity)]; ring_nf
  rw [saOccupancy_apply, stateOccupancy_def, stateOccupancyENNReal_def]
  dsimp only
  rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_g, htsum,
    ENNReal.toReal_ofReal nvHalf_nn, nvPi]

private lemma nvInner_phi (sa : Bool × Bool) (v : FeatureVec 4) :
    ⟪nvPhi sa, v⟫_ℝ = v.ofLp (nvSAIdx sa) := by
  simpa [nvPhi] using EuclideanSpace.inner_single_left (nvSAIdx sa) (1 : ℝ) v

private lemma nvNorm_phi (sa : Bool × Bool) : ‖nvPhi sa‖ = 1 := by
  simp [nvPhi]

private lemma nvNaive_P :
    IsNaiveSpectralRep nvP (stateOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib)
      nvPhi nvMuStar := by
  refine ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa s' ↦ ?_⟩
  rw [inner_smul_right, nvInner_phi sa (nvMuStar s'), nvStateOccupancy_pib
    (fun a b ↦ (nvIsTrans_P.2 a).nonneg b) nvP_col_sum s']
  dsimp [nvMuStar, nvIdxSA, nvSAIdx]
  rcases sa with ⟨_ | _, _ | _⟩ <;> simp

private lemma nvNaive_PAlt :
    IsNaiveSpectralRep nvPAlt
      (stateOccupancy Measure.count Measure.count nvPAlt nvMu0 (1 / 2) nvPib) nvPhi nvMuAlt := by
  refine ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa s' ↦ ?_⟩
  rw [inner_smul_right, nvInner_phi sa (nvMuAlt s'), nvStateOccupancy_pib
    (fun a b ↦ (nvIsTrans_PAlt.2 a).nonneg b) nvPAlt_col_sum s']
  dsimp [nvMuAlt, nvPAlt]; norm_num

private lemma nvPD_P :
    IsPrimalDualSpectralRep nvP nvPi nvPib
      (stateOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib) nvPhi nvMuPiStar :=
  isPrimalDualSpectralRep_of_isNaiveSpectralRep nvNaive_P nvIsPol_Pi.1 nvIsPol_Pib.1
    fun _ _ h ↦ by simp [nvPib] at h

private lemma nvPD_PAlt :
    IsPrimalDualSpectralRep nvPAlt nvPi nvPib
      (stateOccupancy Measure.count Measure.count nvPAlt nvMu0 (1 / 2) nvPib) nvPhi nvMuPiAlt :=
  isPrimalDualSpectralRep_of_isNaiveSpectralRep nvNaive_PAlt nvIsPol_Pi.1 nvIsPol_Pib.1
    fun _ _ h ↦ by simp [nvPib] at h

private lemma nvInit_P (s : Bool) :
    nvMu0 s = stateOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib s *
      ⟪nvMuStar s, nvOmega0⟫_ℝ := by
  rw [nvStateOccupancy_pib (fun a b ↦ (nvIsTrans_P.2 a).nonneg b) nvP_col_sum s, nvMu0]
  have hsum : ⟪nvMuStar s, nvOmega0⟫_ℝ = 1 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_four, nvOmega0,
      nvMuStar, nvIdxSA]
    cases s <;> simp [nvP] <;> norm_num
  rw [hsum, mul_one]

private lemma nvInit_PAlt (s : Bool) :
    nvMu0 s = stateOccupancy Measure.count Measure.count nvPAlt nvMu0 (1 / 2) nvPib s *
      ⟪nvMuAlt s, nvOmega0⟫_ℝ := by
  rw [nvStateOccupancy_pib (fun a b ↦ (nvIsTrans_PAlt.2 a).nonneg b) nvPAlt_col_sum s, nvMu0]
  have hsum : ⟪nvMuAlt s, nvOmega0⟫_ℝ = 1 := by
    simp [PiLp.inner_apply, nvOmega0, nvMuAlt]
  rw [hsum, mul_one]

private lemma nvNorm_thetaQStar_le {P : Bool × Bool → Bool → ℝ}
    {μPi : Bool × Bool → FeatureVec 4} {q : Bool → ℝ}
    (hP : IsTransitionDensity Measure.count P)
    (hrep : IsPrimalDualSpectralRep P nvPi nvPib q nvPhi μPi)
    (hr : HasLowRankReward nvR nvPhi nvThetaR)
    (hmu : Integrable (fun sa ↦ (q sa.1 * nvPib sa.1 sa.2) • μPi sa)
      (Measure.count.prod Measure.count)) :
    ‖thetaQStar Measure.count Measure.count P nvR (1 / 2) nvPi nvPib q μPi nvThetaR‖ ≤ 4 := by
  let θ := thetaQStar Measure.count Measure.count P nvR (1 / 2) nvPi nvPib q μPi nvThetaR
  have hcoord (sa : Bool × Bool) : 0 ≤ θ.ofLp (nvSAIdx sa) ∧ θ.ofLp (nvSAIdx sa) ≤ 2 := by
    rw [← nvInner_phi sa θ, ← qValue_eq_inner_thetaQStar hP nvIsBounded_R nvHalf_nn nvHalf_lt
      nvIsPol_Pi hrep hr hmu sa]
    have hb := qValue_mem_Icc (νS := Measure.count) (νA := Measure.count) hP nvIsBounded_R
      nvHalf_nn nvHalf_lt nvIsPol_Pi sa
    exact ⟨hb.1, hb.2.trans (by norm_num)⟩
  have hsq : ‖θ‖ ^ 2 ≤ 4 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : ∀ i : Fin 4, ‖θ.ofLp i‖ ^ 2 ≤ 4 := fun i ↦ by
      have hi := hcoord (nvIdxSA i)
      rw [nvSAIdx_nvIdxSA] at hi
      rw [Real.norm_eq_abs, abs_of_nonneg hi.1]
      nlinarith [hi.1, hi.2]
    calc ∑ i : Fin 4, ‖θ.ofLp i‖ ^ 2 ≤ ∑ _i : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = 4 ^ 2 := by simp; norm_num
  exact le_of_sq_le_sq hsq (by norm_num)

private lemma nvThetaQStar_mem_domain {P : Bool × Bool → Bool → ℝ}
    {μPi : Bool × Bool → FeatureVec 4} {q : Bool → ℝ}
    (hP : IsTransitionDensity Measure.count P)
    (hrep : IsPrimalDualSpectralRep P nvPi nvPib q nvPhi μPi)
    (hr : HasLowRankReward nvR nvPhi nvThetaR)
    (hmu : Integrable (fun sa ↦ (q sa.1 * nvPib sa.1 sa.2) • μPi sa)
      (Measure.count.prod Measure.count)) :
    thetaQStar Measure.count Measure.count P nvR (1 / 2) nvPi nvPib q μPi nvThetaR ∈
      dicePrimalDomain nvPhi (1 / 2) ∩ Metric.closedBall 0 4 := by
  rw [Set.mem_inter_iff, mem_dicePrimalDomain_iff]
  refine ⟨fun sa ↦ ?_, mem_closedBall_zero_iff.mpr (nvNorm_thetaQStar_le hP hrep hr hmu)⟩
  rw [← qValue_eq_inner_thetaQStar hP nvIsBounded_R nvHalf_nn nvHalf_lt nvIsPol_Pi hrep hr hmu sa]
  exact qValue_mem_Icc hP nvIsBounded_R nvHalf_nn nvHalf_lt nvIsPol_Pi sa

private lemma nvNorm_omegaDStar_le {P : Bool × Bool → Bool → ℝ}
    (hP : IsTransitionDensity Measure.count P) :
    ‖omegaDStar Measure.count Measure.count P nvMu0 (1 / 2) nvPi nvPhi nvOmega0‖ ≤ 2 := by
  have hω0 : ‖nvOmega0‖ ≤ 1 / 2 := by
    have hsq : ‖nvOmega0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [nvOmega0]; norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hd := isProbDensity_saOccupancy (νS := Measure.count) (νA := Measure.count)
    hP nvIsProb_Mu0 nvHalf_nn nvHalf_lt nvIsPol_Pi
  have hint : ‖∫ sa, saOccupancy Measure.count Measure.count P nvMu0 (1 / 2) nvPi sa •
      nvPhi sa ∂(Measure.count.prod Measure.count)‖ ≤ 1 := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hd.nonneg _), nvNorm_phi, mul_one]
    exact hd.integral_eq_one
  rw [omegaDStar_def]
  have hadd := norm_add_le ((1 - 1 / 2 : ℝ) • nvOmega0)
    ((1 / 2 : ℝ) • ∫ sa, saOccupancy Measure.count Measure.count P nvMu0 (1 / 2) nvPi sa •
      nvPhi sa ∂(Measure.count.prod Measure.count))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
    Real.norm_of_nonneg (by norm_num)] at hadd
  linarith [hω0, hint]

private lemma nvOmegaDStar_mem_domain_P :
    omegaDStar Measure.count Measure.count nvP nvMu0 (1 / 2) nvPi nvPhi nvOmega0 ∈
      diceDualDomain nvMuPiStar 2 ∩ Metric.closedBall 0 2 := by
  rw [Set.mem_inter_iff, mem_diceDualDomain_iff]
  refine ⟨fun sa ↦ ?_, mem_closedBall_zero_iff.mpr (nvNorm_omegaDStar_le nvIsTrans_P)⟩
  have hcompat : ∀ s a, nvPi s a • nvMuStar s = nvPib s a • nvMuPiStar (s, a) :=
    primalDualDualFeature_compat nvMuStar fun _ _ h ↦ by simp [nvPib] at h
  have heq := saOccupancy_eq_inner_omegaDStar nvIsTrans_P nvIsProb_Mu0 nvHalf_nn nvHalf_lt
    nvIsPol_Pi nvPD_P nvInit_P hcompat Integrable.of_finite sa
  rw [nvStateOccupancy_pib (fun a b ↦ (nvIsTrans_P.2 a).nonneg b) nvP_col_sum sa.1,
    nvPib, nvSAOccupancy_pi_P] at heq
  rcases sa with ⟨_ | _, _ | _⟩ <;> simp only at heq <;> norm_num at heq <;>
    constructor <;> linarith

private lemma nvOmegaDStar_mem_domain_PAlt :
    omegaDStar Measure.count Measure.count nvPAlt nvMu0 (1 / 2) nvPi nvPhi nvOmega0 ∈
      diceDualDomain nvMuPiAlt 2 ∩ Metric.closedBall 0 2 := by
  rw [Set.mem_inter_iff, mem_diceDualDomain_iff]
  refine ⟨fun sa ↦ ?_, mem_closedBall_zero_iff.mpr (nvNorm_omegaDStar_le nvIsTrans_PAlt)⟩
  have hcompat : ∀ s a, nvPi s a • nvMuAlt s = nvPib s a • nvMuPiAlt (s, a) :=
    primalDualDualFeature_compat nvMuAlt fun _ _ h ↦ by simp [nvPib] at h
  have heq := saOccupancy_eq_inner_omegaDStar nvIsTrans_PAlt nvIsProb_Mu0 nvHalf_nn nvHalf_lt
    nvIsPol_Pi nvPD_PAlt nvInit_PAlt hcompat Integrable.of_finite sa
  rw [nvStateOccupancy_pib (fun a b ↦ (nvIsTrans_PAlt.2 a).nonneg b) nvPAlt_col_sum sa.1,
    nvPib, nvSAOccupancy_pi_PAlt] at heq
  rcases sa with ⟨_ | _, _ | _⟩ <;> simp only at heq <;> norm_num at heq <;>
    constructor <;> linarith

private lemma nvCand_eq_P (sa sa' : Bool × Bool) :
    candidateSATransition (saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib)
      (nvPhi, nvMuPiStar) sa sa' = saTransitionDensity nvP nvPi sa sa' := by
  have heq := nvPD_P.2.2 sa sa'
  rw [nvStateOccupancy_pib (fun a b ↦ (nvIsTrans_P.2 a).nonneg b) nvP_col_sum sa'.1,
    inner_smul_right, nvPib] at heq
  rw [candidateSATransition_apply]; dsimp only; rw [nvSAOccupancy_pib_P sa', heq]; ring

private lemma nvCand_eq_PAlt (sa sa' : Bool × Bool) :
    candidateSATransition (saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib)
      (nvPhi, nvMuPiAlt) sa sa' = saTransitionDensity nvPAlt nvPi sa sa' := by
  have heq := nvPD_PAlt.2.2 sa sa'
  rw [nvStateOccupancy_pib (fun a b ↦ (nvIsTrans_PAlt.2 a).nonneg b) nvPAlt_col_sum sa'.1,
    inner_smul_right, nvPib] at heq
  rw [candidateSATransition_apply]; dsimp only; rw [nvSAOccupancy_pib_P sa', heq]; ring

private lemma nvSaddle_star :
    IsCandidateSaddle Measure.count Measure.count
      (candidateSATransition (saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib)
        (nvPhi, nvMuPiStar)) nvR nvMu0 (1 / 2) nvPi
      (saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib) nvPhi nvMuPiStar
      (dicePrimalDomain nvPhi (1 / 2) ∩ Metric.closedBall 0 4)
      (diceDualDomain nvMuPiStar 2 ∩ Metric.closedBall 0 2) := by
  rw [show candidateSATransition (saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib)
      (nvPhi, nvMuPiStar) = saTransitionDensity nvP nvPi from
    funext fun sa ↦ funext (nvCand_eq_P sa)]
  have hr : HasLowRankReward nvR nvPhi nvThetaR := fun sa ↦ by
    rw [nvInner_phi]; dsimp [nvThetaR, nvIdxSA, nvSAIdx]
    rcases sa with ⟨_ | _, _ | _⟩ <;> simp [nvR]
  exact isCandidateSaddle_true_kernel (Bφ := 1) nvIsTrans_P nvIsBounded_R nvIsProb_Mu0 nvHalf_nn
    nvHalf_lt nvIsPol_Pi nvPD_P hr nvInit_P
    (primalDualDualFeature_compat nvMuStar fun _ _ h ↦ by simp [nvPib] at h)
    (fun sa ↦ (nvNorm_phi sa).le) Integrable.of_finite
    (nvThetaQStar_mem_domain nvIsTrans_P nvPD_P hr Integrable.of_finite)
    nvOmegaDStar_mem_domain_P

private lemma nvSaddle_alt :
    IsCandidateSaddle Measure.count Measure.count
      (candidateSATransition (saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib)
        (nvPhi, nvMuPiAlt)) nvR nvMu0 (1 / 2) nvPi
      (saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib) nvPhi nvMuPiAlt
      (dicePrimalDomain nvPhi (1 / 2) ∩ Metric.closedBall 0 4)
      (diceDualDomain nvMuPiAlt 2 ∩ Metric.closedBall 0 2) := by
  have heq_dPib : saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib =
      saOccupancy Measure.count Measure.count nvPAlt nvMu0 (1 / 2) nvPib :=
    funext fun sa ↦ (nvSAOccupancy_pib_P sa).trans (nvSAOccupancy_pib_PAlt sa).symm
  rw [show candidateSATransition (saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib)
      (nvPhi, nvMuPiAlt) = saTransitionDensity nvPAlt nvPi from
    funext fun sa ↦ funext (nvCand_eq_PAlt sa), heq_dPib]
  have hr : HasLowRankReward nvR nvPhi nvThetaR := fun sa ↦ by
    rw [nvInner_phi]; dsimp [nvThetaR, nvIdxSA, nvSAIdx]
    rcases sa with ⟨_ | _, _ | _⟩ <;> simp [nvR]
  exact isCandidateSaddle_true_kernel (Bφ := 1) nvIsTrans_PAlt nvIsBounded_R nvIsProb_Mu0 nvHalf_nn
    nvHalf_lt nvIsPol_Pi nvPD_PAlt hr nvInit_PAlt
    (primalDualDualFeature_compat nvMuAlt fun _ _ h ↦ by simp [nvPib] at h)
    (fun sa ↦ (nvNorm_phi sa).le) Integrable.of_finite
    (nvThetaQStar_mem_domain nvIsTrans_PAlt nvPD_PAlt hr Integrable.of_finite)
    nvOmegaDStar_mem_domain_PAlt

private lemma iIndepFun_precomp_measurePreserving {Ω Ω' ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {m : Ω → Ω'}
    (hm : MeasurePreserving m P P') {β : ι → Type*} [(i : ι) → MeasurableSpace (β i)]
    {f : (i : ι) → Ω' → β i} (hf_m : ∀ i, Measurable (f i)) (hf : iIndepFun f P') :
    iIndepFun (fun i ω ↦ f i (m ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢
  intro S sets hsets
  have hpre : ∀ i ∈ S, MeasurableSet (f i ⁻¹' sets i) := fun i hi ↦ (hf_m i) (hsets i hi)
  have h1 : (⋂ i ∈ S, (fun ω ↦ f i (m ω)) ⁻¹' sets i) = m ⁻¹' (⋂ i ∈ S, f i ⁻¹' sets i) := by
    ext ω; simp
  have hmeas_inter : NullMeasurableSet (⋂ i ∈ S, f i ⁻¹' sets i) P' :=
    (MeasurableSet.biInter S.countable_toSet hpre).nullMeasurableSet
  rw [h1, hm.measure_preimage hmeas_inter, hf S hsets]
  exact Finset.prod_congr rfl fun i hi ↦ by
    have hpre_i : (fun ω ↦ f i (m ω)) ⁻¹' sets i = m ⁻¹' (f i ⁻¹' sets i) := rfl
    rw [hpre_i, hm.measure_preimage (hpre i hi).nullMeasurableSet]

/-- **Joint Non-Vacuity Witness**: for all positive sample sizes `M₀, N > 0` and confidence
`δ > 0`, constructs an explicit non-degenerate 4-state-action MDP (`S = Bool`, `A = Bool`,
`d = 4`, `γ = 1/2`, `π ≠ π_b`, 4 distinct rewards), a 2-element realizable candidate family `F`,
Remark 1 closed-ball domains `(Θ, Ω)` with saddle realizability across all candidates, and a
joint probability space `Pm` carrying i.i.d. initial, transition, OLS, and NCE samples together with
explicit ERM/MLE estimators satisfying all hypotheses and conclusions of
`spectralDICE_ols_sample_complexity_count` and `spectralDICE_nce_sample_complexity_count`
simultaneously under standard Lean axioms. -/
theorem spectralDICE_joint_nonvacuity {M₀ N : ℕ} (hM₀ : 0 < M₀) (hN : 0 < N) {δ : ℝ}
    (hδ : 0 < δ) :
    let Ωs := (Fin M₀ → Bool × Bool) × (Fin N → (Bool × Bool) × (Bool × Bool)) ×
      (Fin N → (Bool × Bool) × (Bool × Bool)) ×
      (Fin N → (Bool × Bool) × ((Bool × Bool) × Bool))
    ∃ (P : Bool × Bool → Bool → ℝ) (r : Bool × Bool → ℝ) (μ₀ : Bool → ℝ) (π πb : Bool → Bool → ℝ)
      (φ : Bool × Bool → FeatureVec 4) (μ : Bool → FeatureVec 4) (θr : FeatureVec 4)
      (F : Finset ((Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4)))
      (repStar : (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4))
      (Θ Ω : (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4) → Set (FeatureVec 4))
      (Pm : Measure Ωs) (initSeq : Fin M₀ → Ωs → Bool × Bool)
      (D : Fin N → Ωs → (Bool × Bool) × (Bool × Bool))
      (XYseq : Fin N → Ωs → ((Bool × Bool) × (Bool × Bool)) × ℝ)
      (saSeq saNextSeq : ℕ → Ωs → Bool × Bool) (ySeq : ℕ → Ωs → Bool)
      (repHatOLS repHatNCE : Ωs → (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4)),
      let dPib := saOccupancy Measure.count Measure.count P μ₀ (1 / 2) πb
      IsProbabilityMeasure Pm ∧
      IsTransitionDensity Measure.count P ∧ IsBoundedReward r ∧ IsProbDensity Measure.count μ₀ ∧
      IsPolicyDensity Measure.count π ∧ IsPolicyDensity Measure.count πb ∧
      P (false, false) true ≠ P (false, true) true ∧ π false true ≠ πb false true ∧
      r (false, false) ≠ r (true, true) ∧
      repStar.1 = φ ∧
      saTransitionDensity P π = candidateSATransition dPib repStar ∧
      IsNaiveSpectralRep P (stateOccupancy Measure.count Measure.count P μ₀ (1 / 2) πb) φ μ ∧
      IsPrimalDualSpectralRep P π πb (stateOccupancy Measure.count Measure.count P μ₀ (1 / 2) πb)
        φ repStar.2 ∧
      HasLowRankReward r φ θr ∧
      HasInitialRepresentation μ₀ (stateOccupancy Measure.count Measure.count P μ₀ (1 / 2) πb) μ ∧
      HasConcentratability (saOccupancy Measure.count Measure.count P μ₀ (1 / 2) π) dPib 2 ∧
      IsRealizableFamily Measure.count Measure.count dPib F repStar ∧ F.card = 2 ∧
      (∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ 1) ∧ (∀ sa, ‖rep.2 sa‖ ≤ 5)) ∧
      HasOLSRegularity (saTransitionDensity P π) dPib 16 1 ∧ HasNCERegularity dPib 4 ∧
      (∀ rep ∈ F, (Θ rep).Nonempty ∧ (Ω rep).Nonempty) ∧
      (∀ rep ∈ F, Θ rep ⊆ dicePrimalDomain rep.1 (1 / 2) ∩ Metric.closedBall 0 4) ∧
      (∀ rep ∈ F, Ω rep ⊆ diceDualDomain rep.2 2 ∩ Metric.closedBall 0 2) ∧
      (∀ j, Measurable (initSeq j)) ∧ iIndepFun initSeq Pm ∧
      (∀ j, Pm.map (initSeq j) = densityMeasure (Measure.count.prod Measure.count)
        (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2)) ∧
      (∀ i, Measurable (D i)) ∧ iIndepFun D Pm ∧
      (∀ i, Pm.map (D i) = densityMeasure
        ((Measure.count.prod Measure.count).prod (Measure.count.prod Measure.count))
        (fun p ↦ dPib p.1 * saTransitionDensity P π p.1 p.2)) ∧
      (∀ i, Measurable (XYseq i)) ∧ iIndepFun XYseq Pm ∧
      (∀ i, Pm.map (fun ωs ↦ (XYseq i ωs).1) = (((Fintype.card Bool * Fintype.card Bool : ℕ) ^
        2 : ℝ≥0∞)⁻¹) • ((Measure.count.prod Measure.count).prod
          (Measure.count.prod Measure.count))) ∧
      (∀ i, ∀ᵐ ωs ∂Pm,
        (XYseq i ωs).2 = olsRepFunction dPib repStar (XYseq i ωs).1.1 (XYseq i ωs).1.2) ∧
      (∀ ωs, ∀ rep ∈ F,
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (olsRepFunction dPib (repHatOLS ωs) (XYseq i ωs).1.1 (XYseq i ωs).1.2 -
            (XYseq i ωs).2) ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          (olsRepFunction dPib rep (XYseq i ωs).1.1 (XYseq i ωs).1.2 - (XYseq i ωs).2) ^ 2) ∧
      (∀ i < N, Measurable (fun ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs)))) ∧
      iIndepFun (fun (i : Fin N) ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))) Pm ∧
      (∀ i < N, ∀ h : (Bool × Bool) × ((Bool × Bool) × Bool) → ℝ, Measurable h →
        (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
        ∫ ωs, h (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs)) ∂Pm =
          ∫ sa, (∫ p, h (sa, p) * nceJointCondDensity
            (nceSamplingDist (saTransitionDensity P π) dPib) (nceInnerScore repStar) sa p
            ∂((Measure.count.prod Measure.count).prod Measure.count))
            ∂(densityMeasure (Measure.count.prod Measure.count) dPib)) ∧
      (∀ᵐ ωs ∂Pm, ∀ i < N, 0 < nceClassifierProb (nceInnerScore (repHatNCE ωs))
        (saSeq i ωs) (saNextSeq i ωs) (ySeq i ωs)) ∧
      (∀ᵐ ωs ∂Pm, ∀ rep ∈ F,
        ∑ i ∈ Finset.range N, Real.log (nceClassifierProb (nceInnerScore rep)
          (saSeq i ωs) (saNextSeq i ωs) (ySeq i ωs)) ≤
        ∑ i ∈ Finset.range N, Real.log (nceClassifierProb (nceInnerScore (repHatNCE ωs))
          (saSeq i ωs) (saNextSeq i ωs) (ySeq i ωs))) ∧
      (∀ ωs, repHatOLS ωs ∈ F ∧ repHatNCE ωs ∈ F) ∧
      (∀ ωs, IsCandidateSaddle Measure.count Measure.count
        (candidateSATransition dPib (repHatOLS ωs)) r μ₀ (1 / 2) π dPib (repHatOLS ωs).1
        (repHatOLS ωs).2 (Θ (repHatOLS ωs)) (Ω (repHatOLS ωs))) ∧
      (∀ ωs, IsCandidateSaddle Measure.count Measure.count
        (candidateSATransition dPib (repHatNCE ωs)) r μ₀ (1 / 2) π dPib (repHatNCE ωs).1
        (repHatNCE ωs).2 (Θ (repHatNCE ωs)) (Ω (repHatNCE ωs))) ∧
      (1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r (1 / 2) (repHatOLS ωs).1 (repHatOLS ωs).2 M₀
        (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ (repHatOLS ωs)) (Ω (repHatOLS ωs)) -
        policyValue Measure.count Measure.count P r μ₀ (1 / 2) π| ≤
        spectralDICEStatError 4 F.card M₀ N (1 / 2) 2 4 2 1 5 δ +
          (2 / (1 - (1 / 2 : ℝ)) ^ 2) * (Real.sqrt ((Fintype.card Bool * Fintype.card Bool :
            ℝ) ^ 2 * 16 * (8 * 1 + (4 / 3) * Real.sqrt 1)) *
            Real.sqrt (Real.log (2 * (F.card : ℝ) / δ) / (N : ℝ)))}) ∧
      (1 - δ ≤ Pm.real {ωs | |spectralDICEEstimator r (1 / 2) (repHatNCE ωs).1 (repHatNCE ωs).2 M₀
        (fun j ↦ initSeq j ωs) N (fun i ↦ D i ωs) (Θ (repHatNCE ωs)) (Ω (repHatNCE ωs)) -
        policyValue Measure.count Measure.count P r μ₀ (1 / 2) π| ≤
        spectralDICEStatError 4 F.card M₀ N (1 / 2) 2 4 2 1 5 δ +
          (2 / (1 - (1 / 2 : ℝ)) ^ 2) * (2 * Real.sqrt 2 * (1 + 4) *
            Real.sqrt (Real.log (2 * (F.card : ℝ) / δ) / (N : ℝ)))}) := by
  classical
  let repStar : (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4) :=
    (nvPhi, nvMuPiStar)
  let repAlt : (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4) :=
    (nvPhi, nvMuPiAlt)
  let F : Finset ((Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4)) :=
    {repStar, repAlt}
  let Θ : (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4) → Set (FeatureVec 4) :=
    fun rep ↦ dicePrimalDomain rep.1 (1 / 2) ∩ Metric.closedBall 0 4
  let Ω : (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4) → Set (FeatureVec 4) :=
    fun rep ↦ diceDualDomain rep.2 2 ∩ Metric.closedBall 0 2
  let νSA : Measure (Bool × Bool) := Measure.count.prod Measure.count
  let dPib := saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPib
  let μInitSingle : Measure (Bool × Bool) :=
    densityMeasure νSA (fun sa ↦ nvMu0 sa.1 * nvPi sa.1 sa.2)
  let μDSingle : Measure ((Bool × Bool) × (Bool × Bool)) :=
    densityMeasure (νSA.prod νSA) (fun p ↦ dPib p.1 * saTransitionDensity nvP nvPi p.1 p.2)
  let μOlsSingle : Measure ((Bool × Bool) × (Bool × Bool)) :=
    (((Fintype.card Bool * Fintype.card Bool : ℕ) ^ 2 : ℝ≥0∞)⁻¹) • (νSA.prod νSA)
  let fStarNCE := nceJointCondDensity (nceSamplingDist (saTransitionDensity nvP nvPi) dPib)
    (nceInnerScore repStar)
  let μNCESingle : Measure ((Bool × Bool) × ((Bool × Bool) × Bool)) :=
    densityMeasure (νSA.prod (νSA.prod Measure.count)) (fun z ↦ dPib z.1 * fStarNCE z.1 z.2)
  let μInit := Measure.pi (fun _ : Fin M₀ ↦ μInitSingle)
  let μD := Measure.pi (fun _ : Fin N ↦ μDSingle)
  let μOls := Measure.pi (fun _ : Fin N ↦ μOlsSingle)
  let μNce := Measure.pi (fun _ : Fin N ↦ μNCESingle)
  let Pm := μInit.prod (μD.prod (μOls.prod μNce))
  have hprobInitS : IsProbabilityMeasure μInitSingle :=
    (nvIsProb_Mu0.compPolicy nvIsPol_Pi).isProbabilityMeasure
  have hdPib : IsProbDensity νSA dPib := isProbDensity_saOccupancy nvIsTrans_P nvIsProb_Mu0
    nvHalf_nn nvHalf_lt nvIsPol_Pib
  have hprobDS : IsProbabilityMeasure μDSingle := by
    have hp : IsProbDensity (νSA.prod νSA)
        (fun p ↦ dPib p.1 * saTransitionDensity nvP nvPi p.1 p.2) := by
      refine ⟨Measurable.of_discrete, fun p ↦ mul_nonneg (hdPib.nonneg p.1)
        ((saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi p.1).nonneg p.2), ?_⟩
      rw [integral_prod _ Integrable.of_finite]
      have h1 : ∀ a : Bool × Bool, ∫ b : Bool × Bool,
          dPib a * saTransitionDensity nvP nvPi a b ∂νSA = dPib a := fun a ↦ by
        rw [integral_const_mul,
          (saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi a).integral_eq_one, mul_one]
      simp_rw [h1]; exact hdPib.integral_eq_one
    exact hp.isProbabilityMeasure
  have hprobOlsS : IsProbabilityMeasure μOlsSingle := ⟨by
    have huniv : (νSA.prod νSA) Set.univ = (16 : ℝ≥0∞) := by
      simp only [νSA, ← Set.univ_prod_univ, Measure.prod_prod, Measure.count_univ,
        ENat.card_eq_coe_fintype_card, Fintype.card_bool]
      norm_num
    simp only [μOlsSingle, smul_apply, smul_eq_mul, huniv, Fintype.card_bool]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hprobNCES : IsProbabilityMeasure μNCESingle := by
    have hnn : ∀ z : (Bool × Bool) × ((Bool × Bool) × Bool), 0 ≤ dPib z.1 * fStarNCE z.1 z.2 := by
      intro ⟨sa, ⟨sa', y⟩⟩
      refine mul_nonneg (hdPib.nonneg sa) ?_
      dsimp only [fStarNCE]
      rw [nceJointCondDensity_apply, nceSamplingDist_apply]
      have hsc : 0 ≤ nceInnerScore repStar sa sa' := by
        rw [nceInnerScore_apply]
        have he := nvCand_eq_P sa sa'
        rw [candidateSATransition_apply, nvSAOccupancy_pib_P] at he
        have hp := (saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi sa).nonneg sa'
        linarith
      refine mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
        ((saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi sa).nonneg sa')
        (hdPib.nonneg sa'))) ?_
      cases y <;> [rw [nceClassifierProb_false]; rw [nceClassifierProb_true]]
      · exact div_nonneg zero_le_one (by linarith)
      · exact div_nonneg hsc (by linarith)
    have hsum1 : ∫ z : (Bool × Bool) × ((Bool × Bool) × Bool), dPib z.1 * fStarNCE z.1 z.2
        ∂(νSA.prod (νSA.prod Measure.count)) = 1 := by
      rw [integral_prod _ Integrable.of_finite]
      have hrow : ∀ sa : Bool × Bool, ∫ p : (Bool × Bool) × Bool, dPib sa * fStarNCE sa p
          ∂(νSA.prod Measure.count) = dPib sa := fun sa ↦ by
        rw [integral_const_mul, integral_prod _ Integrable.of_finite]
        have hbool : ∀ sa' : Bool × Bool, ∫ y : Bool, fStarNCE sa (sa', y) ∂Measure.count =
            nceSamplingDist (saTransitionDensity nvP nvPi) dPib sa sa' := fun sa' ↦ by
          rw [integral_count_eq_sum_nv, Fintype.sum_bool]
          dsimp only [fStarNCE]
          simp only [nceJointCondDensity_apply, nceClassifierProb_true, nceClassifierProb_false]
          have hsc : 0 ≤ nceInnerScore repStar sa sa' := by
            rw [nceInnerScore_apply]
            have he := nvCand_eq_P sa sa'
            rw [candidateSATransition_apply, nvSAOccupancy_pib_P] at he
            have hp := (saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi sa).nonneg sa'
            linarith
          have h1 : 1 + nceInnerScore repStar sa sa' ≠ 0 := by linarith
          field_simp [h1]; ring
        simp_rw [hbool, nceSamplingDist_apply]
        have hq : ∫ sa' : Bool × Bool, (1 / 2 : ℝ) *
            (saTransitionDensity nvP nvPi sa sa' + dPib sa') ∂νSA = 1 := by
          rw [integral_const_mul, integral_add
            (saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi sa).integrable
            hdPib.integrable,
            (saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi sa).integral_eq_one,
            hdPib.integral_eq_one]; norm_num
        rw [hq, mul_one]
      simp_rw [hrow]; exact hdPib.integral_eq_one
    exact (show IsProbDensity (νSA.prod (νSA.prod Measure.count)) _ from
      ⟨Measurable.of_discrete, hnn, hsum1⟩).isProbabilityMeasure
  have hPm_prob : IsProbabilityMeasure Pm := inferInstance
  let Ωs := (Fin M₀ → Bool × Bool) × (Fin N → (Bool × Bool) × (Bool × Bool)) ×
    (Fin N → (Bool × Bool) × (Bool × Bool)) ×
    (Fin N → (Bool × Bool) × ((Bool × Bool) × Bool))
  let initSeq : Fin M₀ → Ωs → Bool × Bool := fun j ωs ↦ ωs.1 j
  let D : Fin N → Ωs → (Bool × Bool) × (Bool × Bool) := fun i ωs ↦ ωs.2.1 i
  let XYseq : Fin N → Ωs → ((Bool × Bool) × (Bool × Bool)) × ℝ :=
    fun i ωs ↦ (ωs.2.2.1 i, olsRepFunction dPib repStar (ωs.2.2.1 i).1 (ωs.2.2.1 i).2)
  let saSeq : ℕ → Ωs → Bool × Bool := fun i ωs ↦ if h : i < N then (ωs.2.2.2 ⟨i, h⟩).1 else
    (false, false)
  let saNextSeq : ℕ → Ωs → Bool × Bool := fun i ωs ↦ if h : i < N then (ωs.2.2.2 ⟨i, h⟩).2.1
    else (false, false)
  let ySeq : ℕ → Ωs → Bool := fun i ωs ↦ if h : i < N then (ωs.2.2.2 ⟨i, h⟩).2.2 else false
  let olsLoss (ωs : Ωs) (rep : (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4)) :
      ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N,
    (olsRepFunction dPib rep (XYseq i ωs).1.1 (XYseq i ωs).1.2 - (XYseq i ωs).2) ^ 2
  let repHatOLS : Ωs → (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4) := fun ωs ↦
    if olsLoss ωs repStar ≤ olsLoss ωs repAlt then repStar else repAlt
  let nceLL (ωs : Ωs) (rep : (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4)) : ℝ :=
    ∑ i ∈ Finset.range N, Real.log (nceClassifierProb (nceInnerScore rep)
      (saSeq i ωs) (saNextSeq i ωs) (ySeq i ωs))
  let repHatNCE : Ωs → (Bool × Bool → FeatureVec 4) × (Bool × Bool → FeatureVec 4) := fun ωs ↦
    if nceLL ωs repAlt ≤ nceLL ωs repStar then repStar else repAlt
  have hrep_ne : repStar ≠ repAlt := fun h ↦ by
    have hev := congrArg (fun p ↦ (p.2 (false, true)).ofLp 1) h
    dsimp [repStar, repAlt, nvMuPiStar, nvMuPiAlt] at hev
    simp only [primalDualDualFeature_apply] at hev
    dsimp [nvMuStar, nvMuAlt, nvPi, nvPib, nvIdxSA] at hev
    norm_num [nvP] at hev
  have hF_card : F.card = 2 := Finset.card_pair hrep_ne
  have hF_real : IsRealizableFamily Measure.count Measure.count dPib F repStar := by
    refine ⟨Finset.mem_insert_self _ _, fun rep hrep ↦ ?_⟩
    rcases Finset.mem_insert.mp hrep with rfl | h2
    · refine ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa ↦ ?_⟩
      rw [show candidateSATransition dPib repStar sa = saTransitionDensity nvP nvPi sa from
        funext (nvCand_eq_P sa)]
      exact saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi sa
    · rw [Finset.mem_singleton.mp h2]
      refine ⟨Measurable.of_discrete, Measurable.of_discrete, fun sa ↦ ?_⟩
      rw [show candidateSATransition dPib repAlt sa = saTransitionDensity nvPAlt nvPi sa from
        funext (nvCand_eq_PAlt sa)]
      exact saTransitionDensity_isProbDensity nvIsTrans_PAlt nvIsPol_Pi sa
  have hF_bdd : ∀ rep ∈ F, (∀ sa, ‖rep.1 sa‖ ≤ 1) ∧ (∀ sa, ‖rep.2 sa‖ ≤ 5) := by
    intro rep hrep
    have hphi : ∀ sa, ‖rep.1 sa‖ ≤ 1 := by
      rcases Finset.mem_insert.mp hrep with rfl | h2
      · exact fun sa ↦ (nvNorm_phi sa).le
      · rw [Finset.mem_singleton.mp h2]; exact fun sa ↦ (nvNorm_phi sa).le
    refine ⟨hphi, fun sa ↦ ?_⟩
    rcases Finset.mem_insert.mp hrep with rfl | h2
    · have hmu : ‖nvMuStar sa.1‖ ≤ 3 := by
        have hsq : ‖nvMuStar sa.1‖ ^ 2 ≤ 3 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          cases sa.1 <;> simp [nvMuStar, nvIdxSA, nvP, Fin.sum_univ_four] <;> norm_num
        exact le_of_sq_le_sq hsq (by norm_num)
      have hsc : |nvPi sa.1 sa.2 / nvPib sa.1 sa.2| ≤ 3 / 2 := by
        cases sa.2 <;> norm_num [nvPi, nvPib]
      dsimp [repStar, nvMuPiStar]
      rw [primalDualDualFeature_apply, norm_smul, Real.norm_eq_abs]
      linarith [mul_le_mul hsc hmu (norm_nonneg _) (by norm_num)]
    · rw [Finset.mem_singleton.mp h2]
      have hmu : ‖nvMuAlt sa.1‖ ≤ 2 := by
        have hsq : ‖nvMuAlt sa.1‖ ^ 2 ≤ 2 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [nvMuAlt]; norm_num
        exact le_of_sq_le_sq hsq (by norm_num)
      have hsc : |nvPi sa.1 sa.2 / nvPib sa.1 sa.2| ≤ 3 / 2 := by
        cases sa.2 <;> norm_num [nvPi, nvPib]
      dsimp [repAlt, nvMuPiAlt]
      rw [primalDualDualFeature_apply, norm_smul, Real.norm_eq_abs]
      linarith [mul_le_mul hsc hmu (norm_nonneg _) (by norm_num)]
  have hΘ_ne : ∀ rep ∈ F, (Θ rep).Nonempty := fun rep _ ↦
    ⟨0, zero_mem_dicePrimalDomain nvHalf_lt, mem_closedBall_zero_iff.mpr (by simp)⟩
  have hΩ_ne : ∀ rep ∈ F, (Ω rep).Nonempty := fun rep _ ↦
    ⟨0, zero_mem_diceDualDomain (by norm_num), mem_closedBall_zero_iff.mpr (by simp)⟩
  have hconc : HasConcentratability (saOccupancy Measure.count Measure.count nvP nvMu0 (1 / 2) nvPi)
      dPib 2 := ⟨by norm_num, fun ⟨s, a⟩ ↦ by
    dsimp [dPib]; rw [nvSAOccupancy_pi_P, nvSAOccupancy_pib_P]
    cases s <;> cases a <;> norm_num⟩
  have hOLS_reg : HasOLSRegularity (saTransitionDensity nvP nvPi) dPib 16 1 :=
    ⟨by norm_num, by norm_num, fun sa sa' ↦ by
      rw [saTransitionDensity_apply]; rcases sa with ⟨_, _ | _⟩ <;>
        cases sa'.1 <;> cases sa'.2 <;> norm_num [nvP, nvPi],
      fun sa ↦ by dsimp [dPib]; rw [nvSAOccupancy_pib_P]; norm_num,
      fun sa sa' ↦ by dsimp [dPib]; rw [nvSAOccupancy_pib_P, nvSAOccupancy_pib_P]; norm_num⟩
  have hNCE_reg : HasNCERegularity dPib 4 := ⟨by norm_num, fun sa ↦ by
    dsimp [dPib]; rw [nvSAOccupancy_pib_P]⟩
  have hlowR : HasLowRankReward nvR nvPhi nvThetaR := fun sa ↦ by
    rw [nvInner_phi]; dsimp [nvThetaR, nvIdxSA, nvSAIdx]
    rcases sa with ⟨_ | _, _ | _⟩ <;> simp [nvR]
  have hrH_ols : ∀ ωs, repHatOLS ωs ∈ F := fun ωs ↦ by
    dsimp [repHatOLS]; split_ifs <;> simp [F]
  have hrH_nce : ∀ ωs, repHatNCE ωs ∈ F := fun ωs ↦ by
    dsimp [repHatNCE]; split_ifs <;> simp [F]
  have hsad_ols : ∀ ωs, IsCandidateSaddle Measure.count Measure.count
      (candidateSATransition dPib (repHatOLS ωs)) nvR nvMu0 (1 / 2) nvPi dPib
      (repHatOLS ωs).1 (repHatOLS ωs).2 (Θ (repHatOLS ωs)) (Ω (repHatOLS ωs)) := fun ωs ↦ by
    dsimp [repHatOLS]; split_ifs
    · exact nvSaddle_star
    · exact nvSaddle_alt
  have hsad_nce : ∀ ωs, IsCandidateSaddle Measure.count Measure.count
      (candidateSATransition dPib (repHatNCE ωs)) nvR nvMu0 (1 / 2) nvPi dPib
      (repHatNCE ωs).1 (repHatNCE ωs).2 (Θ (repHatNCE ωs)) (Ω (repHatNCE ωs)) := fun ωs ↦ by
    dsimp [repHatNCE]; split_ifs
    · exact nvSaddle_star
    · exact nvSaddle_alt
  have hm_init : MeasurePreserving (Prod.fst : Ωs → _) Pm μInit := measurePreserving_fst
  have hm_D : MeasurePreserving (Prod.fst ∘ Prod.snd : Ωs → _) Pm μD :=
    measurePreserving_fst.comp measurePreserving_snd
  have hm_ols : MeasurePreserving (Prod.fst ∘ Prod.snd ∘ Prod.snd : Ωs → _) Pm μOls :=
    measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hm_nce : MeasurePreserving (Prod.snd ∘ Prod.snd ∘ Prod.snd : Ωs → _) Pm μNce :=
    measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hI_m : ∀ j, Measurable (initSeq j) := fun j ↦ (measurable_pi_apply j).comp measurable_fst
  have hI_indep : iIndepFun initSeq Pm := iIndepFun_precomp_measurePreserving hm_init
    (fun j ↦ measurable_pi_apply j) (iIndepFun_pi fun j ↦ measurable_id.aemeasurable)
  have hI_law : ∀ j, Pm.map (initSeq j) = μInitSingle := fun j ↦ by
    rw [show initSeq j = Function.eval j ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_fst, hm_init.map_eq,
      (measurePreserving_eval _ j).map_eq]
  have hD_m : ∀ i, Measurable (D i) :=
    fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have hD_indep : iIndepFun D Pm := iIndepFun_precomp_measurePreserving hm_D
    (fun i ↦ measurable_pi_apply i) (iIndepFun_pi fun i ↦ measurable_id.aemeasurable)
  have hD_law : ∀ i, Pm.map (D i) = μDSingle := fun i ↦ by
    rw [show D i = Function.eval i ∘ (Prod.fst ∘ Prod.snd) from rfl,
      ← Measure.map_map (measurable_pi_apply i) (measurable_fst.comp measurable_snd),
      hm_D.map_eq, (measurePreserving_eval _ i).map_eq]
  have hm_ols_coord : ∀ i : Fin N, Measurable (fun ωs : Ωs ↦ ωs.2.2.1 i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hXY_m : ∀ i, Measurable (XYseq i) := fun i ↦
    (hm_ols_coord i).prodMk ((Measurable.of_discrete (f := fun x : (Bool × Bool) × (Bool × Bool) ↦
      olsRepFunction dPib repStar x.1 x.2)).comp (hm_ols_coord i))
  have hXY_indep : iIndepFun XYseq Pm := by
    have h0 := iIndepFun_precomp_measurePreserving hm_ols
      (fun i ↦ measurable_pi_apply i) (iIndepFun_pi fun i ↦ measurable_id.aemeasurable)
    exact h0.comp (fun _ x ↦ (x, olsRepFunction dPib repStar x.1 x.2))
      fun _ ↦ Measurable.of_discrete
  have hXY_law : ∀ i, Pm.map (fun ωs ↦ (XYseq i ωs).1) = μOlsSingle := fun i ↦ by
    rw [show (fun ωs ↦ (XYseq i ωs).1) = Function.eval i ∘ (Prod.fst ∘ Prod.snd ∘ Prod.snd) from
        rfl,
      ← Measure.map_map (measurable_pi_apply i)
        (measurable_fst.comp (measurable_snd.comp measurable_snd)),
      hm_ols.map_eq, (measurePreserving_eval _ i).map_eq]
  have hXY_det : ∀ i, ∀ᵐ ωs ∂Pm,
      (XYseq i ωs).2 = olsRepFunction dPib repStar (XYseq i ωs).1.1 (XYseq i ωs).1.2 :=
    fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hOLS_erm : ∀ ωs, ∀ rep ∈ F, olsLoss ωs (repHatOLS ωs) ≤ olsLoss ωs rep := fun ωs rep hr ↦ by
    dsimp [repHatOLS]; split_ifs with hle
    · rcases Finset.mem_insert.mp hr with rfl | h2
      · exact le_rfl
      · rw [Finset.mem_singleton.mp h2]; exact hle
    · rcases Finset.mem_insert.mp hr with rfl | h2
      · exact le_of_not_ge hle
      · rw [Finset.mem_singleton.mp h2]
  have hNCE_m : ∀ i < N, Measurable (fun ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))) := by
    intro i hi
    have hev : (fun ωs : Ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))) =
        fun ωs ↦ ωs.2.2.2 ⟨i, hi⟩ := by
      ext ωs <;> simp [saSeq, saNextSeq, ySeq, hi]
    rw [hev]
    exact (measurable_pi_apply (⟨i, hi⟩ : Fin N)).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hNCE_indep :
      iIndepFun (fun (i : Fin N) ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))) Pm := by
    have hcongr : (fun (i : Fin N) ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))) =
        fun (i : Fin N) (ωs : Ωs) ↦ ωs.2.2.2 i := by
      ext i ωs <;> simp [saSeq, saNextSeq, ySeq, i.isLt]
    rw [hcongr]
    exact iIndepFun_precomp_measurePreserving hm_nce (fun i ↦ measurable_pi_apply i)
      (iIndepFun_pi fun i ↦ measurable_id.aemeasurable)
  have hNCE_law : ∀ i < N, ∀ h : (Bool × Bool) × ((Bool × Bool) × Bool) → ℝ,
      Measurable h → (∀ z, 0 ≤ h z) → (∃ B, ∀ z, h z ≤ B) →
      ∫ ωs, h (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs)) ∂Pm =
        ∫ sa, (∫ p, h (sa, p) * fStarNCE sa p ∂(νSA.prod Measure.count))
          ∂(densityMeasure νSA dPib) := by
    intro i hi h hm _ _
    have hev : (fun ωs : Ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))) =
        Function.eval (⟨i, hi⟩ : Fin N) ∘ (Prod.snd ∘ Prod.snd ∘ Prod.snd) := by
      ext ωs <;> simp [saSeq, saNextSeq, ySeq, hi]
    have hmap : Pm.map (fun ωs ↦ (saSeq i ωs, (saNextSeq i ωs, ySeq i ωs))) = μNCESingle := by
      rw [hev, ← Measure.map_map (measurable_pi_apply (⟨i, hi⟩ : Fin N))
        (measurable_snd.comp (measurable_snd.comp measurable_snd)),
        hm_nce.map_eq, (measurePreserving_eval _ (⟨i, hi⟩ : Fin N)).map_eq]
    rw [← integral_map (hNCE_m i hi).aemeasurable hm.aestronglyMeasurable, hmap,
      integral_densityMeasure Measurable.of_discrete (fun ⟨sa, ⟨sa', y⟩⟩ ↦ by
        dsimp only [fStarNCE]; rw [nceJointCondDensity_apply, nceSamplingDist_apply]
        have hsc : 0 ≤ nceInnerScore repStar sa sa' := by
          rw [nceInnerScore_apply]
          have he := nvCand_eq_P sa sa'
          rw [candidateSATransition_apply, nvSAOccupancy_pib_P] at he
          have hp := (saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi sa).nonneg sa'
          linarith
        refine mul_nonneg (hdPib.nonneg sa) (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
          ((saTransitionDensity_isProbDensity nvIsTrans_P nvIsPol_Pi sa).nonneg sa')
          (hdPib.nonneg sa'))) ?_)
        cases y <;> [rw [nceClassifierProb_false]; rw [nceClassifierProb_true]]
        · exact div_nonneg zero_le_one (by linarith)
        · exact div_nonneg hsc (by linarith)),
      integral_prod _ Integrable.of_finite]
    have hinner : ∀ sa : Bool × Bool, ∫ p : (Bool × Bool) × Bool,
        (dPib sa * fStarNCE sa p) * h (sa, p) ∂(νSA.prod Measure.count) =
        dPib sa * ∫ p : (Bool × Bool) × Bool, h (sa, p) * fStarNCE sa p
          ∂(νSA.prod Measure.count) := fun sa ↦ by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    simp_rw [hinner]; rw [integral_densityMeasure hdPib.measurable hdPib.nonneg]
  have hNCE_pos : ∀ᵐ ωs ∂Pm, ∀ i < N,
      0 < nceClassifierProb (nceInnerScore (repHatNCE ωs)) (saSeq i ωs) (saNextSeq i ωs)
        (ySeq i ωs) := Eventually.of_forall fun ωs i _ ↦ by
    have hpos_rep : ∀ rep ∈ F, ∀ sa sa', 0 < nceInnerScore rep sa sa' := fun rep hr sa sa' ↦ by
      rw [nceInnerScore_apply]
      rcases Finset.mem_insert.mp hr with rfl | h2
      · have he := nvCand_eq_P sa sa'
        rw [candidateSATransition_apply, nvSAOccupancy_pib_P] at he
        have hp : 1 / 16 ≤ saTransitionDensity nvP nvPi sa sa' := by
          rw [saTransitionDensity_apply]; rcases sa with ⟨_, _ | _⟩ <;>
            cases sa'.1 <;> cases sa'.2 <;> norm_num [nvP, nvPi]
        linarith
      · rw [Finset.mem_singleton.mp h2]
        have he := nvCand_eq_PAlt sa sa'
        rw [candidateSATransition_apply, nvSAOccupancy_pib_P] at he
        have hp : 1 / 8 ≤ saTransitionDensity nvPAlt nvPi sa sa' := by
          rw [saTransitionDensity_apply]; cases sa'.2 <;> norm_num [nvPAlt, nvPi]
        linarith
    have hsc := hpos_rep (repHatNCE ωs) (hrH_nce ωs) (saSeq i ωs) (saNextSeq i ωs)
    cases ySeq i ωs <;> [rw [nceClassifierProb_false]; rw [nceClassifierProb_true]]
    · exact div_pos zero_lt_one (by linarith)
    · exact div_pos hsc (by linarith)
  have hNCE_mle : ∀ᵐ ωs ∂Pm, ∀ rep ∈ F, nceLL ωs rep ≤ nceLL ωs (repHatNCE ωs) :=
    Eventually.of_forall fun ωs rep hr ↦ by
      dsimp [repHatNCE]; split_ifs with hle
      · rcases Finset.mem_insert.mp hr with rfl | h2
        · exact le_rfl
        · rw [Finset.mem_singleton.mp h2]; exact hle
      · rcases Finset.mem_insert.mp hr with rfl | h2
        · exact le_of_not_ge hle
        · rw [Finset.mem_singleton.mp h2]
  have hols_thm := spectralDICE_ols_sample_complexity_count (Cpi := 2) (CP := 16) (Ccov := 1)
    (Rθ := 4) (Rω := 2) (Bφ := 1) (Bμ := 5) nvIsTrans_P nvIsBounded_R nvIsProb_Mu0 nvHalf_nn
    nvHalf_lt nvIsPol_Pi nvIsPol_Pib hconc hOLS_reg (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) F hF_real (funext fun sa ↦ funext fun sa' ↦ (nvCand_eq_P sa sa').symm) hF_bdd Θ
    Ω (fun rep hrep ↦ hΘ_ne rep hrep) (fun rep hrep ↦ hΩ_ne rep hrep) (fun _ _ ↦ Set.Subset.rfl)
    (fun _ _ ↦ Set.Subset.rfl) hM₀ hN hXY_m hXY_indep hXY_law hXY_det hrH_ols hOLS_erm hI_m
    hI_indep hI_law hD_m hD_indep hD_law hsad_ols hδ
  have hnce_thm := spectralDICE_nce_sample_complexity_count (Cpi := 2) (Cd := 4) (Rθ := 4) (Rω := 2)
    (Bφ := 1) (Bμ := 5) nvIsTrans_P nvIsBounded_R nvIsProb_Mu0 nvHalf_nn nvHalf_lt nvIsPol_Pi
    nvIsPol_Pib hconc hNCE_reg (by norm_num) (by norm_num) (by norm_num) (by norm_num) F hF_real
    (funext fun sa ↦ funext fun sa' ↦ (nvCand_eq_P sa sa').symm) hF_bdd Θ Ω
    (fun rep hrep ↦ hΘ_ne rep hrep) (fun rep hrep ↦ hΩ_ne rep hrep) (fun _ _ ↦ Set.Subset.rfl)
    (fun _ _ ↦ Set.Subset.rfl) hM₀ hN hNCE_m hNCE_indep hNCE_law hrH_nce hNCE_pos hNCE_mle hI_m
    hI_indep hI_law hD_m hD_indep hD_law hsad_nce hδ
  exact ⟨nvP, nvR, nvMu0, nvPi, nvPib, nvPhi, nvMuStar, nvThetaR, F, repStar, Θ, Ω, Pm, initSeq,
    D, XYseq, saSeq, saNextSeq, ySeq, repHatOLS, repHatNCE, hPm_prob, nvIsTrans_P,
    nvIsBounded_R, nvIsProb_Mu0, nvIsPol_Pi, nvIsPol_Pib, by norm_num [nvP],
    by norm_num [nvPi, nvPib], by norm_num [nvR], rfl,
    funext fun sa ↦ funext fun sa' ↦ (nvCand_eq_P sa sa').symm, nvNaive_P, nvPD_P, hlowR,
    ⟨nvOmega0, nvInit_P⟩, hconc, hF_real, hF_card, hF_bdd, hOLS_reg, hNCE_reg,
    fun rep hrep ↦ ⟨hΘ_ne rep hrep, hΩ_ne rep hrep⟩, fun _ _ ↦ Set.Subset.rfl,
    fun _ _ ↦ Set.Subset.rfl, hI_m, hI_indep, hI_law, hD_m, hD_indep, hD_law, hXY_m, hXY_indep,
    hXY_law, hXY_det, hOLS_erm, hNCE_m, hNCE_indep, hNCE_law, hNCE_pos, hNCE_mle,
    fun ωs ↦ ⟨hrH_ols ωs, hrH_nce ωs⟩, hsad_ols, hsad_nce, hols_thm, hnce_thm⟩

end Papers.arxiv_2410_17538

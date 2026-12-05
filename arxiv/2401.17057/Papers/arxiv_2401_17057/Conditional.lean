module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot and Olivier Rioul,
   "What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages",
   arXiv:2401.17057 (v1), https://arxiv.org/abs/2401.17057. Original paper copyright (c) 2024
   Julien Béguinot and Olivier Rioul, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasCondDistrib
public import Papers.arxiv_2401_17057.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Conditional Entropies, Conditional Guessing Moments, and Side-Channel Advantages

This module formalizes the conditional definitions and identities from Section I (eqs. (1)–(2))
and Section II (eqs. (3)–(4)) of Julien Béguinot and Olivier Rioul, *"What can Information Guess?
Guessing Advantage vs. Rényi Entropy for Small Leakages"* (`arXiv:2401.17057v1`):
- Measurable posterior families `IsMeasurablePosterior p` (`p : Y → PMF (Fin M)`) over an arbitrary
  measurable observation space `Y` (discrete or continuous) with marginal probability measure `ν`.
- Arimoto conditional Rényi norms `condRenyiNorm α ν p` (`K_α(X|Y) = E_Y ‖p_{X|Y}‖_α`) and
  Arimoto conditional Rényi entropies `condRenyiEntropy α ν p` (`H_α(X|Y) = -α' log K_α(X|Y)`),
  conditional Shannon entropy `condShannonEntropy ν p`, conditional MAP success probability
  `condMaxProb ν p`, and conditional min-entropy `condMinEntropy ν p`.
- Conditional `ρ`-guessing entropy `condGuessingEntropy ρ ν p` (`G_ρ(X|Y) = E_Y G_ρ(X|Y=y)`),
  guessing advantage `guessingAdvantage ρ ν p` (`ΔG_ρ(X; Y) = G_ρ(M) - G_ρ(X|Y)`), information
  advantage `infoAdvantage α ν p` (`ΔH_α(X; Y) = log M - H_α(X|Y)`), and maximal leakage
  information `maxLeakageInfo ν p` (`I_∞(K; Y) = log M - H_∞(K|Y)`).

## Main declarations

- `Papers.arxiv_2401_17057.IsMeasurablePosterior`
- `Papers.arxiv_2401_17057.condShannonEntropy`, `Papers.arxiv_2401_17057.condRenyiNorm`,
  `Papers.arxiv_2401_17057.condRenyiEntropy`, `Papers.arxiv_2401_17057.condMaxProb`,
  `Papers.arxiv_2401_17057.condMinEntropy`, `Papers.arxiv_2401_17057.condGuessingEntropy`
- `Papers.arxiv_2401_17057.guessingAdvantage`, `Papers.arxiv_2401_17057.infoAdvantage`,
  `Papers.arxiv_2401_17057.maxLeakageInfo`
- `Papers.arxiv_2401_17057.exp_one_sub_div_mul_condRenyiEntropy`,
  `Papers.arxiv_2401_17057.exp_neg_condMinEntropy`,
  `Papers.arxiv_2401_17057.exp_maxLeakageInfo`

## Source correspondence

- Section I, eq. (1) (lines 178–181): `guessingAdvantage`, `guessingAdvantage_def`,
  `guessingAdvantage_const`.
- Section I, eq. (2) (lines 190–192): `infoAdvantage`, `infoAdvantage_def`, `infoAdvantage_const`.
- Section II, eqs. (3)–(4) (lines 244–256) & Example 2 (lines 586, 595):
  `IsMeasurablePosterior`, `condShannonEntropy`, `condRenyiNorm`, `condRenyiEntropy`,
  `condMaxProb`, `condMinEntropy`, `condGuessingEntropy`, `maxLeakageInfo`,
  `exp_one_sub_div_mul_condRenyiEntropy`, `exp_neg_condMinEntropy`, `exp_maxLeakageInfo`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17057

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

section ConditionalEntropies

variable {M : ℕ} {Y : Type*} [MeasurableSpace Y]

/-- A family of posterior probability mass functions `p : Y → PMF (Fin M)` is measurable if every
coordinate mass `y ↦ prob (p y) i` is measurable. -/
def IsMeasurablePosterior (p : Y → PMF (Fin M)) : Prop :=
  ∀ i : Fin M, Measurable fun y ↦ prob (p y) i

/-- Definitional unfolding of `IsMeasurablePosterior`. -/
lemma isMeasurablePosterior_def (p : Y → PMF (Fin M)) :
    IsMeasurablePosterior p = ∀ i : Fin M, Measurable fun y ↦ prob (p y) i := by
  rw [IsMeasurablePosterior]

/-- Characterization of `IsMeasurablePosterior p`. -/
@[simp, grind =]
theorem isMeasurablePosterior_iff (p : Y → PMF (Fin M)) :
    IsMeasurablePosterior p ↔ ∀ i : Fin M, Measurable fun y ↦ prob (p y) i := by
  rw [IsMeasurablePosterior]

/-- A constant posterior family `y ↦ q` is always measurable. -/
theorem isMeasurablePosterior_const (q : PMF (Fin M)) :
    IsMeasurablePosterior (fun _ : Y ↦ q) := fun _ ↦ measurable_const

/-- Under a probability measure `ν`, each coordinate probability `y ↦ prob (p y) i` of a measurable
posterior family is Bochner integrable. -/
theorem IsMeasurablePosterior.integrable_prob {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (i : Fin M) :
    Integrable (fun y ↦ prob (p y) i) ν :=
  Integrable.of_mem_Icc 0 1 (hp i).aemeasurable
    (Filter.Eventually.of_forall fun y ↦ ⟨prob_nonneg (p y) i, prob_le_one (p y) i⟩)

/-- Pointwise Shannon entropy `y ↦ shannonEntropy (p y)` of a measurable posterior is measurable. -/
theorem IsMeasurablePosterior.measurable_shannonEntropy {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) : Measurable fun y ↦ shannonEntropy (p y) := by
  simp_rw [shannonEntropy_def]
  exact Measurable.neg
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hp i).mul (Real.measurable_log.comp (hp i)))

/-- Under a probability measure `ν`, pointwise Shannon entropy `y ↦ shannonEntropy (p y)` of a
measurable posterior is Bochner integrable. -/
theorem IsMeasurablePosterior.integrable_shannonEntropy {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    Integrable (fun y ↦ shannonEntropy (p y)) ν :=
  Integrable.of_mem_Icc 0 (Real.log M) hp.measurable_shannonEntropy.aemeasurable
    (Filter.Eventually.of_forall fun y ↦
      ⟨shannonEntropy_nonneg (p y), shannonEntropy_le_log_card (p y)⟩)

/-- Pointwise Rényi `α`-norm `y ↦ renyiNorm α (p y)` of a measurable posterior is measurable. -/
theorem IsMeasurablePosterior.measurable_renyiNorm {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) (α : ℝ) : Measurable fun y ↦ renyiNorm α (p y) := by
  simpa only [renyiNorm_def] using
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hp i).pow_const α).pow_const (1 / α)

/-- Under a probability measure `ν` and `α > 0`, pointwise Rényi `α`-norm `y ↦ renyiNorm α (p y)`
of a measurable posterior is Bochner integrable. -/
theorem IsMeasurablePosterior.integrable_renyiNorm {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {α : ℝ} (hα : 0 < α) :
    Integrable (fun y ↦ renyiNorm α (p y)) ν := by
  have hbound : ∀ y : Y, renyiNorm α (p y) ≤ (M : ℝ) ^ (1 / α) := fun y ↦ by
    rw [renyiNorm_def]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (prob_nonneg (p y) i) α)
      ?_ (one_div_nonneg.mpr hα.le)
    calc ∑ i : Fin M, prob (p y) i ^ α ≤ ∑ _i : Fin M, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_one (prob_nonneg (p y) i) (prob_le_one (p y) i) hα.le
      _ = M := by simp
  exact Integrable.of_mem_Icc 0 ((M : ℝ) ^ (1 / α)) (hp.measurable_renyiNorm α).aemeasurable
    (Filter.Eventually.of_forall fun y ↦ ⟨renyiNorm_nonneg α (p y), hbound y⟩)

/-- Pointwise maximum probability `y ↦ maxProb (p y)` of a measurable posterior is measurable. -/
theorem IsMeasurablePosterior.measurable_maxProb {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) : Measurable fun y ↦ maxProb (p y) := by
  simpa only [maxProb_def] using Measurable.iSup fun i ↦ hp i

/-- Under a probability measure `ν`, pointwise maximum probability `y ↦ maxProb (p y)` of a
measurable posterior is Bochner integrable. -/
theorem IsMeasurablePosterior.integrable_maxProb {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    Integrable (fun y ↦ maxProb (p y)) ν := by
  have hnn : ∀ y : Y, 0 ≤ maxProb (p y) := fun y ↦ by
    have hne : Nonempty (Fin M) := (p y).support_nonempty.nonempty
    have : NeZero M := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
    exact (maxProb_pos (p y)).le
  exact Integrable.of_mem_Icc 0 1 hp.measurable_maxProb.aemeasurable
    (Filter.Eventually.of_forall fun y ↦ ⟨hnn y, maxProb_le_one (p y)⟩)

/-- Pointwise `ρ`-guessing entropy `y ↦ guessingEntropy ρ (p y)` of a measurable posterior is
measurable. -/
theorem IsMeasurablePosterior.measurable_guessingEntropy {p : Y → PMF (Fin M)}
    (hp : IsMeasurablePosterior p) (ρ : ℝ) : Measurable fun y ↦ guessingEntropy ρ (p y) := by
  simpa only [guessingEntropy_def, guessingMomentPerm_def] using
    Measurable.iInf fun σ ↦
      Finset.measurable_sum Finset.univ fun i _ ↦ (hp (σ i)).mul measurable_const

/-- Under a probability measure `ν`, pointwise `ρ`-guessing entropy `y ↦ guessingEntropy ρ (p y)`
of a measurable posterior is Bochner integrable. -/
theorem IsMeasurablePosterior.integrable_guessingEntropy {ν : Measure Y} [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) (ρ : ℝ) :
    Integrable (fun y ↦ guessingEntropy ρ (p y)) ν := by
  let B : ℝ := ∑ i : Fin M, rankVal i ^ ρ
  have hB : ∀ y : Y, guessingEntropy ρ (p y) ∈ Set.Icc 0 B := fun y ↦ by
    have _ : Nonempty (Equiv.Perm (Fin M)) := inferInstance
    refine ⟨?_, ?_⟩
    · rw [guessingEntropy_def]
      exact le_ciInf fun σ ↦ by
        rw [guessingMomentPerm_def]
        exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (prob_nonneg (p y) (σ i)) (Real.rpow_nonneg (rankVal_pos i).le ρ)
    · refine (guessingEntropy_le_perm ρ (p y) (Equiv.refl (Fin M))).trans ?_
      rw [guessingMomentPerm_refl]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_of_le_one_left (Real.rpow_nonneg (rankVal_pos i).le ρ) (prob_le_one (p y) i)
  exact Integrable.of_mem_Icc 0 B (hp.measurable_guessingEntropy ρ).aemeasurable
    (Filter.Eventually.of_forall hB)

/-- Conditional Shannon entropy `H(X|Y) = ∫ y, H(X|Y=y) dν(y)`. -/
def condShannonEntropy (ν : Measure Y) (p : Y → PMF (Fin M)) : ℝ := ∫ y, shannonEntropy (p y) ∂ν

/-- Definitional unfolding of `condShannonEntropy`. -/
lemma condShannonEntropy_def (ν : Measure Y) (p : Y → PMF (Fin M)) :
    condShannonEntropy ν p = ∫ y, shannonEntropy (p y) ∂ν := by rw [condShannonEntropy]

/-- Conditional Rényi `α`-norm `K_α(X|Y) = E_Y ‖p_{X|Y}‖_α = ∫ y, ‖p y‖_α dν(y)`. -/
def condRenyiNorm (α : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) : ℝ := ∫ y, renyiNorm α (p y) ∂ν

/-- Definitional unfolding of `condRenyiNorm`. -/
lemma condRenyiNorm_def (α : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) :
    condRenyiNorm α ν p = ∫ y, renyiNorm α (p y) ∂ν := by rw [condRenyiNorm]

/-- Arimoto conditional Rényi entropy `H_α(X|Y) = -α' log E_Y ‖p_{X|Y}‖_α` (with
`H_1(X|Y) = H(X|Y)`). -/
def condRenyiEntropy (α : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) : ℝ :=
  if α = 1 then condShannonEntropy ν p else -holderConj α * Real.log (condRenyiNorm α ν p)

/-- Definitional unfolding of `condRenyiEntropy`. -/
lemma condRenyiEntropy_def (α : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) :
    condRenyiEntropy α ν p =
      if α = 1 then condShannonEntropy ν p
      else -holderConj α * Real.log (condRenyiNorm α ν p) := by
  rw [condRenyiEntropy]

/-- At `α = 1`, Arimoto conditional Rényi entropy reduces to conditional Shannon entropy. -/
@[simp, grind =]
theorem condRenyiEntropy_one (ν : Measure Y) (p : Y → PMF (Fin M)) :
    condRenyiEntropy 1 ν p = condShannonEntropy ν p := by simp [condRenyiEntropy_def]

/-- For `α ≠ 1`, `condRenyiEntropy α ν p = -holderConj α * Real.log (condRenyiNorm α ν p)`. -/
theorem condRenyiEntropy_of_ne_one {α : ℝ} (hα : α ≠ 1) (ν : Measure Y) (p : Y → PMF (Fin M)) :
    condRenyiEntropy α ν p = -holderConj α * Real.log (condRenyiNorm α ν p) := by
  simp [condRenyiEntropy_def, hα]

/-- Conditional MAP success probability `K_∞(X|Y) = E_Y max p_{X|Y} = ∫ y, maxProb (p y) dν(y)`. -/
def condMaxProb (ν : Measure Y) (p : Y → PMF (Fin M)) : ℝ := ∫ y, maxProb (p y) ∂ν

/-- Definitional unfolding of `condMaxProb`. -/
lemma condMaxProb_def (ν : Measure Y) (p : Y → PMF (Fin M)) :
    condMaxProb ν p = ∫ y, maxProb (p y) ∂ν := by rw [condMaxProb]

/-- Conditional min-entropy `H_∞(X|Y) = -log E_Y max p_{X|Y} = -log (condMaxProb ν p)`. -/
def condMinEntropy (ν : Measure Y) (p : Y → PMF (Fin M)) : ℝ := -Real.log (condMaxProb ν p)

/-- Definitional unfolding of `condMinEntropy`. -/
lemma condMinEntropy_def (ν : Measure Y) (p : Y → PMF (Fin M)) :
    condMinEntropy ν p = -Real.log (condMaxProb ν p) := by rw [condMinEntropy]

/-- Conditional `ρ`-guessing entropy `G_ρ(X|Y) = E_Y G_ρ(X|Y=y) = ∫ y, G_ρ(p y) dν(y)`. -/
def condGuessingEntropy (ρ : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) : ℝ :=
  ∫ y, guessingEntropy ρ (p y) ∂ν

/-- Definitional unfolding of `condGuessingEntropy`. -/
lemma condGuessingEntropy_def (ρ : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) :
    condGuessingEntropy ρ ν p = ∫ y, guessingEntropy ρ (p y) ∂ν := by
  rw [condGuessingEntropy]

/-- The adversary's `ρ`-guessing advantage `ΔG_ρ(X; Y) = G_ρ(M) - G_ρ(X|Y)`. -/
def guessingAdvantage (ρ : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) : ℝ :=
  uniformGuessingEntropy ρ M - condGuessingEntropy ρ ν p

/-- Definitional unfolding of `guessingAdvantage`. -/
lemma guessingAdvantage_def (ρ : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) :
    guessingAdvantage ρ ν p = uniformGuessingEntropy ρ M - condGuessingEntropy ρ ν p := by
  rw [guessingAdvantage]

/-- The information advantage `ΔH_α(X; Y) = log M - H_α(X|Y)`. -/
def infoAdvantage (α : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) : ℝ :=
  Real.log M - condRenyiEntropy α ν p

/-- Definitional unfolding of `infoAdvantage`. -/
lemma infoAdvantage_def (α : ℝ) (ν : Measure Y) (p : Y → PMF (Fin M)) :
    infoAdvantage α ν p = Real.log M - condRenyiEntropy α ν p := by
  rw [infoAdvantage]

/-- Maximal leakage information `I_∞(K; Y) = log M - H_∞(K|Y)` of a uniform `M`-ary secret `K`. -/
def maxLeakageInfo (ν : Measure Y) (p : Y → PMF (Fin M)) : ℝ :=
  Real.log M - condMinEntropy ν p

/-- Definitional unfolding of `maxLeakageInfo`. -/
lemma maxLeakageInfo_def (ν : Measure Y) (p : Y → PMF (Fin M)) :
    maxLeakageInfo ν p = Real.log M - condMinEntropy ν p := by
  rw [maxLeakageInfo]

/-- For `α > 0`, the conditional Rényi `α`-norm `K_α(X|Y)` of a measurable posterior under a
probability measure `ν` is strictly positive. -/
theorem condRenyiNorm_pos (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {α : ℝ} (hα : 0 < α) :
    0 < condRenyiNorm α ν p := by
  rw [condRenyiNorm_def,
    integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun y ↦ renyiNorm_nonneg α (p y))
      (hp.integrable_renyiNorm hα)]
  have hsupp : Function.support (fun y ↦ renyiNorm α (p y)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ (renyiNorm_pos α (p y)).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Exponentiating `((1 - α) / α) * H_α(X|Y)` recovers `K_α(X|Y) = E_Y ‖p_{X|Y}‖_α`. -/
theorem exp_one_sub_div_mul_condRenyiEntropy (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) :
    Real.exp (((1 - α) / α) * condRenyiEntropy α ν p) = condRenyiNorm α ν p := by
  have hconj : holderConj α ≠ 0 := by
    rw [holderConj_def]
    exact div_ne_zero hα.ne' (sub_ne_zero.mpr h1)
  rw [condRenyiEntropy_of_ne_one h1, one_sub_div_eq_neg_inv_holderConj α]
  have hmul : -(holderConj α)⁻¹ * (-holderConj α * Real.log (condRenyiNorm α ν p)) =
      Real.log (condRenyiNorm α ν p) := by field_simp
  rw [hmul, Real.exp_log (condRenyiNorm_pos ν hp hα)]

/-- For `α > 0`, Arimoto conditional Rényi entropy is bounded above by `log M`. -/
theorem condRenyiEntropy_le_log_card [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {α : ℝ} (hα : 0 < α) :
    condRenyiEntropy α ν p ≤ Real.log M := by
  by_cases h1 : α = 1
  · subst h1
    rw [condRenyiEntropy_one, condShannonEntropy_def]
    calc ∫ y, shannonEntropy (p y) ∂ν ≤ ∫ _y, Real.log M ∂ν :=
          integral_mono hp.integrable_shannonEntropy (integrable_const _)
            fun y ↦ shannonEntropy_le_log_card (p y)
      _ = Real.log M := by simp
  · have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    have hpt : ∀ y : Y,
        Real.exp (((1 - α) / α) * renyiEntropy α (p y)) = renyiNorm α (p y) :=
      fun y ↦ exp_one_sub_div_mul_renyiEntropy hα h1 (p y)
    have hlogM : Real.exp (((1 - α) / α) * Real.log M) = (M : ℝ) ^ ((1 - α) / α) := by
      rw [mul_comm, ← Real.rpow_def_of_pos hM]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hcoeff : 0 < (1 - α) / α := div_pos (sub_pos.mpr hlt) hα
      have hK : condRenyiNorm α ν p ≤ (M : ℝ) ^ ((1 - α) / α) := by
        rw [condRenyiNorm_def]
        calc ∫ y, renyiNorm α (p y) ∂ν ≤ ∫ _y, (M : ℝ) ^ ((1 - α) / α) ∂ν := by
              refine integral_mono (hp.integrable_renyiNorm hα) (integrable_const _) fun y ↦ ?_
              rw [← hpt y, ← hlogM]
              exact Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (renyiEntropy_le_log_card hα (p y)) hcoeff.le)
          _ = (M : ℝ) ^ ((1 - α) / α) := by simp
      rw [← exp_one_sub_div_mul_condRenyiEntropy ν hp hα h1, ← hlogM, Real.exp_le_exp] at hK
      exact le_of_mul_le_mul_left hK hcoeff
    · have hcoeff : (1 - α) / α < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hgt) hα
      have hK : (M : ℝ) ^ ((1 - α) / α) ≤ condRenyiNorm α ν p := by
        rw [condRenyiNorm_def]
        calc (M : ℝ) ^ ((1 - α) / α) = ∫ _y, (M : ℝ) ^ ((1 - α) / α) ∂ν := by simp
          _ ≤ ∫ y, renyiNorm α (p y) ∂ν := by
              refine integral_mono (integrable_const _) (hp.integrable_renyiNorm hα) fun y ↦ ?_
              rw [← hpt y, ← hlogM]
              exact Real.exp_le_exp.mpr
                (mul_le_mul_of_nonpos_left (renyiEntropy_le_log_card hα (p y)) hcoeff.le)
      rw [← exp_one_sub_div_mul_condRenyiEntropy ν hp hα h1, ← hlogM, Real.exp_le_exp] at hK
      have hneg : (-((1 - α) / α)) * condRenyiEntropy α ν p ≤
          (-((1 - α) / α)) * Real.log M := by linarith
      exact le_of_mul_le_mul_left hneg (neg_pos.mpr hcoeff)

/-- For `α > 0`, the information advantage `ΔH_α(X; Y) = log M - H_α(X|Y)` is nonnegative. -/
theorem infoAdvantage_nonneg [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {α : ℝ} (hα : 0 < α) :
    0 ≤ infoAdvantage α ν p := by
  rw [infoAdvantage_def]; linarith [condRenyiEntropy_le_log_card ν hp hα]

/-- The conditional MAP success probability `K_∞(X|Y) = condMaxProb ν p` is at least `M⁻¹`. -/
theorem inv_card_le_condMaxProb [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    (M : ℝ)⁻¹ ≤ condMaxProb ν p := by
  rw [condMaxProb_def]
  calc (M : ℝ)⁻¹ = ∫ _y, (M : ℝ)⁻¹ ∂ν := by simp
    _ ≤ ∫ y, maxProb (p y) ∂ν :=
        integral_mono (integrable_const _) hp.integrable_maxProb fun y ↦ inv_card_le_maxProb (p y)

/-- Under a probability measure `ν`, `condMaxProb ν p` is strictly positive. -/
theorem condMaxProb_pos [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    0 < condMaxProb ν p :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos M))) (inv_card_le_condMaxProb ν hp)

/-- Under a probability measure `ν`, `condMaxProb ν p` is at most `1`. -/
theorem condMaxProb_le_one (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    condMaxProb ν p ≤ 1 := by
  rw [condMaxProb_def]
  calc ∫ y, maxProb (p y) ∂ν ≤ ∫ _y, (1 : ℝ) ∂ν :=
        integral_mono hp.integrable_maxProb (integrable_const 1) fun y ↦ maxProb_le_one (p y)
    _ = 1 := by simp

/-- Exponentiating `-H_∞(X|Y)` recovers `K_∞(X|Y) = condMaxProb ν p`. -/
theorem exp_neg_condMinEntropy [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    Real.exp (-condMinEntropy ν p) = condMaxProb ν p := by
  rw [condMinEntropy_def, neg_neg, Real.exp_log (condMaxProb_pos ν hp)]

/-- Exponentiating `I_∞(K; Y)` equals `M * K_∞(K|Y)`. -/
theorem exp_maxLeakageInfo [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    Real.exp (maxLeakageInfo ν p) = M * condMaxProb ν p := by
  rw [maxLeakageInfo_def, sub_eq_add_neg, Real.exp_add,
    Real.exp_log (Nat.cast_pos.mpr (NeZero.pos M)), exp_neg_condMinEntropy ν hp]

/-- For a constant posterior `y ↦ q`, `condShannonEntropy` reduces to `shannonEntropy q`. -/
@[simp]
theorem condShannonEntropy_const (ν : Measure Y) [IsProbabilityMeasure ν] (q : PMF (Fin M)) :
    condShannonEntropy ν (fun _ ↦ q) = shannonEntropy q := by simp [condShannonEntropy_def]

/-- For a constant posterior `y ↦ q`, `condRenyiNorm` reduces to `renyiNorm α q`. -/
@[simp]
theorem condRenyiNorm_const (α : ℝ) (ν : Measure Y) [IsProbabilityMeasure ν] (q : PMF (Fin M)) :
    condRenyiNorm α ν (fun _ ↦ q) = renyiNorm α q := by simp [condRenyiNorm_def]

/-- For a constant posterior `y ↦ q`, `condRenyiEntropy` reduces to `renyiEntropy α q`. -/
@[simp]
theorem condRenyiEntropy_const (α : ℝ) (ν : Measure Y) [IsProbabilityMeasure ν] (q : PMF (Fin M)) :
    condRenyiEntropy α ν (fun _ ↦ q) = renyiEntropy α q := by
  by_cases h1 : α = 1
  · subst h1; simp
  · simp [condRenyiEntropy_of_ne_one h1, renyiEntropy_of_ne_one h1]

/-- For a constant posterior `y ↦ q`, `condMaxProb` reduces to `maxProb q`. -/
@[simp]
theorem condMaxProb_const (ν : Measure Y) [IsProbabilityMeasure ν] (q : PMF (Fin M)) :
    condMaxProb ν (fun _ ↦ q) = maxProb q := by simp [condMaxProb_def]

/-- For a constant posterior `y ↦ q`, `condMinEntropy` reduces to `minEntropy q`. -/
@[simp]
theorem condMinEntropy_const (ν : Measure Y) [IsProbabilityMeasure ν] (q : PMF (Fin M)) :
    condMinEntropy ν (fun _ ↦ q) = minEntropy q := by simp [condMinEntropy_def, minEntropy_def]

/-- For a constant posterior `y ↦ q`, `condGuessingEntropy` reduces to `guessingEntropy ρ q`. -/
@[simp]
theorem condGuessingEntropy_const (ρ : ℝ) (ν : Measure Y) [IsProbabilityMeasure ν]
    (q : PMF (Fin M)) :
    condGuessingEntropy ρ ν (fun _ ↦ q) = guessingEntropy ρ q := by simp [condGuessingEntropy_def]

/-- For a constant posterior `y ↦ q`, `guessingAdvantage` reduces to `G_ρ(M) - G_ρ(q)`. -/
@[simp]
theorem guessingAdvantage_const (ρ : ℝ) (ν : Measure Y) [IsProbabilityMeasure ν]
    (q : PMF (Fin M)) :
    guessingAdvantage ρ ν (fun _ ↦ q) = uniformGuessingEntropy ρ M - guessingEntropy ρ q := by
  simp [guessingAdvantage_def]

/-- For a constant posterior `y ↦ q`, `infoAdvantage` reduces to `log M - H_α(q)`. -/
@[simp]
theorem infoAdvantage_const (α : ℝ) (ν : Measure Y) [IsProbabilityMeasure ν] (q : PMF (Fin M)) :
    infoAdvantage α ν (fun _ ↦ q) = Real.log M - renyiEntropy α q := by simp [infoAdvantage_def]

/-- For a constant posterior `y ↦ q`, `maxLeakageInfo` reduces to `log M - H_∞(q)`. -/
@[simp]
theorem maxLeakageInfo_const (ν : Measure Y) [IsProbabilityMeasure ν] (q : PMF (Fin M)) :
    maxLeakageInfo ν (fun _ ↦ q) = Real.log M - minEntropy q := by simp [maxLeakageInfo_def]

/-- Conditional Shannon entropy `H(X|Y)` is nonnegative. -/
theorem condShannonEntropy_nonneg (ν : Measure Y) (p : Y → PMF (Fin M)) :
    0 ≤ condShannonEntropy ν p := by
  rw [condShannonEntropy_def]
  exact integral_nonneg fun y ↦ shannonEntropy_nonneg (p y)

/-- For `ρ ≥ 0`, conditional `ρ`-guessing entropy `G_ρ(X|Y)` is at least `1`. -/
theorem one_le_condGuessingEntropy (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    1 ≤ condGuessingEntropy ρ ν p := by
  rw [condGuessingEntropy_def]
  calc (1 : ℝ) = ∫ _y, (1 : ℝ) ∂ν := by simp
    _ ≤ ∫ y, guessingEntropy ρ (p y) ∂ν :=
        integral_mono (integrable_const 1) (hp.integrable_guessingEntropy ρ)
          fun y ↦ one_le_guessingEntropy hρ (p y)

/-- For `ρ ≥ 0`, conditional `ρ`-guessing entropy `G_ρ(X|Y)` is at most `M^ρ`. -/
theorem condGuessingEntropy_le_card_rpow (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    condGuessingEntropy ρ ν p ≤ (M : ℝ) ^ ρ := by
  rw [condGuessingEntropy_def]
  calc ∫ y, guessingEntropy ρ (p y) ∂ν ≤ ∫ _y, (M : ℝ) ^ ρ ∂ν :=
        integral_mono (hp.integrable_guessingEntropy ρ) (integrable_const _)
          fun y ↦ guessingEntropy_le_card_rpow hρ (p y)
    _ = (M : ℝ) ^ ρ := by simp

/-- Conditional min-entropy `H_∞(X|Y)` is nonnegative under a probability measure `ν`. -/
theorem condMinEntropy_nonneg (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    0 ≤ condMinEntropy ν p := by
  have : Nonempty Y := Measure.nonempty_of_neZero ν
  have hne : Nonempty (Fin M) := (p (Classical.arbitrary Y)).support_nonempty.nonempty
  have : NeZero M := ⟨(Fin.pos_iff_nonempty.mpr hne).ne'⟩
  rw [condMinEntropy_def, neg_nonneg]
  exact Real.log_nonpos (condMaxProb_pos ν hp).le (condMaxProb_le_one ν hp)

/-- Conditional min-entropy `H_∞(X|Y)` is at most `log M`. -/
theorem condMinEntropy_le_log_card [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    condMinEntropy ν p ≤ Real.log M := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hlog := Real.log_le_log (inv_pos.mpr hM) (inv_card_le_condMaxProb ν hp)
  rw [Real.log_inv] at hlog
  rw [condMinEntropy_def]
  linarith

/-- Maximal leakage information `I_∞(K; Y) = log M - H_∞(K|Y)` is nonnegative. -/
theorem maxLeakageInfo_nonneg [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    0 ≤ maxLeakageInfo ν p := by
  rw [maxLeakageInfo_def]
  linarith [condMinEntropy_le_log_card ν hp]

/-- For `α > 0`, Arimoto conditional Rényi entropy `H_α(X|Y)` is nonnegative. -/
theorem condRenyiEntropy_nonneg (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {α : ℝ} (hα : 0 < α) :
    0 ≤ condRenyiEntropy α ν p := by
  by_cases h1 : α = 1
  · subst h1; simpa using condShannonEntropy_nonneg ν p
  · have hpt : ∀ y : Y,
        Real.exp (((1 - α) / α) * renyiEntropy α (p y)) = renyiNorm α (p y) :=
      fun y ↦ exp_one_sub_div_mul_renyiEntropy hα h1 (p y)
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hcoeff : 0 < (1 - α) / α := div_pos (sub_pos.mpr hlt) hα
      have hK : 1 ≤ condRenyiNorm α ν p := by
        rw [condRenyiNorm_def]
        calc (1 : ℝ) = ∫ _y, (1 : ℝ) ∂ν := by simp
          _ ≤ ∫ y, renyiNorm α (p y) ∂ν := by
              refine integral_mono (integrable_const 1) (hp.integrable_renyiNorm hα) fun y ↦ ?_
              rw [← hpt y]
              conv_lhs => rw [← Real.exp_zero]
              exact Real.exp_le_exp.mpr
                (mul_nonneg hcoeff.le (renyiEntropy_nonneg hα (p y)))
      rw [condRenyiEntropy_of_ne_one h1]
      exact mul_nonneg (neg_pos.mpr (holderConj_neg_of_lt_one hα hlt)).le (Real.log_nonneg hK)
    · have hcoeff : (1 - α) / α < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hgt) hα
      have hK : condRenyiNorm α ν p ≤ 1 := by
        rw [condRenyiNorm_def]
        calc ∫ y, renyiNorm α (p y) ∂ν ≤ ∫ _y, (1 : ℝ) ∂ν := by
              refine integral_mono (hp.integrable_renyiNorm hα) (integrable_const 1) fun y ↦ ?_
              rw [← hpt y]
              conv_rhs => rw [← Real.exp_zero]
              exact Real.exp_le_exp.mpr
                (mul_nonpos_of_nonpos_of_nonneg hcoeff.le (renyiEntropy_nonneg hα (p y)))
          _ = 1 := by simp
      rw [condRenyiEntropy_of_ne_one h1]
      exact mul_nonneg_of_nonpos_of_nonpos
        (neg_lt_zero.mpr (holderConj_pos_of_one_lt hgt)).le
        (Real.log_nonpos (condRenyiNorm_pos ν hp hα).le hK)

/-- Conditional Shannon entropy equals `log M` if and only if `p y` is uniform `ν`-a.e. -/
theorem condShannonEntropy_eq_log_card_iff [NeZero M] (ν : Measure Y) [IsProbabilityMeasure ν]
    {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) :
    condShannonEntropy ν p = Real.log M ↔ ∀ᵐ y ∂ν, p y = PMF.uniformFintype (Fin M) := by
  refine ⟨fun h ↦ ?_, fun hae ↦ ?_⟩
  · have hint : Integrable (fun y ↦ Real.log M - shannonEntropy (p y)) ν :=
      (integrable_const _).sub hp.integrable_shannonEntropy
    have hnn : ∀ᵐ y ∂ν, 0 ≤ Real.log M - shannonEntropy (p y) :=
      Filter.Eventually.of_forall fun y ↦ sub_nonneg.mpr (shannonEntropy_le_log_card (p y))
    have hzero : ∫ y, (Real.log M - shannonEntropy (p y)) ∂ν = 0 := by
      rw [integral_sub (integrable_const _) hp.integrable_shannonEntropy,
        integral_const, probReal_univ, one_smul, ← condShannonEntropy_def, h, sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero] with y hy
    dsimp at hy
    exact (shannonEntropy_eq_log_card_iff (p y)).mp (by linarith)
  · rw [condShannonEntropy_def]
    calc ∫ y, shannonEntropy (p y) ∂ν = ∫ _y, Real.log M ∂ν :=
          integral_congr_ae (by filter_upwards [hae] with y hy; rw [hy,
            shannonEntropy_uniformFintype])
      _ = Real.log M := by simp

/-- If `H(X|Y) = log M`, then `G_ρ(X|Y) = G_ρ(M)` for every `ρ ≥ 0`. -/
theorem condGuessingEntropy_eq_uniform_of_condShannonEntropy_eq [NeZero M] (ν : Measure Y)
    [IsProbabilityMeasure ν] {p : Y → PMF (Fin M)} (hp : IsMeasurablePosterior p) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hH : condShannonEntropy ν p = Real.log M) :
    condGuessingEntropy ρ ν p = uniformGuessingEntropy ρ M := by
  have hae := (condShannonEntropy_eq_log_card_iff ν hp).mp hH
  rw [condGuessingEntropy_def]
  calc ∫ y, guessingEntropy ρ (p y) ∂ν = ∫ _y, uniformGuessingEntropy ρ M ∂ν :=
        integral_congr_ae (by
          filter_upwards [hae] with y hy
          rw [hy, guessingEntropy_uniformFintype hρ])
    _ = uniformGuessingEntropy ρ M := by simp

/-- Canonical Markov kernel `Y ↝ Fin M` induced by a measurable posterior family `p`. -/
def posteriorKernel (p : Y → PMF (Fin M)) (hp : IsMeasurablePosterior p) :
    Kernel Y (Fin M) :=
  Kernel.mk (fun y ↦ (p y).toMeasure) (by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hsum : (fun y ↦ (p y).toMeasure s) =
        fun y ↦ ∑ i : Fin M, if i ∈ s then ENNReal.ofReal (prob (p y) i) else 0 := by
      ext y
      rw [PMF.toMeasure_apply_fintype]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ s <;> simp [hi, ENNReal.ofReal_toReal ((p y).apply_ne_top i)]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte]
      exact ENNReal.measurable_ofReal.comp (hp i)
    · simp only [hi, ↓reduceIte]
      exact measurable_const)

/-- Pointwise evaluation of `posteriorKernel p hp` at `y : Y`. -/
@[simp, grind =]
theorem posteriorKernel_apply (p : Y → PMF (Fin M)) (hp : IsMeasurablePosterior p) (y : Y) :
    posteriorKernel p hp y = (p y).toMeasure := by
  rw [posteriorKernel, Kernel.coe_mk]

/-- `posteriorKernel p hp` is a Markov kernel. -/
instance isMarkovKernel_posteriorKernel (p : Y → PMF (Fin M)) (hp : IsMeasurablePosterior p) :
    IsMarkovKernel (posteriorKernel p hp) :=
  ⟨fun y ↦ by rw [posteriorKernel_apply]; infer_instance⟩

/-- Joint probability measure `ν ⊗ₘ posteriorKernel p hp` on `Y × Fin M` induced by a marginal
probability measure `ν` on `Y` and a measurable posterior `p : Y → PMF (Fin M)`. -/
def jointMeasure (ν : Measure Y) (p : Y → PMF (Fin M)) (hp : IsMeasurablePosterior p) :
    Measure (Y × Fin M) :=
  ν ⊗ₘ posteriorKernel p hp

/-- Definitional unfolding of `jointMeasure`. -/
lemma jointMeasure_def (ν : Measure Y) (p : Y → PMF (Fin M)) (hp : IsMeasurablePosterior p) :
    jointMeasure ν p hp = ν ⊗ₘ posteriorKernel p hp := by
  rw [jointMeasure]

/-- Under a probability measure `ν`, `jointMeasure ν p hp` is a probability measure. -/
instance isProbabilityMeasure_jointMeasure (ν : Measure Y) [IsProbabilityMeasure ν]
    (p : Y → PMF (Fin M)) (hp : IsMeasurablePosterior p) :
    IsProbabilityMeasure (jointMeasure ν p hp) := by
  rw [jointMeasure_def]; infer_instance

/-- Under `jointMeasure ν p hp`, the conditional distribution of the secret `Prod.snd` given the
observation `Prod.fst` is `posteriorKernel p hp`. -/
theorem hasCondDistrib_jointMeasure (ν : Measure Y) [IsProbabilityMeasure ν]
    (p : Y → PMF (Fin M)) (hp : IsMeasurablePosterior p) :
    HasCondDistrib Prod.snd Prod.fst (posteriorKernel p hp) (jointMeasure ν p hp) := by
  refine ⟨by measurability, ?_⟩
  have hfst : Measure.map Prod.fst (ν ⊗ₘ posteriorKernel p hp) = ν :=
    Measure.fst_compProd (μ := ν) (κ := posteriorKernel p hp)
  rw [jointMeasure_def, hfst]
  exact Measure.map_id

end ConditionalEntropies

end Papers.arxiv_2401_17057

end

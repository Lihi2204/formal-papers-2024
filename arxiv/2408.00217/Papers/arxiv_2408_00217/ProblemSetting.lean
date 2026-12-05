module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Zhiying Wang, "Load
   Balancing in Federated Learning", arXiv:2408.00217 (v1), https://arxiv.org/abs/2408.00217v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Federated Learning Problem Setting, Age of Information, and Random Selection

This module formalizes Section II and the Random Selection analysis of
Section III of Javani and Wang, *Load Balancing in Federated Learning*
(`arXiv:2408.00217v1`):

1. **FedAvg equal-dataset weights**: when all `n` clients hold datasets of equal positive size,
   the FedAvg aggregation weight `|D_i| / ∑_j |D_j|` simplifies to `1 / n`.
2. **Age of Information (AoI) evolution**: the round-by-round AoI recurrence
   `A_i^{(t+1)} = (A_i^{(t)} + 1) * (1 - S_i^{(t)})` starting from `A_i^{(0)} = 0` for binary
   client selection indicators `S_i^{(t)} ∈ {0, 1}`, together with its exact reset and
   inter-selection interval characterization (`ageEvolution`,
   `ageEvolution_add_one_of_first_return`).
3. **Random selection baseline**: modeling the inter-selection round count `X ∈ {1, 2, ...}`
   under uniform random selection (`p = k / n`) by pushing forward Mathlib's `geometricMeasure p`
   along `(· + 1)`, proving the shifted geometric mass formula `P(X = x) = p (1 - p)^{x - 1}`,
   mean `E[X] = n / k`, and variance `Var[X] = n (n - k) / k^2` via
   `TauCeti.Probability.Distributions.Geometric.Basic`.

## Main declarations

* `Papers.arxiv_2408_00217.fedAvgEqualWeight_eq_inv`: equal-dataset FedAvg weight simplification.
* `Papers.arxiv_2408_00217.ageEvolution`, `Papers.arxiv_2408_00217.ageEvolutionNat`,
  `Papers.arxiv_2408_00217.ageEvolution_add_one_of_first_return`: AoI recurrence and return-gap
  identity.
* `Papers.arxiv_2408_00217.randomSelectionParam`,
  `Papers.arxiv_2408_00217.randomSelectionShiftedLaw`,
  `Papers.arxiv_2408_00217.randomSelection_pmf`,
  `Papers.arxiv_2408_00217.randomSelection_mean`,
  `Papers.arxiv_2408_00217.randomSelection_variance`.

## Source correspondence

* `globecom2024.tex` (`arXiv:2408.00217v1`):
  * Section II, Eq. (1): `fedAvgEqualWeight_eq_inv`.
  * Section II, Eq. (3): `ageEvolution`, `ageEvolution_zero`,
    `ageEvolution_succ`, `ageEvolution_of_selected`, `ageEvolution_of_not_selected`,
    `ageEvolution_add_one_of_first_return`.
  * Section III (`\label{sec:selection}`, Random Selection), Eqs. (4)–(6):
    `randomSelectionParam`, `randomSelectionShiftedLaw`, `randomSelection_pmf`,
    `randomSelection_mean`, `randomSelection_variance`, `randomSelection_variance_alt`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_00217

/-! ### 1. FedAvg Equal-Dataset Weights -/

section FedAvg

/-- In the FedAvg global objective `\sum_{i=1}^n \frac{|D_i|}{\sum_j |D_j|} L_i`, when all `n`
clients have local datasets of equal positive size `d > 0`, every client weight equals `1 / n`. -/
theorem fedAvgEqualWeight_eq_inv {n : ℕ} (hn : 0 < n) {d : ℕ} (hd : 0 < d) :
    (d : ℝ) / (∑ _i ∈ Finset.range n, (d : ℝ)) = 1 / (n : ℝ) := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp

end FedAvg

/-! ### 2. Age of Information (AoI) Evolution -/

section AgeOfInformation

/-- Real-valued Age of Information (AoI) sequence `A^{(t)}` for a client with selection indicator
sequence `s : ℕ → ℝ`, defined by `A^{(0)} = 0` and `A^{(t + 1)} = (A^{(t)} + 1) * (1 - s t)`. -/
def ageEvolution (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (ageEvolution s t + 1) * (1 - s t)

/-- Definitional equation for `ageEvolution`. -/
theorem ageEvolution_def (s : ℕ → ℝ) :
    ageEvolution s = Nat.rec 0 (fun t ih ↦ (ih + 1) * (1 - s t)) := by
  ext t
  induction t with
  | zero => rfl
  | succ t ih => simp [ageEvolution, ih]

/-- Initial AoI is zero: `A^{(0)} = 0`. -/
@[simp]
theorem ageEvolution_zero (s : ℕ → ℝ) : ageEvolution s 0 = 0 := rfl

/-- One-step AoI recurrence: `A^{(t + 1)} = (A^{(t)} + 1) * (1 - s t)`. -/
@[simp]
theorem ageEvolution_succ (s : ℕ → ℝ) (t : ℕ) :
    ageEvolution s (t + 1) = (ageEvolution s t + 1) * (1 - s t) := rfl

/-- When the client is selected at round `t` (`s t = 1`), its AoI resets to `0` at round `t + 1`. -/
theorem ageEvolution_of_selected {s : ℕ → ℝ} {t : ℕ} (hs : s t = 1) :
    ageEvolution s (t + 1) = 0 := by
  simp [hs]

/-- When the client is not selected at round `t` (`s t = 0`), its AoI increments by `1`. -/
theorem ageEvolution_of_not_selected {s : ℕ → ℝ} {t : ℕ} (hs : s t = 0) :
    ageEvolution s (t + 1) = ageEvolution s t + 1 := by
  simp [hs]

/-- For binary selection indicators `s t ∈ {0, 1}`, the AoI remains nonnegative at every round. -/
theorem ageEvolution_nonneg {s : ℕ → ℝ} (hs : ∀ t, s t = 0 ∨ s t = 1) (t : ℕ) :
    0 ≤ ageEvolution s t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases hs t with h0 | h1
    · rw [ageEvolution_of_not_selected h0]
      linarith
    · rw [ageEvolution_of_selected h1]

/-- Natural-number AoI evolution for Boolean selection indicators `sel : ℕ → Bool`. -/
def ageEvolutionNat (sel : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if sel t then 0 else ageEvolutionNat sel t + 1

@[simp]
theorem ageEvolutionNat_zero (sel : ℕ → Bool) : ageEvolutionNat sel 0 = 0 := rfl

@[simp]
theorem ageEvolutionNat_succ (sel : ℕ → Bool) (t : ℕ) :
    ageEvolutionNat sel (t + 1) = if sel t then 0 else ageEvolutionNat sel t + 1 := rfl

/-- `ageEvolution` agrees with `ageEvolutionNat` when `s t = if sel t then 1 else 0`. -/
theorem ageEvolution_eq_natCast (sel : ℕ → Bool) (t : ℕ) :
    ageEvolution (fun r ↦ if sel r then 1 else 0) t = (ageEvolutionNat sel t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    cases h : sel t <;> simp [ih, h]

/-- If a client is selected at round `t₀` and is not selected during rounds `t₀ + 1, ..., t₀ + r`
(for `r ≥ 0`), then its AoI right before round `t₀ + r + 1` equals `r`, so `A^{(t₀ + r + 1)} + 1`
equals the inter-selection return gap `r + 1`. -/
theorem ageEvolution_add_one_of_first_return {s : ℕ → ℝ} {t₀ : ℕ}
    (hs₀ : s t₀ = 1) (r : ℕ) (hmiss : ∀ j < r, s (t₀ + 1 + j) = 0) :
    ageEvolution s (t₀ + 1 + r) + 1 = (r : ℝ) + 1 := by
  suffices h : ageEvolution s (t₀ + 1 + r) = (r : ℝ) by linarith
  induction r with
  | zero =>
    simpa using ageEvolution_of_selected hs₀
  | succ r ih =>
    have hprev := ih (fun j hj ↦ hmiss j (Nat.lt_succ_of_lt hj))
    have hcur := hmiss r (Nat.lt_succ_self r)
    have hstep : t₀ + 1 + (r + 1) = (t₀ + 1 + r) + 1 := by omega
    rw [hstep, ageEvolution_of_not_selected hcur, hprev]
    push_cast
    ring

end AgeOfInformation

/-! ### 3. Random Selection Policy (Shifted Geometric Load Metric) -/

section RandomSelection

noncomputable section

/-- Per-round selection probability `p = k / n ∈ [0, 1]` as a `unitInterval` element
for `0 < k ≤ n`. -/
def randomSelectionParam (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : unitInterval :=
  ⟨(k : ℝ) / (n : ℝ), by
    have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkn)
    refine ⟨div_nonneg (Nat.cast_nonneg k) hn.le, ?_⟩
    rw [div_le_one hn]
    exact Nat.cast_le.mpr hkn⟩

@[simp]
theorem coe_randomSelectionParam (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ((randomSelectionParam n k hk hkn : unitInterval) : ℝ) = (k : ℝ) / (n : ℝ) := rfl

theorem randomSelectionParam_ne_zero (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    randomSelectionParam n k hk hkn ≠ 0 := by
  intro h
  have hval : ((randomSelectionParam n k hk hkn : unitInterval) : ℝ) = 0 :=
    congrArg Subtype.val h
  simp only [coe_randomSelectionParam] at hval
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hk hkn).ne'
  exact div_ne_zero hk0 hn0 hval

/-- The law of the inter-selection round count `X ∈ {1, 2, ...}` under uniform random selection
of `k` out of `n` clients (`p = k / n`), obtained by pushing forward Mathlib's `geometricMeasure p`
(which counts failures before first selection) along `(· + 1)`. -/
def randomSelectionShiftedLaw (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : Measure ℕ :=
  (geometricMeasure (randomSelectionParam n k hk hkn)).map (· + 1)

instance isProbabilityMeasure_randomSelectionShiftedLaw
    (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    IsProbabilityMeasure (randomSelectionShiftedLaw n k hk hkn) := by
  unfold randomSelectionShiftedLaw
  infer_instance

/-- Exact probability mass function of `X` under random selection:
`P(X = x) = (k / n) * (1 - k / n)^(x - 1)` for every `x ≥ 1`. -/
theorem randomSelection_pmf (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) {x : ℕ} (hx : 1 ≤ x) :
    (randomSelectionShiftedLaw n k hk hkn).real {x} =
      ((k : ℝ) / (n : ℝ)) * (1 - (k : ℝ) / (n : ℝ)) ^ (x - 1) := by
  rw [randomSelectionShiftedLaw, measureReal_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)]
  have hpre : (fun m : ℕ ↦ m + 1) ⁻¹' {x} = {x - 1} := by
    ext m
    simp only [mem_preimage, mem_singleton_iff]
    omega
  rw [hpre, ← measureReal_def,
    geometricMeasure_real_singleton (randomSelectionParam_ne_zero n k hk hkn) (x - 1),
    coe_randomSelectionParam, mul_comm]

/-- Under random selection, `E[X] = n / k`. -/
theorem randomSelection_mean (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ∫ x : ℕ, (x : ℝ) ∂(randomSelectionShiftedLaw n k hk hkn) = (n : ℝ) / (k : ℝ) := by
  set p := randomSelectionParam n k hk hkn
  have hmap :
      ∫ x : ℕ, (x : ℝ) ∂((geometricMeasure p).map (· + 1)) =
        ∫ m : ℕ, ((m : ℝ) + 1) ∂(geometricMeasure p) := by
    rw [integral_map (Measurable.of_discrete.aemeasurable)
      (Measurable.of_discrete.aestronglyMeasurable)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
    push_cast
    rfl
  rw [randomSelectionShiftedLaw, hmap]
  have hint_id :
      ∫ m : ℕ, (m : ℝ) ∂(geometricMeasure p) = (1 - (p : ℝ)) / (p : ℝ) := by
    have h1 :
        ∫ x : ℝ, id x ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) =
          (1 - (p : ℝ)) / (p : ℝ) :=
      TauCeti.Probability.integral_id_map_cast_geometricMeasure (p := p)
    rw [integral_map (Measurable.of_discrete.aemeasurable) aestronglyMeasurable_id] at h1
    simpa [id_def] using h1
  rw [integral_add TauCeti.Probability.integrable_cast_geometricMeasure (integrable_const 1),
    hint_id, integral_const]
  simp only [probReal_univ, one_smul]
  dsimp [p]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hk hkn).ne'
  field_simp
  ring

/-- Under random selection, `Var[X] = n (n - k) / k^2`. -/
theorem randomSelection_variance (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    variance (Nat.cast : ℕ → ℝ) (randomSelectionShiftedLaw n k hk hkn) =
      (n : ℝ) * ((n : ℝ) - (k : ℝ)) / (k : ℝ) ^ 2 := by
  set p := randomSelectionParam n k hk hkn
  have hcast :
      (randomSelectionShiftedLaw n k hk hkn).map (Nat.cast : ℕ → ℝ) =
        ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)).map (fun y : ℝ ↦ y + 1) := by
    rw [randomSelectionShiftedLaw,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map (measurable_id'.add_const 1) Measurable.of_discrete]
    congr 1 with m
    simp
  have hvar_eq :
      variance (Nat.cast : ℕ → ℝ) (randomSelectionShiftedLaw n k hk hkn) =
        variance (fun y : ℝ ↦ y + 1) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
    rw [← variance_id_map (Measurable.of_discrete.aemeasurable), hcast,
      ← variance_id_map (measurable_id'.add_const 1).aemeasurable]
  have hvar_id :
      variance (fun y : ℝ ↦ y) ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) =
        (1 - (p : ℝ)) / (p : ℝ) ^ 2 :=
    TauCeti.Probability.variance_id_map_cast_geometricMeasure (p := p)
  rw [hvar_eq, variance_add_const (X := fun y : ℝ ↦ y) aestronglyMeasurable_id 1, hvar_id]
  dsimp [p]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le hk hkn).ne'
  field_simp

/-- Equivalent factored form of the random selection variance: `(n / k) * (n / k - 1)`. -/
theorem randomSelection_variance_alt (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    variance (Nat.cast : ℕ → ℝ) (randomSelectionShiftedLaw n k hk hkn) =
      ((n : ℝ) / (k : ℝ)) * ((n : ℝ) / (k : ℝ) - 1) := by
  rw [randomSelection_variance n k hk hkn]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp

end

end RandomSelection

end Papers.arxiv_2408_00217

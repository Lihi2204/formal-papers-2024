module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Morris Approximate Counter Chains and Euler `q`-Series Expectation Formula

Formalization of the infinite-state and finite-state (clamped/absorbing) Morris approximate counter
Markov chains (`morrisStep`, `flajoletDist`, `morrisDist`, `truncMorrisStep`, `truncMorrisDist`),
exact small-`m` expected values (`flajoletMean_one`, `morrisMean_one`, `morrisMean_two`), and
Flajolet's exact `q`-series expectation identity (`flajoletMean_eq_sum`) together with the Euler
pentagonal/Lambert-series identity (`tsum_one_sub_qProdInf_div_qProd`) used in
Tomer Berg, Or Ordentlich, and Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual
Information* (`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

* **Morris counter chains**:
  `Papers.arxiv_2406_06312.morrisStep`,
  `Papers.arxiv_2406_06312.flajoletDist`,
  `Papers.arxiv_2406_06312.flajoletMean`,
  `Papers.arxiv_2406_06312.morrisDist`,
  `Papers.arxiv_2406_06312.morrisMean`,
  `Papers.arxiv_2406_06312.morrisDist_eq_flajoletDist_succ`,
  `Papers.arxiv_2406_06312.truncMorrisStep`,
  `Papers.arxiv_2406_06312.truncMorrisDist`,
  `Papers.arxiv_2406_06312.truncMorrisDist_eq_map_flajoletDist`,
  `Papers.arxiv_2406_06312.truncMorrisDist_apply_lt`.
* **Exact small-`m` values and `q`-series**:
  `Papers.arxiv_2406_06312.flajoletMean_one`,
  `Papers.arxiv_2406_06312.morrisMean_one`,
  `Papers.arxiv_2406_06312.morrisMean_two`,
  `Papers.arxiv_2406_06312.qProd`,
  `Papers.arxiv_2406_06312.qProdInf`,
  `Papers.arxiv_2406_06312.flajoletMean_eq_sum`,
  `Papers.arxiv_2406_06312.tsum_one_sub_qProdInf_div_qProd`.
-/

public section

noncomputable section

open scoped ENNReal NNReal BigOperators

open Filter MeasureTheory Topology

namespace Papers.arxiv_2406_06312

section MorrisChains

/-- One increment transition of the infinite-state Morris counter from state `s : ℕ`:
moves to `s + 1` with probability `2 ^ (-s)` and remains at `s` with probability `1 - 2 ^ (-s)`. -/
def morrisStep (s : ℕ) : PMF ℕ :=
  PMF.ofFinset
    (fun k => if k = s + 1 then ((2 : ℝ≥0∞) ^ s)⁻¹
      else if k = s then 1 - ((2 : ℝ≥0∞) ^ s)⁻¹ else 0)
    {s, s + 1}
    (by
      rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self s))]
      have hle : ((2 : ℝ≥0∞) ^ s)⁻¹ ≤ 1 := by
        rw [ENNReal.inv_le_one]; exact one_le_pow₀ (by norm_num)
      simp [tsub_add_cancel_of_le hle])
    (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2])

theorem morrisStep_def (s : ℕ) :
    morrisStep s =
      PMF.ofFinset
        (fun k => if k = s + 1 then ((2 : ℝ≥0∞) ^ s)⁻¹
          else if k = s then 1 - ((2 : ℝ≥0∞) ^ s)⁻¹ else 0)
        {s, s + 1}
        (by
          rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self s))]
          have hle : ((2 : ℝ≥0∞) ^ s)⁻¹ ≤ 1 := by
            rw [ENNReal.inv_le_one]; exact one_le_pow₀ (by norm_num)
          simp [tsub_add_cancel_of_le hle])
        (by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hk.1, hk.2]) := by rfl

@[simp, grind =]
theorem morrisStep_apply (s k : ℕ) :
    morrisStep s k = if k = s + 1 then ((2 : ℝ≥0∞) ^ s)⁻¹
      else if k = s then 1 - ((2 : ℝ≥0∞) ^ s)⁻¹ else 0 := by rfl

@[simp]
theorem morrisStep_zero : morrisStep 0 = PMF.pure 1 := by
  ext k
  rcases eq_or_ne k 1 with rfl | hk1 <;> simp_all [PMF.pure_apply]

/-- Distribution of Flajolet's `0`-started Morris counter after `m` increments. -/
def flajoletDist : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | m + 1 => (flajoletDist m).bind morrisStep

@[simp]
theorem flajoletDist_zero : flajoletDist 0 = PMF.pure 0 := by rfl

@[simp]
theorem flajoletDist_succ (m : ℕ) : flajoletDist (m + 1) = (flajoletDist m).bind morrisStep := by
  rfl

/-- Expected state of Flajolet's `0`-started Morris counter after `m` increments. -/
def flajoletMean (m : ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (flajoletDist m k).toReal

theorem flajoletMean_def (m : ℕ) :
    flajoletMean m = ∑' k : ℕ, (k : ℝ) * (flajoletDist m k).toReal := by rfl

/-- Distribution of the `1`-started Morris counter after `m` increments. -/
def morrisDist : ℕ → PMF ℕ
  | 0 => PMF.pure 1
  | m + 1 => (morrisDist m).bind morrisStep

@[simp]
theorem morrisDist_zero : morrisDist 0 = PMF.pure 1 := by rfl

@[simp]
theorem morrisDist_succ (m : ℕ) : morrisDist (m + 1) = (morrisDist m).bind morrisStep := by rfl

/-- Expected state of the `1`-started Morris counter after `m` increments. -/
def morrisMean (m : ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (morrisDist m k).toReal

theorem morrisMean_def (m : ℕ) :
    morrisMean m = ∑' k : ℕ, (k : ℝ) * (morrisDist m k).toReal := by rfl

@[grind =]
theorem morrisDist_eq_flajoletDist_succ (m : ℕ) : morrisDist m = flajoletDist (m + 1) := by
  induction m with
  | zero => simp [flajoletDist_succ, morrisDist_zero]
  | succ m ih => rw [morrisDist_succ, ih, ← flajoletDist_succ]

@[simp, grind =]
theorem morrisMean_eq_flajoletMean_succ (m : ℕ) : morrisMean m = flajoletMean (m + 1) := by
  simp only [morrisMean_def, flajoletMean_def, morrisDist_eq_flajoletDist_succ]

/-- One increment transition of a `C`-state Morris counter on `Fin C`, absorbing at `C - 1`. -/
def truncMorrisStep (C : ℕ) (s : Fin C) : PMF (Fin C) :=
  if h : s.val + 1 < C then
    PMF.ofFinset
      (fun k : Fin C =>
        if k = ⟨s.val + 1, h⟩ then ((2 : ℝ≥0∞) ^ s.val)⁻¹
        else if k = s then 1 - ((2 : ℝ≥0∞) ^ s.val)⁻¹ else 0)
      {s, ⟨s.val + 1, h⟩}
      (by
        have hne : s ≠ ⟨s.val + 1, h⟩ := by
          intro heq; have hv := congrArg Fin.val heq; dsimp at hv; omega
        rw [Finset.sum_pair hne]
        have hle : ((2 : ℝ≥0∞) ^ s.val)⁻¹ ≤ 1 := by
          rw [ENNReal.inv_le_one]; exact one_le_pow₀ (by norm_num)
        simp only [hne, ↓reduceIte]
        exact tsub_add_cancel_of_le hle)
      (by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [hk.1, hk.2])
  else PMF.pure s

@[simp, grind =]
theorem truncMorrisStep_apply (C : ℕ) (s k : Fin C) :
    truncMorrisStep C s k =
      if h : s.val + 1 < C then
        if k = ⟨s.val + 1, h⟩ then ((2 : ℝ≥0∞) ^ s.val)⁻¹
        else if k = s then 1 - ((2 : ℝ≥0∞) ^ s.val)⁻¹ else 0
      else if k = s then 1 else 0 := by
  unfold truncMorrisStep
  by_cases h : s.val + 1 < C
  · simp only [h, ↓reduceDIte, PMF.ofFinset_apply]
  · simp only [h, ↓reduceDIte, PMF.pure_apply]
    convert rfl

/-- Distribution of the `C`-state truncated Morris counter after `m` increments starting from `0`.
-/
def truncMorrisDist (C : ℕ) [NeZero C] : ℕ → PMF (Fin C)
  | 0 => PMF.pure 0
  | m + 1 => (truncMorrisDist C m).bind (truncMorrisStep C)

@[simp]
theorem truncMorrisDist_zero (C : ℕ) [NeZero C] : truncMorrisDist C 0 = PMF.pure 0 := by rfl

@[simp]
theorem truncMorrisDist_succ (C : ℕ) [NeZero C] (m : ℕ) :
    truncMorrisDist C (m + 1) = (truncMorrisDist C m).bind (truncMorrisStep C) := by rfl

private def truncClamp (C : ℕ) [NeZero C] (k : ℕ) : Fin C :=
  ⟨min k (C - 1), Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos C) one_pos)⟩

private theorem morrisStep_map_truncClamp (C : ℕ) [NeZero C] (s : ℕ) :
    (morrisStep s).map (truncClamp C) = truncMorrisStep C (truncClamp C s) := by
  ext k
  rw [PMF.map_apply, truncMorrisStep_apply, tsum_eq_sum (s := {s, s + 1}) (fun a ha => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [morrisStep_apply, ha.1, ha.2]), Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self s))]
  simp only [morrisStep_apply, Nat.ne_of_lt (Nat.lt_succ_self s), ↓reduceIte]
  by_cases hs : s + 1 < C
  · have hcs : (truncClamp C s).val + 1 < C := by change min s (C - 1) + 1 < C; omega
    have hs_eq : min s (C - 1) = s := Nat.min_eq_left (by omega)
    have hsucc_eq : min (s + 1) (C - 1) = s + 1 := Nat.min_eq_left (by omega)
    have hnext : (⟨(truncClamp C s).val + 1, hcs⟩ : Fin C) = truncClamp C (s + 1) := by
      ext; simp [truncClamp, hs_eq, hsucc_eq]
    have hne : truncClamp C s ≠ truncClamp C (s + 1) := by
      intro h; have hv := congrArg Fin.val h; simp [truncClamp, hs_eq, hsucc_eq] at hv
    simp only [hcs, ↓reduceDIte, hnext]
    rw [show (truncClamp C s).val = s from hs_eq]
    by_cases h1 : k = truncClamp C (s + 1)
    · subst h1
      have hne' : truncClamp C (s + 1) ≠ truncClamp C s := hne.symm
      simp only [hne', ↓reduceIte, zero_add]
    · simp only [h1, ↓reduceIte, add_zero]
  · have hcs : ¬ ((truncClamp C s).val + 1 < C) := by
      change ¬ (min s (C - 1) + 1 < C); have := NeZero.pos C; omega
    have hsame : truncClamp C (s + 1) = truncClamp C s := by
      ext; simp only [truncClamp]; have := NeZero.pos C; omega
    simp only [hcs, ↓reduceDIte, hsame]
    by_cases hk : k = truncClamp C s
    · have hle : ((2 : ℝ≥0∞) ^ s)⁻¹ ≤ 1 := by
        rw [ENNReal.inv_le_one]; exact one_le_pow₀ (by norm_num)
      simp only [hk, ↓reduceIte, tsub_add_cancel_of_le hle]
    · simp only [hk, ↓reduceIte, add_zero]

theorem truncMorrisDist_eq_map_flajoletDist (C : ℕ) [NeZero C] (m : ℕ) :
    truncMorrisDist C m = (flajoletDist m).map (fun k =>
      ⟨min k (C - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos C) one_pos)⟩) := by
  change truncMorrisDist C m = (flajoletDist m).map (truncClamp C)
  induction m with
  | zero => rw [truncMorrisDist_zero, flajoletDist_zero, PMF.pure_map]; rfl
  | succ m ih =>
    rw [truncMorrisDist_succ, ih, flajoletDist_succ, PMF.map_bind, PMF.bind_map]
    congr 1; funext s; exact (morrisStep_map_truncClamp C s).symm

theorem truncMorrisDist_apply_lt (C : ℕ) [NeZero C] (m : ℕ) {k : Fin C}
    (hk : k.val + 1 < C) :
    truncMorrisDist C m k = flajoletDist m k.val := by
  rw [truncMorrisDist_eq_map_flajoletDist, PMF.map_apply,
    tsum_eq_sum (s := {k.val}) (fun a ha => by
      rw [Finset.mem_singleton] at ha
      have hne : k ≠ ⟨min a (C - 1),
          Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos C) one_pos)⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      simp only [hne, ↓reduceIte]),
    Finset.sum_singleton]
  have hmin : min k.val (C - 1) = k.val := Nat.min_eq_left (by omega)
  have heq : (⟨min k.val (C - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos C) one_pos)⟩ : Fin C) = k :=
    Fin.ext hmin
  simp only [heq, ↓reduceIte]

private theorem flajoletDist_eq_zero_of_lt {m k : ℕ} (hk : m < k) : flajoletDist m k = 0 := by
  induction m generalizing k with
  | zero => simp [flajoletDist_zero, PMF.pure_apply, show k ≠ 0 by omega]
  | succ m ih =>
    rw [flajoletDist_succ, PMF.bind_apply, tsum_eq_zero_iff]
    intro a
    by_cases ha : m < a
    · simp [ih ha]
    · have hk1 : k ≠ a + 1 := by omega
      have hk0 : k ≠ a := by omega
      simp [morrisStep_apply, hk1, hk0]

private theorem flajoletMean_eq_sum_range (m : ℕ) :
    flajoletMean m = ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (flajoletDist m k).toReal := by
  rw [flajoletMean_def, tsum_eq_sum]
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  rw [flajoletDist_eq_zero_of_lt (Nat.lt_of_succ_le hk), ENNReal.toReal_zero, mul_zero]

private theorem flajoletDist_one : flajoletDist 1 = PMF.pure 1 := by
  simp [flajoletDist_succ, flajoletDist_zero]

private theorem flajoletMean_zero : flajoletMean 0 = 0 := by simp [flajoletMean_eq_sum_range]

theorem flajoletMean_one : flajoletMean 1 = 1 := by
  simp [flajoletMean_eq_sum_range, Finset.sum_range_succ, PMF.pure_apply]

theorem morrisMean_one : morrisMean 1 = 3 / 2 := by
  rw [morrisMean_eq_flajoletMean_succ]
  have h2 : flajoletDist 2 = morrisStep 1 := by
    rw [flajoletDist_succ, flajoletDist_one, PMF.pure_bind]
  rw [flajoletMean_eq_sum_range, h2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [morrisStep_apply, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, ↓reduceIte,
    one_mul, pow_one]
  norm_num [ENNReal.toReal_sub_of_le, ENNReal.inv_le_one]

theorem morrisMean_two : morrisMean 2 = 15 / 8 := by
  rw [morrisMean_eq_flajoletMean_succ, flajoletMean_eq_sum_range]
  have h2 : flajoletDist 2 = morrisStep 1 := by
    rw [flajoletDist_succ, flajoletDist_one, PMF.pure_bind]
  have h3 (k : ℕ) : flajoletDist 3 k =
      ((2 : ℝ≥0∞) ^ 1)⁻¹ * morrisStep 2 k + (1 - ((2 : ℝ≥0∞) ^ 1)⁻¹) * morrisStep 1 k := by
    rw [flajoletDist_succ, PMF.bind_apply, h2, tsum_eq_sum (s := {1, 2})]
    · rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]; simp [morrisStep_apply, add_comm]
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [morrisStep_apply, ha.1, ha.2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    h3, morrisStep_apply]
  have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
  have hquarter : (((2 : ℝ≥0∞) ^ 2)⁻¹).toReal = 1 / 4 := by norm_num
  have h1m : (1 - (2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by
    rw [ENNReal.toReal_sub_of_le (by norm_num) (by simp)]; norm_num
  have h3m : (1 - ((2 : ℝ≥0∞) ^ 2)⁻¹).toReal = 3 / 4 := by
    rw [ENNReal.toReal_sub_of_le (by norm_num) (by simp)]; norm_num
  have hfin1 : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp
  have hfin2 : ((2 : ℝ≥0∞) ^ 2)⁻¹ ≠ ⊤ := by simp
  have hfin3 : 1 - (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.sub_ne_top (by simp)
  have hfin4 : 1 - ((2 : ℝ≥0∞) ^ 2)⁻¹ ≠ ⊤ := ENNReal.sub_ne_top (by simp)
  norm_num [ENNReal.toReal_add, ENNReal.toReal_mul, hfin1, hfin2, hfin3, hfin4,
    ENNReal.mul_ne_top, hhalf, hquarter, h1m, h3m]

end MorrisChains

section FlajoletQSeries

/-- Finite `q`-product `∏_{j=1}^n (1 - 2^{-j})`. -/
def qProd (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ)))

theorem qProd_def (n : ℕ) :
    qProd n = ∏ j ∈ Finset.range n, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) := by rfl

@[simp]
theorem qProd_zero : qProd 0 = 1 := by simp [qProd_def]

@[simp]
theorem qProd_succ (n : ℕ) :
    qProd (n + 1) = qProd n * (1 - (2 : ℝ) ^ (-(n + 1 : ℤ))) := by
  simp [qProd_def, Finset.prod_range_succ]

private theorem two_zpow_pos (k : ℤ) : 0 < (2 : ℝ) ^ k := by positivity

private theorem two_zpow_neg_succ (n : ℕ) :
    (2 : ℝ) ^ (-(n + 1 : ℤ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
  rw [show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]

private theorem two_zpow_le_one {k : ℤ} (hk : k ≤ 0) : (2 : ℝ) ^ k ≤ 1 :=
  zpow_le_one_of_nonpos₀ (by norm_num) hk

private theorem one_sub_two_zpow_pos (n : ℕ) : 0 < 1 - (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
  rw [two_zpow_neg_succ]
  have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos n)
  have : ((2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

theorem qProd_pos (n : ℕ) : 0 < qProd n := by
  induction n with
  | zero => simp
  | succ n ih => rw [qProd_succ]; exact mul_pos ih (one_sub_two_zpow_pos n)

private theorem qProd_antitone : Antitone qProd :=
  antitone_nat_of_succ_le fun n => by
    rw [qProd_succ]
    exact mul_le_of_le_one_right (qProd_pos n).le (by linarith [two_zpow_pos (-(n + 1 : ℤ))])

theorem qProd_lower_bound (n : ℕ) : 1 / 4 + 1 / (2 : ℝ) ^ (n + 1) ≤ qProd n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · norm_num [zpow_neg]
    · rw [qProd_succ, two_zpow_neg_succ, inv_eq_one_div]
      have hnonneg : 0 ≤ 1 - 1 / (2 : ℝ) ^ (n + 1) := by
        rw [sub_nonneg]; exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right ih hnonneg
      have hpow : (2 : ℝ) ^ (n + 2) * 2 ≤ (2 : ℝ) ^ (2 * n + 2) := by
        calc (2 : ℝ) ^ (n + 2) * 2 = (2 : ℝ) ^ (n + 3) := by ring
          _ ≤ (2 : ℝ) ^ (2 * n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have halg : (1 / 4 + 1 / (2 : ℝ) ^ (n + 1)) * (1 - 1 / (2 : ℝ) ^ (n + 1)) -
          (1 / 4 + 1 / (2 : ℝ) ^ (n + 2)) =
          1 / ((2 : ℝ) ^ (n + 2) * 2) - 1 / (2 : ℝ) ^ (2 * n + 2) := by
        have hp : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        rw [show (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) by ring,
          show (2 : ℝ) ^ (2 * n + 2) = ((2 : ℝ) ^ (n + 1)) ^ 2 by ring]
        field_simp; ring
      have hdiff : 0 ≤ (1 / 4 + 1 / (2 : ℝ) ^ (n + 1)) * (1 - 1 / (2 : ℝ) ^ (n + 1)) -
          (1 / 4 + 1 / (2 : ℝ) ^ (n + 2)) := by
        rw [halg, sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) hpow
      linarith

/-- Infinite `q`-product `∏_{j=1}^∞ (1 - 2^{-j})`. -/
def qProdInf : ℝ :=
  ⨅ n : ℕ, qProd n

theorem qProdInf_def : qProdInf = ⨅ n : ℕ, qProd n := by rfl

private theorem qProd_bddBelow : BddBelow (Set.range qProd) :=
  ⟨1 / 4, Set.forall_mem_range.mpr fun k => by
    linarith [qProd_lower_bound k, (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1))]⟩

private theorem one_fourth_le_qProdInf : 1 / 4 ≤ qProdInf :=
  le_ciInf fun k => by
    linarith [qProd_lower_bound k, (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1))]

theorem qProdInf_pos : 0 < qProdInf := by linarith [one_fourth_le_qProdInf]

theorem qProdInf_le (n : ℕ) : qProdInf ≤ qProd n := ciInf_le qProd_bddBelow n

private theorem tendsto_qProd : Tendsto qProd atTop (𝓝 qProdInf) :=
  tendsto_atTop_ciInf qProd_antitone qProd_bddBelow

theorem one_sub_qProdInf_div_qProd_le (n : ℕ) :
    1 - qProdInf / qProd n ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  have hsub (k : ℕ) :
      qProd n - qProd (n + k) ≤ qProd n * (2 : ℝ) ^ (-(n : ℤ)) * (1 - (2 : ℝ) ^ (-(k : ℤ))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : qProd (n + k) - qProd (n + (k + 1)) =
          qProd (n + k) * (2 : ℝ) ^ (-((n + k + 1 : ℕ) : ℤ)) := by
        rw [← add_assoc, qProd_succ, show -((n + k + 1 : ℕ) : ℤ) = -(↑(n + k) + 1) by omega]; ring
      have hpow : (2 : ℝ) ^ (-((n + k + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      have h1 : qProd (n + k) * (2 : ℝ) ^ (-((n + k + 1 : ℕ) : ℤ)) ≤
          qProd n * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [hpow]
        calc qProd (n + k) * ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
            ≤ qProd n * ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) := by
              gcongr; exact qProd_antitone (Nat.le_add_right n k)
          _ = _ := by ring
      have h2k : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [show (-(k : ℤ)) = 1 + (-((k + 1 : ℕ) : ℤ)) by omega, zpow_add₀ (by norm_num), zpow_one]
      linarith [show qProd n * (2 : ℝ) ^ (-(n : ℤ)) * (1 - (2 : ℝ) ^ (-(k : ℤ))) +
        qProd n * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
        qProd n * (2 : ℝ) ^ (-(n : ℤ)) * (1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) by rw [h2k]; ring]
  have hlim : Tendsto (fun k => qProd n - qProd (n + k)) atTop (𝓝 (qProd n - qProdInf)) := by
    simp_rw [add_comm n]
    exact tendsto_const_nhds.sub (tendsto_qProd.comp (tendsto_add_atTop_nat n))
  have hle : qProd n - qProdInf ≤ qProd n * (2 : ℝ) ^ (-(n : ℤ)) :=
    le_of_tendsto hlim (Eventually.of_forall fun k => (hsub k).trans
      (mul_le_of_le_one_right (mul_nonneg (qProd_pos n).le (two_zpow_pos _).le)
        (by linarith [two_zpow_pos (-(k : ℤ))])))
  have hq := qProd_pos n
  rw [one_sub_div hq.ne', div_le_iff₀ hq]; linarith

private def eulerQ (z : ℝ) : ℝ :=
  ∑' r : ℕ, z ^ r / qProd r

private theorem summable_eulerQ {z : ℝ} (hz : |z| < 1) :
    Summable (fun r : ℕ => z ^ r / qProd r) := by
  refine Summable.of_norm_bounded (g := fun r : ℕ => 4 * |z| ^ r)
    ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left 4) fun r => ?_
  rw [norm_div, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (qProd_pos r).le,
    div_le_iff₀ (qProd_pos r)]
  have hq : (1 / 4 : ℝ) ≤ qProd r := by
    linarith [qProd_lower_bound r, (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (r + 1))]
  nlinarith [pow_nonneg (abs_nonneg z) r]

private theorem eulerQ_func_eq {z : ℝ} (hz : |z| < 1) :
    (1 - z) * eulerQ z = eulerQ (z / 2) := by
  have hs := summable_eulerQ hz
  have hs2 := summable_eulerQ (z := z / 2) (by rw [abs_div, abs_two]; linarith)
  have hshift : (∑' r : ℕ, z ^ (r + 1) / qProd (r + 1)) = eulerQ z - 1 := by
    rw [eulerQ, hs.tsum_eq_zero_add]; simp
  have hshift2 : (∑' r : ℕ, (z / 2) ^ (r + 1) / qProd (r + 1)) = eulerQ (z / 2) - 1 := by
    rw [eulerQ, hs2.tsum_eq_zero_add]; simp
  have hmul : z * eulerQ z = ∑' r : ℕ, z ^ (r + 1) / qProd r := by
    rw [eulerQ, ← tsum_mul_left]; exact tsum_congr fun r => by rw [pow_succ', mul_div_assoc']
  have hs_shift : Summable (fun r : ℕ => z ^ (r + 1) / qProd (r + 1)) :=
    (summable_nat_add_iff 1).2 hs
  have hs_mul : Summable (fun r : ℕ => z ^ (r + 1) / qProd r) := by
    simpa only [pow_succ', mul_div_assoc'] using hs.mul_left z
  have hsub : eulerQ z - z * eulerQ z =
      1 + ∑' r : ℕ, z ^ (r + 1) * (1 / qProd (r + 1) - 1 / qProd r) := by
    rw [hmul, show eulerQ z = 1 + ∑' r : ℕ, z ^ (r + 1) / qProd (r + 1) by linarith,
      add_sub_assoc, ← hs_shift.tsum_sub hs_mul]
    congr 1; exact tsum_congr fun r => by ring
  have hdiff (r : ℕ) :
      z ^ (r + 1) * (1 / qProd (r + 1) - 1 / qProd r) = (z / 2) ^ (r + 1) / qProd (r + 1) := by
    have hq0 := (qProd_pos r).ne'
    have hq1 := (qProd_pos (r + 1)).ne'
    have h2pos : (2 : ℝ) ^ (r + 1) - 1 ≠ 0 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (r + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos r)
      linarith
    rw [qProd_succ, two_zpow_neg_succ, div_pow, inv_eq_one_div]
    field_simp; ring
  rw [sub_mul, one_mul, hsub]; simp_rw [hdiff, hshift2]; ring

private def eulerP (N : ℕ) (z : ℝ) : ℝ :=
  ∏ k ∈ Finset.range N, (1 - z * (2 : ℝ) ^ (-(k + 1 : ℤ)))

private theorem eulerP_succ (N : ℕ) (z : ℝ) :
    eulerP (N + 1) z = eulerP N z * (1 - z * (2 : ℝ) ^ (-(N + 1 : ℤ))) :=
  Finset.prod_range_succ _ N

private theorem eulerP_mul_eulerQ (N : ℕ) {z : ℝ} (hz : |z| < 1) :
    (1 - z) * eulerP N z * eulerQ z = eulerQ (z / (2 : ℝ) ^ (N + 1)) := by
  induction N with
  | zero => simp [eulerP, eulerQ_func_eq hz]
  | succ N ih =>
    have hzN : |z / (2 : ℝ) ^ (N + 1)| < 1 := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := pow_pos zero_lt_two _
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (N + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [abs_div, abs_of_pos hpow_pos]
      exact (div_le_self (abs_nonneg z) hpow_ge).trans_lt hz
    calc (1 - z) * eulerP (N + 1) z * eulerQ z
        = ((1 - z) * eulerP N z * eulerQ z) * (1 - z * (2 : ℝ) ^ (-(N + 1 : ℤ))) := by
          rw [eulerP_succ]; ring
      _ = (1 - z / (2 : ℝ) ^ (N + 1)) * eulerQ (z / (2 : ℝ) ^ (N + 1)) := by
          rw [ih, two_zpow_neg_succ, inv_eq_one_div]; ring
      _ = eulerQ (z / (2 : ℝ) ^ (N + 2)) := by
          rw [eulerQ_func_eq hzN, div_div, show (2 : ℝ) ^ (N + 1) * 2 = (2 : ℝ) ^ (N + 2) by ring]

private theorem tendsto_eulerQ_zero : Tendsto eulerQ (𝓝 0) (𝓝 1) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min (1 / 2) (ε / 16), lt_min (by norm_num) (by linarith), fun {z} hz => ?_⟩
  rw [Real.dist_eq, sub_zero] at hz
  rw [Real.dist_eq]
  have hz_half : |z| < 1 / 2 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_eps : |z| < ε / 16 := lt_of_lt_of_le hz (min_le_right _ _)
  have hz_one : |z| < 1 := lt_trans hz_half (by norm_num)
  have hs := summable_eulerQ hz_one
  have hs_shift : Summable (fun r : ℕ => z ^ (r + 1) / qProd (r + 1)) :=
    (summable_nat_add_iff 1).2 hs
  have hsub : eulerQ z - 1 = ∑' r : ℕ, z ^ (r + 1) / qProd (r + 1) := by
    rw [eulerQ, hs.tsum_eq_zero_add]; simp
  have hgeom : Summable (fun r : ℕ => 4 * |z| * |z| ^ r) :=
    (summable_geometric_of_lt_one (abs_nonneg z) hz_one).mul_left (4 * |z|)
  have hle : ∑' r : ℕ, ‖z ^ (r + 1) / qProd (r + 1)‖ ≤ ∑' r : ℕ, 4 * |z| * |z| ^ r := by
    refine hs_shift.norm.tsum_le_tsum (fun r => ?_) hgeom
    rw [norm_div, Real.norm_eq_abs, abs_pow, Real.norm_of_nonneg (qProd_pos (r + 1)).le,
      div_le_iff₀ (qProd_pos (r + 1)), pow_succ']
    have hq : (1 / 4 : ℝ) ≤ qProd (r + 1) := by
      linarith [qProd_lower_bound (r + 1), (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (r + 2))]
    have hp : 0 ≤ |z| * |z| ^ r := mul_nonneg (abs_nonneg z) (pow_nonneg (abs_nonneg z) r)
    calc |z| * |z| ^ r = 4 * |z| * |z| ^ r * (1 / 4) := by ring
      _ ≤ 4 * |z| * |z| ^ r * qProd (r + 1) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
  have hdiv : (1 - |z|)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hbound : ∑' r : ℕ, ‖z ^ (r + 1) / qProd (r + 1)‖ ≤ 8 * |z| := by
    refine hle.trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg z) hz_one]
    calc 4 * |z| * (1 - |z|)⁻¹ ≤ 4 * |z| * 2 :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 8 * |z| := by ring
  rw [hsub]
  have hnorm := norm_tsum_le_tsum_norm hs_shift.norm
  rw [Real.norm_eq_abs] at hnorm
  linarith

private theorem tendsto_div_pow_two_zero (z : ℝ) :
    Tendsto (fun N : ℕ => eulerQ (z / (2 : ℝ) ^ (N + 1))) atTop (𝓝 1) := by
  refine tendsto_eulerQ_zero.comp ?_
  have hhalf : Tendsto (fun N : ℕ => ((1 / 2 : ℝ) ^ (N + 1))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_add_atTop_nat 1)
  have hmul : Tendsto (fun N : ℕ => z * ((1 / 2 : ℝ) ^ (N + 1))) atTop (𝓝 0) := by
    simpa using hhalf.const_mul z
  refine hmul.congr fun N => ?_
  rw [one_div, inv_pow, div_eq_mul_inv]

private theorem eulerQ_two_zpow_neg {j : ℕ} (hj : 1 ≤ j) :
    (qProdInf / qProd (j - 1)) * eulerQ ((2 : ℝ) ^ (-(j : ℤ))) = 1 := by
  have hz : |(2 : ℝ) ^ (-(j : ℤ))| < 1 := by
    rw [abs_of_pos (two_zpow_pos _), zpow_neg, zpow_natCast, inv_lt_one_iff₀]
    right; exact one_lt_pow₀ (by norm_num) (by omega)
  have hprod (N : ℕ) :
      (1 - (2 : ℝ) ^ (-(j : ℤ))) * eulerP N ((2 : ℝ) ^ (-(j : ℤ))) =
      qProd (j + N) / qProd (j - 1) := by
    induction N with
    | zero =>
      simp only [eulerP, Finset.range_zero, Finset.prod_empty, mul_one, add_zero]
      rw [show j = (j - 1) + 1 by omega, qProd_succ, Nat.sub_add_cancel hj]
      have hj' : -(↑(j - 1) + 1 : ℤ) = -((j - 1 + 1 : ℕ) : ℤ) := by omega
      have hj'' : -((j - 1 + 1 : ℕ) : ℤ) = -(j : ℤ) := by congr 1; omega
      have hq := (qProd_pos (j - 1)).ne'
      rw [hj', hj'']; field_simp
    | succ N ih =>
      rw [eulerP_succ, ← mul_assoc, ih, show j + (N + 1) = (j + N) + 1 by omega, qProd_succ]
      have hpow : (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ (-(N + 1 : ℤ)) =
          (2 : ℝ) ^ (-(↑(j + N) + 1 : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; omega
      rw [hpow]; ring
  have heq (N : ℕ) : (qProd (j + N) / qProd (j - 1)) * eulerQ ((2 : ℝ) ^ (-(j : ℤ))) =
      eulerQ ((2 : ℝ) ^ (-(j : ℤ)) / (2 : ℝ) ^ (N + 1)) := by
    rw [← hprod N, eulerP_mul_eulerQ N hz]
  have hqadd : Tendsto (fun N => qProd (j + N)) atTop (𝓝 qProdInf) := by
    simp_rw [add_comm j]; exact tendsto_qProd.comp (tendsto_add_atTop_nat j)
  exact tendsto_nhds_unique ((hqadd.div_const _).mul_const _)
    ((tendsto_div_pow_two_zero _).congr fun N => (heq N).symm)

private def morrisMoment (m j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (-((j * k : ℕ) : ℤ)) * (flajoletDist m k).toReal

private theorem flajoletDist_succ_sum (m : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 2), f k * (flajoletDist (m + 1) k).toReal =
      ∑ s ∈ Finset.range (m + 1),
        ((2 : ℝ) ^ (-(s : ℤ)) * f (s + 1) + (1 - (2 : ℝ) ^ (-(s : ℤ))) * f s) *
          (flajoletDist m s).toReal := by
  have hstep (k : ℕ) : (flajoletDist (m + 1) k).toReal =
      ∑ s ∈ Finset.range (m + 1), (flajoletDist m s).toReal * (morrisStep s k).toReal := by
    rw [flajoletDist_succ, PMF.bind_apply, tsum_eq_sum (s := Finset.range (m + 1))]
    · rw [ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
      · exact fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    · intro s hs; rw [Finset.mem_range, not_lt] at hs; simp [flajoletDist_eq_zero_of_lt hs]
  simp_rw [hstep, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  have hsub :
      (∑ k ∈ Finset.range (m + 2), f k * ((flajoletDist m s).toReal * (morrisStep s k).toReal)) =
      (flajoletDist m s).toReal * ∑ k ∈ Finset.range (m + 2), f k * (morrisStep s k).toReal := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsub, mul_comm (flajoletDist m s).toReal]; congr 1
  rw [← Finset.sum_subset (s₁ := {s, s + 1}) (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)) (fun k _ hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [morrisStep_apply, hk.1, hk.2]), Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self s))]
  simp only [morrisStep_apply, ↓reduceIte, Nat.ne_of_lt (Nat.lt_succ_self s)]
  have hle : ((2 : ℝ≥0∞) ^ s)⁻¹ ≤ 1 := by rw [ENNReal.inv_le_one]; exact one_le_pow₀ (by norm_num)
  have h1 : (((2 : ℝ≥0∞) ^ s)⁻¹).toReal = (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, zpow_neg, zpow_natCast]
  have h2 : (1 - ((2 : ℝ≥0∞) ^ s)⁻¹).toReal = 1 - (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [ENNReal.toReal_sub_of_le hle (by simp), ENNReal.toReal_one, h1]
  rw [h1, h2]; ring

private theorem morrisMoment_succ (m j : ℕ) :
    morrisMoment (m + 1) j =
      morrisMoment m j - (1 - (2 : ℝ) ^ (-(j : ℤ))) * morrisMoment m (j + 1) := by
  rw [morrisMoment, flajoletDist_succ_sum]
  have hterm (s : ℕ) :
      ((2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ (-((j * (s + 1) : ℕ) : ℤ)) +
        (1 - (2 : ℝ) ^ (-(s : ℤ))) * (2 : ℝ) ^ (-((j * s : ℕ) : ℤ))) =
      (2 : ℝ) ^ (-((j * s : ℕ) : ℤ)) -
        (1 - (2 : ℝ) ^ (-(j : ℤ))) * (2 : ℝ) ^ (-(((j + 1) * s : ℕ) : ℤ)) := by
    have hA : (2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ (-((j * (s + 1) : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ (-(((j + 1) * s : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    have hB : (2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ (-((j * s : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(((j + 1) * s : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
    rw [hA, sub_mul, one_mul, hB]; ring
  simp_rw [hterm]
  simp only [sub_mul, Finset.sum_sub_distrib, one_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  simp only [morrisMoment, mul_comm]

private theorem flajoletMean_succ_eq (m : ℕ) :
    flajoletMean (m + 1) = flajoletMean m + morrisMoment m 1 := by
  rw [flajoletMean_eq_sum_range, flajoletDist_succ_sum]
  have hterm (s : ℕ) :
      ((2 : ℝ) ^ (-(s : ℤ)) * ((s + 1 : ℕ) : ℝ) + (1 - (2 : ℝ) ^ (-(s : ℤ))) * (s : ℝ)) =
        (s : ℝ) + (2 : ℝ) ^ (-((1 * s : ℕ) : ℤ)) := by
    rw [Nat.cast_add, Nat.cast_one, one_mul]
    ring
  simp_rw [hterm, add_mul, Finset.sum_add_distrib]
  rw [← flajoletMean_eq_sum_range, morrisMoment]

private theorem summable_flajoletMoment (m j : ℕ) (hj : 1 ≤ j) :
    Summable (fun r : ℕ =>
      (qProdInf / qProd r) * (2 : ℝ) ^ (-((j * r : ℕ) : ℤ)) * (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m) := by
  refine Summable.of_norm_bounded (g := fun r : ℕ => ((2 : ℝ) ^ (-(j : ℤ))) ^ r) ?_ fun r => ?_
  · refine summable_geometric_of_lt_one (by positivity) ?_
    rw [zpow_neg, zpow_natCast, inv_lt_one_iff₀]; right; exact one_lt_pow₀ (by norm_num) (by omega)
  · have h0 : 0 ≤ 1 - (2 : ℝ) ^ (-(r : ℤ)) := by
      linarith [two_zpow_le_one (k := -(r : ℤ)) (by omega)]
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg qProdInf_pos.le (qProd_pos r).le)
      (by positivity)) (pow_nonneg h0 m))]
    have hexp : (2 : ℝ) ^ (-((j * r : ℕ) : ℤ)) = ((2 : ℝ) ^ (-(j : ℤ))) ^ r := by
      rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [hexp]
    have hq : qProdInf / qProd r ≤ 1 := div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le
    have hp : (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m ≤ 1 :=
      pow_le_one₀ h0 (by linarith [two_zpow_pos (-(r : ℤ))])
    calc (qProdInf / qProd r) * ((2 : ℝ) ^ (-(j : ℤ))) ^ r * (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m
        ≤ 1 * ((2 : ℝ) ^ (-(j : ℤ))) ^ r * 1 := by
          gcongr
      _ = ((2 : ℝ) ^ (-(j : ℤ))) ^ r := by ring

private def flajoletMomentSum (m j : ℕ) : ℝ :=
  (1 / qProd (j - 1)) * ∑' r : ℕ,
    (qProdInf / qProd r) * (2 : ℝ) ^ (-((j * r : ℕ) : ℤ)) * (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m

private theorem morrisMoment_eq_flajoletMomentSum (m j : ℕ) (hj : 1 ≤ j) :
    morrisMoment m j = flajoletMomentSum m j := by
  induction m generalizing j with
  | zero =>
    have h1 : morrisMoment 0 j = 1 := by simp [morrisMoment, flajoletDist_zero, PMF.pure_apply]
    have h2 : flajoletMomentSum 0 j =
        (qProdInf / qProd (j - 1)) * eulerQ ((2 : ℝ) ^ (-(j : ℤ))) := by
      rw [flajoletMomentSum, eulerQ, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun r => ?_
      have hexp : (2 : ℝ) ^ (-((j * r : ℕ) : ℤ)) = ((2 : ℝ) ^ (-(j : ℤ))) ^ r := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
      rw [pow_zero, mul_one, hexp]; ring
    rw [h1, h2, eulerQ_two_zpow_neg hj]
  | succ m ih =>
    rw [morrisMoment_succ, ih j hj, ih (j + 1) (by omega), flajoletMomentSum, flajoletMomentSum,
      flajoletMomentSum]
    have hqstep : qProd j = qProd (j - 1) * (1 - (2 : ℝ) ^ (-(j : ℤ))) := by
      rw [show j = (j - 1) + 1 by omega, qProd_succ, Nat.sub_add_cancel hj]
      congr 2; rw [show -(↑(j - 1) + 1 : ℤ) = -(j : ℤ) by omega]
    have hsplit (r : ℕ) :
        (qProdInf / qProd r) * (2 : ℝ) ^ (-((j * r : ℕ) : ℤ)) *
          (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ (m + 1) =
        (qProdInf / qProd r) * (2 : ℝ) ^ (-((j * r : ℕ) : ℤ)) * (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m -
        (qProdInf / qProd r) * (2 : ℝ) ^ (-(((j + 1) * r : ℕ) : ℤ)) *
          (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m := by
      have hpow : (2 : ℝ) ^ (-((j * r : ℕ) : ℤ)) * (2 : ℝ) ^ (-(r : ℤ)) =
          (2 : ℝ) ^ (-(((j + 1) * r : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      rw [pow_succ, mul_sub, mul_one, mul_sub]; congr 1
      calc (qProdInf / qProd r) * (2 : ℝ) ^ (-((j * r : ℕ) : ℤ)) *
            ((1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m * (2 : ℝ) ^ (-(r : ℤ)))
          = (qProdInf / qProd r) * ((2 : ℝ) ^ (-((j * r : ℕ) : ℤ)) * (2 : ℝ) ^ (-(r : ℤ))) *
              (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m := by ring
        _ = _ := by rw [hpow]
    simp_rw [hsplit]
    rw [(summable_flajoletMoment m j hj).tsum_sub (summable_flajoletMoment m (j + 1) (by omega)),
      mul_sub, Nat.add_sub_cancel, hqstep]
    have hne : 1 - (2 : ℝ) ^ (-(j : ℤ)) ≠ 0 := by
      have hpos := one_sub_two_zpow_pos (j - 1)
      have hj' : -(↑(j - 1) + 1 : ℤ) = -(j : ℤ) := by omega
      linarith [hj' ▸ hpos]
    have hqne := (qProd_pos (j - 1)).ne'
    field_simp

private theorem summable_flajoletMean_term (m : ℕ) :
    Summable (fun r : ℕ => (qProdInf / qProd r) * (1 - (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m)) := by
  refine Summable.of_norm_bounded (g := fun r : ℕ => (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ))) ?_ fun r => ?_
  · refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      (m : ℝ)).congr fun r => ?_
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  · have h0 : 0 ≤ 1 - (2 : ℝ) ^ (-(r : ℤ)) := by
      linarith [two_zpow_le_one (k := -(r : ℤ)) (by omega)]
    have h2le : (-2 : ℝ) ≤ -(2 : ℝ) ^ (-(r : ℤ)) := by
      linarith [two_zpow_le_one (k := -(r : ℤ)) (by omega)]
    have hber : 1 + (m : ℝ) * (-(2 : ℝ) ^ (-(r : ℤ))) ≤ (1 + -(2 : ℝ) ^ (-(r : ℤ))) ^ m :=
      one_add_mul_le_pow h2le m
    have hber' : 1 - (m : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) ≤ (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m := by
      simpa [sub_eq_add_neg] using hber
    have hnonneg : 0 ≤ 1 - (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m := by
      linarith [pow_le_one₀ h0 (by linarith [two_zpow_pos (-(r : ℤ))]) (n := m)]
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg qProdInf_pos.le (qProd_pos r).le) hnonneg)]
    have hq : qProdInf / qProd r ≤ 1 := div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le
    nlinarith [div_nonneg qProdInf_pos.le (qProd_pos r).le]

theorem flajoletMean_eq_sum (m : ℕ) :
    flajoletMean m =
      ∑' r : ℕ, (qProdInf / qProd r) * (1 - (1 - (2 : ℝ) ^ (-(r : ℤ))) ^ m) := by
  induction m with
  | zero => simp [flajoletMean_zero]
  | succ m ih =>
    rw [flajoletMean_succ_eq, ih, morrisMoment_eq_flajoletMomentSum m 1 le_rfl, flajoletMomentSum]
    simp only [Nat.sub_self, qProd_zero, div_one, one_mul]
    rw [← (summable_flajoletMean_term m).tsum_add
      (by simpa only [Nat.one_mul] using summable_flajoletMoment m 1 le_rfl)]
    exact tsum_congr fun r => by rw [pow_succ]; ring

theorem summable_one_sub_qProdInf_div_qProd :
    Summable (fun r : ℕ => 1 - qProdInf / qProd r) := by
  refine Summable.of_norm_bounded (g := fun r : ℕ => (2 : ℝ) ^ (-(r : ℤ))) ?_ fun r => ?_
  · refine (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).congr
      fun r => by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  · rw [Real.norm_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le))]
    exact one_sub_qProdInf_div_qProd_le r

theorem summable_inv_two_pow_sub_one :
    Summable (fun i : ℕ => 1 / ((2 : ℝ) ^ (i + 1) - 1)) := by
  refine Summable.of_norm_bounded (g := fun i : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) ?_ fun i => ?_
  · exact ((summable_geometric_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective Nat.succ_injective).mul_left 2
  · have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos i)
    have hden : 0 < (2 : ℝ) ^ (i + 1) - 1 := by linarith
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one hden.le), one_div_pow, div_le_iff₀ hden]
    have hmul : 2 * ((2 : ℝ) ^ (i + 1))⁻¹ * ((2 : ℝ) ^ (i + 1) - 1) =
        2 - 2 / (2 : ℝ) ^ (i + 1) := by
      have hp : (2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
      field_simp
    have hle1 : 2 / (2 : ℝ) ^ (i + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith [show 2 * (1 / (2 : ℝ) ^ (i + 1)) * ((2 : ℝ) ^ (i + 1) - 1) =
      2 - 2 / (2 : ℝ) ^ (i + 1) by simpa [one_div] using hmul]

private theorem one_sub_z_mul_two_zpow_pos {z : ℝ} (hz1 : z ≤ 1) (j : ℕ) :
    0 < 1 - z * (2 : ℝ) ^ (-(j + 1 : ℤ)) := by
  have h2 : (2 : ℝ) ^ (-(j + 1 : ℤ)) ≤ 1 / 2 := by
    rw [two_zpow_neg_succ]
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos j)
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hpos := two_zpow_pos (-(j + 1 : ℤ))
  nlinarith

theorem tsum_one_sub_qProdInf_div_qProd :
    ∑' r : ℕ, (1 - qProdInf / qProd r) = ∑' i : ℕ, 1 / ((2 : ℝ) ^ (i + 1) - 1) := by
  let term (z : ℝ) (k : ℕ) : ℝ :=
    (∏ j ∈ Finset.range k, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) /
      (1 - z * (2 : ℝ) ^ (-(j + 1 : ℤ)))) *
    ((2 : ℝ) ^ (-(k + 1 : ℤ)) / (1 - z * (2 : ℝ) ^ (-(k + 1 : ℤ))))
  have htel (N : ℕ) (z : ℝ) (hz1 : z < 1) :
      1 - qProd N / eulerP N z = (1 - z) * ∑ k ∈ Finset.range N, term z k := by
    induction N with
    | zero => simp [eulerP]
    | succ N ih =>
      have hprod : qProd N / eulerP N z = ∏ j ∈ Finset.range N,
          (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) / (1 - z * (2 : ℝ) ^ (-(j + 1 : ℤ))) := by
        rw [qProd_def, eulerP, Finset.prod_div_distrib]
      rw [Finset.sum_range_succ, mul_add, ← ih, qProd_succ, eulerP_succ]
      have ha' := (one_sub_z_mul_two_zpow_pos hz1.le N).ne'
      dsimp only [term]
      rw [← div_mul_div_comm, ← hprod, two_zpow_neg_succ]
      have ha1 : 1 - z * ((2 : ℝ) ^ (N + 1))⁻¹ ≠ 0 := by
        have h' := ha'
        rw [two_zpow_neg_succ] at h'
        exact h'
      have h1 : 1 - (1 - ((2 : ℝ) ^ (N + 1))⁻¹) / (1 - z * ((2 : ℝ) ^ (N + 1))⁻¹) =
          (1 - z) * (((2 : ℝ) ^ (N + 1))⁻¹ / (1 - z * ((2 : ℝ) ^ (N + 1))⁻¹)) := by
        rw [one_sub_div ha1]; ring
      calc 1 - qProd N / eulerP N z *
              ((1 - ((2 : ℝ) ^ (N + 1))⁻¹) / (1 - z * ((2 : ℝ) ^ (N + 1))⁻¹))
          = (1 - qProd N / eulerP N z) +
              (qProd N / eulerP N z) *
                (1 - (1 - ((2 : ℝ) ^ (N + 1))⁻¹) / (1 - z * ((2 : ℝ) ^ (N + 1))⁻¹)) := by ring
        _ = (1 - qProd N / eulerP N z) +
              (1 - z) * ((qProd N / eulerP N z) *
                (((2 : ℝ) ^ (N + 1))⁻¹ / (1 - z * ((2 : ℝ) ^ (N + 1))⁻¹))) := by
            rw [h1]; ring
  have hsum_z (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
      Summable (fun r : ℕ => (1 - qProdInf / qProd r) * z ^ r) := by
    refine summable_one_sub_qProdInf_div_qProd.of_norm_bounded_eventually ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hz0,
      abs_of_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le))]
    exact mul_le_of_le_one_right
      (sub_nonneg.mpr (div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le))
      (pow_le_one₀ hz0 hz1.le)
  have hlim_z (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
      Tendsto (fun N => (1 - qProd N / eulerP N z) / (1 - z)) atTop
        (𝓝 (∑' r : ℕ, (1 - qProdInf / qProd r) * z ^ r)) := by
    have hgeom : HasSum (fun r : ℕ => z ^ r) (1 / (1 - z)) := by
      simpa using hasSum_geometric_of_lt_one hz0 hz1
    have hs_eq :
        ∑' r : ℕ, (1 - qProdInf / qProd r) * z ^ r = 1 / (1 - z) - qProdInf * eulerQ z := by
      have hsE := (summable_eulerQ (by rw [abs_of_nonneg hz0]; exact hz1)).mul_left qProdInf
      simp_rw [show ∀ r : ℕ, (1 - qProdInf / qProd r) * z ^ r = z ^ r - qProdInf * (z ^ r / qProd r)
        from fun r => by ring]
      rw [hgeom.summable.tsum_sub hsE, hgeom.tsum_eq, tsum_mul_left, eulerQ]
    rw [hs_eq]
    have heQ : eulerQ z ≠ 0 := by
      intro h0
      have := eulerP_mul_eulerQ 0 (by rw [abs_of_nonneg hz0]; exact hz1)
      rw [h0, mul_zero, pow_one] at this
      have hs2 := summable_eulerQ (z := z / 2)
        (by rw [abs_div, abs_two, abs_of_nonneg hz0]; linarith)
      have h1_le : 1 ≤ eulerQ (z / 2) := by
        rw [eulerQ, hs2.tsum_eq_zero_add, pow_zero, qProd_zero, div_one]
        have htail_nonneg : 0 ≤ ∑' r : ℕ, (z / 2) ^ (r + 1) / qProd (r + 1) :=
          tsum_nonneg fun r => div_nonneg (pow_nonneg (by linarith) (r + 1)) (qProd_pos (r + 1)).le
        linarith
      rw [← this] at h1_le; norm_num at h1_le
    have hlim_N : Tendsto (fun N => eulerP N z) atTop (𝓝 (1 / ((1 - z) * eulerQ z))) := by
      refine ((tendsto_div_pow_two_zero z).div_const _).congr fun N => ?_
      rw [← eulerP_mul_eulerQ N (by rw [abs_of_nonneg hz0]; exact hz1)]
      have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
      field_simp
    have hPpos : 0 < 1 / ((1 - z) * eulerQ z) := by
      have hle (N : ℕ) : 1 / 4 ≤ eulerP N z := by
        have hprod_le : qProd N ≤ eulerP N z :=
          Finset.prod_le_prod₀ (fun j _ => (one_sub_two_zpow_pos j).le) fun j _ => by
            nlinarith [two_zpow_pos (-(j + 1 : ℤ))]
        linarith [qProd_lower_bound N, (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (N + 1))]
      exact lt_of_lt_of_le (by norm_num) (ge_of_tendsto hlim_N (Eventually.of_forall hle))
    have hratio :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_qProd.div hlim_N hPpos.ne')).div_const (1 - z)
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
    have hlim_rhs : 1 / (1 - z) - qProdInf * eulerQ z =
        (1 - qProdInf / (1 / ((1 - z) * eulerQ z))) / (1 - z) := by
      field_simp
    rw [hlim_rhs]
    exact hratio
  have hub : ∑' r : ℕ, (1 - qProdInf / qProd r) ≤ ∑' i : ℕ, 1 / ((2 : ℝ) ^ (i + 1) - 1) := by
    refine Real.tsum_le_of_sum_range_le (fun r => sub_nonneg.mpr
      (div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le)) fun R => ?_
    have hle_z : ∀ z ∈ Set.Ico (0 : ℝ) 1,
        ∑ r ∈ Finset.range R, (1 - qProdInf / qProd r) * z ^ r ≤
          ∑' i : ℕ, 1 / ((2 : ℝ) ^ (i + 1) - 1) := by
      intro z ⟨hz0, hz1⟩
      have h1 := (hsum_z z hz0 hz1).sum_le_tsum (Finset.range R) fun r _ =>
        mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le))
          (pow_nonneg hz0 r)
      refine h1.trans (le_of_tendsto (hlim_z z hz0 hz1) (Eventually.of_forall fun N => ?_))
      rw [htel N z hz1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz1.ne')]
      have hfin :
          ∑ k ∈ Finset.range N, term z k ≤ ∑ k ∈ Finset.range N, 1 / ((2 : ℝ) ^ (k + 1) - 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hfac := one_sub_z_mul_two_zpow_pos hz1.le k
        have hprod_le : ∏ j ∈ Finset.range k, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) /
            (1 - z * (2 : ℝ) ^ (-(j + 1 : ℤ))) ≤ 1 :=
          Finset.prod_le_one₀ (fun j _ => div_nonneg (one_sub_two_zpow_pos j).le
            (one_sub_z_mul_two_zpow_pos hz1.le j).le) fun j _ => by
              rw [div_le_one (one_sub_z_mul_two_zpow_pos hz1.le j)]
              nlinarith [two_zpow_pos (-(j + 1 : ℤ))]
        have hterm_le : (2 : ℝ) ^ (-(k + 1 : ℤ)) / (1 - z * (2 : ℝ) ^ (-(k + 1 : ℤ))) ≤
            1 / ((2 : ℝ) ^ (k + 1) - 1) := by
          have hle' : 1 - (2 : ℝ) ^ (-(k + 1 : ℤ)) ≤ 1 - z * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
            nlinarith [two_zpow_pos (-(k + 1 : ℤ))]
          refine (div_le_div_of_nonneg_left (two_zpow_pos _).le
            (one_sub_two_zpow_pos k) hle').trans_eq ?_
          rw [two_zpow_neg_succ]
          have hp : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
          field_simp
        exact (mul_le_of_le_one_left
          (div_nonneg (two_zpow_pos _).le hfac.le) hprod_le).trans hterm_le
      exact hfin.trans (summable_inv_two_pow_sub_one.sum_le_tsum (Finset.range N) fun k _ =>
        div_nonneg zero_le_one (by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)
          linarith))
    have htend : Continuous (fun z : ℝ => ∑ r ∈ Finset.range R, (1 - qProdInf / qProd r) * z ^ r) :=
      by fun_prop
    have htend1 : Tendsto (fun z : ℝ => ∑ r ∈ Finset.range R, (1 - qProdInf / qProd r) * z ^ r)
        (𝓝[<] 1) (𝓝 (∑ r ∈ Finset.range R, (1 - qProdInf / qProd r) * (1 : ℝ) ^ r)) :=
      htend.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (by simpa using htend1) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with z hz
    exact hle_z z ⟨hz.1.le, hz.2⟩
  have hlb : ∑' i : ℕ, 1 / ((2 : ℝ) ^ (i + 1) - 1) ≤ ∑' r : ℕ, (1 - qProdInf / qProd r) := by
    refine Real.tsum_le_of_sum_range_le (fun i => div_nonneg zero_le_one (by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos i)
      linarith)) fun K => ?_
    have hle_z : ∀ z ∈ Set.Ico (0 : ℝ) 1,
        ∑ k ∈ Finset.range K, term z k ≤ ∑' r : ℕ, (1 - qProdInf / qProd r) := by
      intro z ⟨hz0, hz1⟩
      have h1 : ∑ k ∈ Finset.range K, term z k ≤ ∑' r : ℕ, (1 - qProdInf / qProd r) * z ^ r := by
        refine ge_of_tendsto (hlim_z z hz0 hz1) ?_
        filter_upwards [eventually_ge_atTop K] with N hKN
        rw [htel N z hz1, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hz1.ne')]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hKN) fun k _ _ =>
          mul_nonneg (Finset.prod_nonneg fun j _ =>
            div_nonneg (one_sub_two_zpow_pos j).le (one_sub_z_mul_two_zpow_pos hz1.le j).le)
            (div_nonneg (two_zpow_pos _).le (one_sub_z_mul_two_zpow_pos hz1.le k).le)
      exact h1.trans ((hsum_z z hz0 hz1).tsum_le_tsum (fun r => mul_le_of_le_one_right
        (sub_nonneg.mpr (div_le_one_of_le₀ (qProdInf_le r) (qProd_pos r).le))
        (pow_le_one₀ hz0 hz1.le)) summable_one_sub_qProdInf_div_qProd)
    have hcont : ContinuousOn (fun z : ℝ => ∑ k ∈ Finset.range K, term z k) (Set.Iic 1) := by
      refine continuousOn_finsetSum (Finset.range K) fun k _ => ContinuousOn.mul ?_ ?_
      · refine continuousOn_finsetProd (Finset.range k) fun j _ =>
          continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
            fun z hz => (one_sub_z_mul_two_zpow_pos hz j).ne'
      · refine continuousOn_const.div
          (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
          fun z hz => (one_sub_z_mul_two_zpow_pos hz k).ne'
    have htend : Tendsto (fun z : ℝ => ∑ k ∈ Finset.range K, term z k) (𝓝[<] 1)
        (𝓝 (∑ k ∈ Finset.range K, term 1 k)) :=
      (hcont.continuousWithinAt le_rfl).tendsto.mono_left
        (nhdsWithin_mono _ Set.Iio_subset_Iic_self)
    have hterm1 :
        ∑ k ∈ Finset.range K, term 1 k = ∑ k ∈ Finset.range K, 1 / ((2 : ℝ) ^ (k + 1) - 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hprod1 : ∏ j ∈ Finset.range k, (1 - (2 : ℝ) ^ (-(j + 1 : ℤ))) /
          (1 - 1 * (2 : ℝ) ^ (-(j + 1 : ℤ))) = 1 :=
        Finset.prod_eq_one fun j _ => by rw [one_mul, div_self (one_sub_two_zpow_pos j).ne']
      dsimp only [term]
      rw [hprod1, one_mul, one_mul, two_zpow_neg_succ]
      have hp : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have hp1 : (2 : ℝ) ^ (k + 1) - 1 ≠ 0 := by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_pos k)
        linarith
      field_simp
    rw [hterm1] at htend
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with z hz
    exact hle_z z ⟨hz.1.le, hz.2⟩
  exact le_antisymm hub hlb

end FlajoletQSeries

end Papers.arxiv_2406_06312

end

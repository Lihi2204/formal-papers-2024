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

public import Papers.arxiv_2406_06312.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Samaniego–Leighton–Rivest Finite-State Bias Estimation Machine

Formalization of the $S$-state randomized bias estimation machine (`alg:bias`, `fig:samaniego`),
its transition matrix `samaniegoMatrix`, binomial stationary distribution `samaniegoStationary`,
exact mean and mean squared error (`lem:biasMSE`), algebraic convergence of the finite-time MSE
from arbitrary initial distributions, and stationary/asymptotic Chebyshev error bounds, following
Tomer Berg, Or Ordentlich, and Ofer Shayevitz,
*Memory Complexity of Estimating Entropy and Mutual Information*
(`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- **Bernoulli input & Samaniego machine**: `bernoulliPMF`, `biasEstMachine`,
  `samaniegoMatrix`, `samaniegoEstimate`, `samaniegoStationary`, `binomialPMF`,
  `biasEstMachine_transMatrix_bernoulliPMF`.
- **Reversibility, stationarity & primitivity**: `samaniegoMatrix_isStochasticMatrix`,
  `samaniegoStationary_isProbDist`, `samaniegoStationary_isReversibleMeasure`,
  `samaniegoStationary_isStationaryMeasure`, `samaniegoMatrix_isPrimitive_of_pos`.
- **Stationary & asymptotic MSE (`lem:biasMSE`) and Chebyshev bounds**:
  `samaniegoStationary_mean`, `samaniegoStationary_mse`, `samaniegoStationary_mse_le`,
  `samaniego_tendsto_mse`, `samaniego_tendsto_mse_le`, `samaniego_chebyshev_bound`,
  `biasEst_limsup_errProb_le`.

## Source correspondence

Source file: `EntropyPaper.tex`:
- Section 2.3:
  `biasEstMachine`, `samaniegoMatrix`, `samaniegoEstimate`, `samaniegoStationary_mse`,
  `samaniegoStationary_mse_le`, `samaniego_tendsto_mse`, `samaniego_tendsto_mse_le`.
- Appendix A: `samaniegoStationary`,
  `samaniegoStationary_isReversibleMeasure`, `samaniegoStationary_isStationaryMeasure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06312

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset Matrix ProbabilityTheory

/-! ### 1. Bernoulli Input and Samaniego's S-State Bias Estimation Machine -/

/-- Bernoulli probability mass function on `Bool` with parameter `p ∈ [0, 1]`. -/
def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

lemma bernoulliPMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 =
      PMF.ofFintype
        (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]) :=
  by rfl

@[simp, grind =]
lemma bernoulliPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp0 hp1 b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
  rfl

@[grind =]
lemma bernoulliPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  simp [ENNReal.toReal_ofReal hp0]

@[grind =]
lemma bernoulliPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Transition matrix of Samaniego's $S$-state bias estimation Markov chain for $\mathrm{Bern}(p)$
samples, indexed by `Fin S` (`fig:samaniego`). -/
def samaniegoMatrix (S : ℕ) (p : ℝ) : Matrix (Fin S) (Fin S) ℝ :=
  Matrix.of fun i j : Fin S ↦
    if j.val = i.val + 1 then
      ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p
    else if j.val + 1 = i.val then
      (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
    else if j = i then
      (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
        ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
    else 0

lemma samaniegoMatrix_def (S : ℕ) (p : ℝ) :
    samaniegoMatrix S p =
      Matrix.of (fun i j : Fin S ↦
        if j.val = i.val + 1 then
          ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p
        else if j.val + 1 = i.val then
          (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
        else if j = i then
          (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
            ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
        else 0) := by rfl

@[simp, grind =]
lemma samaniegoMatrix_apply (S : ℕ) (p : ℝ) (i j : Fin S) :
    samaniegoMatrix S p i j =
      if j.val = i.val + 1 then
        ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p
      else if j.val + 1 = i.val then
        (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
      else if j = i then
        (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
          ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)
      else 0 := by rfl

/-- Bias estimate $\hat{p}(k) = k / (S - 1)$ output at state `k : Fin S` (`alg:bias`). -/
def samaniegoEstimate (S : ℕ) (k : Fin S) : ℝ :=
  (k.val : ℝ) / ((S - 1 : ℕ) : ℝ)

lemma samaniegoEstimate_def (S : ℕ) :
    samaniegoEstimate S = fun k : Fin S ↦ (k.val : ℝ) / ((S - 1 : ℕ) : ℝ) := by rfl

@[simp, grind =]
lemma samaniegoEstimate_apply (S : ℕ) (k : Fin S) :
    samaniegoEstimate S k = (k.val : ℝ) / ((S - 1 : ℕ) : ℝ) := by rfl

lemma samaniegoEstimate_nonneg (S : ℕ) (k : Fin S) : 0 ≤ samaniegoEstimate S k := by
  rw [samaniegoEstimate_apply]; positivity

lemma samaniegoEstimate_le_one {S : ℕ} (hS : 2 ≤ S) (k : Fin S) :
    samaniegoEstimate S k ≤ 1 := by
  rw [samaniegoEstimate_apply, div_le_one (Nat.cast_pos.mpr (by omega))]
  exact_mod_cast Nat.le_sub_one_of_lt k.isLt

lemma samaniegoEstimate_mem_Icc {S : ℕ} (hS : 2 ≤ S) (k : Fin S) :
    samaniegoEstimate S k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨samaniegoEstimate_nonneg S k, samaniegoEstimate_le_one hS k⟩

/-- The `S`-state Samaniego–Leighton–Rivest randomized bias estimation machine (`2 ≤ S`) on
Boolean inputs (`alg:bias`). -/
def biasEstMachine (S : ℕ) (hS : 2 ≤ S) : FiniteStateMachine S Bool where
  init := ⟨0, by omega⟩
  transition s b :=
    let frac : ℝ≥0 := (s.val : ℝ≥0) / ((S - 1 : ℕ) : ℝ≥0)
    have hle : frac ≤ 1 := by
      have hpos : (0 : ℝ≥0) < ((S - 1 : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : 0 < S - 1)
      rw [div_le_one hpos]
      exact_mod_cast (by omega : s.val ≤ S - 1)
    if b then
      (PMF.pure ⟨min (s.val + 1) (S - 1), by omega⟩).mix
        (tsub_add_cancel_of_le hle) (PMF.pure s)
    else
      (PMF.pure ⟨s.val - 1, by omega⟩).mix
        (add_tsub_cancel_of_le hle) (PMF.pure s)

@[simp, grind =]
lemma biasEstMachine_init_val (S : ℕ) (hS : 2 ≤ S) :
    (biasEstMachine S hS).init.val = 0 := by
  rfl

lemma biasEstMachine_init (S : ℕ) (hS : 2 ≤ S) :
    (biasEstMachine S hS).init = ⟨0, by omega⟩ := by
  ext; rfl

/-- Exact transition matrix of `biasEstMachine S hS` driven by any Boolean distribution `bernP`:
it coincides with `samaniegoMatrix S (bernP true).toReal`. -/
theorem biasEstMachine_transMatrix {S : ℕ} (hS : 2 ≤ S) (bernP : PMF Bool) :
    (biasEstMachine S hS).transMatrix bernP = samaniegoMatrix S (bernP true).toReal := by
  ext s s'
  have hsum_b : (bernP true).toReal + (bernP false).toReal = 1 := by
    simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one bernP
  have hfalse_eq : (bernP false).toReal = 1 - (bernP true).toReal := by linarith
  let frac : ℝ≥0 := (s.val : ℝ≥0) / ((S - 1 : ℕ) : ℝ≥0)
  have hle : frac ≤ 1 := by
    have hpos : (0 : ℝ≥0) < ((S - 1 : ℕ) : ℝ≥0) := by exact_mod_cast (by omega : 0 < S - 1)
    rw [div_le_one hpos]
    exact_mod_cast (by omega : s.val ≤ S - 1)
  have hfrac_real : (frac : ℝ) = (s.val : ℝ) / ((S - 1 : ℕ) : ℝ) := by
    change (((s.val : ℝ≥0) / ((S - 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) = _
    simp only [NNReal.coe_div, NNReal.coe_natCast]
  have h1frac_real : ((1 - frac : ℝ≥0) : ℝ) = ((S - 1 - s.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) := by
    have hm0 : ((S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [NNReal.coe_sub hle, NNReal.coe_one, hfrac_real,
      Nat.cast_sub (Nat.le_sub_one_of_lt s.isLt)]
    field_simp [hm0]
  let up : Fin S := ⟨min (s.val + 1) (S - 1), by omega⟩
  let down : Fin S := ⟨s.val - 1, by omega⟩
  have htrue : ((biasEstMachine S hS).transition s true s').toReal =
      ((S - 1 - s.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (if s' = up then 1 else 0) +
        (s.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (if s' = s then 1 else 0) := by
    change (((PMF.pure up).mix (tsub_add_cancel_of_le hle) (PMF.pure s)) s').toReal = _
    rw [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      h1frac_real, hfrac_real]
    congr 1 <;> [by_cases h : s' = up; by_cases h : s' = s] <;> simp [PMF.pure_apply, h]
  have hfalse : ((biasEstMachine S hS).transition s false s').toReal =
      (s.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (if s' = down then 1 else 0) +
        ((S - 1 - s.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (if s' = s then 1 else 0) := by
    change (((PMF.pure down).mix (add_tsub_cancel_of_le hle) (PMF.pure s)) s').toReal = _
    rw [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
      h1frac_real, hfrac_real]
    congr 1 <;> [by_cases h : s' = down; by_cases h : s' = s] <;> simp [PMF.pure_apply, h]
  rw [FiniteStateMachine.transMatrix_apply, Fintype.sum_bool, htrue, hfalse, hfalse_eq,
    samaniegoMatrix_apply]
  by_cases h1 : s'.val = s.val + 1
  · have hsup : s' = up := Fin.ext (by dsimp [up]; omega)
    have hups : up ≠ s := Fin.ne_of_val_ne (by dsimp [up]; omega)
    have hupdown : up ≠ down := Fin.ne_of_val_ne (by dsimp [up, down]; omega)
    simp only [h1, ↓reduceIte]
    simp only [hsup, hups, hupdown, ↓reduceIte, mul_one, mul_zero, add_zero]
    ring
  · by_cases h2 : s'.val + 1 = s.val
    · have hsdown : s' = down := Fin.ext (by dsimp [down]; omega)
      have hdowns : down ≠ s := Fin.ne_of_val_ne (by dsimp [down]; omega)
      have hdownup : down ≠ up := Fin.ne_of_val_ne (by dsimp [down, up]; omega)
      simp only [h1, h2, ↓reduceIte]
      simp only [hsdown, hdowns, hdownup, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      ring
    · by_cases h3 : s' = s
      · subst h3
        have hup0 : ((S - 1 - s'.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) *
            (if s' = up then 1 else 0) = 0 := by
          by_cases htop : s'.val = S - 1
          · have hz : S - 1 - s'.val = 0 := by omega
            simp [hz]
          · have hne : s' ≠ up := Fin.ne_of_val_ne (by dsimp [up]; omega)
            simp [hne]
        have hdown0 : (s'.val : ℝ) / ((S - 1 : ℕ) : ℝ) *
            (if s' = down then 1 else 0) = 0 := by
          by_cases hbot : s'.val = 0
          · simp [hbot]
          · have hne : s' ≠ down := Fin.ne_of_val_ne (by dsimp [down]; omega)
            simp [hne]
        simp only [h1, h2, ↓reduceIte, mul_one, hup0, hdown0, zero_add]
        ring
      · have hne_up : s' ≠ up := by
          intro heq; have hv := congrArg Fin.val heq; dsimp [up] at hv; omega
        have hne_down : s' ≠ down := by
          intro heq; have hv := congrArg Fin.val heq; dsimp [down] at hv; omega
        simp only [h1, h2, h3, hne_up, hne_down, ↓reduceIte, mul_zero, add_zero]

@[simp, grind =]
theorem biasEstMachine_transMatrix_bernoulliPMF {S : ℕ} (hS : 2 ≤ S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (biasEstMachine S hS).transMatrix (bernoulliPMF p hp0 hp1) = samaniegoMatrix S p := by
  rw [biasEstMachine_transMatrix hS, bernoulliPMF_true_toReal]

/-! ### 2. Stationary Binomial Law, Reversibility, and Primitivity -/

/-- Stationary $\mathrm{Binomial}(S - 1, p)$ weight vector on `Fin S`. -/
def samaniegoStationary (S : ℕ) (p : ℝ) (k : Fin S) : ℝ :=
  (Nat.choose (S - 1) k.val : ℝ) * p ^ k.val * (1 - p) ^ (S - 1 - k.val)

lemma samaniegoStationary_def (S : ℕ) (p : ℝ) :
    samaniegoStationary S p = fun k : Fin S ↦
      (Nat.choose (S - 1) k.val : ℝ) * p ^ k.val * (1 - p) ^ (S - 1 - k.val) := by rfl

@[simp, grind =]
lemma samaniegoStationary_apply (S : ℕ) (p : ℝ) (k : Fin S) :
    samaniegoStationary S p k =
      (Nat.choose (S - 1) k.val : ℝ) * p ^ k.val * (1 - p) ^ (S - 1 - k.val) := by rfl

private lemma sum_binomial_eq_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
  calc ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)
      = ∑ k ∈ Finset.range (n + 1), p ^ k * (1 - p) ^ (n - k) * (Nat.choose n k : ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

private lemma sum_fin_ite_val_eq {S : ℕ} (k : ℕ) (c : ℝ) :
    ∑ j : Fin S, (if j.val = k then c else 0) = if k < S then c else 0 := by
  by_cases hk : k < S
  · simp only [hk, ↓reduceIte]
    have hsingle : ∑ j : Fin S, (if j.val = k then c else 0) =
        (if (⟨k, hk⟩ : Fin S).val = k then c else 0) :=
      Fintype.sum_eq_single (⟨k, hk⟩ : Fin S) fun j hj ↦ by
        have hne : j.val ≠ k := fun hv ↦ hj (Fin.ext hv)
        simp [hne]
    simpa using hsingle
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.val ≠ k := fun hv ↦ hk (hv ▸ j.isLt)
    simp [hne]

private lemma sum_samaniegoMatrix_mul {S : ℕ} (hS : 2 ≤ S) (p : ℝ) (i : Fin S) (g : ℕ → ℝ) :
    ∑ j : Fin S, samaniegoMatrix S p i j * g j.val =
      ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p * g (i.val + 1) +
        (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) * g (i.val - 1) +
        ((i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
          ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)) * g i.val := by
  have _ := hS
  have hsplit : ∀ j : Fin S, samaniegoMatrix S p i j * g j.val =
      (if j.val = i.val + 1 then
        ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p * g (i.val + 1) else 0) +
      (if 0 < i.val ∧ j.val = i.val - 1 then
        (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) * g (i.val - 1) else 0) +
      (if j = i then
        ((i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
          ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)) * g i.val else 0) := by
    intro j
    rw [samaniegoMatrix_apply]
    by_cases h1 : j.val = i.val + 1
    · have h3 : j ≠ i := Fin.ne_of_val_ne (by omega)
      have h4 : ¬ (0 < i.val ∧ i.val + 1 = i.val - 1) := by omega
      simp only [h1, h3, h4, ↓reduceIte, add_zero]
    · by_cases h2 : j.val + 1 = i.val
      · have hjv1 : 0 < i.val := by omega
        have hjv2 : j.val = i.val - 1 := by omega
        have h3 : j ≠ i := Fin.ne_of_val_ne (by omega)
        have h1' : ¬ (i.val - 1 = i.val + 1) := by omega
        have h2' : (i.val - 1) + 1 = i.val := by omega
        simp only [hjv1, hjv2, h3, h1', h2', and_self, ↓reduceIte, zero_add, add_zero]
      · have h4 : ¬ (0 < i.val ∧ j.val = i.val - 1) := by omega
        by_cases h3 : j = i
        · subst h3; simp only [h1, h2, h4, ↓reduceIte, zero_add]
        · simp only [h1, h2, h3, h4, ↓reduceIte, zero_mul, zero_add]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hr : ∑ j : Fin S, (if j.val = i.val + 1 then
      ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p * g (i.val + 1) else 0) =
      ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p * g (i.val + 1) := by
    rw [sum_fin_ite_val_eq]
    split_ifs with hi
    · rfl
    · have his : S - 1 - i.val = 0 := by omega
      simp [his]
  have hl : ∑ j : Fin S, (if 0 < i.val ∧ j.val = i.val - 1 then
      (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) * g (i.val - 1) else 0) =
      (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) * g (i.val - 1) := by
    by_cases hi : 0 < i.val
    · have hlt : i.val - 1 < S := by omega
      simp only [hi, true_and, sum_fin_ite_val_eq, hlt, ↓reduceIte]
    · have hi0 : i.val = 0 := by omega
      simp [hi0]
  have hs : ∑ j : Fin S, (if j = i then
      ((i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
        ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)) * g i.val else 0) =
      ((i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
        ((S - 1 - i.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p)) * g i.val := by simp
  rw [hr, hl, hs]

private lemma samaniegoMatrix_row_sum {S : ℕ} (hS : 2 ≤ S) (p : ℝ) (i : Fin S) :
    ∑ j : Fin S, samaniegoMatrix S p i j = 1 := by
  have h := sum_samaniegoMatrix_mul hS p i (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [h]
  have hm0 : ((S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ((S - 1 - i.val : ℕ) : ℝ) + (i.val : ℝ) = ((S - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.le_sub_one_of_lt i.isLt)
  field_simp [hm0]
  linear_combination hsum

/-- For `2 ≤ S` and `p ∈ [0, 1]`, `samaniegoMatrix S p` is row-stochastic. -/
theorem samaniegoMatrix_isStochasticMatrix {S : ℕ} {p : ℝ} (hS : 2 ≤ S)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsStochasticMatrix (samaniegoMatrix S p) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ samaniegoMatrix_row_sum hS p i⟩
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [samaniegoMatrix_apply]
  split_ifs <;> positivity

/-- For `1 ≤ S` and `p ∈ [0, 1]`, `samaniegoStationary S p` is a probability distribution. -/
theorem samaniegoStationary_isProbDist {S : ℕ} {p : ℝ} (hS : 1 ≤ S)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbDist (samaniegoStationary S p) := by
  rw [isProbDist_iff]
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine ⟨fun k ↦ by rw [samaniegoStationary_apply]; positivity, ?_⟩
  simp only [samaniegoStationary_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (Nat.choose (S - 1) k : ℝ) * p ^ k * (1 - p) ^ (S - 1 - k)),
    show S = (S - 1) + 1 by omega]
  exact sum_binomial_eq_one (S - 1) p

/-- $\mathrm{Binomial}(S - 1, p)$ probability mass function on `Fin S` (`1 ≤ S`, `p ∈ [0, 1]`). -/
def binomialPMF (S : ℕ) (hS : 1 ≤ S) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin S) :=
  (samaniegoStationary_isProbDist hS hp0 hp1).toPMF

lemma binomialPMF_def (S : ℕ) (hS : 1 ≤ S) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialPMF S hS p hp0 hp1 = (samaniegoStationary_isProbDist hS hp0 hp1).toPMF := by rfl

@[simp, grind =]
lemma binomialPMF_toProbDist (S : ℕ) (hS : 1 ≤ S) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binomialPMF S hS p hp0 hp1).toProbDist = samaniegoStationary S p :=
  (samaniegoStationary_isProbDist hS hp0 hp1).toProbDist_toPMF

@[simp, grind =]
lemma binomialPMF_toReal (S : ℕ) (hS : 1 ≤ S) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin S) :
    (binomialPMF S hS p hp0 hp1 k).toReal = samaniegoStationary S p k :=
  (samaniegoStationary_isProbDist hS hp0 hp1).toReal_toPMF_apply k

/-- Detailed balance holds between `samaniegoMatrix S p` and `samaniegoStationary S p` for `2 ≤ S`.
-/
theorem samaniegoStationary_isReversibleMeasure {S : ℕ} (hS : 2 ≤ S) (p : ℝ) :
    IsReversibleMeasure (samaniegoMatrix S p) (samaniegoStationary S p) := by
  have _ := hS
  rw [isReversibleMeasure_iff]
  intro i j
  have hstep : ∀ a b : Fin S, b.val = a.val + 1 →
      samaniegoStationary S p a * samaniegoMatrix S p a b =
        samaniegoStationary S p b * samaniegoMatrix S p b a := by
    intro a b hab
    have h1 : ¬ a.val = b.val + 1 := by omega
    have hab' : a.val + 1 = b.val := hab.symm
    have hmat_ab : samaniegoMatrix S p a b =
        ((S - 1 - a.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p := by
      rw [samaniegoMatrix_apply]; simp only [hab, ↓reduceIte]
    have hmat_ba : samaniegoMatrix S p b a =
        (b.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) := by
      rw [samaniegoMatrix_apply]; simp only [h1, hab', ↓reduceIte]
    have hpow : (1 - p) ^ (S - 1 - a.val) = (1 - p) ^ (S - 1 - (a.val + 1)) * (1 - p) := by
      rw [← pow_succ, show S - 1 - (a.val + 1) + 1 = S - 1 - a.val by omega]
    have hch : (Nat.choose (S - 1) a.val : ℝ) * ((S - 1 - a.val : ℕ) : ℝ) =
        (Nat.choose (S - 1) (a.val + 1) : ℝ) * ((a.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.choose_succ_right_eq (S - 1) a.val).symm
    rw [hmat_ab, hmat_ba, samaniegoStationary_apply, samaniegoStationary_apply, hab,
      hpow, pow_succ p a.val]
    calc (Nat.choose (S - 1) a.val : ℝ) * p ^ a.val *
            ((1 - p) ^ (S - 1 - (a.val + 1)) * (1 - p)) *
            (((S - 1 - a.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * p)
        = (Nat.choose (S - 1) a.val : ℝ) * ((S - 1 - a.val : ℕ) : ℝ) * p ^ a.val * p *
            ((1 - p) ^ (S - 1 - (a.val + 1)) * (1 - p)) / ((S - 1 : ℕ) : ℝ) := by ring
      _ = (Nat.choose (S - 1) (a.val + 1) : ℝ) * ((a.val + 1 : ℕ) : ℝ) * p ^ a.val * p *
            ((1 - p) ^ (S - 1 - (a.val + 1)) * (1 - p)) / ((S - 1 : ℕ) : ℝ) := by rw [hch]
      _ = _ := by push_cast; ring
  by_cases h1 : j.val = i.val + 1
  · exact hstep i j h1
  · by_cases h2 : i.val = j.val + 1
    · exact (hstep j i h2).symm
    · by_cases h3 : j = i
      · subst h3; rfl
      · have h3' : i ≠ j := fun h ↦ h3 h.symm
        have h1' : ¬ j.val + 1 = i.val := fun h ↦ h2 h.symm
        have h2' : ¬ i.val + 1 = j.val := fun h ↦ h1 h.symm
        simp [samaniegoMatrix_apply, h1, h2, h1', h2', h3, h3']

/-- For `2 ≤ S` and `p ∈ [0, 1]`, `samaniegoStationary S p` is a stationary distribution of
`samaniegoMatrix S p`. -/
theorem samaniegoStationary_isStationaryMeasure {S : ℕ} {p : ℝ} (hS : 2 ≤ S)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStationaryMeasure (samaniegoMatrix S p) (samaniegoStationary S p) :=
  (samaniegoStationary_isReversibleMeasure hS p).isStationaryMeasure
    (samaniegoMatrix_isStochasticMatrix hS hp0 hp1)

/-- For any non-degenerate Bernoulli parameter `0 < p < 1`, `samaniegoMatrix S p` is primitive. -/
theorem samaniegoMatrix_isPrimitive_of_pos {S : ℕ} (hS : 2 ≤ S)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (samaniegoMatrix S p).IsPrimitive := by
  let A := samaniegoMatrix S p
  have hA_stoch : IsStochasticMatrix A :=
    samaniegoMatrix_isStochasticMatrix hS hp0.le hp1.le
  have hnn : ∀ i j, 0 ≤ A i j := hA_stoch.nonneg
  have hdenom : (0 : ℝ) < ((S - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiag : ∀ s : Fin S, 0 < A s s := fun s ↦ by
    dsimp [A]
    rw [samaniegoMatrix_apply]
    have h1 : ¬ s.val = s.val + 1 := by omega
    have h2 : ¬ s.val + 1 = s.val := by omega
    simp only [h1, h2, ↓reduceIte]
    by_cases hs0 : s.val = 0
    · have hpos : (0 : ℝ) < ((S - 1 - s.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq : 0 < 1 - p := sub_pos.mpr hp1
      have : 0 < ((S - 1 - s.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) :=
        mul_pos (div_pos hpos hdenom) hq
      have hnonneg : 0 ≤ (s.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p := by positivity
      linarith
    · have hpos : (0 : ℝ) < (s.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
      have : 0 < (s.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p := mul_pos (div_pos hpos hdenom) hp0
      have hq : 0 ≤ 1 - p := (sub_pos.mpr hp1).le
      have hnonneg : 0 ≤ ((S - 1 - s.val : ℕ) : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) := by positivity
      linarith
  have hstep_up : ∀ s : Fin S, ∀ hs : s.val + 1 < S,
      0 < A s ⟨s.val + 1, hs⟩ := fun s hs ↦ by
    dsimp [A]
    rw [samaniegoMatrix_apply]
    simp only [↓reduceIte]
    have hpos : (0 : ℝ) < ((S - 1 - s.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_pos (div_pos hpos hdenom) hp0
  have hstep_down : ∀ s : Fin S, ∀ hs : 0 < s.val,
      0 < A s ⟨s.val - 1, by omega⟩ := fun s hs ↦ by
    dsimp [A]
    rw [samaniegoMatrix_apply]
    have h1 : ¬ (s.val - 1 = s.val + 1) := by omega
    have h2 : (s.val - 1) + 1 = s.val := by omega
    simp only [h1, h2, ↓reduceIte]
    have hpos : (0 : ℝ) < (s.val : ℝ) := Nat.cast_pos.mpr hs
    exact mul_pos (div_pos hpos hdenom) (sub_pos.mpr hp1)
  have hreach_up : ∀ (d : ℕ) (i j : Fin S), j.val = i.val + d → Matrix.HasAccess A i j := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have heq : i = j := Fin.ext hij.symm
      subst heq
      exact Matrix.hasAccess_of_pos (hdiag i)
    | succ d ih =>
      intro i j hij
      let mid : Fin S := ⟨j.val - 1, by omega⟩
      have h1 : Matrix.HasAccess A i mid := ih i mid (by dsimp [mid]; omega)
      have hmid1 : mid.val + 1 < S := by dsimp [mid]; omega
      have hj_eq : j = ⟨mid.val + 1, hmid1⟩ := Fin.ext (by dsimp [mid]; omega)
      have h2 : Matrix.HasAccess A mid j := by
        rw [hj_eq]; exact Matrix.hasAccess_of_pos (hstep_up mid hmid1)
      exact h1.trans hnn h2
  have hreach_down : ∀ (d : ℕ) (i j : Fin S), i.val = j.val + d → Matrix.HasAccess A i j := by
    intro d
    induction d with
    | zero =>
      intro i j hij
      have heq : i = j := Fin.ext hij
      subst heq
      exact Matrix.hasAccess_of_pos (hdiag i)
    | succ d ih =>
      intro i j hij
      have hi_pos : 0 < i.val := by omega
      let mid : Fin S := ⟨i.val - 1, by omega⟩
      have h1 : Matrix.HasAccess A i mid := Matrix.hasAccess_of_pos (hstep_down i hi_pos)
      have h2 : Matrix.HasAccess A mid j := ih mid j (by dsimp [mid]; omega)
      exact h1.trans hnn h2
  have hIrr : A.IsIrreducible := (Matrix.isIrreducible_iff_forall_hasAccess hnn).mpr fun i j ↦ by
    rcases le_total i.val j.val with hij | hij
    · exact hreach_up (j.val - i.val) i j (by omega)
    · exact hreach_down (i.val - j.val) i j (by omega)
  have hAp : A.IsAperiodic := fun x ↦ by
    refine ⟨1, fun k hk ↦ ?_⟩
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simpa using hdiag x
      · exact Matrix.pow_apply_add_pos_of_pos hnn (ih (by omega)) (by simpa using hdiag x)
  exact (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic A).mpr ⟨hIrr, hAp⟩

/-! ### 3. Stationary Moments, MSE, and Asymptotic Error Bounds (Lemma 1) -/

private lemma sum_choose_mul_cast {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ) =
      (n : ℝ) * p := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have hterm : ∀ k ∈ Finset.range n,
      (Nat.choose n (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) * ((k + 1 : ℕ) : ℝ) =
        (n : ℝ) * p * ((Nat.choose (n - 1) k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k)) := by
    intro k _
    have hch : (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        (n : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
      have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      calc (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)
          = (Nat.choose ((n - 1) + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by rw [← hn1]
        _ = (((n - 1) + 1 : ℕ) : ℝ) * (Nat.choose (n - 1) k : ℝ) := by
              exact_mod_cast (Nat.add_one_mul_choose_eq (n - 1) k).symm
        _ = (n : ℝ) * (Nat.choose (n - 1) k : ℝ) := by rw [← hn1]
    rw [show n - (k + 1) = n - 1 - k by omega, pow_succ]
    calc (Nat.choose n (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (n - 1 - k) *
            ((k + 1 : ℕ) : ℝ)
        = (Nat.choose n (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * p ^ k * p *
            (1 - p) ^ (n - 1 - k) := by ring
      _ = (n : ℝ) * p * ((Nat.choose (n - 1) k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k)) := by
            rw [hch]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : ∑ i ∈ Finset.range n,
      (Nat.choose (n - 1) i : ℝ) * p ^ i * (1 - p) ^ (n - 1 - i) = 1 := by
    have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [hn1, show (n - 1) + 1 - 1 = n - 1 from rfl]
    exact sum_binomial_eq_one (n - 1) p
  rw [hsum, mul_one]

private lemma sum_choose_mul_cast_sq {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 + (n : ℝ) * p := by
  by_cases hn1 : n = 1
  · subst hn1; simp [Finset.sum_range_succ]
  · have hn2 : 2 ≤ n := by omega
    have hfalling :
        ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) * ((k : ℝ) * ((k : ℝ) - 1)) =
          (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      conv_lhs => rw [hn_eq, Finset.sum_range_succ']
      have hterm0 : (Nat.choose ((n - 1) + 1) (0 + 1) : ℝ) * p ^ (0 + 1) *
          (1 - p) ^ ((n - 1) + 1 - (0 + 1)) *
          (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1)) = 0 := by simp
      rw [hterm0, add_zero]
      have hterm : ∀ k ∈ Finset.range (n - 1),
          (Nat.choose ((n - 1) + 1) (k + 1 + 1) : ℝ) * p ^ (k + 1 + 1) *
              (1 - p) ^ ((n - 1) + 1 - (k + 1 + 1)) *
              (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1)) =
            (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 *
              ((Nat.choose (n - 2) k : ℝ) * p ^ k * (1 - p) ^ (n - 2 - k)) := by
        intro k _
        have hch1 : (Nat.choose ((n - 1) + 1) (k + 1 + 1) : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) =
            (n : ℝ) * (Nat.choose (n - 1) (k + 1) : ℝ) := by
          rw [show (n : ℝ) = (((n - 1) + 1 : ℕ) : ℝ) by
            exact_mod_cast (Nat.sub_add_cancel hn).symm]
          exact_mod_cast (Nat.add_one_mul_choose_eq (n - 1) (k + 1)).symm
        have hch2 : (Nat.choose (n - 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
            ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) k : ℝ) := by
          have hn' : n - 1 = (n - 2) + 1 := by omega
          calc (Nat.choose (n - 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)
              = (Nat.choose ((n - 2) + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by rw [← hn']
            _ = (((n - 2) + 1 : ℕ) : ℝ) * (Nat.choose (n - 2) k : ℝ) := by
                  exact_mod_cast (Nat.add_one_mul_choose_eq (n - 2) k).symm
            _ = ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) k : ℝ) := by rw [← hn']
        have hksub : ((k + 1 + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        have hnsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
        rw [hksub, show (n - 1) + 1 - (k + 1 + 1) = n - 2 - k by omega, pow_add p k 2]
        calc (Nat.choose ((n - 1) + 1) (k + 1 + 1) : ℝ) * (p ^ k * p ^ 2) *
                (1 - p) ^ (n - 2 - k) * (((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))
            = ((Nat.choose ((n - 1) + 1) (k + 1 + 1) : ℝ) * ((k + 1 + 1 : ℕ) : ℝ)) *
                ((k + 1 : ℕ) : ℝ) * p ^ k * p ^ 2 * (1 - p) ^ (n - 2 - k) := by ring
          _ = (n : ℝ) * ((Nat.choose (n - 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                p ^ k * p ^ 2 * (1 - p) ^ (n - 2 - k) := by rw [hch1]; ring
          _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) k : ℝ) *
                p ^ k * p ^ 2 * (1 - p) ^ (n - 2 - k) := by rw [hch2]; ring
          _ = _ := by rw [hnsub]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum2 : ∑ k ∈ Finset.range (n - 1),
          (Nat.choose (n - 2) k : ℝ) * p ^ k * (1 - p) ^ (n - 2 - k) = 1 := by
        have hn' : n - 1 = (n - 2) + 1 := by omega
        rw [hn']
        exact sum_binomial_eq_one (n - 2) p
      rw [hsum2, mul_one]
    have hsq : ∀ k : ℕ, (k : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) := fun _ ↦ by ring
    simp_rw [hsq, mul_add, Finset.sum_add_distrib, hfalling, sum_choose_mul_cast hn p]

/-- Exact mean of `samaniegoEstimate S` under `samaniegoStationary S p` for `2 ≤ S`. -/
theorem samaniegoStationary_mean {S : ℕ} (hS : 2 ≤ S) (p : ℝ) :
    ∑ k : Fin S, samaniegoStationary S p k * samaniegoEstimate S k = p := by
  have hm0 : ((S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [samaniegoStationary_apply, samaniegoEstimate_apply, ← mul_div_assoc, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    (Nat.choose (S - 1) k : ℝ) * p ^ k * (1 - p) ^ (S - 1 - k) * (k : ℝ))]
  have hsum : ∑ k ∈ Finset.range S,
      (Nat.choose (S - 1) k : ℝ) * p ^ k * (1 - p) ^ (S - 1 - k) * (k : ℝ) =
      ((S - 1 : ℕ) : ℝ) * p := by
    have hS_eq : Finset.range S = Finset.range ((S - 1) + 1) :=
      congrArg Finset.range (by omega)
    rw [hS_eq]
    exact sum_choose_mul_cast (by omega) p
  rw [hsum, mul_div_cancel_left₀ _ hm0]

/-- Exact MSE of `samaniegoEstimate S` under `samaniegoStationary S p` for `2 ≤ S`. -/
theorem samaniegoStationary_mse {S : ℕ} (hS : 2 ≤ S) (p : ℝ) :
    ∑ k : Fin S, samaniegoStationary S p k * (samaniegoEstimate S k - p) ^ 2 =
      p * (1 - p) / ((S - 1 : ℕ) : ℝ) := by
  have hm0 : ((S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : 1 ≤ S - 1 := by omega
  have hmean := samaniegoStationary_mean hS p
  have hsum1 : ∑ k : Fin S, samaniegoStationary S p k = 1 := by
    simp only [samaniegoStationary_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (Nat.choose (S - 1) k : ℝ) * p ^ k * (1 - p) ^ (S - 1 - k)),
      show Finset.range S = Finset.range ((S - 1) + 1) from congrArg Finset.range (by omega)]
    exact sum_binomial_eq_one (S - 1) p
  have hsq : ∑ k : Fin S, samaniegoStationary S p k * (samaniegoEstimate S k) ^ 2 =
      (((S - 1 : ℕ) : ℝ) * (((S - 1 : ℕ) : ℝ) - 1) * p ^ 2 + ((S - 1 : ℕ) : ℝ) * p) /
        ((S - 1 : ℕ) : ℝ) ^ 2 := by
    simp only [samaniegoStationary_apply, samaniegoEstimate_apply, div_pow, ← mul_div_assoc,
      ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (Nat.choose (S - 1) k : ℝ) * p ^ k * (1 - p) ^ (S - 1 - k) * (k : ℝ) ^ 2),
      show Finset.range S = Finset.range ((S - 1) + 1) from congrArg Finset.range (by omega),
      sum_choose_mul_cast_sq h1 p]
  have hexp : ∑ k : Fin S, samaniegoStationary S p k * (samaniegoEstimate S k - p) ^ 2 =
      ∑ k : Fin S, samaniegoStationary S p k * (samaniegoEstimate S k) ^ 2 -
        2 * p * ∑ k : Fin S, samaniegoStationary S p k * samaniegoEstimate S k +
        p ^ 2 * ∑ k : Fin S, samaniegoStationary S p k := by
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hsq, hmean, hsum1]
  field_simp [hm0]
  ring

/-- **Stationary MSE bound (`lem:biasMSE`)**: for `2 ≤ S` and `p ∈ [0, 1]`,
`MSE = p(1 - p) / (S - 1) ≤ 1 / (4(S - 1)) ≤ 1 / (S - 1)`. -/
theorem samaniegoStationary_mse_le {S : ℕ} {p : ℝ} (hS : 2 ≤ S)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ k : Fin S, samaniegoStationary S p k * (samaniegoEstimate S k - p) ^ 2 ≤
      1 / ((S - 1 : ℕ) : ℝ) := by
  have _ := hp0; have _ := hp1
  rw [samaniegoStationary_mse hS p]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (p - 1 / 2)]) (Nat.cast_nonneg _)

private lemma samaniegoMatrix_mulVec_cast {S : ℕ} (hS : 2 ≤ S) (p : ℝ) (i : Fin S) :
    ∑ j : Fin S, samaniegoMatrix S p i j * (j.val : ℝ) =
      (1 - 1 / ((S - 1 : ℕ) : ℝ)) * (i.val : ℝ) + p := by
  rw [sum_samaniegoMatrix_mul hS p i (fun k ↦ (k : ℝ))]
  have hm0 : ((S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub1 : ((S - 1 - i.val : ℕ) : ℝ) = ((S - 1 : ℕ) : ℝ) - (i.val : ℝ) :=
    Nat.cast_sub (Nat.le_sub_one_of_lt i.isLt)
  have hpred : (i.val : ℝ) * ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) * ((i.val : ℝ) - 1) := by
    cases hi : i.val <;> simp [Nat.cast_add]
  have hinc : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by push_cast; ring
  rw [hsub1, hinc]
  calc (((S - 1 : ℕ) : ℝ) - (i.val : ℝ)) / ((S - 1 : ℕ) : ℝ) * p * ((i.val : ℝ) + 1) +
        (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) * ((i.val - 1 : ℕ) : ℝ) +
        ((i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
          (((S - 1 : ℕ) : ℝ) - (i.val : ℝ)) / ((S - 1 : ℕ) : ℝ) * (1 - p)) * (i.val : ℝ)
      = (((S - 1 : ℕ) : ℝ) - (i.val : ℝ)) / ((S - 1 : ℕ) : ℝ) * p * ((i.val : ℝ) + 1) +
          ((i.val : ℝ) * ((i.val - 1 : ℕ) : ℝ)) / ((S - 1 : ℕ) : ℝ) * (1 - p) +
          ((i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
            (((S - 1 : ℕ) : ℝ) - (i.val : ℝ)) / ((S - 1 : ℕ) : ℝ) * (1 - p)) * (i.val : ℝ) := by
          ring
    _ = _ := by rw [hpred]; field_simp [hm0]; ring

private lemma samaniegoMatrix_mulVec_cast_sq {S : ℕ} (hS : 2 ≤ S) (p : ℝ) (i : Fin S) :
    ∑ j : Fin S, samaniegoMatrix S p i j * (j.val : ℝ) ^ 2 =
      (1 - 2 / ((S - 1 : ℕ) : ℝ)) * (i.val : ℝ) ^ 2 +
        (2 * p + (1 - 2 * p) / ((S - 1 : ℕ) : ℝ)) * (i.val : ℝ) + p := by
  rw [sum_samaniegoMatrix_mul hS p i (fun k ↦ (k : ℝ) ^ 2)]
  have hm0 : ((S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub1 : ((S - 1 - i.val : ℕ) : ℝ) = ((S - 1 : ℕ) : ℝ) - (i.val : ℝ) :=
    Nat.cast_sub (Nat.le_sub_one_of_lt i.isLt)
  have hpred : (i.val : ℝ) * ((i.val - 1 : ℕ) : ℝ) ^ 2 =
      (i.val : ℝ) * ((i.val : ℝ) - 1) ^ 2 := by
    cases hi : i.val <;> simp [Nat.cast_add]
  have hinc : ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1 := by push_cast; ring
  rw [hsub1, hinc]
  calc (((S - 1 : ℕ) : ℝ) - (i.val : ℝ)) / ((S - 1 : ℕ) : ℝ) * p * ((i.val : ℝ) + 1) ^ 2 +
        (i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * (1 - p) * ((i.val - 1 : ℕ) : ℝ) ^ 2 +
        ((i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
          (((S - 1 : ℕ) : ℝ) - (i.val : ℝ)) / ((S - 1 : ℕ) : ℝ) * (1 - p)) * (i.val : ℝ) ^ 2
      = (((S - 1 : ℕ) : ℝ) - (i.val : ℝ)) / ((S - 1 : ℕ) : ℝ) * p * ((i.val : ℝ) + 1) ^ 2 +
          ((i.val : ℝ) * ((i.val - 1 : ℕ) : ℝ) ^ 2) / ((S - 1 : ℕ) : ℝ) * (1 - p) +
          ((i.val : ℝ) / ((S - 1 : ℕ) : ℝ) * p +
            (((S - 1 : ℕ) : ℝ) - (i.val : ℝ)) / ((S - 1 : ℕ) : ℝ) * (1 - p)) *
            (i.val : ℝ) ^ 2 := by ring
    _ = _ := by rw [hpred]; field_simp [hm0]; ring

private lemma samaniegoMatrix_mulVec_err {S : ℕ} (hS : 2 ≤ S) (p : ℝ) (i : Fin S) :
    ∑ j : Fin S, samaniegoMatrix S p i j * (samaniegoEstimate S j - p) =
      (1 - 1 / ((S - 1 : ℕ) : ℝ)) * (samaniegoEstimate S i - p) := by
  have hm0 : ((S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow := samaniegoMatrix_row_sum hS p i
  have h1 := samaniegoMatrix_mulVec_cast hS p i
  simp_rw [samaniegoEstimate_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow,
    one_mul]
  rw [show ∑ j : Fin S, samaniegoMatrix S p i j * ((j.val : ℝ) / ((S - 1 : ℕ) : ℝ)) =
      (∑ j : Fin S, samaniegoMatrix S p i j * (j.val : ℝ)) / ((S - 1 : ℕ) : ℝ) by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, h1]
  field_simp [hm0]; ring

private lemma samaniegoMatrix_mulVec_err_sq {S : ℕ} (hS : 2 ≤ S) (p : ℝ) (i : Fin S) :
    ∑ j : Fin S, samaniegoMatrix S p i j * (samaniegoEstimate S j - p) ^ 2 =
      (1 - 2 / ((S - 1 : ℕ) : ℝ)) * (samaniegoEstimate S i - p) ^ 2 +
        (1 - 2 * p) / ((S - 1 : ℕ) : ℝ) ^ 2 * (samaniegoEstimate S i - p) +
        (2 / ((S - 1 : ℕ) : ℝ)) * (p * (1 - p) / ((S - 1 : ℕ) : ℝ)) := by
  have hm0 : ((S - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrow := samaniegoMatrix_row_sum hS p i
  have h1 := samaniegoMatrix_mulVec_cast hS p i
  have h2 := samaniegoMatrix_mulVec_cast_sq hS p i
  have hexp : ∀ j : Fin S, samaniegoMatrix S p i j * (samaniegoEstimate S j - p) ^ 2 =
      samaniegoMatrix S p i j * (j.val : ℝ) ^ 2 / ((S - 1 : ℕ) : ℝ) ^ 2 -
        2 * p * (samaniegoMatrix S p i j * (j.val : ℝ)) / ((S - 1 : ℕ) : ℝ) +
        samaniegoMatrix S p i j * p ^ 2 := fun j ↦ by
    rw [samaniegoEstimate_apply]; field_simp [hm0]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.sum_mul, hrow, h1, h2, samaniegoEstimate_apply]
  field_simp [hm0]
  ring

private lemma samaniego_sum_vecMul_pow {S : ℕ} (hS : 2 ≤ S) (p : ℝ) {ν : Fin S → ℝ}
    (hsum : ∑ k : Fin S, ν k = 1) (t : ℕ) :
    ∑ k : Fin S, (ν ᵥ* samaniegoMatrix S p ^ t) k = 1 := by
  induction t with
  | zero => simpa using hsum
  | succ t ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    simp_rw [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    calc ∑ i : Fin S, ∑ j : Fin S, (ν ᵥ* samaniegoMatrix S p ^ t) i * samaniegoMatrix S p i j
        = ∑ i : Fin S, (ν ᵥ* samaniegoMatrix S p ^ t) i * ∑ j : Fin S, samaniegoMatrix S p i j :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
      _ = ∑ i : Fin S, (ν ᵥ* samaniegoMatrix S p ^ t) i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [samaniegoMatrix_row_sum hS p i, mul_one]
      _ = 1 := ih

/-- Asymptotic convergence of the bias-estimation MSE for every `2 ≤ S`, `p : ℝ`, and initial
distribution `ν` (`lem:biasMSE`). -/
theorem samaniego_tendsto_mse {S : ℕ} (hS : 2 ≤ S) (p : ℝ) {ν : Fin S → ℝ}
    (hν : IsProbDist ν) :
    Tendsto
      (fun t : ℕ ↦ ∑ k : Fin S, (ν ᵥ* samaniegoMatrix S p ^ t) k * (samaniegoEstimate S k - p) ^ 2)
      atTop (𝓝 (p * (1 - p) / ((S - 1 : ℕ) : ℝ))) := by
  let P := samaniegoMatrix S p
  let m : ℝ := ((S - 1 : ℕ) : ℝ)
  let a : ℝ := 1 - 1 / m
  let b : ℝ := 1 - 2 / m
  let L : ℝ := p * (1 - p) / m
  let v : ℕ → ℝ := fun t ↦ ∑ k : Fin S, (ν ᵥ* P ^ t) k * (samaniegoEstimate S k - p)
  let u : ℕ → ℝ := fun t ↦ ∑ k : Fin S, (ν ᵥ* P ^ t) k * (samaniegoEstimate S k - p) ^ 2
  have hm0 : m ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_step (t : ℕ) : v (t + 1) = a * v t := by
    dsimp only [v]
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    calc ∑ k : Fin S, ((ν ᵥ* P ^ t) ᵥ* P) k * (samaniegoEstimate S k - p)
        = ∑ k : Fin S, (∑ i : Fin S, (ν ᵥ* P ^ t) i * P i k) * (samaniegoEstimate S k - p) := rfl
      _ = ∑ i : Fin S, (ν ᵥ* P ^ t) i * ∑ k : Fin S, P i k * (samaniegoEstimate S k - p) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = a * ∑ i : Fin S, (ν ᵥ* P ^ t) i * (samaniegoEstimate S i - p) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
              rw [samaniegoMatrix_mulVec_err hS p i]; ring
  have hw_step (t : ℕ) : u (t + 1) - L = b * (u t - L) + (1 - 2 * p) / m ^ 2 * v t := by
    have hsumt : ∑ i : Fin S, (ν ᵥ* P ^ t) i = 1 := samaniego_sum_vecMul_pow hS p hν.sum_eq_one t
    have hL : L = b * L + (2 / m) * L := by dsimp [b]; ring
    dsimp only [u, v]
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    have h1 : ∑ k : Fin S, ((ν ᵥ* P ^ t) ᵥ* P) k * (samaniegoEstimate S k - p) ^ 2 =
        ∑ i : Fin S, (ν ᵥ* P ^ t) i * ∑ k : Fin S, P i k * (samaniegoEstimate S k - p) ^ 2 := by
      change ∑ k : Fin S, (∑ i : Fin S, (ν ᵥ* P ^ t) i * P i k) *
        (samaniegoEstimate S k - p) ^ 2 = _
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]
    have h2 : ∑ i : Fin S, (ν ᵥ* P ^ t) i * ∑ k : Fin S, P i k * (samaniegoEstimate S k - p) ^ 2 =
        b * (∑ i : Fin S, (ν ᵥ* P ^ t) i * (samaniegoEstimate S i - p) ^ 2) +
          (1 - 2 * p) / m ^ 2 * (∑ i : Fin S, (ν ᵥ* P ^ t) i * (samaniegoEstimate S i - p)) +
          (2 / m) * L * ∑ i : Fin S, (ν ᵥ* P ^ t) i := by
      have hterm : ∀ i : Fin S,
          (ν ᵥ* P ^ t) i * ∑ k : Fin S, P i k * (samaniegoEstimate S k - p) ^ 2 =
            b * ((ν ᵥ* P ^ t) i * (samaniegoEstimate S i - p) ^ 2) +
              (1 - 2 * p) / m ^ 2 * ((ν ᵥ* P ^ t) i * (samaniegoEstimate S i - p)) +
              (2 / m) * L * (ν ᵥ* P ^ t) i := fun i ↦ by
        rw [samaniegoMatrix_mulVec_err_sq hS p i]; dsimp only [b, L, m]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h2, hsumt, mul_one]
    linarith [hL]
  have hv_eq (t : ℕ) : v t = a ^ t * v 0 := by
    induction t with
    | zero => simp
    | succ t ih => rw [hv_step, ih, pow_succ]; ring
  have hw_eq (t : ℕ) : u t - L = b ^ t * (u 0 - L) + (1 - 2 * p) / m * v 0 * (a ^ t - b ^ t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hw_step t, ih, hv_eq t]
      have hab : b + 1 / m = a := by dsimp [a, b]; ring
      calc b * (b ^ t * (u 0 - L) + (1 - 2 * p) / m * v 0 * (a ^ t - b ^ t)) +
              (1 - 2 * p) / m ^ 2 * (a ^ t * v 0)
          = b ^ (t + 1) * (u 0 - L) +
              (1 - 2 * p) / m * v 0 * (a ^ t * (b + 1 / m) - b ^ (t + 1)) := by
              rw [pow_succ b t]; field_simp [hm0]; ring
        _ = _ := by rw [hab, pow_succ a t]
  by_cases hS2 : S = 2
  · subst hS2
    have hconst : ∀ t ≥ 1, u t = L := fun t ht ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
      have h0 : u 0 - L = (1 - 2 * p) * v 0 := by
        have hsum0 := hν.sum_eq_one
        have h2 (i : Fin 2) : (samaniegoEstimate 2 i - p) ^ 2 - L =
            (1 - 2 * p) * (samaniegoEstimate 2 i - p) := by
          fin_cases i <;> simp [L, m] <;> ring
        have hdiff : u 0 - L = ∑ i : Fin 2, ν i * ((samaniegoEstimate 2 i - p) ^ 2 - L) := by
          simp only [u, pow_zero, Matrix.vecMul_one, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul, hsum0, one_mul]
        rw [hdiff]
        simp_rw [h2, v, pow_zero, Matrix.vecMul_one, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have ha0 : a = 0 := by norm_num [a, m]
      have hk := hw_eq (k + 1)
      rw [ha0, zero_pow (Nat.succ_ne_zero k), zero_sub, h0, show m = 1 by norm_num [m]] at hk
      linarith
    change Tendsto u atTop (𝓝 L)
    rw [tendsto_atTop']
    intro s hs
    exact ⟨1, fun t ht ↦ by rw [hconst t ht]; exact mem_of_mem_nhds hs⟩
  · have hm2 : (2 : ℝ) ≤ m := by
      dsimp [m]; exact_mod_cast (by omega : 2 ≤ S - 1)
    have ha_abs : |a| < 1 := abs_lt.mpr ⟨by
      have : 1 / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2
      dsimp [a]; linarith, by
      have : 0 < 1 / m := by positivity
      dsimp [a]; linarith⟩
    have hb_abs : |b| < 1 := abs_lt.mpr ⟨by
      have : 2 / m ≤ 1 := (div_le_one (by positivity)).mpr hm2
      dsimp [b]; linarith, by
      have : 0 < 2 / m := by positivity
      dsimp [b]; linarith⟩
    have htw : Tendsto (fun t : ℕ ↦ u t - L) atTop (𝓝 0) := by
      have hfn : (fun t : ℕ ↦ u t - L) =
          fun t ↦ b ^ t * (u 0 - L) + (1 - 2 * p) / m * v 0 * (a ^ t - b ^ t) :=
        funext hw_eq
      rw [hfn]
      have hta := tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha_abs
      have htb := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb_abs
      simpa using (htb.mul_const (u 0 - L)).add
        ((hta.sub htb).const_mul ((1 - 2 * p) / m * v 0))
    have hres : Tendsto (fun t : ℕ ↦ (u t - L) + L) atTop (𝓝 (0 + L)) :=
      htw.add tendsto_const_nhds
    simpa [u, L, m, samaniegoEstimate_apply] using hres

/-- For `2 ≤ S` and `p ∈ [0, 1]`, the asymptotic MSE limit is at most `1 / (S - 1)` (`lem:biasMSE`).
-/
theorem samaniego_tendsto_mse_le {S : ℕ} {p : ℝ} (hS : 2 ≤ S) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ν : Fin S → ℝ} (hν : IsProbDist ν) :
    ∃ mse : ℝ, mse ≤ 1 / ((S - 1 : ℕ) : ℝ) ∧
      Tendsto
        (fun t : ℕ ↦
          ∑ k : Fin S, (ν ᵥ* samaniegoMatrix S p ^ t) k * (samaniegoEstimate S k - p) ^ 2)
        atTop (𝓝 mse) := by
  have _ := hp0; have _ := hp1
  exact ⟨p * (1 - p) / ((S - 1 : ℕ) : ℝ),
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (p - 1 / 2)]) (Nat.cast_nonneg _),
    samaniego_tendsto_mse hS p hν⟩

/-- **Stationary Chebyshev error bound for Samaniego's bias estimation machine**: whenever
`1 / (S - 1) ≤ β^2 * δ` (or `1 / (4 * (S - 1)) ≤ β^2 * δ` via `p(1 - p) ≤ 1/4`), the stationary
probability that `|samaniegoEstimate S s - p| > β` is at most `δ`. -/
theorem samaniego_chebyshev_bound {S : ℕ} (hS : 2 ≤ S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {β δ : ℝ} (hβ : 0 < β) (hS_bound : 1 / (4 * ((S - 1 : ℕ) : ℝ)) ≤ β ^ 2 * δ) :
    (by classical exact ∑ s : Fin S,
      if |samaniegoEstimate S s - p| > β then
        samaniegoStationary S p s
      else 0) ≤ δ := by
  classical
  have hπ_prob := samaniegoStationary_isProbDist (by omega : 1 ≤ S) hp0 hp1
  have hterm : ∀ s : Fin S,
      (if |samaniegoEstimate S s - p| > β then samaniegoStationary S p s else 0) ≤
        samaniegoStationary S p s * ((samaniegoEstimate S s - p) ^ 2 / β ^ 2) := fun s ↦ by
    have hπ0 := hπ_prob.nonneg s
    split_ifs with hgt
    · have hsq : β ^ 2 ≤ (samaniegoEstimate S s - p) ^ 2 := by
        have hlt : β < |samaniegoEstimate S s - p| := hgt
        have hle : β ^ 2 ≤ |samaniegoEstimate S s - p| ^ 2 := by nlinarith
        simpa [sq_abs] using hle
      have hdiv : 1 ≤ (samaniegoEstimate S s - p) ^ 2 / β ^ 2 :=
        (one_le_div (sq_pos_of_pos hβ)).mpr hsq
      simpa [mul_one] using mul_le_mul_of_nonneg_left hdiv hπ0
    · exact mul_nonneg hπ0 (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsum_le : (∑ s : Fin S,
      if |samaniegoEstimate S s - p| > β then samaniegoStationary S p s else 0) ≤
      (∑ s : Fin S, samaniegoStationary S p s * (samaniegoEstimate S s - p) ^ 2) / β ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun s _ ↦ by simpa [mul_div_assoc] using hterm s
  have hmse_quarter : ∑ s : Fin S, samaniegoStationary S p s * (samaniegoEstimate S s - p) ^ 2 ≤
      1 / (4 * ((S - 1 : ℕ) : ℝ)) := by
    rw [samaniegoStationary_mse hS p,
      show (1 : ℝ) / (4 * ((S - 1 : ℕ) : ℝ)) = (1 / 4 : ℝ) / ((S - 1 : ℕ) : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (p - 1 / 2)]) (Nat.cast_nonneg _)
  calc (∑ s : Fin S, if |samaniegoEstimate S s - p| > β then samaniegoStationary S p s else 0)
      ≤ (∑ s : Fin S, samaniegoStationary S p s * (samaniegoEstimate S s - p) ^ 2) / β ^ 2 :=
        hsum_le
    _ ≤ (1 / (4 * ((S - 1 : ℕ) : ℝ))) / β ^ 2 :=
        div_le_div_of_nonneg_right hmse_quarter (sq_nonneg β)
    _ ≤ (β ^ 2 * δ) / β ^ 2 :=
        div_le_div_of_nonneg_right hS_bound (sq_nonneg β)
    _ = δ := mul_div_cancel_left₀ δ (sq_pos_of_pos hβ).ne'

/-- Asymptotic finite-state error bound for `biasEstMachine`: for `p ∈ [0, 1]` and
`1 / (4 * (S - 1)) ≤ β^2 * δ`, the limsup error probability of `biasEstMachine S hS` driven by
`bernoulliPMF p` is at most `δ`. -/
theorem biasEst_limsup_errProb_le {S : ℕ} (hS : 2 ≤ S)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {β δ : ℝ} (hβ : 0 < β) (hS_bound : 1 / (4 * ((S - 1 : ℕ) : ℝ)) ≤ β ^ 2 * δ) :
    Filter.limsup (fun t : ℕ ↦ by
      classical exact ∑ s : Fin S,
        if |samaniegoEstimate S s - p| > β then
          ((biasEstMachine S hS).stateDist (bernoulliPMF p hp0 hp1) t s).toReal
        else 0) Filter.atTop ≤ δ := by
  classical
  let bernP := bernoulliPMF p hp0 hp1
  let u : ℕ → ℝ := fun t ↦ ∑ s : Fin S,
    if |samaniegoEstimate S s - p| > β then
      ((biasEstMachine S hS).stateDist bernP t s).toReal
    else 0
  let mseSeq : ℕ → ℝ := fun t ↦ ∑ s : Fin S,
    ((PMF.pure (biasEstMachine S hS).init).toProbDist ᵥ* samaniegoMatrix S p ^ t) s *
      (samaniegoEstimate S s - p) ^ 2
  have hu_le (t : ℕ) : u t ≤ mseSeq t / β ^ 2 := by
    have hvec : ((biasEstMachine S hS).stateDist bernP t).toProbDist =
        (PMF.pure (biasEstMachine S hS).init).toProbDist ᵥ* samaniegoMatrix S p ^ t := by
      rw [(biasEstMachine S hS).stateDist_toProbDist_eq_vecMul bernP t,
        biasEstMachine_transMatrix_bernoulliPMF]
    dsimp only [u, mseSeq]
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hs_eq : ((biasEstMachine S hS).stateDist bernP t s).toReal =
        ((PMF.pure (biasEstMachine S hS).init).toProbDist ᵥ* samaniegoMatrix S p ^ t) s := by
      simpa [PMF.toProbDist_apply] using congrFun hvec s
    rw [← hs_eq]
    have hnn : 0 ≤ ((biasEstMachine S hS).stateDist bernP t s).toReal := ENNReal.toReal_nonneg
    split_ifs with hgt
    · have hsq : β ^ 2 ≤ (samaniegoEstimate S s - p) ^ 2 := by
        have hlt : β < |samaniegoEstimate S s - p| := hgt
        have hle : β ^ 2 ≤ |samaniegoEstimate S s - p| ^ 2 := by nlinarith
        simpa [sq_abs] using hle
      have hdiv : 1 ≤ (samaniegoEstimate S s - p) ^ 2 / β ^ 2 :=
        (one_le_div (sq_pos_of_pos hβ)).mpr hsq
      simpa [mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hdiv hnn
    · exact div_nonneg (mul_nonneg hnn (sq_nonneg _)) (sq_nonneg _)
  have htend_mse : Tendsto (fun t ↦ mseSeq t / β ^ 2) atTop
      (𝓝 ((p * (1 - p) / ((S - 1 : ℕ) : ℝ)) / β ^ 2)) :=
    (samaniego_tendsto_mse hS p
      (PMF.pure (biasEstMachine S hS).init).isProbDist_toProbDist).div_const (β ^ 2)
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≤ ·) u :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0)
      (Eventually.of_forall fun t ↦ Finset.sum_nonneg fun s _ ↦ by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  have hbdd_rhs : Filter.atTop.IsBoundedUnder (· ≤ ·) (fun t ↦ mseSeq t / β ^ 2) :=
    htend_mse.isBoundedUnder_le
  have hlim : Filter.limsup u atTop ≤ (p * (1 - p) / ((S - 1 : ℕ) : ℝ)) / β ^ 2 :=
    (Filter.limsup_le_limsup (Eventually.of_forall hu_le) hcobdd hbdd_rhs).trans_eq
      htend_mse.limsup_eq
  have hquarter : p * (1 - p) / ((S - 1 : ℕ) : ℝ) ≤ 1 / (4 * ((S - 1 : ℕ) : ℝ)) := by
    rw [show (1 : ℝ) / (4 * ((S - 1 : ℕ) : ℝ)) = (1 / 4 : ℝ) / ((S - 1 : ℕ) : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (p - 1 / 2)]) (Nat.cast_nonneg _)
  calc Filter.limsup u atTop
      ≤ (p * (1 - p) / ((S - 1 : ℕ) : ℝ)) / β ^ 2 := hlim
    _ ≤ (1 / (4 * ((S - 1 : ℕ) : ℝ))) / β ^ 2 := div_le_div_of_nonneg_right hquarter (sq_nonneg _)
    _ ≤ (β ^ 2 * δ) / β ^ 2 := div_le_div_of_nonneg_right hS_bound (sq_nonneg _)
    _ = δ := mul_div_cancel_left₀ δ (sq_pos_of_pos hβ).ne'

end Papers.arxiv_2406_06312

end

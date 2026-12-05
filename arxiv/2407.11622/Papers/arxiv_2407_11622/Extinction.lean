module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dongni Zhang and Martina Favero, "Sideward contact tracing in an epidemic model with mixing
groups", arXiv:2407.11622 (v1), https://arxiv.org/abs/2407.11622v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.BranchingProcess.Extinction
public import Papers.arxiv_2407_11622.MacroProcess

import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Extinction Probability and Epidemic Threshold Theorem

This module formalizes Section 5.3 of `arXiv:2407.11622v1`:

1. **Macro generating function and extinction probability**: the probability generating function
   $f_H(s) = \mathbb{E}[s^H] = \mathbb{E}[f_X(s)^N]$ of `macroOffspringLaw` and the macro
   extinction probability $z_{\mathcal{M}} = \mathrm{gwExtinctionProb}(\mathrm{macroOffspringLaw})$
   as the smallest solution in $[0, 1]$ of $f_H(s) = s$.
2. **Individual-process extinction and major-outbreak probabilities**: the single-ancestor
   extinction probability $z_{\mathcal{B}_{CT}} = \mathbb{E}[z_{\mathcal{M}}^J] =
   \frac{\gamma + \delta}{\gamma + \delta + \beta \mu_C (1 - z_{\mathcal{M}})}$, multi-ancestor
   extinction probability $z_{\mathcal{B}_{CT}}^m$, major-outbreak probability
   $1 - z_{\mathcal{B}_{CT}}^m$, and the exact equivalence $z_{\mathcal{B}_{CT}} = 1
   \iff z_{\mathcal{M}} = 1$.
3. **Epidemic threshold theorem (`extinction_threshold_iff`)**: $R_e \le 1$ implies almost-sure
   extinction ($z_{\mathcal{B}_{CT}}^m = 1$), whereas $R_e > 1$ implies strictly positive
   explosion probability $1 - z_{\mathcal{B}_{CT}}^m > 0$ for every initial ancestor count
   $m \ge 1$.

## Main declarations

- `Papers.arxiv_2407_11622.macroOffspringPGF`,
  `Papers.arxiv_2407_11622.macroOffspringPGF_eq_pgf_absorptionTimeLaw`: macro offspring PGF
  $f_H(s) = \mathbb{E}[f_X(s)^N]$.
- `Papers.arxiv_2407_11622.macroExtinctionProb`,
  `Papers.arxiv_2407_11622.isLeast_macroExtinctionProb`: macro extinction probability
  $z_{\mathcal{M}}$ as the least fixed point of $f_H$ in $[0, 1]$.
- `Papers.arxiv_2407_11622.individualExtinctionProb`,
  `Papers.arxiv_2407_11622.individualExtinctionProb_eq_tsum`,
  `Papers.arxiv_2407_11622.individualExtinctionProb_eq`,
  `Papers.arxiv_2407_11622.multiAncestorExtinctionProb`,
  `Papers.arxiv_2407_11622.majorOutbreakProb`: extinction probability $z_{\mathcal{B}_{CT}}$
  for one ancestor and $z_{\mathcal{B}_{CT}}^m$ (with major-outbreak probability
  $1 - z_{\mathcal{B}_{CT}}^m$) for $m$ ancestors.
- `Papers.arxiv_2407_11622.individualExtinctionProb_eq_one_iff`,
  `Papers.arxiv_2407_11622.individualExtinctionProb_lt_one_iff`: equivalence between macro and
  individual extinction ($z_{\mathcal{B}_{CT}} = 1 \iff z_{\mathcal{M}} = 1$).
- `Papers.arxiv_2407_11622.extinction_of_effectiveReprodNumber_le_one`,
  `Papers.arxiv_2407_11622.explosion_of_one_lt_effectiveReprodNumber`,
  `Papers.arxiv_2407_11622.extinction_threshold_iff`: Theorem 5.3.

## Source correspondence

- `main.tex` (`arXiv:2407.11622v1`):
  - Section `\label{sec:extinction}`:
    - `macroOffspringPGF_eq_pgf_absorptionTimeLaw`:
      $f_H(s) = \mathbb{E}[f_X(s)^N]$.
    - `isLeast_macroExtinctionProb`: least root in $[0, 1]$ of $f_H(s) = s$.
    - `individualExtinctionProb_eq_tsum`: `\eqref{eq:extinction_prob_step_1}`.
    - `individualExtinctionProb_eq`: `\eqref{eq:extinction_prob}`.
    - `individualExtinctionProb_eq_one_iff`, `individualExtinctionProb_lt_one_iff`: equivalence
      $z_{\mathcal{B}_{CT}} = 1 \iff z_{\mathcal{M}} = 1$.
    - `extinction_of_effectiveReprodNumber_le_one`,
      `explosion_of_one_lt_effectiveReprodNumber`, `extinction_threshold_iff`:
      Theorem `\label{thm:extinction}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2407_11622

section ExtinctionProbability

/-- Probability generating function $f_H(s) = \mathbb{E}[s^H]$ of the macro-individual
offspring distribution `macroOffspringLaw M β γ δ p`. -/
def macroOffspringPGF (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) (s : ℝ) : ℝ :=
  TauCeti.Probability.pgf id (macroOffspringLaw M β γ δ p) s

/-- Definitional unfolding of `Papers.arxiv_2407_11622.macroOffspringPGF`. -/
theorem macroOffspringPGF_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) (s : ℝ) :
    macroOffspringPGF M β γ δ p s =
      TauCeti.Probability.pgf id (macroOffspringLaw M β γ δ p) s := rfl

/-- Composition formula $f_H(s) = \mathbb{E}[f_X(s)^N]$ with
$f_X(s) = \frac{\gamma + \delta}{\gamma + \delta + \beta \mu_C (1 - s)}$ for $s \in [-1, 1]$. -/
theorem macroOffspringPGF_eq_pgf_absorptionTimeLaw (M : MixingGroup) {β γ δ : ℝ}
    (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    macroOffspringPGF M β γ δ p s =
      TauCeti.Probability.pgf id (absorptionTimeLaw M.mixedBinomial γ δ p)
        ((γ + δ) / (γ + δ + β * M.meanSize * (1 - s))) := by
  have habs : |s| ≤ 1 := abs_le.mpr hs
  rw [macroOffspringPGF_def, macroOffspringLaw_def,
    ProbabilityTheory.pgf_compoundRandomSumMeasure _ _ hs,
    pgf_birthEventMeasure hβ hγδ habs]

/-- Extinction probability $z_{\mathcal{M}}$ of the macro branching process $\mathcal{M}$
initiated with one macro-individual. -/
def macroExtinctionProb (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) : ℝ :=
  ProbabilityTheory.gwExtinctionProb (macroOffspringLaw M β γ δ p)

/-- Definitional unfolding of `Papers.arxiv_2407_11622.macroExtinctionProb`. -/
theorem macroExtinctionProb_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    macroExtinctionProb M β γ δ p =
      ProbabilityTheory.gwExtinctionProb (macroOffspringLaw M β γ δ p) := rfl

/-- The macro extinction probability $z_{\mathcal{M}}$ lies in $[0, 1]$. -/
theorem macroExtinctionProb_mem_Icc (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    macroExtinctionProb M β γ δ p ∈ Icc (0 : ℝ) 1 :=
  ProbabilityTheory.gwExtinctionProb_mem_Icc _

/-- Fixed-point equation $f_H(z_{\mathcal{M}}) = z_{\mathcal{M}}$. -/
theorem macroOffspringPGF_macroExtinctionProb (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    macroOffspringPGF M β γ δ p (macroExtinctionProb M β γ δ p) =
      macroExtinctionProb M β γ δ p :=
  ProbabilityTheory.pgf_gwExtinctionProb _

/-- Variational characterization: $z_{\mathcal{M}}$ is the smallest solution in $[0, 1]$ of
$f_H(s) = s$. -/
theorem isLeast_macroExtinctionProb (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    IsLeast {q ∈ Icc (0 : ℝ) 1 | macroOffspringPGF M β γ δ p q = q}
      (macroExtinctionProb M β γ δ p) :=
  ProbabilityTheory.isLeast_gwExtinctionProb _

/-- Extinction probability $z_{\mathcal{B}_{CT}} = \mathbb{E}[z_{\mathcal{M}}^J]$ of the
individual branching process $\mathcal{B}_{CT}$ initiated with a single ancestor. -/
def individualExtinctionProb (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) : ℝ :=
  TauCeti.Probability.pgf id (birthEventMeasure M β (γ + δ))
    (macroExtinctionProb M β γ δ p)

/-- Definitional unfolding of `Papers.arxiv_2407_11622.individualExtinctionProb`. -/
theorem individualExtinctionProb_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) :
    individualExtinctionProb M β γ δ p =
      TauCeti.Probability.pgf id (birthEventMeasure M β (γ + δ))
        (macroExtinctionProb M β γ δ p) := rfl

/-- Series expansion
$z_{\mathcal{B}_{CT}} = \sum_{j=0}^\infty z_{\mathcal{M}}^j
\left(\frac{\beta \mu_C}{\gamma + \delta + \beta \mu_C}\right)^j
\frac{\gamma + \delta}{\gamma + \delta + \beta \mu_C}$ over the ancestor's birth-event count $J$. -/
theorem individualExtinctionProb_eq_tsum (M : MixingGroup) {β γ δ : ℝ}
    (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    individualExtinctionProb M β γ δ p =
      ∑' j : ℕ, (macroExtinctionProb M β γ δ p) ^ j *
        ((β * M.meanSize / (γ + δ + β * M.meanSize)) ^ j *
          ((γ + δ) / (γ + δ + β * M.meanSize))) := by
  have hz : macroExtinctionProb M β γ δ p ∈ Icc (0 : ℝ) 1 :=
    macroExtinctionProb_mem_Icc M β γ δ p
  have habs : |macroExtinctionProb M β γ δ p| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
  have hint : Integrable (fun j : ℕ ↦ (macroExtinctionProb M β γ δ p) ^ (id j))
      (birthEventMeasure M β (γ + δ)) :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs
  rw [individualExtinctionProb_def, TauCeti.Probability.pgf_def, integral_countable hint]
  refine tsum_congr fun j ↦ ?_
  rw [smul_eq_mul, id_eq, birthEventMeasure_real_singleton hβ hγδ j]
  have hadd : β * M.meanSize + (γ + δ) = γ + δ + β * M.meanSize := by ring
  rw [hadd]
  ring

/-- Closed-form expression
$z_{\mathcal{B}_{CT}} = \frac{\gamma + \delta}{\gamma + \delta + \beta \mu_C (1 - z_{\mathcal{M}})}$
for the single-ancestor extinction probability of $\mathcal{B}_{CT}$. -/
theorem individualExtinctionProb_eq (M : MixingGroup) {β γ δ : ℝ}
    (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    individualExtinctionProb M β γ δ p =
      (γ + δ) / (γ + δ + β * M.meanSize * (1 - macroExtinctionProb M β γ δ p)) := by
  have hz : macroExtinctionProb M β γ δ p ∈ Icc (0 : ℝ) 1 :=
    macroExtinctionProb_mem_Icc M β γ δ p
  have habs : |macroExtinctionProb M β γ δ p| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
  rw [individualExtinctionProb_def, pgf_birthEventMeasure hβ hγδ habs]

/-- The single-ancestor extinction probability $z_{\mathcal{B}_{CT}}$ lies in $[0, 1]$. -/
theorem individualExtinctionProb_mem_Icc (M : MixingGroup) {β γ δ : ℝ}
    (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    individualExtinctionProb M β γ δ p ∈ Icc (0 : ℝ) 1 := by
  have hz := macroExtinctionProb_mem_Icc M β γ δ p
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have h1z : 0 ≤ 1 - macroExtinctionProb M β γ δ p := sub_nonneg.mpr hz.2
  have hden : 0 < γ + δ + β * M.meanSize * (1 - macroExtinctionProb M β γ δ p) := by
    positivity
  rw [individualExtinctionProb_eq M hβ hγδ p]
  refine ⟨div_nonneg hγδ.le hden.le, (div_le_one hden).mpr ?_⟩
  linarith [mul_nonneg (mul_nonneg hβ hμ.le) h1z]

/-- Extinction probability $z_{\mathcal{B}_{CT}}^m$ of $\mathcal{B}_{CT}$ initiated with $m$
independent ancestors. -/
def multiAncestorExtinctionProb (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) (m : ℕ) : ℝ :=
  (individualExtinctionProb M β γ δ p) ^ m

/-- Definitional unfolding of `Papers.arxiv_2407_11622.multiAncestorExtinctionProb`. -/
theorem multiAncestorExtinctionProb_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) (m : ℕ) :
    multiAncestorExtinctionProb M β γ δ p m =
      (individualExtinctionProb M β γ δ p) ^ m := rfl

/-- Major-outbreak (non-extinction / explosion) probability $1 - z_{\mathcal{B}_{CT}}^m$ of
$\mathcal{B}_{CT}$ initiated with $m$ ancestors. -/
def majorOutbreakProb (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) (m : ℕ) : ℝ :=
  1 - multiAncestorExtinctionProb M β γ δ p m

/-- Definitional unfolding of `Papers.arxiv_2407_11622.majorOutbreakProb`. -/
theorem majorOutbreakProb_def (M : MixingGroup) (β γ δ : ℝ) (p : unitInterval) (m : ℕ) :
    majorOutbreakProb M β γ δ p m =
      1 - multiAncestorExtinctionProb M β γ δ p m := rfl

/-- Equivalence $z_{\mathcal{B}_{CT}} = 1 \iff z_{\mathcal{M}} = 1$ between almost-sure extinction
of the individual process $\mathcal{B}_{CT}$ and of the macro process $\mathcal{M}$ whenever
$\beta > 0$ and $\gamma + \delta > 0$. -/
theorem individualExtinctionProb_eq_one_iff (M : MixingGroup) {β γ δ : ℝ}
    (hβ : 0 < β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    individualExtinctionProb M β γ δ p = 1 ↔ macroExtinctionProb M β γ δ p = 1 := by
  have hz := macroExtinctionProb_mem_Icc M β γ δ p
  have hμ : 0 < M.meanSize := M.meanSize_pos
  have h1z : 0 ≤ 1 - macroExtinctionProb M β γ δ p := sub_nonneg.mpr hz.2
  have hden : γ + δ + β * M.meanSize * (1 - macroExtinctionProb M β γ δ p) ≠ 0 := by
    positivity
  rw [individualExtinctionProb_eq M hβ.le hγδ p, div_eq_one_iff_eq hden]
  constructor
  · intro heq
    have hprod : β * M.meanSize * (1 - macroExtinctionProb M β γ δ p) = 0 := by linarith
    have hsub0 : 1 - macroExtinctionProb M β γ δ p = 0 := by
      rcases mul_eq_zero.mp hprod with hβμ | hsub
      · exfalso
        exact (mul_pos hβ hμ).ne' hβμ
      · exact hsub
    linarith
  · intro hz1
    rw [hz1, sub_self, mul_zero, add_zero]

/-- Equivalence $z_{\mathcal{B}_{CT}} < 1 \iff z_{\mathcal{M}} < 1$ between positive survival
probability of $\mathcal{B}_{CT}$ and of $\mathcal{M}$ whenever $\beta > 0$ and
$\gamma + \delta > 0$. -/
theorem individualExtinctionProb_lt_one_iff (M : MixingGroup) {β γ δ : ℝ}
    (hβ : 0 < β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    individualExtinctionProb M β γ δ p < 1 ↔ macroExtinctionProb M β γ δ p < 1 := by
  have hzM := macroExtinctionProb_mem_Icc M β γ δ p
  have hzB := individualExtinctionProb_mem_Icc M hβ.le hγδ p
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have heq : macroExtinctionProb M β γ δ p = 1 := le_antisymm hzM.2 hge
    have heqB : individualExtinctionProb M β γ δ p = 1 :=
      (individualExtinctionProb_eq_one_iff M hβ hγδ p).mpr heq
    linarith
  · intro hlt
    by_contra hge
    push Not at hge
    have heqB : individualExtinctionProb M β γ δ p = 1 := le_antisymm hzB.2 hge
    have heq : macroExtinctionProb M β γ δ p = 1 :=
      (individualExtinctionProb_eq_one_iff M hβ hγδ p).mp heqB
    linarith

private lemma pgf_zero_eq_measureReal_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    TauCeti.Probability.pgf id μ 0 = μ.real {0} := by
  have hint : Integrable (fun k : ℕ ↦ (0 : ℝ) ^ (id k)) μ :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id (by norm_num)
  rw [TauCeti.Probability.pgf_def, integral_countable hint, tsum_eq_single 0]
  · simp [smul_eq_mul]
  · intro k hk
    simp [hk]

/-- Non-degeneracy of the macro offspring law: `(macroOffspringLaw M β γ δ p).real {1} < 1`
whenever $\beta \ge 0$ and $\gamma + \delta > 0$, because $H = 0$ occurs with strictly positive
probability. -/
theorem macroOffspringLaw_real_one_lt_one (M : MixingGroup) {β γ δ : ℝ}
    (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) :
    (macroOffspringLaw M β γ δ p).real {1} < 1 := by
  have hμ : 0 < M.meanSize := M.meanSize_pos
  set r : ℝ := (γ + δ) / (γ + δ + β * M.meanSize)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [mul_nonneg hβ hμ.le]
  have hzero_real : 0 < (macroOffspringLaw M β γ δ p).real {0} := by
    rw [← pgf_zero_eq_measureReal_zero, ← macroOffspringPGF_def,
      macroOffspringPGF_eq_pgf_absorptionTimeLaw M hβ hγδ p ⟨by norm_num, zero_le_one⟩]
    have hsub : (γ + δ) / (γ + δ + β * M.meanSize * (1 - 0)) = r := by
      simp [r]
    rw [hsub]
    have hint : Integrable (fun n : ℕ ↦ r ^ (id n)) (absorptionTimeLaw M.mixedBinomial γ δ p) :=
      TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
        (abs_le.mpr ⟨by linarith, hr_le⟩)
    have hsum_prob : Summable (fun n : ℕ ↦ (absorptionTimeLaw M.mixedBinomial γ δ p).real {n}) := by
      simpa using summable_measureReal_mul_norm_of_integrable
        (integrable_const (1 : ℝ) : Integrable (fun _ : ℕ ↦ (1 : ℝ))
          (absorptionTimeLaw M.mixedBinomial γ δ p))
    have htsum_eq : ∑' n : ℕ, (absorptionTimeLaw M.mixedBinomial γ δ p).real {n} = 1 := by
      have h1 := integral_countable (integrable_const (1 : ℝ) :
        Integrable (fun _ : ℕ ↦ (1 : ℝ)) (absorptionTimeLaw M.mixedBinomial γ δ p))
      simpa [smul_eq_mul] using h1.symm
    have hsum_r : Summable (fun n : ℕ ↦
        r ^ n * (absorptionTimeLaw M.mixedBinomial γ δ p).real {n}) := by
      refine hsum_prob.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      exact mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ hr_pos.le hr_le)
    rw [TauCeti.Probability.pgf_def, integral_countable hint]
    have hcongr : (∑' n : ℕ, (absorptionTimeLaw M.mixedBinomial γ δ p).real {n} • r ^ (id n)) =
        ∑' n : ℕ, r ^ n * (absorptionTimeLaw M.mixedBinomial γ δ p).real {n} := by
      refine tsum_congr fun n ↦ ?_
      rw [smul_eq_mul, id_eq, mul_comm]
    rw [hcongr]
    have hex : ∃ n : ℕ, 0 < (absorptionTimeLaw M.mixedBinomial γ δ p).real {n} := by
      by_contra hall
      push Not at hall
      have h0 : ∀ n : ℕ, (absorptionTimeLaw M.mixedBinomial γ δ p).real {n} = 0 :=
        fun n ↦ le_antisymm (hall n) measureReal_nonneg
      rw [tsum_congr h0, tsum_zero] at htsum_eq
      exact zero_ne_one htsum_eq
    obtain ⟨n, hn⟩ := hex
    exact lt_of_lt_of_le (mul_pos (pow_pos hr_pos n) hn)
      (hsum_r.le_tsum n (fun k _ ↦ by positivity))
  have hdisj : Disjoint ({0} : Set ℕ) ({1} : Set ℕ) := Set.disjoint_singleton.mpr (by omega)
  have hsum_le : (macroOffspringLaw M β γ δ p).real {0} +
      (macroOffspringLaw M β γ δ p).real {1} ≤ 1 := by
    rw [← measureReal_union hdisj (measurableSet_singleton 1)]
    exact measureReal_le_one
  linarith

/-- Subcritical and critical extinction regime: when $R_e \le 1$, both $\mathcal{M}$ and
$\mathcal{B}_{CT}$ go extinct with probability $1$ ($z_{\mathcal{M}} = 1$, $z_{\mathcal{B}_{CT}}^m
= 1$, and $1 - z_{\mathcal{B}_{CT}}^m = 0$). -/
theorem extinction_of_effectiveReprodNumber_le_one (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ)
    (p : unitInterval) (hRe : effectiveReprodNumber M β γ δ p ≤ 1) :
    macroExtinctionProb M β γ δ p = 1 ∧
      individualExtinctionProb M β γ δ p = 1 ∧
      ∀ m : ℕ, multiAncestorExtinctionProb M β γ δ p m = 1 ∧
        majorOutbreakProb M β γ δ p m = 0 := by
  have hzM : macroExtinctionProb M β γ δ p = 1 := by
    rcases lt_or_eq_of_le hRe with hlt | heq
    · have _ : ProbabilityTheory.IsSubcriticalOffspring (macroOffspringLaw M β γ δ p) :=
        ⟨inferInstance, hlt⟩
      exact ProbabilityTheory.gwExtinctionProb_eq_one_of_isSubcriticalOffspring _
    · have _ : ProbabilityTheory.IsCriticalOffspring (macroOffspringLaw M β γ δ p) :=
        ⟨inferInstance, heq⟩
      exact ProbabilityTheory.gwExtinctionProb_eq_one_of_isCriticalOffspring _
        (macroOffspringLaw_real_one_lt_one M hβ hγδ p)
  have hzB : individualExtinctionProb M β γ δ p = 1 := by
    rw [individualExtinctionProb_eq M hβ hγδ p, hzM, sub_self, mul_zero, add_zero,
      div_self hγδ.ne']
  refine ⟨hzM, hzB, fun m ↦ ?_⟩
  rw [majorOutbreakProb_def, multiAncestorExtinctionProb_def, hzB, one_pow, sub_self]
  exact ⟨rfl, rfl⟩

/-- Supercritical explosion regime: when $R_e > 1$, for every initial ancestor count $m \ge 1$ the
process $\mathcal{B}_{CT}$ explodes with strictly positive probability $1 - z_{\mathcal{B}_{CT}}^m
> 0$ and goes extinct with complementary probability $z_{\mathcal{B}_{CT}}^m < 1$. -/
theorem explosion_of_one_lt_effectiveReprodNumber (M : MixingGroup)
    [HasFiniteOffspringMean M.mixedBinomial] {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ)
    (p : unitInterval) (hRe : 1 < effectiveReprodNumber M β γ δ p) :
    macroExtinctionProb M β γ δ p < 1 ∧
      individualExtinctionProb M β γ δ p < 1 ∧
      ∀ {m : ℕ}, 1 ≤ m →
        multiAncestorExtinctionProb M β γ δ p m < 1 ∧
          0 < majorOutbreakProb M β γ δ p m := by
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne hβ ?_
    rintro rfl
    have h0 : effectiveReprodNumber M 0 γ δ p = 0 := by
      rw [effectiveReprodNumber_eq_mul_offspringMean M le_rfl hγδ p]
      ring
    linarith
  have _ : ProbabilityTheory.IsSupercriticalOffspring (macroOffspringLaw M β γ δ p) :=
    ⟨inferInstance, hRe⟩
  have hzM : macroExtinctionProb M β γ δ p < 1 :=
    ProbabilityTheory.gwExtinctionProb_lt_one_of_isSupercriticalOffspring _
  have hzB : individualExtinctionProb M β γ δ p < 1 :=
    (individualExtinctionProb_lt_one_iff M hβ_pos hγδ p).mpr hzM
  have hzB_nn : 0 ≤ individualExtinctionProb M β γ δ p :=
    (individualExtinctionProb_mem_Icc M hβ hγδ p).1
  refine ⟨hzM, hzB, fun {m} hm ↦ ?_⟩
  have hpow : multiAncestorExtinctionProb M β γ δ p m < 1 := by
    rw [multiAncestorExtinctionProb_def]
    exact pow_lt_one₀ hzB_nn hzB (by omega)
  refine ⟨hpow, ?_⟩
  rw [majorOutbreakProb_def]
  linarith

/-- Sharp threshold characterization: for any initial number of ancestors $m \ge 1$ and
$\beta \ge 0$, $\gamma + \delta > 0$, a major outbreak occurs with strictly positive probability
($1 - z_{\mathcal{B}_{CT}}^m > 0$) if and only if $R_e > 1$, and almost-sure extinction
($z_{\mathcal{B}_{CT}}^m = 1$) holds if and only if $R_e \le 1$. -/
theorem extinction_threshold_iff (M : MixingGroup) [HasFiniteOffspringMean M.mixedBinomial]
    {β γ δ : ℝ} (hβ : 0 ≤ β) (hγδ : 0 < γ + δ) (p : unitInterval) {m : ℕ} (hm : 1 ≤ m) :
    (0 < majorOutbreakProb M β γ δ p m ↔ 1 < effectiveReprodNumber M β γ δ p) ∧
      (multiAncestorExtinctionProb M β γ δ p m = 1 ↔
        effectiveReprodNumber M β γ δ p ≤ 1) := by
  refine ⟨⟨fun hpos ↦ ?_, fun hgt ↦
      ((explosion_of_one_lt_effectiveReprodNumber M hβ hγδ p hgt).2.2 hm).2⟩,
    ⟨fun heq ↦ ?_, fun hle ↦
      ((extinction_of_effectiveReprodNumber_le_one M hβ hγδ p hle).2.2 m).1⟩⟩
  · by_contra hle
    push Not at hle
    have h0 := ((extinction_of_effectiveReprodNumber_le_one M hβ hγδ p hle).2.2 m).2
    linarith
  · by_contra hgt
    push Not at hgt
    have hlt := ((explosion_of_one_lt_effectiveReprodNumber M hβ hγδ p hgt).2.2 hm).1
    linarith

end ExtinctionProbability

end Papers.arxiv_2407_11622

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Characterization of the Stochastic Intensity Process (Section 3)

This module formalizes Section 3 (`The Intensity Process`, `Property \ref{binary}`, and
`Property \ref{exponential}`) of Xinlong Du and Harsha Honnappa, *Renewal Processes Represented as
Doubly Stochastic Poisson Processes* (`arXiv:2409.18362v1`):

1. **Coinciding-points bisection limit (Eqs. `\label{renewal}` and `\label{dspp}`)**:
   along the midpoint bisection sequence `t_{i,j} = t + (t_i - t) / 2^j ↓ t`, equating the
   stationary renewal product density `(1 / μ) ∏_{i=2}^n f(t_{i,j} - t_{i-1,j})` with the DSPP
   product density `𝔼[∏_{i=1}^n Λ(t_{i,j}) ∏_{i=1}^{n-1} exp(-∫_{t_{i,j}}^{t_{i+1,j}} Λ(s) ds)]`
   and passing to `j → ∞` yields the moment identity `𝔼[Λ(t)^n] = (1 / μ) f(0)^{n-1}` for all
   `n ≥ 1`. (We also record `rawPaperBisectionSeq` for the raw sign typo `(t_{i,j-1} - t) / 2` in
   the source text, which converges to `-t`.)
2. **Two-point support and positivity of `f(0)` (`Property \ref{binary}`)**:
   from `n = 2, 3, 4`, `𝔼[Λ(t)^2 (Λ(t) - f(0))^2] = 0`, so `Λ(t) ∈ {0, f(0)}` almost surely;
   combining with `𝔼[Λ(t)] = 1 / μ > 0` (and small-`t` asymptotics `F(t) = o(t)` vs `Θ(t)`) proves
   `λ := f(0) > 0`, `Λ(t) ∈ {0, λ}` a.s., and `ℙ(Λ(t) = λ) = 1 / (λ μ)`.
3. **Memoryless sojourn time (`Property \ref{exponential}`)**:
   any non-degenerate memoryless survival function `S(s + t) = S(s) S(t)` on `[0, ∞)` is uniquely
   exponential `S(t) = exp(-k t)` with `k > 0` and mean `1 / k`.

## Main declarations

* `Papers.arxiv_2409_18362.bisectionSeq`, `bisectionSeq_zero`, `bisectionSeq_succ`,
  `bisectionSeq_strictMono`, `tendsto_bisectionSeq`, `rawPaperBisectionSeq`,
  `tendsto_rawPaperBisectionSeq`.
* `Papers.arxiv_2409_18362.renewalProductDensity`, `dsppProductDensity`,
  `tendsto_renewalProductDensity_bisection`, `tendsto_dsppProductDensity_bisection`,
  `moment_matching_of_coinciding_densities`.
* `Papers.arxiv_2409_18362.integral_sq_mul_sub_sq_eq_zero`,
  `Papers.arxiv_2409_18362.ae_mem_zero_or_density_zero`,
  `Papers.arxiv_2409_18362.density_zero_pos_of_moment_matching`,
  `Papers.arxiv_2409_18362.small_time_asymptotic_contradiction_of_deriv_zero`,
  `Papers.arxiv_2409_18362.prob_intensity_eq_lam_and_zero`.
* `Papers.arxiv_2409_18362.IsMemorylessSurvival`, `isMemorylessSurvival_def`,
  `isMemorylessSurvival_iff`, `existsUnique_rate_of_isMemorylessSurvival`,
  `hasLaw_of_isMemorylessSurvival`.

## Source correspondence

* Section 3 of `main.tex`:
  `bisectionSeq`, `renewalProductDensity`, `dsppProductDensity`,
  `tendsto_renewalProductDensity_bisection`, `tendsto_dsppProductDensity_bisection`,
  `moment_matching_of_coinciding_densities`.
* Section 3 (`Property \ref{binary}`) of `main.tex`:
  `integral_sq_mul_sub_sq_eq_zero`, `ae_mem_zero_or_density_zero`,
  `density_zero_pos_of_moment_matching`, `small_time_asymptotic_contradiction_of_deriv_zero`,
  `prob_intensity_eq_lam_and_zero`.
* Section 3 (`Property \ref{exponential}`) of `main.tex`:
  `IsMemorylessSurvival`, `existsUnique_rate_of_isMemorylessSurvival`,
  `hasLaw_of_isMemorylessSurvival`.

## Formalization Notes

* At `main.tex:66`, the bisection recurrence is written
  `t_{i,j} = \frac{1}{2}(t_{i,j-1} - t)`, which converges to `-t` rather than `t` when `t \ne 0`
  (`tendsto_rawPaperBisectionSeq`). Using the midpoint recurrence
  `t_{i,j} = \frac{1}{2}(t_{i,j-1} + t) = t + 2^{-j}(t_i - t)` (`bisectionSeq`) restores
  convergence to `t` for every `t`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Bisection sequences and coinciding-points product densities -/

section CoincidingPoints

/-- Midpoint bisection sequence `t_{i,j} = t + (t_i - t) / 2^j` approaching `t` from above for
`t < t_1 < ⋯ < t_n`. -/
def bisectionSeq {n : ℕ} (t : ℝ) (ts : Fin n → ℝ) (j : ℕ) (i : Fin n) : ℝ :=
  t + (ts i - t) / (2 : ℝ) ^ j

/-- Initial step `j = 0` of `bisectionSeq` recovers `ts i`. -/
@[simp, grind =]
theorem bisectionSeq_zero {n : ℕ} (t : ℝ) (ts : Fin n → ℝ) (i : Fin n) :
    bisectionSeq t ts 0 i = ts i := by
  simp [bisectionSeq]

/-- Midpoint recurrence `t_{i, j+1} = (t_{i, j} + t) / 2` for `bisectionSeq`. -/
theorem bisectionSeq_succ {n : ℕ} (t : ℝ) (ts : Fin n → ℝ) (j : ℕ) (i : Fin n) :
    bisectionSeq t ts (j + 1) i = (bisectionSeq t ts j i + t) / 2 := by
  simp only [bisectionSeq, pow_succ]
  ring

/-- Every point of `bisectionSeq t ts j` stays strictly above `t` when `t < ts i`. -/
theorem bisectionSeq_gt_of_gt {n : ℕ} {t : ℝ} {ts : Fin n → ℝ} {i : Fin n} (hti : t < ts i)
    (j : ℕ) : t < bisectionSeq t ts j i := by
  dsimp only [bisectionSeq]
  have hpos : 0 < (ts i - t) / (2 : ℝ) ^ j := div_pos (sub_pos.mpr hti) (by positivity)
  linarith

/-- Strict monotonicity in `i : Fin n` is preserved at every bisection level `j`. -/
theorem bisectionSeq_strictMono {n : ℕ} (t : ℝ) {ts : Fin n → ℝ} (hts : StrictMono ts) (j : ℕ) :
    StrictMono (bisectionSeq t ts j) := by
  intro i₁ i₂ hlt
  dsimp only [bisectionSeq]
  have hsub : ts i₁ - t < ts i₂ - t := sub_lt_sub_right (hts hlt) t
  linarith [div_lt_div_of_pos_right hsub (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]

/-- Convergence `bisectionSeq t ts j i → t` as `j → ∞`. -/
theorem tendsto_bisectionSeq {n : ℕ} (t : ℝ) (ts : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun j ↦ bisectionSeq t ts j i) atTop (𝓝 t) := by
  have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun j : ℕ ↦ t + (ts i - t) * (1 / 2 : ℝ) ^ j) atTop
      (𝓝 (t + (ts i - t) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  rw [mul_zero, add_zero] at hmul
  refine hmul.congr fun j ↦ ?_
  simp [bisectionSeq, div_eq_mul_inv]

/-- Right-sided convergence of consecutive gaps `t_{i₂,j} - t_{i₁,j} → 0⁺` for `i₁ < i₂`. -/
theorem tendsto_bisectionSeq_sub_nhdsGT {n : ℕ} (t : ℝ) {ts : Fin n → ℝ} (hts : StrictMono ts)
    {i₁ i₂ : Fin n} (hlt : i₁ < i₂) :
    Tendsto (fun j ↦ bisectionSeq t ts j i₂ - bisectionSeq t ts j i₁) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun j ↦ sub_pos.mpr (bisectionSeq_strictMono t hts j hlt)⟩
  simpa using (tendsto_bisectionSeq t ts i₂).sub (tendsto_bisectionSeq t ts i₁)

/-- Raw recurrence `t_{i,j} = (t_{i,j-1} - t) / 2` printed at `main.tex:66` (see
`README.md#formalization-notes`). -/
def rawPaperBisectionSeq {n : ℕ} (t : ℝ) (ts : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => ts
  | j + 1 => fun i ↦ (rawPaperBisectionSeq t ts j i - t) / 2

/-- Closed form `rawPaperBisectionSeq t ts j i = -t + (ts i + t) / 2^j`. -/
theorem rawPaperBisectionSeq_eq {n : ℕ} (t : ℝ) (ts : Fin n → ℝ) (j : ℕ) (i : Fin n) :
    rawPaperBisectionSeq t ts j i = -t + (ts i + t) / (2 : ℝ) ^ j := by
  induction j with
  | zero => simp [rawPaperBisectionSeq]
  | succ j ih =>
    simp only [rawPaperBisectionSeq, ih, pow_succ]
    ring

/-- The raw recurrence `rawPaperBisectionSeq` converges to `-t` (which equals `t` iff `t = 0`). -/
theorem tendsto_rawPaperBisectionSeq {n : ℕ} (t : ℝ) (ts : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun j ↦ rawPaperBisectionSeq t ts j i) atTop (𝓝 (-t)) := by
  have hpow : Tendsto (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun j : ℕ ↦ -t + (ts i + t) * (1 / 2 : ℝ) ^ j) atTop
      (𝓝 (-t + (ts i + t) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  rw [mul_zero, add_zero] at hmul
  refine hmul.congr fun j ↦ ?_
  simp [rawPaperBisectionSeq_eq, div_eq_mul_inv]

/-- Stationary renewal `n`-point product density `(1 / μ) ∏_{i=1}^{n-1} f(x_{i+1} - x_i)`
(Eq. `\label{renewal}` of `main.tex`). -/
def renewalProductDensity (μ : ℝ) (f : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / μ) * ∏ i : Fin (n - 1), f (x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩)

/-- DSPP `n`-point product density
`𝔼[∏_{i=1}^n Λ(x_i) ∏_{i=1}^{n-1} exp(-∫_{x_i}^{x_{i+1}} Λ(s) ds)]` (Eq. `\label{dspp}`). -/
def dsppProductDensity {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Λ : ℝ → Ω → ℝ)
    {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∫ ω, (∏ i : Fin n, Λ (x i) ω) *
    (∏ i : Fin (n - 1), Real.exp (-∫ s in Set.Ioc (x ⟨i.1, by omega⟩) (x ⟨i.1 + 1, by omega⟩),
      Λ s ω)) ∂P

private lemma tendsto_finset_prod' {ι : Type*} (s : Finset ι) {g : ℕ → ι → ℝ} {c : ι → ℝ}
    (hg : ∀ i ∈ s, Tendsto (fun j ↦ g j i) atTop (𝓝 (c i))) :
    Tendsto (fun j ↦ ∏ i ∈ s, g j i) atTop (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Limit of the stationary renewal product density along `bisectionSeq`: when `f` is
right-continuous at `0`, `renewalProductDensity μ f (bisectionSeq t ts j) → (1 / μ) * f 0 ^ (n - 1)`
as `j → ∞`. -/
theorem tendsto_renewalProductDensity_bisection {n : ℕ} (μ : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousWithinAt f (Set.Ici 0) 0) (t : ℝ) {ts : Fin n → ℝ} (hts : StrictMono ts) :
    Tendsto (fun j ↦ renewalProductDensity μ f (bisectionSeq t ts j)) atTop
      (𝓝 ((1 / μ) * f 0 ^ (n - 1))) := by
  have hprod : Tendsto
      (fun j ↦ ∏ i : Fin (n - 1),
        f (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩ - bisectionSeq t ts j ⟨i.1, by omega⟩))
      atTop (𝓝 (∏ _ : Fin (n - 1), f 0)) := by
    refine tendsto_finset_prod' Finset.univ fun i _ ↦ ?_
    have hsub := tendsto_bisectionSeq_sub_nhdsGT t hts
      (show (⟨i.1, by omega⟩ : Fin n) < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self i.1)
    exact hf.tendsto.comp (tendsto_nhdsWithin_mono_right Set.Ioi_subset_Ici_self hsub)
  simpa only [renewalProductDensity, Finset.prod_const, Finset.card_fin] using
    tendsto_const_nhds.mul hprod

/-- Limit of the DSPP product density along `bisectionSeq` via Dominated Convergence Theorem:
for a bounded nonnegative right-continuous intensity process `Λ`,
`dsppProductDensity P Λ (bisectionSeq t ts j) → ∫ ω, (Λ t ω) ^ n ∂P` as `j → ∞`. -/
theorem tendsto_dsppProductDensity_bisection {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    {n : ℕ} {t : ℝ} {ts : Fin n → ℝ} (ht0 : ∀ i : Fin n, t < ts i) (hts : StrictMono ts)
    (hΛ_rc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici t) t)
    (hΛ_int : ∀ ω j (i : Fin (n - 1)),
      IntegrableOn (fun s ↦ Λ s ω)
        (Set.Ioc (bisectionSeq t ts j ⟨i.1, by omega⟩) (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩))
        volume) :
    Tendsto (fun j ↦ dsppProductDensity P Λ (bisectionSeq t ts j)) atTop
      (𝓝 (∫ ω, (Λ t ω) ^ n ∂P)) := by
  let F : ℕ → Ω → ℝ := fun j ω ↦
    (∏ i : Fin n, Λ (bisectionSeq t ts j i) ω) *
      (∏ i : Fin (n - 1),
        Real.exp (-∫ s in Set.Ioc (bisectionSeq t ts j ⟨i.1, by omega⟩)
          (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩), Λ s ω))
  have hΛ_slice : ∀ s, Measurable (Λ s) := fun s ↦
    hΛ_meas.comp (measurable_const.prodMk measurable_id)
  have hF_meas : ∀ j, AEStronglyMeasurable (F j) P := by
    intro j
    refine ((Finset.measurable_prod Finset.univ fun i _ ↦ hΛ_slice _).mul
      (Finset.measurable_prod Finset.univ fun i _ ↦ ?_)).aestronglyMeasurable
    refine Real.measurable_exp.comp (Measurable.neg ?_)
    exact (hΛ_meas.stronglyMeasurable.integral_prod_left).measurable
  have hbound : ∀ j, ∀ᵐ ω ∂P, ‖F j ω‖ ≤ M ^ n := by
    intro j
    refine ae_of_all _ fun ω ↦ ?_
    have hp1_nonneg : 0 ≤ ∏ i : Fin n, Λ (bisectionSeq t ts j i) ω :=
      Finset.prod_nonneg fun i _ ↦ hΛ_nonneg _ ω
    have hp2_nonneg : 0 ≤ ∏ i : Fin (n - 1),
        Real.exp (-∫ s in Set.Ioc (bisectionSeq t ts j ⟨i.1, by omega⟩)
          (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩), Λ s ω) :=
      Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg hp1_nonneg hp2_nonneg)]
    have hp1_le : ∏ i : Fin n, Λ (bisectionSeq t ts j i) ω ≤ M ^ n := by
      have hgen : ∀ s : Finset (Fin n),
          ∏ i ∈ s, Λ (bisectionSeq t ts j i) ω ≤ ∏ _ ∈ s, M := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hΛ_le _ ω) ih
            (Finset.prod_nonneg fun i _ ↦ hΛ_nonneg _ ω) hM
      simpa using hgen Finset.univ
    have hp2_le : ∏ i : Fin (n - 1),
        Real.exp (-∫ s in Set.Ioc (bisectionSeq t ts j ⟨i.1, by omega⟩)
          (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩), Λ s ω) ≤ 1 := by
      have hgen : ∀ s : Finset (Fin (n - 1)),
          ∏ i ∈ s, Real.exp (-∫ t' in Set.Ioc (bisectionSeq t ts j ⟨i.1, by omega⟩)
            (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩), Λ t' ω) ≤ ∏ _ ∈ s, (1 : ℝ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_le : Real.exp (-∫ t' in Set.Ioc (bisectionSeq t ts j ⟨a.1, by omega⟩)
              (bisectionSeq t ts j ⟨a.1 + 1, by omega⟩), Λ t' ω) ≤ 1 := by
            rw [Real.exp_le_one_iff, neg_nonpos]
            exact setIntegral_nonneg measurableSet_Ioc fun t' _ ↦ hΛ_nonneg t' ω
          exact mul_le_mul ha_le ih
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) zero_le_one
      simpa using hgen Finset.univ
    calc (∏ i : Fin n, Λ (bisectionSeq t ts j i) ω) *
          (∏ i : Fin (n - 1),
            Real.exp (-∫ s in Set.Ioc (bisectionSeq t ts j ⟨i.1, by omega⟩)
              (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩), Λ s ω))
        ≤ M ^ n * 1 := mul_le_mul hp1_le hp2_le hp2_nonneg (pow_nonneg hM n)
      _ = M ^ n := mul_one _
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun j ↦ F j ω) atTop (𝓝 ((Λ t ω) ^ n)) := by
    filter_upwards [hΛ_rc] with ω hrc
    have hprod1 : Tendsto (fun j ↦ ∏ i : Fin n, Λ (bisectionSeq t ts j i) ω) atTop
        (𝓝 (∏ _ : Fin n, Λ t ω)) := by
      refine tendsto_finset_prod' Finset.univ fun i _ ↦ ?_
      have ht_seq : Tendsto (fun j ↦ bisectionSeq t ts j i) atTop (𝓝[Set.Ici t] t) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨tendsto_bisectionSeq t ts i,
          Eventually.of_forall fun j ↦ le_of_lt (bisectionSeq_gt_of_gt (ht0 i) j)⟩
      exact hrc.tendsto.comp ht_seq
    have hprod2 : Tendsto (fun j ↦ ∏ i : Fin (n - 1),
        Real.exp (-∫ s in Set.Ioc (bisectionSeq t ts j ⟨i.1, by omega⟩)
          (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩), Λ s ω)) atTop
        (𝓝 (∏ _ : Fin (n - 1), (1 : ℝ))) := by
      refine tendsto_finset_prod' Finset.univ fun i _ ↦ ?_
      let a : ℕ → ℝ := fun j ↦ bisectionSeq t ts j ⟨i.1, by omega⟩
      let b : ℕ → ℝ := fun j ↦ bisectionSeq t ts j ⟨i.1 + 1, by omega⟩
      have hab : ∀ j, a j ≤ b j := fun j ↦
        le_of_lt (bisectionSeq_strictMono t hts j (Nat.lt_succ_self i.1))
      have hint0 : Tendsto (fun j ↦ ∫ s in Set.Ioc (a j) (b j), Λ s ω) atTop (𝓝 0) := by
        have hlen : Tendsto (fun j ↦ M * (b j - a j)) atTop (𝓝 (M * (t - t))) :=
          tendsto_const_nhds.mul ((tendsto_bisectionSeq t ts _).sub (tendsto_bisectionSeq t ts _))
        rw [sub_self, mul_zero] at hlen
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlen
          (fun j ↦ setIntegral_nonneg measurableSet_Ioc fun s _ ↦ hΛ_nonneg s ω) fun j ↦ ?_
        calc ∫ s in Set.Ioc (a j) (b j), Λ s ω
            ≤ ∫ _ in Set.Ioc (a j) (b j), M :=
              setIntegral_mono_on (hΛ_int ω j i) (integrableOn_const (by simp)) measurableSet_Ioc
                fun s _ ↦ hΛ_le s ω
          _ = M * (b j - a j) := by
              rw [setIntegral_const, Measure.real, Real.volume_Ioc,
                ENNReal.toReal_ofReal (sub_nonneg.mpr (hab j)), smul_eq_mul, mul_comm]
      have hexp : Tendsto (fun j ↦ Real.exp (-∫ s in Set.Ioc (a j) (b j), Λ s ω)) atTop
          (𝓝 (Real.exp (-0))) :=
        Real.continuous_exp.continuousAt.tendsto.comp hint0.neg
      simpa using hexp
    simpa [F, Finset.prod_const, Finset.card_fin] using hprod1.mul hprod2
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M ^ n)
    (Eventually.of_forall hF_meas) (Eventually.of_forall hbound) (integrable_const _) hpt

/-- Coinciding-points moment identity (Section 3 of `main.tex`): equating the stationary renewal
and DSPP product densities along `bisectionSeq` yields `𝔼[Λ(t)^n] = (1 / μ) * f(0)^{n-1}`. -/
theorem moment_matching_of_coinciding_densities {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : ℝ → Ω → ℝ}
    (hΛ_meas : Measurable (Function.uncurry Λ))
    {M : ℝ} (hM : 0 ≤ M) (hΛ_nonneg : ∀ s ω, 0 ≤ Λ s ω) (hΛ_le : ∀ s ω, Λ s ω ≤ M)
    {μ : ℝ} {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Set.Ici 0) 0) {t : ℝ}
    (hΛ_rc : ∀ᵐ ω ∂P, ContinuousWithinAt (fun s ↦ Λ s ω) (Set.Ici t) t)
    (hΛ_int : ∀ {n : ℕ} (ts : Fin n → ℝ) (ω : Ω) (j : ℕ) (i : Fin (n - 1)),
      IntegrableOn (fun s ↦ Λ s ω)
        (Set.Ioc (bisectionSeq t ts j ⟨i.1, by omega⟩) (bisectionSeq t ts j ⟨i.1 + 1, by omega⟩))
        volume)
    (hcoinc : ∀ {n : ℕ}, 1 ≤ n → ∀ (ts : Fin n → ℝ), (∀ i, t < ts i) → StrictMono ts → ∀ j : ℕ,
      renewalProductDensity μ f (bisectionSeq t ts j) =
        dsppProductDensity P Λ (bisectionSeq t ts j)) :
    ∀ n : ℕ, 1 ≤ n → ∫ ω, (Λ t ω) ^ n ∂P = (1 / μ) * f 0 ^ (n - 1) := by
  intro n hn
  let ts : Fin n → ℝ := fun i ↦ t + (i.1 + 1 : ℝ)
  have ht0 : ∀ i : Fin n, t < ts i := fun i ↦ by dsimp only [ts]; linarith [i.2]
  have hts : StrictMono ts := fun i₁ i₂ hlt ↦ by
    dsimp only [ts]
    have hlt' : (i₁.1 : ℝ) < (i₂.1 : ℝ) := Nat.cast_lt.mpr hlt
    linarith
  have hlim1 := tendsto_renewalProductDensity_bisection μ hf t hts
  have hlim2 := tendsto_dsppProductDensity_bisection hΛ_meas hM hΛ_nonneg hΛ_le ht0 hts hΛ_rc
    (hΛ_int ts)
  have heq_fn : (fun j ↦ renewalProductDensity μ f (bisectionSeq t ts j)) =
      fun j ↦ dsppProductDensity P Λ (bisectionSeq t ts j) :=
    funext (hcoinc hn ts ht0 hts)
  rw [heq_fn] at hlim1
  exact tendsto_nhds_unique hlim2 hlim1

end CoincidingPoints

/-! ### Two-point support (`Property \ref{binary}`) and positivity of `f(0)` -/

section BinaryIntensity

/-- Fourth-moment algebraic identity (Section 3 of `main.tex`): from `𝔼[Λ(t)^n] = (1/μ) f(0)^{n-1}`
for `n = 2, 3, 4`, it follows that `𝔼[Λ(t)^2 (Λ(t) - f(0))^2] = 0`. -/
theorem integral_sq_mul_sub_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ f0 : ℝ}
    (h2 : Integrable (fun ω ↦ X ω ^ 2) P)
    (h3 : Integrable (fun ω ↦ X ω ^ 3) P)
    (h4 : Integrable (fun ω ↦ X ω ^ 4) P)
    (hm2 : ∫ ω, X ω ^ 2 ∂P = (1 / μ) * f0 ^ 1)
    (hm3 : ∫ ω, X ω ^ 3 ∂P = (1 / μ) * f0 ^ 2)
    (hm4 : ∫ ω, X ω ^ 4 ∂P = (1 / μ) * f0 ^ 3) :
    ∫ ω, X ω ^ 2 * (X ω - f0) ^ 2 ∂P = 0 := by
  have hexp : ∫ ω, X ω ^ 2 * (X ω - f0) ^ 2 ∂P =
      ∫ ω, ((X ω ^ 4 - 2 * f0 * X ω ^ 3) + f0 ^ 2 * X ω ^ 2) ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  have hsub_int : Integrable (fun ω ↦ X ω ^ 4 - 2 * f0 * X ω ^ 3) P :=
    h4.sub (h3.const_mul (2 * f0))
  rw [hexp, integral_add hsub_int (h2.const_mul (f0 ^ 2)),
    integral_sub h4 (h3.const_mul (2 * f0)), integral_const_mul, integral_const_mul,
    hm4, hm3, hm2]
  ring

/-- Almost-sure two-point support (`Property \ref{binary}`): `𝔼[X^2 (X - f0)^2] = 0` implies
`X ∈ {0, f0}` almost surely. -/
theorem ae_mem_zero_or_density_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f0 : ℝ}
    (hint : Integrable (fun ω ↦ X ω ^ 2 * (X ω - f0) ^ 2) P)
    (hzero : ∫ ω, X ω ^ 2 * (X ω - f0) ^ 2 ∂P = 0) :
    ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = f0 := by
  have hnn : 0 ≤ᵐ[P] fun ω ↦ X ω ^ 2 * (X ω - f0) ^ 2 :=
    ae_of_all _ fun ω ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero] with ω hω
  rcases mul_eq_zero.mp hω with h1 | h2
  · exact Or.inl (sq_eq_zero_iff.mp h1)
  · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h2))

/-- Strict positivity `f(0) > 0` (Section 3 of `main.tex`): if `0 < μ`, `X ≥ 0` a.s.,
`X ∈ {0, f0}` a.s., and `𝔼[X] = 1 / μ`, then `0 < f0`. -/
theorem density_zero_pos_of_moment_matching {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ f0 : ℝ} (hμ : 0 < μ)
    (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hX_bin : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = f0)
    (hm1 : ∫ ω, X ω ∂P = 1 / μ) :
    0 < f0 := by
  have hpos : 0 < 1 / μ := one_div_pos.mpr hμ
  by_contra hle
  push Not at hle
  have hX_zero : X =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hX_nonneg, hX_bin] with ω hnn hbin
    rcases hbin with h0 | hf0
    · exact h0
    · exact le_antisymm (hf0 ▸ hle) hnn
  rw [integral_congr_ae hX_zero, integral_zero] at hm1
  linarith

/-- Small-time asymptotic argument (Section 3, lines 87–91 of `main.tex`): if `F(0) = 0` and
`F'(0) = 0`, then `F(t) = o(t)` as `t → 0⁺`, so `F` cannot match a DSPP arrival probability
`P_dspp(t)` with `P_dspp(t) / t → c > 0`. -/
theorem small_time_asymptotic_contradiction_of_deriv_zero {F P_dspp : ℝ → ℝ}
    (hF0 : F 0 = 0) (hF_deriv : HasDerivWithinAt F 0 (Set.Ici 0) 0)
    {c : ℝ} (hc : 0 < c) (hP_lim : Tendsto (fun t ↦ P_dspp t / t) (𝓝[>] 0) (𝓝 c))
    (heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t = P_dspp t) : False := by
  have hF_lim : Tendsto (fun t ↦ F t / t) (𝓝[>] 0) (𝓝 0) := by
    have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hF_deriv).mono_left
      (nhdsWithin_mono 0 (fun _ hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩ :
        Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0}))
    refine hsl.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (_ : 0 < t)
    simp [slope_def_field, hF0, div_eq_inv_mul]
  have hF_lim' : Tendsto (fun t ↦ F t / t) (𝓝[>] 0) (𝓝 c) :=
    hP_lim.congr' (heq.mono fun t ht ↦ by dsimp only; rw [ht])
  have hc0 : (0 : ℝ) = c := tendsto_nhds_unique hF_lim hF_lim'
  linarith

/-- Stationary two-state probabilities (Section 3 & Section 5): when `lam > 0`, `0 < μ`,
`X ∈ {0, lam}` a.s., and `𝔼[X] = 1 / μ`, we have `ℙ(X = lam) = 1 / (lam * μ)` and
`ℙ(X = 0) = 1 - 1 / (lam * μ)`. -/
theorem prob_intensity_eq_lam_and_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ)
    (hX_bin : ∀ᵐ ω ∂P, X ω = 0 ∨ X ω = lam)
    (hm1 : ∫ ω, X ω ∂P = 1 / μ) :
    P.real {ω | X ω = lam} = 1 / (lam * μ) ∧
      P.real {ω | X ω = 0} = 1 - 1 / (lam * μ) := by
  have hae_ind : X =ᵐ[P] ({ω | X ω = lam}).indicator (fun _ ↦ lam) := by
    filter_upwards [hX_bin] with ω hbin
    by_cases hω : X ω = lam
    · simp [hω]
    · have h0 : X ω = 0 := hbin.resolve_right hω
      rw [Set.indicator_of_notMem hω, h0]
  have hS : MeasurableSet {ω | X ω = lam} := hX (measurableSet_singleton lam)
  have hint_ind : ∫ ω, X ω ∂P = lam * P.real {ω | X ω = lam} := by
    rw [integral_congr_ae hae_ind, integral_indicator_const lam hS, smul_eq_mul, mul_comm]
  have hp_lam : P.real {ω | X ω = lam} = 1 / (lam * μ) := by
    rw [hm1] at hint_ind
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    field_simp at hint_ind ⊢
    linarith
  have hdisj : Disjoint {ω | X ω = 0} {ω | X ω = lam} := by
    rw [Set.disjoint_left]
    intro ω h0 h1
    rw [Set.mem_ofPred_eq] at h0 h1
    linarith
  have hunion : P.real ({ω | X ω = 0} ∪ {ω | X ω = lam}) = 1 := by
    have hae_univ : {ω | X ω = 0} ∪ {ω | X ω = lam} =ᵐ[P] (Set.univ : Set Ω) := by
      filter_upwards [hX_bin] with ω hbin
      simpa using hbin
    rw [measureReal_congr hae_univ, probReal_univ]
  have hp_zero : P.real {ω | X ω = 0} = 1 - 1 / (lam * μ) := by
    rw [measureReal_union hdisj hS, hp_lam] at hunion
    linarith
  exact ⟨hp_lam, hp_zero⟩

end BinaryIntensity

/-! ### Memoryless sojourn characterization (`Property \ref{exponential}`) -/

section ExponentialSojourn

/-- A non-degenerate memoryless survival function on `[0, ∞)` (`Property \ref{exponential}` of
`main.tex`): `S(0) = 1`, `S` is antitone on `[0, ∞)`, `S(s + t) = S(s) S(t)` for all `s, t ≥ 0`,
and `0 < S(t₀) < 1` for some `t₀ > 0`. -/
def IsMemorylessSurvival (S : ℝ → ℝ) : Prop :=
  S 0 = 1 ∧ AntitoneOn S (Set.Ici 0) ∧
    (∀ s ≥ 0, ∀ t ≥ 0, S (s + t) = S s * S t) ∧
    (∃ t₀ > 0, 0 < S t₀ ∧ S t₀ < 1)

/-- Defining equation for `IsMemorylessSurvival`. -/
theorem isMemorylessSurvival_def (S : ℝ → ℝ) :
    IsMemorylessSurvival S =
      (S 0 = 1 ∧ AntitoneOn S (Set.Ici 0) ∧
        (∀ s ≥ 0, ∀ t ≥ 0, S (s + t) = S s * S t) ∧
        (∃ t₀ > 0, 0 < S t₀ ∧ S t₀ < 1)) := rfl

/-- Logical characterization of `IsMemorylessSurvival`. -/
@[simp, grind =]
theorem isMemorylessSurvival_iff {S : ℝ → ℝ} :
    IsMemorylessSurvival S ↔
      S 0 = 1 ∧ AntitoneOn S (Set.Ici 0) ∧
        (∀ s ≥ 0, ∀ t ≥ 0, S (s + t) = S s * S t) ∧
        (∃ t₀ > 0, 0 < S t₀ ∧ S t₀ < 1) := Iff.rfl

private lemma isMemorylessSurvival_nsmul {S : ℝ → ℝ} (hS : IsMemorylessSurvival S)
    {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : S ((m : ℝ) * t) = S t ^ m := by
  induction m with
  | zero => simp [hS.1]
  | succ m ih =>
    have hmul : ((m + 1 : ℕ) : ℝ) * t = (m : ℝ) * t + t := by push_cast; ring
    rw [hmul, hS.2.2.1 ((m : ℝ) * t) (mul_nonneg (Nat.cast_nonneg m) ht) t ht, ih, pow_succ]

private lemma isMemorylessSurvival_nonneg {S : ℝ → ℝ} (hS : IsMemorylessSurvival S)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S t := by
  have h2 : t = (2 : ℕ) * (t / 2) := by ring
  rw [h2, isMemorylessSurvival_nsmul hS (by linarith) 2]
  exact sq_nonneg _

private lemma isMemorylessSurvival_le_one {S : ℝ → ℝ} (hS : IsMemorylessSurvival S)
    {t : ℝ} (ht : 0 ≤ t) : S t ≤ 1 := by
  simpa [hS.1] using hS.2.1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

private lemma pow_eq_zero_imp {x : ℝ} {m : ℕ} (h : x ^ m = 0) : x = 0 := by
  induction m with
  | zero => simp at h
  | succ m ih =>
    rw [pow_succ] at h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact ih h1
    · exact h2

/-- Cauchy-exponential uniqueness (`Property \ref{exponential}`): any `IsMemorylessSurvival`
function `S` satisfies `S(t) = exp(-k t)` on `[0, ∞)` for a unique `k > 0`. -/
theorem existsUnique_rate_of_isMemorylessSurvival {S : ℝ → ℝ} (hS : IsMemorylessSurvival S) :
    ∃! k : ℝ, 0 < k ∧ ∀ t ≥ 0, S t = Real.exp (-k * t) := by
  obtain ⟨t₀, ht₀_pos, hSt₀_pos, hSt₀_lt⟩ := hS.2.2.2
  have hS1_pos : 0 < S 1 := by
    by_contra hle
    have hS1_zero : S 1 = 0 :=
      le_antisymm (not_lt.mp hle) (isMemorylessSurvival_nonneg hS zero_le_one)
    obtain ⟨m, hm⟩ := exists_nat_ge (1 / t₀)
    have h1_le : 1 ≤ (m : ℝ) * t₀ := (div_le_iff₀ ht₀_pos).mp hm
    have hm_le : S ((m : ℝ) * t₀) ≤ S 1 :=
      hS.2.1 (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) h1_le
    rw [hS1_zero, isMemorylessSurvival_nsmul hS ht₀_pos.le m] at hm_le
    have hpow0 : S t₀ ^ m = 0 := le_antisymm hm_le (pow_nonneg hSt₀_pos.le m)
    exact hSt₀_pos.ne' (pow_eq_zero_imp hpow0)
  have hS1_lt : S 1 < 1 := by
    by_contra hge
    have hS1_one : S 1 = 1 :=
      le_antisymm (isMemorylessSurvival_le_one hS zero_le_one) (not_lt.mp hge)
    obtain ⟨m, hm⟩ := exists_nat_ge t₀
    have hm_le : S (m : ℝ) ≤ S t₀ :=
      hS.2.1 (Set.mem_Ici.mpr ht₀_pos.le) (Set.mem_Ici.mpr (Nat.cast_nonneg m)) hm
    have hSm : S (m : ℝ) = 1 := by
      simpa [hS1_one] using isMemorylessSurvival_nsmul hS zero_le_one m
    linarith [isMemorylessSurvival_le_one hS ht₀_pos.le]
  let k : ℝ := -Real.log (S 1)
  have hk_pos : 0 < k := neg_pos.mpr (Real.log_neg hS1_pos hS1_lt)
  have hS_dyadic_unit : ∀ n : ℕ, S (1 / (2 : ℝ) ^ n) = Real.exp (-k / (2 : ℝ) ^ n) := by
    intro n
    have hpow_eq : S (1 / (2 : ℝ) ^ n) ^ (2 ^ n) = Real.exp (-k / (2 : ℝ) ^ n) ^ (2 ^ n) := by
      have hmul : ((2 ^ n : ℕ) : ℝ) * (1 / (2 : ℝ) ^ n) = 1 := by
        push_cast
        field_simp
      rw [← isMemorylessSurvival_nsmul hS (by positivity) (2 ^ n), hmul, ← Real.exp_nat_mul]
      have harg : ((2 ^ n : ℕ) : ℝ) * (-k / (2 : ℝ) ^ n) = Real.log (S 1) := by
        dsimp only [k]
        push_cast
        field_simp
      rw [harg, Real.exp_log hS1_pos]
    exact (pow_left_inj₀ (isMemorylessSurvival_nonneg hS (by positivity))
      (Real.exp_pos _).le (pow_ne_zero n two_ne_zero)).mp hpow_eq
  have hS_dyadic : ∀ (m n : ℕ), S ((m : ℝ) / (2 : ℝ) ^ n) =
      Real.exp (-k * ((m : ℝ) / (2 : ℝ) ^ n)) := by
    intro m n
    have hmul : (m : ℝ) / (2 : ℝ) ^ n = (m : ℝ) * (1 / (2 : ℝ) ^ n) := by ring
    rw [hmul, isMemorylessSurvival_nsmul hS (by positivity) m, hS_dyadic_unit n,
      ← Real.exp_nat_mul]
    congr 1; ring
  have hS_all : ∀ t ≥ 0, S t = Real.exp (-k * t) := by
    intro t ht
    refine le_antisymm ?_ ?_
    · have hconv : Tendsto (fun n : ℕ ↦ (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 t) := by
        have h1 : Tendsto (fun n : ℕ ↦ t - (1 / 2 : ℝ) ^ n) atTop (𝓝 (t - 0)) :=
          tendsto_const_nhds.sub
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        rw [sub_zero] at h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n ↦ ?_)
          (fun n ↦ ?_)
        · have hlt : t * (2 : ℝ) ^ n - 1 ≤ (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) :=
            le_of_lt (Nat.sub_one_lt_floor _)
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          have hhalf : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
          linarith
        · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          exact Nat.floor_le (mul_nonneg ht (by positivity))
      have hexp_lim : Tendsto
          (fun n : ℕ ↦ Real.exp (-k * ((⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n)))
          atTop (𝓝 (Real.exp (-k * t))) :=
        Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hconv)
      have hS_lim : Tendsto (fun n : ℕ ↦ S ((⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n))
          atTop (𝓝 (Real.exp (-k * t))) :=
        hexp_lim.congr fun n ↦ (hS_dyadic ⌊t * (2 : ℝ) ^ n⌋₊ n).symm
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hS_lim (fun n ↦ ?_)
      have hle_t : (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ t := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        exact Nat.floor_le (mul_nonneg ht (by positivity))
      exact hS.2.1 (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr ht) hle_t
    · have hconv : Tendsto (fun n : ℕ ↦ ((⌊t * (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)
          atTop (𝓝 t) := by
        have h1 : Tendsto (fun n : ℕ ↦ t + (1 / 2 : ℝ) ^ n) atTop (𝓝 (t + 0)) :=
          tendsto_const_nhds.add
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        rw [add_zero] at h1
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n ↦ ?_)
          (fun n ↦ ?_)
        · rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          push_cast
          exact le_of_lt (Nat.lt_floor_add_one _)
        · rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
          push_cast
          have hfl : (⌊t * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ t * (2 : ℝ) ^ n :=
            Nat.floor_le (mul_nonneg ht (by positivity))
          have hhalf : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
          linarith
      have hexp_lim : Tendsto
          (fun n : ℕ ↦ Real.exp (-k * (((⌊t * (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)))
          atTop (𝓝 (Real.exp (-k * t))) :=
        Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hconv)
      have hS_lim : Tendsto
          (fun n : ℕ ↦ S (((⌊t * (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))
          atTop (𝓝 (Real.exp (-k * t))) :=
        hexp_lim.congr fun n ↦ (hS_dyadic (⌊t * (2 : ℝ) ^ n⌋₊ + 1) n).symm
      refine le_of_tendsto_of_tendsto' hS_lim tendsto_const_nhds (fun n ↦ ?_)
      have ht_le : t ≤ ((⌊t * (2 : ℝ) ^ n⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        push_cast
        exact le_of_lt (Nat.lt_floor_add_one _)
      exact hS.2.1 (Set.mem_Ici.mpr ht) (Set.mem_Ici.mpr (by positivity)) ht_le
  refine ⟨k, ⟨hk_pos, hS_all⟩, fun k' ⟨_, hk'_eq⟩ ↦ ?_⟩
  have heq1 : Real.exp (-k' * 1) = Real.exp (-k * 1) := by
    rw [← hk'_eq 1 zero_le_one, ← hS_all 1 zero_le_one]
  have hlog := Real.exp_injective heq1
  linarith

/-- Distributional identification (`Property \ref{exponential}`): if a measurable nonnegative
sojourn variable `U : Ω → ℝ≥0` has `IsMemorylessSurvival` tail `t ↦ P.real {ω | t < U ω}`,
then `U` has exponential law `expMeasure k` on `ℝ` (and `nnrealExpMeasure k` on `ℝ≥0`) for a
unique rate `k > 0`. -/
theorem hasLaw_of_isMemorylessSurvival {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ≥0} (hU : Measurable U)
    (hS : IsMemorylessSurvival (fun t : ℝ ↦ P.real {ω | t < (U ω : ℝ)})) :
    ∃! k : ℝ, 0 < k ∧
      HasLaw (fun ω ↦ (U ω : ℝ)) (expMeasure k) P ∧
      HasLaw U (TauCeti.Probability.nnrealExpMeasure k) P := by
  obtain ⟨k, ⟨hk_pos, hk_eq⟩, hk_uniq⟩ := existsUnique_rate_of_isMemorylessSurvival hS
  let _ := isProbabilityMeasure_expMeasure hk_pos
  have hU_real_meas : Measurable fun ω ↦ (U ω : ℝ) := measurable_coe_nnreal_real.comp hU
  have hlaw_real : HasLaw (fun ω ↦ (U ω : ℝ)) (expMeasure k) P := by
    refine ⟨hU_real_meas.aemeasurable, ?_⟩
    refine Measure.eq_of_cdf _ _ ?_
    ext x
    rw [cdf_eq_real, map_measureReal_apply hU_real_meas measurableSet_Iic,
      cdf_expMeasure_eq hk_pos x]
    have hcompl : (fun ω ↦ (U ω : ℝ)) ⁻¹' Set.Iic x = ((fun ω ↦ (U ω : ℝ)) ⁻¹' Set.Ioi x)ᶜ := by
      ext ω; simp [not_lt]
    rw [hcompl, measureReal_compl (hU_real_meas measurableSet_Ioi), probReal_univ]
    change 1 - P.real {ω | x < (U ω : ℝ)} = if 0 ≤ x then 1 - Real.exp (-(k * x)) else 0
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx, hk_eq x hx, neg_mul]
    · push Not at hx
      rw [ite_eq_right (not_le.mpr hx)]
      have huniv : {ω | x < (U ω : ℝ)} = Set.univ := by
        ext ω; simp [lt_of_lt_of_le hx (U ω).coe_nonneg]
      rw [huniv, probReal_univ, sub_self]
  have hlaw_nn : HasLaw U (TauCeti.Probability.nnrealExpMeasure k) P := by
    refine ⟨hU.aemeasurable, ?_⟩
    have hcomp : U = Real.toNNReal ∘ (fun ω ↦ (U ω : ℝ)) := by
      ext ω; simp
    rw [hcomp, ← Measure.map_map measurable_real_toNNReal hU_real_meas, hlaw_real.map_eq,
      TauCeti.Probability.nnrealExpMeasure_def]
  refine ⟨k, ⟨hk_pos, hlaw_real, hlaw_nn⟩, fun k' ⟨hk'_pos, hlaw', _⟩ ↦ ?_⟩
  refine hk_uniq k' ⟨hk'_pos, fun t ht ↦ ?_⟩
  have h1 : P.real {ω | t < (U ω : ℝ)} = (expMeasure k').real (Set.Ioi t) := by
    rw [← hlaw'.map_eq, map_measureReal_apply hU_real_meas measurableSet_Ioi]
    rfl
  rw [h1, TauCeti.Probability.measureReal_Ioi_expMeasure hk'_pos t, ite_eq_left ht, neg_mul]

end ExponentialSojourn

end Papers.arxiv_2409_18362

end

end

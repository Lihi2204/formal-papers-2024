module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2410_08714.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Stationary Distribution of the σ-MultiQueue

This module formalizes the stationary-distribution theorem of Section 3 of Walzer and Williams
(`arXiv:2410.08714`, `main.tex`, lines 333–414):

* `obs_shifting_geometric` (`obs:shifting-geometric`): shifting identity
  `π(d + e_i) = π(d) · i / (n · σ_{≤ i})`.
* `lem_geom_probability` (`lem:geom-probability`): transitional-state probability
  `ν(d, i) = π(d) · σ_{≤ i}`.
* `thm_stationary` (`lem:stationary`): `stationaryMeasure σ hσ` is invariant under
  `multiQueueKernel σ`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-! ### Observation `obs:shifting-geometric` -/

/-- **Observation (`obs:shifting-geometric`, `main.tex`, lines 346–356)**:
For every state `d ∈ ℕ₀^{n-1}` and every `i ∈ [n]`,
`π(d + e_i) = π(d) · i / (n · σ_{≤ i})`. -/
theorem obs_shifting_geometric {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) (i : Fin n) :
    (stationaryMeasure σ hσ).real {d + unitVec n i} =
      (stationaryMeasure σ hσ).real {d} *
        (((i.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ i)) := by
  by_cases hi : i.1 + 1 = n
  · rw [unitVec_last n i hi, add_zero, cdf_last σ i hi, mul_one, hi]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_pmf_fin σ).ne'
    rw [div_self hn, mul_one]
  · have hilt : i.1 < n - 1 := by omega
    let k : Fin (n - 1) := ⟨i.1, hilt⟩
    rw [stationaryMeasure_real_singleton, stationaryMeasure_real_singleton]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrest :
        ∏ x ∈ Finset.univ.erase k,
            (((x.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨x.1, by omega⟩)) ^
              ((d + unitVec n i) x) *
              (1 - ((x.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨x.1, by omega⟩)) =
          ∏ x ∈ Finset.univ.erase k,
            (((x.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨x.1, by omega⟩)) ^ (d x) *
              (1 - ((x.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨x.1, by omega⟩)) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x.1 ≠ i.1 := by
        intro h
        exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have hdx : (d + unitVec n i) x = d x := by
        change d x + unitVec n i x = d x
        rw [unitVec_ne n i x hne, add_zero]
      rw [hdx]
    rw [hrest]
    have hdk : (d + unitVec n i) k = d k + 1 := by
      change d k + unitVec n i ⟨i.1, hilt⟩ = d k + 1
      rw [unitVec_self]
    have hk_eq : (⟨k.1, by omega⟩ : Fin n) = i := Fin.ext rfl
    rw [hdk, hk_eq, pow_succ]
    ring

/-- `ℝ≥0∞` version of `obs_shifting_geometric` for `stationaryPMF`. -/
theorem stationaryPMF_add_unitVec {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) (i : Fin n) :
    stationaryPMF σ hσ (d + unitVec n i) =
      stationaryPMF σ hσ d *
        ENNReal.ofReal (((i.1 + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ i)) := by
  have h1 : stationaryPMF σ hσ (d + unitVec n i) =
      ENNReal.ofReal ((stationaryMeasure σ hσ).real {d + unitVec n i}) := by
    rw [stationaryPMF_apply, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h2 : stationaryPMF σ hσ d =
      ENNReal.ofReal ((stationaryMeasure σ hσ).real {d}) := by
    rw [stationaryPMF_apply, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [h1, h2, obs_shifting_geometric, ENNReal.ofReal_mul measureReal_nonneg]

/-! ### Structural induction and pointwise identities for `visitProbFrom` -/

/-- Structural induction on `(d, i)` matching Rules 2.1 and 2.2 of the transitional process. -/
private theorem state_ball_ind {n : ℕ} (P : State n → Fin n → Prop)
    (hlast : ∀ d (i : Fin n), i.1 + 1 = n → P d i)
    (hzero : ∀ d (i : Fin n) (hi : i.1 + 1 < n), d ⟨i.1, by omega⟩ = 0 →
      P d ⟨i.1 + 1, hi⟩ → P d i)
    (hpos : ∀ d (i : Fin n) (hi : i.1 + 1 < n), 0 < d ⟨i.1, by omega⟩ →
      P (d - unitVec n i + prevUnitVec n i) i → P d i)
    (d : State n) (i : Fin n) : P d i := by
  have haux : ∀ rem (i : Fin n), n - 1 - i.1 = rem → ∀ d, P d i := by
    intro rem
    induction rem with
    | zero =>
      intro i hi d
      exact hlast d i (by omega)
    | succ rem ih =>
      intro i hi d
      have hilt : i.1 + 1 < n := by omega
      have hcoord : ∀ m (d : State n), d ⟨i.1, by omega⟩ = m → P d i := by
        intro m
        induction m with
        | zero =>
          intro d hd
          exact hzero d i hilt hd (ih ⟨i.1 + 1, hilt⟩ (by dsimp only; omega) d)
        | succ m ihm =>
          intro d hd
          refine hpos d i hilt (by omega) (ihm _ ?_)
          change d ⟨i.1, by omega⟩ - unitVec n i ⟨i.1, by omega⟩ +
            prevUnitVec n i ⟨i.1, by omega⟩ = m
          rw [hd, unitVec_self, prevUnitVec_apply_eq]
          omega
      exact hcoord (d ⟨i.1, by omega⟩) d rfl
  exact haux (n - 1 - i.1) i rfl d

/-- Arithmetic identity `((k + 1) : ℝ≥0∞)⁻¹ + k / (k + 1) = 1`. -/
private theorem inv_succ_add_div_succ (k : ℕ) :
    (((k + 1 : ℕ) : ℝ≥0∞))⁻¹ + ((k : ℕ) : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) = 1 := by
  rw [← ENNReal.ofReal_natCast (k + 1), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_div_of_pos (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum : (((k + 1 : ℕ) : ℝ))⁻¹ + (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 := by
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- Helper: outer measure of `{p | (d, i) ∈ p.1}` under the zero-dot overtaking step. -/
private theorem visitProbFrom_step_zero (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (hi₀ : i₀.1 + 1 < n) (hd₀ : d₀ ⟨i₀.1, by omega⟩ = 0) (d : State n) (i : Fin n) :
    visitProbFrom n d₀ i₀ d i =
      if (d, i) = (d₀, i₀) then 1 else visitProbFrom n d₀ ⟨i₀.1 + 1, hi₀⟩ d i := by
  rw [visitProbFrom_eq_toOuterMeasure, transitionTraceFrom_zero n d₀ i₀ hi₀ hd₀,
    PMF.toOuterMeasure_map_apply]
  by_cases heq : (d, i) = (d₀, i₀)
  · simp only [heq, ↓reduceIte]
    have hpre : ((fun p : List (State n × Fin n) × State n => ((d₀, i₀) :: p.1, p.2)) ⁻¹'
        {p | (d₀, i₀) ∈ p.1}) = Set.univ := by
      ext p; simp
    rw [hpre]
    simp [PMF.toOuterMeasure_apply]
  · simp only [heq, ↓reduceIte]
    have hpre : ((fun p : List (State n × Fin n) × State n => ((d₀, i₀) :: p.1, p.2)) ⁻¹'
        {p | (d, i) ∈ p.1}) = {p | (d, i) ∈ p.1} := by
      ext p; simp [heq]
    rw [hpre, visitProbFrom_eq_toOuterMeasure]

/-- Helper: outer measure of `{p | (d, i) ∈ p.1}` under the positive-dot Rule 2.1 step. -/
private theorem visitProbFrom_step_pos (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (hi₀ : i₀.1 + 1 < n) (hd₀ : 0 < d₀ ⟨i₀.1, by omega⟩) (d : State n) (i : Fin n) :
    visitProbFrom n d₀ i₀ d i =
      if (d, i) = (d₀, i₀) then 1
      else (((i₀.1 : ℕ) : ℝ≥0∞) / ((i₀.1 + 1 : ℕ) : ℝ≥0∞)) *
        visitProbFrom n (d₀ - unitVec n i₀ + prevUnitVec n i₀) i₀ d i := by
  rw [visitProbFrom_eq_toOuterMeasure, transitionTraceFrom_pos n d₀ i₀ hi₀ hd₀,
    PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool,
    bernoulli_stopProb_true, bernoulli_stopProb_false]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.toOuterMeasure_pure_apply,
    PMF.toOuterMeasure_map_apply]
  by_cases heq : (d, i) = (d₀, i₀)
  · simp only [heq, ↓reduceIte]
    have hmem : ([(d₀, i₀)], d₀ - unitVec n i₀) ∈ {p : List (State n × Fin n) × State n |
        (d₀, i₀) ∈ p.1} := by simp
    have hpre : ((fun p : List (State n × Fin n) × State n => ((d₀, i₀) :: p.1, p.2)) ⁻¹'
        {p | (d₀, i₀) ∈ p.1}) = Set.univ := by
      ext p; simp
    have h1 : (transitionTraceFrom n (d₀ - unitVec n i₀ + prevUnitVec n i₀) i₀).toOuterMeasure
        Set.univ = 1 := by
      simp [PMF.toOuterMeasure_apply]
    simp only [hmem, ↓reduceIte, hpre, h1, mul_one]
    exact inv_succ_add_div_succ i₀.1
  · simp only [heq, ↓reduceIte]
    have hnmem : ([(d₀, i₀)], d₀ - unitVec n i₀) ∉ {p : List (State n × Fin n) × State n |
        (d, i) ∈ p.1} := by simp [heq]
    have hpre : ((fun p : List (State n × Fin n) × State n => ((d₀, i₀) :: p.1, p.2)) ⁻¹'
        {p | (d, i) ∈ p.1}) = {p | (d, i) ∈ p.1} := by
      ext p; simp [heq]
    simp only [hnmem, ↓reduceIte, mul_zero, zero_add, hpre, visitProbFrom_eq_toOuterMeasure]

/-- Explicit one-step equation for `visitProbFrom` at the last ball `i₀.1 + 1 = n`. -/
private theorem visitProbFrom_last_step (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (hi₀ : i₀.1 + 1 = n) (d : State n) (i : Fin n) :
    visitProbFrom n d₀ i₀ d i =
      if (d, i) = (d₀, i₀) then 1
      else (((i₀.1 : ℕ) : ℝ≥0∞) / ((i₀.1 + 1 : ℕ) : ℝ≥0∞)) *
        visitProbFrom n (d₀ + prevUnitVec n i₀) i₀ d i := by
  rw [visitProbFrom_eq_toOuterMeasure, transitionTraceFrom_last_step n d₀ i₀ hi₀,
    PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool,
    bernoulli_stopProb_true, bernoulli_stopProb_false]
  simp only [↓reduceIte, Bool.false_eq_true, PMF.toOuterMeasure_pure_apply,
    PMF.toOuterMeasure_map_apply]
  by_cases heq : (d, i) = (d₀, i₀)
  · simp only [heq, ↓reduceIte]
    have hmem : ([(d₀, i₀)], d₀) ∈ {p : List (State n × Fin n) × State n |
        (d₀, i₀) ∈ p.1} := by simp
    have hpre : ((fun p : List (State n × Fin n) × State n => ((d₀, i₀) :: p.1, p.2)) ⁻¹'
        {p | (d₀, i₀) ∈ p.1}) = Set.univ := by
      ext p; simp
    have h1 : (transitionTraceFrom n (d₀ + prevUnitVec n i₀) i₀).toOuterMeasure Set.univ = 1 := by
      simp [PMF.toOuterMeasure_apply]
    simp only [hmem, ↓reduceIte, hpre, h1, mul_one]
    exact inv_succ_add_div_succ i₀.1
  · simp only [heq, ↓reduceIte]
    have hnmem : ([(d₀, i₀)], d₀) ∉ {p : List (State n × Fin n) × State n | (d, i) ∈ p.1} := by
      simp [heq]
    have hpre : ((fun p : List (State n × Fin n) × State n => ((d₀, i₀) :: p.1, p.2)) ⁻¹'
        {p | (d, i) ∈ p.1}) = {p | (d, i) ∈ p.1} := by
      ext p; simp [heq]
    simp only [hnmem, ↓reduceIte, mul_zero, zero_add, hpre, visitProbFrom_eq_toOuterMeasure]

/-- Every initial transitional state `(d, i)` is visited with probability `1`. -/
theorem visitProbFrom_self (n : ℕ) (d : State n) (i : Fin n) :
    visitProbFrom n d i d i = 1 := by
  by_cases hi : i.1 + 1 = n
  · simp [visitProbFrom_last_step n d i hi]
  · have hilt : i.1 + 1 < n := by omega
    by_cases hd : d ⟨i.1, by omega⟩ = 0
    · simp [visitProbFrom_step_zero n d i hilt hd]
    · simp [visitProbFrom_step_pos n d i hilt (Nat.pos_of_ne_zero hd)]

/-- Starting from the last ball `i₀.1 + 1 = n`, only states of the form `(d₀ + k • e_{n-1}, i₀)`
can be visited. -/
private theorem visitProbFrom_last_eq_zero_of_not_add (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (hi₀ : i₀.1 + 1 = n) (d : State n) (i : Fin n)
    (h : ¬ ∃ k : ℕ, d = d₀ + k • prevUnitVec n i₀ ∧ i = i₀) :
    visitProbFrom n d₀ i₀ d i = 0 := by
  rw [visitProbFrom_eq_toOuterMeasure, transitionTraceFrom_last_eq_map n d₀ i₀ hi₀,
    PMF.toOuterMeasure_map_apply]
  have hempty : ((fun k : ℕ =>
      (List.ofFn fun m : Fin (k + 1) => (d₀ + m.1 • prevUnitVec n i₀, i₀),
        d₀ + k • prevUnitVec n i₀)) ⁻¹' {p | (d, i) ∈ p.1}) = ∅ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_ofFn, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨m, hm⟩
    exact h ⟨m.1, (Prod.mk.inj hm).1.symm, (Prod.mk.inj hm).2.symm⟩
  rw [hempty]
  simp

/-- The active ball index never decreases during a transition. -/
private theorem visitProbFrom_eq_zero_of_lt_index (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (d : State n) (i : Fin n) (hlt : i.1 < i₀.1) :
    visitProbFrom n d₀ i₀ d i = 0 := by
  induction d₀, i₀ using state_ball_ind with
  | hlast d₀ i₀ hi₀ =>
    exact visitProbFrom_last_eq_zero_of_not_add n d₀ i₀ hi₀ d i
      (fun ⟨_, _, heq⟩ => by subst heq; exact lt_irrefl _ hlt)
  | hzero d₀ i₀ hi₀ hd₀ ih =>
    have hne : (d, i) ≠ (d₀, i₀) := fun heq => by
      have hv : i.1 = i₀.1 := congrArg (fun p : State n × Fin n => p.2.1) heq
      omega
    rw [visitProbFrom_step_zero n d₀ i₀ hi₀ hd₀]
    simp only [hne, ↓reduceIte]
    exact ih (by dsimp only; omega)
  | hpos d₀ i₀ hi₀ hd₀ ih =>
    have hne : (d, i) ≠ (d₀, i₀) := fun heq => by
      have hv : i.1 = i₀.1 := congrArg (fun p : State n × Fin n => p.2.1) heq
      omega
    rw [visitProbFrom_step_pos n d₀ i₀ hi₀ hd₀]
    simp only [hne, ↓reduceIte]
    rw [ih hlt, mul_zero]

/-- While staying at the same active ball `i > 0`, the `(i - 1)`-th dot count never decreases
and strictly increases on every skip; hence if `d ≠ d₀` and `d_{i-1} ≤ d₀_{i-1}`, then `(d, i)`
cannot be visited from `(d₀, i)`. -/
private theorem visitProbFrom_eq_zero_of_le_prev_ne (n : ℕ) (d₀ : State n) (i : Fin n)
    (hi : 0 < i.1) (d : State n)
    (hle : d ⟨i.1 - 1, by omega⟩ ≤ d₀ ⟨i.1 - 1, by omega⟩) (hne : d ≠ d₀) :
    visitProbFrom n d₀ i d i = 0 := by
  by_cases hlast : i.1 + 1 = n
  · refine visitProbFrom_last_eq_zero_of_not_add n d₀ i hlast d i ?_
    rintro ⟨k, rfl, _⟩
    cases k with
    | zero => exact hne (by simp)
    | succ m =>
      simp [prevUnitVec_apply_self n i hi] at hle
  · have hilt : i.1 + 1 < n := by omega
    have haux : ∀ m (d₀ : State n), d₀ ⟨i.1, by omega⟩ = m →
        d ⟨i.1 - 1, by omega⟩ ≤ d₀ ⟨i.1 - 1, by omega⟩ → d ≠ d₀ →
        visitProbFrom n d₀ i d i = 0 := by
      intro m
      induction m with
      | zero =>
        intro d₀ hd₀ _ hne'
        have hpne : (d, i) ≠ (d₀, i) := fun heq => hne' (Prod.mk.inj heq).1
        rw [visitProbFrom_step_zero n d₀ i hilt hd₀]
        simp only [hpne, ↓reduceIte]
        exact visitProbFrom_eq_zero_of_lt_index n d₀ ⟨i.1 + 1, hilt⟩ d i (by dsimp only; omega)
      | succ m ihm =>
        intro d₀ hd₀ hle' hne'
        have hpne : (d, i) ≠ (d₀, i) := fun heq => hne' (Prod.mk.inj heq).1
        rw [visitProbFrom_step_pos n d₀ i hilt (by omega)]
        simp only [hpne, ↓reduceIte]
        have hcoord : (d₀ - unitVec n i + prevUnitVec n i) ⟨i.1, by omega⟩ = m := by
          change d₀ ⟨i.1, by omega⟩ - unitVec n i ⟨i.1, by omega⟩ +
            prevUnitVec n i ⟨i.1, by omega⟩ = m
          rw [hd₀, unitVec_self, prevUnitVec_apply_eq]
          omega
        have hprev : (d₀ - unitVec n i + prevUnitVec n i) ⟨i.1 - 1, by omega⟩ =
            d₀ ⟨i.1 - 1, by omega⟩ + 1 := by
          change d₀ ⟨i.1 - 1, by omega⟩ - unitVec n i ⟨i.1 - 1, by omega⟩ +
            prevUnitVec n i ⟨i.1 - 1, by omega⟩ = _
          rw [unitVec_ne n i ⟨i.1 - 1, by omega⟩ (by dsimp only; omega),
            prevUnitVec_apply_self n i hi, Nat.sub_zero]
        have hne2 : d ≠ d₀ - unitVec n i + prevUnitVec n i := by
          intro heq
          have := congrFun heq ⟨i.1 - 1, by omega⟩
          omega
        rw [ihm _ hcoord (by omega) hne2, mul_zero]
    exact haux (d₀ ⟨i.1, by omega⟩) d₀ rfl hle hne

/-- Ball `0` is visited iff it is the starting transitional state. -/
private theorem visitProbFrom_ball_zero (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (d : State n) (hn : 0 < n) :
    visitProbFrom n d₀ i₀ d ⟨0, hn⟩ = if (d₀, i₀) = (d, ⟨0, hn⟩) then 1 else 0 := by
  by_cases hi₀ : i₀.1 = 0
  · have hi₀_eq : i₀ = ⟨0, hn⟩ := Fin.ext hi₀
    subst hi₀_eq
    by_cases hd : d₀ = d
    · subst hd
      simp [visitProbFrom_self]
    · have hne : (d₀, (⟨0, hn⟩ : Fin n)) ≠ (d, ⟨0, hn⟩) := fun heq => hd (Prod.mk.inj heq).1
      simp only [hne, ↓reduceIte]
      by_cases hlast : (0 : ℕ) + 1 = n
      · refine visitProbFrom_last_eq_zero_of_not_add n d₀ ⟨0, hn⟩ hlast d ⟨0, hn⟩ ?_
        rintro ⟨k, rfl, _⟩
        exact hd (by simp [prevUnitVec_zero n ⟨0, hn⟩ rfl])
      · have hilt : (0 : ℕ) + 1 < n := by omega
        by_cases hd0 : d₀ ⟨0, by omega⟩ = 0
        · rw [visitProbFrom_step_zero n d₀ ⟨0, hn⟩ hilt hd0]
          simp only [Ne.symm hne, ↓reduceIte]
          exact visitProbFrom_eq_zero_of_lt_index n d₀ ⟨1, hilt⟩ d ⟨0, hn⟩ (by dsimp only; omega)
        · rw [visitProbFrom_step_pos n d₀ ⟨0, hn⟩ hilt (Nat.pos_of_ne_zero hd0)]
          simp [Ne.symm hne]
  · have hne : (d₀, i₀) ≠ (d, ⟨0, hn⟩) := fun heq =>
      hi₀ (congrArg (fun p : State n × Fin n => p.2.1) heq)
    simp only [hne, ↓reduceIte]
    exact visitProbFrom_eq_zero_of_lt_index n d₀ i₀ d ⟨0, hn⟩ (by dsimp only; omega)

/-- Pointwise overtaking identity for `visitProbFrom`: when `i > 0` and `d_{i-1} = 0`,
`(d, i)` is visited either as the initial transitional state or by overtaking from `(d, i - 1)`. -/
private theorem visitProbFrom_overtake (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (d : State n) (i : Fin n) (hi : 0 < i.1) (hd : d ⟨i.1 - 1, by omega⟩ = 0) :
    visitProbFrom n d₀ i₀ d i =
      (if (d₀, i₀) = (d, i) then 1 else 0) + visitProbFrom n d₀ i₀ d ⟨i.1 - 1, by omega⟩ := by
  induction d₀, i₀ using state_ball_ind with
  | hlast d₀ i₀ hi₀ =>
    have hprev_zero : visitProbFrom n d₀ i₀ d ⟨i.1 - 1, by omega⟩ = 0 :=
      visitProbFrom_eq_zero_of_lt_index n d₀ i₀ d ⟨i.1 - 1, by omega⟩ (by dsimp only; omega)
    rw [hprev_zero, add_zero]
    by_cases heq : (d₀, i₀) = (d, i)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp [visitProbFrom_self]
    · simp only [heq, ↓reduceIte]
      refine visitProbFrom_last_eq_zero_of_not_add n d₀ i₀ hi₀ d i ?_
      rintro ⟨k, rfl, rfl⟩
      cases k with
      | zero => exact heq (by simp)
      | succ m =>
        have hpos : 0 < (d₀ + (m + 1) • prevUnitVec n i) ⟨i.1 - 1, by omega⟩ := by
          simp [prevUnitVec_apply_self n i hi]
        omega
  | hzero d₀ i₀ hi₀ hd₀ ih =>
    by_cases heq : (d₀, i₀) = (d, i)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [↓reduceIte, visitProbFrom_self]
      rw [visitProbFrom_eq_zero_of_lt_index n d₀ i₀ d₀ ⟨i₀.1 - 1, by omega⟩ (by dsimp only; omega),
        add_zero]
    · simp only [heq, ↓reduceIte, zero_add]
      rw [visitProbFrom_step_zero n d₀ i₀ hi₀ hd₀ d i,
        visitProbFrom_step_zero n d₀ i₀ hi₀ hd₀ d ⟨i.1 - 1, by omega⟩]
      simp only [Ne.symm heq, ↓reduceIte]
      by_cases hprev : (d, (⟨i.1 - 1, by omega⟩ : Fin n)) = (d₀, i₀)
      · simp only [hprev, ↓reduceIte]
        rcases Prod.mk.inj hprev with ⟨rfl, hi_eq⟩
        have hv : i.1 - 1 = i₀.1 := by
          have := congrArg Fin.val hi_eq
          simpa using this
        have hsucc : (⟨i₀.1 + 1, hi₀⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
        rw [hsucc, visitProbFrom_self]
      · simp only [hprev, ↓reduceIte]
        rw [ih]
        have hne2 : (d₀, (⟨i₀.1 + 1, hi₀⟩ : Fin n)) ≠ (d, i) := by
          intro h2
          rcases Prod.mk.inj h2 with ⟨rfl, h2i⟩
          have hv : i₀.1 + 1 = i.1 := by
            have := congrArg Fin.val h2i
            simpa using this
          exact hprev (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
        simp [hne2]
  | hpos d₀ i₀ hi₀ hd₀ ih =>
    by_cases heq : (d₀, i₀) = (d, i)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [↓reduceIte, visitProbFrom_self]
      rw [visitProbFrom_eq_zero_of_lt_index n d₀ i₀ d₀ ⟨i₀.1 - 1, by omega⟩ (by dsimp only; omega),
        add_zero]
    · simp only [heq, ↓reduceIte, zero_add]
      rw [visitProbFrom_step_pos n d₀ i₀ hi₀ hd₀ d i,
        visitProbFrom_step_pos n d₀ i₀ hi₀ hd₀ d ⟨i.1 - 1, by omega⟩]
      simp only [Ne.symm heq, ↓reduceIte]
      have hne_prev : (d, (⟨i.1 - 1, by omega⟩ : Fin n)) ≠ (d₀, i₀) := by
        intro hprev
        rcases Prod.mk.inj hprev with ⟨hd_eq, hi_eq⟩
        have hval : i₀.1 = i.1 - 1 := by
          have := congrArg Fin.val hi_eq
          simpa using this.symm
        have hzero_d0 : d₀ ⟨i₀.1, by omega⟩ = 0 := by
          rw [← hd_eq]
          convert hd using 2
          exact Fin.ext hval
        omega
      simp only [hne_prev, ↓reduceIte]
      rw [ih]
      have hne_next : (d₀ - unitVec n i₀ + prevUnitVec n i₀, i₀) ≠ (d, i) := by
        intro h2
        rcases Prod.mk.inj h2 with ⟨hd2, rfl⟩
        have h1 : (d₀ - unitVec n i₀ + prevUnitVec n i₀) ⟨i₀.1 - 1, by omega⟩ =
            d₀ ⟨i₀.1 - 1, by omega⟩ + 1 := by
          change d₀ ⟨i₀.1 - 1, by omega⟩ - unitVec n i₀ ⟨i₀.1 - 1, by omega⟩ +
            prevUnitVec n i₀ ⟨i₀.1 - 1, by omega⟩ = _
          rw [unitVec_ne n i₀ ⟨i₀.1 - 1, by omega⟩ (by dsimp only; omega),
            prevUnitVec_apply_self n i₀ hi, Nat.sub_zero]
        have := congrFun hd2 ⟨i₀.1 - 1, by omega⟩
        omega
      simp [hne_next]

/-- Helper identity: subtracting `prevUnitVec n i` and adding `unitVec n i` is the inverse of
a Rule 2.1 skip when `d_{i-1} > 0`. -/
private theorem skip_pred_step {n : ℕ} (d : State n) (i : Fin n) (hi : 0 < i.1)
    (hd : 0 < d ⟨i.1 - 1, by omega⟩) :
    d - prevUnitVec n i + unitVec n i - unitVec n i + prevUnitVec n i = d := by
  funext j
  change d j - prevUnitVec n i j + unitVec n i j - unitVec n i j + prevUnitVec n i j = d j
  by_cases hj : j.1 + 1 = i.1
  · have hj_eq : j = ⟨i.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hj_eq, prevUnitVec_apply_self n i hi,
      unitVec_ne n i ⟨i.1 - 1, by omega⟩ (by dsimp only; omega)]
    omega
  · rw [prevUnitVec_apply_ne n i j hj]
    omega

/-- Helper identity: the forward skip map is right-inverse to forming the predecessor when
`d₀_i > 0` (or `i.1 + 1 = n`). -/
private theorem step_pred_eq {n : ℕ} (d₀ : State n) (i : Fin n) (hi : 0 < i.1)
    (hd₀ : i.1 + 1 = n ∨ ∃ h : i.1 < n - 1, 0 < d₀ ⟨i.1, h⟩) :
    (d₀ - unitVec n i + prevUnitVec n i) - prevUnitVec n i + unitVec n i = d₀ := by
  funext j
  change d₀ j - unitVec n i j + prevUnitVec n i j - prevUnitVec n i j + unitVec n i j = d₀ j
  by_cases hj : j.1 = i.1
  · rcases hd₀ with hlast | ⟨hlt, hpos⟩
    · omega
    · have hj_eq : j = ⟨i.1, hlt⟩ := Fin.ext hj
      rw [hj_eq, unitVec_self, prevUnitVec_apply_eq]
      omega
  · rw [unitVec_ne n i j hj]
    omega

/-- Pointwise skipping identity for `visitProbFrom`: when `i > 0` and `d_{i-1} > 0`,
`(d, i)` is visited either as the initial transitional state or by a skip from
`(d - e_{i-1} + e_i, i)` with probability `i / (i + 1)`. -/
private theorem visitProbFrom_skip (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (d : State n) (i : Fin n) (hi : 0 < i.1) (hd : 0 < d ⟨i.1 - 1, by omega⟩) :
    visitProbFrom n d₀ i₀ d i =
      (if (d₀, i₀) = (d, i) then 1 else 0) +
        visitProbFrom n d₀ i₀ (d - prevUnitVec n i + unitVec n i) i *
          (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) := by
  have hdPred_lt : (d - prevUnitVec n i + unitVec n i) ⟨i.1 - 1, by omega⟩ <
      d ⟨i.1 - 1, by omega⟩ := by
    change d ⟨i.1 - 1, by omega⟩ - prevUnitVec n i ⟨i.1 - 1, by omega⟩ +
      unitVec n i ⟨i.1 - 1, by omega⟩ < _
    rw [prevUnitVec_apply_self n i hi, unitVec_ne n i ⟨i.1 - 1, by omega⟩ (by dsimp only; omega)]
    omega
  have hdPred_ne : d - prevUnitVec n i + unitVec n i ≠ d := fun h => by
    have := congrFun h ⟨i.1 - 1, by omega⟩
    omega
  induction d₀, i₀ using state_ball_ind with
  | hlast d₀ i₀ hi₀ =>
    by_cases hi_eq : i = i₀
    · subst hi_eq
      have hunit0 : unitVec n i = 0 := unitVec_last n i hi₀
      have hdPred_eq : d - prevUnitVec n i + unitVec n i = d - prevUnitVec n i := by
        simp [hunit0]
      by_cases heq : d₀ = d
      · subst heq
        simp only [↓reduceIte, visitProbFrom_self]
        rw [visitProbFrom_eq_zero_of_le_prev_ne n d₀ i hi _ hdPred_lt.le hdPred_ne,
          zero_mul, add_zero]
      · have hpne : (d₀, i) ≠ (d, i) := fun h => heq (Prod.mk.inj h).1
        simp only [hpne, ↓reduceIte, zero_add]
        by_cases hreach : ∃ k : ℕ, d - prevUnitVec n i + unitVec n i = d₀ + k • prevUnitVec n i
        · obtain ⟨k, hk⟩ := hreach
          have hd_eq : d = d₀ + (k + 1) • prevUnitVec n i := by
            have hstep := skip_pred_step d i hi hd
            have hstep' : d - prevUnitVec n i + prevUnitVec n i = d := by
              funext j
              have := congrFun hstep j
              simpa [hunit0] using this
            rw [← hstep', ← hdPred_eq, hk, add_smul, one_smul, add_assoc]
          rw [visitProbFrom_eq_toOuterMeasure, visitProbFrom_eq_toOuterMeasure,
            transitionTraceFrom_last_eq_map n d₀ i hi₀, PMF.toOuterMeasure_map_apply,
            PMF.toOuterMeasure_map_apply]
          have hpre_d : ((fun m : ℕ =>
              (List.ofFn fun j : Fin (m + 1) => (d₀ + j.1 • prevUnitVec n i, i),
                d₀ + m • prevUnitVec n i)) ⁻¹' {p | (d, i) ∈ p.1}) = {m | k + 1 ≤ m} := by
            ext m
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_ofFn, Prod.mk.injEq,
              and_true]
            constructor
            · rintro ⟨j, hj⟩
              have hj_val : j.1 = k + 1 := by
                have := congrFun (hj.trans hd_eq) ⟨i.1 - 1, by omega⟩
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  prevUnitVec_apply_self n i hi, mul_one] at this
                omega
              omega
            · intro hle
              exact ⟨⟨k + 1, by omega⟩, hd_eq.symm⟩
          have hpre_p : ((fun m : ℕ =>
              (List.ofFn fun j : Fin (m + 1) => (d₀ + j.1 • prevUnitVec n i, i),
                d₀ + m • prevUnitVec n i)) ⁻¹'
              {p | (d - prevUnitVec n i + unitVec n i, i) ∈ p.1}) = {m | k ≤ m} := by
            ext m
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_ofFn, Prod.mk.injEq,
              and_true]
            constructor
            · rintro ⟨j, hj⟩
              have hj_val : j.1 = k := by
                have := congrFun (hj.trans hk) ⟨i.1 - 1, by omega⟩
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                  prevUnitVec_apply_self n i hi, mul_one] at this
                omega
              omega
            · intro hle
              exact ⟨⟨k, by omega⟩, hk.symm⟩
          rw [hpre_d, hpre_p]
          have hge_eval : ∀ r : ℕ,
              (geometricMeasure (lastBallParam n (by omega))).toPMF.toOuterMeasure {m | r ≤ m} =
                ENNReal.ofReal ((1 - (lastBallParam n (by omega) : ℝ)) ^ r) := by
            intro r
            rw [← PMF.toMeasure_apply_eq_toOuterMeasure, Measure.toPMF_toMeasure,
              ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            congr 1
            exact geometricMeasure_real_Ici (lastBallParam_ne_zero n (by omega)) r
          rw [hge_eval (k + 1), hge_eval k]
          have hcoef : (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) =
              ENNReal.ofReal (1 - (lastBallParam n (by omega) : ℝ)) := by
            have h1 : (1 - (lastBallParam n (by omega) : ℝ)) =
                (i.1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
              rw [lastBallParam_coe]
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
              have hi_cast : ((i.1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hi₀
              rw [hi_cast]
              push_cast at hi_cast ⊢
              field_simp [hn_pos.ne']
              linarith
            rw [h1, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
              ENNReal.ofReal_natCast]
          rw [hcoef, ← ENNReal.ofReal_mul (pow_nonneg
            (by linarith [(lastBallParam n (by omega)).2.2]) _), ← pow_succ]
        · have hnot_d : ¬ ∃ k : ℕ, d = d₀ + k • prevUnitVec n i ∧ i = i := by
            rintro ⟨k, hk, _⟩
            cases k with
            | zero => exact heq (by simpa using hk.symm)
            | succ m =>
              refine hreach ⟨m, ?_⟩
              rw [hdPred_eq, hk, add_smul, one_smul, ← add_assoc]
              funext j
              exact (Nat.add_sub_cancel (d₀ j + m * prevUnitVec n i j) (prevUnitVec n i j))
          have hnot_p : ¬ ∃ k : ℕ,
              d - prevUnitVec n i + unitVec n i = d₀ + k • prevUnitVec n i ∧ i = i :=
            fun ⟨k, hk, _⟩ => hreach ⟨k, hk⟩
          rw [visitProbFrom_last_eq_zero_of_not_add n d₀ i hi₀ d i hnot_d,
            visitProbFrom_last_eq_zero_of_not_add n d₀ i hi₀ _ i hnot_p, zero_mul]
    · have hlt : i.1 < i₀.1 := by omega
      have hpne : (d₀, i₀) ≠ (d, i) := fun h => hi_eq (Prod.mk.inj h).2.symm
      simp only [hpne, ↓reduceIte, zero_add]
      rw [visitProbFrom_eq_zero_of_lt_index n d₀ i₀ d i hlt,
        visitProbFrom_eq_zero_of_lt_index n d₀ i₀ _ i hlt, zero_mul]
  | hzero d₀ i₀ hi₀ hd₀ ih =>
    by_cases heq : (d₀, i₀) = (d, i)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [↓reduceIte, visitProbFrom_self]
      rw [visitProbFrom_eq_zero_of_le_prev_ne n d₀ i₀ hi _ hdPred_lt.le hdPred_ne,
        zero_mul, add_zero]
    · simp only [heq, ↓reduceIte, zero_add]
      rw [visitProbFrom_step_zero n d₀ i₀ hi₀ hd₀ d i,
        visitProbFrom_step_zero n d₀ i₀ hi₀ hd₀ (d - prevUnitVec n i + unitVec n i) i]
      simp only [Ne.symm heq, ↓reduceIte]
      have hne_p : (d - prevUnitVec n i + unitVec n i, i) ≠ (d₀, i₀) := by
        intro hp
        rcases Prod.mk.inj hp with ⟨hd_eq, rfl⟩
        have hpos : 0 < (d - prevUnitVec n i + unitVec n i) ⟨i.1, by omega⟩ := by
          change 0 < d ⟨i.1, by omega⟩ - prevUnitVec n i ⟨i.1, by omega⟩ +
            unitVec n i ⟨i.1, by omega⟩
          rw [unitVec_self]
          omega
        rw [hd_eq, hd₀] at hpos
        exact lt_irrefl _ hpos
      simp only [hne_p, ↓reduceIte]
      rw [ih]
      have hne_next : (d₀, (⟨i₀.1 + 1, hi₀⟩ : Fin n)) ≠ (d, i) := by
        intro h2
        rcases Prod.mk.inj h2 with ⟨rfl, h2i⟩
        have hval : i₀.1 + 1 = i.1 := by
          have := congrArg Fin.val h2i
          simpa using this
        have h0 : d₀ ⟨i.1 - 1, by omega⟩ = 0 := by
          convert hd₀ using 2
          exact Fin.ext (by dsimp only; omega)
        omega
      simp [hne_next]
  | hpos d₀ i₀ hi₀ hd₀ ih =>
    by_cases heq : (d₀, i₀) = (d, i)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [↓reduceIte, visitProbFrom_self]
      rw [visitProbFrom_eq_zero_of_le_prev_ne n d₀ i₀ hi _ hdPred_lt.le hdPred_ne,
        zero_mul, add_zero]
    · simp only [heq, ↓reduceIte, zero_add]
      rw [visitProbFrom_step_pos n d₀ i₀ hi₀ hd₀ d i,
        visitProbFrom_step_pos n d₀ i₀ hi₀ hd₀ (d - prevUnitVec n i + unitVec n i) i]
      simp only [Ne.symm heq, ↓reduceIte]
      by_cases hp : (d - prevUnitVec n i + unitVec n i, i) = (d₀, i₀)
      · simp only [hp, ↓reduceIte, one_mul]
        rcases Prod.mk.inj hp with ⟨hd_eq, hi_eq⟩
        subst hi_eq
        have hnext_eq : d₀ - unitVec n i + prevUnitVec n i = d := by
          rw [← hd_eq]
          exact skip_pred_step d i hi hd
        rw [hnext_eq, visitProbFrom_self, mul_one]
      · simp only [hp, ↓reduceIte]
        rw [ih]
        have hne_next : (d₀ - unitVec n i₀ + prevUnitVec n i₀, i₀) ≠ (d, i) := by
          intro h2
          rcases Prod.mk.inj h2 with ⟨hd2, rfl⟩
          refine hp (Prod.ext ?_ rfl)
          rw [← hd2]
          exact step_pred_eq d₀ i₀ hi (Or.inr ⟨by omega, hd₀⟩)
        simp only [hne_next, ↓reduceIte, zero_add]
        rw [mul_assoc, mul_comm (visitProbFrom _ _ _ _ _), ← mul_assoc]

/-! ### Lemma `lem:geom-probability` -/

/-- Exact recurrence for `transitionalProb` at `i = 0`. -/
private theorem transitionalProb_ball_zero {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) :
    transitionalProb σ hσ d ⟨0, pos_of_pmf_fin σ⟩ =
      stationaryPMF σ hσ d * σ ⟨0, pos_of_pmf_fin σ⟩ := by
  rw [transitionalProb_eq_tsum]
  have hinner : ∀ d₀ : State n,
      (∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d ⟨0, pos_of_pmf_fin σ⟩) =
        if d₀ = d then σ ⟨0, pos_of_pmf_fin σ⟩ else 0 := by
    intro d₀
    calc
      ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d ⟨0, pos_of_pmf_fin σ⟩
          = ∑ i₀ : Fin n, σ i₀ * (if (d₀, i₀) = (d, ⟨0, pos_of_pmf_fin σ⟩) then 1 else 0) := by
              refine Finset.sum_congr rfl fun i₀ _ => ?_
              rw [visitProbFrom_ball_zero]
      _ = if d₀ = d then σ ⟨0, pos_of_pmf_fin σ⟩ else 0 := by
            by_cases hd : d₀ = d
            · subst hd
              simp only [↓reduceIte]
              rw [Finset.sum_eq_single ⟨0, pos_of_pmf_fin σ⟩]
              · simp
              · intro i₀ _ hne
                simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · simp only [hd, ↓reduceIte]
              exact Finset.sum_eq_zero fun i₀ _ => by simp [hd]
  simp_rw [hinner]
  rw [tsum_eq_single d]
  · simp
  · intro d₀ hd₀
    simp [hd₀]

/-- Exact overtaking recurrence for `transitionalProb` when `i > 0` and `d_{i-1} = 0`. -/
private theorem transitionalProb_overtake {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) (i : Fin n) (hi : 0 < i.1) (hd : d ⟨i.1 - 1, by omega⟩ = 0) :
    transitionalProb σ hσ d i =
      stationaryPMF σ hσ d * σ i + transitionalProb σ hσ d ⟨i.1 - 1, by omega⟩ := by
  rw [transitionalProb_eq_tsum, transitionalProb_eq_tsum]
  have hexp : ∀ d₀ : State n,
      stationaryPMF σ hσ d₀ * ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d i =
        (if d₀ = d then stationaryPMF σ hσ d * σ i else 0) +
          stationaryPMF σ hσ d₀ *
            ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d ⟨i.1 - 1, by omega⟩ := by
    intro d₀
    have hsum :
        (∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d i) =
          (if d₀ = d then σ i else 0) +
            ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d ⟨i.1 - 1, by omega⟩ := by
      calc
        ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d i
            = ∑ i₀ : Fin n,
                (σ i₀ * (if (d₀, i₀) = (d, i) then 1 else 0) +
                  σ i₀ * visitProbFrom n d₀ i₀ d ⟨i.1 - 1, by omega⟩) := by
              refine Finset.sum_congr rfl fun i₀ _ => ?_
              rw [visitProbFrom_overtake n d₀ i₀ d i hi hd, mul_add]
        _ = (∑ i₀ : Fin n, σ i₀ * (if (d₀, i₀) = (d, i) then 1 else 0)) +
              ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d ⟨i.1 - 1, by omega⟩ :=
              Finset.sum_add_distrib
        _ = (if d₀ = d then σ i else 0) +
              ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d ⟨i.1 - 1, by omega⟩ := by
              congr 1
              by_cases hd0 : d₀ = d
              · subst hd0
                simp only [↓reduceIte]
                rw [Finset.sum_eq_single i]
                · simp
                · intro i₀ _ hne; simp [hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · simp only [hd0, ↓reduceIte]
                exact Finset.sum_eq_zero fun i₀ _ => by simp [hd0]
    rw [hsum, mul_add]
    congr 1
    split_ifs with hd0
    · subst hd0; rfl
    · simp
  simp_rw [hexp]
  rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, tsum_eq_single d]
  · simp
  · intro d₀ hd₀
    simp [hd₀]

/-- Exact skipping recurrence for `transitionalProb` when `i > 0` and `d_{i-1} > 0`. -/
private theorem transitionalProb_skip {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) (i : Fin n) (hi : 0 < i.1) (hd : 0 < d ⟨i.1 - 1, by omega⟩) :
    transitionalProb σ hσ d i =
      stationaryPMF σ hσ d * σ i +
        transitionalProb σ hσ (d - prevUnitVec n i + unitVec n i) i *
          (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) := by
  let dPred : State n := d - prevUnitVec n i + unitVec n i
  let c : ℝ≥0∞ := ((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)
  rw [transitionalProb_eq_tsum, transitionalProb_eq_tsum]
  have hexp : ∀ d₀ : State n,
      stationaryPMF σ hσ d₀ * ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d i =
        (if d₀ = d then stationaryPMF σ hσ d * σ i else 0) +
          (stationaryPMF σ hσ d₀ *
            ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ dPred i) * c := by
    intro d₀
    have hsum :
        (∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d i) =
          (if d₀ = d then σ i else 0) +
            (∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ dPred i) * c := by
      calc
        ∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ d i
            = ∑ i₀ : Fin n,
                (σ i₀ * (if (d₀, i₀) = (d, i) then 1 else 0) +
                  (σ i₀ * visitProbFrom n d₀ i₀ dPred i) * c) := by
              refine Finset.sum_congr rfl fun i₀ _ => ?_
              rw [visitProbFrom_skip n d₀ i₀ d i hi hd, mul_add, mul_assoc]
        _ = (∑ i₀ : Fin n, σ i₀ * (if (d₀, i₀) = (d, i) then 1 else 0)) +
              (∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ dPred i) * c := by
              rw [Finset.sum_add_distrib, Finset.sum_mul]
        _ = (if d₀ = d then σ i else 0) +
              (∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ dPred i) * c := by
              congr 1
              by_cases hd0 : d₀ = d
              · subst hd0
                simp only [↓reduceIte]
                rw [Finset.sum_eq_single i]
                · simp
                · intro i₀ _ hne; simp [hne]
                · intro h; exact (h (Finset.mem_univ _)).elim
              · simp only [hd0, ↓reduceIte]
                exact Finset.sum_eq_zero fun i₀ _ => by simp [hd0]
    rw [hsum, mul_add, mul_assoc]
    congr 1
    split_ifs with hd0
    · subst hd0; rfl
    · simp
  simp_rw [hexp]
  rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
    ENNReal.tsum_mul_right, tsum_eq_single d]
  · simp [dPred, c]
  · intro d₀ hd₀
    simp [hd₀]

/-- **Lemma (`lem:geom-probability`, `main.tex`, lines 358–396)**:
When transitioning from `d_start ~ π` according to `P` with `σ` satisfying `(☆)`, the probability
`ν(d, i)` that transitional state `(d, i)` occurs is `π(d) · σ_{≤ i}`. -/
theorem lem_geom_probability {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ)
    (d : State n) (i : Fin n) :
    transitionalProb σ hσ d i = stationaryPMF σ hσ d * ENNReal.ofReal (cdf σ i) := by
  have hind : ∀ (k : ℕ) (hk : k < n) (d : State n),
      transitionalProb σ hσ d ⟨k, hk⟩ =
        stationaryPMF σ hσ d * ENNReal.ofReal (cdf σ ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro hk d
      rw [transitionalProb_ball_zero σ hσ d, cdf_zero σ hk,
        ENNReal.ofReal_toReal (σ.apply_ne_top _)]
    | succ k ihk =>
      intro hk d
      let i : Fin n := ⟨k + 1, hk⟩
      have hi : 0 < i.1 := Nat.succ_pos k
      have hcoord : ∀ m (d : State n), d ⟨k, by omega⟩ = m →
          transitionalProb σ hσ d i = stationaryPMF σ hσ d * ENNReal.ofReal (cdf σ i) := by
        intro m
        induction m with
        | zero =>
          intro d hd
          rw [transitionalProb_overtake σ hσ d i hi (by simpa [i] using hd)]
          have hiPrev : (⟨i.1 - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by dsimp [i])
          rw [hiPrev, ihk (by omega) d, ← ENNReal.ofReal_toReal (σ.apply_ne_top i),
            ← mul_add, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (cdf_nonneg σ _),
            add_comm, ← cdf_succ σ k hk]
        | succ m ihm =>
          intro d hd
          rw [transitionalProb_skip σ hσ d i hi (by dsimp [i]; omega)]
          let dPred : State n := d - prevUnitVec n i + unitVec n i
          have hdPred_k : dPred ⟨k, by omega⟩ = m := by
            change d ⟨k, by omega⟩ - prevUnitVec n i ⟨k, by omega⟩ +
              unitVec n i ⟨k, by omega⟩ = m
            have hpu : prevUnitVec n i ⟨k, by omega⟩ = 1 := by
              simpa [i] using prevUnitVec_apply_self n i hi
            have hu : unitVec n i ⟨k, by omega⟩ = 0 :=
              unitVec_ne n i ⟨k, by omega⟩ (by dsimp [i]; omega)
            rw [hd, hpu, hu]
            omega
          rw [ihm dPred hdPred_k]
          let dSub : State n := d - prevUnitVec n i
          have hd_eq : d = dSub + unitVec n ⟨k, by omega⟩ := by
            funext j
            change d j = d j - prevUnitVec n i j + unitVec n ⟨k, by omega⟩ j
            by_cases hj : j.1 = k
            · have hj_eq : j = ⟨k, by omega⟩ := Fin.ext hj
              rw [hj_eq]
              have hpu : prevUnitVec n i ⟨k, by omega⟩ = 1 := by
                simpa [i] using prevUnitVec_apply_self n i hi
              rw [hpu, unitVec_self]
              omega
            · rw [prevUnitVec_apply_ne n i j (by dsimp [i]; omega),
                unitVec_ne n ⟨k, by omega⟩ j hj]
              omega
          have hpi_d : stationaryPMF σ hσ d =
              stationaryPMF σ hσ dSub *
                ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / ((n : ℝ) * cdf σ ⟨k, by omega⟩)) := by
            conv_lhs => rw [hd_eq]
            exact stationaryPMF_add_unitVec σ hσ dSub ⟨k, by omega⟩
          have hpi_pred : stationaryPMF σ hσ dPred =
              stationaryPMF σ hσ dSub *
                ENNReal.ofReal (((k + 2 : ℕ) : ℝ) / ((n : ℝ) * cdf σ i)) := by
            exact stationaryPMF_add_unitVec σ hσ dSub i
          have hcoef :
              (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) =
                ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
            dsimp [i]
            rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
              ENNReal.ofReal_natCast]
          have hterm :
              stationaryPMF σ hσ dPred * ENNReal.ofReal (cdf σ i) *
                  (((i.1 : ℕ) : ℝ≥0∞) / ((i.1 + 1 : ℕ) : ℝ≥0∞)) =
                stationaryPMF σ hσ d * ENNReal.ofReal (cdf σ ⟨k, by omega⟩) := by
            rw [hpi_pred, hpi_d, hcoef, mul_assoc, mul_assoc, mul_assoc]
            congr 1
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_pmf_fin σ)
            have hck_pos : 0 < cdf σ ⟨k, by omega⟩ := hσ.cdf_pos ⟨k, by omega⟩
            have hci_pos : 0 < cdf σ i := hσ.cdf_pos i
            rw [← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hn_pos.ne', hck_pos.ne', hci_pos.ne', hk1, hk2]
          rw [hterm, ← ENNReal.ofReal_toReal (σ.apply_ne_top i), ← mul_add,
            ← ENNReal.ofReal_add ENNReal.toReal_nonneg (cdf_nonneg σ _),
            add_comm, ← cdf_succ σ k hk]
      exact hcoord (d ⟨k, by omega⟩) d rfl
  exact hind i.1 i.2 d

/-! ### Theorem `lem:stationary` -/

/-- Exact stopping decomposition of `multiQueueStepFrom`: the probability of ending in state `d`
from transitional state `(d₀, i₀)` equals `∑_i P_visit(d₀, i₀ → d + e_i, i) · (1 / i)`. -/
private theorem multiQueueStepFrom_apply_eq_sum_visitProbFrom (n : ℕ) (d₀ : State n) (i₀ : Fin n)
    (d : State n) :
    multiQueueStepFrom n d₀ i₀ d =
      ∑ i : Fin n, visitProbFrom n d₀ i₀ (d + unitVec n i) i * (((i.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  induction d₀, i₀ using state_ball_ind with
  | hlast d₀ i₀ hi₀ =>
    rw [Finset.sum_eq_single i₀]
    · rw [multiQueueStepFrom_eq_map, visitProbFrom_eq_toOuterMeasure,
        transitionTraceFrom_last_eq_map n d₀ i₀ hi₀, unitVec_last n i₀ hi₀, add_zero,
        PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.map_apply]
      by_cases hreach : ∃ k : ℕ, d = d₀ + k • prevUnitVec n i₀
      · obtain ⟨k, hk⟩ := hreach
        by_cases hn1 : n = 1
        · have hp0 : prevUnitVec n i₀ = 0 := prevUnitVec_zero n i₀ (by omega)
          have hpre : ((fun m : ℕ =>
              (List.ofFn fun j : Fin (m + 1) => (d₀ + j.1 • prevUnitVec n i₀, i₀),
                d₀ + m • prevUnitVec n i₀)) ⁻¹' {p | (d, i₀) ∈ p.1}) = Set.univ := by
            ext m
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_ofFn, Prod.mk.injEq,
              and_true, Set.mem_univ, iff_true]
            exact ⟨⟨0, Nat.succ_pos m⟩, by simp [hk, hp0]⟩
          have h1 : (geometricMeasure (lastBallParam n (by omega))).toPMF.toOuterMeasure Set.univ =
              1 := by
            simp [PMF.toOuterMeasure_apply]
          rw [hpre, h1, show i₀.1 + 1 = 1 by omega]
          simp only [Function.comp_apply, hk, hp0, smul_zero, add_zero, ↓reduceIte,
            Nat.cast_one, inv_one, mul_one]
          exact (geometricMeasure (lastBallParam n (by omega))).toPMF.tsum_coe
        · have hi_pos : 0 < i₀.1 := by omega
          have huniq : ∀ m : ℕ, d = d₀ + m • prevUnitVec n i₀ ↔ m = k := by
            intro m
            constructor
            · intro hm
              have := congrFun (hm.symm.trans hk) ⟨i₀.1 - 1, by omega⟩
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                prevUnitVec_apply_self n i₀ hi_pos, mul_one] at this
              omega
            · rintro rfl; exact hk
          have hpre : ((fun m : ℕ =>
              (List.ofFn fun j : Fin (m + 1) => (d₀ + j.1 • prevUnitVec n i₀, i₀),
                d₀ + m • prevUnitVec n i₀)) ⁻¹' {p | (d, i₀) ∈ p.1}) = {m | k ≤ m} := by
            ext m
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_ofFn, Prod.mk.injEq,
              and_true]
            constructor
            · rintro ⟨j, hj⟩
              have := (huniq j.1).mp hj.symm
              omega
            · intro hle
              exact ⟨⟨k, by omega⟩, hk.symm⟩
          trans (geometricMeasure (lastBallParam n (by omega))).toPMF k
          · rw [tsum_eq_single k]
            · simp [Function.comp_apply, hk]
            · intro m hm
              have hne : d ≠ d₀ + m • prevUnitVec n i₀ := fun h => hm ((huniq m).mp h)
              simp only [Function.comp_apply, hne, ↓reduceIte]
          · symm
            rw [hpre, ← PMF.toMeasure_apply_eq_toOuterMeasure, Measure.toPMF_toMeasure,
              Measure.toPMF_apply, geometricMeasure_singleton
                (lastBallParam_ne_zero n (by omega)) k,
              ← ENNReal.ofReal_toReal (measure_ne_top _ _),
              show (geometricMeasure (lastBallParam n (by omega)) {m | k ≤ m}).toReal =
                (1 - (lastBallParam n (by omega) : ℝ)) ^ k from
                  geometricMeasure_real_Ici (lastBallParam_ne_zero n (by omega)) k]
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
            have hinv : (((i₀.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ =
                ENNReal.ofReal (lastBallParam n (by omega) : ℝ) := by
              rw [lastBallParam_coe, hi₀, one_div, ENNReal.ofReal_inv_of_pos hn_pos,
                ENNReal.ofReal_natCast]
            rw [hinv, ← ENNReal.ofReal_mul (pow_nonneg
              (by linarith [(lastBallParam n (by omega)).2.2]) _)]
      · trans (0 : ℝ≥0∞)
        · exact tsum_eq_zero_iff.mpr fun m => by
            have hne : d ≠ d₀ + m • prevUnitVec n i₀ := fun h => hreach ⟨m, h⟩
            simp only [Function.comp_apply, hne, ↓reduceIte]
        · symm
          rw [← PMF.toOuterMeasure_map_apply,
            ← transitionTraceFrom_last_eq_map n d₀ i₀ hi₀, ← visitProbFrom_eq_toOuterMeasure,
            visitProbFrom_last_eq_zero_of_not_add n d₀ i₀ hi₀ d i₀
              (fun ⟨k, hk, _⟩ => hreach ⟨k, hk⟩), zero_mul]
    · intro i _ hne
      have hlt : i.1 < i₀.1 := by omega
      rw [visitProbFrom_eq_zero_of_lt_index n d₀ i₀ (d + unitVec n i) i hlt, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | hzero d₀ i₀ hi₀ hd₀ ih =>
    have hstep : multiQueueStepFrom n d₀ i₀ d = multiQueueStepFrom n d₀ ⟨i₀.1 + 1, hi₀⟩ d := by
      rw [multiQueueStepFrom_eq_map, multiQueueStepFrom_eq_map,
        transitionTraceFrom_zero n d₀ i₀ hi₀ hd₀, PMF.map_comp]
      rfl
    rw [hstep, ih]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [visitProbFrom_step_zero n d₀ i₀ hi₀ hd₀ (d + unitVec n i) i]
    have hne : (d + unitVec n i, i) ≠ (d₀, i₀) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨hd_eq, rfl⟩
      have hpos : 0 < (d + unitVec n i) ⟨i.1, by omega⟩ := by
        change 0 < d ⟨i.1, by omega⟩ + unitVec n i ⟨i.1, by omega⟩
        rw [unitVec_self]
        omega
      rw [hd_eq, hd₀] at hpos
      exact lt_irrefl _ hpos
    simp [hne]
  | hpos d₀ i₀ hi₀ hd₀ ih =>
    have hstep :
        multiQueueStepFrom n d₀ i₀ d =
          (((i₀.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ * (if d = d₀ - unitVec n i₀ then 1 else 0) +
            (((i₀.1 : ℕ) : ℝ≥0∞) / ((i₀.1 + 1 : ℕ) : ℝ≥0∞)) *
              multiQueueStepFrom n (d₀ - unitVec n i₀ + prevUnitVec n i₀) i₀ d := by
      rw [multiQueueStepFrom_eq_map, transitionTraceFrom_pos n d₀ i₀ hi₀ hd₀, PMF.map_bind,
        PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        bernoulli_stopProb_true, bernoulli_stopProb_false]
      simp only [↓reduceIte, Bool.false_eq_true, PMF.pure_map, PMF.pure_apply, PMF.map_comp]
      congr 1
      · by_cases hdeq : d = d₀ - unitVec n i₀ <;> simp [hdeq]
      · rw [multiQueueStepFrom_eq_map]; rfl
    rw [hstep, ih, Finset.mul_sum]
    have hiff : d = d₀ - unitVec n i₀ ↔ d + unitVec n i₀ = d₀ := by
      constructor
      · intro h
        rw [h]
        funext j
        change d₀ j - unitVec n i₀ j + unitVec n i₀ j = d₀ j
        by_cases hj : j.1 = i₀.1
        · have hj_eq : j = ⟨i₀.1, by omega⟩ := Fin.ext hj
          rw [hj_eq, unitVec_self]
          omega
        · rw [unitVec_ne n i₀ j hj]
          omega
      · intro h
        rw [← h]
        funext j
        change d j = d j + unitVec n i₀ j - unitVec n i₀ j
        omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hterm_other :
        ∑ i ∈ Finset.univ.erase i₀,
            visitProbFrom n d₀ i₀ (d + unitVec n i) i * (((i.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ =
          ∑ i ∈ Finset.univ.erase i₀,
            (((i₀.1 : ℕ) : ℝ≥0∞) / ((i₀.1 + 1 : ℕ) : ℝ≥0∞)) *
              (visitProbFrom n (d₀ - unitVec n i₀ + prevUnitVec n i₀) i₀ (d + unitVec n i) i *
                (((i.1 + 1 : ℕ) : ℝ≥0∞))⁻¹) := by
      refine Finset.sum_congr rfl fun i hi_mem => ?_
      have hne : (d + unitVec n i, i) ≠ (d₀, i₀) := fun h =>
        (Finset.mem_erase.mp hi_mem).1 (Prod.mk.inj h).2
      rw [visitProbFrom_step_pos n d₀ i₀ hi₀ hd₀ (d + unitVec n i) i]
      simp only [hne, ↓reduceIte, mul_assoc]
    rw [hterm_other, ← add_assoc]
    congr 1
    rw [visitProbFrom_step_pos n d₀ i₀ hi₀ hd₀ (d + unitVec n i₀) i₀]
    by_cases hdeq : d + unitVec n i₀ = d₀
    · have hd1 : d = d₀ - unitVec n i₀ := hiff.mpr hdeq
      have hzero_next :
          visitProbFrom n (d₀ - unitVec n i₀ + prevUnitVec n i₀) i₀ d₀ i₀ = 0 := by
        by_cases hi0 : i₀.1 = 0
        · rw [prevUnitVec_zero n i₀ hi0, add_zero]
          have hi0_eq : i₀ = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi0_eq, visitProbFrom_ball_zero]
          have hne_st : d₀ - unitVec n ⟨0, by omega⟩ ≠ d₀ := by
            intro h
            have := congrFun h ⟨0, by omega⟩
            change d₀ ⟨0, by omega⟩ - unitVec n ⟨0, by omega⟩ ⟨0, by omega⟩ = d₀ ⟨0, by omega⟩
              at this
            rw [unitVec_self] at this
            have hd0' : 0 < d₀ ⟨0, by omega⟩ := by simpa [hi0] using hd₀
            omega
          simp [hne_st]
        · have hi0_pos : 0 < i₀.1 := Nat.pos_of_ne_zero hi0
          have hprev_gt : d₀ ⟨i₀.1 - 1, by omega⟩ <
              (d₀ - unitVec n i₀ + prevUnitVec n i₀) ⟨i₀.1 - 1, by omega⟩ := by
            change _ < d₀ ⟨i₀.1 - 1, by omega⟩ - unitVec n i₀ ⟨i₀.1 - 1, by omega⟩ +
              prevUnitVec n i₀ ⟨i₀.1 - 1, by omega⟩
            rw [unitVec_ne n i₀ ⟨i₀.1 - 1, by omega⟩ (by dsimp only; omega),
              prevUnitVec_apply_self n i₀ hi0_pos, Nat.sub_zero]
            omega
          have hne_st : d₀ ≠ d₀ - unitVec n i₀ + prevUnitVec n i₀ := fun h => by
            have := congrFun h ⟨i₀.1 - 1, by omega⟩
            omega
          exact visitProbFrom_eq_zero_of_le_prev_ne n _ i₀ hi0_pos d₀ hprev_gt.le hne_st
      rw [hdeq, hzero_next]
      simp [hd1]
    · have hd1 : d ≠ d₀ - unitVec n i₀ := fun h => hdeq (hiff.mp h)
      have hpair : (d + unitVec n i₀, i₀) ≠ (d₀, i₀) := fun h => hdeq (Prod.mk.inj h).1
      simp only [hd1, hpair, ↓reduceIte, mul_zero, zero_add, mul_assoc]

/-- PMF invariance form of Theorem `lem:stationary`: `(stationaryPMF σ hσ).bind (multiQueueStep σ)
= stationaryPMF σ hσ`. -/
theorem stationaryPMF_bind_multiQueueStep {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    (stationaryPMF σ hσ).bind (multiQueueStep σ) = stationaryPMF σ hσ := by
  ext d
  rw [PMF.bind_apply]
  have hstep : ∀ d₀ : State n,
      multiQueueStep σ d₀ d =
        ∑ i : Fin n,
          (∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ (d + unitVec n i) i) *
            (((i.1 + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    intro d₀
    rw [multiQueueStep_eq_bind, PMF.bind_apply, tsum_fintype]
    simp_rw [multiQueueStepFrom_apply_eq_sum_visitProbFrom, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i₀ _ => (mul_assoc _ _ _).symm
  simp_rw [hstep, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have hterm : ∀ i : Fin n,
      (∑' d₀ : State n,
          stationaryPMF σ hσ d₀ *
            ((∑ i₀ : Fin n, σ i₀ * visitProbFrom n d₀ i₀ (d + unitVec n i) i) *
              (((i.1 + 1 : ℕ) : ℝ≥0∞))⁻¹)) =
        stationaryPMF σ hσ d * (n : ℝ≥0∞)⁻¹ := by
    intro i
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_right, ← transitionalProb_eq_tsum, lem_geom_probability,
      stationaryPMF_add_unitVec, mul_assoc, mul_assoc]
    congr 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_pmf_fin σ)
    have hci_pos : 0 < cdf σ i := hσ.cdf_pos i
    have hi_pos : (0 : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by positivity
    rw [← ENNReal.ofReal_natCast (i.1 + 1), ← ENNReal.ofReal_inv_of_pos hi_pos,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn_pos,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hn_pos.ne', hci_pos.ne', hi_pos.ne']
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (pos_of_pmf_fin σ).ne')
      (ENNReal.natCast_ne_top n), mul_one]

/-- **Theorem (`lem:stationary`, `main.tex`, lines 335–343)**:
For any `n ∈ ℕ` and choice distribution `σ` on `[n]` satisfying `(☆)`, the product geometric
distribution `π = ∏_{i=1}^{n-1} Geom(1 - i / (n · σ_{≤ i}))` is a stationary distribution of the
`σ`-MultiQueue Markov kernel `P`. -/
theorem thm_stationary {n : ℕ} (σ : PMF (Fin n)) (hσ : SatisfiesStar σ) :
    (multiQueueKernel σ).Invariant (stationaryMeasure σ hσ) := by
  change multiQueueKernel σ ∘ₘ stationaryMeasure σ hσ = stationaryMeasure σ hσ
  rw [← stationaryPMF_toMeasure σ hσ, multiQueueKernel_eq_ofPMF, ← PMF.toMeasure_bind,
    stationaryPMF_bind_multiQueueStep σ hσ]

end Papers.arxiv_2410_08714

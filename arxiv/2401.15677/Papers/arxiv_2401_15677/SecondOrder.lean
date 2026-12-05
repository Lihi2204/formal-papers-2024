module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Suruga, "A probabilistic analysis on
   general probabilistic scheduling problems", arXiv:2401.15677 (v1),
   https://arxiv.org/abs/2401.15677, DOI: https://doi.org/10.1109/ISIT57864.2024.10619582.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15677.BasicBounds
public import Papers.arxiv_2401_15677.Defs
public import Papers.arxiv_2401_15677.GaussianQuantile

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Second-Order Asymptotics for Probabilistic Scheduling Problems

This module formalizes the finite-sample error-constrained scheduling optimization problem and its
second-order Gaussian asymptotic expansion for i.i.d. $m$-machine probabilistic scheduling problems
$\mathcal{S}_m = (\mathcal{J}, T, \mathcal{V}, \mathcal{P})$ under standard Lean axioms.
Specifically, it defines optimal schedules under a discard-probability constraint
$\Pr(S_n) \le \varepsilon$, the minimum error-constrained cost, and the upper spectral quantile
rate $R_n^+(\varepsilon)$; establishes the two-sided worst-case cost sandwich in terms of
$R_n^+(\varepsilon)$ and the upper-tail quantile of total processing time; proves the uniform
$O(1)$ second-order Gaussian expansion around $\frac{n}{v_{\mathrm{sum}}}\mathbf{E}[T(J)] -
\frac{\sqrt{V(\mathcal{S}_m) n}}{v_{\mathrm{sum}}}\Phi^{-1}(\varepsilon)$ for i.i.d. job arrivals;
and constructs explicit finite-sample and asymptotic witnesses clarifying two statement and proof
discrepancies in the source preprint.

## Main declarations

- **Error-constrained optimal scheduling & quantile rate**:
  `ProbSchedulingProblem.IsOptimalErrorSchedule`,
  `ProbSchedulingProblem.isOptimalErrorSchedule_def`,
  `ProbSchedulingProblem.isOptimalErrorSchedule_iff`, `ProbSchedulingProblem.optCostUnderError`,
  `ProbSchedulingProblem.optCostUnderError_def`, `ProbSchedulingProblem.upperSpecQuantileRate`,
  `ProbSchedulingProblem.upperSpecQuantileRate_def`,
  `ProbSchedulingProblem.exists_isOptimalErrorSchedule`,
  `ProbSchedulingProblem.IsOptimalErrorSchedule.cost_eq_optCostUnderError`, and
  `ProbSchedulingProblem.upperSpecQuantileRate_eq_div`.
- **Two-sided worst-case cost sandwich**:
  `ProbSchedulingProblem.upperTailQuantile_div_vSum_le_optCostUnderError`,
  `ProbSchedulingProblem.optCostUnderError_le_upperTailQuantile_div_vSum_add`, and
  `ProbSchedulingProblem.mul_upperSpecQuantileRate_bounds`.
- **Second-order Gaussian asymptotics for i.i.d. problems**:
  `ProbSchedulingProblem.second_order_optCostUnderError_of_iid`,
  `ProbSchedulingProblem.second_order_isOptimalErrorSchedule_of_iid`,
  `ProbSchedulingProblem.second_order_optCostUnderError_ofIID`,
  and `ProbSchedulingProblem.second_order_isOptimalErrorSchedule_ofIID`.
- **Formalization-note witnesses**:
  `Papers.«arxiv-2401.15677».erratum_threshold_set_not_optimal` and
  `Papers.«arxiv-2401.15677».erratum_theta_remainder_vanishes_even`.

## Source correspondence

Corresponds to `arXiv:2401.15677v1` Section 6 (`Second-order_asymptotics.tex`):
- Optimal schedule $(\phi_n^{\mathrm{opt}}, S_n^{\mathrm{opt}})$ under
  $\Pr(S_n) \le \varepsilon$ and threshold rate $R_n^+(\varepsilon)$
  (`Second-order_asymptotics.tex`, lines 15–16, 25):
  `ProbSchedulingProblem.IsOptimalErrorSchedule`, `ProbSchedulingProblem.optCostUnderError`, and
  `ProbSchedulingProblem.upperSpecQuantileRate`.
- Two-sided cost inequalities (`Second-order_asymptotics.tex`, Eq. (17) and Eq. (18)):
  `ProbSchedulingProblem.upperTailQuantile_div_vSum_le_optCostUnderError`,
  `ProbSchedulingProblem.optCostUnderError_le_upperTailQuantile_div_vSum_add`, and
  `ProbSchedulingProblem.mul_upperSpecQuantileRate_bounds`.
- Theorem 2 (`Second-order_asymptotics.tex`, line 13):
  `ProbSchedulingProblem.second_order_optCostUnderError_of_iid` and
  `ProbSchedulingProblem.second_order_isOptimalErrorSchedule_of_iid`.

## Formalization notes

Two technical points in `arXiv:2401.15677v1` Section 6 (`Second-order_asymptotics.tex`) are
documented and witnessed in Lean:
1. **Non-optimality of the total-work threshold discard set at finite $n$**
   (`Second-order_asymptotics.tex`, lines 24–26): the proof states that
   $S_n^* = \{j^n \mid \frac{1}{n v_{\mathrm{sum}}} T_n(j^n) > R_n^+(\varepsilon)\}$ together with
   $\phi_n^{\mathrm{opt}}$ achieves the minimum worst-case cost among all schedules with
   $\Pr(S_n) \le \varepsilon$. While $S_n^*$ achieves the upper bound
   $n R_n^+(\varepsilon) + T_{\max} / v_{\min}$, optimal makespan is not monotone in total
   processing time, so $S_n^*$ need not minimize cost. On two unit-speed machines with processing
   times `(0, 4, 5)`, marginal weights `(1/100, 1/2, 49/100)`, and $n = 4$,
   `erratum_threshold_set_not_optimal` proves $\mathrm{optCostUnderError}_4(\varepsilon) \le 9 < 10
   \le \mathrm{COST}(\phi_4^{\mathrm{opt}}, S_4^*)$.
2. **Asymptotic remainder order $+\Theta(1)$ vs. $+O(1)$**
   (`Second-order_asymptotics.tex`, line 18 and lines 90–101): the second-order expansion is stated
   with a $+\Theta(1)$ remainder rather than $+O(1)$. Because job processing times take discrete
   values and $\Phi^{-1}(1/2) = 0$, the remainder can vanish identically along infinite subsequences
   even when $V(\mathcal{S}_m) > 0$. On a single unit-speed machine with uniform processing times
   in `{0, 1}` ($V(\mathcal{S}_m) = 1/4 > 0$) and $\varepsilon = 1/2$,
   `erratum_theta_remainder_vanishes_even` proves that the remainder vanishes identically for
   every even $n = 2k$ ($k \ge 1$).
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

@[expose] public section

namespace Papers.arxiv_2401_15677

private lemma empty_ne_univ_fin_fun {J : Type*} [Nonempty J] (n : ℕ) :
    (∅ : Set (Fin n → J)) ≠ Set.univ := by
  intro hemp
  have hmem : (fun _ : Fin n ↦ Classical.arbitrary J) ∈ (Set.univ : Set (Fin n → J)) :=
    Set.mem_univ _
  rw [← hemp] at hmem
  exact hmem

private lemma measureReal_coe_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  have heq : (s : Set α) = ⋃ x ∈ s, ({x} : Set α) := by
    ext x
    simp
  have hdisj : (s : Set α).PairwiseDisjoint (fun x : α ↦ ({x} : Set α)) :=
    fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
  rw [heq, measureReal_def, measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_singleton x),
    ENNReal.toReal_sum (fun x _ ↦ measure_ne_top μ {x})]
  rfl

private lemma measureReal_pi_singleton {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i) :
    (Measure.pi μ).real ({f} : Set (∀ i, α i)) = ∏ i : ι, (μ i).real {f i} := by
  rw [← Set.univ_pi_singleton, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

namespace ProbSchedulingProblem

section ErrorConstrained

variable {J M : Type*} [Fintype J] [Nonempty J] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype M] [Nonempty M]

/-! ### 1. Optimal Scheduling Under Error Constraint and Quantile Rate -/

/-- A schedule `(φ, discard)` is **optimal under error constraint `ε`** for `n` jobs if `discard`
is a proper subset of `Fin n → J`, has probability `(S.dist n).real discard ≤ ε`, and achieves
worst-case cost `S.cost φ discard` no greater than any other schedule `(ψ, discard')` satisfying
`discard' ≠ Set.univ` and `(S.dist n).real discard' ≤ ε`. -/
def IsOptimalErrorSchedule (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ)
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) : Prop :=
  discard ≠ Set.univ ∧ (S.dist n).real discard ≤ ε ∧
    ∀ (ψ : (Fin n → J) → (Fin n → M)) (discard' : Set (Fin n → J)),
      discard' ≠ Set.univ → (S.dist n).real discard' ≤ ε → S.cost φ discard ≤ S.cost ψ discard'

lemma isOptimalErrorSchedule_def (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ)
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) :
    S.IsOptimalErrorSchedule n ε φ discard =
      (discard ≠ Set.univ ∧ (S.dist n).real discard ≤ ε ∧
        ∀ (ψ : (Fin n → J) → (Fin n → M)) (discard' : Set (Fin n → J)),
          discard' ≠ Set.univ → (S.dist n).real discard' ≤ ε →
            S.cost φ discard ≤ S.cost ψ discard') :=
  rfl

@[simp, grind =] lemma isOptimalErrorSchedule_iff (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ)
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)) :
    S.IsOptimalErrorSchedule n ε φ discard ↔
      discard ≠ Set.univ ∧ (S.dist n).real discard ≤ ε ∧
        ∀ (ψ : (Fin n → J) → (Fin n → M)) (discard' : Set (Fin n → J)),
          discard' ≠ Set.univ → (S.dist n).real discard' ≤ ε →
            S.cost φ discard ≤ S.cost ψ discard' :=
  Iff.rfl

/-- Minimum worst-case cost achievable over all `n`-job schedules `(φ, discard)` with
`discard ≠ Set.univ` and `(S.dist n).real discard ≤ ε`. -/
noncomputable def optCostUnderError (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ) : ℝ :=
  sInf {c : ℝ | ∃ (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)),
    discard ≠ Set.univ ∧ (S.dist n).real discard ≤ ε ∧ c = S.cost φ discard}

lemma optCostUnderError_def (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ) :
    S.optCostUnderError n ε =
      sInf {c : ℝ | ∃ (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)),
        discard ≠ Set.univ ∧ (S.dist n).real discard ≤ ε ∧ c = S.cost φ discard} :=
  rfl

/-- Finite-sample upper spectral quantile rate $R_n^+(\varepsilon) = \inf \{ \alpha \ge 0 \mid
P_{\mathcal{J}^n}\{j^n \mid T_n(j^n)/(n v_{\mathrm{sum}}) > \alpha\} \le \varepsilon \}$. -/
noncomputable def upperSpecQuantileRate (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js} ≤ ε}

lemma upperSpecQuantileRate_def (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ) :
    S.upperSpecQuantileRate n ε =
      sInf {α : ℝ | 0 ≤ α ∧
        (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js} ≤ ε} :=
  rfl

/-- The defining set of `S.optCostUnderError n ε` is bounded below by `0`. -/
theorem bddBelow_optCostUnderError_set (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ) :
    BddBelow {c : ℝ | ∃ (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)),
      discard ≠ Set.univ ∧ (S.dist n).real discard ≤ ε ∧ c = S.cost φ discard} := by
  refine ⟨0, ?_⟩
  rintro c ⟨φ, discard, _, _, rfl⟩
  exact S.cost_nonneg φ discard

/-- Minimum error-constrained cost `S.optCostUnderError n ε` is always nonnegative. -/
theorem optCostUnderError_nonneg (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ) :
    0 ≤ S.optCostUnderError n ε := by
  rw [S.optCostUnderError_def]
  refine Real.sInf_nonneg ?_
  rintro c ⟨φ, discard, _, _, rfl⟩
  exact S.cost_nonneg φ discard

/-- Any admissible schedule `(φ, discard)` with `discard ≠ Set.univ` and
`(S.dist n).real discard ≤ ε` bounds `S.optCostUnderError n ε` from above. -/
theorem optCostUnderError_le_cost (S : ProbSchedulingProblem J M) (n : ℕ) (ε : ℝ)
    (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J))
    (hne : discard ≠ Set.univ) (hprob : (S.dist n).real discard ≤ ε) :
    S.optCostUnderError n ε ≤ S.cost φ discard :=
  csInf_le (S.bddBelow_optCostUnderError_set n ε) ⟨φ, discard, hne, hprob, rfl⟩

/-- For every `n : ℕ` and `ε ≥ 0`, there exists an optimal error-constrained schedule
`(φ, discard)` minimizing `S.cost` subject to `discard ≠ Set.univ` and
`(S.dist n).real discard ≤ ε`. -/
theorem exists_isOptimalErrorSchedule (S : ProbSchedulingProblem J M) (n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ∃ (φ : (Fin n → J) → (Fin n → M)) (discard : Set (Fin n → J)),
      S.IsOptimalErrorSchedule n ε φ discard := by
  let Admissible :=
    {p : ((Fin n → J) → (Fin n → M)) × Set (Fin n → J) //
      p.2 ≠ Set.univ ∧ (S.dist n).real p.2 ≤ ε}
  have : Nonempty Admissible :=
    ⟨⟨(S.optScheduler n, ∅), empty_ne_univ_fin_fun n, by simpa using hε⟩⟩
  obtain ⟨⟨⟨φ, discard⟩, hne, hprob⟩, hmin⟩ :=
    Finite.exists_min (fun p : Admissible ↦ S.cost p.1.1 p.1.2)
  refine ⟨φ, discard, hne, hprob, fun ψ discard' hne' hprob' ↦ ?_⟩
  exact hmin ⟨(ψ, discard'), hne', hprob'⟩

/-- Any optimal error-constrained schedule attains the exact minimum cost
`S.optCostUnderError n ε`. -/
theorem IsOptimalErrorSchedule.cost_eq_optCostUnderError
    {S : ProbSchedulingProblem J M} {n : ℕ} {ε : ℝ}
    {φ : (Fin n → J) → (Fin n → M)} {discard : Set (Fin n → J)}
    (hopt : S.IsOptimalErrorSchedule n ε φ discard) :
    S.cost φ discard = S.optCostUnderError n ε := by
  rw [S.optCostUnderError_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨S.cost φ discard, φ, discard, hopt.1, hopt.2.1, rfl⟩ ?_
    rintro c ⟨ψ, discard', hne', hprob', rfl⟩
    exact hopt.2.2 ψ discard' hne' hprob'
  · exact csInf_le (S.bddBelow_optCostUnderError_set n ε)
      ⟨φ, discard, hopt.1, hopt.2.1, rfl⟩

private lemma nonempty_upperTailQuantile_totalProcTime_set (S : ProbSchedulingProblem J M)
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    {t : ℝ | 0 ≤ t ∧
      (S.dist n).real {js : Fin n → J | t < (S.totalProcTime js : ℝ)} ≤ ε}.Nonempty := by
  refine ⟨(n : ℝ) * (S.tMax : ℝ), by positivity, ?_⟩
  have hemp : {js : Fin n → J | (n : ℝ) * (S.tMax : ℝ) < (S.totalProcTime js : ℝ)} = ∅ := by
    ext js
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact_mod_cast S.totalProcTime_le_mul_tMax js
  rw [hemp, measureReal_empty]
  exact hε

/-- Rescaling identity between `S.upperSpecQuantileRate n ε` and the upper-tail quantile of
total processing time: `(n : ℝ) * S.vSum * S.upperSpecQuantileRate n ε =
upperTailQuantile (S.dist n) (fun js ↦ (S.totalProcTime js : ℝ)) ε`. -/
theorem upperSpecQuantileRate_eq_div (S : ProbSchedulingProblem J M) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) * S.vSum * S.upperSpecQuantileRate n ε =
      upperTailQuantile (S.dist n) (fun js ↦ (S.totalProcTime js : ℝ)) ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 < (n : ℝ) * S.vSum := mul_pos hn_pos S.vSum_pos
  have hset :
      {α : ℝ | 0 ≤ α ∧ (S.dist n).real {js : Fin n → J | α < S.normTotalProcTime js} ≤ ε} =
        {α : ℝ | 0 ≤ α ∧
          (S.dist n).real {js : Fin n → J | ((n : ℝ) * S.vSum) * α <
            (S.totalProcTime js : ℝ)} ≤ ε} := by
    ext α
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    have hinner :
        {js : Fin n → J | α < S.normTotalProcTime js} =
          {js : Fin n → J | ((n : ℝ) * S.vSum) * α < (S.totalProcTime js : ℝ)} := by
      ext js
      simp only [Set.mem_ofPred_eq, S.normTotalProcTime_def, lt_div_iff₀' hc]
    rw [hinner]
  rw [S.upperSpecQuantileRate_def, hset,
    upperTailQuantile_pos_homog hc (S.nonempty_upperTailQuantile_totalProcTime_set n hε.le),
    mul_inv_cancel_left₀ hc.ne']

/-! ### 2. Two-Sided Cost Sandwich -/

/-- Total-work lower bound on optimal error-constrained cost: for any `n : ℕ` and `ε ≥ 0`,
`upperTailQuantile (S.dist n) (fun js ↦ (S.totalProcTime js : ℝ)) ε / S.vSum ≤
S.optCostUnderError n ε`. -/
theorem upperTailQuantile_div_vSum_le_optCostUnderError (S : ProbSchedulingProblem J M)
    (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (upperTailQuantile (S.dist n) (fun js ↦ (S.totalProcTime js : ℝ)) ε) / S.vSum ≤
      S.optCostUnderError n ε := by
  rw [div_le_iff₀ S.vSum_pos]
  obtain ⟨φ₀, discard₀, hopt⟩ := S.exists_isOptimalErrorSchedule n hε0
  rw [← hopt.cost_eq_optCostUnderError]
  refine upperTailQuantile_le_of_prob_le
    (mul_nonneg (S.cost_nonneg φ₀ discard₀) S.vSum_pos.le) ?_
  have hsub :
      {js : Fin n → J | S.cost φ₀ discard₀ * S.vSum < (S.totalProcTime js : ℝ)} ⊆ discard₀ := by
    intro js hjs
    have hgt : S.cost φ₀ discard₀ * S.vSum < (S.totalProcTime js : ℝ) := hjs
    by_contra hnot
    have hwork : (S.totalProcTime js : ℝ) / S.vSum ≤ S.span φ₀ js :=
      S.totalProcTime_div_vSum_le_span φ₀ js
    have hspan : S.span φ₀ js ≤ S.cost φ₀ discard₀ := S.span_le_cost φ₀ hnot
    have hdiv : S.cost φ₀ discard₀ < (S.totalProcTime js : ℝ) / S.vSum :=
      (lt_div_iff₀ S.vSum_pos).mpr hgt
    linarith
  exact (measureReal_mono hsub).trans hopt.2.1

/-- Single-job exchange upper bound on optimal error-constrained cost via the total-work
threshold set: for any `n : ℕ` and `ε ∈ [0, 1)`, `S.optCostUnderError n ε ≤
upperTailQuantile (S.dist n) (fun js ↦ (S.totalProcTime js : ℝ)) ε / S.vSum +
(S.tMax : ℝ) / S.vMin`. -/
theorem optCostUnderError_le_upperTailQuantile_div_vSum_add (S : ProbSchedulingProblem J M)
    (n : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    S.optCostUnderError n ε ≤
      (upperTailQuantile (S.dist n) (fun js ↦ (S.totalProcTime js : ℝ)) ε) / S.vSum +
        (S.tMax : ℝ) / S.vMin := by
  classical
  let Z : (Fin n → J) → ℝ := fun js ↦ (S.totalProcTime js : ℝ)
  let q : ℝ := upperTailQuantile (S.dist n) Z ε
  let S_star : Set (Fin n → J) := {js : Fin n → J | q < Z js}
  let vals : Finset ℝ := (Finset.univ.image Z).filter (fun x ↦ q < x)
  have hprob_star : (S.dist n).real S_star ≤ ε := by
    rcases vals.eq_empty_or_nonempty with hemp | hne_vals
    · have hS_emp : S_star = ∅ := by
        ext js
        simp only [S_star, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        by_contra! hlt
        have hmem : Z js ∈ vals :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨js, Finset.mem_univ js, rfl⟩, hlt⟩
        rw [hemp] at hmem
        simp at hmem
      rw [hS_emp, measureReal_empty]
      exact hε0
    · let m : ℝ := vals.min' hne_vals
      have hm_mem : m ∈ vals := Finset.min'_mem vals hne_vals
      have hqm : upperTailQuantile (S.dist n) Z ε < m := (Finset.mem_filter.mp hm_mem).2
      rw [upperTailQuantile_def] at hqm
      obtain ⟨t, ⟨_, htp⟩, htm⟩ :=
        exists_lt_of_csInf_lt (S.nonempty_upperTailQuantile_totalProcTime_set n hε0) hqm
      have hsub : S_star ⊆ {js : Fin n → J | t < Z js} := by
        intro js hjs
        have hjs_gt : q < Z js := hjs
        have hmem : Z js ∈ vals :=
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨js, Finset.mem_univ js, rfl⟩, hjs_gt⟩
        exact htm.trans_le (Finset.min'_le vals (Z js) hmem)
      exact (measureReal_mono hsub).trans htp
  have hne_univ : S_star ≠ Set.univ := by
    intro huniv
    rw [huniv, probReal_univ] at hprob_star
    linarith
  have hcompl_ne : S_starᶜ.Nonempty := Set.nonempty_compl.mpr hne_univ
  refine (S.optCostUnderError_le_cost n ε (S.optScheduler n) S_star hne_univ hprob_star).trans ?_
  refine (S.cost_le_iff (S.optScheduler n) hcompl_ne _).mpr fun js hjs ↦ ?_
  have hnot_lt : ¬ (q < Z js) := hjs
  have hle_q : Z js ≤ q := not_lt.mp hnot_lt
  calc
    S.span (S.optScheduler n) js
      ≤ Z js / S.vSum + (S.tMax : ℝ) / S.vMin :=
        S.span_optScheduler_le_totalProcTime_div_vSum_add n js
    _ ≤ q / S.vSum + (S.tMax : ℝ) / S.vMin :=
        add_le_add_left (div_le_div_of_nonneg_right hle_q S.vSum_pos.le) _

/-- Two-sided cost sandwich in terms of the finite-sample upper spectral quantile rate
`S.upperSpecQuantileRate n ε`: for `1 ≤ n` and `ε ∈ (0, 1)`,
`(n : ℝ) * S.upperSpecQuantileRate n ε ≤ S.optCostUnderError n ε ≤
(n : ℝ) * S.upperSpecQuantileRate n ε + (S.tMax : ℝ) / S.vMin`. -/
theorem mul_upperSpecQuantileRate_bounds (S : ProbSchedulingProblem J M)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (n : ℝ) * S.upperSpecQuantileRate n ε ≤ S.optCostUnderError n ε ∧
      S.optCostUnderError n ε ≤ (n : ℝ) * S.upperSpecQuantileRate n ε + (S.tMax : ℝ) / S.vMin := by
  have hdiv :
      (upperTailQuantile (S.dist n) (fun js ↦ (S.totalProcTime js : ℝ)) ε) / S.vSum =
        (n : ℝ) * S.upperSpecQuantileRate n ε := by
    rw [← S.upperSpecQuantileRate_eq_div hn hε0, mul_right_comm,
      mul_div_cancel_right₀ _ S.vSum_pos.ne']
  refine ⟨?_, ?_⟩
  · rw [← hdiv]
    exact S.upperTailQuantile_div_vSum_le_optCostUnderError n hε0.le
  · rw [← hdiv]
    exact S.optCostUnderError_le_upperTailQuantile_div_vSum_add n hε0.le hε1

/-! ### 3. Second-Order Gaussian Asymptotics for i.i.d. Problems -/

private lemma upperTailQuantile_totalProcTime_pi_eq_infinitePi
    (S : ProbSchedulingProblem J M) (μ : Measure J) [IsProbabilityMeasure μ]
    (n : ℕ) (ε : ℝ) :
    upperTailQuantile (Measure.pi (fun _ : Fin n ↦ μ))
      (fun js : Fin n → J ↦ (S.totalProcTime js : ℝ)) ε =
      upperTailQuantile (Measure.infinitePi (fun _ : ℕ ↦ μ))
        (fun ω : ℕ → J ↦ ∑ j ∈ Finset.range n, (S.procTime (ω j) : ℝ)) ε := by
  let P : Measure (ℕ → J) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let proj : (ℕ → J) → (Fin n → J) := fun ω k ↦ ω k.1
  have hmeas_proj : Measurable proj :=
    Measurable.of_eval fun k : Fin n ↦ measurable_pi_apply k.1
  have hmap : P.map proj = Measure.pi (fun _ : Fin n ↦ μ) := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  rw [upperTailQuantile_def, upperTailQuantile_def]
  congr 1
  ext t
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  have hmeas_set : MeasurableSet {js : Fin n → J | t < (S.totalProcTime js : ℝ)} :=
    measurableSet_lt measurable_const (measurable_of_finite _)
  have hpre :
      proj ⁻¹' {js : Fin n → J | t < (S.totalProcTime js : ℝ)} =
        {ω : ℕ → J | t < ∑ j ∈ Finset.range n, (S.procTime (ω j) : ℝ)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S.totalProcTime_def, Nat.cast_sum, proj]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (S.procTime (ω j) : ℝ))]
  rw [← hmap, measureReal_def, Measure.map_apply hmeas_proj hmeas_set, hpre, ← measureReal_def]

/-- Second-order Gaussian asymptotic expansion for minimum error-constrained cost in i.i.d.
probabilistic scheduling problems: for any `ε ∈ (0, 1)`, there exists a constant `C ≥ 0`
independent of `n` such that for all `n ≥ 1`, `S.optCostUnderError n ε` lies within `C` of
`(n / S.vSum) * E[T(J)] - (√(Var(T(J)) * n) / S.vSum) * Φ⁻¹(ε)`. -/
theorem second_order_optCostUnderError_of_iid (S : ProbSchedulingProblem J M)
    (μ : Measure J) [IsProbabilityMeasure μ]
    (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |S.optCostUnderError n ε -
        (((n : ℝ) / S.vSum) * (∫ j : J, (S.procTime j : ℝ) ∂μ) -
          (√(Var[(fun j : J ↦ (S.procTime j : ℝ)); μ] * (n : ℝ)) / S.vSum) *
            ProbabilityTheory.stdNormalQuantile ε)| ≤ C := by
  let P : Measure (ℕ → J) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let g : J → ℝ := fun j ↦ (S.procTime j : ℝ)
  let Y : ℕ → (ℕ → J) → ℝ := fun k ω ↦ g (ω k)
  have hmeas_g : Measurable g := measurable_of_finite g
  have hind : ProbabilityTheory.iIndepFun Y P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ : ℕ ↦ g)
      (fun _ ↦ hmeas_g)
  have hmeas : ∀ k : ℕ, Measurable (Y k) := fun k ↦ hmeas_g.comp (measurable_pi_apply k)
  have hid_g : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (Y k) g P μ := fun k ↦
    { aemeasurable_fst := (hmeas k).aemeasurable
      aemeasurable_snd := hmeas_g.aemeasurable
      map_eq := by
        change P.map (g ∘ Function.eval k) = μ.map g
        rw [← Measure.map_map hmeas_g (measurable_pi_apply k),
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) k).map_eq] }
  have hident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (Y k) (Y 0) P P :=
    fun k ↦ (hid_g k).trans (hid_g 0).symm
  have hnonneg : ∀ k ω, 0 ≤ Y k ω := fun _ _ ↦ Nat.cast_nonneg _
  have hint3 : Integrable (fun ω ↦ |Y 0 ω| ^ 3) P :=
    ((hid_g 0).symm.comp (continuous_abs.measurable.pow_const 3)).integrable_snd
      Integrable.of_finite
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    exists_abs_upperTailQuantile_sum_sub_le hind hident hmeas hnonneg hint3 hε0 hε1
  have hmean : P[Y 0] = ∫ j : J, (S.procTime j : ℝ) ∂μ := (hid_g 0).integral_eq
  have hvar : Var[Y 0; P] = Var[(fun j : J ↦ (S.procTime j : ℝ)); μ] := (hid_g 0).variance_eq
  let μ_T : ℝ := ∫ j : J, (S.procTime j : ℝ) ∂μ
  let V_T : ℝ := Var[(fun j : J ↦ (S.procTime j : ℝ)); μ]
  let q_norm : ℝ := ProbabilityTheory.stdNormalQuantile ε
  refine ⟨(S.tMax : ℝ) / S.vMin + C₀ / S.vSum,
    add_nonneg (div_nonneg (Nat.cast_nonneg _) S.vMin_pos.le)
      (div_nonneg hC₀_nn S.vSum_pos.le), fun n hn ↦ ?_⟩
  let qn : ℝ := upperTailQuantile (S.dist n) (fun js ↦ (S.totalProcTime js : ℝ)) ε
  have hqn_eq : qn = upperTailQuantile P (fun ω ↦ ∑ j ∈ Finset.range n, Y j ω) ε := by
    dsimp only [qn, P, Y, g]
    rw [hdist n, S.upperTailQuantile_totalProcTime_pi_eq_infinitePi μ n ε]
  have hbe_n : |qn - ((n : ℝ) * μ_T - √(V_T * (n : ℝ)) * q_norm)| ≤ C₀ := by
    have h := hC₀ n hn
    rwa [← hqn_eq, hmean, hvar] at h
  have hbe_div :
      |qn / S.vSum - (((n : ℝ) / S.vSum) * μ_T - (√(V_T * (n : ℝ)) / S.vSum) * q_norm)| ≤
        C₀ / S.vSum := by
    have hrew :
        qn / S.vSum - (((n : ℝ) / S.vSum) * μ_T - (√(V_T * (n : ℝ)) / S.vSum) * q_norm) =
          (qn - ((n : ℝ) * μ_T - √(V_T * (n : ℝ)) * q_norm)) / S.vSum := by
      ring
    rw [hrew, abs_div, abs_of_pos S.vSum_pos]
    exact div_le_div_of_nonneg_right hbe_n S.vSum_pos.le
  have hlb := S.upperTailQuantile_div_vSum_le_optCostUnderError n hε0.le
  have hub := S.optCostUnderError_le_upperTailQuantile_div_vSum_add n hε0.le hε1
  have hcost_diff : |S.optCostUnderError n ε - qn / S.vSum| ≤ (S.tMax : ℝ) / S.vMin := by
    change |S.optCostUnderError n ε -
      (upperTailQuantile (S.dist n) (fun js ↦ (S.totalProcTime js : ℝ)) ε) / S.vSum| ≤ _
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [div_nonneg (Nat.cast_nonneg S.tMax) S.vMin_pos.le]
    · linarith
  calc
    |S.optCostUnderError n ε -
        (((n : ℝ) / S.vSum) * μ_T - (√(V_T * (n : ℝ)) / S.vSum) * q_norm)|
      ≤ |S.optCostUnderError n ε - qn / S.vSum| +
          |qn / S.vSum - (((n : ℝ) / S.vSum) * μ_T - (√(V_T * (n : ℝ)) / S.vSum) * q_norm)| :=
        abs_sub_le _ _ _
    _ ≤ (S.tMax : ℝ) / S.vMin + C₀ / S.vSum := add_le_add hcost_diff hbe_div

/-- Second-order Gaussian asymptotic expansion for any sequence of optimal error-constrained
schedules `(φ_opt n, S_opt n)` in an i.i.d. probabilistic scheduling problem. -/
theorem second_order_isOptimalErrorSchedule_of_iid (S : ProbSchedulingProblem J M)
    (μ : Measure J) [IsProbabilityMeasure μ]
    (hdist : ∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (φ_opt : (n : ℕ) → (Fin n → J) → (Fin n → M))
    (S_opt : (n : ℕ) → Set (Fin n → J))
    (hopt : ∀ n : ℕ, 1 ≤ n → S.IsOptimalErrorSchedule n ε (φ_opt n) (S_opt n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |S.cost (φ_opt n) (S_opt n) -
        (((n : ℝ) / S.vSum) * (∫ j : J, (S.procTime j : ℝ) ∂μ) -
          (√(Var[(fun j : J ↦ (S.procTime j : ℝ)); μ] * (n : ℝ)) / S.vSum) *
            ProbabilityTheory.stdNormalQuantile ε)| ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := S.second_order_optCostUnderError_of_iid μ hdist hε0 hε1
  refine ⟨C, hC_nn, fun n hn ↦ ?_⟩
  rw [(hopt n hn).cost_eq_optCostUnderError]
  exact hC n hn

/-- Specialization of `second_order_optCostUnderError_of_iid` to `ProbSchedulingProblem.ofIID`. -/
theorem second_order_optCostUnderError_ofIID (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |(ProbSchedulingProblem.ofIID procTime speed speed_pos μ).optCostUnderError n ε -
        (((n : ℝ) / (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).vSum) *
            (∫ j : J, (procTime j : ℝ) ∂μ) -
          (√(Var[(fun j : J ↦ (procTime j : ℝ)); μ] * (n : ℝ)) /
            (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).vSum) *
            ProbabilityTheory.stdNormalQuantile ε)| ≤ C := by
  have h :=
    (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).second_order_optCostUnderError_of_iid
      μ (ProbSchedulingProblem.ofIID_dist procTime speed speed_pos μ) hε0 hε1
  simpa only [ProbSchedulingProblem.ofIID_procTime] using h

/-- Specialization of `second_order_isOptimalErrorSchedule_of_iid` to
`ProbSchedulingProblem.ofIID`. -/
theorem second_order_isOptimalErrorSchedule_ofIID (procTime : J → ℕ) (speed : M → ℝ)
    (speed_pos : ∀ i : M, 0 < speed i) (μ : Measure J) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (φ_opt : (n : ℕ) → (Fin n → J) → (Fin n → M))
    (S_opt : (n : ℕ) → Set (Fin n → J))
    (hopt : ∀ n : ℕ, 1 ≤ n →
      (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).IsOptimalErrorSchedule
        n ε (φ_opt n) (S_opt n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |(ProbSchedulingProblem.ofIID procTime speed speed_pos μ).cost (φ_opt n) (S_opt n) -
        (((n : ℝ) / (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).vSum) *
            (∫ j : J, (procTime j : ℝ) ∂μ) -
          (√(Var[(fun j : J ↦ (procTime j : ℝ)); μ] * (n : ℝ)) /
            (ProbSchedulingProblem.ofIID procTime speed speed_pos μ).vSum) *
            ProbabilityTheory.stdNormalQuantile ε)| ≤ C := by
  let S := ProbSchedulingProblem.ofIID procTime speed speed_pos μ
  have h := S.second_order_isOptimalErrorSchedule_of_iid
    μ (ProbSchedulingProblem.ofIID_dist procTime speed speed_pos μ) hε0 hε1 φ_opt S_opt hopt
  simpa only [S, ProbSchedulingProblem.ofIID_procTime] using h

end ErrorConstrained

end ProbSchedulingProblem

export ProbSchedulingProblem (
  IsOptimalErrorSchedule isOptimalErrorSchedule_def isOptimalErrorSchedule_iff
  optCostUnderError optCostUnderError_def
  upperSpecQuantileRate upperSpecQuantileRate_def
  bddBelow_optCostUnderError_set optCostUnderError_nonneg optCostUnderError_le_cost
  exists_isOptimalErrorSchedule IsOptimalErrorSchedule.cost_eq_optCostUnderError
  upperSpecQuantileRate_eq_div
  upperTailQuantile_div_vSum_le_optCostUnderError
  optCostUnderError_le_upperTailQuantile_div_vSum_add
  mul_upperSpecQuantileRate_bounds
  second_order_optCostUnderError_of_iid
  second_order_isOptimalErrorSchedule_of_iid
  second_order_optCostUnderError_ofIID
  second_order_isOptimalErrorSchedule_ofIID
)

/-! ### 4. Formalization-Note Counterexamples and Witnesses -/

section ErratumThresholdSet

private noncomputable def erratumWeights (j : Fin 3) : ℝ≥0∞ :=
  match j with
  | 0 => ENNReal.ofReal (1 / 100)
  | 1 => ENNReal.ofReal (1 / 2)
  | 2 => ENNReal.ofReal (49 / 100)

private noncomputable def erratumMarginal : Measure (Fin 3) :=
  ∑ j : Fin 3, erratumWeights j • Measure.dirac j

private lemma erratumMarginal_singleton (j : Fin 3) :
    erratumMarginal {j} = erratumWeights j := by
  rw [erratumMarginal, Fin.sum_univ_three]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    Measure.dirac_apply, smul_eq_mul]
  fin_cases j <;> simp

private instance isProbabilityMeasure_erratumMarginal :
    IsProbabilityMeasure erratumMarginal where
  measure_univ := by
    rw [erratumMarginal, Fin.sum_univ_three]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    have hw0 : erratumWeights 0 = ENNReal.ofReal (1 / 100) := rfl
    have hw1 : erratumWeights 1 = ENNReal.ofReal (1 / 2) := rfl
    have hw2 : erratumWeights 2 = ENNReal.ofReal (49 / 100) := rfl
    rw [hw0, hw1, hw2, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private lemma erratumMarginal_real_zero : erratumMarginal.real {0} = 1 / 100 := by
  rw [measureReal_def, erratumMarginal_singleton]
  exact ENNReal.toReal_ofReal (by norm_num)

private lemma erratumMarginal_real_one : erratumMarginal.real {1} = 1 / 2 := by
  rw [measureReal_def, erratumMarginal_singleton]
  exact ENNReal.toReal_ofReal (by norm_num)

private lemma erratumMarginal_real_two : erratumMarginal.real {2} = 49 / 100 := by
  rw [measureReal_def, erratumMarginal_singleton]
  exact ENNReal.toReal_ofReal (by norm_num)

private noncomputable def erratumProblem : ProbSchedulingProblem (Fin 3) (Fin 2) :=
  ProbSchedulingProblem.ofIID ![0, 4, 5] ![1, 1]
    (by intro i; fin_cases i <;> norm_num) erratumMarginal

private lemma erratumProblem_procTime : erratumProblem.procTime = ![0, 4, 5] :=
  ProbSchedulingProblem.ofIID_procTime _ _ _ _

private lemma erratumProblem_speed : erratumProblem.speed = ![1, 1] :=
  ProbSchedulingProblem.ofIID_speed _ _ _ _

private lemma erratumProblem_dist (n : ℕ) :
    erratumProblem.dist n = Measure.pi (fun _ : Fin n ↦ erratumMarginal) :=
  ProbSchedulingProblem.ofIID_dist _ _ _ _ n

private def countJobVal (v : Fin 3) (js : Fin 4 → Fin 3) : ℕ :=
  (Finset.univ.filter (fun k : Fin 4 ↦ js k = v)).card

private lemma countJobVal_sum (js : Fin 4 → Fin 3) :
    countJobVal 0 js + countJobVal 1 js + countJobVal 2 js = 4 := by
  simp only [countJobVal, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : ∀ k : Fin 4,
      (if js k = 0 then 1 else 0) + (if js k = 1 then 1 else 0) +
        (if js k = 2 then 1 else 0) = 1 := by
    intro k
    rcases js k with ⟨_ | _ | _ | n, hn⟩
    · simp
    · simp
    · simp
    · omega
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma erratumProblem_totalProcTime_eq (js : Fin 4 → Fin 3) :
    erratumProblem.totalProcTime js = 4 * countJobVal 1 js + 5 * countJobVal 2 js := by
  rw [erratumProblem.totalProcTime_def, countJobVal, countJobVal,
    Finset.card_filter, Finset.card_filter, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [erratumProblem_procTime]
  rcases js k with ⟨_ | _ | _ | n, hn⟩
  · simp
  · simp
  · simp
  · omega

private lemma erratumProblem_span_fin2_le (φ : (Fin 4 → Fin 3) → (Fin 4 → Fin 2))
    (js : Fin 4 → Fin 3) (B : ℝ)
    (h0 : (∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ φ js k = 0),
      (erratumProblem.procTime (js k) : ℝ)) ≤ B)
    (h1 : (∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ φ js k = 1),
      (erratumProblem.procTime (js k) : ℝ)) ≤ B) :
    erratumProblem.span φ js ≤ B := by
  rw [erratumProblem.span_def, Scheduling.uniformMakespan_le_iff]
  intro i
  rw [Scheduling.uniformMachineLoad_eq_filter]
  have hvi : erratumProblem.speed i = 1 := by
    rw [erratumProblem_speed]
    fin_cases i <;> norm_num
  rw [hvi, div_one]
  fin_cases i
  · exact h0
  · exact h1

private lemma erratumProblem_optSpan_le_nine (js : Fin 4 → Fin 3)
    (hcard : countJobVal 2 js ≤ 2) :
    erratumProblem.optSpan js ≤ 9 := by
  have hproc_le_five : ∀ k : Fin 4, erratumProblem.procTime (js k) ≤ 5 := by
    intro k
    rw [erratumProblem_procTime]
    rcases js k with ⟨_ | _ | _ | n, hn⟩ <;> [norm_num; norm_num; norm_num; omega]
  have hproc_le_four : ∀ k : Fin 4, js k ≠ 2 → erratumProblem.procTime (js k) ≤ 4 := by
    intro k hk
    rw [erratumProblem_procTime]
    rcases hjk : js k with ⟨_ | _ | _ | n, hn⟩
    · norm_num
    · norm_num
    · exfalso; exact hk hjk
    · omega
  have hpair_le : ∀ a b : Fin 4, ¬ (js a = 2 ∧ js b = 2) →
      (erratumProblem.procTime (js a) : ℝ) + (erratumProblem.procTime (js b) : ℝ) ≤ 9 := by
    intro a b hab
    by_cases ha : js a = 2
    · exact_mod_cast Nat.add_le_add (hproc_le_five a) (hproc_le_four b fun hb ↦ hab ⟨ha, hb⟩)
    · exact_mod_cast Nat.add_le_add (hproc_le_four a ha) (hproc_le_five b)
  have hcard_le : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ¬ (js a = 2 ∧ js b = 2 ∧ js c = 2) := by
    rintro a b c hab hac hbc ⟨ha, hb, hc⟩
    have hsub : ({a, b, c} : Finset (Fin 4)) ⊆ Finset.univ.filter (fun k : Fin 4 ↦ js k = 2) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_filter]
      rcases hk with rfl | rfl | rfl <;> exact ⟨Finset.mem_univ _, by tauto⟩
    have hc3 : ({a, b, c} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have h3 : 3 ≤ countJobVal 2 js := hc3.symm.trans_le (Finset.card_le_card hsub)
    omega
  by_cases h01 : js 0 = 2 ∧ js 1 = 2
  · let φ : (Fin 4 → Fin 3) → (Fin 4 → Fin 2) := fun _ ↦ ![0, 1, 0, 1]
    refine (erratumProblem.optSpan_le_span φ js).trans (erratumProblem_span_fin2_le φ js 9 ?_ ?_)
    · have hf : Finset.univ.filter (fun k : Fin 4 ↦ φ js k = 0) = {0, 2} := by decide
      rw [hf, Finset.sum_pair (by decide)]
      exact hpair_le 0 2 fun ⟨_, h2⟩ ↦
        hcard_le 0 1 2 (by decide) (by decide) (by decide) ⟨h01.1, h01.2, h2⟩
    · have hf : Finset.univ.filter (fun k : Fin 4 ↦ φ js k = 1) = {1, 3} := by decide
      rw [hf, Finset.sum_pair (by decide)]
      exact hpair_le 1 3 fun ⟨_, h3⟩ ↦
        hcard_le 0 1 3 (by decide) (by decide) (by decide) ⟨h01.1, h01.2, h3⟩
  · by_cases h23 : js 2 = 2 ∧ js 3 = 2
    · let φ : (Fin 4 → Fin 3) → (Fin 4 → Fin 2) := fun _ ↦ ![0, 1, 0, 1]
      refine (erratumProblem.optSpan_le_span φ js).trans
        (erratumProblem_span_fin2_le φ js 9 ?_ ?_)
      · have hf : Finset.univ.filter (fun k : Fin 4 ↦ φ js k = 0) = {0, 2} := by decide
        rw [hf, Finset.sum_pair (by decide)]
        exact hpair_le 0 2 fun ⟨h0, _⟩ ↦
          hcard_le 0 2 3 (by decide) (by decide) (by decide) ⟨h0, h23.1, h23.2⟩
      · have hf : Finset.univ.filter (fun k : Fin 4 ↦ φ js k = 1) = {1, 3} := by decide
        rw [hf, Finset.sum_pair (by decide)]
        exact hpair_le 1 3 fun ⟨h1, _⟩ ↦
          hcard_le 1 2 3 (by decide) (by decide) (by decide) ⟨h1, h23.1, h23.2⟩
    · let φ : (Fin 4 → Fin 3) → (Fin 4 → Fin 2) := fun _ ↦ ![0, 0, 1, 1]
      refine (erratumProblem.optSpan_le_span φ js).trans
        (erratumProblem_span_fin2_le φ js 9 ?_ ?_)
      · have hf : Finset.univ.filter (fun k : Fin 4 ↦ φ js k = 0) = {0, 1} := by decide
        rw [hf, Finset.sum_pair (by decide)]
        exact hpair_le 0 1 h01
      · have hf : Finset.univ.filter (fun k : Fin 4 ↦ φ js k = 1) = {2, 3} := by decide
        rw [hf, Finset.sum_pair (by decide)]
        exact hpair_le 2 3 h23

private lemma ten_le_erratumProblem_optSpan (js : Fin 4 → Fin 3)
    (hcard : 3 ≤ countJobVal 2 js) :
    10 ≤ erratumProblem.optSpan js := by
  rw [erratumProblem.le_optSpan_iff]
  intro ψ
  by_contra! hlt
  let s : Finset (Fin 4) := Finset.univ.filter (fun k : Fin 4 ↦ js k = 2)
  have hfiber_le : ∀ i : Fin 2, (s.filter (fun k : Fin 4 ↦ ψ k = i)).card ≤ 1 := by
    intro i
    by_contra! h2
    have hsub : s.filter (fun k ↦ ψ k = i) ⊆ Finset.univ.filter (fun k ↦ ψ k = i) :=
      Finset.filter_subset_filter _ (Finset.subset_univ s)
    have hsum5 : ((s.filter (fun k ↦ ψ k = i)).card : ℝ) * 5 ≤
        ∑ k ∈ Finset.univ.filter (fun k ↦ ψ k = i), (erratumProblem.procTime (js k) : ℝ) := by
      calc
        ((s.filter (fun k ↦ ψ k = i)).card : ℝ) * 5
          = ∑ _k ∈ s.filter (fun k ↦ ψ k = i), (5 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ k ∈ s.filter (fun k ↦ ψ k = i), (erratumProblem.procTime (js k) : ℝ) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hjk : js k = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
            rw [hjk, erratumProblem_procTime]
            norm_num
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k ↦ ψ k = i), (erratumProblem.procTime (js k) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
    have hvi : erratumProblem.speed i = 1 := by
      rw [erratumProblem_speed]
      fin_cases i <;> norm_num
    have hload : 10 ≤ Scheduling.uniformMachineLoad erratumProblem.speed
        (fun k : Fin 4 ↦ (erratumProblem.procTime (js k) : ℝ)) ψ i := by
      rw [Scheduling.uniformMachineLoad_eq_filter, hvi, div_one]
      have h2r : (2 : ℝ) ≤ ((s.filter (fun k ↦ ψ k = i)).card : ℝ) := by exact_mod_cast h2
      linarith
    exact hlt.not_ge (hload.trans (Scheduling.uniformMachineLoad_le_uniformMakespan _ _ ψ i))
  have hsum_card : s.card =
      (s.filter (fun k : Fin 4 ↦ ψ k = 0)).card + (s.filter (fun k : Fin 4 ↦ ψ k = 1)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := ψ) (s := s)
      (t := (Finset.univ : Finset (Fin 2))) (fun _ _ ↦ Finset.mem_univ _)
    rwa [Fin.sum_univ_two] at h
  have hle2 : s.card ≤ 2 := by
    have h0 := hfiber_le 0
    have h1 := hfiber_le 1
    omega
  exact hcard.not_gt (hle2.trans_lt (by omega))

private lemma nine_lt_erratumProblem_optSpan_iff (js : Fin 4 → Fin 3) :
    9 < erratumProblem.optSpan js ↔ 3 ≤ countJobVal 2 js := by
  refine ⟨fun hlt ↦ ?_, fun hcard ↦ (by norm_num : (9 : ℝ) < 10).trans_le
    (ten_le_erratumProblem_optSpan js hcard)⟩
  by_contra! hle
  exact hlt.not_ge (erratumProblem_optSpan_le_nine js (by omega))

private def erratumAllTwo : Fin 4 → Fin 3 := fun _ ↦ 2

private def erratumOneOther (v : Fin 3) (k₀ : Fin 4) : Fin 4 → Fin 3 :=
  fun k ↦ if k = k₀ then v else 2

private lemma erratumOneOther_injective {v : Fin 3} (hv : v ≠ 2) :
    Function.Injective (erratumOneOther v) := by
  intro k₁ k₂ h
  by_contra hne
  have hk := congrFun h k₁
  simp only [erratumOneOther, ite_true, ite_eq_right hne] at hk
  exact hv hk

private lemma countJobVal_two_eq_four_iff (js : Fin 4 → Fin 3) :
    countJobVal 2 js = 4 ↔ js = erratumAllTwo := by
  refine ⟨fun hcard ↦ ?_, fun hjs ↦ ?_⟩
  · ext k
    by_contra hk
    have hsub : Finset.univ.filter (fun i : Fin 4 ↦ js i = 2) ⊆ Finset.univ.erase k := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hi2 : js i = 2 := hi.2
      refine Finset.mem_erase.mpr ⟨fun hik ↦ hk ?_, Finset.mem_univ i⟩
      dsimp only [erratumAllTwo]
      rw [← hik, hi2]
    have hle : countJobVal 2 js ≤ (Finset.univ.erase k).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at hle
    omega
  · subst hjs
    have hf : Finset.univ.filter (fun k : Fin 4 ↦ erratumAllTwo k = 2) = Finset.univ := by
      ext k
      simp [erratumAllTwo]
    rw [countJobVal, hf, Finset.card_univ, Fintype.card_fin]

private lemma countJobVal_two_three_and_other_iff (js : Fin 4 → Fin 3) {v : Fin 3} (hv : v ≠ 2) :
    (countJobVal 2 js = 3 ∧ countJobVal v js = 1) ↔ ∃ k₀ : Fin 4, js = erratumOneOther v k₀ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hc2, hcv⟩
    obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcv
    refine ⟨k₀, ?_⟩
    have hjk₀ : js k₀ = v := by
      have hm : k₀ ∈ Finset.univ.filter (fun k : Fin 4 ↦ js k = v) := by
        rw [hk₀]
        exact Finset.mem_singleton_self k₀
      exact (Finset.mem_filter.mp hm).2
    ext k
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      simp [erratumOneOther, hjk₀]
    · simp only [erratumOneOther, ite_eq_right hkk₀]
      by_contra hne2
      have hsub : Finset.univ.filter (fun i : Fin 4 ↦ js i = 2) ⊆
          (Finset.univ.erase k₀).erase k := by
        intro i hi
        rw [Finset.mem_filter] at hi
        have hi2 : js i = 2 := hi.2
        refine Finset.mem_erase.mpr ⟨fun hik ↦ hne2 ?_, ?_⟩
        · rw [← hik, hi2]
        · refine Finset.mem_erase.mpr ⟨fun hik₀ ↦ hv ?_, Finset.mem_univ i⟩
          rw [← hjk₀, ← hik₀, hi2]
      have hle : countJobVal 2 js ≤ ((Finset.univ.erase k₀).erase k).card :=
        Finset.card_le_card hsub
      have hk_mem : k ∈ Finset.univ.erase k₀ := Finset.mem_erase.mpr ⟨hkk₀, Finset.mem_univ k⟩
      rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem (Finset.mem_univ k₀),
        Finset.card_univ, Fintype.card_fin] at hle
      omega
  · rintro ⟨k₀, rfl⟩
    have hf2 : Finset.univ.filter (fun k : Fin 4 ↦ erratumOneOther v k₀ k = 2) =
        Finset.univ.erase k₀ := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, erratumOneOther]
      by_cases h : k = k₀ <;> simp [h, hv]
    have hfv : Finset.univ.filter (fun k : Fin 4 ↦ erratumOneOther v k₀ k = v) = {k₀} := by
      ext k
      simp only [Finset.mem_singleton, erratumOneOther]
      by_cases h : k = k₀ <;> simp [h, hv.symm]
    refine ⟨?_, ?_⟩
    · rw [countJobVal, hf2, Finset.card_erase_of_mem (Finset.mem_univ k₀),
        Finset.card_univ, Fintype.card_fin]
    · rw [countJobVal, hfv, Finset.card_singleton]

private lemma erratumProblem_dist4_allTwo :
    (erratumProblem.dist 4).real {erratumAllTwo} = (49 / 100 : ℝ) ^ 4 := by
  rw [erratumProblem_dist 4, measureReal_pi_singleton, Fin.prod_univ_four]
  simp only [erratumAllTwo, erratumMarginal_real_two]
  ring

private lemma erratumProblem_dist4_oneOther (v : Fin 3) (k₀ : Fin 4) :
    (erratumProblem.dist 4).real {erratumOneOther v k₀} =
      erratumMarginal.real {v} * (49 / 100 : ℝ) ^ 3 := by
  rw [erratumProblem_dist 4, measureReal_pi_singleton]
  have hprod : ∏ k : Fin 4, erratumMarginal.real {erratumOneOther v k₀ k} =
      erratumMarginal.real {erratumOneOther v k₀ k₀} *
        ∏ k ∈ Finset.univ.erase k₀, erratumMarginal.real {erratumOneOther v k₀ k} :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)).symm
  rw [hprod]
  have hk₀ : erratumMarginal.real {erratumOneOther v k₀ k₀} = erratumMarginal.real {v} := by
    simp only [erratumOneOther, ite_true]
  have herase : ∏ k ∈ Finset.univ.erase k₀, erratumMarginal.real {erratumOneOther v k₀ k} =
      (49 / 100 : ℝ) ^ 3 := by
    have hcongr : ∏ k ∈ Finset.univ.erase k₀, erratumMarginal.real {erratumOneOther v k₀ k} =
        ∏ _k ∈ Finset.univ.erase k₀, (49 / 100 : ℝ) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      simp only [erratumOneOther, ite_eq_right hne, erratumMarginal_real_two]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin]
  rw [hk₀, herase]

private lemma erratumProblem_dist4_range_oneOther {v : Fin 3} (hv : v ≠ 2) :
    (erratumProblem.dist 4).real (Set.range (erratumOneOther v)) =
      4 * (erratumMarginal.real {v} * (49 / 100 : ℝ) ^ 3) := by
  have heq : Set.range (erratumOneOther v) =
      ((Finset.univ.image (erratumOneOther v) : Finset (Fin 4 → Fin 3)) :
        Set (Fin 4 → Fin 3)) := by
    ext js
    simp
  rw [heq, measureReal_coe_finset,
    Finset.sum_image (fun a _ b _ hab ↦ erratumOneOther_injective hv hab)]
  simp_rw [erratumProblem_dist4_oneOther v, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma erratumProblem_prob_gt_eighteen :
    (erratumProblem.dist 4).real
      {js : Fin 4 → Fin 3 | 18 < (erratumProblem.totalProcTime js : ℝ)} =
      (249 / 100 : ℝ) * (49 / 100 : ℝ) ^ 3 := by
  have hset : {js : Fin 4 → Fin 3 | 18 < (erratumProblem.totalProcTime js : ℝ)} =
      {erratumAllTwo} ∪ Set.range (erratumOneOther 1) := by
    ext js
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    have hnat : (18 : ℝ) < (erratumProblem.totalProcTime js : ℝ) ↔
        18 < erratumProblem.totalProcTime js := by exact_mod_cast Iff.rfl
    rw [hnat, erratumProblem_totalProcTime_eq]
    have hsum := countJobVal_sum js
    have hiff : 18 < 4 * countJobVal 1 js + 5 * countJobVal 2 js ↔
        countJobVal 2 js = 4 ∨ (countJobVal 2 js = 3 ∧ countJobVal 1 js = 1) := by omega
    rw [hiff, countJobVal_two_eq_four_iff,
      countJobVal_two_three_and_other_iff js (by decide : (1 : Fin 3) ≠ 2)]
    simp only [eq_comm]
  have hdisj :
      Disjoint ({erratumAllTwo} : Set (Fin 4 → Fin 3)) (Set.range (erratumOneOther 1)) := by
    rw [Set.disjoint_singleton_left]
    rintro ⟨k₀, hk₀⟩
    have h := congrFun hk₀ k₀
    simp only [erratumOneOther, erratumAllTwo, ite_true] at h
    exact (by decide : (1 : Fin 3) ≠ 2) h
  have hmeas : MeasurableSet (Set.range (erratumOneOther 1)) := by
    classical
    have heq : Set.range (erratumOneOther 1) =
        ((Finset.univ.image (erratumOneOther 1) : Finset (Fin 4 → Fin 3)) :
          Set (Fin 4 → Fin 3)) := by
      ext js; simp
    rw [heq]
    exact Finset.measurableSet _
  rw [hset, measureReal_union hdisj hmeas, erratumProblem_dist4_allTwo,
    erratumProblem_dist4_range_oneOther (by decide : (1 : Fin 3) ≠ 2), erratumMarginal_real_one]
  ring

private lemma erratumProblem_prob_bad :
    (erratumProblem.dist 4).real {js : Fin 4 → Fin 3 | 9 < erratumProblem.optSpan js} =
      (253 / 100 : ℝ) * (49 / 100 : ℝ) ^ 3 := by
  have hset : {js : Fin 4 → Fin 3 | 9 < erratumProblem.optSpan js} =
      {js : Fin 4 → Fin 3 | 18 < (erratumProblem.totalProcTime js : ℝ)} ∪
        Set.range (erratumOneOther 0) := by
    ext js
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range,
      nine_lt_erratumProblem_optSpan_iff]
    have hnat : (18 : ℝ) < (erratumProblem.totalProcTime js : ℝ) ↔
        18 < erratumProblem.totalProcTime js := by exact_mod_cast Iff.rfl
    rw [hnat, erratumProblem_totalProcTime_eq]
    have hsum := countJobVal_sum js
    have hiff : 3 ≤ countJobVal 2 js ↔
        18 < 4 * countJobVal 1 js + 5 * countJobVal 2 js ∨
          (countJobVal 2 js = 3 ∧ countJobVal 0 js = 1) := by omega
    rw [hiff, countJobVal_two_three_and_other_iff js (by decide : (0 : Fin 3) ≠ 2)]
    simp only [eq_comm]
  have hdisj : Disjoint
      {js : Fin 4 → Fin 3 | 18 < (erratumProblem.totalProcTime js : ℝ)}
      (Set.range (erratumOneOther 0)) := by
    rw [Set.disjoint_left]
    rintro js hgt ⟨k₀, rfl⟩
    simp only [Set.mem_ofPred_eq] at hgt
    have htot : erratumProblem.totalProcTime (erratumOneOther 0 k₀) = 15 := by
      rw [erratumProblem_totalProcTime_eq]
      have hc := (countJobVal_two_three_and_other_iff (erratumOneOther 0 k₀)
        (by decide : (0 : Fin 3) ≠ 2)).mpr ⟨k₀, rfl⟩
      have hsum := countJobVal_sum (erratumOneOther 0 k₀)
      omega
    rw [htot] at hgt
    norm_num at hgt
  have hmeas : MeasurableSet (Set.range (erratumOneOther 0)) := by
    classical
    have heq : Set.range (erratumOneOther 0) =
        ((Finset.univ.image (erratumOneOther 0) : Finset (Fin 4 → Fin 3)) :
          Set (Fin 4 → Fin 3)) := by
      ext js; simp
    rw [heq]
    exact Finset.measurableSet _
  rw [hset, measureReal_union hdisj hmeas, erratumProblem_prob_gt_eighteen,
    erratumProblem_dist4_range_oneOther (by decide : (0 : Fin 3) ≠ 2), erratumMarginal_real_zero]
  ring

private lemma erratumProblem_upperTailQuantile_eq_eighteen :
    let ε := (erratumProblem.dist 4).real {js : Fin 4 → Fin 3 | 9 < erratumProblem.optSpan js}
    upperTailQuantile (erratumProblem.dist 4)
      (fun js : Fin 4 → Fin 3 ↦ (erratumProblem.totalProcTime js : ℝ)) ε = 18 := by
  intro ε
  have hε_val : ε = (253 / 100 : ℝ) * (49 / 100 : ℝ) ^ 3 := erratumProblem_prob_bad
  have h18_le : (erratumProblem.dist 4).real
      {js : Fin 4 → Fin 3 | 18 < (erratumProblem.totalProcTime js : ℝ)} ≤ ε := by
    rw [erratumProblem_prob_gt_eighteen, hε_val]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 49 / 100) 3]
  refine le_antisymm (upperTailQuantile_le_of_prob_le (by norm_num) h18_le) ?_
  refine le_upperTailQuantile_of_forall ⟨18, by norm_num, h18_le⟩ fun t _ htp ↦ ?_
  by_contra! ht18
  let js₁ : Fin 4 → Fin 3 := ![1, 1, 2, 2]
  have htot₁ : erratumProblem.totalProcTime js₁ = 18 := by
    rw [erratumProblem.totalProcTime_def, Fin.sum_univ_four]
    simp only [js₁, erratumProblem_procTime, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hsub :
      {js : Fin 4 → Fin 3 | 18 < (erratumProblem.totalProcTime js : ℝ)} ∪ {js₁} ⊆
        {js : Fin 4 → Fin 3 | t < (erratumProblem.totalProcTime js : ℝ)} := by
    intro js hjs
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hjs ⊢
    rcases hjs with hgt | rfl
    · exact ht18.trans hgt
    · rw [htot₁]
      exact_mod_cast ht18
  have hdisj : Disjoint
      {js : Fin 4 → Fin 3 | 18 < (erratumProblem.totalProcTime js : ℝ)}
      ({js₁} : Set (Fin 4 → Fin 3)) := by
    rw [Set.disjoint_singleton_right]
    simp only [Set.mem_ofPred_eq, not_lt]
    rw [htot₁]
    norm_num
  have hp₁ : (erratumProblem.dist 4).real {js₁} = (1 / 2 : ℝ) ^ 2 * (49 / 100 : ℝ) ^ 2 := by
    rw [erratumProblem_dist 4, measureReal_pi_singleton, Fin.prod_univ_four]
    have h0 : js₁ 0 = 1 := rfl
    have h1 : js₁ 1 = 1 := rfl
    have h2 : js₁ 2 = 2 := rfl
    have h3 : js₁ 3 = 2 := rfl
    rw [h0, h1, h2, h3, erratumMarginal_real_one, erratumMarginal_real_two]
    ring
  have hmono := measureReal_mono (μ := erratumProblem.dist 4) hsub
  rw [measureReal_union hdisj (measurableSet_singleton js₁), erratumProblem_prob_gt_eighteen, hp₁]
    at hmono
  have hgt_eps :
      ε < (249 / 100 : ℝ) * (49 / 100 : ℝ) ^ 3 + (1 / 2 : ℝ) ^ 2 * (49 / 100 : ℝ) ^ 2 := by
    rw [hε_val]
    norm_num
  linarith

/-- Finite-sample counterexample to total-work threshold-set optimality under a discard
probability constraint: on two unit-speed machines with processing times `![0, 4, 5]`, marginal
weights `![1/100, 1/2, 49/100]`, $n = 4$, and
$\varepsilon = P_{\mathcal{J}^4}\{j^4 \mid \mathrm{SPAN}(\phi_4^{\mathrm{opt}}, j^4) > 9\}$, the
total-work threshold discard set
$S_4^* = \{j^4 \mid T_4(j^4) > 4 v_{\mathrm{sum}} R_4^+(\varepsilon)\}$ fails to exclude
`![0, 2, 2, 2]` (total work `15 ≤ 18` but optimal makespan `10`), yielding strictly higher cost
than the optimal error-constrained schedule (`9 < 10`). -/
theorem erratum_threshold_set_not_optimal :
    ∃ (μ : Measure (Fin 3)) (S : ProbSchedulingProblem (Fin 3) (Fin 2)) (ε : ℝ),
      IsProbabilityMeasure μ ∧
      S.procTime = ![0, 4, 5] ∧
      S.speed = ![1, 1] ∧
      (∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ)) ∧
      μ {0} = 1 / 100 ∧ μ {1} = 1 / 2 ∧ μ {2} = 49 / 100 ∧
      ε = (S.dist 4).real {js : Fin 4 → Fin 3 | 9 < S.optSpan js} ∧
      0 < ε ∧ ε < 1 ∧
      upperTailQuantile (S.dist 4) (fun js : Fin 4 → Fin 3 ↦ (S.totalProcTime js : ℝ)) ε = 18 ∧
      {js : Fin 4 → Fin 3 |
          (4 : ℝ) * S.vSum * S.upperSpecQuantileRate 4 ε < (S.totalProcTime js : ℝ)} =
        {js : Fin 4 → Fin 3 | 18 < (S.totalProcTime js : ℝ)} ∧
      S.optCostUnderError 4 ε ≤ 9 ∧
      10 ≤ S.cost (S.optScheduler 4)
        {js : Fin 4 → Fin 3 |
          (4 : ℝ) * S.vSum * S.upperSpecQuantileRate 4 ε < (S.totalProcTime js : ℝ)} ∧
      S.optCostUnderError 4 ε <
        S.cost (S.optScheduler 4)
          {js : Fin 4 → Fin 3 |
            (4 : ℝ) * S.vSum * S.upperSpecQuantileRate 4 ε < (S.totalProcTime js : ℝ)} := by
  let ε : ℝ := (erratumProblem.dist 4).real {js : Fin 4 → Fin 3 | 9 < erratumProblem.optSpan js}
  have hε_val : ε = (253 / 100 : ℝ) * (49 / 100 : ℝ) ^ 3 := erratumProblem_prob_bad
  have hε0 : 0 < ε := by rw [hε_val]; positivity
  have hε1 : ε < 1 := by rw [hε_val]; norm_num
  have hq : upperTailQuantile (erratumProblem.dist 4)
      (fun js : Fin 4 → Fin 3 ↦ (erratumProblem.totalProcTime js : ℝ)) ε = 18 :=
    erratumProblem_upperTailQuantile_eq_eighteen
  have hrate : (4 : ℝ) * erratumProblem.vSum * erratumProblem.upperSpecQuantileRate 4 ε = 18 := by
    have h := erratumProblem.upperSpecQuantileRate_eq_div (by omega : 1 ≤ 4) hε0
    exact h.trans hq
  let S_star : Set (Fin 4 → Fin 3) :=
    {js : Fin 4 → Fin 3 |
      (4 : ℝ) * erratumProblem.vSum * erratumProblem.upperSpecQuantileRate 4 ε <
        (erratumProblem.totalProcTime js : ℝ)}
  have hS_star_eq : S_star = {js : Fin 4 → Fin 3 | 18 < (erratumProblem.totalProcTime js : ℝ)} := by
    ext js
    simp only [S_star, Set.mem_ofPred_eq, hrate]
  let E_bad : Set (Fin 4 → Fin 3) := {js : Fin 4 → Fin 3 | 9 < erratumProblem.optSpan js}
  have hE_bad_ne : E_bad ≠ Set.univ := by
    intro huniv
    have hmem : (fun _ : Fin 4 ↦ (0 : Fin 3)) ∈ E_bad := by
      rw [huniv]
      exact Set.mem_univ _
    simp only [E_bad, Set.mem_ofPred_eq] at hmem
    have hle : erratumProblem.optSpan (fun _ : Fin 4 ↦ (0 : Fin 3)) ≤ 9 := by
      refine erratumProblem_optSpan_le_nine _ ?_
      have hf : Finset.univ.filter (fun k : Fin 4 ↦ (0 : Fin 3) = 2) = ∅ := by decide
      rw [countJobVal, hf, Finset.card_empty]
      norm_num
    linarith
  have hopt_le_nine : erratumProblem.optCostUnderError 4 ε ≤ 9 := by
    refine (erratumProblem.optCostUnderError_le_cost 4 ε (erratumProblem.optScheduler 4)
      E_bad hE_bad_ne le_rfl).trans ?_
    refine (erratumProblem.cost_le_iff (erratumProblem.optScheduler 4)
      (Set.nonempty_compl.mpr hE_bad_ne) 9).mpr fun js hjs ↦ ?_
    rw [erratumProblem.span_optScheduler 4 js]
    exact not_lt.mp hjs
  let js₀ : Fin 4 → Fin 3 := ![0, 2, 2, 2]
  have hjs₀_notMem : js₀ ∉ S_star := by
    rw [hS_star_eq]
    simp only [Set.mem_ofPred_eq, not_lt]
    have htot₀ : erratumProblem.totalProcTime js₀ = 15 := by
      rw [erratumProblem.totalProcTime_def, Fin.sum_univ_four]
      simp only [js₀, erratumProblem_procTime, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      norm_num
    rw [htot₀]
    norm_num
  have hten_le_cost : 10 ≤ erratumProblem.cost (erratumProblem.optScheduler 4) S_star := by
    have hspan₀ : 10 ≤ erratumProblem.span (erratumProblem.optScheduler 4) js₀ := by
      rw [erratumProblem.span_optScheduler 4 js₀]
      refine ten_le_erratumProblem_optSpan js₀ ?_
      have hf : Finset.univ.filter (fun k : Fin 4 ↦ js₀ k = 2) = {1, 2, 3} := by decide
      rw [countJobVal, hf]
      decide
    exact hspan₀.trans (erratumProblem.span_le_cost (erratumProblem.optScheduler 4) hjs₀_notMem)
  refine ⟨erratumMarginal, erratumProblem, ε, isProbabilityMeasure_erratumMarginal,
    erratumProblem_procTime, erratumProblem_speed, erratumProblem_dist, ?_, ?_, ?_,
    rfl, hε0, hε1, hq, hS_star_eq, hopt_le_nine, hten_le_cost, by linarith⟩
  · rw [erratumMarginal_singleton]
    change ENNReal.ofReal (1 / 100) = 1 / 100
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  · rw [erratumMarginal_singleton]
    change ENNReal.ofReal (1 / 2) = 1 / 2
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  · rw [erratumMarginal_singleton]
    change ENNReal.ofReal (49 / 100) = 49 / 100
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]

end ErratumThresholdSet

section ErratumThetaRemainder

private noncomputable def evenMarginal : Measure (Fin 2) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))

private instance isProbabilityMeasure_evenMarginal :
    IsProbabilityMeasure evenMarginal where
  measure_univ := by
    rw [evenMarginal, Measure.uniformOfFinset, Fin.sum_univ_two]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
    rw [← two_mul]
    exact ENNReal.mul_inv_cancel (a := 2) (by norm_num) (by norm_num)

private lemma evenMarginal_singleton (j : Fin 2) :
    evenMarginal {j} = (2 : ℝ≥0∞)⁻¹ := by
  rw [evenMarginal, Measure.uniformOfFinset, Fin.sum_univ_two]
  fin_cases j <;>
    simp [Finset.card_univ, Fintype.card_fin]

private lemma evenMarginal_real_singleton (j : Fin 2) :
    evenMarginal.real {j} = 1 / 2 := by
  rw [measureReal_def, evenMarginal_singleton]
  norm_num [ENNReal.toReal_inv]

private noncomputable def evenProblem : ProbSchedulingProblem (Fin 2) (Fin 1) :=
  ProbSchedulingProblem.ofIID ![0, 1] ![1]
    (by intro i; fin_cases i; norm_num) evenMarginal

private lemma evenProblem_procTime : evenProblem.procTime = ![0, 1] :=
  ProbSchedulingProblem.ofIID_procTime _ _ _ _

private lemma evenProblem_speed : evenProblem.speed = ![1] :=
  ProbSchedulingProblem.ofIID_speed _ _ _ _

private lemma evenProblem_dist (n : ℕ) :
    evenProblem.dist n = Measure.pi (fun _ : Fin n ↦ evenMarginal) :=
  ProbSchedulingProblem.ofIID_dist _ _ _ _ n

private lemma evenProblem_vSum : evenProblem.vSum = 1 := by
  rw [evenProblem.vSum_def, evenProblem_speed]
  simp

private lemma evenProblem_mean :
    ∫ j : Fin 2, (evenProblem.procTime j : ℝ) ∂evenMarginal = 1 / 2 := by
  rw [integral_fintype Integrable.of_finite, Fin.sum_univ_two]
  simp only [evenMarginal_real_singleton, evenProblem_procTime, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one]
  norm_num

private lemma evenProblem_variance :
    Var[(fun j : Fin 2 ↦ (evenProblem.procTime j : ℝ)); evenMarginal] = 1 / 4 := by
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable,
    integral_fintype Integrable.of_finite, evenProblem_mean, Fin.sum_univ_two]
  simp only [evenMarginal_real_singleton, evenProblem_procTime, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, Nat.cast_one]
  norm_num

private lemma stdNormalQuantile_half :
    ProbabilityTheory.stdNormalQuantile (1 / 2) = 0 := by
  have hcdf0 :
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 0 = 1 / 2 := by
    have h := TauCeti.Probability.cdf_gaussianReal_zero_one_neg 0
    rw [neg_zero] at h
    linarith
  have hcdf_q :
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (ProbabilityTheory.stdNormalQuantile (1 / 2)) = 1 / 2 :=
    ProbabilityTheory.cdf_gaussianReal_stdNormalQuantile
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective
    (hcdf_q.trans hcdf0.symm)

private lemma evenProblem_span_eq_totalProcTime {n : ℕ}
    (φ : (Fin n → Fin 2) → (Fin n → Fin 1)) (js : Fin n → Fin 2) :
    evenProblem.span φ js = (evenProblem.totalProcTime js : ℝ) := by
  have hfilt : Finset.univ.filter (fun k : Fin n ↦ φ js k = 0) = Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Subsingleton.elim _ _
  have hv0 : evenProblem.speed 0 = 1 := by
    rw [evenProblem_speed]
    simp
  have hload0 : Scheduling.uniformMachineLoad evenProblem.speed
      (fun k : Fin n ↦ (evenProblem.procTime (js k) : ℝ)) (φ js) 0 =
      (evenProblem.totalProcTime js : ℝ) := by
    rw [Scheduling.uniformMachineLoad_eq_filter, hfilt, hv0, div_one,
      evenProblem.totalProcTime_def, Nat.cast_sum]
  rw [evenProblem.span_def]
  refine le_antisymm ?_ ?_
  · rw [Scheduling.uniformMakespan_le_iff]
    intro i
    fin_cases i
    exact hload0.le
  · exact hload0.symm.trans_le (Scheduling.uniformMachineLoad_le_uniformMakespan _ _ (φ js) 0)

private def flipJobSeq (n : ℕ) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
  Equiv.piCongrRight (fun _ : Fin n ↦ Equiv.swap (0 : Fin 2) 1)

private lemma flipJobSeq_involutive (n : ℕ) (js : Fin n → Fin 2) :
    flipJobSeq n (flipJobSeq n js) = js := by
  ext i
  simp [flipJobSeq]

private lemma totalProcTime_add_flipJobSeq (n : ℕ) (js : Fin n → Fin 2) :
    evenProblem.totalProcTime js + evenProblem.totalProcTime (flipJobSeq n js) = n := by
  rw [evenProblem.totalProcTime_def, evenProblem.totalProcTime_def, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin n,
      evenProblem.procTime (js i) + evenProblem.procTime (flipJobSeq n js i) = 1 := by
    intro i
    simp only [flipJobSeq, Equiv.piCongrRight_apply, evenProblem_procTime]
    rcases hji : js i with ⟨_ | _ | k, hk⟩
    · simp [hji]
    · simp [hji]
    · omega
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private lemma evenProblem_dist_image_flipJobSeq (n : ℕ) (A : Set (Fin n → Fin 2)) :
    (evenProblem.dist n).real (flipJobSeq n '' A) = (evenProblem.dist n).real A := by
  classical
  let s : Finset (Fin n → Fin 2) := Finset.univ.filter (fun js ↦ js ∈ A)
  have hs_coe : (s : Set (Fin n → Fin 2)) = A := by
    ext js
    simp [s]
  have himg_coe : ((s.image (flipJobSeq n) : Finset (Fin n → Fin 2)) : Set (Fin n → Fin 2)) =
      flipJobSeq n '' A := by
    rw [Finset.coe_image, hs_coe]
  rw [← himg_coe, ← hs_coe, measureReal_coe_finset, measureReal_coe_finset,
    Finset.sum_image (fun a _ b _ hab ↦ (flipJobSeq n).injective hab)]
  refine Finset.sum_congr rfl fun js _ ↦ ?_
  rw [evenProblem_dist n, measureReal_pi_singleton, measureReal_pi_singleton]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [flipJobSeq, Equiv.piCongrRight_apply, evenMarginal_real_singleton]

private lemma evenProblem_optCostUnderError_even (k : ℕ) :
    evenProblem.optCostUnderError (2 * k) (1 / 2) = (k : ℝ) := by
  let E_gt : Set (Fin (2 * k) → Fin 2) :=
    {js : Fin (2 * k) → Fin 2 | k < evenProblem.totalProcTime js}
  let E_eq : Set (Fin (2 * k) → Fin 2) :=
    {js : Fin (2 * k) → Fin 2 | evenProblem.totalProcTime js = k}
  let E_lt : Set (Fin (2 * k) → Fin 2) :=
    {js : Fin (2 * k) → Fin 2 | evenProblem.totalProcTime js < k}
  have himg_gt : flipJobSeq (2 * k) '' E_gt = E_lt := by
    ext js
    simp only [Set.mem_image, E_gt, E_lt, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨js', hgt, rfl⟩
      have hsum := totalProcTime_add_flipJobSeq (2 * k) js'
      omega
    · intro hlt
      refine ⟨flipJobSeq (2 * k) js, ?_, flipJobSeq_involutive (2 * k) js⟩
      have hsum := totalProcTime_add_flipJobSeq (2 * k) js
      omega
  have hprob_lt : (evenProblem.dist (2 * k)).real E_lt = (evenProblem.dist (2 * k)).real E_gt := by
    rw [← himg_gt, evenProblem_dist_image_flipJobSeq]
  have hmeas_eq : MeasurableSet E_eq := by
    classical
    let s : Finset (Fin (2 * k) → Fin 2) := Finset.univ.filter (fun js ↦ js ∈ E_eq)
    have hs : (s : Set (Fin (2 * k) → Fin 2)) = E_eq := by ext js; simp [s]
    rw [← hs]
    exact Finset.measurableSet s
  have hmeas_lt : MeasurableSet E_lt := by
    classical
    let s : Finset (Fin (2 * k) → Fin 2) := Finset.univ.filter (fun js ↦ js ∈ E_lt)
    have hs : (s : Set (Fin (2 * k) → Fin 2)) = E_lt := by ext js; simp [s]
    rw [← hs]
    exact Finset.measurableSet s
  have huniv_eq : (Set.univ : Set (Fin (2 * k) → Fin 2)) = E_gt ∪ (E_eq ∪ E_lt) := by
    ext js
    simp only [Set.mem_univ, Set.mem_union, E_gt, E_eq, E_lt, Set.mem_ofPred_eq, true_iff]
    omega
  have hdisj_eq_lt : Disjoint E_eq E_lt := by
    rw [Set.disjoint_left]
    intro js heq hlt
    simp only [E_eq, E_lt, Set.mem_ofPred_eq] at heq hlt
    omega
  have hdisj_gt_rest : Disjoint E_gt (E_eq ∪ E_lt) := by
    rw [Set.disjoint_left]
    rintro js hgt (h2 | h2) <;>
      · simp only [E_gt, E_eq, E_lt, Set.mem_ofPred_eq] at hgt h2
        omega
  have hsum_prob : 2 * (evenProblem.dist (2 * k)).real E_gt +
      (evenProblem.dist (2 * k)).real E_eq = 1 := by
    have h1 : (evenProblem.dist (2 * k)).real Set.univ = 1 := probReal_univ
    rw [huniv_eq, measureReal_union hdisj_gt_rest (hmeas_eq.union hmeas_lt),
      measureReal_union hdisj_eq_lt hmeas_lt, hprob_lt] at h1
    linarith
  let js_mid : Fin (2 * k) → Fin 2 := fun i ↦ if i.1 < k then 1 else 0
  have hjs_mid_eq : js_mid ∈ E_eq := by
    simp only [E_eq, Set.mem_ofPred_eq, evenProblem.totalProcTime_def, js_mid]
    have hterm : ∀ i : Fin (2 * k),
        evenProblem.procTime (if i.1 < k then 1 else 0) = if i.1 < k then 1 else 0 := by
      intro i
      split_ifs <;> simp [evenProblem_procTime]
    simp_rw [hterm, ← Finset.card_filter]
    have hfilt : Finset.univ.filter (fun i : Fin (2 * k) ↦ i.1 < k) =
        Finset.univ.map ⟨Fin.castLE (by omega : k ≤ 2 * k), Fin.castLE_injective _⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, ?_⟩
      rintro ⟨m, rfl⟩
      exact m.2
    rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hprob_eq_pos : 0 < (evenProblem.dist (2 * k)).real E_eq := by
    have hp_mid : (evenProblem.dist (2 * k)).real {js_mid} = (1 / 2 : ℝ) ^ (2 * k) := by
      rw [evenProblem_dist (2 * k), measureReal_pi_singleton]
      simp_rw [evenMarginal_real_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (2 * k) := by positivity
    exact hpos.trans_le (hp_mid.symm.trans_le
      (measureReal_mono (Set.singleton_subset_iff.mpr hjs_mid_eq)))
  have hprob_gt_le : (evenProblem.dist (2 * k)).real E_gt ≤ 1 / 2 := by linarith
  have hE_gt_ne : E_gt ≠ Set.univ := by
    intro huniv
    rw [huniv, probReal_univ] at hprob_gt_le
    linarith
  have hub : evenProblem.optCostUnderError (2 * k) (1 / 2) ≤ (k : ℝ) := by
    refine (evenProblem.optCostUnderError_le_cost (2 * k) (1 / 2)
      (evenProblem.optScheduler (2 * k)) E_gt hE_gt_ne hprob_gt_le).trans ?_
    refine (evenProblem.cost_le_iff (evenProblem.optScheduler (2 * k))
      (Set.nonempty_compl.mpr hE_gt_ne) (k : ℝ)).mpr fun js hjs ↦ ?_
    rw [evenProblem_span_eq_totalProcTime]
    exact_mod_cast not_lt.mp hjs
  have hlb : (k : ℝ) ≤ evenProblem.optCostUnderError (2 * k) (1 / 2) := by
    obtain ⟨φ₀, discard₀, hopt⟩ :=
      evenProblem.exists_isOptimalErrorSchedule (2 * k) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← hopt.cost_eq_optCostUnderError]
    have hprob_ge : 1 / 2 < (evenProblem.dist (2 * k)).real (E_gt ∪ E_eq) := by
      have hdisj : Disjoint E_gt E_eq := by
        rw [Set.disjoint_left]
        intro js hgt heq
        simp only [E_gt, E_eq, Set.mem_ofPred_eq] at hgt heq
        omega
      rw [measureReal_union hdisj hmeas_eq]
      linarith
    have hnot_sub : ¬ (E_gt ∪ E_eq ⊆ discard₀) := by
      intro hsub
      have hle := (measureReal_mono hsub).trans hopt.2.1
      linarith
    obtain ⟨js, hjs_mem, hjs_notMem⟩ := Set.not_subset.mp hnot_sub
    have hk_le : k ≤ evenProblem.totalProcTime js := by
      rcases hjs_mem with hgt | heq
      · exact (hgt : k < evenProblem.totalProcTime js).le
      · exact (heq : evenProblem.totalProcTime js = k).ge
    calc
      (k : ℝ) ≤ (evenProblem.totalProcTime js : ℝ) := by exact_mod_cast hk_le
      _ = evenProblem.span φ₀ js := (evenProblem_span_eq_totalProcTime φ₀ js).symm
      _ ≤ evenProblem.cost φ₀ discard₀ := evenProblem.span_le_cost φ₀ hjs_notMem
  exact le_antisymm hub hlb

/-- Witness showing that the remainder in the second-order expansion can vanish identically along
an infinite sequence of problem sizes even when the processing-time variance is strictly positive:
on a single unit-speed machine with processing times `![0, 1]`, uniform marginal distribution on
`Fin 2` ($V(\mathcal{S}_1) = 1/4 > 0$), and $\varepsilon = 1/2$, the minimum error-constrained cost
at every even $n = 2k$ ($k \ge 1$) equals $k$, matching the two-term Gaussian approximation with
zero remainder. -/
theorem erratum_theta_remainder_vanishes_even :
    ∃ (μ : Measure (Fin 2)) (S : ProbSchedulingProblem (Fin 2) (Fin 1)),
      IsProbabilityMeasure μ ∧
      μ = Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) ∧
      S.procTime = ![0, 1] ∧
      S.speed = ![1] ∧
      (∀ n : ℕ, S.dist n = Measure.pi (fun _ : Fin n ↦ μ)) ∧
      Var[(fun j : Fin 2 ↦ (S.procTime j : ℝ)); μ] = 1 / 4 ∧
      0 < Var[(fun j : Fin 2 ↦ (S.procTime j : ℝ)); μ] ∧
      ∀ k : ℕ, 1 ≤ k →
        S.optCostUnderError (2 * k) (1 / 2) = (k : ℝ) ∧
        S.optCostUnderError (2 * k) (1 / 2) =
          ((2 * k : ℝ) / S.vSum) * (∫ j : Fin 2, (S.procTime j : ℝ) ∂μ) -
            (√(Var[(fun j : Fin 2 ↦ (S.procTime j : ℝ)); μ] * (2 * k : ℝ)) / S.vSum) *
              ProbabilityTheory.stdNormalQuantile (1 / 2) := by
  refine ⟨evenMarginal, evenProblem, isProbabilityMeasure_evenMarginal, rfl,
    evenProblem_procTime, evenProblem_speed, evenProblem_dist,
    evenProblem_variance, by rw [evenProblem_variance]; norm_num, fun k _ ↦ ?_⟩
  have hcost := evenProblem_optCostUnderError_even k
  refine ⟨hcost, ?_⟩
  rw [hcost, evenProblem_vSum, evenProblem_mean, stdNormalQuantile_half]
  ring

end ErratumThetaRemainder

end Papers.arxiv_2401_15677

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.LinearAlgebra.Matrix.Metzler

/-!
# Core Definitions for SIS Dynamics on Periodic Switching Temporal Networks

Definitions and basic equational APIs for the susceptible-infectious-susceptible (SIS) models,
periodic switching networks, monodromy matrices, Floquet exponents, epidemic thresholds,
Parrondo's paradox criterion, total interaction amounts, and anti-phase oscillation fraction
from `manuscript_final.tex` (`arXiv:2406.16787v3`).

## Main declarations

* `sisIBADrift`, `IsStaticSISIBASol`, `IsStaticLinearSISSol`, `sisGenerator`: static nonlinear IBA
  ODE (Eqs. (1)--(2)), linearized ODE (Eq. (3)), and exact $2^N$-state CTMC SIS rate kernel.
* `switchingPeriod`, `switchingSlotStart`, `switchingSlotIndex`, `switchingMatrix`, `timeAvgAdj`:
  periodic switching temporal network schedule (Eq. (7)), time-averaged adjacency $\overline{A}$
  (Eq. (20)), and switching SIS IBA and linear ODEs (Eqs. (14)--(15)).
* `monodromySwitch`, `monodromySwitchMatrix`, `largestFloquetExponent`, `staticThreshold`,
  `switchingThreshold`, `IsParrondoParadox`: switching monodromy operator $\mathcal{T}(\beta)$
  (Eq. (16)), largest Floquet exponent $\lambda_{\mathrm{F}}$ (Eq. (13)), epidemic thresholds
  $\beta_c$ and $\beta_{\mathrm{F}}^*$, and the Parrondo paradox condition.
* `totalInteractionStatic`, `totalInteractionSwitching`, `antiphaseMeasure`: total interaction
  amount (Sec. 3.2) and anti-phase oscillation time fraction $q$ (Sec. 3.4).

## Source correspondence

* `manuscript_final.tex`, Section `\label{sec:SIS_static}` (Eqs. (1)--(6)):
  `sisIBADrift`, `IsStaticSISIBASol`, `IsStaticLinearSISSol`, `sisGenerator`, `staticThreshold`.
* `manuscript_final.tex`, Section `\label{sec:temp}` (Eq. (7)):
  `switchingPeriod`, `switchingSlotStart`, `switchingSlotIndex`, `switchingMatrix`.
* `manuscript_final.tex`, Section `\label{sec:SIS_temporal}` (Eqs. (8)--(16)):
  `IsTemporalSISIBASol`, `IsTemporalLinearSISSol`, `largestFloquetExponent`, `monodromySwitch`,
  `monodromySwitchMatrix`.
* `manuscript_final.tex`, Sections `\label{sec:par}`--`\label{sec:perturbation}`:
  `IsParrondoParadox`, `totalInteractionStatic`, `totalInteractionSwitching`,
  `antiphaseMeasure`, `timeAvgAdj`.

## Formalization notes

See `Papers/arxiv_2406_16787/README.md` (`## Formalization Notes`) for compiled-source
statement discrepancies.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2406_16787

section StaticSIS

section

variable {ι : Type*} [Fintype ι]

/-- Individual-based approximation (IBA) drift vector field for the continuous-time SIS model
on static weighted network `A`, infection rate `beta`, and recovery rate `mu` (Eqs. (1)--(2)). -/
def sisIBADrift (A : Matrix ι ι ℝ) (beta mu : ℝ) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ beta * (1 - x i) * (∑ j : ι, A i j * x j) - mu * x i

/-- Definitional unfolding of `sisIBADrift`. -/
theorem sisIBADrift_def (A : Matrix ι ι ℝ) (beta mu : ℝ) (x : ι → ℝ) :
    sisIBADrift A beta mu x = fun i ↦ beta * (1 - x i) * (∑ j : ι, A i j * x j) - mu * x i := rfl

/-- Coordinate evaluation of `sisIBADrift`. -/
@[simp, grind =]
theorem sisIBADrift_apply (A : Matrix ι ι ℝ) (beta mu : ℝ) (x : ι → ℝ) (i : ι) :
    sisIBADrift A beta mu x i = beta * (1 - x i) * (∑ j : ι, A i j * x j) - mu * x i := rfl

/-- Matrix-form equivalence `(beta • A - beta • diagonal x * A - mu • 1) *ᵥ x = sisIBADrift`
(Eq. (2)). -/
theorem sisIBADrift_eq_matrix_mulVec [DecidableEq ι] (A : Matrix ι ι ℝ) (beta mu : ℝ)
    (x : ι → ℝ) :
    (beta • A - beta • Matrix.diagonal x * A - mu • (1 : Matrix ι ι ℝ)) *ᵥ x =
      sisIBADrift A beta mu x := by
  ext i
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, sisIBADrift_apply]
  have hdiag : ((beta • Matrix.diagonal x * A) *ᵥ x) i =
      beta * x i * ∑ j : ι, A i j * x j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [hdiag]
  have hAx : (A *ᵥ x) i = ∑ j : ι, A i j * x j := rfl
  rw [hAx]
  ring

/-- A curve `x : ℝ → ι → ℝ` solves the static nonlinear IBA SIS ODE on `[0, ∞)` (Eq. (1)). -/
def IsStaticSISIBASol (A : Matrix ι ι ℝ) (beta mu : ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (sisIBADrift A beta mu (x t)) (Set.Ici 0) t

/-- Definitional unfolding of `IsStaticSISIBASol`. -/
theorem isStaticSISIBASol_def (A : Matrix ι ι ℝ) (beta mu : ℝ) (x : ℝ → ι → ℝ) :
    IsStaticSISIBASol A beta mu x ↔
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (sisIBADrift A beta mu (x t)) (Set.Ici 0) t := Iff.rfl

/-- Characterization of `IsStaticSISIBASol`. -/
@[simp, grind =]
theorem isStaticSISIBASol_iff (A : Matrix ι ι ℝ) (beta mu : ℝ) (x : ℝ → ι → ℝ) :
    IsStaticSISIBASol A beta mu x ↔
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (sisIBADrift A beta mu (x t)) (Set.Ici 0) t := Iff.rfl

end

section LinMatrix

variable {ι : Type*}

/-- The static linearized matrix `M = beta • A - mu • 1` (Eq. (3)). -/
def staticLinMatrix [DecidableEq ι] (A : Matrix ι ι ℝ) (beta mu : ℝ) : Matrix ι ι ℝ :=
  beta • A - mu • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `staticLinMatrix`. -/
theorem staticLinMatrix_def [DecidableEq ι] (A : Matrix ι ι ℝ) (beta mu : ℝ) :
    staticLinMatrix A beta mu = beta • A - mu • (1 : Matrix ι ι ℝ) := rfl

/-- Entrywise formula for `staticLinMatrix`. -/
@[simp, grind =]
theorem staticLinMatrix_apply [DecidableEq ι] (A : Matrix ι ι ℝ) (beta mu : ℝ) (i j : ι) :
    staticLinMatrix A beta mu i j = beta * A i j - (if i = j then mu else 0) := by
  by_cases hij : i = j <;> simp [staticLinMatrix_def, hij]

end LinMatrix

section LinAndCTMC

variable {ι : Type*} [Fintype ι]

/-- A curve `x : ℝ → ι → ℝ` solves the static linearized SIS ODE `x'(t) = M x(t)` (Eq. (3)). -/
def IsStaticLinearSISSol [DecidableEq ι] (A : Matrix ι ι ℝ) (beta mu : ℝ)
    (x : ℝ → ι → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (staticLinMatrix A beta mu *ᵥ x t) t

/-- Definitional unfolding of `IsStaticLinearSISSol`. -/
theorem isStaticLinearSISSol_def [DecidableEq ι] (A : Matrix ι ι ℝ) (beta mu : ℝ)
    (x : ℝ → ι → ℝ) :
    IsStaticLinearSISSol A beta mu x ↔
      ∀ t : ℝ, HasDerivAt x (staticLinMatrix A beta mu *ᵥ x t) t := Iff.rfl

/-- Characterization of `IsStaticLinearSISSol`. -/
@[simp, grind =]
theorem isStaticLinearSISSol_iff [DecidableEq ι] (A : Matrix ι ι ℝ) (beta mu : ℝ)
    (x : ℝ → ι → ℝ) :
    IsStaticLinearSISSol A beta mu x ↔
      ∀ t : ℝ, HasDerivAt x (staticLinMatrix A beta mu *ᵥ x t) t := Iff.rfl

/-- Exact $2^N$-state CTMC jump rate kernel for the stochastic SIS Markov process on weighted
network `A` (Sec. 2.1): from configuration `s : ι → Bool`, flipping node `i` has rate `mu` if
`s i = true` (recovery), and `beta * ∑ j, if s j then A i j else 0` if `s i = false` (infection);
other non-single-flip transitions have rate `0`. -/
noncomputable def sisGenerator (A : Matrix ι ι ℝ) (beta mu : ℝ) :
    (ι → Bool) → (ι → Bool) → ℝ :=
  fun s s' ↦ by
    classical
    exact if hs : ∃! i : ι, s' i ≠ s i then
      let i := Classical.choose hs
      if s i then mu else beta * ∑ j : ι, if s j then A i j else 0
    else 0

/-- Definitional unfolding of `sisGenerator`. -/
theorem sisGenerator_def (A : Matrix ι ι ℝ) (beta mu : ℝ)
    (s s' : ι → Bool) :
    sisGenerator A beta mu s s' = by
      classical
      exact if hs : ∃! i : ι, s' i ≠ s i then
        let i := Classical.choose hs
        if s i then mu else beta * ∑ j : ι, if s j then A i j else 0
      else 0 := rfl

/-- At the same configuration `s`, `sisGenerator A beta mu s s = 0`. -/
@[simp, grind =]
theorem sisGenerator_self (A : Matrix ι ι ℝ) (beta mu : ℝ)
    (s : ι → Bool) : sisGenerator A beta mu s s = 0 := by
  classical
  have hnot : ¬ ∃! i : ι, s i ≠ s i := by
    rintro ⟨i, hi, _⟩
    exact hi rfl
  rw [sisGenerator_def, dite_eq_iff]
  right
  exact ⟨hnot, rfl⟩

/-- Off-diagonal transition rate of `sisGenerator` when `s'` differs from `s` solely at `i`. -/
theorem sisGenerator_update [DecidableEq ι] (A : Matrix ι ι ℝ) (beta mu : ℝ)
    (s : ι → Bool) (i : ι) :
    sisGenerator A beta mu s (Function.update s i (!s i)) =
      if s i then mu else beta * ∑ j : ι, if s j then A i j else 0 := by
  classical
  have huniq : ∃! k : ι, Function.update s i (!s i) k ≠ s k := by
    refine ⟨i, by simp, fun k hk ↦ ?_⟩
    by_contra hki
    simp [Function.update_of_ne hki] at hk
  rw [sisGenerator_def, dite_eq_iff]
  left
  refine ⟨huniq, ?_⟩
  have hch : Classical.choose huniq = i :=
    huniq.unique (Classical.choose_spec huniq).1 (by simp)
  rw [hch]

/-- If `s'` differs from `s` at a unique coordinate `i`, then `s' = Function.update s i (!s i)`. -/
theorem sisGenerator_eq_of_unique_ne (A : Matrix ι ι ℝ) (beta mu : ℝ)
    {s s' : ι → Bool} {i : ι} (hi : s' i ≠ s i) (huniq : ∀ j, s' j ≠ s j → j = i) :
    sisGenerator A beta mu s s' =
      if s i then mu else beta * ∑ j : ι, if s j then A i j else 0 := by
  classical
  have hs' : s' = Function.update s i (!s i) := by
    ext j
    by_cases hji : j = i
    · subst hji; cases h : s j <;> simp_all
    · rw [Function.update_of_ne hji]
      by_contra hne
      exact hji (huniq j hne)
  rw [hs', sisGenerator_update]

/-- When `s'` differs from `s` at zero or at least two coordinates, `sisGenerator` vanishes. -/
theorem sisGenerator_of_not_unique (A : Matrix ι ι ℝ) (beta mu : ℝ)
    {s s' : ι → Bool} (h : ¬ ∃! i : ι, s' i ≠ s i) :
    sisGenerator A beta mu s s' = 0 := by
  classical
  rw [sisGenerator_def, dite_eq_iff]
  right
  exact ⟨h, rfl⟩

/-- Nonnegative weights, `beta ≥ 0`, and `mu ≥ 0` make `sisGenerator A beta mu` have nonnegative
off-diagonal jump rates. -/
theorem hasNonnegOffDiag_sisGenerator {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) {beta mu : ℝ} (hb : 0 ≤ beta) (hm : 0 ≤ mu) :
    ProbabilityTheory.HasNonnegOffDiag (sisGenerator A beta mu) := by
  classical
  intro s s' _
  by_cases hs : ∃! i : ι, s' i ≠ s i
  · obtain ⟨i, hi, hu⟩ := hs
    rw [sisGenerator_eq_of_unique_ne A beta mu hi hu]
    split_ifs
    · exact hm
    · refine mul_nonneg hb (Finset.sum_nonneg fun j _ ↦ ?_)
      split_ifs
      · exact hA i j
      · exact le_rfl
  · rw [sisGenerator_of_not_unique A beta mu hs]

/-- Static IBA epidemic threshold $\beta_c = \mu / \lambda_{\max}(A)$ (Sec. 2.1). -/
noncomputable def staticThreshold (A : Matrix ι ι ℝ) (mu : ℝ) : ℝ :=
  mu / Matrix.perronRoot A

/-- Definitional unfolding of `staticThreshold`. -/
theorem staticThreshold_def (A : Matrix ι ι ℝ) (mu : ℝ) :
    staticThreshold A mu = mu / Matrix.perronRoot A := rfl

end LinAndCTMC

end StaticSIS

section SwitchingNetwork

variable {ι : Type*} {k : ℕ}

/-- Period $T = \sum_{l=0}^{k-1} \tau_l$ of a $k$-stage periodic switching schedule
(Eq. (7), L346). -/
def switchingPeriod (tau : Fin k → ℝ) : ℝ :=
  ∑ l : Fin k, tau l

/-- Definitional unfolding of `switchingPeriod`. -/
theorem switchingPeriod_def (tau : Fin k → ℝ) :
    switchingPeriod tau = ∑ l : Fin k, tau l := rfl

/-- Nonnegativity of `switchingPeriod` under nonnegative stage durations. -/
theorem switchingPeriod_nonneg {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l) :
    0 ≤ switchingPeriod tau :=
  Finset.sum_nonneg fun l _ ↦ htau l

/-- Strict positivity of `switchingPeriod` under positive stage durations when `[NeZero k]`. -/
theorem switchingPeriod_pos [NeZero k] {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) :
    0 < switchingPeriod tau :=
  Finset.sum_pos (fun l _ ↦ htau l) Finset.univ_nonempty

/-- Cumulative start time $\sum_{m < l} \tau_m$ of stage `l` within a single cycle. -/
def switchingSlotStart (tau : Fin k → ℝ) (l : Fin k) : ℝ :=
  ∑ m : Fin k, if m < l then tau m else 0

/-- Definitional unfolding of `switchingSlotStart`. -/
theorem switchingSlotStart_def (tau : Fin k → ℝ) (l : Fin k) :
    switchingSlotStart tau l = ∑ m : Fin k, if m < l then tau m else 0 := rfl

/-- Nonnegativity of cumulative stage start times under nonnegative durations. -/
theorem switchingSlotStart_nonneg {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l) (l : Fin k) :
    0 ≤ switchingSlotStart tau l := by
  refine Finset.sum_nonneg fun m _ ↦ ?_
  split_ifs
  · exact htau m
  · exact le_rfl

@[simp, grind =]
theorem switchingSlotStart_zero {tau : Fin (k + 1) → ℝ} :
    switchingSlotStart tau 0 = 0 := by
  simp [switchingSlotStart_def]

/-- Monotonicity of cumulative stage start times under nonnegative durations. -/
theorem switchingSlotStart_mono {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l) :
    Monotone (switchingSlotStart tau) := by
  intro a b hab
  simp only [switchingSlotStart_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  split_ifs with ha hb
  · exact le_rfl
  · exact False.elim (hb (lt_of_lt_of_le ha hab))
  · exact htau m
  · exact le_rfl

/-- Successor identity for cumulative start times in `Fin (k + 1)`. -/
theorem switchingSlotStart_succ {tau : Fin (k + 1) → ℝ} (l : Fin k) :
    switchingSlotStart tau l.succ = switchingSlotStart tau l.castSucc + tau l.castSucc := by
  simp only [switchingSlotStart_def]
  have hsplit : ∀ m : Fin (k + 1),
      (if m < l.succ then tau m else 0) =
        (if m < l.castSucc then tau m else 0) + (if m = l.castSucc then tau m else 0) := by
    intro m
    by_cases h1 : m < l.castSucc
    · have h2 : m < l.succ := lt_trans h1 (Fin.castSucc_lt_succ)
      have hne : m ≠ l.castSucc := h1.ne
      simp [h1, h2, hne]
    · by_cases h2 : m = l.castSucc
      · subst h2; simp
      · have hnot : ¬ m < l.succ := by
          intro hlt
          have hle : m ≤ l.castSucc := Fin.le_castSucc_iff.mpr hlt
          exact h1 (lt_of_le_of_ne hle h2)
        simp [h1, h2, hnot]
  rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib]
  simp

/-- Cumulative end of the final stage equals `switchingPeriod tau`. -/
theorem switchingSlotStart_last_add {tau : Fin (k + 1) → ℝ} :
    switchingSlotStart tau (Fin.last k) + tau (Fin.last k) = switchingPeriod tau := by
  simp only [switchingSlotStart_def, switchingPeriod_def]
  have hsplit : ∀ m : Fin (k + 1),
      tau m = (if m < Fin.last k then tau m else 0) + (if m = Fin.last k then tau m else 0) := by
    intro m
    rcases (Fin.le_last m).lt_or_eq with hm | rfl
    · simp [hm, hm.ne]
    · simp
  conv_rhs =>
    rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib]
  simp

/-- Cumulative end time identity: `switchingSlotStart tau a + tau a = ∑ m ≤ a, tau m`. -/
private theorem switchingSlotStart_add_eq_sum_le (tau : Fin k → ℝ) (a : Fin k) :
    switchingSlotStart tau a + tau a = ∑ m : Fin k, if m ≤ a then tau m else 0 := by
  rw [switchingSlotStart_def]
  have hsplit : ∀ m : Fin k,
      (if m ≤ a then tau m else 0) =
        (if m < a then tau m else 0) + (if m = a then tau m else 0) := by
    intro m
    rcases lt_trichotomy m a with hlt | rfl | hgt
    · simp [hlt.le, hlt, hlt.ne]
    · simp
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le, hgt.ne']
  rw [Finset.sum_congr rfl fun m _ ↦ hsplit m, Finset.sum_add_distrib]
  simp

/-- Adjacent-slot separation: for `a < b` and nonnegative durations, the end of slot `a` is at
most the start of slot `b`. -/
theorem switchingSlotStart_add_le_of_lt {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    {a b : Fin k} (hab : a < b) :
    switchingSlotStart tau a + tau a ≤ switchingSlotStart tau b := by
  rw [switchingSlotStart_add_eq_sum_le, switchingSlotStart_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  split_ifs with hma hmb
  · exact le_rfl
  · exact False.elim (hmb (lt_of_le_of_lt hma hab))
  · exact htau m
  · exact le_rfl

/-- Every stage end time `switchingSlotStart tau l + tau l` is bounded by `switchingPeriod tau`
when all durations are nonnegative. -/
theorem switchingSlotStart_add_le_switchingPeriod {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l)
    (l : Fin k) : switchingSlotStart tau l + tau l ≤ switchingPeriod tau := by
  rw [switchingSlotStart_add_eq_sum_le, switchingPeriod_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact htau m

/-- Stage index `l ∈ Fin k` active at time `t` for a nonempty switching schedule `[NeZero k]`,
obtained via periodic reduction `t - ⌊t / T⌋ * T ∈ [0, T)`. -/
noncomputable def switchingSlotIndex [NeZero k] (tau : Fin k → ℝ) (t : ℝ) : Fin k := by
  classical
  let T := switchingPeriod tau
  let rem := t - (⌊t / T⌋ : ℝ) * T
  exact if h : ∃ l : Fin k,
      switchingSlotStart tau l ≤ rem ∧ rem < switchingSlotStart tau l + tau l
  then Classical.choose h
  else 0

/-- Definitional unfolding of `switchingSlotIndex`. -/
theorem switchingSlotIndex_def [NeZero k] (tau : Fin k → ℝ) (t : ℝ) :
    switchingSlotIndex tau t = by
      classical
      let T := switchingPeriod tau
      let rem := t - (⌊t / T⌋ : ℝ) * T
      exact if h : ∃ l : Fin k,
          switchingSlotStart tau l ≤ rem ∧ rem < switchingSlotStart tau l + tau l
      then Classical.choose h
      else 0 := rfl

/-- Partition lemma: if all stage durations are positive, every `rem ∈ [0, T)` lies in a unique
half-open slot `[switchingSlotStart tau l, switchingSlotStart tau l + tau l)`. -/
theorem existsUnique_switchingSlot [NeZero k] {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l)
    {rem : ℝ} (h0 : 0 ≤ rem) (hT : rem < switchingPeriod tau) :
    ∃! l : Fin k, switchingSlotStart tau l ≤ rem ∧ rem < switchingSlotStart tau l + tau l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  have hnonneg : ∀ l, 0 ≤ tau l := fun l ↦ (htau l).le
  have hex : ∃ l : Fin (m + 1),
      switchingSlotStart tau l ≤ rem ∧ rem < switchingSlotStart tau l + tau l := by
    let S : Finset (Fin (m + 1)) :=
      Finset.univ.filter fun l ↦ switchingSlotStart tau l ≤ rem
    have h0mem : (0 : Fin (m + 1)) ∈ S := by
      simp [S, switchingSlotStart_zero, h0]
    let l₀ := S.max' ⟨0, h0mem⟩
    have hl₀_le : switchingSlotStart tau l₀ ≤ rem := (Finset.mem_filter.mp (S.max'_mem _)).2
    refine ⟨l₀, hl₀_le, ?_⟩
    rcases Fin.eq_or_lt_of_le (Fin.le_last l₀) with hlast | hlt_last
    · rw [hlast, switchingSlotStart_last_add]; exact hT
    · let j : Fin m := ⟨l₀.val, hlt_last⟩
      have hj : j.castSucc = l₀ := Fin.ext rfl
      by_contra hnot
      push Not at hnot
      have hj_le : switchingSlotStart tau j.succ ≤ rem := by
        rw [switchingSlotStart_succ, hj]; exact hnot
      have hj_mem : j.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_le⟩
      have hle := S.le_max' j.succ hj_mem
      have hlt : l₀ < j.succ := by rw [← hj]; exact Fin.castSucc_lt_succ
      exact absurd hle (not_le.mpr hlt)
  obtain ⟨l, hl⟩ := hex
  refine ⟨l, hl, fun l' hl' ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := switchingSlotStart_add_le_of_lt hnonneg hlt
    linarith [hl.1, hl'.2]
  · have := switchingSlotStart_add_le_of_lt hnonneg hlt
    linarith [hl'.1, hl.2]

private theorem rem_mem_Ico {T : ℝ} (hT : 0 < T) (t : ℝ) :
    0 ≤ t - (⌊t / T⌋ : ℝ) * T ∧ t - (⌊t / T⌋ : ℝ) * T < T := by
  constructor
  · have hle := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
    rw [div_mul_cancel₀ t hT.ne'] at hle
    linarith
  · have hlt := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
    rw [add_mul, one_mul, div_mul_cancel₀ t hT.ne'] at hlt
    linarith

/-- Specification of `switchingSlotIndex`: when all stage durations are positive, the reduced time
`t - ⌊t / T⌋ * T` lies in the half-open interval for `switchingSlotIndex tau t`. -/
theorem switchingSlotIndex_spec [NeZero k] {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (t : ℝ) :
    let T := switchingPeriod tau
    let rem := t - (⌊t / T⌋ : ℝ) * T
    let l := switchingSlotIndex tau t
    switchingSlotStart tau l ≤ rem ∧ rem < switchingSlotStart tau l + tau l := by
  classical
  dsimp only
  set T := switchingPeriod tau
  set rem := t - (⌊t / T⌋ : ℝ) * T
  have hT : 0 < T := switchingPeriod_pos htau
  have hrem := rem_mem_Ico hT t
  have hex : ∃ l : Fin k,
      switchingSlotStart tau l ≤ rem ∧ rem < switchingSlotStart tau l + tau l :=
    (existsUnique_switchingSlot htau hrem.1 hrem.2).exists
  have heq : switchingSlotIndex tau t = Classical.choose hex := by
    rw [switchingSlotIndex_def]
    simp only [T, rem]
    rw [dite_eq_iff]
    exact Or.inl ⟨hex, rfl⟩
  rw [heq]
  exact Classical.choose_spec hex

/-- Characterization of `switchingSlotIndex` on any shifted stage interval
`[n * T + start l, n * T + start l + tau l)`. -/
theorem switchingSlotIndex_eq_of_mem [NeZero k] {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l)
    (n : ℤ) {l : Fin k} {t : ℝ}
    (hlo : (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l ≤ t)
    (hhi : t < (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l) :
    switchingSlotIndex tau t = l := by
  set T := switchingPeriod tau
  have hT : 0 < T := switchingPeriod_pos htau
  have hnonneg : ∀ m, 0 ≤ tau m := fun m ↦ (htau m).le
  have hs0 : 0 ≤ switchingSlotStart tau l := switchingSlotStart_nonneg hnonneg l
  have hsT : switchingSlotStart tau l + tau l ≤ T :=
    switchingSlotStart_add_le_switchingPeriod hnonneg l
  have hfl : ⌊t / T⌋ = n := by
    rw [Int.floor_eq_iff]
    refine ⟨(le_div_iff₀ hT).mpr (by linarith), (div_lt_iff₀ hT).mpr ?_⟩
    have : t < ((n : ℝ) + 1) * T := by nlinarith [hsT, hhi]
    exact this
  have hrem : switchingSlotStart tau l ≤ t - (⌊t / T⌋ : ℝ) * T ∧
      t - (⌊t / T⌋ : ℝ) * T < switchingSlotStart tau l + tau l := by
    rw [hfl]
    exact ⟨by linarith, by linarith⟩
  have hrem0 := rem_mem_Ico hT t
  exact (existsUnique_switchingSlot htau hrem0.1 hrem0.2).unique
    (switchingSlotIndex_spec htau t) hrem

/-- Base-period specialization (`n = 0`) of `switchingSlotIndex_eq_of_mem`. -/
theorem switchingSlotIndex_eq_of_Ico [NeZero k] {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l)
    {l : Fin k} {t : ℝ} (hlo : switchingSlotStart tau l ≤ t)
    (hhi : t < switchingSlotStart tau l + tau l) :
    switchingSlotIndex tau t = l :=
  switchingSlotIndex_eq_of_mem htau 0 (by simpa using hlo) (by simpa using hhi)

/-- Periodicity of `switchingSlotIndex` with period `switchingPeriod tau` when
`switchingPeriod tau ≠ 0`. -/
theorem switchingSlotIndex_periodic [NeZero k] {tau : Fin k → ℝ} (hT : switchingPeriod tau ≠ 0) :
    Function.Periodic (switchingSlotIndex tau) (switchingPeriod tau) := by
  intro t
  have hrem : (t + switchingPeriod tau) -
      (⌊(t + switchingPeriod tau) / switchingPeriod tau⌋ : ℝ) * switchingPeriod tau =
      t - (⌊t / switchingPeriod tau⌋ : ℝ) * switchingPeriod tau := by
    rw [add_div, div_self hT, Int.floor_add_one, Int.cast_add, Int.cast_one]
    ring
  simp only [switchingSlotIndex_def, hrem]

/-- Time-varying periodic switching adjacency matrix `A(t)` evaluated using `switchingSlotIndex`
(Eq. (7)). -/
noncomputable def switchingMatrix [NeZero k] (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (t : ℝ) : Matrix ι ι ℝ :=
  A (switchingSlotIndex tau t)

/-- Definitional unfolding of `switchingMatrix`. -/
theorem switchingMatrix_def [NeZero k] (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (t : ℝ) :
    switchingMatrix A tau t = A (switchingSlotIndex tau t) := rfl

/-- Periodicity of `switchingMatrix A tau` with period `switchingPeriod tau`. -/
theorem switchingMatrix_periodic [NeZero k] (A : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (hT : switchingPeriod tau ≠ 0) :
    Function.Periodic (switchingMatrix A tau) (switchingPeriod tau) := fun t ↦ by
  simp [switchingMatrix_def, switchingSlotIndex_periodic hT t]

/-- Evaluation of `switchingMatrix A tau` on the shifted slot interval of stage `l`. -/
theorem switchingMatrix_eq_of_mem [NeZero k] (A : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 < tau l) (n : ℤ) {l : Fin k} {t : ℝ}
    (hlo : (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l ≤ t)
    (hhi : t < (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l) :
    switchingMatrix A tau t = A l := by
  rw [switchingMatrix_def, switchingSlotIndex_eq_of_mem htau n hlo hhi]

/-- Evaluation of `switchingMatrix A tau` on the base-period slot `[start l, start l + tau l)`. -/
theorem switchingMatrix_eq_of_Ico [NeZero k] (A : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 < tau l) {l : Fin k} {t : ℝ} (hlo : switchingSlotStart tau l ≤ t)
    (hhi : t < switchingSlotStart tau l + tau l) :
    switchingMatrix A tau t = A l := by
  rw [switchingMatrix_def, switchingSlotIndex_eq_of_Ico htau hlo hhi]

/-- If every constituent network `A l` is entrywise nonnegative, so is `switchingMatrix A tau t`. -/
theorem switchingMatrix_nonneg [NeZero k] {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) (tau : Fin k → ℝ) (t : ℝ) :
    (switchingMatrix A tau t).IsEntrywiseNonneg :=
  hA (switchingSlotIndex tau t)

/-- Time-averaged adjacency matrix
$\overline{\mathbf{A}} = T^{-1} \sum_{l} \tau_l \mathbf{A}^{(l)}$ (Eq. (20)). -/
noncomputable def timeAvgAdj (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) : Matrix ι ι ℝ :=
  (switchingPeriod tau)⁻¹ • ∑ l : Fin k, tau l • A l

/-- Definitional unfolding of `timeAvgAdj`. -/
theorem timeAvgAdj_def (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) :
    timeAvgAdj A tau = (switchingPeriod tau)⁻¹ • ∑ l : Fin k, tau l • A l := rfl

/-- Entrywise formula for `timeAvgAdj`. -/
@[simp, grind =]
theorem timeAvgAdj_apply (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (i j : ι) :
    timeAvgAdj A tau i j = (switchingPeriod tau)⁻¹ * ∑ l : Fin k, tau l * A l i j := by
  simp [timeAvgAdj_def, Matrix.sum_apply, smul_eq_mul]

/-- Entrywise nonnegativity of `timeAvgAdj` under nonnegative stage durations and matrices. -/
theorem timeAvgAdj_nonneg {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsEntrywiseNonneg)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l) : (timeAvgAdj A tau).IsEntrywiseNonneg := by
  intro i j
  rw [timeAvgAdj_apply]
  refine mul_nonneg (inv_nonneg.mpr (switchingPeriod_nonneg htau))
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (htau l) (hA l i j))

/-- Symmetry of `timeAvgAdj` when every stage matrix `A l` is symmetric. -/
theorem timeAvgAdj_isSymm {A : Fin k → Matrix ι ι ℝ} (hA : ∀ l, (A l).IsSymm)
    (tau : Fin k → ℝ) : (timeAvgAdj A tau).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, timeAvgAdj_apply]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hA l |>.apply i j]

/-- Monodromy matrix operator $\mathcal{T}(\beta)$ for a periodic switching network
ordered backwards $e^{\tau_{k-1} M^{(k-1)}} \cdots e^{\tau_0 M^{(0)}}$ (Eq. (16)). -/
noncomputable def monodromySwitchMatrix [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) : Matrix ι ι ℝ :=
  ((List.ofFn fun l : Fin k ↦
    NormedSpace.exp (tau l • staticLinMatrix (A l) beta mu)).reverse).prod

/-- Definitional unfolding of `monodromySwitchMatrix`. -/
theorem monodromySwitchMatrix_def [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) :
    monodromySwitchMatrix A tau beta mu =
      ((List.ofFn fun l : Fin k ↦
        NormedSpace.exp (tau l • staticLinMatrix (A l) beta mu)).reverse).prod := rfl

/-- Factored form of `monodromySwitchMatrix` separating $e^{-\mu T}$ (Sec. 2.3):
`(∏_rev e^{\beta \tau_l A^{(l)}}) \cdot e^{-\mu T}` (equivalent via `exp_smul_one`). -/
noncomputable def monodromySwitch [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) : Matrix ι ι ℝ :=
  Real.exp (-(mu * switchingPeriod tau)) •
    ((List.ofFn fun l : Fin k ↦ NormedSpace.exp ((beta * tau l) • A l)).reverse).prod

/-- Definitional unfolding of `monodromySwitch`. -/
theorem monodromySwitch_def [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) :
    monodromySwitch A tau beta mu =
      Real.exp (-(mu * switchingPeriod tau)) •
        ((List.ofFn fun l : Fin k ↦ NormedSpace.exp ((beta * tau l) • A l)).reverse).prod := rfl

/-- Largest Floquet exponent $\lambda_{\mathrm{F}} = T^{-1} \ln |\lambda_{\max}(\mathcal{T})|$
(Eq. (13) and Appendix B L846--848), using `Matrix.perronRoot` for the monodromy spectral radius. -/
noncomputable def largestFloquetExponent [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) : ℝ :=
  Real.log (Matrix.perronRoot (monodromySwitch A tau beta mu)) / switchingPeriod tau

/-- Definitional unfolding of `largestFloquetExponent`. -/
theorem largestFloquetExponent_def [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) :
    largestFloquetExponent A tau beta mu =
      Real.log (Matrix.perronRoot (monodromySwitch A tau beta mu)) / switchingPeriod tau := rfl

/-- A curve `x : ℝ → ι → ℝ` solves the nonlinear IBA SIS ODE on a periodic switching network
(Eq. (14)): continuous on `[0, ∞)` and right-differentiable everywhere in `[0, ∞)`. -/
def IsTemporalSISIBASol [Fintype ι] [NeZero k] (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (beta mu : ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧
    ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (sisIBADrift (switchingMatrix A tau t) beta mu (x t))
      (Set.Ici t) t

/-- Definitional unfolding of `IsTemporalSISIBASol`. -/
theorem isTemporalSISIBASol_def [Fintype ι] [NeZero k] (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) (beta mu : ℝ) (x : ℝ → ι → ℝ) :
    IsTemporalSISIBASol A tau beta mu x ↔
      ContinuousOn x (Set.Ici 0) ∧
        ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (sisIBADrift (switchingMatrix A tau t) beta mu (x t))
          (Set.Ici t) t := Iff.rfl

/-- Characterization of `IsTemporalSISIBASol`. -/
@[simp, grind =]
theorem isTemporalSISIBASol_iff [Fintype ι] [NeZero k] (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) (beta mu : ℝ) (x : ℝ → ι → ℝ) :
    IsTemporalSISIBASol A tau beta mu x ↔
      ContinuousOn x (Set.Ici 0) ∧
        ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (sisIBADrift (switchingMatrix A tau t) beta mu (x t))
          (Set.Ici t) t := Iff.rfl

/-- A curve `x : ℝ → ι → ℝ` solves the linearized SIS ODE on a periodic switching network
(Eq. (15)). -/
def IsTemporalLinearSISSol [Fintype ι] [DecidableEq ι] [NeZero k]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ContinuousOn x (Set.Ici 0) ∧
    ∀ t ≥ (0 : ℝ), HasDerivWithinAt x
      (staticLinMatrix (switchingMatrix A tau t) beta mu *ᵥ x t) (Set.Ici t) t

/-- Definitional unfolding of `IsTemporalLinearSISSol`. -/
theorem isTemporalLinearSISSol_def [Fintype ι] [DecidableEq ι] [NeZero k]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) (x : ℝ → ι → ℝ) :
    IsTemporalLinearSISSol A tau beta mu x ↔
      ContinuousOn x (Set.Ici 0) ∧
        ∀ t ≥ (0 : ℝ), HasDerivWithinAt x
          (staticLinMatrix (switchingMatrix A tau t) beta mu *ᵥ x t) (Set.Ici t) t := Iff.rfl

/-- Characterization of `IsTemporalLinearSISSol`. -/
@[simp, grind =]
theorem isTemporalLinearSISSol_iff [Fintype ι] [DecidableEq ι] [NeZero k]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (beta mu : ℝ) (x : ℝ → ι → ℝ) :
    IsTemporalLinearSISSol A tau beta mu x ↔
      ContinuousOn x (Set.Ici 0) ∧
        ∀ t ≥ (0 : ℝ), HasDerivWithinAt x
          (staticLinMatrix (switchingMatrix A tau t) beta mu *ᵥ x t) (Set.Ici t) t := Iff.rfl

/-- Epidemic threshold $\beta_{\mathrm{F}}^*$ of a periodic switching network (Sec. 2.3 and 3.1):
infimum of positive `beta` with `largestFloquetExponent > 0` (`0` if empty). -/
noncomputable def switchingThreshold [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (mu : ℝ) : ℝ :=
  sInf {beta : ℝ | 0 < beta ∧ 0 < largestFloquetExponent A tau beta mu}

/-- Definitional unfolding of `switchingThreshold`. -/
theorem switchingThreshold_def [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (mu : ℝ) :
    switchingThreshold A tau mu =
      sInf {beta : ℝ | 0 < beta ∧ 0 < largestFloquetExponent A tau beta mu} := rfl

/-- Parrondo's paradox at parameter `beta` (Sec. 3.1): every static stage `A l` is
super-critical (`spectralBound > 0`) while `largestFloquetExponent A tau beta mu < 0`. -/
def IsParrondoAt [Fintype ι] [DecidableEq ι] (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (beta mu : ℝ) : Prop :=
  (∀ l : Fin k, 0 < Matrix.spectralBound (staticLinMatrix (A l) beta mu)) ∧
    largestFloquetExponent A tau beta mu < 0

/-- Definitional unfolding of `IsParrondoAt`. -/
theorem isParrondoAt_def [Fintype ι] [DecidableEq ι] (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) (beta mu : ℝ) :
    IsParrondoAt A tau beta mu ↔
      (∀ l : Fin k, 0 < Matrix.spectralBound (staticLinMatrix (A l) beta mu)) ∧
        largestFloquetExponent A tau beta mu < 0 := Iff.rfl

/-- Characterization of `IsParrondoAt`. -/
@[simp, grind =]
theorem isParrondoAt_iff [Fintype ι] [DecidableEq ι] {A : Fin k → Matrix ι ι ℝ}
    {tau : Fin k → ℝ} {beta mu : ℝ} :
    IsParrondoAt A tau beta mu ↔
      (∀ l : Fin k, 0 < Matrix.spectralBound (staticLinMatrix (A l) beta mu)) ∧
        largestFloquetExponent A tau beta mu < 0 := Iff.rfl

/-- Existence of a Parrondo paradox regime in `beta > 0` (Sec. 3.1 and 3.3). -/
def IsParrondoParadox [Fintype ι] [DecidableEq ι] (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) (mu : ℝ) : Prop :=
  ∃ beta : ℝ, 0 < beta ∧ IsParrondoAt A tau beta mu

/-- Definitional unfolding of `IsParrondoParadox`. -/
theorem isParrondoParadox_def [Fintype ι] [DecidableEq ι] (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) (mu : ℝ) :
    IsParrondoParadox A tau mu ↔
      ∃ beta : ℝ, 0 < beta ∧ IsParrondoAt A tau beta mu := Iff.rfl

/-- Characterization of `IsParrondoParadox`. -/
@[simp, grind =]
theorem isParrondoParadox_iff [Fintype ι] [DecidableEq ι] {A : Fin k → Matrix ι ι ℝ}
    {tau : Fin k → ℝ} {mu : ℝ} :
    IsParrondoParadox A tau mu ↔ ∃ beta : ℝ, 0 < beta ∧ IsParrondoAt A tau beta mu := Iff.rfl

/-- Total amount of interaction in a static network (Sec. 3.2): sum of all entries of `A`. -/
def totalInteractionStatic [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, A i j

/-- Definitional unfolding of `totalInteractionStatic`. -/
theorem totalInteractionStatic_def [Fintype ι] (A : Matrix ι ι ℝ) :
    totalInteractionStatic A = ∑ i : ι, ∑ j : ι, A i j := rfl

/-- Nonnegativity of `totalInteractionStatic` for entrywise nonnegative adjacency matrices. -/
theorem totalInteractionStatic_nonneg [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) : 0 ≤ totalInteractionStatic A :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA i j

/-- Homogeneous scaling of `totalInteractionStatic`. -/
@[simp, grind =]
theorem totalInteractionStatic_smul [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) :
    totalInteractionStatic (c • A) = c * totalInteractionStatic A := by
  simp [totalInteractionStatic_def, Finset.mul_sum]

/-- Time-averaged total amount of interaction over one switching cycle (Sec. 3.2):
$T^{-1} \sum_l \tau_l \sum_{i,j} A_{ij}^{(l)}$. -/
noncomputable def totalInteractionSwitching [Fintype ι] (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) : ℝ :=
  (∑ l : Fin k, tau l * totalInteractionStatic (A l)) / switchingPeriod tau

/-- Definitional unfolding of `totalInteractionSwitching`. -/
theorem totalInteractionSwitching_def [Fintype ι] (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) :
    totalInteractionSwitching A tau =
      (∑ l : Fin k, tau l * totalInteractionStatic (A l)) / switchingPeriod tau := rfl

/-- Total interaction of a switching network equals the total interaction of `timeAvgAdj A tau`. -/
theorem totalInteractionSwitching_eq_timeAvgAdj [Fintype ι] (A : Fin k → Matrix ι ι ℝ)
    (tau : Fin k → ℝ) :
    totalInteractionSwitching A tau = totalInteractionStatic (timeAvgAdj A tau) := by
  simp only [totalInteractionSwitching_def, totalInteractionStatic_def, timeAvgAdj_def,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- Nonnegativity of `totalInteractionSwitching` under nonnegative weights and durations. -/
theorem totalInteractionSwitching_nonneg [Fintype ι] {A : Fin k → Matrix ι ι ℝ}
    (hA : ∀ l, (A l).IsEntrywiseNonneg) {tau : Fin k → ℝ} (htau : ∀ l, 0 ≤ tau l) :
    0 ≤ totalInteractionSwitching A tau :=
  div_nonneg
    (Finset.sum_nonneg fun l _ ↦ mul_nonneg (htau l) (totalInteractionStatic_nonneg (hA l)))
    (switchingPeriod_nonneg htau)

/-- Fraction of time $q$ in an interval $[a, b]$ ($a < b$) during which `dx1 t * dx2 t < 0`
(opposite signs, i.e., anti-phase oscillation; Sec. 3.4). -/
noncomputable def antiphaseMeasure (dx1 dx2 : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (volume {t ∈ Set.Icc a b | dx1 t * dx2 t < 0}).toReal / (b - a)

/-- Definitional unfolding of `antiphaseMeasure`. -/
theorem antiphaseMeasure_def (dx1 dx2 : ℝ → ℝ) (a b : ℝ) :
    antiphaseMeasure dx1 dx2 a b =
      (volume {t ∈ Set.Icc a b | dx1 t * dx2 t < 0}).toReal / (b - a) := rfl

end SwitchingNetwork

end Papers.arxiv_2406_16787

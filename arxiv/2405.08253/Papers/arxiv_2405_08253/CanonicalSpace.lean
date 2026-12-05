module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Cagla Keceli, Alba V.
   Olivares-Nadal, "Thompson Sampling for Infinite-Horizon Discounted Decision Processes",
   arXiv:2405.08253 (v1), https://arxiv.org/abs/2405.08253. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Composition.CompProd
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2405_08253.Model

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasCondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Canonical Adaptive Control Probability Space

This module constructs the canonical probability space for adaptive control of a parametric
infinite-horizon discounted Markov decision process (`ParametricMDP`) under an arbitrary
posterior belief rule and randomized history-dependent admissible policy, via the Ionescu-Tulcea
theorem.

## Main declarations

* `Papers.«arxiv-2405.08253».Stage`, `Papers.«arxiv-2405.08253».SampleSpace`,
  `Papers.«arxiv-2405.08253».History`: per-stage tuples, infinite sample paths, and finite
  histories up to period `t`.
* `Papers.«arxiv-2405.08253».stateVar`, `Papers.«arxiv-2405.08253».paramVar`,
  `Papers.«arxiv-2405.08253».controlVar`, `Papers.«arxiv-2405.08253».rewardVar`,
  `Papers.«arxiv-2405.08253».historyProj`, `Papers.«arxiv-2405.08253».historyFiltration`:
  coordinate projections, natural history filtration, and measurability/filtration APIs.
* `Papers.«arxiv-2405.08253».admissibleHistory`, `Papers.«arxiv-2405.08253».admissibleTraj`:
  measurable sets of admissible histories and trajectories.
* `Papers.«arxiv-2405.08253».PosteriorRule`, `Papers.«arxiv-2405.08253».RandomizedPolicy`:
  history-dependent Markov posterior rules and admissible randomized control policies.
* `Papers.«arxiv-2405.08253».periodKernel`: one-period transition kernel sampling parameter,
  control, reward, and next state from a history, with 4-fold Lebesgue and Bochner integration.
* `Papers.«arxiv-2405.08253».trajMeasure`, `Papers.«arxiv-2405.08253».trajFromHistory`:
  Ionescu-Tulcea path probability measure and regular conditional path kernel given a finite
  history, satisfying all canonical conditional laws, conditional independence properties,
  uniqueness, conditional expectation disintegration, and one-step expectation identities.

## Source correspondence

* `TS_DIH_20260921_noformat.tex` (`arXiv:2405.08253v4`):
  Section 2.2 (Canonical Construction: history and sample spaces, posterior rules, admissible
  randomized policies, Ionescu-Tulcea existence and uniqueness, and conditional laws (a)-(f)).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2405_08253

/-! ### Canonical sample space, history spaces, random variables, and filtration -/

section SampleSpaceDefs

/-- One period of the canonical adaptive process: `(X_t, Θ_t, U_t, R_t)`. -/
abbrev Stage (𝒳 𝒰 P : Type*) (Rset : Set ℝ) : Type _ := 𝒳 × P × 𝒰 × ↥Rset

/-- Canonical infinite-horizon sample space of stage sequences. -/
abbrev SampleSpace (𝒳 𝒰 P : Type*) (Rset : Set ℝ) : Type _ := ℕ → Stage 𝒳 𝒰 P Rset

/-- Period-`t` history space: periods `0, ..., t - 1` together with period-`t` state `X_t`. -/
abbrev History (𝒳 𝒰 P : Type*) (Rset : Set ℝ) (t : ℕ) : Type _ :=
  (Fin t → Stage 𝒳 𝒰 P Rset) × 𝒳

variable {𝒳 𝒰 P : Type*} {Rset : Set ℝ}

/-- Period-`t` state random variable `X_t`. -/
def stateVar (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) : 𝒳 := (ω t).1

/-- Definitional formula for `stateVar`. -/
theorem stateVar_def (t : ℕ) :
    (stateVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) = fun ω ↦ (ω t).1 := by rfl

/-- Pointwise evaluation of `stateVar`. -/
@[simp, grind =] theorem stateVar_apply (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) :
    stateVar t ω = (ω t).1 := by rfl

/-- Period-`t` sampled parameter random variable `Θ_t`. -/
def paramVar (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) : P := (ω t).2.1

/-- Definitional formula for `paramVar`. -/
theorem paramVar_def (t : ℕ) :
    (paramVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) = fun ω ↦ (ω t).2.1 := by rfl

/-- Pointwise evaluation of `paramVar`. -/
@[simp, grind =] theorem paramVar_apply (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) :
    paramVar t ω = (ω t).2.1 := by rfl

/-- Period-`t` control random variable `U_t`. -/
def controlVar (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) : 𝒰 := (ω t).2.2.1

/-- Definitional formula for `controlVar`. -/
theorem controlVar_def (t : ℕ) :
    (controlVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) = fun ω ↦ (ω t).2.2.1 := by rfl

/-- Pointwise evaluation of `controlVar`. -/
@[simp, grind =] theorem controlVar_apply (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) :
    controlVar t ω = (ω t).2.2.1 := by rfl

/-- Period-`t` reward random variable `R_t`. -/
def rewardVar (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) : ↥Rset := (ω t).2.2.2

/-- Definitional formula for `rewardVar`. -/
theorem rewardVar_def (t : ℕ) :
    (rewardVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) = fun ω ↦ (ω t).2.2.2 := by rfl

/-- Pointwise evaluation of `rewardVar`. -/
@[simp, grind =] theorem rewardVar_apply (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) :
    rewardVar t ω = (ω t).2.2.2 := by rfl

/-- Projection extracting the period-`t` history `H_t` from a sample path. -/
def historyProj (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) : History 𝒳 𝒰 P Rset t :=
  (fun j : Fin t ↦ ω j.1, (ω t).1)

/-- Definitional formula for `historyProj`. -/
theorem historyProj_def (t : ℕ) :
    (historyProj (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) =
      fun ω ↦ (fun j : Fin t ↦ ω j.1, (ω t).1) := by rfl

/-- Pointwise evaluation of `historyProj`. -/
@[simp, grind =] theorem historyProj_apply (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) :
    historyProj t ω = (fun j : Fin t ↦ ω j.1, (ω t).1) := by rfl

/-- The second coordinate of `historyProj t ω` is `stateVar t ω`. -/
theorem historyProj_eq_snd (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) :
    (historyProj t ω).2 = stateVar t ω := by rfl

/-- At period `0`, the second coordinate of `historyProj 0 ω` is `stateVar 0 ω`. -/
theorem historyProj_zero_snd (ω : SampleSpace 𝒳 𝒰 P Rset) :
    (historyProj 0 ω).2 = stateVar 0 ω := by rfl

/-- At period `0`, `historyProj 0 ω` equals `(Fin.elim0, stateVar 0 ω)`. -/
theorem historyProj_zero (ω : SampleSpace 𝒳 𝒰 P Rset) :
    historyProj 0 ω = (Fin.elim0, stateVar 0 ω) :=
  Prod.ext (funext fun j ↦ Fin.elim0 j) rfl

/-- The prefix of `historyProj (t + 1) ω` appends `ω t` to `(historyProj t ω).1`. -/
theorem historyProj_succ_fst (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) :
    (historyProj (t + 1) ω).1 = Fin.snoc (historyProj t ω).1 (ω t) := by
  funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [historyProj_apply]

/-- Recursive decomposition of `historyProj (t + 1) ω`. -/
theorem historyProj_succ (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P Rset) :
    historyProj (t + 1) ω = (Fin.snoc (historyProj t ω).1 (ω t), stateVar (t + 1) ω) :=
  Prod.ext (historyProj_succ_fst t ω) rfl

/-- Truncation map from period-`t` histories to period-`s` histories for `s ≤ t`. -/
def historyTrunc {s t : ℕ} (hst : s ≤ t) (h : History 𝒳 𝒰 P Rset t) : History 𝒳 𝒰 P Rset s :=
  (fun j : Fin s ↦ h.1 (j.castLE hst), if hlt : s < t then (h.1 ⟨s, hlt⟩).1 else h.2)

/-- Definitional formula for `historyTrunc`. -/
theorem historyTrunc_def {s t : ℕ} (hst : s ≤ t) (h : History 𝒳 𝒰 P Rset t) :
    historyTrunc hst h = (fun j : Fin s ↦ h.1 (j.castLE hst),
      if hlt : s < t then (h.1 ⟨s, hlt⟩).1 else h.2) := by rfl

/-- Truncating `historyProj t ω` to time `s ≤ t` yields `historyProj s ω`. -/
theorem historyTrunc_historyProj {s t : ℕ} (hst : s ≤ t)
    (ω : SampleSpace 𝒳 𝒰 P Rset) : historyTrunc hst (historyProj t ω) = historyProj s ω := by
  refine Prod.ext rfl ?_
  by_cases hlt : s < t <;> simp [historyTrunc_def, hlt, historyProj_apply]
  obtain rfl : s = t := Nat.le_antisymm hst (Nat.not_lt.mp hlt); rfl

end SampleSpaceDefs

section MeasurabilityAndFiltration

variable {𝒳 𝒰 P : Type*} {Rset : Set ℝ}
  [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace P]

/-- Measurability of `stateVar t`. -/
@[fun_prop] theorem measurable_stateVar (t : ℕ) :
    Measurable (stateVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) :=
  measurable_fst.comp (measurable_pi_apply t)

/-- Measurability of `paramVar t`. -/
@[fun_prop] theorem measurable_paramVar (t : ℕ) :
    Measurable (paramVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) :=
  measurable_fst.comp (measurable_snd.comp (measurable_pi_apply t))

/-- Measurability of `controlVar t`. -/
@[fun_prop] theorem measurable_controlVar (t : ℕ) :
    Measurable (controlVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))

/-- Measurability of `rewardVar t`. -/
@[fun_prop] theorem measurable_rewardVar (t : ℕ) :
    Measurable (rewardVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply t)))

/-- Measurability of `historyProj t`. -/
@[fun_prop] theorem measurable_historyProj (t : ℕ) :
    Measurable (historyProj (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) :=
  (Measurable.of_eval fun j ↦ measurable_pi_apply j.1).prodMk
    (measurable_fst.comp (measurable_pi_apply t))

/-- Measurability of `historyTrunc hst` for `s ≤ t`. -/
@[fun_prop] theorem measurable_historyTrunc {s t : ℕ} (hst : s ≤ t) :
    Measurable (historyTrunc (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) hst) := by
  refine Measurable.prodMk (Measurable.of_eval fun j ↦
    (measurable_pi_apply (j.castLE hst)).comp measurable_fst) ?_
  change Measurable fun h : History 𝒳 𝒰 P Rset t ↦ (historyTrunc hst h).2
  by_cases hlt : s < t
  · rw [show (fun h : History 𝒳 𝒰 P Rset t ↦ (historyTrunc hst h).2) =
      fun h ↦ (h.1 ⟨s, hlt⟩).1 from funext fun h ↦ by simp [historyTrunc_def, hlt]]
    exact measurable_fst.comp ((measurable_pi_apply (⟨s, hlt⟩ : Fin t)).comp measurable_fst)
  · rw [show (fun h : History 𝒳 𝒰 P Rset t ↦ (historyTrunc hst h).2) = Prod.snd from
      funext fun h ↦ by simp [historyTrunc_def, hlt]]; exact measurable_snd

/-- Natural filtration on `SampleSpace` generated by the period-`t` history `H_t`. -/
def historyFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (SampleSpace 𝒳 𝒰 P Rset)) where
  seq t := MeasurableSpace.comap (historyProj t) inferInstance
  mono' s t hst := by
    change MeasurableSpace.comap (historyProj s) inferInstance ≤
      MeasurableSpace.comap (historyProj t) inferInstance
    rw [show (historyProj (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) s) =
      historyTrunc hst ∘ historyProj t from funext fun ω ↦ (historyTrunc_historyProj hst ω).symm,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_historyTrunc hst).comap_le
  le' t := (measurable_historyProj t).comap_le

/-- Definitional formula for `historyFiltration t`. -/
@[simp, grind =] theorem historyFiltration_apply (t : ℕ) :
    (historyFiltration (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) =
      MeasurableSpace.comap (historyProj t) inferInstance := by rfl

/-- `historyProj t` is measurable with respect to `historyFiltration t`. -/
theorem measurable_historyProj_filtration (t : ℕ) :
    Measurable[historyFiltration t]
      (historyProj (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) t) := by
  rw [historyFiltration_apply]; exact Measurable.of_comap_le le_rfl

/-- `stateVar s` is measurable with respect to `historyFiltration t` for `s ≤ t`. -/
theorem measurable_stateVar_filtration {s t : ℕ} (hst : s ≤ t) :
    Measurable[historyFiltration t]
      (stateVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) s) := by
  rw [show (stateVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) s) =
      Prod.snd ∘ historyTrunc hst ∘ historyProj t from funext fun ω ↦ by
    dsimp only [Function.comp_apply]
    rw [← historyProj_eq_snd s ω, ← historyTrunc_historyProj hst ω]]
  exact (measurable_snd.comp (measurable_historyTrunc hst)).comp
    (measurable_historyProj_filtration t)

/-- `paramVar s` is measurable with respect to `historyFiltration t` for `s < t`. -/
theorem measurable_paramVar_filtration {s t : ℕ} (hst : s < t) :
    Measurable[historyFiltration t]
      (paramVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) s) := by
  change Measurable[historyFiltration t]
    ((fun h : History 𝒳 𝒰 P Rset t ↦ (h.1 ⟨s, hst⟩).2.1) ∘ historyProj t)
  exact (measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply (⟨s, hst⟩ : Fin t)).comp
    measurable_fst))).comp (measurable_historyProj_filtration t)

/-- `controlVar s` is measurable with respect to `historyFiltration t` for `s < t`. -/
theorem measurable_controlVar_filtration {s t : ℕ} (hst : s < t) :
    Measurable[historyFiltration t]
      (controlVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) s) := by
  change Measurable[historyFiltration t]
    ((fun h : History 𝒳 𝒰 P Rset t ↦ (h.1 ⟨s, hst⟩).2.2.1) ∘ historyProj t)
  exact (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
    ((measurable_pi_apply (⟨s, hst⟩ : Fin t)).comp measurable_fst)))).comp
    (measurable_historyProj_filtration t)

/-- `rewardVar s` is measurable with respect to `historyFiltration t` for `s < t`. -/
theorem measurable_rewardVar_filtration {s t : ℕ} (hst : s < t) :
    Measurable[historyFiltration t]
      (rewardVar (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) s) := by
  change Measurable[historyFiltration t]
    ((fun h : History 𝒳 𝒰 P Rset t ↦ (h.1 ⟨s, hst⟩).2.2.2) ∘ historyProj t)
  exact (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
    ((measurable_pi_apply (⟨s, hst⟩ : Fin t)).comp measurable_fst)))).comp
    (measurable_historyProj_filtration t)

end MeasurabilityAndFiltration

section ModelPrimitives

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]

/-- For every state `x`, `M.admissible x` is measurable in `𝒰`. -/
theorem measurableSet_admissible (M : ParametricMDP 𝒳 𝒰 P) (x : 𝒳) :
    MeasurableSet (M.admissible x) := by
  rw [show M.admissible x = Prod.mk x ⁻¹' M.admissiblePairs by ext u; simp]
  exact measurable_prodMk_left M.measurableSet_admissiblePairs_set

/-- Set of admissible period-`t` histories `ℋ_t`. -/
def admissibleHistory (M : ParametricMDP 𝒳 𝒰 P) (t : ℕ) : Set (History 𝒳 𝒰 P M.Rset t) :=
  {h | ∀ j : Fin t, (h.1 j).2.2.1 ∈ M.admissible (h.1 j).1}

/-- Definitional formula for `admissibleHistory`. -/
theorem admissibleHistory_def (M : ParametricMDP 𝒳 𝒰 P) (t : ℕ) :
    admissibleHistory M t = {h | ∀ j : Fin t, (h.1 j).2.2.1 ∈ M.admissible (h.1 j).1} := by rfl

/-- Membership characterization for `admissibleHistory`. -/
@[simp, grind =] theorem mem_admissibleHistory (M : ParametricMDP 𝒳 𝒰 P) (t : ℕ)
    (h : History 𝒳 𝒰 P M.Rset t) :
    h ∈ admissibleHistory M t ↔ ∀ j : Fin t, (h.1 j).2.2.1 ∈ M.admissible (h.1 j).1 := by rfl

/-- The set of admissible period-`t` histories is measurable. -/
theorem measurableSet_admissibleHistory (M : ParametricMDP 𝒳 𝒰 P) (t : ℕ) :
    MeasurableSet (admissibleHistory M t) := by
  rw [show admissibleHistory M t = ⋂ j : Fin t, (fun h : History 𝒳 𝒰 P M.Rset t ↦
    ((h.1 j).1, (h.1 j).2.2.1)) ⁻¹' M.admissiblePairs by ext h; simp [admissibleHistory_def]]
  refine MeasurableSet.iInter fun j ↦ M.measurableSet_admissiblePairs_set.preimage ?_
  have hj : Measurable (fun h : History 𝒳 𝒰 P M.Rset t ↦ h.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  exact (measurable_fst.comp hj).prodMk
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hj)))

/-- Set of admissible infinite trajectories `ℋ_∞` on `SampleSpace`. -/
def admissibleTraj (M : ParametricMDP 𝒳 𝒰 P) : Set (SampleSpace 𝒳 𝒰 P M.Rset) :=
  {ω | ∀ t : ℕ, (ω t).2.2.1 ∈ M.admissible (ω t).1}

/-- Definitional formula for `admissibleTraj`. -/
theorem admissibleTraj_def (M : ParametricMDP 𝒳 𝒰 P) :
    admissibleTraj M = {ω | ∀ t : ℕ, (ω t).2.2.1 ∈ M.admissible (ω t).1} := by rfl

/-- Membership characterization for `admissibleTraj`. -/
@[simp, grind =] theorem mem_admissibleTraj (M : ParametricMDP 𝒳 𝒰 P)
    (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    ω ∈ admissibleTraj M ↔ ∀ t : ℕ, (ω t).2.2.1 ∈ M.admissible (ω t).1 := by rfl

/-- The set of admissible infinite trajectories is measurable. -/
theorem measurableSet_admissibleTraj (M : ParametricMDP 𝒳 𝒰 P) :
    MeasurableSet (admissibleTraj M) := by
  rw [show admissibleTraj M = ⋂ t : ℕ, (fun ω : SampleSpace 𝒳 𝒰 P M.Rset ↦
    (stateVar t ω, controlVar t ω)) ⁻¹' M.admissiblePairs by ext ω; simp [admissibleTraj_def]]
  exact MeasurableSet.iInter fun t ↦ M.measurableSet_admissiblePairs_set.preimage
    ((measurable_stateVar t).prodMk (measurable_controlVar t))

/-! ### Posterior rules and admissible randomized policies -/

/-- History-dependent Markov posterior rule over parameters `P` given `H_t`. -/
structure PosteriorRule (M : ParametricMDP 𝒳 𝒰 P) where
  /-- Posterior kernel at each period `t`. -/
  kernel : (t : ℕ) → Kernel (History 𝒳 𝒰 P M.Rset t) P
  /-- Each posterior kernel is a Markov kernel. -/
  isMarkovKernel : ∀ t, IsMarkovKernel (kernel t)

/-- Each kernel of a `PosteriorRule` is a Markov kernel. -/
instance instIsMarkovKernelPosteriorRule {M : ParametricMDP 𝒳 𝒰 P} (π : PosteriorRule M)
    (t : ℕ) : IsMarkovKernel (π.kernel t) := π.isMarkovKernel t

/-- Admissible randomized history-dependent control policy selecting controls in `M.admissible`
almost surely given `(H_t, Θ_t)`. -/
structure RandomizedPolicy (M : ParametricMDP 𝒳 𝒰 P) where
  /-- Policy kernel at each period `t`. -/
  kernel : (t : ℕ) → Kernel (History 𝒳 𝒰 P M.Rset t × P) 𝒰
  /-- Each policy kernel is a Markov kernel. -/
  isMarkovKernel : ∀ t, IsMarkovKernel (kernel t)
  /-- Admissibility: controls lie in `M.admissible h.2` with probability `1`. -/
  admissible_ae : ∀ t h γ, kernel t (h, γ) (M.admissible h.2) = 1

/-- Each kernel of a `RandomizedPolicy` is a Markov kernel. -/
instance instIsMarkovKernelRandomizedPolicy {M : ParametricMDP 𝒳 𝒰 P} (μ : RandomizedPolicy M)
    (t : ℕ) : IsMarkovKernel (μ.kernel t) := μ.isMarkovKernel t

/-- Under a `RandomizedPolicy`, controls drawn at `(h, γ)` lie in `M.admissible h.2` a.s. -/
theorem RandomizedPolicy.ae_mem_admissible {M : ParametricMDP 𝒳 𝒰 P} (μ : RandomizedPolicy M)
    (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) (γ : P) :
    ∀ᵐ u ∂μ.kernel t (h, γ), u ∈ M.admissible h.2 := by
  rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_admissible M h.2)).mpr
    (μ.admissible_ae t h γ)

/-! ### One-period transition kernel -/

section PeriodKernel

variable (M : ParametricMDP 𝒳 𝒰 P) (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)

/-- Projection from `History t × P × 𝒰` to `(X_t, U_t)`. -/
@[fun_prop] theorem measurable_histParamCtrl_to_stateCtrl (t : ℕ) :
    Measurable (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 ↦ (p.1.2, p.2.2)) :=
  measurable_fst.snd.prodMk measurable_snd.snd

/-- Projection from `History t × P × 𝒰 × ↥M.Rset` to `(X_t, U_t)`. -/
@[fun_prop] theorem measurable_histStage3_to_stateCtrl (t : ℕ) :
    Measurable (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 × ↥M.Rset ↦ (p.1.2, p.2.2.1)) :=
  measurable_fst.snd.prodMk measurable_snd.snd.fst

/-- One-period transition kernel from `H_t` to `(Θ_t, U_t, R_t, X_{t+1})`. -/
noncomputable def periodKernel (t : ℕ) :
    Kernel (History 𝒳 𝒰 P M.Rset t) (P × 𝒰 × ↥M.Rset × 𝒳) :=
  ((π.kernel t ⊗ₖ μ.kernel t) ⊗ₖ
    ((M.jointKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × (P × 𝒰) ↦ (p.1.2, p.2.2))
      (measurable_histParamCtrl_to_stateCtrl M t))).map MeasurableEquiv.prodAssoc

/-- Definitional formula for `periodKernel`. -/
theorem periodKernel_def (t : ℕ) :
    periodKernel M π μ θ t = ((π.kernel t ⊗ₖ μ.kernel t) ⊗ₖ
      ((M.jointKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × (P × 𝒰) ↦ (p.1.2, p.2.2))
        (measurable_histParamCtrl_to_stateCtrl M t))).map MeasurableEquiv.prodAssoc := by rfl

/-- `periodKernel` is a Markov kernel at every period `t`. -/
instance instIsMarkovKernelPeriodKernel (t : ℕ) : IsMarkovKernel (periodKernel M π μ θ t) := by
  rw [periodKernel_def]; exact Kernel.IsMarkovKernel.map _ MeasurableEquiv.prodAssoc.measurable

/-- Four-fold iterated Lebesgue integral formula against `periodKernel`. -/
theorem lintegral_periodKernel (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t)
    {g : P × 𝒰 × ↥M.Rset × 𝒳 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂periodKernel M π μ θ t h =
      ∫⁻ γ, ∫⁻ u, ∫⁻ r, ∫⁻ x', g (γ, u, r, x')
        ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u)
        ∂μ.kernel t (h, γ) ∂π.kernel t h := by
  rw [periodKernel_def, Kernel.lintegral_map _ MeasurableEquiv.prodAssoc.measurable _ hg]
  change ∫⁻ p, (g ∘ MeasurableEquiv.prodAssoc) p ∂(((π.kernel t ⊗ₖ μ.kernel t) ⊗ₖ
    ((M.jointKernel θ).comap _ (measurable_histParamCtrl_to_stateCtrl M t))) h) = _
  rw [Kernel.lintegral_compProd _ _ _ (hg.comp MeasurableEquiv.prodAssoc.measurable),
    Kernel.lintegral_compProd]
  · refine lintegral_congr fun γ ↦ lintegral_congr fun u ↦ ?_
    rw [Kernel.lintegral_comap]
    exact M.lintegral_jointKernel θ (h.2, u)
      (hg.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  · exact (hg.comp MeasurableEquiv.prodAssoc.measurable).lintegral_kernel_prod_right''

/-- Bounded strongly measurable functions are integrable against `periodKernel`. -/
theorem integrable_periodKernel_of_bounded {E : Type*} [NormedAddCommGroup E]
    (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) {g : P × 𝒰 × ↥M.Rset × 𝒳 → E}
    (hg : StronglyMeasurable g) (hC : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C) :
    Integrable g (periodKernel M π μ θ t h) := by
  obtain ⟨C, hC⟩ := hC; exact (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ hC)

/-- Four-fold iterated Bochner integral formula against `periodKernel` for bounded strongly
measurable integrands. -/
theorem integral_periodKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) {g : P × 𝒰 × ↥M.Rset × 𝒳 → E}
    (hg : StronglyMeasurable g) (hC : ∃ C : ℝ, ∀ z, ‖g z‖ ≤ C) :
    ∫ z, g z ∂periodKernel M π μ θ t h =
      ∫ γ, ∫ u, ∫ r, ∫ x', g (γ, u, r, x')
        ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u)
        ∂μ.kernel t (h, γ) ∂π.kernel t h := by
  obtain ⟨C, hC⟩ := hC
  let e : (P × 𝒰) × (↥M.Rset × 𝒳) ≃ᵐ P × 𝒰 × ↥M.Rset × 𝒳 := MeasurableEquiv.prodAssoc
  have hint0 : Integrable (fun p : (P × 𝒰) × (↥M.Rset × 𝒳) ↦ g (e p)) (((π.kernel t ⊗ₖ
      μ.kernel t) ⊗ₖ ((M.jointKernel θ).comap (fun q : History 𝒳 𝒰 P M.Rset t × (P × 𝒰) ↦
      (q.1.2, q.2.2)) (measurable_histParamCtrl_to_stateCtrl M t))) h) :=
    (integrable_const C).mono' (hg.comp_measurable e.measurable).aestronglyMeasurable
      (ae_of_all _ fun p ↦ hC (e p))
  rw [periodKernel_def, Kernel.map_apply _ e.measurable, integral_map e.measurable.aemeasurable
      hg.aestronglyMeasurable, ProbabilityTheory.integral_compProd hint0]
  simp_rw [Kernel.comap_apply]
  have hint1 : Integrable (fun p : P × 𝒰 ↦ ∫ z : ↥M.Rset × 𝒳,
      g (p.1, p.2, z.1, z.2) ∂M.jointKernel θ (h.2, p.2)) ((π.kernel t ⊗ₖ μ.kernel t) h) := by
    refine (integrable_const C).mono' hint0.integral_compProd.aestronglyMeasurable
      (ae_of_all _ fun p ↦ (norm_integral_le_integral_norm _).trans ?_)
    calc ∫ z : ↥M.Rset × 𝒳, ‖g (p.1, p.2, z.1, z.2)‖ ∂M.jointKernel θ (h.2, p.2)
        ≤ ∫ _ : ↥M.Rset × 𝒳, C ∂M.jointKernel θ (h.2, p.2) := integral_mono
          ((integrable_const C).mono' ((hg.comp_measurable (measurable_const.prodMk
            (measurable_const.prodMk measurable_id))).norm).aestronglyMeasurable
            (ae_of_all _ fun z ↦ by simpa using hC _)) (integrable_const C) (fun z ↦ hC _)
      _ = C := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  change ∫ x : P × 𝒰, ∫ y : ↥M.Rset × 𝒳, g (x.1, x.2, y.1, y.2) ∂M.jointKernel θ (h.2, x.2)
      ∂((π.kernel t ⊗ₖ μ.kernel t) h) = _
  rw [ProbabilityTheory.integral_compProd hint1]
  refine integral_congr_ae (ae_of_all _ fun γ ↦ integral_congr_ae (ae_of_all _ fun u ↦ ?_))
  dsimp only; rw [M.jointKernel_apply_eq_prod]
  exact MeasureTheory.integral_prod _ ((integrable_const C).mono' (hg.comp_measurable
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    (ae_of_all _ fun z ↦ hC _))

/-- Four-fold iterated Bochner integral formula against `periodKernel` for bounded measurable
real-valued integrands. -/
theorem integral_periodKernel_real (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t)
    {g : P × 𝒰 × ↥M.Rset × 𝒳 → ℝ} (hg : Measurable g) (hC : ∃ C : ℝ, ∀ z, |g z| ≤ C) :
    ∫ z, g z ∂periodKernel M π μ θ t h =
      ∫ γ, ∫ u, ∫ r, ∫ x', g (γ, u, r, x')
        ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u)
        ∂μ.kernel t (h, γ) ∂π.kernel t h :=
  integral_periodKernel M π μ θ t h hg.stronglyMeasurable hC

end PeriodKernel

end ModelPrimitives

/-! ### Ionescu-Tulcea path measure and regular conditional kernel -/

section CanonicalConstruction

private def StepCoord.{u₁, u₂, u₃} (𝒳 : Type u₁) (𝒰 : Type u₂) (P : Type u₃) (Rset : Set ℝ) :
    ℕ → Type (max u₁ u₂ u₃)
  | 0 => ULift.{max u₂ u₃, u₁} 𝒳 | _ + 1 => P × 𝒰 × ↥Rset × 𝒳

private instance instMeasurableSpaceStepCoord.{u₁, u₂, u₃}
    {𝒳 : Type u₁} {𝒰 : Type u₂} {P : Type u₃} {Rset : Set ℝ}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace P] (n : ℕ) :
    MeasurableSpace (StepCoord.{u₁, u₂, u₃} 𝒳 𝒰 P Rset n) := by
  cases n with
  | zero => exact inferInstanceAs (MeasurableSpace (ULift.{max u₂ u₃, u₁} 𝒳))
  | succ _ => exact inferInstanceAs (MeasurableSpace (P × 𝒰 × ↥Rset × 𝒳))

private def stepState.{u₁, u₂, u₃} {𝒳 : Type u₁} {𝒰 : Type u₂} {P : Type u₃} {Rset : Set ℝ} :
    (n : ℕ) → StepCoord.{u₁, u₂, u₃} 𝒳 𝒰 P Rset n → 𝒳
  | 0, x => x.down | _ + 1, p => p.2.2.2

private lemma measurable_stepState.{u₁, u₂, u₃}
    {𝒳 : Type u₁} {𝒰 : Type u₂} {P : Type u₃} {Rset : Set ℝ}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace P] (n : ℕ) :
    Measurable (stepState.{u₁, u₂, u₃} (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := Rset) n) := by
  cases n with | zero => exact measurable_down | succ _ => exact measurable_snd.snd.snd

private def stepEquiv.{u₁, u₂, u₃} {𝒳 : Type u₁} {𝒰 : Type u₂} {P : Type u₃} {Rset : Set ℝ}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace P] :
    (Π n, StepCoord.{u₁, u₂, u₃} 𝒳 𝒰 P Rset n) ≃ᵐ SampleSpace 𝒳 𝒰 P Rset where
  toFun z t := (stepState t (z t), (z (t + 1)).1, (z (t + 1)).2.1, (z (t + 1)).2.2.1)
  invFun ω | 0 => ULift.up (ω 0).1 | k + 1 => ((ω k).2.1, (ω k).2.2.1, (ω k).2.2.2, (ω (k + 1)).1)
  left_inv z := funext fun n ↦ by cases n <;> rfl
  right_inv ω := funext fun t ↦ by cases t <;> rfl
  measurable_toFun := .of_eval fun t ↦
    ((measurable_stepState t).comp (measurable_pi_apply t)).prodMk
      ((measurable_fst.comp (measurable_pi_apply (t + 1))).prodMk ((measurable_fst.comp
        (measurable_snd.comp (measurable_pi_apply (t + 1)))).prodMk (measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply (t + 1)))))))
  measurable_invFun := .of_eval fun n ↦ by
    cases n with
    | zero => exact measurable_up.comp (measurable_fst.comp (measurable_pi_apply 0))
    | succ k =>
      exact (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply k))).prodMk
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_pi_apply k)))).prodMk ((measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp (measurable_pi_apply k)))).prodMk
          (measurable_fst.comp (measurable_pi_apply (k + 1)))))

private def histState {𝒳 𝒰 P : Type*} {Rset : Set ℝ} (t : ℕ)
    (h : History 𝒳 𝒰 P Rset t) (n : ℕ) : 𝒳 := if hn : n < t then (h.1 ⟨n, hn⟩).1 else h.2

private lemma measurable_histState {𝒳 𝒰 P : Type*} {Rset : Set ℝ}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace P] (t n : ℕ) :
    Measurable (fun h : History 𝒳 𝒰 P Rset t ↦ histState t h n) := by
  by_cases hn : n < t
  · rw [show (fun h : History 𝒳 𝒰 P Rset t ↦ histState t h n) = fun h ↦ (h.1 ⟨n, hn⟩).1 from
      funext fun h ↦ by simp [histState, hn]]
    exact measurable_fst.comp ((measurable_pi_apply (⟨n, hn⟩ : Fin t)).comp measurable_fst)
  · rw [show (fun h : History 𝒳 𝒰 P Rset t ↦ histState t h n) = Prod.snd from
      funext fun h ↦ by simp [histState, hn]]; exact measurable_snd

private def histEquivFun.{u₁, u₂, u₃} {𝒳 : Type u₁} {𝒰 : Type u₂} {P : Type u₃} {Rset : Set ℝ}
    (t : ℕ) (z : Π i : Finset.Iic t, StepCoord.{u₁, u₂, u₃} 𝒳 𝒰 P Rset i.1) :
    History 𝒳 𝒰 P Rset t :=
  (fun j : Fin t ↦ (stepState j.1 (z ⟨j.1, Finset.mem_Iic.2 j.isLt.le⟩),
      (z ⟨j.1 + 1, Finset.mem_Iic.2 j.isLt⟩).1, (z ⟨j.1 + 1, Finset.mem_Iic.2 j.isLt⟩).2.1,
      (z ⟨j.1 + 1, Finset.mem_Iic.2 j.isLt⟩).2.2.1),
    stepState t (z ⟨t, Finset.mem_Iic.2 le_rfl⟩))

private def histEquivInv.{u₁, u₂, u₃} {𝒳 : Type u₁} {𝒰 : Type u₂} {P : Type u₃} {Rset : Set ℝ}
    (t : ℕ) (h : History 𝒳 𝒰 P Rset t) : (i : Finset.Iic t) → StepCoord.{u₁, u₂, u₃} 𝒳 𝒰 P Rset i.1
  | ⟨0, _⟩ => ULift.up (histState t h 0)
  | ⟨k + 1, hk⟩ => have hkt : k < t := Finset.mem_Iic.1 hk
      ((h.1 ⟨k, hkt⟩).2.1, (h.1 ⟨k, hkt⟩).2.2.1, (h.1 ⟨k, hkt⟩).2.2.2, histState t h (k + 1))

private lemma histState_histEquivFun.{u₁, u₂, u₃} {𝒳 : Type u₁} {𝒰 : Type u₂} {P : Type u₃}
    {Rset : Set ℝ} {t n : ℕ} (hn : n ≤ t)
    (z : Π i : Finset.Iic t, StepCoord.{u₁, u₂, u₃} 𝒳 𝒰 P Rset i.1) :
    histState t (histEquivFun t z) n = stepState n (z ⟨n, Finset.mem_Iic.2 hn⟩) := by
  by_cases hnt : n < t <;> simp [histState, hnt, histEquivFun]
  obtain rfl : t = n := Nat.le_antisymm (Nat.not_lt.mp hnt) hn; rfl

private def histEquiv.{u₁, u₂, u₃} {𝒳 : Type u₁} {𝒰 : Type u₂} {P : Type u₃} {Rset : Set ℝ}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace P] (t : ℕ) :
    (Π i : Finset.Iic t, StepCoord.{u₁, u₂, u₃} 𝒳 𝒰 P Rset i.1) ≃ᵐ History 𝒳 𝒰 P Rset t where
  toFun := histEquivFun t
  invFun := histEquivInv t
  left_inv z := funext fun ⟨n, hn⟩ ↦ by
    cases n with
    | zero => dsimp [histEquivInv]; rw [histState_histEquivFun (Finset.mem_Iic.1 hn)]; rfl
    | succ k =>
      dsimp [histEquivInv]; have hs := histState_histEquivFun (Finset.mem_Iic.1 hn) z
      dsimp [stepState] at hs; rw [hs]; rfl
  right_inv h := Prod.ext (funext fun ⟨k, hk⟩ ↦ by
    have hs : stepState k (histEquivInv.{u₁, u₂, u₃} t h ⟨k, Finset.mem_Iic.2 hk.le⟩) =
        histState t h k := by cases k <;> rfl
    have hs' : histState t h k = (h.1 ⟨k, hk⟩).1 := by simp [histState, hk]
    dsimp [histEquivFun]; rw [hs, hs']; rfl) (by
    have hs : stepState t (histEquivInv.{u₁, u₂, u₃} t h ⟨t, Finset.mem_Iic.2 le_rfl⟩) =
        histState t h t := by cases t <;> rfl
    dsimp [histEquivFun]; rw [hs]; simp [histState])
  measurable_toFun := by
    refine Measurable.prodMk
      (Measurable.of_eval (X := fun _ : Fin t ↦ Stage 𝒳 𝒰 P Rset) fun j ↦ ?_)
      ((measurable_stepState t).comp (measurable_pi_apply (⟨t, Finset.mem_Iic.2 le_rfl⟩ :
        Finset.Iic t)))
    have h0 : Measurable (fun c : Π i : Finset.Iic t, StepCoord 𝒳 𝒰 P Rset i.1 ↦
        c ⟨j.1, Finset.mem_Iic.2 j.isLt.le⟩) := measurable_pi_apply _
    have h1 : Measurable (fun c : Π i : Finset.Iic t, StepCoord 𝒳 𝒰 P Rset i.1 ↦
        c ⟨j.1 + 1, Finset.mem_Iic.2 j.isLt⟩) := measurable_pi_apply _
    exact ((measurable_stepState j.1).comp h0).prodMk ((measurable_fst.comp h1).prodMk
      ((measurable_fst.comp (measurable_snd.comp h1)).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp h1)))))
  measurable_invFun := .of_eval fun ⟨n, hn⟩ ↦ by
    cases n with
    | zero => exact measurable_up.comp (measurable_histState t 0)
    | succ k =>
      have hk : Measurable (fun h : History 𝒳 𝒰 P Rset t ↦ h.1 ⟨k, Finset.mem_Iic.1 hn⟩) :=
        (measurable_pi_apply (⟨k, Finset.mem_Iic.1 hn⟩ : Fin t)).comp measurable_fst
      exact (measurable_fst.comp (measurable_snd.comp hk)).prodMk ((measurable_fst.comp
        (measurable_snd.comp (measurable_snd.comp hk))).prodMk ((measurable_snd.comp
          (measurable_snd.comp (measurable_snd.comp hk))).prodMk (measurable_histState t (k + 1))))

private lemma historyProj_stepEquiv.{u₁, u₂, u₃} {𝒳 : Type u₁} {𝒰 : Type u₂} {P : Type u₃}
    {Rset : Set ℝ} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace P]
    (t : ℕ) (z : Π n, StepCoord.{u₁, u₂, u₃} 𝒳 𝒰 P Rset n) :
    historyProj t (stepEquiv z) = histEquiv t (Preorder.frestrictLe t z) :=
  Prod.ext (funext fun _ ↦ rfl) rfl

private lemma frestrictLe_comp_stepEquiv_symm.{u₁, u₂, u₃} {𝒳 : Type u₁} {𝒰 : Type u₂}
    {P : Type u₃} {Rset : Set ℝ} [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace P]
    (k : ℕ) :
    Preorder.frestrictLe (π := StepCoord.{u₁, u₂, u₃} 𝒳 𝒰 P Rset) k ∘ stepEquiv.symm =
      (histEquiv k).symm ∘ historyProj k := by
  funext ω; apply (histEquiv k).injective
  rw [Function.comp_apply, Function.comp_apply, MeasurableEquiv.apply_symm_apply,
    ← historyProj_stepEquiv, MeasurableEquiv.apply_symm_apply]

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P) (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)

private noncomputable def stepKernels (t : ℕ) :
    Kernel (Π i : Finset.Iic t, StepCoord 𝒳 𝒰 P M.Rset i.1) (StepCoord 𝒳 𝒰 P M.Rset (t + 1)) :=
  (periodKernel M π μ θ t).comap (histEquiv t) (histEquiv t).measurable

private instance instIsMarkovKernelStepKernels (t : ℕ) :
    IsMarkovKernel (stepKernels M π μ θ t) :=
  Kernel.IsMarkovKernel.comap (periodKernel M π μ θ t) (histEquiv t).measurable

/-- Regular conditional trajectory kernel `ℙ_{h_t}^{μ,θ}` on `SampleSpace` given a period-`t`
history `h : History 𝒳 𝒰 P M.Rset t`, constructed via the Ionescu-Tulcea theorem. -/
noncomputable def trajFromHistory (t : ℕ) :
    Kernel (History 𝒳 𝒰 P M.Rset t) (SampleSpace 𝒳 𝒰 P M.Rset) :=
  ((ProbabilityTheory.Kernel.traj (stepKernels M π μ θ) t).comap
    (histEquiv t).symm (histEquiv t).symm.measurable).map stepEquiv

/-- Canonical Ionescu-Tulcea probability measure `ℙ_{x₀}^{μ,θ}` on `SampleSpace` starting from
initial state `x₀` under posterior rule `π`, policy `μ`, and true parameter `θ`. -/
noncomputable def trajMeasure (x₀ : 𝒳) : Measure (SampleSpace 𝒳 𝒰 P M.Rset) :=
  trajFromHistory M π μ θ 0 (Fin.elim0, x₀)

/-- `trajFromHistory` is a Markov kernel at every period `t`. -/
instance instIsMarkovKernelTrajFromHistory (t : ℕ) :
    IsMarkovKernel (trajFromHistory M π μ θ t) := by
  rw [trajFromHistory]; exact Kernel.IsMarkovKernel.map _ stepEquiv.measurable

/-- `trajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureTrajMeasure (x₀ : 𝒳) :
    IsProbabilityMeasure (trajMeasure M π μ θ x₀) := by rw [trajMeasure]; infer_instance

/-- At `t = 0`, `trajFromHistory` evaluated at `(Fin.elim0, x₀)` equals `trajMeasure x₀`. -/
theorem trajFromHistory_zero_apply (x₀ : 𝒳) :
    trajFromHistory M π μ θ 0 (Fin.elim0, x₀) = trajMeasure M π μ θ x₀ := by rfl

/-- At `t = 0`, `trajFromHistory` at any `h : History 𝒳 𝒰 P M.Rset 0` equals
`trajMeasure h.2`. -/
theorem trajFromHistory_zero_apply' (h : History 𝒳 𝒰 P M.Rset 0) :
    trajFromHistory M π μ θ 0 h = trajMeasure M π μ θ h.2 := by
  rw [show h = (Fin.elim0, h.2) from Prod.ext (funext fun j ↦ Fin.elim0 j) rfl]
  exact trajFromHistory_zero_apply M π μ θ h.2

/-- Pushing `trajFromHistory t h` forward along `historyProj t` yields `Measure.dirac h`. -/
theorem trajFromHistory_historyProj_eq_dirac (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) :
    (trajFromHistory M π μ θ t h).map (historyProj t) = Measure.dirac h := by
  rw [trajFromHistory, Kernel.map_apply _ stepEquiv.measurable, Kernel.comap_apply, Measure.map_map
      (measurable_historyProj t) stepEquiv.measurable, show historyProj t ∘ stepEquiv = histEquiv t
      ∘ Preorder.frestrictLe t from funext (historyProj_stepEquiv t), ← Measure.map_map
      (histEquiv t).measurable (Preorder.measurable_frestrictLe t),
    Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply, Measure.map_dirac'
      (histEquiv t).measurable, MeasurableEquiv.apply_symm_apply]

/-- Almost surely under `trajFromHistory t h`, `historyProj t ω = h`. -/
theorem trajFromHistory_historyProj_ae (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) :
    ∀ᵐ ω ∂trajFromHistory M π μ θ t h, historyProj t ω = h := by
  rw [ae_iff]; change (trajFromHistory M π μ θ t h) (historyProj t ⁻¹' ({h}ᶜ : Set _)) = 0
  rw [← Measure.map_apply (measurable_historyProj t) (measurableSet_singleton h).compl,
    trajFromHistory_historyProj_eq_dirac, Measure.dirac_apply' _ (measurableSet_singleton h).compl]
  simp

/-- Almost surely under `trajFromHistory t h`, `stateVar t ω = h.2`. -/
theorem trajFromHistory_stateVar_ae (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) :
    ∀ᵐ ω ∂trajFromHistory M π μ θ t h, stateVar t ω = h.2 := by
  filter_upwards [trajFromHistory_historyProj_ae M π μ θ t h] with ω hω
  rw [← historyProj_eq_snd t ω, hω]

/-! ### Prefix step law, conditional laws (a)-(f), and uniqueness -/

private def stepTuple (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    History 𝒳 𝒰 P M.Rset t × (P × 𝒰 × ↥M.Rset × 𝒳) :=
  (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)

@[fun_prop] private lemma measurable_stepTuple (t : ℕ) : Measurable (stepTuple (M := M) t) :=
  (measurable_historyProj t).prodMk ((measurable_paramVar t).prodMk
    ((measurable_controlVar t).prodMk ((measurable_rewardVar t).prodMk
      (measurable_stateVar (t + 1)))))

private lemma compProd_comap_equiv_map {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure α) [SFinite ν] (κ : Kernel β γ) [IsSFiniteKernel κ]
    (e : α ≃ᵐ β) : (ν ⊗ₘ κ.comap e e.measurable).map (Prod.map e id) = ν.map e ⊗ₘ κ := by
  ext s hs; rw [Measure.map_apply (e.measurable.prodMap measurable_id) hs, Measure.compProd_apply
      (hs.preimage (e.measurable.prodMap measurable_id)), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) e.measurable]; rfl

/-- One-step prefix `compProd` law under `trajFromHistory M π μ θ n h` for all `n ≤ t`. -/
theorem map_historyProj_step_trajFromHistory {n t : ℕ} (hnt : n ≤ t)
    (h : History 𝒳 𝒰 P M.Rset n) :
    (trajFromHistory M π μ θ n h).map (fun ω ↦
        (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)) =
      (trajFromHistory M π μ θ n h).map (historyProj t) ⊗ₘ periodKernel M π μ θ t := by
  let z₀ := (histEquiv (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := M.Rset) n).symm h
  let ι : StepCoord 𝒳 𝒰 P M.Rset (t + 1) → P × 𝒰 × ↥M.Rset × 𝒳 := id
  have hι : Measurable ι := measurable_id
  have hmap : stepTuple (M := M) t ∘ stepEquiv =
      Prod.map (histEquiv t) ι ∘ fun z ↦ (Preorder.frestrictLe t z, z (t + 1)) := by
    funext z; exact Prod.ext (historyProj_stepEquiv t z) rfl
  have hproj : ((Kernel.traj (stepKernels M π μ θ) n z₀).map stepEquiv).map (historyProj t) =
      (Kernel.partialTraj (stepKernels M π μ θ) n t z₀).map (histEquiv t) := by
    rw [Measure.map_map (measurable_historyProj t) stepEquiv.measurable,
      show historyProj t ∘ stepEquiv = histEquiv t ∘ Preorder.frestrictLe t from
        funext (historyProj_stepEquiv t), ← Measure.map_map (histEquiv t).measurable
        (Preorder.measurable_frestrictLe t), Kernel.traj_map_frestrictLe_apply]
  change (trajFromHistory M π μ θ n h).map (stepTuple (M := M) t) = _
  rw [trajFromHistory, Kernel.map_apply _ stepEquiv.measurable, Kernel.comap_apply, Measure.map_map
      (measurable_stepTuple M t) stepEquiv.measurable, hmap, ← Measure.map_map ((histEquiv
      t).measurable.prodMap hι) ((Preorder.measurable_frestrictLe t).prodMk (measurable_pi_apply
      (t + 1))), ← Kernel.partialTraj_compProd_eq_map_traj (κ := stepKernels M π μ θ) hnt, hproj,
    show stepKernels M π μ θ t = (periodKernel M π μ θ t).comap (histEquiv t)
      (histEquiv t).measurable from rfl]
  exact compProd_comap_equiv_map (Kernel.partialTraj (stepKernels M π μ θ) n t z₀)
    (periodKernel M π μ θ t) (histEquiv t)

/-- One-step prefix `compProd` law under `trajMeasure M π μ θ x₀` for every period `t`. -/
theorem map_historyProj_step_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    (trajMeasure M π μ θ x₀).map (fun ω ↦
        (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)) =
      (trajMeasure M π μ θ x₀).map (historyProj t) ⊗ₘ periodKernel M π μ θ t :=
  map_historyProj_step_trajFromHistory M π μ θ (Nat.zero_le t) (Fin.elim0, x₀)

private lemma hasCondDistrib_step_of_eq {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)}
    {t : ℕ} (hstep : Q.map (fun ω ↦
      (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)) =
      Q.map (historyProj t) ⊗ₘ periodKernel M π μ θ t) :
    HasCondDistrib (fun ω ↦ (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω))
      (historyProj t) (periodKernel M π μ θ t) Q := ⟨by fun_prop, hstep⟩

private lemma periodKernel_map_fst (t : ℕ) :
    (periodKernel M π μ θ t).map Prod.fst = π.kernel t := by
  rw [periodKernel_def, ← Kernel.map_comp_right _ MeasurableEquiv.prodAssoc.measurable
    measurable_fst, show Prod.fst ∘ (MeasurableEquiv.prodAssoc :
      (P × 𝒰) × (↥M.Rset × 𝒳) ≃ᵐ P × 𝒰 × ↥M.Rset × 𝒳) = Prod.fst ∘ Prod.fst from rfl,
    Kernel.map_comp_right _ measurable_fst measurable_fst]
  simp_rw [← Kernel.fst_eq, Kernel.fst_compProd]

private lemma periodKernel_map_paramCtrl (t : ℕ) :
    (periodKernel M π μ θ t).map (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦ (z.1, z.2.1)) =
      π.kernel t ⊗ₖ μ.kernel t := by
  rw [periodKernel_def, ← Kernel.map_comp_right _ MeasurableEquiv.prodAssoc.measurable
    (measurable_fst.prodMk measurable_snd.fst), show (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦
      (z.1, z.2.1)) ∘ (MeasurableEquiv.prodAssoc :
      (P × 𝒰) × (↥M.Rset × 𝒳) ≃ᵐ P × 𝒰 × ↥M.Rset × 𝒳) = Prod.fst from rfl,
    ← Kernel.fst_eq, Kernel.fst_compProd]

private lemma periodKernel_map_paramCtrlReward (t : ℕ) :
    (periodKernel M π μ θ t).map (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦ ((z.1, z.2.1), z.2.2.1)) =
      (π.kernel t ⊗ₖ μ.kernel t) ⊗ₖ
        ((M.rewardKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × (P × 𝒰) ↦ (p.1.2, p.2.2))
          (measurable_histParamCtrl_to_stateCtrl M t)) := by
  rw [periodKernel_def, ← Kernel.map_comp_right _ MeasurableEquiv.prodAssoc.measurable
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.fst),
    show (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦ ((z.1, z.2.1), z.2.2.1)) ∘
      (MeasurableEquiv.prodAssoc : (P × 𝒰) × (↥M.Rset × 𝒳) ≃ᵐ P × 𝒰 × ↥M.Rset × 𝒳) =
      Prod.map id Prod.fst from rfl]
  ext h s hs; rw [Kernel.map_apply' _ (measurable_id.prodMap measurable_fst) _ hs,
    Kernel.compProd_apply (hs.preimage (measurable_id.prodMap measurable_fst)),
    Kernel.compProd_apply hs]
  refine lintegral_congr fun p ↦ ?_
  rw [Kernel.comap_apply, Kernel.comap_apply,
    show Prod.mk p ⁻¹' (Prod.map id Prod.fst ⁻¹' s) = Prod.fst ⁻¹' (Prod.mk p ⁻¹' s) from rfl,
    ← Measure.map_apply measurable_fst (measurable_prodMk_left hs), M.jointKernel_apply_eq_prod,
    ← Measure.fst, Measure.fst_prod]

private lemma periodKernel_eq_compProd_transition (t : ℕ) :
    (periodKernel M π μ θ t).map
        (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦ ((z.1, z.2.1, z.2.2.1), z.2.2.2)) =
      ((π.kernel t ⊗ₖ μ.kernel t) ⊗ₖ
        ((M.rewardKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × (P × 𝒰) ↦ (p.1.2, p.2.2))
          (measurable_histParamCtrl_to_stateCtrl M t))).map MeasurableEquiv.prodAssoc ⊗ₖ
        ((M.transitionKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × (P × 𝒰 × ↥M.Rset) ↦
          (p.1.2, p.2.2.1)) (measurable_histStage3_to_stateCtrl M t)) := by
  let e : ((P × 𝒰) × ↥M.Rset) ≃ᵐ (P × 𝒰 × ↥M.Rset) := MeasurableEquiv.prodAssoc
  let f : P × 𝒰 × ↥M.Rset × 𝒳 → (P × 𝒰 × ↥M.Rset) × 𝒳 :=
    fun z ↦ ((z.1, z.2.1, z.2.2.1), z.2.2.2)
  have hf : Measurable f := (measurable_fst.prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd
  ext h s hs; rw [Kernel.map_apply' _ hf _ hs, Kernel.compProd_apply hs,
    ← lintegral_indicator_one (hf hs)]
  change ∫⁻ a, (f ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂periodKernel M π μ θ t h = _
  rw [lintegral_periodKernel M π μ θ t h (measurable_const.indicator (hf hs))]
  let tkerH : Kernel (P × 𝒰 × ↥M.Rset) 𝒳 := ((M.transitionKernel θ).comap
    (fun p : History 𝒳 𝒰 P M.Rset t × (P × 𝒰 × ↥M.Rset) ↦ (p.1.2, p.2.2.1))
    (measurable_histStage3_to_stateCtrl M t)).comap (Prod.mk h) measurable_prodMk_left
  have hmeas : Measurable (fun b : P × 𝒰 × ↥M.Rset ↦ tkerH b (Prod.mk b ⁻¹' s)) :=
    Kernel.measurable_kernel_prodMk_left hs
  have hmeas_e : Measurable (fun a : (P × 𝒰) × ↥M.Rset ↦ tkerH (e a) (Prod.mk (e a) ⁻¹' s)) :=
    hmeas.comp e.measurable
  change _ = ∫⁻ b, tkerH b (Prod.mk b ⁻¹' s) ∂(((π.kernel t ⊗ₖ μ.kernel t) ⊗ₖ
    ((M.rewardKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × (P × 𝒰) ↦ (p.1.2, p.2.2))
      (measurable_histParamCtrl_to_stateCtrl M t))).map e h)
  rw [Kernel.lintegral_map _ e.measurable _ hmeas, Kernel.lintegral_compProd _ _ _ hmeas_e,
    Kernel.lintegral_compProd _ _ _ hmeas_e.lintegral_kernel_prod_right'']
  refine lintegral_congr fun γ ↦ lintegral_congr fun u ↦ ?_
  rw [Kernel.lintegral_comap]; refine lintegral_congr fun r ↦ ?_
  change _ = tkerH (γ, u, r) (Prod.mk (γ, u, r) ⁻¹' s)
  simp only [tkerH, Kernel.comap_apply]; rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
  rfl

private lemma hasCondDistrib_paramVar_of_step {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)}
    [IsProbabilityMeasure Q] {t : ℕ} (hstep : HasCondDistrib (fun ω ↦ (paramVar t ω,
      controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)) (historyProj t)
      (periodKernel M π μ θ t) Q) : HasCondDistrib (paramVar t) (historyProj t) (π.kernel t) Q := by
  have h := hstep.comp_left measurable_fst; rwa [periodKernel_map_fst M π μ θ t] at h

private lemma hasCondDistrib_controlVar_of_step {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)}
    [IsProbabilityMeasure Q] {t : ℕ} (hstep : HasCondDistrib (fun ω ↦ (paramVar t ω,
      controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)) (historyProj t)
      (periodKernel M π μ θ t) Q) :
    HasCondDistrib (controlVar t) (fun ω ↦ (historyProj t ω, paramVar t ω)) (μ.kernel t) Q := by
  have h := hstep.comp_left (measurable_fst.prodMk measurable_snd.fst)
  rw [periodKernel_map_paramCtrl M π μ θ t] at h; exact h.of_compProd

private lemma hasCondDistrib_rewardVar_of_step {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)}
    [IsProbabilityMeasure Q] {t : ℕ} (hstep : HasCondDistrib (fun ω ↦ (paramVar t ω,
      controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)) (historyProj t)
      (periodKernel M π μ θ t) Q) :
    HasCondDistrib (rewardVar t) (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω))
      ((M.rewardKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 ↦ (p.1.2, p.2.2))
        (measurable_histParamCtrl_to_stateCtrl M t)) Q := by
  have h := hstep.comp_left
    ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.fst)
  rw [periodKernel_map_paramCtrlReward M π μ θ t] at h; exact h.of_compProd

private lemma hasCondDistrib_stateVar_succ_of_step {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)}
    [IsProbabilityMeasure Q] {t : ℕ} (hstep : HasCondDistrib (fun ω ↦ (paramVar t ω,
      controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)) (historyProj t)
      (periodKernel M π μ θ t) Q) :
    HasCondDistrib (stateVar (t + 1))
      (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω))
      ((M.transitionKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 × ↥M.Rset ↦
        (p.1.2, p.2.2.1)) (measurable_histStage3_to_stateCtrl M t)) Q := by
  have h := hstep.comp_left ((measurable_fst.prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd)
  rw [periodKernel_eq_compProd_transition M π μ θ t] at h; exact h.of_compProd

/-- Property (a): `trajMeasure M π μ θ x₀` assigns probability `1` to `admissibleTraj M`. -/
theorem trajMeasure_admissibleTraj_eq_one (x₀ : 𝒳) :
    trajMeasure M π μ θ x₀ (admissibleTraj M) = 1 := by
  let admSet : ℕ → Set (SampleSpace 𝒳 𝒰 P M.Rset) := fun t ↦
    (fun ω ↦ (stateVar t ω, controlVar t ω)) ⁻¹' M.admissiblePairs
  have hAdm : ∀ t, MeasurableSet (admSet t) := fun t ↦ M.measurableSet_admissiblePairs_set.preimage
    ((measurable_stateVar t).prodMk (measurable_controlVar t))
  rw [show admissibleTraj M = ⋂ t, admSet t by ext ω; simp [admSet, admissibleTraj_def]]
  refine (prob_compl_eq_zero_iff (MeasurableSet.iInter hAdm)).mp ?_
  rw [Set.compl_iInter, measure_iUnion_null_iff]; intro t
  let S : Set (History 𝒳 𝒰 P M.Rset t × (P × 𝒰 × ↥M.Rset × 𝒳)) :=
    (fun p ↦ (p.1.2, p.2.2.1)) ⁻¹' M.admissiblePairs
  have hS : MeasurableSet S :=
    M.measurableSet_admissiblePairs_set.preimage (measurable_fst.snd.prodMk measurable_snd.snd.fst)
  refine (prob_compl_eq_zero_iff (hAdm t)).mpr ?_
  change (trajMeasure M π μ θ x₀) (stepTuple M t ⁻¹' S) = 1
  rw [← Measure.map_apply (measurable_stepTuple M t) hS, show (trajMeasure M π μ θ x₀).map
      (stepTuple M t) = (trajMeasure M π μ θ x₀).map (historyProj t) ⊗ₘ
      periodKernel M π μ θ t from map_historyProj_step_trajMeasure M π μ θ x₀ t,
    Measure.compProd_apply hS]
  have hinner : ∀ h : History 𝒳 𝒰 P M.Rset t, periodKernel M π μ θ t h (Prod.mk h ⁻¹' S) = 1 := by
    intro h; rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
    change ∫⁻ a, (Prod.mk h ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) a ∂periodKernel M π μ θ t h = 1
    rw [lintegral_periodKernel M π μ θ t h (measurable_const.indicator (measurable_prodMk_left hS)),
      show Prod.mk h ⁻¹' S = (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦ z.2.1) ⁻¹' M.admissible h.2 by
        ext ⟨γ, u, r, x'⟩; simp [S]]
    have hu : ∀ γ, ∫⁻ u, (M.admissible h.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u ∂μ.kernel t (h, γ) =
        1 := fun γ ↦ by
      change ∫⁻ u, (M.admissible h.2).indicator 1 u ∂μ.kernel t (h, γ) = 1
      rw [lintegral_indicator_one (measurableSet_admissible M h.2), μ.admissible_ae t h γ]
    simp_rw [show ∀ γ u r x', ((fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦ z.2.1) ⁻¹' M.admissible h.2).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) (γ, u, r, x') = (M.admissible h.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) u
      from fun _ _ _ _ ↦ rfl, lintegral_const, measure_univ, mul_one, hu, lintegral_const,
      measure_univ, mul_one]
  simp_rw [hinner, lintegral_const, measure_univ, mul_one]

/-- Property (a), almost-sure form: trajectories under `trajMeasure` are almost surely
admissible at every period `t`. -/
theorem ae_admissibleTraj (x₀ : 𝒳) : ∀ᵐ ω ∂trajMeasure M π μ θ x₀, ω ∈ admissibleTraj M := by
  rw [ae_iff]; exact (prob_compl_eq_zero_iff (measurableSet_admissibleTraj M)).mpr
    (trajMeasure_admissibleTraj_eq_one M π μ θ x₀)

/-- Property (b): under `trajMeasure M π μ θ x₀`, `X_0 = x₀` with probability `1`. -/
theorem trajMeasure_stateVar_zero_eq_one (x₀ : 𝒳) :
    trajMeasure M π μ θ x₀ {ω | stateVar 0 ω = x₀} = 1 :=
  (prob_compl_eq_zero_iff ((measurable_stateVar 0) (measurableSet_singleton x₀))).mp
    (ae_iff.mp (trajFromHistory_stateVar_ae M π μ θ 0 (Fin.elim0, x₀)))

/-- Property (b), almost-sure form: `stateVar 0 ω = x₀` almost surely under `trajMeasure`. -/
theorem ae_stateVar_zero (x₀ : 𝒳) : ∀ᵐ ω ∂trajMeasure M π μ θ x₀, stateVar 0 ω = x₀ := by
  rw [ae_iff]; exact (prob_compl_eq_zero_iff ((measurable_stateVar 0)
    (measurableSet_singleton x₀))).mpr (trajMeasure_stateVar_zero_eq_one M π μ θ x₀)

/-- Property (c): regular conditional distribution of `Θ_t` given `H_t` under `trajMeasure`. -/
theorem condDistrib_paramVar_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    condDistrib (paramVar t) (historyProj t) (trajMeasure M π μ θ x₀)
      =ᵐ[(trajMeasure M π μ θ x₀).map (historyProj t)] π.kernel t :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (measurable_historyProj t)
    (measurable_paramVar t) (hasCondDistrib_paramVar_of_step M π μ θ
      (hasCondDistrib_step_of_eq M π μ θ (map_historyProj_step_trajMeasure M π μ θ x₀ t))).map_eq

/-- Property (d): regular conditional distribution of `U_t` given `(H_t, Θ_t)` under
`trajMeasure`. -/
theorem condDistrib_controlVar_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    @condDistrib _ _ 𝒰 _ _ M.nonempty_control _ _ (controlVar t)
        (fun ω ↦ (historyProj t ω, paramVar t ω)) (trajMeasure M π μ θ x₀) inferInstance
      =ᵐ[(trajMeasure M π μ θ x₀).map (fun ω ↦ (historyProj t ω, paramVar t ω))] μ.kernel t := by
  have := M.nonempty_control
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    ((measurable_historyProj t).prodMk (measurable_paramVar t)) (measurable_controlVar t)
    (hasCondDistrib_controlVar_of_step M π μ θ
      (hasCondDistrib_step_of_eq M π μ θ (map_historyProj_step_trajMeasure M π μ θ x₀ t))).map_eq

/-- Property (e): regular conditional distribution of `R_t` given `(H_t, Θ_t, U_t)` under
`trajMeasure`. -/
theorem condDistrib_rewardVar_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    condDistrib (rewardVar t) (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω))
        (trajMeasure M π μ θ x₀)
      =ᵐ[(trajMeasure M π μ θ x₀).map (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω))]
      (M.rewardKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 ↦ (p.1.2, p.2.2))
        (measurable_histParamCtrl_to_stateCtrl M t) :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable ((measurable_historyProj t).prodMk
      ((measurable_paramVar t).prodMk (measurable_controlVar t))) (measurable_rewardVar t)
    (hasCondDistrib_rewardVar_of_step M π μ θ
      (hasCondDistrib_step_of_eq M π μ θ (map_historyProj_step_trajMeasure M π μ θ x₀ t))).map_eq

/-- Regular conditional distribution of `R_t` given `(X_t, U_t)` under `trajMeasure`. -/
theorem condDistrib_rewardVar_state_control_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    condDistrib (rewardVar t) (fun ω ↦ (stateVar t ω, controlVar t ω))
        (trajMeasure M π μ θ x₀)
      =ᵐ[(trajMeasure M π μ θ x₀).map (fun ω ↦ (stateVar t ω, controlVar t ω))]
      M.rewardKernel θ := by
  have hcd := hasCondDistrib_rewardVar_of_step M π μ θ
    (hasCondDistrib_step_of_eq M π μ θ (map_historyProj_step_trajMeasure M π μ θ x₀ t))
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    ((measurable_stateVar t).prodMk (measurable_controlVar t)) (measurable_rewardVar t)
    (hcd.comp_right (f := fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 ↦ (p.1.2, p.2.2))
      (hf := measurable_histParamCtrl_to_stateCtrl M t)).map_eq

private lemma condIndepFun_of_hasCondDistrib_prod {α β γ δ ζ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [StandardBorelSpace γ] [Nonempty γ] [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ]
    [MeasurableSpace ζ] {P : Measure α} [IsFiniteMeasure P] {Y : α → δ} {k : α → β} {g : α → γ}
    {Z : α → ζ} {κ : Kernel β δ} {η : Kernel ζ δ} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hY : Measurable Y) (hk : Measurable k) (hg : Measurable g) (e : (β × γ) ≃ᵐ ζ)
    (heq : ∀ ω, e (k ω, g ω) = Z ω) (hcdZ : HasCondDistrib Y Z η P)
    (hη : η.comap e e.measurable = κ.prodMkRight γ)
    (hcdK : condDistrib Y k P =ᵐ[P.map k] κ) : Y ⟂ᵢ[k, hk; P] g := by
  refine CondIndepFun.symm ?_; rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hY hg hk]
  have h1 : HasCondDistrib Y (fun ω ↦ (k ω, g ω)) (κ.prodMkRight γ) P := by
    have hcomp := hcdZ.measurableEquiv_comp_right e.symm
    rw [show (e.symm ∘ Z) = fun ω ↦ (k ω, g ω) from funext fun ω ↦ by
      rw [Function.comp_apply, ← heq ω, e.symm_apply_apply]] at hcomp
    simp only [MeasurableEquiv.symm_symm] at hcomp; rwa [hη] at hcomp
  have h1_cd := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hk.prodMk hg) hY h1.map_eq
  have h2_cd :
      (condDistrib Y k P).prodMkRight γ =ᵐ[P.map (fun ω ↦ (k ω, g ω))] κ.prodMkRight γ := by
    have hmap : (P.map (fun ω ↦ (k ω, g ω))).map Prod.fst = P.map k := by
      rw [Measure.map_map measurable_fst (hk.prodMk hg)]; rfl
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hmap ▸ hcdK)] with p hp; exact hp
  exact h1_cd.trans h2_cd.symm

/-- Property (e), conditional independence: conditioned on `(X_t, U_t)`, `R_t` is independent
of `(H_t \ {X_t}, Θ_t)`. -/
theorem condIndepFun_rewardVar_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    (rewardVar t) ⟂ᵢ[fun ω ↦ (stateVar t ω, controlVar t ω),
        (measurable_stateVar t).prodMk (measurable_controlVar t); trajMeasure M π μ θ x₀]
      (fun ω ↦ ((historyProj t ω).1, paramVar t ω)) := by
  have := M.nonempty_control
  let e : (𝒳 × 𝒰) × ((Fin t → Stage 𝒳 𝒰 P M.Rset) × P) ≃ᵐ History 𝒳 𝒰 P M.Rset t × P × 𝒰 :=
    { toFun := fun p ↦ ((p.2.1, p.1.1), p.2.2, p.1.2)
      invFun := fun q ↦ ((q.1.2, q.2.2), (q.1.1, q.2.1))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := ((measurable_snd.fst).prodMk measurable_fst.fst).prodMk
        (measurable_snd.snd.prodMk measurable_fst.snd)
      measurable_invFun := (measurable_fst.snd.prodMk measurable_snd.snd).prodMk
        (measurable_fst.fst.prodMk measurable_snd.fst) }
  exact condIndepFun_of_hasCondDistrib_prod (measurable_rewardVar t) ((measurable_stateVar t).prodMk
    (measurable_controlVar t)) ((measurable_fst.comp (measurable_historyProj t)).prodMk
    (measurable_paramVar t)) e (fun _ ↦ rfl) (hasCondDistrib_rewardVar_of_step M π μ θ
    (hasCondDistrib_step_of_eq M π μ θ (map_historyProj_step_trajMeasure M π μ θ x₀ t))) rfl
    (condDistrib_rewardVar_state_control_trajMeasure M π μ θ x₀ t)

/-- Property (f): regular conditional distribution of `X_{t+1}` given `(H_t, Θ_t, U_t, R_t)`
under `trajMeasure`. -/
theorem condDistrib_stateVar_succ_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    condDistrib (stateVar (t + 1))
        (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω))
        (trajMeasure M π μ θ x₀)
      =ᵐ[(trajMeasure M π μ θ x₀).map
        (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω))]
      (M.transitionKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 × ↥M.Rset ↦
        (p.1.2, p.2.2.1)) (measurable_histStage3_to_stateCtrl M t) :=
  condDistrib_ae_eq_of_measure_eq_compProd_of_measurable ((measurable_historyProj t).prodMk
    ((measurable_paramVar t).prodMk ((measurable_controlVar t).prodMk (measurable_rewardVar t))))
    (measurable_stateVar (t + 1)) (hasCondDistrib_stateVar_succ_of_step M π μ θ
      (hasCondDistrib_step_of_eq M π μ θ (map_historyProj_step_trajMeasure M π μ θ x₀ t))).map_eq

/-- Regular conditional distribution of `X_{t+1}` given `(X_t, U_t)` under `trajMeasure`. -/
theorem condDistrib_stateVar_succ_state_control_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    condDistrib (stateVar (t + 1)) (fun ω ↦ (stateVar t ω, controlVar t ω))
        (trajMeasure M π μ θ x₀)
      =ᵐ[(trajMeasure M π μ θ x₀).map (fun ω ↦ (stateVar t ω, controlVar t ω))]
      M.transitionKernel θ := by
  have hcd := hasCondDistrib_stateVar_succ_of_step M π μ θ
    (hasCondDistrib_step_of_eq M π μ θ (map_historyProj_step_trajMeasure M π μ θ x₀ t))
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    ((measurable_stateVar t).prodMk (measurable_controlVar t)) (measurable_stateVar (t + 1))
    (hcd.comp_right (f := fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 × ↥M.Rset ↦ (p.1.2, p.2.2.1))
      (hf := measurable_histStage3_to_stateCtrl M t)).map_eq

/-- Property (f), conditional independence: conditioned on `(X_t, U_t)`, `X_{t+1}` is
independent of `(H_t \ {X_t}, Θ_t, R_t)`. -/
theorem condIndepFun_stateVar_succ_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    (stateVar (t + 1)) ⟂ᵢ[fun ω ↦ (stateVar t ω, controlVar t ω),
        (measurable_stateVar t).prodMk (measurable_controlVar t); trajMeasure M π μ θ x₀]
      (fun ω ↦ ((historyProj t ω).1, paramVar t ω, rewardVar t ω)) := by
  have := M.nonempty_control
  let e : (𝒳 × 𝒰) × ((Fin t → Stage 𝒳 𝒰 P M.Rset) × P × ↥M.Rset) ≃ᵐ
      History 𝒳 𝒰 P M.Rset t × P × 𝒰 × ↥M.Rset :=
    { toFun := fun p ↦ ((p.2.1, p.1.1), p.2.2.1, p.1.2, p.2.2.2)
      invFun := fun q ↦ ((q.1.2, q.2.2.1), (q.1.1, q.2.1, q.2.2.2))
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      measurable_toFun := ((measurable_snd.fst).prodMk measurable_fst.fst).prodMk
        (measurable_snd.snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd.snd))
      measurable_invFun := (measurable_fst.snd.prodMk measurable_snd.snd.fst).prodMk
        (measurable_fst.fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)) }
  exact condIndepFun_of_hasCondDistrib_prod (measurable_stateVar (t + 1))
    ((measurable_stateVar t).prodMk (measurable_controlVar t)) ((measurable_fst.comp
    (measurable_historyProj t)).prodMk ((measurable_paramVar t).prodMk (measurable_rewardVar t)))
    e (fun _ ↦ rfl) (hasCondDistrib_stateVar_succ_of_step M π μ θ
    (hasCondDistrib_step_of_eq M π μ θ (map_historyProj_step_trajMeasure M π μ θ x₀ t))) rfl
    (condDistrib_stateVar_succ_state_control_trajMeasure M π μ θ x₀ t)

/-- Uniqueness of the Ionescu-Tulcea measure from initial state condition `(b)` and the
one-step prefix `compProd` laws. -/
theorem trajMeasure_eq_of_step_laws (x₀ : 𝒳)
    (Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)) [IsProbabilityMeasure Q]
    (h0 : Q {ω | stateVar 0 ω = x₀} = 1)
    (hstep : ∀ t : ℕ,
      Q.map (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω,
          stateVar (t + 1) ω)) = Q.map (historyProj t) ⊗ₘ periodKernel M π μ θ t) :
    Q = trajMeasure M π μ θ x₀ := by
  let κ := stepKernels M π μ θ
  let z₀ := (histEquiv (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := M.Rset) 0).symm (Fin.elim0, x₀)
  let Q' : Measure (Π n, StepCoord 𝒳 𝒰 P M.Rset n) := Q.map stepEquiv.symm
  have hQ'_proj : ∀ n : ℕ, Q'.map (Preorder.frestrictLe n) = Kernel.partialTraj κ 0 n z₀ := by
    intro n; induction n with
    | zero =>
      have hae0 : ∀ᵐ ω ∂Q, historyProj 0 ω = (Fin.elim0, x₀) := by
        filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff ((measurable_stateVar 0)
          (measurableSet_singleton x₀))).mpr h0)] with ω hω; rw [historyProj_zero, hω]
      have hmap0 : Q.map (historyProj 0) = Measure.dirac (Fin.elim0, x₀) := by
        ext s hs; rw [Measure.map_apply (measurable_historyProj 0) hs, Measure.dirac_apply' _ hs]
        by_cases hmem : (Fin.elim0, x₀) ∈ s
        · rw [Set.indicator_of_mem hmem, Pi.one_apply]
          refine (prob_compl_eq_zero_iff ((measurable_historyProj 0) hs)).mp ?_
          change Q {ω | ¬historyProj 0 ω ∈ s} = 0; rw [← ae_iff]
          filter_upwards [hae0] with ω hω; rw [hω]; exact hmem
        · rw [Set.indicator_of_notMem hmem]; refine measure_mono_null ?_ (ae_iff.mp hae0)
          intro ω hmem' hω; exact hmem (hω ▸ hmem')
      rw [show Q' = Q.map stepEquiv.symm from rfl, Measure.map_map (Preorder.measurable_frestrictLe
          0) stepEquiv.symm.measurable, frestrictLe_comp_stepEquiv_symm 0, ← Measure.map_map
          (histEquiv 0).symm.measurable (measurable_historyProj 0), hmap0, Measure.map_dirac'
          (histEquiv 0).symm.measurable, Kernel.partialTraj_self, Kernel.id_apply]
    | succ k hk =>
      have hstep_k : Q'.map (fun z ↦ (Preorder.frestrictLe k z, z (k + 1))) =
          Q'.map (Preorder.frestrictLe k) ⊗ₘ κ k := by
        let ι : History 𝒳 𝒰 P M.Rset k × P × 𝒰 × ↥M.Rset × 𝒳 → (Π i : Finset.Iic k,
            StepCoord 𝒳 𝒰 P M.Rset i.1) × StepCoord 𝒳 𝒰 P M.Rset (k + 1) :=
          fun p ↦ ((histEquiv k).symm p.1, p.2)
        have hι : Measurable ι := ((histEquiv k).symm.measurable.comp measurable_fst).prodMk (by
          change Measurable (Prod.snd : History 𝒳 𝒰 P M.Rset k × (P × 𝒰 × ↥M.Rset × 𝒳) →
            StepCoord 𝒳 𝒰 P M.Rset (k + 1)); exact measurable_snd)
        have hψ_eq : (fun z ↦ (Preorder.frestrictLe k z, z (k + 1))) ∘ stepEquiv.symm =
            ι ∘ stepTuple M k := by
          funext ω; refine Prod.ext ?_ rfl; apply (histEquiv k).injective
          change (histEquiv k) (Preorder.frestrictLe k (stepEquiv.symm ω)) = (histEquiv k)
            ((histEquiv k).symm (historyProj k ω))
          rw [MeasurableEquiv.apply_symm_apply, ← historyProj_stepEquiv,
            MeasurableEquiv.apply_symm_apply]
        ext s hs; rw [show Q' = Q.map stepEquiv.symm from rfl, Measure.map_map
            ((Preorder.measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1)))
            stepEquiv.symm.measurable, hψ_eq, ← Measure.map_map hι (measurable_stepTuple M k),
          Measure.map_apply hι hs, show Q.map (stepTuple M k) = Q.map (historyProj k) ⊗ₘ
            periodKernel M π μ θ k from hstep k, Measure.compProd_apply (hs.preimage hι),
          Measure.compProd_apply hs, Measure.map_map (Preorder.measurable_frestrictLe k)
            stepEquiv.symm.measurable, frestrictLe_comp_stepEquiv_symm k, ← Measure.map_map
            (histEquiv k).symm.measurable (measurable_historyProj k), lintegral_map
            (Kernel.measurable_kernel_prodMk_left hs) (histEquiv k).symm.measurable]
        refine lintegral_congr fun h ↦ ?_
        have hκ : κ k ((histEquiv k).symm h) = periodKernel M π μ θ k h := by
          change ((periodKernel M π μ θ k).comap (histEquiv k) (histEquiv k).measurable)
              ((histEquiv k).symm h) = periodKernel M π μ θ k h
          rw [Kernel.comap_apply, MeasurableEquiv.apply_symm_apply]
        rw [hκ]; rfl
      let g := IicProdIoc k (k + 1) ∘ Prod.map (id : (Π i : Finset.Iic k,
        StepCoord 𝒳 𝒰 P M.Rset i.1) → _) (MeasurableEquiv.piSingleton k)
      have hnext_map : Q'.map (Preorder.frestrictLe (k + 1)) =
          (Q'.map (fun z ↦ (Preorder.frestrictLe k z, z (k + 1)))).map g := by
        rw [Measure.map_map (measurable_IicProdIoc.comp (measurable_id.prodMap
            (MeasurableEquiv.piSingleton k).measurable)) ((Preorder.measurable_frestrictLe
            k).prodMk (measurable_pi_apply (k + 1)))]
        congr 1; funext z i; dsimp [g, IicProdIoc, MeasurableEquiv.piSingleton]
        by_cases hik : i.1 ≤ k
        · simp [hik]
        · rw [dite_eq_right hik]; obtain ⟨val, hval⟩ := i; obtain rfl : val = k + 1 :=
            Nat.le_antisymm (Finset.mem_Iic.1 hval) (Nat.succ_le_of_lt (Nat.not_le.1 hik)); simp
      rw [hnext_map, hstep_k, hk, show g = IicProdIoc k (k + 1) ∘ Prod.map id
          (MeasurableEquiv.piSingleton k) from rfl, ← Measure.map_map measurable_IicProdIoc
          (measurable_id.prodMap (MeasurableEquiv.piSingleton k).measurable), ← Measure.compProd_map
          (MeasurableEquiv.piSingleton k).measurable, Measure.compProd_eq_comp_prod,
        Measure.map_comp _ _ measurable_IicProdIoc, ← Kernel.partialTraj_succ_self,
        ← Kernel.comp_apply, ← Kernel.partialTraj_succ_eq_comp (Nat.zero_le k)]
  have hQ'_eq : Q' = Kernel.traj κ 0 z₀ := by
    refine ((Kernel.isProjectiveLimit_trajFun κ 0 z₀).unique ?_).symm
    rw [isProjectiveLimit_nat_iff (Kernel.isProjectiveMeasureFamily_partialTraj κ z₀)]
    intro n; rw [inducedFamily_Iic, hQ'_proj n]
  calc Q = Q'.map stepEquiv := by rw [show Q' = Q.map stepEquiv.symm from rfl,
          Measure.map_map stepEquiv.measurable stepEquiv.symm.measurable,
          MeasurableEquiv.self_comp_symm, Measure.map_id]
    _ = trajMeasure M π μ θ x₀ := by rw [hQ'_eq, trajMeasure, trajFromHistory,
          Kernel.map_apply _ stepEquiv.measurable, Kernel.comap_apply, Kernel.traj_apply]

/-- Uniqueness of the Ionescu-Tulcea measure from properties `(b)` and `(c)-(f)`. -/
theorem trajMeasure_eq_of_properties (x₀ : 𝒳)
    (Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)) [IsProbabilityMeasure Q]
    (h0 : Q {ω | stateVar 0 ω = x₀} = 1)
    (hparam : ∀ t : ℕ,
      condDistrib (paramVar t) (historyProj t) Q =ᵐ[Q.map (historyProj t)] π.kernel t)
    (hctrl : ∀ t : ℕ,
      @condDistrib _ _ 𝒰 _ _ M.nonempty_control _ _ (controlVar t)
          (fun ω ↦ (historyProj t ω, paramVar t ω)) Q inferInstance
        =ᵐ[Q.map (fun ω ↦ (historyProj t ω, paramVar t ω))] μ.kernel t)
    (hrew : ∀ t : ℕ,
      condDistrib (rewardVar t) (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω)) Q
        =ᵐ[Q.map (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω))]
        (M.rewardKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 ↦ (p.1.2, p.2.2))
          (measurable_histParamCtrl_to_stateCtrl M t))
    (hnext : ∀ t : ℕ,
      condDistrib (stateVar (t + 1))
          (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω)) Q
        =ᵐ[Q.map (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω))]
        (M.transitionKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 × ↥M.Rset ↦
          (p.1.2, p.2.2.1)) (measurable_histStage3_to_stateCtrl M t)) :
    Q = trajMeasure M π μ θ x₀ := by
  have := M.nonempty_control
  refine trajMeasure_eq_of_step_laws M π μ θ x₀ Q h0 fun t ↦ ?_
  have hc : Q.map (fun ω ↦ (historyProj t ω, paramVar t ω)) = Q.map (historyProj t) ⊗ₘ
      π.kernel t := by rw [← compProd_map_condDistrib (by fun_prop) (by fun_prop),
      Measure.compProd_congr (hparam t)]
  have hd : Q.map (fun ω ↦ ((historyProj t ω, paramVar t ω), controlVar t ω)) = Q.map (fun ω ↦
      (historyProj t ω, paramVar t ω)) ⊗ₘ μ.kernel t := by rw [← compProd_map_condDistrib
      (by fun_prop) (by fun_prop), Measure.compProd_congr (hctrl t)]
  have he : Q.map (fun ω ↦ ((historyProj t ω, paramVar t ω, controlVar t ω), rewardVar t ω)) =
      Q.map (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω)) ⊗ₘ ((M.rewardKernel θ).comap
        (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 ↦ (p.1.2, p.2.2))
        (measurable_histParamCtrl_to_stateCtrl M t)) := by rw [← compProd_map_condDistrib
      (by fun_prop) (by fun_prop), Measure.compProd_congr (hrew t)]
  have hf : Q.map (fun ω ↦ ((historyProj t ω, paramVar t ω, controlVar t ω, rewardVar t ω),
        stateVar (t + 1) ω)) = Q.map (fun ω ↦ (historyProj t ω, paramVar t ω, controlVar t ω,
          rewardVar t ω)) ⊗ₘ ((M.transitionKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × P ×
            𝒰 × ↥M.Rset ↦ (p.1.2, p.2.2.1)) (measurable_histStage3_to_stateCtrl M t)) := by
    rw [← compProd_map_condDistrib (by fun_prop) (by fun_prop), Measure.compProd_congr (hnext t)]
  ext s hs; change (Q.map (stepTuple M t)) s = _
  rw [Measure.map_apply (measurable_stepTuple M t) hs, Measure.compProd_apply hs]
  let g4 : (History 𝒳 𝒰 P M.Rset t × P × 𝒰 × ↥M.Rset) × 𝒳 → ℝ≥0∞ :=
    fun q ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2)
  have hg4 : Measurable g4 := (measurable_const.indicator hs).comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.fst.prodMk
      (measurable_fst.snd.snd.snd.prodMk measurable_snd))))
  let g3 : (History 𝒳 𝒰 P M.Rset t × P × 𝒰) × ↥M.Rset → ℝ≥0∞ := fun q ↦ ∫⁻ x', g4 ((q.1.1,
    q.1.2.1, q.1.2.2, q.2), x') ∂((M.transitionKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t ×
      P × 𝒰 × ↥M.Rset ↦ (p.1.2, p.2.2.1)) (measurable_histStage3_to_stateCtrl M t))
      (q.1.1, q.1.2.1, q.1.2.2, q.2)
  have hg3 : Measurable g3 := hg4.lintegral_kernel_prod_right'.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
  let g2 : (History 𝒳 𝒰 P M.Rset t × P) × 𝒰 → ℝ≥0∞ := fun q ↦ ∫⁻ r, g3 ((q.1.1, q.1.2, q.2), r)
    ∂((M.rewardKernel θ).comap (fun p : History 𝒳 𝒰 P M.Rset t × P × 𝒰 ↦ (p.1.2, p.2.2))
      (measurable_histParamCtrl_to_stateCtrl M t)) (q.1.1, q.1.2, q.2)
  have hg2 : Measurable g2 := (hg3.comp ((measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
    measurable_fst.snd.snd)).prodMk measurable_snd)).lintegral_kernel_prod_right'.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  calc Q (stepTuple M t ⁻¹' s)
      = ∫⁻ q, g4 q ∂Q.map (fun ω ↦ ((historyProj t ω, paramVar t ω, controlVar t ω,
          rewardVar t ω), stateVar (t + 1) ω)) := by rw [← lintegral_indicator_one
            (hs.preimage (measurable_stepTuple M t)), lintegral_map hg4 (by fun_prop)]; rfl
    _ = ∫⁻ p, g3 ((p.1, p.2.1, p.2.2.1), p.2.2.2) ∂Q.map (fun ω ↦ (historyProj t ω, paramVar t ω,
          controlVar t ω, rewardVar t ω)) := by rw [hf, Measure.lintegral_compProd hg4]
    _ = ∫⁻ q, g3 q ∂Q.map (fun ω ↦ ((historyProj t ω, paramVar t ω, controlVar t ω),
          rewardVar t ω)) := by
        rw [lintegral_map _ (by fun_prop), lintegral_map hg3 (by fun_prop)]
        exact hg3.comp ((measurable_fst.prodMk (measurable_snd.fst.prodMk
          measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd)
    _ = ∫⁻ p, g2 ((p.1, p.2.1), p.2.2) ∂Q.map (fun ω ↦ (historyProj t ω, paramVar t ω,
          controlVar t ω)) := by rw [he, Measure.lintegral_compProd hg3]
    _ = ∫⁻ q, g2 q ∂Q.map (fun ω ↦ ((historyProj t ω, paramVar t ω), controlVar t ω)) := by
        rw [lintegral_map _ (by fun_prop), lintegral_map hg2 (by fun_prop)]
        exact hg2.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
    _ = ∫⁻ h, periodKernel M π μ θ t h (Prod.mk h ⁻¹' s) ∂Q.map (historyProj t) := by
        rw [hd, Measure.lintegral_compProd hg2, hc, Measure.lintegral_compProd
          hg2.lintegral_kernel_prod_right']
        refine lintegral_congr fun h ↦ ?_
        rw [← lintegral_indicator_one (measurable_prodMk_left hs)]
        exact (lintegral_periodKernel M π μ θ t h ((measurable_const.indicator hs).comp
          measurable_prodMk_left)).symm

private lemma integral_measure_comp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Kernel α β} {ν : Measure α}
    {f : β → E} (hf : Integrable f (κ ∘ₘ ν)) :
    ∫ y, f y ∂(κ ∘ₘ ν) = ∫ x, ∫ y, f y ∂κ x ∂ν := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  simpa [Kernel.const_apply] using ProbabilityTheory.Kernel.integral_comp hf

private lemma integrable_integral_measure_comp {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Kernel α β}
    {ν : Measure α} {f : β → E} (hf : Integrable f (κ ∘ₘ ν)) :
    Integrable (fun x ↦ ∫ y, f y ∂κ x) ν := by
  rw [Measure.comp_eq_comp_const_apply] at hf
  simpa [Kernel.const_apply] using hf.integral_comp

/-- Disintegration / tower property of `trajFromHistory` (`n ≤ t`). -/
theorem trajFromHistory_comp_map_historyProj {n t : ℕ} (hnt : n ≤ t)
    (h : History 𝒳 𝒰 P M.Rset n) :
    (trajFromHistory M π μ θ t) ∘ₘ ((trajFromHistory M π μ θ n h).map (historyProj t)) =
      trajFromHistory M π μ θ n h := by
  let κ := stepKernels M π μ θ
  let z₀ := (histEquiv (𝒳 := 𝒳) (𝒰 := 𝒰) (P := P) (Rset := M.Rset) n).symm h
  have hproj : (trajFromHistory M π μ θ n h).map (historyProj t) =
      (Kernel.partialTraj κ n t z₀).map (histEquiv t) := by
    rw [trajFromHistory, Kernel.map_apply _ stepEquiv.measurable, Kernel.comap_apply,
      Measure.map_map (measurable_historyProj t) stepEquiv.measurable, show historyProj t ∘
        stepEquiv = histEquiv t ∘ Preorder.frestrictLe t from funext (historyProj_stepEquiv t),
      ← Measure.map_map (histEquiv t).measurable (Preorder.measurable_frestrictLe t),
      Kernel.traj_map_frestrictLe_apply]
  have hcomap : ((Kernel.traj κ t).comap (histEquiv t).symm (histEquiv t).symm.measurable ∘ₖ
      Kernel.const Unit ((Kernel.partialTraj κ n t z₀).map (histEquiv t))) () =
      (Kernel.traj κ t ∘ₖ Kernel.const Unit (Kernel.partialTraj κ n t z₀)) () := by
    rw [Kernel.comp_apply, Kernel.comp_apply, Kernel.const_apply, Kernel.const_apply,
      Measure.bind_map (histEquiv t).measurable.aemeasurable (Kernel.aemeasurable _)]
    simp_rw [Kernel.comap_apply, MeasurableEquiv.symm_apply_apply]
  rw [hproj, trajFromHistory, ← Measure.map_comp _ _ stepEquiv.measurable,
    Measure.comp_eq_comp_const_apply, hcomap, Kernel.comp_apply, Kernel.const_apply,
    ← Kernel.comp_apply, Kernel.traj_comp_partialTraj hnt, trajFromHistory,
    Kernel.map_apply _ stepEquiv.measurable, Kernel.comap_apply]

/-- Disintegration / tower property of `trajFromHistory` against `trajMeasure`. -/
theorem trajFromHistory_comp_map_historyProj_trajMeasure (x₀ : 𝒳) (t : ℕ) :
    (trajFromHistory M π μ θ t) ∘ₘ ((trajMeasure M π μ θ x₀).map (historyProj t)) =
      trajMeasure M π μ θ x₀ :=
  trajFromHistory_comp_map_historyProj M π μ θ (Nat.zero_le t) (Fin.elim0, x₀)

/-- Tower property for Bochner integrals under `trajFromHistory` (`n ≤ t`). -/
theorem integral_trajFromHistory_eq_integral_trajFromHistory {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n t : ℕ} (hnt : n ≤ t) (h : History 𝒳 𝒰 P M.Rset n)
    {f : SampleSpace 𝒳 𝒰 P M.Rset → E} (hf : Integrable f (trajFromHistory M π μ θ n h)) :
    ∫ ω, f ω ∂trajFromHistory M π μ θ n h =
      ∫ ω, ∫ η, f η ∂trajFromHistory M π μ θ t (historyProj t ω)
        ∂trajFromHistory M π μ θ n h := by
  have hcomp := trajFromHistory_comp_map_historyProj M π μ θ hnt h
  have hf' : Integrable f ((trajFromHistory M π μ θ t) ∘ₘ
      ((trajFromHistory M π μ θ n h).map (historyProj t))) := by rwa [hcomp]
  conv_lhs => rw [← hcomp]
  rw [integral_measure_comp hf', integral_map (measurable_historyProj t).aemeasurable
    (integrable_integral_measure_comp hf').1]

/-- Tower property for Bochner integrals under `trajMeasure`. -/
theorem integral_trajMeasure_eq_integral_trajFromHistory {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x₀ : 𝒳) (t : ℕ) {f : SampleSpace 𝒳 𝒰 P M.Rset → E}
    (hf : Integrable f (trajMeasure M π μ θ x₀)) :
    ∫ ω, f ω ∂trajMeasure M π μ θ x₀ =
      ∫ ω, ∫ η, f η ∂trajFromHistory M π μ θ t (historyProj t ω) ∂trajMeasure M π μ θ x₀ :=
  integral_trajFromHistory_eq_integral_trajFromHistory M π μ θ (Nat.zero_le t) (Fin.elim0, x₀) hf

/-- Regular conditional expectation with respect to `historyFiltration t` under
`trajFromHistory M π μ θ n h` (`n ≤ t`). -/
theorem condExp_historyFiltration_trajFromHistory {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {n t : ℕ} (hnt : n ≤ t) (h : History 𝒳 𝒰 P M.Rset n)
    {f : SampleSpace 𝒳 𝒰 P M.Rset → E} (hf : Integrable f (trajFromHistory M π μ θ n h)) :
    (trajFromHistory M π μ θ n h)[f | historyFiltration t]
      =ᵐ[trajFromHistory M π μ θ n h]
      fun ω ↦ ∫ η, f η ∂trajFromHistory M π μ θ t (historyProj t ω) := by
  classical
  let ν := trajFromHistory M π μ θ n h
  let g : History 𝒳 𝒰 P M.Rset t → E := fun h' ↦ ∫ η, f η ∂trajFromHistory M π μ θ t h'
  have hcomp := trajFromHistory_comp_map_historyProj M π μ θ hnt h
  have hf' : Integrable f ((trajFromHistory M π μ θ t) ∘ₘ (ν.map (historyProj t))) := by
    rwa [hcomp]
  have hg_int : Integrable g (ν.map (historyProj t)) := integrable_integral_measure_comp hf'
  refine (ae_eq_condExp_of_forall_setIntegral_eq (historyFiltration.le t) hf (fun s _ _ ↦
    (hg_int.comp_aemeasurable (measurable_historyProj t).aemeasurable).integrableOn) ?_ ?_).symm
  · rintro s hs -; rw [historyFiltration_apply] at hs; obtain ⟨A, hA, rfl⟩ := hs
    calc ∫ ω in historyProj t ⁻¹' A, g (historyProj t ω) ∂ν
        = ∫ h' in A, g h' ∂(ν.map (historyProj t)) :=
          (setIntegral_map hA hg_int.1 (measurable_historyProj t).aemeasurable).symm
      _ = ∫ h', A.indicator g h' ∂(ν.map (historyProj t)) := (integral_indicator hA).symm
      _ = ∫ h', ∫ η, (historyProj t ⁻¹' A).indicator f η ∂trajFromHistory M π μ θ t h'
            ∂(ν.map (historyProj t)) := by
          refine integral_congr_ae (ae_of_all _ fun h' ↦ ?_)
          have hind : (historyProj t ⁻¹' A).indicator f =ᵐ[trajFromHistory M π μ θ t h']
              fun η ↦ if h' ∈ A then f η else 0 := by
            filter_upwards [trajFromHistory_historyProj_ae M π μ θ t h'] with η hη
            rw [Set.indicator_apply, Set.mem_preimage, hη]
          dsimp only; rw [integral_congr_ae hind]; by_cases hm : h' ∈ A <;> simp [hm, g]
      _ = ∫ η, (historyProj t ⁻¹' A).indicator f η ∂((trajFromHistory M π μ θ t) ∘ₘ
            (ν.map (historyProj t))) := (integral_measure_comp (hf'.indicator
              ((measurable_historyProj t) hA))).symm
      _ = ∫ η in historyProj t ⁻¹' A, f η ∂ν := by
          rw [hcomp, integral_indicator ((measurable_historyProj t) hA)]
  · rw [historyFiltration_apply]
    exact hg_int.aestronglyMeasurable.comp_ae_measurable' (measurable_historyProj t).aemeasurable

/-- Regular conditional expectation with respect to `historyFiltration t` under `trajMeasure`. -/
theorem condExp_historyFiltration_trajMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x₀ : 𝒳) (t : ℕ) {f : SampleSpace 𝒳 𝒰 P M.Rset → E}
    (hf : Integrable f (trajMeasure M π μ θ x₀)) :
    (trajMeasure M π μ θ x₀)[f | historyFiltration t]
      =ᵐ[trajMeasure M π μ θ x₀]
      fun ω ↦ ∫ η, f η ∂trajFromHistory M π μ θ t (historyProj t ω) :=
  condExp_historyFiltration_trajFromHistory M π μ θ (Nat.zero_le t) (Fin.elim0, x₀) hf

private lemma lintegral_one_step_of_eq {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)}
    [IsProbabilityMeasure Q] (t : ℕ)
    (hstep : Q.map (stepTuple M t) = Q.map (historyProj t) ⊗ₘ periodKernel M π μ θ t)
    {g : History 𝒳 𝒰 P M.Rset t → P × 𝒰 × ↥M.Rset × 𝒳 → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω) ∂Q =
      ∫⁻ ω, ∫⁻ z, g (historyProj t ω) z ∂periodKernel M π μ θ t (historyProj t ω) ∂Q := by
  calc ∫⁻ ω, g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)
          ∂Q = ∫⁻ p, Function.uncurry g p ∂(Q.map (stepTuple M t)) := by
        rw [lintegral_map hg (measurable_stepTuple M t)]; rfl
    _ = ∫⁻ ω, ∫⁻ z, g (historyProj t ω) z ∂periodKernel M π μ θ t (historyProj t ω) ∂Q := by
        rw [hstep, Measure.lintegral_compProd hg,
          ← lintegral_map hg.lintegral_kernel_prod_right (measurable_historyProj t)]; rfl

/-- One-step Lebesgue expectation formula against `periodKernel` under `trajFromHistory`
(`n ≤ t`). -/
theorem lintegral_one_step_eq_lintegral_periodKernel_trajFromHistory {n t : ℕ} (hnt : n ≤ t)
    (h : History 𝒳 𝒰 P M.Rset n) {g : History 𝒳 𝒰 P M.Rset t → P × 𝒰 × ↥M.Rset × 𝒳 → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)
        ∂trajFromHistory M π μ θ n h = ∫⁻ ω, ∫⁻ z, g (historyProj t ω) z
        ∂periodKernel M π μ θ t (historyProj t ω) ∂trajFromHistory M π μ θ n h :=
  lintegral_one_step_of_eq M π μ θ t (map_historyProj_step_trajFromHistory M π μ θ hnt h) hg

/-- One-step Lebesgue expectation formula against `periodKernel` under `trajMeasure`. -/
theorem lintegral_one_step_eq_lintegral_periodKernel (x₀ : 𝒳) (t : ℕ)
    {g : History 𝒳 𝒰 P M.Rset t → P × 𝒰 × ↥M.Rset × 𝒳 → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    ∫⁻ ω, g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)
        ∂trajMeasure M π μ θ x₀ = ∫⁻ ω, ∫⁻ z, g (historyProj t ω) z
        ∂periodKernel M π μ θ t (historyProj t ω) ∂trajMeasure M π μ θ x₀ :=
  lintegral_one_step_of_eq M π μ θ t (map_historyProj_step_trajMeasure M π μ θ x₀ t) hg

private lemma integral_one_step_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)} [IsProbabilityMeasure Q] (t : ℕ)
    (hstep : Q.map (stepTuple M t) = Q.map (historyProj t) ⊗ₘ periodKernel M π μ θ t)
    {g : History 𝒳 𝒰 P M.Rset t → P × 𝒰 × ↥M.Rset × 𝒳 → E}
    (hg : StronglyMeasurable (Function.uncurry g)) (hC : ∃ C : ℝ, ∀ h' z, ‖g h' z‖ ≤ C) :
    ∫ ω, g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω) ∂Q =
      ∫ ω, ∫ z, g (historyProj t ω) z ∂periodKernel M π μ θ t (historyProj t ω) ∂Q := by
  obtain ⟨C, hC⟩ := hC
  have hint : Integrable (Function.uncurry g) (Q.map (historyProj t) ⊗ₘ periodKernel M π μ θ t) :=
    (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ fun p ↦ hC p.1 p.2)
  have hint_outer : Integrable (fun h' ↦ ∫ z, g h' z ∂periodKernel M π μ θ t h')
      (Q.map (historyProj t)) := by
    refine (integrable_const C).mono' (hg.integral_kernel_prod_right).aestronglyMeasurable
      (ae_of_all _ fun h' ↦ (norm_integral_le_integral_norm _).trans ?_)
    calc ∫ z, ‖g h' z‖ ∂periodKernel M π μ θ t h'
        ≤ ∫ _, C ∂periodKernel M π μ θ t h' := integral_mono (integrable_periodKernel_of_bounded
          M π μ θ t h' (hg.comp_measurable measurable_prodMk_left).norm
          ⟨C, fun z ↦ by simpa using hC h' z⟩) (integrable_const C) (fun z ↦ hC h' z)
      _ = C := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  calc ∫ ω, g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)
          ∂Q = ∫ p, Function.uncurry g p ∂(Q.map (stepTuple M t)) := by
        rw [integral_map (measurable_stepTuple M t).aemeasurable
          (by rw [hstep]; exact hg.aestronglyMeasurable)]; rfl
    _ = ∫ ω, ∫ z, g (historyProj t ω) z ∂periodKernel M π μ θ t (historyProj t ω) ∂Q := by
        rw [hstep, Measure.integral_compProd hint,
          ← integral_map (measurable_historyProj t).aemeasurable hint_outer.1]; rfl

/-- One-step Bochner expectation formula against `periodKernel` under `trajFromHistory`
(`n ≤ t`) for bounded strongly measurable integrands. -/
theorem integral_one_step_eq_integral_periodKernel_trajFromHistory {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n t : ℕ} (hnt : n ≤ t)
    (h : History 𝒳 𝒰 P M.Rset n) {g : History 𝒳 𝒰 P M.Rset t → P × 𝒰 × ↥M.Rset × 𝒳 → E}
    (hg : StronglyMeasurable (Function.uncurry g)) (hC : ∃ C : ℝ, ∀ h' z, ‖g h' z‖ ≤ C) :
    ∫ ω, g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)
        ∂trajFromHistory M π μ θ n h = ∫ ω, ∫ z, g (historyProj t ω) z
        ∂periodKernel M π μ θ t (historyProj t ω) ∂trajFromHistory M π μ θ n h :=
  integral_one_step_of_eq M π μ θ t (map_historyProj_step_trajFromHistory M π μ θ hnt h) hg hC

/-- One-step Bochner expectation formula against `periodKernel` under `trajMeasure` for bounded
strongly measurable integrands. -/
theorem integral_one_step_eq_integral_periodKernel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ : 𝒳) (t : ℕ)
    {g : History 𝒳 𝒰 P M.Rset t → P × 𝒰 × ↥M.Rset × 𝒳 → E}
    (hg : StronglyMeasurable (Function.uncurry g)) (hC : ∃ C : ℝ, ∀ h' z, ‖g h' z‖ ≤ C) :
    ∫ ω, g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)
        ∂trajMeasure M π μ θ x₀ = ∫ ω, ∫ z, g (historyProj t ω) z
        ∂periodKernel M π μ θ t (historyProj t ω) ∂trajMeasure M π μ θ x₀ :=
  integral_one_step_of_eq M π μ θ t (map_historyProj_step_trajMeasure M π μ θ x₀ t) hg hC

/-- One-step Bochner expectation formula against `periodKernel` under `trajMeasure` for bounded
measurable real-valued integrands. -/
theorem integral_one_step_eq_integral_periodKernel_real (x₀ : 𝒳) (t : ℕ)
    {g : History 𝒳 𝒰 P M.Rset t → P × 𝒰 × ↥M.Rset × 𝒳 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hC : ∃ C : ℝ, ∀ h' z, |g h' z| ≤ C) :
    ∫ ω, g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω)
        ∂trajMeasure M π μ θ x₀ = ∫ ω, ∫ z, g (historyProj t ω) z
        ∂periodKernel M π μ θ t (historyProj t ω) ∂trajMeasure M π μ θ x₀ :=
  integral_one_step_eq_integral_periodKernel M π μ θ x₀ t hg.stronglyMeasurable hC

end CanonicalConstruction

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-degenerate witness inhabiting `PosteriorRule`, `RandomizedPolicy`, `periodKernel`,
`trajMeasure`, and `trajFromHistory` on the non-degenerate two-state parametric MDP from
`exists_nondegenerate_parametricMDP_bellmanOptimal`. -/
theorem exists_nondegenerate_canonical_trajMeasure :
    ∃ (M : ParametricMDP Bool Bool Bool) (π : PosteriorRule M) (μ : RandomizedPolicy M),
      trajMeasure M π μ false false (admissibleTraj M) = 1 ∧
      trajMeasure M π μ false false {ω | stateVar 0 ω = false} = 1 ∧
      (∀ t h, π.kernel t h {false} = 1 / 2) ∧
      μ.kernel 0 ((Fin.elim0, false), false) {false} ≠
        μ.kernel 0 ((Fin.elim0, false), true) {false} := by
  obtain ⟨M, ν, μ₀, hopt, _, _, _, hne⟩ := exists_nondegenerate_parametricMDP_bellmanOptimal
  let prior : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
    (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hprior : IsProbabilityMeasure prior := ⟨by
    simp only [prior, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
  let π : PosteriorRule M :=
    { kernel := fun t ↦ Kernel.const _ prior, isMarkovKernel := fun _ ↦ inferInstance }
  let pol : (t : ℕ) → History Bool Bool Bool M.Rset t × Bool → Bool :=
    fun _ p ↦ if p.2 then μ₀ true p.1.2 else μ₀ false p.1.2
  have hpol : ∀ t, Measurable (pol t) := fun t ↦ Measurable.ite
    (measurableSet_eq_fun measurable_snd measurable_const)
    ((hopt.μ_measurable true).comp measurable_fst.snd)
    ((hopt.μ_measurable false).comp measurable_fst.snd)
  let μ : RandomizedPolicy M :=
    { kernel := fun t ↦ Kernel.deterministic (pol t) (hpol t)
      isMarkovKernel := fun _ ↦ inferInstance
      admissible_ae := fun t h γ ↦ by
        rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_admissible M h.2),
          Set.indicator_of_mem (by cases γ <;> simp [pol, hopt.μ_admissible])]; rfl }
  refine ⟨M, π, μ, trajMeasure_admissibleTraj_eq_one M π μ false false,
    trajMeasure_stateVar_zero_eq_one M π μ false false, fun _ _ ↦ by simp [π, prior], ?_⟩
  intro heq; apply hne
  have heval : ∀ θ, μ.kernel 0 ((Fin.elim0, false), θ) {false} =
      if μ₀ θ false = false then 1 else 0 := fun θ ↦ by
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_singleton _)]
    cases θ <;> cases hb : μ₀ _ false <;> simp [pol, hb]
  rw [heval false, heval true] at heq
  cases hb0 : μ₀ false false <;> cases hb1 : μ₀ true false <;> simp [hb0, hb1] at heq ⊢

end Witnesses

end Papers.arxiv_2405_08253

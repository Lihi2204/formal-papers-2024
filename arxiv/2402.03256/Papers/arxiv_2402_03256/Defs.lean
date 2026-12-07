module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Huang, Vishal Gupta,
   "Decision-Focused Learning with Directional Gradients", arXiv:2402.03256 (v4),
   https://arxiv.org/abs/2402.03256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Optimization.Minimax.EnvelopeDirDeriv

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Core Surrogate Definitions and First-Order Properties

Core definitions, boundedness assumptions, concavity and difference-of-concave (DC)
decompositions, Danskin differentiability, first-order surrogate properties, unbiased gradient
interchange under dominated convergence, nonlinear reformulation, forward-differencing comparison,
and ramp-loss witness for Michael Huang and Vishal Gupta, *Decision-Focused Learning with
Directional Gradients* (`arXiv:2402.03256v4`).

## Main declarations

* `Papers.«arxiv-2402.03256».HasBoundedFeasibleSet` and
  `Papers.«arxiv-2402.03256».HasUnitBoundedResponse`: feasible-set and response boundedness
  assumptions.
* `Papers.«arxiv-2402.03256».valueObj`, `Papers.«arxiv-2402.03256».IsPlugInPolicy`,
  `Papers.«arxiv-2402.03256».IsUniqueMinAt`, and `Papers.«arxiv-2402.03256».trueDecisionLoss`:
  plug-in linear objective `V(t) = inf_{z ∈ Z} ⟪t, z⟫`, optimal plug-in selections, strict
  uniqueness at `t`, and true decision loss `ℓ(t, y) = ⟪y, π t⟫`.
* `Papers.«arxiv-2402.03256».pgbLoss`, `Papers.«arxiv-2402.03256».pgcLoss`,
  `Papers.«arxiv-2402.03256».pgfLoss`, `Papers.«arxiv-2402.03256».pgbGrad`, and
  `Papers.«arxiv-2402.03256».pgcGrad`: backward (PGB), central (PGC), and forward (PGF)
  perturbation gradient surrogates and their gradient estimators.
* `Papers.«arxiv-2402.03256».concaveOn_valueObj`,
  `Papers.«arxiv-2402.03256».pgbLoss_dc_decomp`, `Papers.«arxiv-2402.03256».pgcLoss_dc_decomp`,
  `Papers.«arxiv-2402.03256».valueObj_lipschitz`,
  `Papers.«arxiv-2402.03256».hasGradientAt_valueObj_of_unique`,
  `Papers.«arxiv-2402.03256».hasDerivAt_valueObj_line_of_unique`, and
  `Papers.«arxiv-2402.03256».valueObj_le_add_inner_of_isPlugInPolicy`: concavity, explicit DC
  decompositions, Lipschitz bound, Danskin differentiability, and supergradient inequality.
* `Papers.«arxiv-2402.03256».lipschitz_pgbLoss`, `Papers.«arxiv-2402.03256».lipschitz_pgcLoss`,
  `Papers.«arxiv-2402.03256».abs_pgbLoss_le`, `Papers.«arxiv-2402.03256».abs_pgcLoss_le`,
  `Papers.«arxiv-2402.03256».hasGradientAt_pgbLoss_of_unique`,
  `Papers.«arxiv-2402.03256».hasGradientAt_pgcLoss_of_unique`,
  `Papers.«arxiv-2402.03256».trueDecisionLoss_le_pgbLoss`,
  `Papers.«arxiv-2402.03256».pgfLoss_le_trueDecisionLoss`,
  `Papers.«arxiv-2402.03256».pgfLoss_le_pgcLoss`, and
  `Papers.«arxiv-2402.03256».pgcLoss_le_pgbLoss`: basic surrogate properties and sandwich bounds.
* `Papers.«arxiv-2402.03256».hasGradientAt_integral_pgbLoss` and
  `Papers.«arxiv-2402.03256».hasGradientAt_integral_pgcLoss`: unbiased gradient interchange under
  a.e. unique minimizers.
* `Papers.«arxiv-2402.03256».nonlinearReduction_valueObj`,
  `Papers.«arxiv-2402.03256».nonlinearReduction_isPlugInPolicy`,
  `Papers.«arxiv-2402.03256».valueObj_closedBall_zero_one`, and
  `Papers.«arxiv-2402.03256».rampExample_pgbLoss_pgcLoss`: nonlinear image reduction and explicit
  one-dimensional ramp losses.
* `Papers.«arxiv-2402.03256».errata_sl_properties_pgc_pgb_counterexample`,
  `Papers.«arxiv-2402.03256».errata_unbiasedGradients_kink_counterexample`, and
  `Papers.«arxiv-2402.03256».errata_unbiasedGradients_pgc_kink_counterexample`: genuine-carrier
  counterexamples witnessing source statement discrepancies.

## Source correspondence

Read against `1_Main.tex` (`arXiv:2402.03256v4`):

* `\label{assn:Boundedness}` (`1_Main.tex:335-336`):
  `HasBoundedFeasibleSet`, `HasUnitBoundedResponse`.
* `\label{eq:TrueLoss}`, `\label{define_plug_in}`, `\label{sec:surrogate-loss}`
  (`1_Main.tex:168-178, 343-392`): `valueObj`, `IsPlugInPolicy`, `IsUniqueMinAt`,
  `trueDecisionLoss`, `pgbLoss`, `pgcLoss`, `pgfLoss`, `pgbGrad`, `pgcGrad`,
  `concaveOn_valueObj`, `pgbLoss_dc_decomp`, `pgcLoss_dc_decomp`, `rampExample_pgbLoss_pgcLoss`.
* `\label{eq:target-derivative}` (`1_Main.tex:351-355`): `hasGradientAt_valueObj_of_unique`,
  `hasDerivAt_valueObj_line_of_unique`, `valueObj_le_add_inner_of_isPlugInPolicy`.
* `\label{lem:SL-properties}` (`1_Main.tex:399-423, 1125-1177`): `valueObj_lipschitz`,
  `lipschitz_pgbLoss`, `lipschitz_pgcLoss`, `abs_pgbLoss_le`, `abs_pgbLoss_le_of_norm_le_one`,
  `abs_pgcLoss_le`, `abs_pgcLoss_le_of_norm_le_one`, `hasGradientAt_pgbLoss_of_unique`,
  `hasGradientAt_pgcLoss_of_unique`, `trueDecisionLoss_le_pgbLoss`.
* `\label{lem:UnbiasedGradients}` (`1_Main.tex:430-442, 1180-1188`):
  `hasGradientAt_integral_pgbLoss`, `hasGradientAt_integral_pgcLoss`.
* `\label{sec:nonlinear}` (`1_Main.tex:1015-1033`): `nonlinearReduction_valueObj`,
  `nonlinearReduction_isPlugInPolicy`.
* `\label{fwd_diff}` (`1_Main.tex:1034-1053`): `pgfLoss`, `pgcLoss_eq_half_pgfLoss_add_pgbLoss`,
  `pgfLoss_le_trueDecisionLoss`, `pgfLoss_le_pgcLoss`, `pgcLoss_le_pgbLoss`.

## Formalization notes

Two discrepancies in `arXiv:2402.03256v4` are witnessed and resolved on genuine carriers:

1. In `\label{lem:SL-properties}` part (a) (`1_Main.tex:407`), the second Lipschitz inequality
   writes `pgcLoss Z h t y` minus `pgbLoss Z h t' y` instead of `pgcLoss Z h t' y`. Taking
   `d = 1`, `Z = {-1, 1}`, `t = t' = 0`, `y = 1`, `h = 1` gives `|0 - 1| = 1 > 0`
   (`errata_sl_properties_pgc_pgb_counterexample`); `lipschitz_pgcLoss` proves the corrected
   Lipschitz bound for `pgcLoss`.
2. In `\label{lem:UnbiasedGradients}` (`1_Main.tex:430-442`), differentiability of the expected
   surrogate loss and interchange with expectation require almost-sure uniqueness of the active
   minimizers; for `d = 1`, `Z = {-1, 1}`, `t = 0`, `h = 1`, and point mass `Y ≡ 1`, the expected
   PGB loss has a kink at `0` (`errata_unbiasedGradients_kink_counterexample`). Under explicit
   a.e. `IsUniqueMinAt` hypotheses, `hasGradientAt_integral_pgbLoss` and
   `hasGradientAt_integral_pgcLoss` hold.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2402_03256

/-! ### Carriers, boundedness assumptions, and surrogate losses -/

section CoreDefs

/-- Boundedness condition on a feasible set `Z ⊆ ℝ^d`: `Z` is nonempty and compact, `0 < B`, and
every `z ∈ Z` satisfies `‖z‖ ≤ B`. -/
def HasBoundedFeasibleSet {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (B : ℝ) : Prop :=
  Z.Nonempty ∧ IsCompact Z ∧ 0 < B ∧ ∀ z ∈ Z, ‖z‖ ≤ B

@[simp, grind =]
theorem hasBoundedFeasibleSet_iff {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (B : ℝ) :
    HasBoundedFeasibleSet Z B ↔ Z.Nonempty ∧ IsCompact Z ∧ 0 < B ∧ ∀ z ∈ Z, ‖z‖ ≤ B := Iff.rfl

/-- Almost sure unit-norm bound on the response vector `Y`: `‖Y ω‖ ≤ 1` for `μ`-almost every
`ω`. -/
def HasUnitBoundedResponse {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ 1

@[simp, grind =]
theorem hasUnitBoundedResponse_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (μ : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin d)) :
    HasUnitBoundedResponse μ Y ↔ ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ 1 := Iff.rfl

/-- Plug-in linear optimization value objective `V(t) = inf_{z ∈ Z} ⟪t, z⟫`. -/
def valueObj {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf ((fun z ↦ ⟪t, z⟫) '' Z)

/-- Definitional unfolding for `valueObj`. -/
theorem valueObj_def {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : valueObj Z t = sInf ((fun z ↦ ⟪t, z⟫) '' Z) := rfl

/-- Expresses `valueObj Z t` as the negated supremum envelope `Optimization.supEnvelope`. -/
theorem valueObj_eq_neg_supEnvelope {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) :
    valueObj Z t = -Optimization.supEnvelope Z (fun z s ↦ -⟪s, z⟫) t := by
  rw [valueObj_def, Optimization.supEnvelope_def, Real.sInf_def]
  congr 2
  ext r
  simp only [Set.mem_neg, Set.mem_image]
  exact ⟨fun ⟨z, hz, hzr⟩ ↦ ⟨z, hz, by linarith⟩, fun ⟨z, hz, hzr⟩ ↦ ⟨z, hz, by linarith⟩⟩

/-- Upper bound `valueObj Z t ≤ ⟪t, z⟫` for any `z ∈ Z` when `Z` is compact. -/
theorem valueObj_le {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} (hZc : IsCompact Z)
    (t : EuclideanSpace ℝ (Fin d)) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Z) :
    valueObj Z t ≤ ⟪t, z⟫ := by
  have hle := Optimization.le_supEnvelope (P := Z) hZc (Φ := fun p s ↦ -⟪s, p⟫) (x := t)
    (continuous_const.inner continuous_id).neg.continuousOn hz
  rw [valueObj_eq_neg_supEnvelope]; linarith

/-- Lower bound `c ≤ valueObj Z t` when `Z` is nonempty and `c ≤ ⟪t, z⟫` for all `z ∈ Z`. -/
theorem le_valueObj_of_forall {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (t : EuclideanSpace ℝ (Fin d)) {c : ℝ}
    (hc : ∀ z ∈ Z, c ≤ ⟪t, z⟫) : c ≤ valueObj Z t := by
  rw [valueObj_def]; refine le_csInf (hZne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩; exact hc z hz

/-- Attainment of `valueObj Z t` at a point `z ∈ Z` when `Z` is nonempty and compact. -/
theorem exists_mem_valueObj_eq {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) (t : EuclideanSpace ℝ (Fin d)) :
    ∃ z ∈ Z, ⟪t, z⟫ = valueObj Z t := by
  obtain ⟨z, hz, hzeq⟩ := Optimization.exists_mem_supEnvelope_eq (P := Z) hZne hZc
    (Φ := fun p s ↦ -⟪s, p⟫) (x := t) (continuous_const.inner continuous_id).neg.continuousOn
  refine ⟨z, hz, by rw [valueObj_eq_neg_supEnvelope]; linarith⟩

/-- Continuity of `valueObj Z` when `Z` is nonempty and compact. -/
theorem continuous_valueObj {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) : Continuous (valueObj Z) := by
  have hcont : ContinuousOn
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ -⟪q.2, q.1⟫)
      (Z ×ˢ Set.univ) := (continuous_snd.inner continuous_fst).neg.continuousOn
  have hsup := Optimization.continuous_supEnvelope_of_continuousOn
    (Φ := fun z s ↦ -⟪s, z⟫) hZne hZc hcont
  rw [show valueObj Z = fun t ↦ -Optimization.supEnvelope Z (fun z s ↦ -⟪s, z⟫) t from
    funext (valueObj_eq_neg_supEnvelope Z)]
  exact hsup.neg

/-- A plug-in policy `π` for feasible set `Z` selects, at every cost vector `t`, a feasible
minimizer `π t ∈ Z` of `z ↦ ⟪t, z⟫` on `Z`. -/
def IsPlugInPolicy {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t, π t ∈ Z ∧ IsMinOn (fun z ↦ ⟪t, z⟫) Z (π t)

@[simp, grind =]
theorem isPlugInPolicy_iff {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPlugInPolicy Z π ↔ ∀ t, π t ∈ Z ∧ IsMinOn (fun z ↦ ⟪t, z⟫) Z (π t) := Iff.rfl

/-- Every nonempty compact set `Z ⊆ ℝ^d` admits a plug-in policy. -/
theorem exists_isPlugInPolicy {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) : ∃ π, IsPlugInPolicy Z π := by
  have hmin : ∀ t : EuclideanSpace ℝ (Fin d), ∃ z ∈ Z, IsMinOn (fun w ↦ ⟪t, w⟫) Z z := fun t ↦
    hZc.exists_isMinOn hZne (continuous_const.inner continuous_id).continuousOn
  choose π hπ using hmin; exact ⟨π, hπ⟩

/-- Evaluation of `valueObj Z t` via any plug-in policy `π`. -/
theorem valueObj_eq_inner_of_isPlugInPolicy {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (t : EuclideanSpace ℝ (Fin d)) : valueObj Z t = ⟪t, π t⟫ := by
  have hleast : IsLeast ((fun z ↦ ⟪t, z⟫) '' Z) ⟪t, π t⟫ :=
    ⟨⟨π t, (hπ t).1, rfl⟩, fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ (hπ t).2 hz⟩
  exact hleast.csInf_eq

/-- Strict uniqueness predicate: `z₀ ∈ Z` is the unique minimizer of `z ↦ ⟪t, z⟫` on `Z`. -/
def IsUniqueMinAt {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (t z₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  z₀ ∈ Z ∧ ∀ z ∈ Z, z ≠ z₀ → ⟪t, z₀⟫ < ⟪t, z⟫

@[simp, grind =]
theorem isUniqueMinAt_iff {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (t z₀ : EuclideanSpace ℝ (Fin d)) :
    IsUniqueMinAt Z t z₀ ↔ z₀ ∈ Z ∧ ∀ z ∈ Z, z ≠ z₀ → ⟪t, z₀⟫ < ⟪t, z⟫ := Iff.rfl

/-- A unique minimizer is in particular a minimizer on `Z`. -/
theorem IsUniqueMinAt.isMinOn {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    {t z₀ : EuclideanSpace ℝ (Fin d)} (hu : IsUniqueMinAt Z t z₀) :
    IsMinOn (fun z ↦ ⟪t, z⟫) Z z₀ := fun z hz ↦ by
  rcases eq_or_ne z z₀ with rfl | hne
  · exact le_rfl
  · exact (hu.2 z hz hne).le

/-- Any plug-in policy agrees with the unique minimizer `z₀` at `t`. -/
theorem IsUniqueMinAt.eq_of_isPlugInPolicy {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    {t z₀ : EuclideanSpace ℝ (Fin d)} (hu : IsUniqueMinAt Z t z₀) : π t = z₀ := by
  by_contra hne; exact (hu.2 (π t) (hπ t).1 hne).not_ge ((hπ t).2 hu.1)

/-- True downstream decision loss `ℓ(t, y) = ⟪y, π t⟫`. -/
def trueDecisionLoss {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t y : EuclideanSpace ℝ (Fin d)) : ℝ := ⟪y, π t⟫

/-- Definitional unfolding for `trueDecisionLoss`. -/
theorem trueDecisionLoss_def {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t y : EuclideanSpace ℝ (Fin d)) : trueDecisionLoss π t y = ⟪y, π t⟫ := rfl

@[simp]
theorem trueDecisionLoss_apply {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t y : EuclideanSpace ℝ (Fin d)) : trueDecisionLoss π t y = ⟪y, π t⟫ := rfl

/-- Backward Perturbation Gradient (PGB) surrogate loss `(V(t) - V(t - h • y)) / h`. -/
def pgbLoss {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (t y : EuclideanSpace ℝ (Fin d)) : ℝ := (valueObj Z t - valueObj Z (t - h • y)) / h

/-- Definitional unfolding for `pgbLoss`. -/
theorem pgbLoss_def {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (t y : EuclideanSpace ℝ (Fin d)) :
    pgbLoss Z h t y = (valueObj Z t - valueObj Z (t - h • y)) / h := rfl

@[simp]
theorem pgbLoss_apply {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (t y : EuclideanSpace ℝ (Fin d)) :
    pgbLoss Z h t y = (valueObj Z t - valueObj Z (t - h • y)) / h := rfl

/-- Central Perturbation Gradient (PGC) surrogate loss
`(V(t + h • y) - V(t - h • y)) / (2 * h)`. -/
def pgcLoss {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (t y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (valueObj Z (t + h • y) - valueObj Z (t - h • y)) / (2 * h)

/-- Definitional unfolding for `pgcLoss`. -/
theorem pgcLoss_def {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (t y : EuclideanSpace ℝ (Fin d)) :
    pgcLoss Z h t y = (valueObj Z (t + h • y) - valueObj Z (t - h • y)) / (2 * h) := rfl

@[simp]
theorem pgcLoss_apply {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (t y : EuclideanSpace ℝ (Fin d)) :
    pgcLoss Z h t y = (valueObj Z (t + h • y) - valueObj Z (t - h • y)) / (2 * h) := rfl

/-- Forward Perturbation Gradient (PGF) surrogate loss `(V(t + h • y) - V(t)) / h`. -/
def pgfLoss {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (t y : EuclideanSpace ℝ (Fin d)) : ℝ := (valueObj Z (t + h • y) - valueObj Z t) / h

/-- Definitional unfolding for `pgfLoss`. -/
theorem pgfLoss_def {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (t y : EuclideanSpace ℝ (Fin d)) :
    pgfLoss Z h t y = (valueObj Z (t + h • y) - valueObj Z t) / h := rfl

@[simp]
theorem pgfLoss_apply {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d))) (h : ℝ)
    (t y : EuclideanSpace ℝ (Fin d)) :
    pgfLoss Z h t y = (valueObj Z (t + h • y) - valueObj Z t) / h := rfl

/-- Central differencing equals the average of forward and backward differencing. -/
theorem pgcLoss_eq_half_pgfLoss_add_pgbLoss {d : ℕ} (Z : Set (EuclideanSpace ℝ (Fin d)))
    (h : ℝ) (t y : EuclideanSpace ℝ (Fin d)) :
    pgcLoss Z h t y = (pgfLoss Z h t y + pgbLoss Z h t y) / 2 := by
  simp only [pgcLoss_apply, pgfLoss_apply, pgbLoss_apply]; ring

/-- Gradient estimator `(1 / h) • (π t - π (t - h • y))` for `pgbLoss`. -/
def pgbGrad {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (t y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / h) • (π t - π (t - h • y))

/-- Definitional unfolding for `pgbGrad`. -/
theorem pgbGrad_def {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (t y : EuclideanSpace ℝ (Fin d)) :
    pgbGrad π h t y = (1 / h) • (π t - π (t - h • y)) := rfl

@[simp]
theorem pgbGrad_apply {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (t y : EuclideanSpace ℝ (Fin d)) :
    pgbGrad π h t y = h⁻¹ • (π t - π (t - h • y)) := by rw [pgbGrad_def, one_div]

/-- Gradient estimator `(1 / (2 * h)) • (π (t + h • y) - π (t - h • y))` for `pgcLoss`. -/
def pgcGrad {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (t y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (2 * h)) • (π (t + h • y) - π (t - h • y))

/-- Definitional unfolding for `pgcGrad`. -/
theorem pgcGrad_def {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (t y : EuclideanSpace ℝ (Fin d)) :
    pgcGrad π h t y = (1 / (2 * h)) • (π (t + h • y) - π (t - h • y)) := rfl

@[simp]
theorem pgcGrad_apply {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (h : ℝ) (t y : EuclideanSpace ℝ (Fin d)) :
    pgcGrad π h t y = (2 * h)⁻¹ • (π (t + h • y) - π (t - h • y)) := by rw [pgcGrad_def, one_div]

end CoreDefs

/-! ### Concavity, DC decomposition, Lipschitz bound, and Danskin theorem -/

section ConcavityAndDanskin

private lemma concaveOn_valueObj_shift_div {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hconc : ConcaveOn ℝ Set.univ (valueObj Z))
    (v : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    ConcaveOn ℝ Set.univ (fun t ↦ valueObj Z (t + v) / c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hshift : (a • x + b • y) + v = a • (x + v) + b • (y + v) := by
    calc (a • x + b • y) + v
        = (a • x + b • y) + (a + b) • v := by rw [hab, one_smul]
      _ = a • (x + v) + b • (y + v) := by module
  have hc_ineq := hconc.2 (Set.mem_univ (x + v)) (Set.mem_univ (y + v)) ha hb hab
  simp only [smul_eq_mul] at hc_ineq ⊢
  rw [hshift]
  have hdiv := div_le_div_of_nonneg_right hc_ineq hc.le
  linarith [show a * (valueObj Z (x + v) / c) + b * (valueObj Z (y + v) / c) =
    (a * valueObj Z (x + v) + b * valueObj Z (y + v)) / c by ring]

/-- Global concavity of `valueObj Z` for nonempty compact `Z`. -/
theorem concaveOn_valueObj {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) : ConcaveOn ℝ Set.univ (valueObj Z) := by
  have hconv_slice : ∀ z ∈ Z,
      ConvexOn ℝ Set.univ (fun s : EuclideanSpace ℝ (Fin d) ↦ -⟪s, z⟫) := fun z _ ↦
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]; exact le_of_eq (by ring)⟩
  have hcont_slice : ∀ s ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))),
      ContinuousOn (fun z ↦ -⟪s, z⟫) Z := fun s _ ↦
    (continuous_const.inner continuous_id).neg.continuousOn
  have hsup := Optimization.convexOn_supEnvelope convex_univ hZne hZc hconv_slice hcont_slice
  rw [show valueObj Z = -Optimization.supEnvelope Z (fun z s ↦ -⟪s, z⟫) from
    funext (valueObj_eq_neg_supEnvelope Z)]
  exact hsup.neg

/-- Explicit difference-of-concave (DC) decomposition of `t ↦ pgbLoss Z h t y` on `Set.univ`
for `0 < h`. -/
theorem pgbLoss_dc_decomp {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) {h : ℝ} (hh : 0 < h)
    (y : EuclideanSpace ℝ (Fin d)) :
    ConcaveOn ℝ Set.univ (fun t ↦ valueObj Z t / h) ∧
    ConcaveOn ℝ Set.univ (fun t ↦ valueObj Z (t - h • y) / h) ∧
    ∀ t, pgbLoss Z h t y = valueObj Z t / h - valueObj Z (t - h • y) / h := by
  have hconc := concaveOn_valueObj hZne hZc
  refine ⟨?_, ?_, fun t ↦ ?_⟩
  · simpa only [add_zero] using concaveOn_valueObj_shift_div hconc 0 hh
  · simpa only [sub_eq_add_neg] using concaveOn_valueObj_shift_div hconc (-(h • y)) hh
  · rw [pgbLoss_apply, sub_div]

/-- Explicit difference-of-concave (DC) decomposition of `t ↦ pgcLoss Z h t y` on `Set.univ`
for `0 < h`. -/
theorem pgcLoss_dc_decomp {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) {h : ℝ} (hh : 0 < h)
    (y : EuclideanSpace ℝ (Fin d)) :
    ConcaveOn ℝ Set.univ (fun t ↦ valueObj Z (t + h • y) / (2 * h)) ∧
    ConcaveOn ℝ Set.univ (fun t ↦ valueObj Z (t - h • y) / (2 * h)) ∧
    ∀ t, pgcLoss Z h t y =
      valueObj Z (t + h • y) / (2 * h) - valueObj Z (t - h • y) / (2 * h) := by
  have hconc := concaveOn_valueObj hZne hZc
  have h2h : 0 < 2 * h := by positivity
  refine ⟨concaveOn_valueObj_shift_div hconc (h • y) h2h, ?_, fun t ↦ ?_⟩
  · simpa only [sub_eq_add_neg] using concaveOn_valueObj_shift_div hconc (-(h • y)) h2h
  · rw [pgcLoss_apply, sub_div]

private lemma valueObj_sub_le {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) (t s : EuclideanSpace ℝ (Fin d)) :
    valueObj Z t - valueObj Z s ≤ B * ‖t - s‖ := by
  obtain ⟨z, hzZ, hzeq⟩ := exists_mem_valueObj_eq hZ.1 hZ.2.1 s
  have hle := valueObj_le hZ.2.1 t hzZ
  have hinner : ⟪t, z⟫ - ⟪s, z⟫ = ⟪t - s, z⟫ := (inner_sub_left t s z).symm
  have hcs := real_inner_le_norm (t - s) z
  have hmul : ‖t - s‖ * ‖z‖ ≤ B * ‖t - s‖ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hZ.2.2.2 z hzZ) (norm_nonneg (t - s))
  linarith

/-- Global `B`-Lipschitz continuity of `valueObj Z` under `HasBoundedFeasibleSet Z B`. -/
theorem valueObj_lipschitz {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) (t s : EuclideanSpace ℝ (Fin d)) :
    |valueObj Z t - valueObj Z s| ≤ B * ‖t - s‖ := by
  refine abs_le.2 ⟨?_, valueObj_sub_le hZ t s⟩
  have hswap := valueObj_sub_le hZ s t; rw [norm_sub_rev s t] at hswap; linarith

/-- Danskin differentiability of `valueObj Z`: if `Z` is nonempty and compact and `z₀` is the
unique minimizer of `z ↦ ⟪t, z⟫` on `Z`, then `valueObj Z` has gradient `z₀` at `t`. -/
theorem hasGradientAt_valueObj_of_unique {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) {t z₀ : EuclideanSpace ℝ (Fin d)}
    (hu : IsUniqueMinAt Z t z₀) : HasGradientAt (valueObj Z) z₀ t := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hZc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R' : ℝ := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hZR' : ∀ z ∈ Z, ‖z‖ ≤ R' := fun z hz ↦ by
    have hmem := hR hz; rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 1)
  set K : Set (EuclideanSpace ℝ (Fin d)) := Z \ Metric.ball z₀ ε
  have hKcomp : IsCompact K := hZc.diff Metric.isOpen_ball
  have hδ_ex : ∃ δ > 0, ∀ s ∈ Metric.ball t δ, ∀ z ∈ Z,
      ⟪s, z⟫ = valueObj Z s → ‖z - z₀‖ < ε := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · refine ⟨1, zero_lt_one, fun s _ z hz _ ↦ ?_⟩
      by_contra hnot
      have hzK : z ∈ K := ⟨hz, fun hb ↦ hnot (by simpa [Metric.mem_ball, dist_eq_norm] using hb)⟩
      rw [hKe] at hzK; exact hzK
    · obtain ⟨z₁, hz₁K, hz₁min⟩ := hKcomp.exists_isMinOn hKne
        (show ContinuousOn (fun z ↦ ⟪t, z⟫) K from
          (continuous_const.inner continuous_id).continuousOn)
      have hz₁ne : z₁ ≠ z₀ := fun heq ↦ hz₁K.2 (heq ▸ Metric.mem_ball_self hε)
      have hgap : 0 < ⟪t, z₁⟫ - ⟪t, z₀⟫ := sub_pos.2 (hu.2 z₁ hz₁K.1 hz₁ne)
      refine ⟨(⟪t, z₁⟫ - ⟪t, z₀⟫) / (2 * R'), by positivity, fun s hs z hz hzeq ↦ ?_⟩
      by_contra hnot
      have hzK : z ∈ K := ⟨hz, fun hb ↦ hnot (by simpa [Metric.mem_ball, dist_eq_norm] using hb)⟩
      have htz₁ : ⟪t, z₁⟫ ≤ ⟪t, z⟫ := hz₁min hzK
      have hdiff_inner : ⟪s, z⟫ - ⟪s, z₀⟫ = (⟪t, z⟫ - ⟪t, z₀⟫) + ⟪s - t, z - z₀⟫ := by
        rw [← inner_sub_right, ← inner_sub_right, ← inner_add_left, add_sub_cancel]
      have hcs := abs_real_inner_le_norm (s - t) (z - z₀)
      have hnorm_zz₀ : ‖z - z₀‖ ≤ 2 * R' :=
        (norm_sub_le z z₀).trans (by linarith [hZR' z hz, hZR' z₀ hu.1])
      have hst : ‖s - t‖ < (⟪t, z₁⟫ - ⟪t, z₀⟫) / (2 * R') := by
        simpa [Metric.mem_ball, dist_eq_norm] using hs
      have hprod : ‖s - t‖ * ‖z - z₀‖ < ⟪t, z₁⟫ - ⟪t, z₀⟫ := by
        calc ‖s - t‖ * ‖z - z₀‖
            ≤ ‖s - t‖ * (2 * R') := mul_le_mul_of_nonneg_left hnorm_zz₀ (norm_nonneg (s - t))
          _ < ((⟪t, z₁⟫ - ⟪t, z₀⟫) / (2 * R')) * (2 * R') :=
              mul_lt_mul_of_pos_right hst (by positivity)
          _ = ⟪t, z₁⟫ - ⟪t, z₀⟫ := div_mul_cancel₀ _ (by positivity)
      have hstrict : ⟪s, z₀⟫ < ⟪s, z⟫ := by linarith [(abs_le.1 hcs).1]
      have hle_s := valueObj_le hZc s hu.1
      linarith
  obtain ⟨δ, hδpos, hδ⟩ := hδ_ex
  filter_upwards [Metric.ball_mem_nhds t hδpos] with s hs
  obtain ⟨zs, hzsZ, hzseq⟩ := exists_mem_valueObj_eq hZne hZc s
  have hzs_ball := hδ s hs zs hzsZ hzseq
  have hVt : valueObj Z t = ⟪t, z₀⟫ :=
    IsLeast.csInf_eq ⟨⟨z₀, hu.1, rfl⟩, fun _ ⟨z, hz, hzeq⟩ ↦ hzeq ▸ hu.isMinOn hz⟩
  have hupper : valueObj Z s - valueObj Z t - ⟪z₀, s - t⟫ ≤ ε * ‖s - t‖ := by
    have hle := valueObj_le hZc s hu.1
    have hlin : ⟪s, z₀⟫ - ⟪t, z₀⟫ - ⟪z₀, s - t⟫ = 0 := by
      rw [← inner_sub_left, real_inner_comm z₀ (s - t), sub_self]
    linarith [mul_nonneg hε.le (norm_nonneg (s - t))]
  have hlower : -(ε * ‖s - t‖) ≤ valueObj Z s - valueObj Z t - ⟪z₀, s - t⟫ := by
    have hle := valueObj_le hZc t hzsZ
    have hlin : ⟪s, zs⟫ - ⟪t, zs⟫ - ⟪z₀, s - t⟫ = ⟪s - t, zs - z₀⟫ := by
      rw [← inner_sub_left, show ⟪z₀, s - t⟫ = ⟪s - t, z₀⟫ from real_inner_comm _ _,
        ← inner_sub_right]
    have hcs := abs_real_inner_le_norm (s - t) (zs - z₀)
    have hbd : ‖s - t‖ * ‖zs - z₀‖ ≤ ε * ‖s - t‖ := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hzs_ball.le (norm_nonneg (s - t))
    linarith [(abs_le.1 hcs).1]
  rw [Real.norm_eq_abs]; exact abs_le.2 ⟨hlower, hupper⟩

/-- Directional derivative identity `d/dλ V(t + λ y)|_{λ = 0} = trueDecisionLoss π t y` under
uniqueness of `π t`. -/
theorem hasDerivAt_valueObj_line_of_unique {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZc : IsCompact Z) {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hπ : IsPlugInPolicy Z π) (t y : EuclideanSpace ℝ (Fin d))
    (hu : IsUniqueMinAt Z t (π t)) :
    HasDerivAt (fun lam : ℝ ↦ valueObj Z (t + lam • y)) (trueDecisionLoss π t y) 0 := by
  have hgrad := hasGradientAt_valueObj_of_unique ⟨π t, (hπ t).1⟩ hZc hu
  have hline : HasDerivAt (fun lam : ℝ ↦ t + lam • y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add t
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    trueDecisionLoss_apply] using
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hgrad.hasFDerivAt hline (by simp)

/-- Unconditional supergradient inequality for `valueObj Z` at every point `t` without requiring
uniqueness. -/
theorem valueObj_le_add_inner_of_isPlugInPolicy {d : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin d))} (hZc : IsCompact Z)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (t s : EuclideanSpace ℝ (Fin d)) : valueObj Z s ≤ valueObj Z t + ⟪π t, s - t⟫ := by
  calc valueObj Z s ≤ ⟪s, π t⟫ := valueObj_le hZc s (hπ t).1
    _ = ⟪t, π t⟫ + ⟪s - t, π t⟫ := by rw [← inner_add_left, add_sub_cancel]
    _ = valueObj Z t + ⟪π t, s - t⟫ := by
        rw [valueObj_eq_inner_of_isPlugInPolicy hπ t,
          show ⟪s - t, π t⟫ = ⟪π t, s - t⟫ from real_inner_comm _ _]

end ConcavityAndDanskin

/-! ### Basic surrogate properties, sandwich bounds, and ramp-loss witness -/

section SurrogateProperties

private lemma abs_sub_div_le_of_lipschitz {a₁ a₂ b₁ b₂ L c r : ℝ} (hc : 0 < c)
    (h1 : |a₁ - b₁| ≤ L * r) (h2 : |a₂ - b₂| ≤ L * r) :
    |(a₁ - a₂) / c - (b₁ - b₂) / c| ≤ (2 * L / c) * r := by
  rw [← sub_div, abs_div, abs_of_pos hc,
    show (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) by ring]
  calc |(a₁ - b₁) - (a₂ - b₂)| / c
      ≤ (|a₁ - b₁| + |a₂ - b₂|) / c := div_le_div_of_nonneg_right (abs_sub _ _) hc.le
    _ ≤ (L * r + L * r) / c := div_le_div_of_nonneg_right (add_le_add h1 h2) hc.le
    _ = (2 * L / c) * r := by ring

/-- PGB loss is `(2 * B / h)`-Lipschitz in `t`. -/
theorem lipschitz_pgbLoss {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h)
    (y t t' : EuclideanSpace ℝ (Fin d)) :
    |pgbLoss Z h t y - pgbLoss Z h t' y| ≤ (2 * B / h) * ‖t - t'‖ := by
  have h2 := valueObj_lipschitz hZ (t - h • y) (t' - h • y)
  rw [show (t - h • y) - (t' - h • y) = t - t' by abel] at h2
  simpa only [pgbLoss_apply] using abs_sub_div_le_of_lipschitz hh (valueObj_lipschitz hZ t t') h2

/-- PGC loss is `(B / h)`-Lipschitz in `t`. -/
theorem lipschitz_pgcLoss {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h)
    (y t t' : EuclideanSpace ℝ (Fin d)) :
    |pgcLoss Z h t y - pgcLoss Z h t' y| ≤ (B / h) * ‖t - t'‖ := by
  have h1 := valueObj_lipschitz hZ (t + h • y) (t' + h • y)
  have h2 := valueObj_lipschitz hZ (t - h • y) (t' - h • y)
  rw [show (t + h • y) - (t' + h • y) = t - t' by abel] at h1
  rw [show (t - h • y) - (t' - h • y) = t - t' by abel] at h2
  have hbd := abs_sub_div_le_of_lipschitz (by positivity : 0 < 2 * h) h1 h2
  rw [show (2 * B / (2 * h)) * ‖t - t'‖ = (B / h) * ‖t - t'‖ by ring] at hbd
  simpa only [pgcLoss_apply] using hbd

/-- Norm bound `|pgbLoss Z h t y| ≤ B * ‖y‖`. -/
theorem abs_pgbLoss_le {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h)
    (t y : EuclideanSpace ℝ (Fin d)) : |pgbLoss Z h t y| ≤ B * ‖y‖ := by
  have hlip := valueObj_lipschitz hZ t (t - h • y)
  rw [show t - (t - h • y) = h • y by abel, norm_smul, Real.norm_of_nonneg hh.le] at hlip
  rw [pgbLoss_apply, abs_div, abs_of_pos hh]
  calc |valueObj Z t - valueObj Z (t - h • y)| / h
      ≤ (B * (h * ‖y‖)) / h := div_le_div_of_nonneg_right hlip hh.le
    _ = B * ‖y‖ := by field_simp [hh.ne']

/-- Uniform bound `|pgbLoss Z h t y| ≤ B` when `‖y‖ ≤ 1`. -/
theorem abs_pgbLoss_le_of_norm_le_one {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h)
    (t : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1) :
    |pgbLoss Z h t y| ≤ B :=
  (abs_pgbLoss_le hZ hh t y).trans (mul_le_of_le_one_right hZ.2.2.1.le hy)

/-- Norm bound `|pgcLoss Z h t y| ≤ B * ‖y‖`. -/
theorem abs_pgcLoss_le {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h)
    (t y : EuclideanSpace ℝ (Fin d)) : |pgcLoss Z h t y| ≤ B * ‖y‖ := by
  have hlip := valueObj_lipschitz hZ (t + h • y) (t - h • y)
  rw [show (t + h • y) - (t - h • y) = (2 * h) • y by module, norm_smul,
    Real.norm_of_nonneg (by positivity)] at hlip
  rw [pgcLoss_apply, abs_div, abs_of_pos (by positivity : 0 < 2 * h)]
  calc |valueObj Z (t + h • y) - valueObj Z (t - h • y)| / (2 * h)
      ≤ (B * (2 * h * ‖y‖)) / (2 * h) := div_le_div_of_nonneg_right hlip (by positivity)
    _ = B * ‖y‖ := by field_simp [hh.ne']

/-- Uniform bound `|pgcLoss Z h t y| ≤ B` when `‖y‖ ≤ 1`. -/
theorem abs_pgcLoss_le_of_norm_le_one {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h)
    (t : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ ≤ 1) :
    |pgcLoss Z h t y| ≤ B :=
  (abs_pgcLoss_le hZ hh t y).trans (mul_le_of_le_one_right hZ.2.2.1.le hy)

private lemma hasGradientAt_valueObj_shift {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) (t v z₀ : EuclideanSpace ℝ (Fin d))
    (hu : IsUniqueMinAt Z (t + v) z₀) : HasGradientAt (fun s ↦ valueObj Z (s + v)) z₀ t := by
  have hg := (hasGradientAt_valueObj_of_unique hZne hZc hu).hasFDerivAt.comp t
    ((hasFDerivAt_id t).add_const v)
  rw [ContinuousLinearMap.comp_id] at hg
  exact hasGradientAt_iff_hasFDerivAt.2 (by simpa only [Function.comp_def, id_eq] using hg)

private lemma hasGradientAt_diff_div {d : ℕ} {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g₁ g₂ t : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : c ≠ 0)
    (hf₁ : HasGradientAt f₁ g₁ t) (hf₂ : HasGradientAt f₂ g₂ t) :
    HasGradientAt (fun s ↦ (f₁ s - f₂ s) / c) ((1 / c) • (g₁ - g₂)) t := by
  have hsub : HasFDerivAt (fun s ↦ f₁ s - f₂ s)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (g₁ - g₂)) t := by
    convert hf₁.hasFDerivAt.sub hf₂.hasFDerivAt using 1
    ext v; simp
  have hinv := (hasFDerivAt_inv (𝕜 := ℝ) hc).comp t
    (hasFDerivAt_const (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d)) c t)
  refine hasGradientAt_iff_hasFDerivAt.2 ?_
  convert hsub.mul hinv using 1
  · ext s; simp [div_eq_mul_inv]
  · ext v; simp

/-- Pointwise gradient of `pgbLoss Z h · y` at `t` when `π t` and `π (t - h • y)` are unique
minimizers. -/
theorem hasGradientAt_pgbLoss_of_unique {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZc : IsCompact Z) {h : ℝ} (hh : 0 < h)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t y : EuclideanSpace ℝ (Fin d)} (hu₁ : IsUniqueMinAt Z t (π t))
    (hu₂ : IsUniqueMinAt Z (t - h • y) (π (t - h • y))) :
    HasGradientAt (fun s ↦ pgbLoss Z h s y) (pgbGrad π h t y) t := by
  have hZne : Z.Nonempty := ⟨π t, hu₁.1⟩
  have hg₁ := hasGradientAt_valueObj_of_unique hZne hZc hu₁
  have hg₂ : HasGradientAt (fun s ↦ valueObj Z (s - h • y)) (π (t - h • y)) t := by
    simpa only [sub_eq_add_neg] using hasGradientAt_valueObj_shift hZne hZc t (-(h • y))
      (π (t - h • y)) (by simpa only [sub_eq_add_neg] using hu₂)
  simpa only [pgbLoss_apply, pgbGrad_def] using hasGradientAt_diff_div hh.ne' hg₁ hg₂

/-- Pointwise gradient of `pgcLoss Z h · y` at `t` when `π (t + h • y)` and `π (t - h • y)` are
unique minimizers. -/
theorem hasGradientAt_pgcLoss_of_unique {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZc : IsCompact Z) {h : ℝ} (hh : 0 < h)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {t y : EuclideanSpace ℝ (Fin d)}
    (hu₁ : IsUniqueMinAt Z (t + h • y) (π (t + h • y)))
    (hu₂ : IsUniqueMinAt Z (t - h • y) (π (t - h • y))) :
    HasGradientAt (fun s ↦ pgcLoss Z h s y) (pgcGrad π h t y) t := by
  have hZne : Z.Nonempty := ⟨π (t + h • y), hu₁.1⟩
  have hg₁ := hasGradientAt_valueObj_shift hZne hZc t (h • y) (π (t + h • y)) hu₁
  have hg₂ : HasGradientAt (fun s ↦ valueObj Z (s - h • y)) (π (t - h • y)) t := by
    simpa only [sub_eq_add_neg] using hasGradientAt_valueObj_shift hZne hZc t (-(h • y))
      (π (t - h • y)) (by simpa only [sub_eq_add_neg] using hu₂)
  simpa only [pgcLoss_apply, pgcGrad_def] using
    hasGradientAt_diff_div (by positivity : 2 * h ≠ 0) hg₁ hg₂

/-- Pessimistic upper bound: backward differencing dominates the true decision loss. -/
theorem trueDecisionLoss_le_pgbLoss {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZc : IsCompact Z) {h : ℝ} (hh : 0 < h)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (t y : EuclideanSpace ℝ (Fin d)) : trueDecisionLoss π t y ≤ pgbLoss Z h t y := by
  have hVt := valueObj_eq_inner_of_isPlugInPolicy hπ t
  have hVsub := valueObj_le hZc (t - h • y) (hπ t).1
  rw [inner_sub_left, real_inner_smul_left] at hVsub
  rw [trueDecisionLoss_apply, pgbLoss_apply, le_div_iff₀ hh]; linarith

/-- Optimistic lower bound: forward differencing underestimates the true decision loss. -/
theorem pgfLoss_le_trueDecisionLoss {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZc : IsCompact Z) {h : ℝ} (hh : 0 < h)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (t y : EuclideanSpace ℝ (Fin d)) : pgfLoss Z h t y ≤ trueDecisionLoss π t y := by
  have hVt := valueObj_eq_inner_of_isPlugInPolicy hπ t
  have hVadd := valueObj_le hZc (t + h • y) (hπ t).1
  rw [inner_add_left, real_inner_smul_left] at hVadd
  rw [pgfLoss_apply, trueDecisionLoss_apply, div_le_iff₀ hh]; linarith

/-- Forward differencing is bounded above by central differencing. -/
theorem pgfLoss_le_pgcLoss {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) {h : ℝ} (hh : 0 < h)
    (t y : EuclideanSpace ℝ (Fin d)) : pgfLoss Z h t y ≤ pgcLoss Z h t y := by
  obtain ⟨π, hπ⟩ := exists_isPlugInPolicy hZne hZc
  rw [pgcLoss_eq_half_pgfLoss_add_pgbLoss]
  linarith [pgfLoss_le_trueDecisionLoss hZc hh hπ t y, trueDecisionLoss_le_pgbLoss hZc hh hπ t y]

/-- Central differencing is bounded above by backward differencing. -/
theorem pgcLoss_le_pgbLoss {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    (hZne : Z.Nonempty) (hZc : IsCompact Z) {h : ℝ} (hh : 0 < h)
    (t y : EuclideanSpace ℝ (Fin d)) : pgcLoss Z h t y ≤ pgbLoss Z h t y := by
  obtain ⟨π, hπ⟩ := exists_isPlugInPolicy hZne hZc
  rw [pgcLoss_eq_half_pgfLoss_add_pgbLoss]
  linarith [pgfLoss_le_trueDecisionLoss hZc hh hπ t y, trueDecisionLoss_le_pgbLoss hZc hh hπ t y]

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma inner_fin1_eq_mul (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

/-- On the unit interval `Z = closedBall 0 1 ⊆ ℝ^1`, `valueObj Z t = -‖t‖`. -/
theorem valueObj_closedBall_zero_one (t : EuclideanSpace ℝ (Fin 1)) :
    valueObj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) t = -‖t‖ := by
  set Z := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hZne : Z.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hZc : IsCompact Z := isCompact_closedBall 0 1
  refine le_antisymm ?_ (le_valueObj_of_forall hZne t fun z hz ↦ ?_)
  · by_cases ht : t = 0
    · simpa [ht] using valueObj_le hZc t (Metric.mem_closedBall_self zero_le_one)
    · have hnorm_pos : 0 < ‖t‖ := norm_pos_iff.2 ht
      set z₀ : EuclideanSpace ℝ (Fin 1) := (-‖t‖⁻¹) • t
      have hz₀ : z₀ ∈ Z := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg (inv_nonneg.2 hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
      have hinner : ⟪t, z₀⟫ = -‖t‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hnorm_pos.ne']
      exact (valueObj_le hZc t hz₀).trans_eq hinner
  · rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hcs := abs_real_inner_le_norm t z
    have hmul : ‖t‖ * ‖z‖ ≤ ‖t‖ := mul_le_of_le_one_right (norm_nonneg t) hz
    linarith [(abs_le.1 hcs).1]

/-- Explicit ramp formulas for PGB and PGC losses when `Z = [-1, 1]` and `y ∈ {-1, 1}`. -/
theorem rampExample_pgbLoss_pgcLoss {h : ℝ} (hh : 0 < h)
    (t y : EuclideanSpace ℝ (Fin 1)) (hy : y 0 = 1 ∨ y 0 = -1) :
    pgbLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) h t y =
      max (-1) (min 1 (1 - 2 * (t 0 * y 0) / h)) ∧
    pgcLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) h t y =
      max (-1) (min 1 (-(t 0 * y 0) / h)) := by
  set u : ℝ := t 0 * y 0
  have hy_abs : |y 0| = 1 := by rcases hy with h1 | h1 <;> simp [h1]
  have hy_sq : y 0 * y 0 = 1 := by rcases hy with h1 | h1 <;> norm_num [h1]
  have hV_shift (c : ℝ) :
      valueObj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) (t + c • y) = -|u + c| := by
    rw [valueObj_closedBall_zero_one, norm_fin1_eq_abs]
    have heq : (t + c • y) 0 * y 0 = u + c := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u]
      calc (t 0 + c * y 0) * y 0 = t 0 * y 0 + c * (y 0 * y 0) := by ring
        _ = t 0 * y 0 + c := by rw [hy_sq, mul_one]
    rw [show |u + c| = |(t + c • y) 0 * y 0| by rw [heq], abs_mul, hy_abs, mul_one]
  have hV_t : valueObj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) t = -|u| := by
    simpa only [zero_smul, add_zero] using hV_shift 0
  have hV_sub : valueObj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) (t - h • y) =
      -|u - h| := by simpa only [sub_eq_add_neg, neg_smul] using hV_shift (-h)
  have hV_add := hV_shift h
  refine ⟨?_, ?_⟩
  · rw [pgbLoss_apply, hV_t, hV_sub]
    rcases le_total u 0 with hu0 | hu0
    · have hpos : 0 ≤ (-2 * u) / h := div_nonneg (by linarith) hh.le
      have h1 : 1 ≤ 1 - 2 * u / h := by linarith [show (-2 * u) / h = -(2 * u / h) by ring]
      rw [abs_of_nonpos hu0, abs_of_nonpos (by linarith), min_eq_left h1,
        max_eq_right (by norm_num)]
      field_simp [hh.ne']; ring
    · rcases le_total u h with huh | huh
      · have hlo : -1 ≤ 1 - 2 * u / h := by
          linarith [(div_le_iff₀ hh).2 (by linarith : 2 * u ≤ 2 * h)]
        have hhi : 1 - 2 * u / h ≤ 1 := by linarith [div_nonneg (by linarith : 0 ≤ 2 * u) hh.le]
        rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith), min_eq_right hhi, max_eq_right hlo]
        field_simp [hh.ne']; ring
      · have hlo : 1 - 2 * u / h ≤ -1 := by
          linarith [(le_div_iff₀ hh).2 (by linarith : 2 * h ≤ 2 * u)]
        rw [abs_of_nonneg hu0, abs_of_nonneg (by linarith),
          min_eq_right (by linarith : 1 - 2 * u / h ≤ 1), max_eq_left hlo]
        field_simp [hh.ne']; ring
  · rw [pgcLoss_apply, hV_add, hV_sub]
    rcases le_total u (-h) with hu1 | hu1
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        min_eq_left ((le_div_iff₀ hh).2 (by linarith)), max_eq_right (by norm_num)]
      field_simp [hh.ne']; ring
    · rcases le_total u h with hu2 | hu2
      · have hlo : -1 ≤ -u / h := (le_div_iff₀ hh).2 (by linarith)
        have hhi : -u / h ≤ 1 := (div_le_iff₀ hh).2 (by linarith)
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), min_eq_right hhi,
          max_eq_right hlo]
        field_simp [hh.ne']; ring
      · have hhi : -u / h ≤ 1 := (div_le_iff₀ hh).2 (by linarith)
        have hlo : -u / h ≤ -1 := (div_le_iff₀ hh).2 (by linarith)
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          min_eq_right hhi, max_eq_left hlo]
        field_simp [hh.ne']; ring

end SurrogateProperties

/-! ### Unbiased gradients via dominated convergence -/

section UnbiasedGradients

private lemma hasGradientAt_integral_of_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {g : Ω → EuclideanSpace ℝ (Fin d)}
    {t : EuclideanSpace ℝ (Fin d)} {L M : ℝ} (hL : 0 ≤ L)
    (hf_meas : ∀ s, AEStronglyMeasurable (f s) μ) (hf_int : ∀ s, Integrable (f s) μ)
    (hf_lip : ∀ s ω, |f s ω - f t ω| ≤ L * ‖s - t‖)
    (hg_meas : AEStronglyMeasurable g μ) (hg_bnd : ∀ ω, ‖g ω‖ ≤ M)
    (hdiff : ∀ᵐ ω ∂μ, HasGradientAt (fun s ↦ f s ω) (g ω) t) :
    HasGradientAt (fun s ↦ ∫ ω, f s ω ∂μ) (∫ ω, g ω ∂μ) t := by
  have hg_int : Integrable g μ := Integrable.of_bound hg_meas M (Eventually.of_forall hg_bnd)
  let Q : EuclideanSpace ℝ (Fin d) → Ω → ℝ := fun s ω ↦
    ‖s - t‖⁻¹ * (f s ω - f t ω - ⟪g ω, s - t⟫)
  have hQ_int (s : EuclideanSpace ℝ (Fin d)) : ∫ ω, Q s ω ∂μ =
      ‖s - t‖⁻¹ * ((∫ ω, f s ω ∂μ) - (∫ ω, f t ω ∂μ) - ⟪∫ ω, g ω ∂μ, s - t⟫) := by
    let φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (s - t)
    have hinner_int : Integrable (fun ω ↦ ⟪g ω, s - t⟫) μ := by
      simpa only [Function.comp_def, φ, InnerProductSpace.toDual_apply_apply,
        real_inner_comm (s - t)] using φ.integrable_comp hg_int
    have hinner_eq : ∫ ω, ⟪g ω, s - t⟫ ∂μ = ⟪∫ ω, g ω ∂μ, s - t⟫ := by
      simpa only [φ, InnerProductSpace.toDual_apply_apply,
        real_inner_comm (s - t)] using φ.integral_comp_comm hg_int
    have hsub : Integrable (fun ω ↦ f s ω - f t ω) μ := (hf_int s).sub (hf_int t)
    simp only [Q, integral_const_mul]
    rw [integral_sub hsub hinner_int, integral_sub (hf_int s) (hf_int t), hinner_eq]
  have hQ_tend : Tendsto (fun s ↦ ∫ ω, Q s ω ∂μ) (𝓝 t) (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ from (integral_zero Ω ℝ).symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ L + M) ?_ ?_
      (integrable_const (L + M)) ?_
    · refine Eventually.of_forall fun s ↦ ?_
      let φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (s - t)
      have hinner_meas : AEStronglyMeasurable (fun ω ↦ ⟪g ω, s - t⟫) μ := by
        simpa only [Function.comp_def, φ, InnerProductSpace.toDual_apply_apply,
          real_inner_comm (s - t)] using φ.continuous.comp_aestronglyMeasurable hg_meas
      exact (((hf_meas s).sub (hf_meas t)).sub hinner_meas).const_mul _
    · refine Eventually.of_forall fun s ↦ Eventually.of_forall fun ω ↦ ?_
      dsimp only [Q]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg (s - t)))]
      by_cases hst : s = t
      · simp only [hst, sub_self, norm_zero, inv_zero, zero_mul]
        linarith [hL, norm_nonneg (g ω), hg_bnd ω]
      · have hst_pos : 0 < ‖s - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hst)
        have htri : |f s ω - f t ω - ⟪g ω, s - t⟫| ≤ (L + M) * ‖s - t‖ := by
          calc |f s ω - f t ω - ⟪g ω, s - t⟫|
              ≤ |f s ω - f t ω| + |⟪g ω, s - t⟫| := abs_sub _ _
            _ ≤ L * ‖s - t‖ + ‖g ω‖ * ‖s - t‖ :=
                add_le_add (hf_lip s ω) (abs_real_inner_le_norm (g ω) (s - t))
            _ ≤ L * ‖s - t‖ + M * ‖s - t‖ := by gcongr; exact hg_bnd ω
            _ = (L + M) * ‖s - t‖ := by ring
        calc ‖s - t‖⁻¹ * |f s ω - f t ω - ⟪g ω, s - t⟫|
            ≤ ‖s - t‖⁻¹ * ((L + M) * ‖s - t‖) :=
                mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hst_pos.le)
          _ = L + M := by field_simp [hst_pos.ne']
    · filter_upwards [hdiff] with ω hω
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have hQ_norm :
          (fun s ↦ ‖Q s ω‖) = fun s ↦ ‖s - t‖⁻¹ * ‖f s ω - f t ω - ⟪g ω, s - t⟫‖ :=
        funext fun s ↦ by
          dsimp only [Q]
          simp only [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (inv_nonneg.2 (norm_nonneg (s - t)))]
      exact hQ_norm ▸ hasGradientAt_iff_tendsto.1 hω
  rw [hasGradientAt_iff_tendsto]
  have hQ_norm_int :
      (fun s ↦ ‖s - t‖⁻¹ * ‖(∫ ω, f s ω ∂μ) - (∫ ω, f t ω ∂μ) - ⟪∫ ω, g ω ∂μ, s - t⟫‖) =
        fun s ↦ ‖∫ ω, Q s ω ∂μ‖ := funext fun s ↦ by
    rw [hQ_int]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg (s - t)))]
  exact hQ_norm_int ▸ (by simpa only [norm_zero] using hQ_tend.norm)

private lemma integrable_pgLoss_of_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_bnd : HasUnitBoundedResponse μ Y)
    {loss : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : ℝ} (hcont : ∀ s, Continuous (fun y ↦ loss Z h s y))
    (hbnd : ∀ s y, ‖y‖ ≤ 1 → |loss Z h s y| ≤ B) (s : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun ω ↦ loss Z h s (Y ω)) μ ∧
      Integrable (fun ω ↦ loss Z h s (Y ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ loss Z h s (Y ω)) μ :=
    ((hcont s).measurable.comp hY_meas).aestronglyMeasurable
  refine ⟨hmeas, Integrable.of_bound hmeas B ?_⟩
  filter_upwards [hY_bnd] with ω hω
  simpa only [Real.norm_eq_abs] using hbnd s (Y ω) hω

/-- Unbiased gradient interchange for PGB loss: when `π t` is unique and `π (t - h • Y ω)` is
unique `μ`-a.e., the gradient of `s ↦ E[pgbLoss Z h s Y]` at `t` equals `E[pgbGrad π h t Y]`. -/
theorem hasGradientAt_integral_pgbLoss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_bnd : HasUnitBoundedResponse μ Y)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hπ : IsPlugInPolicy Z π) (hπ_meas : Measurable π)
    {t : EuclideanSpace ℝ (Fin d)} (hu_t : IsUniqueMinAt Z t (π t))
    (hu_shift : ∀ᵐ ω ∂μ, IsUniqueMinAt Z (t - h • Y ω) (π (t - h • Y ω))) :
    HasGradientAt (fun s ↦ ∫ ω, pgbLoss Z h s (Y ω) ∂μ)
      (∫ ω, pgbGrad π h t (Y ω) ∂μ) t := by
  have hB : 0 < B := hZ.2.2.1
  have hcont : ∀ s, Continuous (fun y ↦ pgbLoss Z h s y) := fun s ↦ by
    have hVcont := continuous_valueObj hZ.1 hZ.2.1
    rw [show (fun y ↦ pgbLoss Z h s y) = fun y ↦ (valueObj Z s - valueObj Z (s - h • y)) / h by
      ext y; exact pgbLoss_apply Z h s y]
    exact (continuous_const.sub
      (hVcont.comp (continuous_const.sub (continuous_id.const_smul h)))).div_const h
  have hmi := integrable_pgLoss_of_bounded (Z := Z) (h := h) hY_meas hY_bnd hcont
    (fun s y hy ↦ abs_pgbLoss_le_of_norm_le_one hZ hh s hy)
  have hg_meas : AEStronglyMeasurable (fun ω ↦ pgbGrad π h t (Y ω)) μ := by
    rw [show (fun ω ↦ pgbGrad π h t (Y ω)) = fun ω ↦ h⁻¹ • (π t - π (t - h • Y ω)) from
      funext fun ω ↦ pgbGrad_apply π h t (Y ω)]
    have hsub_meas : Measurable (fun ω ↦ t - h • Y ω) :=
      measurable_const.sub (hY_meas.const_smul h)
    exact ((measurable_const.sub (hπ_meas.comp hsub_meas)).const_smul h⁻¹).aestronglyMeasurable
  have hg_bnd : ∀ ω, ‖pgbGrad π h t (Y ω)‖ ≤ 2 * B / h := fun ω ↦ by
    rw [pgbGrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le)]
    have htri : ‖π t - π (t - h • Y ω)‖ ≤ 2 * B :=
      (norm_sub_le _ _).trans (by linarith [hZ.2.2.2 _ (hπ t).1, hZ.2.2.2 _ (hπ (t - h • Y ω)).1])
    calc h⁻¹ * ‖π t - π (t - h • Y ω)‖ ≤ h⁻¹ * (2 * B) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hh.le)
      _ = 2 * B / h := by ring
  refine hasGradientAt_integral_of_lipschitz (L := 2 * B / h) (M := 2 * B / h) (by positivity)
    (fun s ↦ (hmi s).1) (fun s ↦ (hmi s).2) (fun s ω ↦ lipschitz_pgbLoss hZ hh (Y ω) s t)
    hg_meas hg_bnd ?_
  filter_upwards [hu_shift] with ω hω
  exact hasGradientAt_pgbLoss_of_unique hZ.2.1 hh hu_t hω

/-- Unbiased gradient interchange for PGC loss: when `π (t + h • Y ω)` and `π (t - h • Y ω)` are
both unique `μ`-a.e., the gradient of `s ↦ E[pgcLoss Z h s Y]` at `t` equals
`E[pgcGrad π h t Y]`. -/
theorem hasGradientAt_integral_pgcLoss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hZ : HasBoundedFeasibleSet Z B) {h : ℝ} (hh : 0 < h)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_bnd : HasUnitBoundedResponse μ Y)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hπ : IsPlugInPolicy Z π) (hπ_meas : Measurable π)
    {t : EuclideanSpace ℝ (Fin d)}
    (hu_shift : ∀ᵐ ω ∂μ,
      IsUniqueMinAt Z (t + h • Y ω) (π (t + h • Y ω)) ∧
      IsUniqueMinAt Z (t - h • Y ω) (π (t - h • Y ω))) :
    HasGradientAt (fun s ↦ ∫ ω, pgcLoss Z h s (Y ω) ∂μ)
      (∫ ω, pgcGrad π h t (Y ω) ∂μ) t := by
  have hB : 0 < B := hZ.2.2.1
  have hcont : ∀ s, Continuous (fun y ↦ pgcLoss Z h s y) := fun s ↦ by
    have hVcont := continuous_valueObj hZ.1 hZ.2.1
    rw [show (fun y ↦ pgcLoss Z h s y) =
        fun y ↦ (valueObj Z (s + h • y) - valueObj Z (s - h • y)) / (2 * h) by
      ext y; exact pgcLoss_apply Z h s y]
    have hp : Continuous (fun y ↦ valueObj Z (s + h • y)) :=
      hVcont.comp (continuous_const.add (continuous_id.const_smul h))
    have hm : Continuous (fun y ↦ valueObj Z (s - h • y)) :=
      hVcont.comp (continuous_const.sub (continuous_id.const_smul h))
    exact (hp.sub hm).div_const (2 * h)
  have hmi := integrable_pgLoss_of_bounded (Z := Z) (h := h) hY_meas hY_bnd hcont
    (fun s y hy ↦ abs_pgcLoss_le_of_norm_le_one hZ hh s hy)
  have hg_meas : AEStronglyMeasurable (fun ω ↦ pgcGrad π h t (Y ω)) μ := by
    rw [show (fun ω ↦ pgcGrad π h t (Y ω)) =
        fun ω ↦ (2 * h)⁻¹ • (π (t + h • Y ω) - π (t - h • Y ω)) from
      funext fun ω ↦ pgcGrad_apply π h t (Y ω)]
    have hadd_meas : Measurable (fun ω ↦ t + h • Y ω) :=
      measurable_const.add (hY_meas.const_smul h)
    have hsub_meas : Measurable (fun ω ↦ t - h • Y ω) :=
      measurable_const.sub (hY_meas.const_smul h)
    exact (((hπ_meas.comp hadd_meas).sub (hπ_meas.comp hsub_meas)).const_smul
      (2 * h)⁻¹).aestronglyMeasurable
  have hg_bnd : ∀ ω, ‖pgcGrad π h t (Y ω)‖ ≤ B / h := fun ω ↦ by
    rw [pgcGrad_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity))]
    have htri : ‖π (t + h • Y ω) - π (t - h • Y ω)‖ ≤ 2 * B :=
      (norm_sub_le _ _).trans
        (by linarith [hZ.2.2.2 _ (hπ (t + h • Y ω)).1, hZ.2.2.2 _ (hπ (t - h • Y ω)).1])
    calc (2 * h)⁻¹ * ‖π (t + h • Y ω) - π (t - h • Y ω)‖
        ≤ (2 * h)⁻¹ * (2 * B) := mul_le_mul_of_nonneg_left htri (inv_nonneg.2 (by positivity))
      _ = B / h := by field_simp [hh.ne']
  refine hasGradientAt_integral_of_lipschitz (L := B / h) (M := B / h) (by positivity)
    (fun s ↦ (hmi s).1) (fun s ↦ (hmi s).2) (fun s ω ↦ lipschitz_pgcLoss hZ hh (Y ω) s t)
    hg_meas hg_bnd ?_
  filter_upwards [hu_shift] with ω hω
  exact hasGradientAt_pgcLoss_of_unique hZ.2.1 hh hω.1 hω.2

end UnbiasedGradients

/-! ### Nonlinear problem reduction -/

section NonlinearReduction

/-- Infimal objective `inf_{w ∈ S} ⟪t, g w⟫` reduces to `valueObj (g '' S) t`. -/
theorem nonlinearReduction_valueObj {W : Type*} {d : ℕ}
    (g : W → EuclideanSpace ℝ (Fin d)) (S : Set W) (t : EuclideanSpace ℝ (Fin d)) :
    sInf ((fun w ↦ ⟪t, g w⟫) '' S) = valueObj (g '' S) t := by rw [valueObj_def, Set.image_image]

/-- Any optimal selector `πW` for `w ↦ ⟪t, g w⟫` over `S` induces a plug-in policy
`t ↦ g (πW t)` on the image feasible set `g '' S`. -/
theorem nonlinearReduction_isPlugInPolicy {W : Type*} {d : ℕ}
    (g : W → EuclideanSpace ℝ (Fin d)) (S : Set W) (πW : EuclideanSpace ℝ (Fin d) → W)
    (hπW : ∀ t, πW t ∈ S ∧ IsMinOn (fun w ↦ ⟪t, g w⟫) S (πW t)) :
    IsPlugInPolicy (g '' S) (fun t ↦ g (πW t)) := fun t ↦ by
  refine ⟨Set.mem_image_of_mem g (hπW t).1, ?_⟩
  rintro _ ⟨w, hw, rfl⟩; exact (hπW t).2 hw

end NonlinearReduction

/-! ### Counterexamples for source discrepancies -/

section ErrataCounterexamples

private lemma hasBoundedFeasibleSet_pmOne :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    HasBoundedFeasibleSet ({-y, y} : Set (EuclideanSpace ℝ (Fin 1))) 1 := by
  intro y
  have hy_norm : ‖y‖ = 1 := by rw [norm_fin1_eq_abs]; simp [y]
  refine ⟨⟨y, Set.mem_insert_of_mem _ rfl⟩, (Set.toFinite _).isCompact, zero_lt_one, ?_⟩
  rintro z (rfl | rfl) <;> simp [hy_norm]

private lemma valueObj_pmOne (s : EuclideanSpace ℝ (Fin 1)) :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    valueObj ({-y, y} : Set (EuclideanSpace ℝ (Fin 1))) s = -|s 0| := by
  intro y
  have hZ := hasBoundedFeasibleSet_pmOne
  have hin1 : ⟪s, y⟫ = s 0 := by rw [inner_fin1_eq_mul]; simp [y]
  have hin2 : ⟪s, -y⟫ = -(s 0) := by rw [inner_neg_right, hin1]
  refine le_antisymm ?_ (le_valueObj_of_forall hZ.1 s fun z hz ↦ ?_)
  · by_cases hs : 0 ≤ s 0
    · rw [abs_of_nonneg hs, ← hin2]; exact valueObj_le hZ.2.1 s (Set.mem_insert _ _)
    · rw [abs_of_neg (not_le.1 hs), neg_neg, ← hin1]
      exact valueObj_le hZ.2.1 s (Set.mem_insert_of_mem _ rfl)
  · rcases hz with rfl | rfl
    · rw [hin2]; exact neg_le_neg (le_abs_self _)
    · rw [hin1]; exact (neg_le_neg (neg_le_abs (s 0))).trans_eq (neg_neg (s 0))

/-- Counterexample to the mixed PGC-PGB Lipschitz inequality: on `d = 1`, `Z = {-1, 1}`, `h = 1`,
`y = 1`, `t = t' = 0`, all boundedness hypotheses hold with `B = 1`, yet
`|pgcLoss Z 1 t y - pgbLoss Z 1 t' y| = 1 > 0 = (1 / 1) * ‖t - t'‖`. -/
theorem errata_sl_properties_pgc_pgb_counterexample :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let Z : Set (EuclideanSpace ℝ (Fin 1)) := {-y, y}
    let t : EuclideanSpace ℝ (Fin 1) := 0
    HasBoundedFeasibleSet Z 1 ∧ 0 < (1 : ℝ) ∧ ‖y‖ ≤ 1 ∧
      (1 / 1 : ℝ) * ‖t - t‖ < |pgcLoss Z 1 t y - pgbLoss Z 1 t y| := by
  intro y Z t
  have hy_norm : ‖y‖ = 1 := by rw [norm_fin1_eq_abs]; simp [y]
  have hpgc : pgcLoss Z 1 t y = 0 := by
    dsimp only [Z]; rw [pgcLoss_apply, valueObj_pmOne, valueObj_pmOne]; simp [t, y]
  have hpgb : pgbLoss Z 1 t y = 1 := by
    dsimp only [Z]; rw [pgbLoss_apply, valueObj_pmOne, valueObj_pmOne]; simp [t, y]
  refine ⟨hasBoundedFeasibleSet_pmOne, zero_lt_one, hy_norm.le, ?_⟩
  rw [hpgc, hpgb, sub_self, norm_zero, mul_zero]; norm_num

/-- Counterexample showing the uniqueness hypothesis is required in the unbiased gradient theorem:
on `d = 1`, `Z = {-1, 1}`, `h = 1`, `Y ≡ 1` under `Measure.dirac ()`, all boundedness and
measurability hypotheses hold (`B = 1`, `‖Y‖ = 1`), yet `s ↦ ∫ ω, pgbLoss Z 1 s (Y ω) ∂μ` is not
differentiable at `t = 0`. -/
theorem errata_unbiasedGradients_kink_counterexample :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let Z : Set (EuclideanSpace ℝ (Fin 1)) := {-y, y}
    let μ : Measure Unit := Measure.dirac ()
    let Y : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ y
    IsProbabilityMeasure μ ∧ HasBoundedFeasibleSet Z 1 ∧ 0 < (1 : ℝ) ∧
      Measurable Y ∧ HasUnitBoundedResponse μ Y ∧
      (∃ π, IsPlugInPolicy Z π ∧ Measurable π) ∧
      ¬ DifferentiableAt ℝ (fun s ↦ ∫ ω, pgbLoss Z 1 s (Y ω) ∂μ) 0 := by
  classical
  intro y Z μ Y
  have hy_norm : ‖y‖ = 1 := by rw [norm_fin1_eq_abs]; simp [y]
  have hπ_ex : ∃ π, IsPlugInPolicy Z π ∧ Measurable π := by
    refine ⟨fun s ↦ if 0 ≤ s 0 then -y else y, fun s ↦ ?_, ?_⟩
    · by_cases hs : 0 ≤ s 0
      · simp only [hs, ite_true]
        refine ⟨by simp [Z], fun z hz ↦ ?_⟩
        rcases hz with rfl | rfl
        · exact le_rfl
        · change ⟪s, -y⟫ ≤ ⟪s, y⟫
          rw [inner_neg_right, inner_fin1_eq_mul]; simp [y]; linarith
      · simp only [hs, ite_false]
        refine ⟨by simp [Z], fun z hz ↦ ?_⟩
        rcases hz with rfl | rfl
        · change ⟪s, y⟫ ≤ ⟪s, -y⟫
          rw [inner_neg_right, inner_fin1_eq_mul]; simp [y]; linarith [not_le.1 hs]
        · exact le_rfl
    · have h0 : Measurable (fun s : EuclideanSpace ℝ (Fin 1) ↦ s 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      exact Measurable.ite
        (measurableSet_le measurable_const h0) measurable_const measurable_const
  refine ⟨inferInstance, hasBoundedFeasibleSet_pmOne, zero_lt_one, measurable_const,
    Eventually.of_forall (fun _ ↦ hy_norm.le), hπ_ex, ?_⟩
  intro hdiff
  have hF_eq : ∀ s : EuclideanSpace ℝ (Fin 1),
      (∫ ω, pgbLoss Z 1 s (Y ω) ∂μ) = |s 0 - 1| - |s 0| := fun s ↦ by
    rw [integral_dirac]; simp only [Y, pgbLoss_apply, one_smul, div_one]; dsimp only [Z]
    rw [valueObj_pmOne, valueObj_pmOne]; simp [y]; ring
  have hline : HasDerivAt (fun lam : ℝ ↦ |lam - 1| - |lam|)
      (fderiv ℝ (fun s ↦ ∫ ω, pgbLoss Z 1 s (Y ω) ∂μ) 0 y) 0 := by
    have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hdiff.hasFDerivAt
      ((hasDerivAt_id (0 : ℝ)).smul_const y) (by simp)
    have hfun : (fun lam : ℝ ↦ ∫ ω, pgbLoss Z 1 (lam • y) (Y ω) ∂μ) =
        fun lam : ℝ ↦ |lam - 1| - |lam| := funext fun lam ↦ by rw [hF_eq]; simp [y]
    simpa only [Function.comp_def, id_eq, one_smul, hfun] using hcomp
  set L : ℝ := fderiv ℝ (fun s ↦ ∫ ω, pgbLoss Z 1 s (Y ω) ∂μ) 0 y
  have hr : Tendsto (fun lam : ℝ ↦ (|lam - 1| - |lam| - 1) / lam) (𝓝[>] 0) (𝓝 L) := by
    simpa [slope_def_field, div_eq_inv_mul] using hline.tendsto_slope_zero_right
  have hl : Tendsto (fun lam : ℝ ↦ (|lam - 1| - |lam| - 1) / lam) (𝓝[<] 0) (𝓝 L) := by
    simpa [slope_def_field, div_eq_inv_mul] using hline.tendsto_slope_zero_left
  have hr_eq : Tendsto (fun _ : ℝ ↦ (-2 : ℝ)) (𝓝[>] 0) (𝓝 L) := by
    refine hr.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with lam hlam
    rw [abs_of_nonpos (by linarith [hlam.2]), abs_of_nonneg hlam.1.le]
    field_simp [hlam.1.ne']; ring
  have hl_eq : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[<] 0) (𝓝 L) := by
    refine hl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam < 0)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hlam.le]; simp
  linarith [tendsto_nhds_unique hr_eq tendsto_const_nhds,
    tendsto_nhds_unique hl_eq tendsto_const_nhds]

/-- Counterexample showing the uniqueness hypothesis is required for PGC in the unbiased gradient
theorem: on `d = 1`, `Z = {-1, 1}`, `h = 1`, `Y ≡ 1` under `Measure.dirac ()`, all boundedness and
measurability hypotheses hold (`B = 1`, `‖Y‖ = 1`), yet `s ↦ ∫ ω, pgcLoss Z 1 s (Y ω) ∂μ` is not
differentiable at `t = 1`. -/
theorem errata_unbiasedGradients_pgc_kink_counterexample :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let Z : Set (EuclideanSpace ℝ (Fin 1)) := {-y, y}
    let μ : Measure Unit := Measure.dirac ()
    let Y : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ y
    IsProbabilityMeasure μ ∧ HasBoundedFeasibleSet Z 1 ∧ 0 < (1 : ℝ) ∧
      Measurable Y ∧ HasUnitBoundedResponse μ Y ∧
      (∃ π, IsPlugInPolicy Z π ∧ Measurable π) ∧
      ¬ DifferentiableAt ℝ (fun s ↦ ∫ ω, pgcLoss Z 1 s (Y ω) ∂μ) y := by
  classical
  intro y Z μ Y
  have hy_norm : ‖y‖ = 1 := by rw [norm_fin1_eq_abs]; simp [y]
  have hπ_ex : ∃ π, IsPlugInPolicy Z π ∧ Measurable π := by
    refine ⟨fun s ↦ if 0 ≤ s 0 then -y else y, fun s ↦ ?_, ?_⟩
    · by_cases hs : 0 ≤ s 0
      · simp only [hs, ite_true]
        refine ⟨by simp [Z], fun z hz ↦ ?_⟩
        rcases hz with rfl | rfl
        · exact le_rfl
        · change ⟪s, -y⟫ ≤ ⟪s, y⟫
          rw [inner_neg_right, inner_fin1_eq_mul]; simp [y]; linarith
      · simp only [hs, ite_false]
        refine ⟨by simp [Z], fun z hz ↦ ?_⟩
        rcases hz with rfl | rfl
        · change ⟪s, y⟫ ≤ ⟪s, -y⟫
          rw [inner_neg_right, inner_fin1_eq_mul]; simp [y]; linarith [not_le.1 hs]
        · exact le_rfl
    · have h0 : Measurable (fun s : EuclideanSpace ℝ (Fin 1) ↦ s 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      exact Measurable.ite
        (measurableSet_le measurable_const h0) measurable_const measurable_const
  refine ⟨inferInstance, hasBoundedFeasibleSet_pmOne, zero_lt_one, measurable_const,
    Eventually.of_forall (fun _ ↦ hy_norm.le), hπ_ex, ?_⟩
  intro hdiff
  have hF_eq : ∀ s : EuclideanSpace ℝ (Fin 1),
      (∫ ω, pgcLoss Z 1 s (Y ω) ∂μ) = (|s 0 - 1| - |s 0 + 1|) / 2 := fun s ↦ by
    rw [integral_dirac]; simp only [Y, pgcLoss_apply, one_smul]; dsimp only [Z]
    rw [valueObj_pmOne, valueObj_pmOne]; simp [y]; ring
  have hline : HasDerivAt (fun lam : ℝ ↦ (|lam| - |lam + 2|) / 2)
      (fderiv ℝ (fun s ↦ ∫ ω, pgcLoss Z 1 s (Y ω) ∂μ) y y) 0 := by
    have hcomp := HasFDerivAt.comp_hasDerivAt_of_eq 0 hdiff.hasFDerivAt
      (((hasDerivAt_id (0 : ℝ)).smul_const y).const_add y) (by simp)
    have hfun : (fun lam : ℝ ↦ ∫ ω, pgcLoss Z 1 (y + lam • y) (Y ω) ∂μ) =
        fun lam : ℝ ↦ (|lam| - |lam + 2|) / 2 := funext fun lam ↦ by
      rw [hF_eq]; simp [y]; ring_nf
    simpa only [Function.comp_def, id_eq, one_smul, hfun] using hcomp
  set L : ℝ := fderiv ℝ (fun s ↦ ∫ ω, pgcLoss Z 1 s (Y ω) ∂μ) y y
  have hr : Tendsto (fun lam : ℝ ↦ ((|lam| - |lam + 2|) / 2 - (-1)) / lam) (𝓝[>] 0) (𝓝 L) := by
    simpa [slope_def_field, div_eq_inv_mul] using hline.tendsto_slope_zero_right
  have hl : Tendsto (fun lam : ℝ ↦ ((|lam| - |lam + 2|) / 2 - (-1)) / lam) (𝓝[<] 0) (𝓝 L) := by
    simpa [slope_def_field, div_eq_inv_mul] using hline.tendsto_slope_zero_left
  have hr_eq : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 L) := by
    refine hr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [abs_of_nonneg hlam.le, abs_of_nonneg (by linarith)]
    simp
  have hl_eq : Tendsto (fun _ : ℝ ↦ (-1 : ℝ)) (𝓝[<] 0) (𝓝 L) := by
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 0)] with lam hlam
    rw [abs_of_nonpos hlam.2.le, abs_of_nonneg (by linarith [hlam.1])]
    field_simp [hlam.2.ne]; ring
  linarith [tendsto_nhds_unique hr_eq tendsto_const_nhds,
    tendsto_nhds_unique hl_eq tendsto_const_nhds]

end ErrataCounterexamples

end Papers.arxiv_2402_03256

end

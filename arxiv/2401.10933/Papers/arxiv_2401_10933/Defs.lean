

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On the class of almost
   subadditive weight functions", arXiv:2401.10933, https://arxiv.org/abs/2401.10933, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128682. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Ultradifferentiable.Weight
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Almost Subadditive Weight Functions, Growth Conditions, and the Growth Index

Canonical definitions and basic structural equivalences for weight functions `ω : ℝ → ℝ`,
Braun–Meise–Taylor (BMT) growth conditions `(ω_1)`–`(ω_5)`, `(ω_nq)`, `(ω_snq)`, almost
subadditivity and generalized almost subadditivity, the growth index `γ(ω)`, and associated
weight functions `ω_M` of logarithmic-convex weight sequences `M : ℕ → ℝ`.

## Main declarations

* `Ultradifferentiable.IsWeightFun`: weight functions `ω : ℝ → ℝ` that are nonnegative and
  monotone on `[0, +∞)` and satisfy `ω(t) → +∞` as `t → +∞`.
* `Ultradifferentiable.HasOmega1`, `Ultradifferentiable.HasOmega2`,
  `Ultradifferentiable.HasOmega3`, `Ultradifferentiable.HasOmega4`,
  `Ultradifferentiable.HasOmega5`, `Ultradifferentiable.IsNonQuasianalyticWeightFun`,
  `Ultradifferentiable.IsQuasianalyticWeightFun`, `Ultradifferentiable.HasStrongNonQuasianalytic`,
  `Ultradifferentiable.IsNormalizedWeightFun`, `Ultradifferentiable.IsBMTWeight`: standard growth,
  regularity, normalization, and (non-)quasianalyticity conditions for weight functions.
* `Ultradifferentiable.WeightDominates`, `Ultradifferentiable.WeightEquiv`: asymptotic dominance
  `σ ≼ τ` (`τ = O(σ)` at `+∞`) and asymptotic equivalence `σ ∼ τ` of weight functions.
* `Ultradifferentiable.IsAlmostSubadditiveFrom`, `Ultradifferentiable.IsAlmostSubadditive`,
  `Ultradifferentiable.IsGenAlmostSubadditive`, `Ultradifferentiable.IsSubadditiveWeight`:
  subadditivity, almost subadditivity, and generalized almost subadditivity from threshold `q₀`.
* `Ultradifferentiable.HasGrowthProp`, `Ultradifferentiable.growthIndex`,
  `Ultradifferentiable.kappaWeight`, `Ultradifferentiable.rpowWeight`,
  `Ultradifferentiable.abaninInterval`: the growth property `(P_{ω, γ})`, the `ENNReal`-valued
  growth index `γ(ω)`, the integral transform `κ_ω`, the power substitution `ω^{1/s}`, and the
  parameter interval `ℐ_ω`.
* `Ultradifferentiable.IsLCWeightSeq`, `Ultradifferentiable.HasSeqModerateGrowth`,
  `Ultradifferentiable.IsNonQuasianalyticSeq`, `Ultradifferentiable.IsQuasianalyticSeq`,
  `Ultradifferentiable.HasBeta3`, `Ultradifferentiable.SeqEquiv`,
  `Ultradifferentiable.assocWeightFun`: the weight-sequence class `ℒ𝒞`, moderate growth `(mg)`,
  sequence (non-)quasianalyticity `(nq)`, condition `(β_3)`, sequence equivalence, the associated
  weight function `ω_M` on `ℝ`, and equivalence bridges to `IsWeightSeq`, `IsProperWeight`,
  `HasModerateGrowth`, `ExpEquiv`, and `assocWeight`.

## Source correspondence

Corresponds to Sections 2.1–2.4 and 3.1 of
`Comparisonweightfunction.tex`:
* `\label{weightfctdef}`: `IsWeightFun`, `IsWeightFun.nonneg`, `IsWeightFun.mono`,
  `IsWeightFun.tendsto_atTop`.
* `\label{growthsection}`, `\label{almostsubadd}`, `\label{almostsubaddgeneral}`: `HasOmega1`,
  `HasOmega2`, `HasOmega3`, `HasOmega4`, `HasOmega5`, `IsNonQuasianalyticWeightFun`,
  `IsQuasianalyticWeightFun`, `HasStrongNonQuasianalytic`, `IsNormalizedWeightFun`, `IsBMTWeight`,
  `WeightDominates`, `WeightEquiv`, `IsAlmostSubadditiveFrom`, `IsAlmostSubadditive`,
  `IsGenAlmostSubadditive`, `IsSubadditiveWeight`, `IsSubadditiveWeight.isAlmostSubadditive`.
* `\label{growthindexsect}`, `\label{fctkappa}`, `\label{powersubform}`, `\label{Abaninmainthm}`:
  `HasGrowthProp`, `growthIndex`, `kappaWeight`, `rpowWeight`, `abaninInterval`.
* `\label{assofuncsection}`, `\label{beta3}`: `IsLCWeightSeq`,
  `isLCWeightSeq_iff_isWeightSeq_and_isProperWeight`, `HasSeqModerateGrowth`,
  `hasSeqModerateGrowth_iff_hasModerateGrowth`, `IsNonQuasianalyticSeq`, `IsQuasianalyticSeq`,
  `HasBeta3`, `SeqEquiv`, `seqEquiv_iff_expEquiv`, `assocWeightFun`,
  `assocWeightFun_eq_assocWeight`.

-/

open Asymptotics Filter MeasureTheory Topology
open Ultradifferentiable

namespace Papers.arxiv_2401_10933

namespace Ultradifferentiable

@[expose] public section

/-! ### Weight functions -/

/-- A weight function `ω : ℝ → ℝ` on `[0, +∞)`: nonnegative on `[0, +∞)`, monotone on `[0, +∞)`,
and tending to `+∞` as `t → +∞`. -/
def IsWeightFun (ω : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0) ∧ Tendsto ω atTop atTop

theorem isWeightFun_def (ω : ℝ → ℝ) :
    IsWeightFun ω = ((∀ t ≥ 0, 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0) ∧ Tendsto ω atTop atTop) := rfl

@[simp, grind =]
theorem isWeightFun_iff (ω : ℝ → ℝ) :
    IsWeightFun ω ↔ (∀ t ≥ 0, 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0) ∧ Tendsto ω atTop atTop :=
  Iff.rfl

/-- Nonnegativity of a weight function on `[0, +∞)`. -/
theorem IsWeightFun.nonneg {ω : ℝ → ℝ} (hω : IsWeightFun ω) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t :=
  hω.1 t ht

/-- Monotonicity of a weight function on `[0, +∞)`. -/
theorem IsWeightFun.mono {ω : ℝ → ℝ} (hω : IsWeightFun ω) : MonotoneOn ω (Set.Ici 0) :=
  hω.2.1

/-- Divergence of a weight function to `+∞` as `t → +∞`. -/
theorem IsWeightFun.tendsto_atTop {ω : ℝ → ℝ} (hω : IsWeightFun ω) : Tendsto ω atTop atTop :=
  hω.2.2

/-- Pointwise monotonicity `ω s ≤ ω t` for `0 ≤ s ≤ t` when `ω` is a weight function. -/
theorem IsWeightFun.le_of_le {ω : ℝ → ℝ} (hω : IsWeightFun ω) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : ω s ≤ ω t :=
  hω.mono hs (hs.trans hst) hst

/-! ### Growth conditions, BMT weights, equivalence, and almost subadditivity -/

/-- Growth condition `(ω_1)`: `ω(2t) = O(ω(t))` as `t → +∞`. -/
def HasOmega1 (ω : ℝ → ℝ) : Prop :=
  (fun t ↦ ω (2 * t)) =O[atTop] ω

theorem hasOmega1_def (ω : ℝ → ℝ) :
    HasOmega1 ω = ((fun t ↦ ω (2 * t)) =O[atTop] ω) := rfl

@[simp, grind =]
theorem hasOmega1_iff (ω : ℝ → ℝ) :
    HasOmega1 ω ↔ (fun t ↦ ω (2 * t)) =O[atTop] ω := Iff.rfl

/-- Growth condition `(ω_2)`: `ω(t) = O(t)` as `t → +∞`. -/
def HasOmega2 (ω : ℝ → ℝ) : Prop :=
  ω =O[atTop] (id : ℝ → ℝ)

theorem hasOmega2_def (ω : ℝ → ℝ) :
    HasOmega2 ω = (ω =O[atTop] (id : ℝ → ℝ)) := rfl

@[simp, grind =]
theorem hasOmega2_iff (ω : ℝ → ℝ) :
    HasOmega2 ω ↔ ω =O[atTop] (id : ℝ → ℝ) := Iff.rfl

/-- Growth condition `(ω_3)`: `log(t) = o(ω(t))` as `t → +∞`. -/
def HasOmega3 (ω : ℝ → ℝ) : Prop :=
  Real.log =o[atTop] ω

theorem hasOmega3_def (ω : ℝ → ℝ) :
    HasOmega3 ω = (Real.log =o[atTop] ω) := rfl

@[simp, grind =]
theorem hasOmega3_iff (ω : ℝ → ℝ) :
    HasOmega3 ω ↔ Real.log =o[atTop] ω := Iff.rfl

/-- Convexity condition `(ω_4)`: `t ↦ ω(exp t)` is convex on `ℝ`. -/
def HasOmega4 (ω : ℝ → ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun t : ℝ ↦ ω (Real.exp t))

theorem hasOmega4_def (ω : ℝ → ℝ) :
    HasOmega4 ω = ConvexOn ℝ Set.univ (fun t : ℝ ↦ ω (Real.exp t)) := rfl

@[simp, grind =]
theorem hasOmega4_iff (ω : ℝ → ℝ) :
    HasOmega4 ω ↔ ConvexOn ℝ Set.univ (fun t : ℝ ↦ ω (Real.exp t)) := Iff.rfl

/-- Growth condition `(ω_5)`: `ω(t) = o(t)` as `t → +∞`. -/
def HasOmega5 (ω : ℝ → ℝ) : Prop :=
  ω =o[atTop] (id : ℝ → ℝ)

theorem hasOmega5_def (ω : ℝ → ℝ) :
    HasOmega5 ω = (ω =o[atTop] (id : ℝ → ℝ)) := rfl

@[simp, grind =]
theorem hasOmega5_iff (ω : ℝ → ℝ) :
    HasOmega5 ω ↔ ω =o[atTop] (id : ℝ → ℝ) := Iff.rfl

/-- Condition `(ω_5)` implies `(ω_2)`. -/
theorem HasOmega5.hasOmega2 {ω : ℝ → ℝ} (h : HasOmega5 ω) : HasOmega2 ω :=
  h.isBigO

/-- Non-quasianalyticity condition `(ω_nq)` for a weight function:
`t ↦ ω(t) / t^2` is integrable on `[1, +∞)`. -/
def IsNonQuasianalyticWeightFun (ω : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t ↦ ω t / t ^ 2) (Set.Ici 1)

theorem isNonQuasianalyticWeightFun_def (ω : ℝ → ℝ) :
    IsNonQuasianalyticWeightFun ω = IntegrableOn (fun t ↦ ω t / t ^ 2) (Set.Ici 1) := rfl

@[simp, grind =]
theorem isNonQuasianalyticWeightFun_iff (ω : ℝ → ℝ) :
    IsNonQuasianalyticWeightFun ω ↔ IntegrableOn (fun t ↦ ω t / t ^ 2) (Set.Ici 1) := Iff.rfl

/-- Quasianalyticity of a weight function: failure of `(ω_nq)`. -/
def IsQuasianalyticWeightFun (ω : ℝ → ℝ) : Prop :=
  ¬ IsNonQuasianalyticWeightFun ω

theorem isQuasianalyticWeightFun_def (ω : ℝ → ℝ) :
    IsQuasianalyticWeightFun ω = ¬ IsNonQuasianalyticWeightFun ω := rfl

@[simp, grind =]
theorem isQuasianalyticWeightFun_iff (ω : ℝ → ℝ) :
    IsQuasianalyticWeightFun ω ↔ ¬ IsNonQuasianalyticWeightFun ω := Iff.rfl

/-- Strong non-quasianalyticity condition `(ω_snq)`: there exists `C > 0` such that for every
`y > 0`, `t ↦ ω(y * t) / t^2` is integrable on `[1, +∞)` with integral bounded by `C * ω(y) + C`. -/
def HasStrongNonQuasianalytic (ω : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∀ y > 0,
    IntegrableOn (fun t ↦ ω (y * t) / t ^ 2) (Set.Ici 1) ∧
      ∫ t in Set.Ici 1, ω (y * t) / t ^ 2 ≤ C * ω y + C

theorem hasStrongNonQuasianalytic_def (ω : ℝ → ℝ) :
    HasStrongNonQuasianalytic ω =
      (∃ C > 0, ∀ y > 0,
        IntegrableOn (fun t ↦ ω (y * t) / t ^ 2) (Set.Ici 1) ∧
          ∫ t in Set.Ici 1, ω (y * t) / t ^ 2 ≤ C * ω y + C) := rfl

@[simp, grind =]
theorem hasStrongNonQuasianalytic_iff (ω : ℝ → ℝ) :
    HasStrongNonQuasianalytic ω ↔
      ∃ C > 0, ∀ y > 0,
        IntegrableOn (fun t ↦ ω (y * t) / t ^ 2) (Set.Ici 1) ∧
          ∫ t in Set.Ici 1, ω (y * t) / t ^ 2 ≤ C * ω y + C := Iff.rfl

/-- Strong non-quasianalyticity implies non-quasianalyticity. -/
theorem HasStrongNonQuasianalytic.isNonQuasianalyticWeightFun {ω : ℝ → ℝ}
    (h : HasStrongNonQuasianalytic ω) : IsNonQuasianalyticWeightFun ω := by
  rcases h with ⟨_, _, hy⟩
  simpa [one_mul] using (hy 1 zero_lt_one).1

/-- Normalization of a weight function: `ω(t) = 0` for all `t ∈ [0, 1]`. -/
def IsNormalizedWeightFun (ω : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 1, ω t = 0

theorem isNormalizedWeightFun_def (ω : ℝ → ℝ) :
    IsNormalizedWeightFun ω = (∀ t ∈ Set.Icc 0 1, ω t = 0) := rfl

@[simp, grind =]
theorem isNormalizedWeightFun_iff (ω : ℝ → ℝ) :
    IsNormalizedWeightFun ω ↔ ∀ t ∈ Set.Icc 0 1, ω t = 0 := Iff.rfl

/-- A normalized weight function vanishes at `0`. -/
theorem IsNormalizedWeightFun.map_zero {ω : ℝ → ℝ} (h : IsNormalizedWeightFun ω) : ω 0 = 0 :=
  h 0 ⟨le_rfl, zero_le_one⟩

/-- A normalized weight function vanishes at `1`. -/
theorem IsNormalizedWeightFun.map_one {ω : ℝ → ℝ} (h : IsNormalizedWeightFun ω) : ω 1 = 0 :=
  h 1 ⟨zero_le_one, le_rfl⟩

/-- A Braun–Meise–Taylor (BMT) weight function: a weight function `ω` that is continuous on
`[0, +∞)`, satisfies `ω(0) = 0`, and has properties `(ω_1)`, `(ω_3)`, and `(ω_4)`. -/
def IsBMTWeight (ω : ℝ → ℝ) : Prop :=
  IsWeightFun ω ∧ ContinuousOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
    HasOmega1 ω ∧ HasOmega3 ω ∧ HasOmega4 ω

theorem isBMTWeight_def (ω : ℝ → ℝ) :
    IsBMTWeight ω = (IsWeightFun ω ∧ ContinuousOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
      HasOmega1 ω ∧ HasOmega3 ω ∧ HasOmega4 ω) := rfl

@[simp, grind =]
theorem isBMTWeight_iff (ω : ℝ → ℝ) :
    IsBMTWeight ω ↔ IsWeightFun ω ∧ ContinuousOn ω (Set.Ici 0) ∧ ω 0 = 0 ∧
      HasOmega1 ω ∧ HasOmega3 ω ∧ HasOmega4 ω := Iff.rfl

/-- Underlying weight-function structure of a BMT weight. -/
theorem IsBMTWeight.isWeightFun {ω : ℝ → ℝ} (h : IsBMTWeight ω) : IsWeightFun ω :=
  h.1

/-- Continuity on `[0, +∞)` of a BMT weight. -/
theorem IsBMTWeight.continuousOn {ω : ℝ → ℝ} (h : IsBMTWeight ω) :
    ContinuousOn ω (Set.Ici 0) :=
  h.2.1

/-- Vanishing at `0` of a BMT weight. -/
theorem IsBMTWeight.map_zero {ω : ℝ → ℝ} (h : IsBMTWeight ω) : ω 0 = 0 :=
  h.2.2.1

/-- Growth property `(ω_1)` of a BMT weight. -/
theorem IsBMTWeight.hasOmega1 {ω : ℝ → ℝ} (h : IsBMTWeight ω) : HasOmega1 ω :=
  h.2.2.2.1

/-- Growth property `(ω_3)` of a BMT weight. -/
theorem IsBMTWeight.hasOmega3 {ω : ℝ → ℝ} (h : IsBMTWeight ω) : HasOmega3 ω :=
  h.2.2.2.2.1

/-- Convexity property `(ω_4)` of a BMT weight. -/
theorem IsBMTWeight.hasOmega4 {ω : ℝ → ℝ} (h : IsBMTWeight ω) : HasOmega4 ω :=
  h.2.2.2.2.2

/-- Dominance relation `σ ≼ τ` on functions `ℝ → ℝ`, meaning `τ(t) = O(σ(t))` as `t → +∞`. -/
def WeightDominates (σ τ : ℝ → ℝ) : Prop :=
  τ =O[atTop] σ

theorem weightDominates_def (σ τ : ℝ → ℝ) :
    WeightDominates σ τ = (τ =O[atTop] σ) := rfl

@[simp, grind =]
theorem weightDominates_iff (σ τ : ℝ → ℝ) :
    WeightDominates σ τ ↔ τ =O[atTop] σ := Iff.rfl

/-- Dominance `σ ≼ σ` is reflexive. -/
theorem WeightDominates.refl (σ : ℝ → ℝ) : WeightDominates σ σ :=
  isBigO_refl σ atTop

/-- Dominance `≼` is transitive. -/
theorem WeightDominates.trans {σ τ υ : ℝ → ℝ} (h1 : WeightDominates σ τ)
    (h2 : WeightDominates τ υ) : WeightDominates σ υ :=
  IsBigO.trans h2 h1

/-- Asymptotic equivalence `σ ∼ τ` of weight functions: `σ ≼ τ` and `τ ≼ σ`. -/
def WeightEquiv (σ τ : ℝ → ℝ) : Prop :=
  WeightDominates σ τ ∧ WeightDominates τ σ

theorem weightEquiv_def (σ τ : ℝ → ℝ) :
    WeightEquiv σ τ = (WeightDominates σ τ ∧ WeightDominates τ σ) := rfl

@[simp, grind =]
theorem weightEquiv_iff (σ τ : ℝ → ℝ) :
    WeightEquiv σ τ ↔ WeightDominates σ τ ∧ WeightDominates τ σ := Iff.rfl

/-- Asymptotic equivalence of weight functions is reflexive. -/
theorem WeightEquiv.refl (σ : ℝ → ℝ) : WeightEquiv σ σ :=
  ⟨WeightDominates.refl σ, WeightDominates.refl σ⟩

/-- Asymptotic equivalence of weight functions is symmetric. -/
theorem WeightEquiv.symm {σ τ : ℝ → ℝ} (h : WeightEquiv σ τ) : WeightEquiv τ σ :=
  ⟨h.2, h.1⟩

/-- Asymptotic equivalence of weight functions is transitive. -/
theorem WeightEquiv.trans {σ τ υ : ℝ → ℝ} (h1 : WeightEquiv σ τ) (h2 : WeightEquiv τ υ) :
    WeightEquiv σ υ :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- Almost subadditivity above threshold `q₀`: for every `q > q₀` there exists `C ≥ 1` such that
`ω(s + t) ≤ q * (ω(s) + ω(t)) + C` for all `s, t ≥ 0`. -/
def IsAlmostSubadditiveFrom (q₀ : ℝ) (ω : ℝ → ℝ) : Prop :=
  ∀ q > q₀, ∃ C ≥ 1, ∀ s ≥ 0, ∀ t ≥ 0, ω (s + t) ≤ q * (ω s + ω t) + C

theorem isAlmostSubadditiveFrom_def (q₀ : ℝ) (ω : ℝ → ℝ) :
    IsAlmostSubadditiveFrom q₀ ω =
      (∀ q > q₀, ∃ C ≥ 1, ∀ s ≥ 0, ∀ t ≥ 0, ω (s + t) ≤ q * (ω s + ω t) + C) := rfl

@[simp, grind =]
theorem isAlmostSubadditiveFrom_iff (q₀ : ℝ) (ω : ℝ → ℝ) :
    IsAlmostSubadditiveFrom q₀ ω ↔
      ∀ q > q₀, ∃ C ≥ 1, ∀ s ≥ 0, ∀ t ≥ 0, ω (s + t) ≤ q * (ω s + ω t) + C := Iff.rfl

/-- Monotonicity of `IsAlmostSubadditiveFrom q₀ ω` in the threshold `q₀`. -/
theorem IsAlmostSubadditiveFrom.mono {q₀ q₁ : ℝ} {ω : ℝ → ℝ}
    (h : IsAlmostSubadditiveFrom q₀ ω) (hq : q₀ ≤ q₁) : IsAlmostSubadditiveFrom q₁ ω :=
  fun q hq₁ ↦ h q (hq.trans_lt hq₁)

/-- Almost subadditivity of a weight function: for every `q > 1` there exists `C ≥ 1` such that
`ω(s + t) ≤ q * (ω(s) + ω(t)) + C` for all `s, t ≥ 0`. -/
def IsAlmostSubadditive (ω : ℝ → ℝ) : Prop :=
  IsAlmostSubadditiveFrom 1 ω

theorem isAlmostSubadditive_def (ω : ℝ → ℝ) :
    IsAlmostSubadditive ω = IsAlmostSubadditiveFrom 1 ω := rfl

@[simp, grind =]
lemma isAlmostSubadditive_iff (ω : ℝ → ℝ) :
    IsAlmostSubadditive ω ↔
      ∀ q > 1, ∃ C ≥ 1, ∀ s ≥ 0, ∀ t ≥ 0, ω (s + t) ≤ q * (ω s + ω t) + C := Iff.rfl

/-- Generalized almost subadditivity: existence of some `q₀ ≥ 1 / 2` such that `ω` is almost
subadditive above threshold `q₀`. -/
def IsGenAlmostSubadditive (ω : ℝ → ℝ) : Prop :=
  ∃ q₀ ≥ (1 / 2 : ℝ), IsAlmostSubadditiveFrom q₀ ω

theorem isGenAlmostSubadditive_def (ω : ℝ → ℝ) :
    IsGenAlmostSubadditive ω = (∃ q₀ ≥ (1 / 2 : ℝ), IsAlmostSubadditiveFrom q₀ ω) := rfl

@[simp, grind =]
theorem isGenAlmostSubadditive_iff (ω : ℝ → ℝ) :
    IsGenAlmostSubadditive ω ↔ ∃ q₀ ≥ (1 / 2 : ℝ), IsAlmostSubadditiveFrom q₀ ω := Iff.rfl

/-- Every almost subadditive function satisfies generalized almost subadditivity. -/
theorem IsAlmostSubadditive.isGenAlmostSubadditive {ω : ℝ → ℝ} (h : IsAlmostSubadditive ω) :
    IsGenAlmostSubadditive ω :=
  ⟨1, by norm_num, h⟩

/-- Subadditivity condition `(ω_sub)` on `[0, +∞)`: `ω(s + t) ≤ ω(s) + ω(t)` for all `s, t ≥ 0`. -/
def IsSubadditiveWeight (ω : ℝ → ℝ) : Prop :=
  ∀ s ≥ 0, ∀ t ≥ 0, ω (s + t) ≤ ω s + ω t

theorem isSubadditiveWeight_def (ω : ℝ → ℝ) :
    IsSubadditiveWeight ω = (∀ s ≥ 0, ∀ t ≥ 0, ω (s + t) ≤ ω s + ω t) := rfl

@[simp, grind =]
theorem isSubadditiveWeight_iff (ω : ℝ → ℝ) :
    IsSubadditiveWeight ω ↔ ∀ s ≥ 0, ∀ t ≥ 0, ω (s + t) ≤ ω s + ω t := Iff.rfl

/-- Every function `ω : ℝ → ℝ` that is subadditive and nonnegative on `[0, +∞)` is almost
subadditive. -/
theorem IsSubadditiveWeight.isAlmostSubadditive {ω : ℝ → ℝ} (h : IsSubadditiveWeight ω)
    (hω : ∀ t ≥ 0, 0 ≤ ω t) : IsAlmostSubadditive ω := by
  rw [isAlmostSubadditive_iff]
  intro q hq
  refine ⟨1, le_rfl, fun s hs t ht ↦ ?_⟩
  have hst : ω (s + t) ≤ ω s + ω t := h s hs t ht
  have hnn : 0 ≤ ω s + ω t := add_nonneg (hω s hs) (hω t ht)
  nlinarith

/-! ### The growth index `γ(ω)` and associated transforms -/

/-- Growth property `(P_{ω, γ})`: there exists `K > 1` such that `t ↦ ω(K^γ * t) / ω(t)` is
eventually bounded above as `t → +∞` with `limsup_{t → +∞} ω(K^γ * t) / ω(t) < K`. -/
def HasGrowthProp (ω : ℝ → ℝ) (γ : ℝ) : Prop :=
  ∃ K > 1, IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ω (K ^ γ * t) / ω t) ∧
    Filter.limsup (fun t ↦ ω (K ^ γ * t) / ω t) atTop < K

theorem hasGrowthProp_def (ω : ℝ → ℝ) (γ : ℝ) :
    HasGrowthProp ω γ =
      (∃ K > 1, IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ω (K ^ γ * t) / ω t) ∧
        Filter.limsup (fun t ↦ ω (K ^ γ * t) / ω t) atTop < K) := rfl

@[simp, grind =]
theorem hasGrowthProp_iff (ω : ℝ → ℝ) (γ : ℝ) :
    HasGrowthProp ω γ ↔
      ∃ K > 1, IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ω (K ^ γ * t) / ω t) ∧
        Filter.limsup (fun t ↦ ω (K ^ γ * t) / ω t) atTop < K := Iff.rfl

/-- Growth index `γ(ω) ∈ [0, +∞]` of a weight function `ω`, defined as the supremum in `ENNReal`
of all `γ > 0` satisfying `HasGrowthProp ω γ` (defaulting to `0` when no such `γ > 0` exists). -/
noncomputable def growthIndex (ω : ℝ → ℝ) : ENNReal :=
  sSup {x : ENNReal | ∃ γ : ℝ, 0 < γ ∧ HasGrowthProp ω γ ∧ x = ENNReal.ofReal γ}

theorem growthIndex_def (ω : ℝ → ℝ) :
    growthIndex ω =
      sSup {x : ENNReal | ∃ γ : ℝ, 0 < γ ∧ HasGrowthProp ω γ ∧ x = ENNReal.ofReal γ} := rfl

/-- Integral weight transform `κ_ω(y) = ∫_{1}^{+∞} ω(y * t) / t^2 dt`. -/
noncomputable def kappaWeight (ω : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in Set.Ici 1, ω (y * t) / t ^ 2

theorem kappaWeight_def (ω : ℝ → ℝ) (y : ℝ) :
    kappaWeight ω y = ∫ t in Set.Ici 1, ω (y * t) / t ^ 2 := rfl

@[simp, grind =]
theorem kappaWeight_apply (ω : ℝ → ℝ) (y : ℝ) :
    kappaWeight ω y = ∫ t in Set.Ici 1, ω (y * t) / t ^ 2 := rfl

/-- Power-substituted weight function `ω^{1/s}(t) = ω(t^{1/s})`. -/
noncomputable def rpowWeight (ω : ℝ → ℝ) (s : ℝ) (t : ℝ) : ℝ :=
  ω (t ^ (1 / s))

theorem rpowWeight_def (ω : ℝ → ℝ) (s t : ℝ) :
    rpowWeight ω s t = ω (t ^ (1 / s)) := rfl

@[simp, grind =]
theorem rpowWeight_apply (ω : ℝ → ℝ) (s t : ℝ) :
    rpowWeight ω s t = ω (t ^ (1 / s)) := rfl

/-- Parameter interval `ℐ_ω` of exponents `a > 0` with `a * γ(ω) < 1`: `(0, +∞)` if
`growthIndex ω = 0`, `(0, γ(ω)⁻¹)` if `0 < growthIndex ω < ⊤`, and `∅` if `growthIndex ω = ⊤`. -/
noncomputable def abaninInterval (ω : ℝ → ℝ) : Set ℝ :=
  if growthIndex ω = 0 then Set.Ioi 0 else Set.Ioo 0 (growthIndex ω).toReal⁻¹

theorem abaninInterval_def (ω : ℝ → ℝ) :
    abaninInterval ω =
      if growthIndex ω = 0 then Set.Ioi 0 else Set.Ioo 0 (growthIndex ω).toReal⁻¹ := rfl

/-- When `growthIndex ω = 0`, `abaninInterval ω` is `(0, +∞)`. -/
theorem abaninInterval_of_growthIndex_eq_zero {ω : ℝ → ℝ} (h : growthIndex ω = 0) :
    abaninInterval ω = Set.Ioi 0 := by
  simp [abaninInterval_def, h]

/-- When `growthIndex ω ≠ 0`, `abaninInterval ω` is `(0, (growthIndex ω).toReal⁻¹)`. -/
theorem abaninInterval_of_growthIndex_ne_zero {ω : ℝ → ℝ} (h : growthIndex ω ≠ 0) :
    abaninInterval ω = Set.Ioo 0 (growthIndex ω).toReal⁻¹ := by
  simp [abaninInterval_def, h]

/-- When `growthIndex ω = ⊤`, `abaninInterval ω` is empty. -/
theorem abaninInterval_of_growthIndex_eq_top {ω : ℝ → ℝ} (h : growthIndex ω = ⊤) :
    abaninInterval ω = ∅ := by
  simp [abaninInterval_def, h]

@[simp, grind =]
theorem mem_abaninInterval_iff {ω : ℝ → ℝ} {a : ℝ} :
    a ∈ abaninInterval ω ↔ 0 < a ∧ ENNReal.ofReal a * growthIndex ω < 1 := by
  rw [abaninInterval_def]
  split_ifs with h0
  · simp [h0]
  · by_cases htop : growthIndex ω = ⊤
    · rw [htop, ENNReal.toReal_top, inv_zero, Set.mem_Ioo]
      constructor
      · rintro ⟨ha1, ha2⟩
        linarith
      · rintro ⟨ha1, ha2⟩
        rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha1).ne'] at ha2
        exact absurd ha2 (not_lt.mpr le_top)
    · have hg_pos : 0 < (growthIndex ω).toReal := ENNReal.toReal_pos h0 htop
      rw [Set.mem_Ioo]
      refine and_congr_right fun ha ↦ ?_
      rw [inv_eq_one_div, lt_div_iff₀ hg_pos]
      conv_rhs => rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul ha.le,
        ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

/-! ### Weight sequences and associated weight functions -/

/-- Weight sequence class `ℒ𝒞`: positive sequences `M : ℕ → ℝ` that are normalized
(`1 = M 0 ≤ M 1`), logarithmically convex (`M j ^ 2 ≤ M (j - 1) * M (j + 1)` for `j ≥ 1`), and
satisfy `(M j) ^ (1 / j) → +∞` as `j → +∞`. -/
def IsLCWeightSeq (M : ℕ → ℝ) : Prop :=
  (∀ j, 0 < M j) ∧ M 0 = 1 ∧ 1 ≤ M 1 ∧
    (∀ j ≥ 1, M j ^ 2 ≤ M (j - 1) * M (j + 1)) ∧
    Tendsto (fun j : ℕ ↦ (M j) ^ (1 / (j : ℝ))) atTop atTop

theorem isLCWeightSeq_def (M : ℕ → ℝ) :
    IsLCWeightSeq M =
      ((∀ j, 0 < M j) ∧ M 0 = 1 ∧ 1 ≤ M 1 ∧
        (∀ j ≥ 1, M j ^ 2 ≤ M (j - 1) * M (j + 1)) ∧
        Tendsto (fun j : ℕ ↦ (M j) ^ (1 / (j : ℝ))) atTop atTop) := rfl

@[simp, grind =]
theorem isLCWeightSeq_iff (M : ℕ → ℝ) :
    IsLCWeightSeq M ↔
      (∀ j, 0 < M j) ∧ M 0 = 1 ∧ 1 ≤ M 1 ∧
        (∀ j ≥ 1, M j ^ 2 ≤ M (j - 1) * M (j + 1)) ∧
        Tendsto (fun j : ℕ ↦ (M j) ^ (1 / (j : ℝ))) atTop atTop := Iff.rfl

/-- Positivity of all terms of `M ∈ ℒ𝒞`. -/
theorem IsLCWeightSeq.pos {M : ℕ → ℝ} (hM : IsLCWeightSeq M) (j : ℕ) : 0 < M j :=
  hM.1 j

/-- Normalization `M 0 = 1` for `M ∈ ℒ𝒞`. -/
theorem IsLCWeightSeq.zero_eq {M : ℕ → ℝ} (hM : IsLCWeightSeq M) : M 0 = 1 :=
  hM.2.1

/-- Normalization `1 ≤ M 1` for `M ∈ ℒ𝒞`. -/
theorem IsLCWeightSeq.one_le_one {M : ℕ → ℝ} (hM : IsLCWeightSeq M) : 1 ≤ M 1 :=
  hM.2.2.1

/-- Logarithmic convexity `M j ^ 2 ≤ M (j - 1) * M (j + 1)` for `M ∈ ℒ𝒞` and `j ≥ 1`. -/
theorem IsLCWeightSeq.logConvex {M : ℕ → ℝ} (hM : IsLCWeightSeq M) {j : ℕ} (hj : 1 ≤ j) :
    M j ^ 2 ≤ M (j - 1) * M (j + 1) :=
  hM.2.2.2.1 j hj

/-- Divergence `(M j) ^ (1 / j) → +∞` for `M ∈ ℒ𝒞`. -/
theorem IsLCWeightSeq.tendsto_rpow_div {M : ℕ → ℝ} (hM : IsLCWeightSeq M) :
    Tendsto (fun j : ℕ ↦ (M j) ^ (1 / (j : ℝ))) atTop atTop :=
  hM.2.2.2.2

/-- Equivalence between membership in `ℒ𝒞` and the conjunction `IsWeightSeq M ∧ IsProperWeight M`
on sequences `M : ℕ → ℝ`. -/
theorem isLCWeightSeq_iff_isWeightSeq_and_isProperWeight {M : ℕ → ℝ} :
    IsLCWeightSeq M ↔ IsWeightSeq M ∧ IsProperWeight M := by
  rw [isLCWeightSeq_iff, isWeightSeq_iff, isProperWeight_iff]
  have hfun : (fun j : ℕ ↦ (M j) ^ (1 / (j : ℝ))) = fun k : ℕ ↦ (M k) ^ ((k : ℝ)⁻¹) := by
    ext j; rw [one_div]
  rw [hfun]
  constructor
  · rintro ⟨hpos, hM0, hM1, hlc, hprop⟩
    refine ⟨⟨hM0, monotone_nat_of_le_succ fun k ↦ ?_, hlc⟩, hprop⟩
    induction k with
    | zero => linarith
    | succ n ih =>
      have hsq := hlc (n + 1) (Nat.succ_pos n)
      have hmul : M n * M (n + 2) ≤ M (n + 1) * M (n + 2) :=
        mul_le_mul_of_nonneg_right ih (hpos (n + 2)).le
      have hstep : M (n + 1) * M (n + 1) ≤ M (n + 1) * M (n + 2) := by
        simpa [sq] using hsq.trans hmul
      exact le_of_mul_le_mul_left hstep (hpos (n + 1))
  · rintro ⟨hW, hprop⟩
    have hWS : IsWeightSeq M := (isWeightSeq_iff M).mpr hW
    exact ⟨hWS.pos, hWS.zero_eq, hWS.one_le 1, fun j hj ↦ hWS.logConvex hj, hprop⟩

/-- Underlying `IsWeightSeq` structure of `M ∈ ℒ𝒞`. -/
theorem IsLCWeightSeq.isWeightSeq {M : ℕ → ℝ} (hM : IsLCWeightSeq M) : IsWeightSeq M :=
  (isLCWeightSeq_iff_isWeightSeq_and_isProperWeight.mp hM).1

/-- Underlying `IsProperWeight` property of `M ∈ ℒ𝒞`. -/
theorem IsLCWeightSeq.isProperWeight {M : ℕ → ℝ} (hM : IsLCWeightSeq M) : IsProperWeight M :=
  (isLCWeightSeq_iff_isWeightSeq_and_isProperWeight.mp hM).2

/-- Sequence moderate growth condition `(mg)`: there exists `C ≥ 1` such that
`M (j + k) ≤ C ^ (j + k + 1) * M j * M k` for all `j, k ∈ ℕ`. -/
def HasSeqModerateGrowth (M : ℕ → ℝ) : Prop :=
  ∃ C ≥ 1, ∀ j k : ℕ, M (j + k) ≤ C ^ (j + k + 1) * M j * M k

theorem hasSeqModerateGrowth_def (M : ℕ → ℝ) :
    HasSeqModerateGrowth M = (∃ C ≥ 1, ∀ j k : ℕ, M (j + k) ≤ C ^ (j + k + 1) * M j * M k) := rfl

@[simp, grind =]
theorem hasSeqModerateGrowth_iff (M : ℕ → ℝ) :
    HasSeqModerateGrowth M ↔ ∃ C ≥ 1, ∀ j k : ℕ, M (j + k) ≤ C ^ (j + k + 1) * M j * M k :=
  Iff.rfl

/-- For a positive sequence `M : ℕ → ℝ` normalized by `M 0 = 1`, `HasSeqModerateGrowth M` is
equivalent to `HasModerateGrowth M`. -/
theorem hasSeqModerateGrowth_iff_hasModerateGrowth {M : ℕ → ℝ} (hM0 : M 0 = 1)
    (hpos : ∀ j, 0 < M j) : HasSeqModerateGrowth M ↔ HasModerateGrowth M := by
  rw [hasSeqModerateGrowth_iff, hasModerateGrowth_iff]
  constructor
  · rintro ⟨C, hC1, hC⟩
    refine ⟨C ^ 2, by nlinarith, fun j k ↦ ?_⟩
    rcases Nat.eq_zero_or_pos (j + k) with hjk0 | hjk_pos
    · obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 0 := Nat.add_eq_zero_iff.mp hjk0
      simp [hM0]
    · have hexp : C ^ (j + k + 1) ≤ (C ^ 2) ^ (j + k) := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hC1 (by omega)
      exact (hC j k).trans <| mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hexp (hpos j).le) (hpos k).le
  · rintro ⟨H, hH1, hH⟩
    refine ⟨H, hH1, fun j k ↦ ?_⟩
    have hexp : H ^ (j + k) ≤ H ^ (j + k + 1) := pow_le_pow_right₀ hH1 (Nat.le_succ _)
    exact (hH j k).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hexp (hpos j).le) (hpos k).le

/-- Non-quasianalyticity condition `(nq)` for a weight sequence `M`:
`∑_{j ≥ 0} 1 / μ_{j + 1} < +∞`, where `μ_{j + 1} = M_{j + 1} / M_j`. -/
def IsNonQuasianalyticSeq (M : ℕ → ℝ) : Prop :=
  Summable (fun j : ℕ ↦ 1 / weightQuot M (j + 1))

theorem isNonQuasianalyticSeq_def (M : ℕ → ℝ) :
    IsNonQuasianalyticSeq M = Summable (fun j : ℕ ↦ 1 / weightQuot M (j + 1)) := rfl

@[simp, grind =]
theorem isNonQuasianalyticSeq_iff (M : ℕ → ℝ) :
    IsNonQuasianalyticSeq M ↔ Summable (fun j : ℕ ↦ 1 / weightQuot M (j + 1)) := Iff.rfl

/-- Quasianalyticity of a weight sequence: failure of `(nq)`. -/
def IsQuasianalyticSeq (M : ℕ → ℝ) : Prop :=
  ¬ IsNonQuasianalyticSeq M

theorem isQuasianalyticSeq_def (M : ℕ → ℝ) :
    IsQuasianalyticSeq M = ¬ IsNonQuasianalyticSeq M := rfl

@[simp, grind =]
theorem isQuasianalyticSeq_iff (M : ℕ → ℝ) :
    IsQuasianalyticSeq M ↔ ¬ IsNonQuasianalyticSeq M := Iff.rfl

/-- Quotient growth condition `(β_3)`: there exists `Q ∈ ℕ` with `2 ≤ Q` such that
`liminf_{j → +∞} μ_{Q * j} / μ_j > 1` in `ENNReal`. -/
def HasBeta3 (M : ℕ → ℝ) : Prop :=
  ∃ Q : ℕ, 2 ≤ Q ∧
    (1 : ENNReal) <
      Filter.liminf (fun j : ℕ ↦ ENNReal.ofReal (weightQuot M (Q * j) / weightQuot M j)) atTop

theorem hasBeta3_def (M : ℕ → ℝ) :
    HasBeta3 M =
      (∃ Q : ℕ, 2 ≤ Q ∧
        (1 : ENNReal) <
          Filter.liminf
            (fun j : ℕ ↦ ENNReal.ofReal (weightQuot M (Q * j) / weightQuot M j)) atTop) := rfl

@[simp, grind =]
theorem hasBeta3_iff (M : ℕ → ℝ) :
    HasBeta3 M ↔
      ∃ Q : ℕ, 2 ≤ Q ∧
        (1 : ENNReal) <
          Filter.liminf
            (fun j : ℕ ↦ ENNReal.ofReal (weightQuot M (Q * j) / weightQuot M j)) atTop := Iff.rfl

/-- Equivalence of weight sequences `M, N : ℕ → ℝ`: there exist `c > 0` and `C > 0` such that
`c ≤ (M j / N j) ^ (1 / j) ≤ C` for all `j ≥ 1`. -/
def SeqEquiv (M N : ℕ → ℝ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ j ≥ 1,
    c ≤ (M j / N j) ^ (1 / (j : ℝ)) ∧ (M j / N j) ^ (1 / (j : ℝ)) ≤ C

theorem seqEquiv_def (M N : ℕ → ℝ) :
    SeqEquiv M N =
      (∃ c > 0, ∃ C > 0, ∀ j ≥ 1,
        c ≤ (M j / N j) ^ (1 / (j : ℝ)) ∧ (M j / N j) ^ (1 / (j : ℝ)) ≤ C) := rfl

@[simp, grind =]
theorem seqEquiv_iff (M N : ℕ → ℝ) :
    SeqEquiv M N ↔
      ∃ c > 0, ∃ C > 0, ∀ j ≥ 1,
        c ≤ (M j / N j) ^ (1 / (j : ℝ)) ∧ (M j / N j) ^ (1 / (j : ℝ)) ≤ C := Iff.rfl

/-- Sequence equivalence is reflexive on positive sequences. -/
theorem SeqEquiv.refl {M : ℕ → ℝ} (hM : ∀ j, 0 < M j) : SeqEquiv M M := by
  refine ⟨1, zero_lt_one, 1, zero_lt_one, fun j _ ↦ ?_⟩
  rw [div_self (hM j).ne', Real.one_rpow]
  exact ⟨le_rfl, le_rfl⟩

/-- Sequence equivalence is symmetric on positive sequences. -/
theorem SeqEquiv.symm {M N : ℕ → ℝ} (h : SeqEquiv M N) (hM : ∀ j, 0 < M j)
    (hN : ∀ j, 0 < N j) : SeqEquiv N M := by
  rcases h with ⟨c, hc, C, hC, hMN⟩
  refine ⟨C⁻¹, inv_pos.mpr hC, c⁻¹, inv_pos.mpr hc, fun j hj ↦ ?_⟩
  have hdiv_nn : 0 ≤ M j / N j := div_nonneg (hM j).le (hN j).le
  have hrw : (N j / M j) ^ (1 / (j : ℝ)) = ((M j / N j) ^ (1 / (j : ℝ)))⁻¹ := by
    rw [← inv_div, Real.inv_rpow hdiv_nn]
  rw [hrw]
  obtain ⟨hle1, hle2⟩ := hMN j hj
  exact ⟨inv_anti₀ (hc.trans_le hle1) hle2, inv_anti₀ hc hle1⟩

/-- Sequence equivalence is transitive on positive sequences. -/
theorem SeqEquiv.trans {M N P : ℕ → ℝ} (h1 : SeqEquiv M N) (h2 : SeqEquiv N P)
    (hM : ∀ j, 0 < M j) (hN : ∀ j, 0 < N j) (hP : ∀ j, 0 < P j) : SeqEquiv M P := by
  rcases h1 with ⟨c₁, hc₁, C₁, hC₁, hMN⟩
  rcases h2 with ⟨c₂, hc₂, C₂, hC₂, hNP⟩
  refine ⟨c₁ * c₂, mul_pos hc₁ hc₂, C₁ * C₂, mul_pos hC₁ hC₂, fun j hj ↦ ?_⟩
  have h1_nn : 0 ≤ M j / N j := div_nonneg (hM j).le (hN j).le
  have h2_nn : 0 ≤ N j / P j := div_nonneg (hN j).le (hP j).le
  have hrw : (M j / P j) ^ (1 / (j : ℝ)) =
      (M j / N j) ^ (1 / (j : ℝ)) * (N j / P j) ^ (1 / (j : ℝ)) := by
    rw [← div_mul_div_cancel₀ (hN j).ne', Real.mul_rpow h1_nn h2_nn]
  rw [hrw]
  obtain ⟨hMN1, hMN2⟩ := hMN j hj
  obtain ⟨hNP1, hNP2⟩ := hNP j hj
  exact ⟨mul_le_mul hMN1 hNP1 hc₂.le (hc₁.le.trans hMN1),
    mul_le_mul hMN2 hNP2 (hc₂.le.trans hNP1) (hc₁.le.trans (hMN1.trans hMN2))⟩

/-- For positive sequences `M, N : ℕ → ℝ` normalized by `M 0 = 1` and `N 0 = 1`, `SeqEquiv M N`
is equivalent to `ExpEquiv M N`. -/
theorem seqEquiv_iff_expEquiv {M N : ℕ → ℝ} (hM0 : M 0 = 1) (hN0 : N 0 = 1)
    (hM : ∀ j, 0 < M j) (hN : ∀ j, 0 < N j) : SeqEquiv M N ↔ ExpEquiv M N := by
  rw [seqEquiv_iff, expEquiv_iff]
  constructor
  · rintro ⟨c, hc, C, hC, hMN⟩
    let K : ℝ := max 1 (max C c⁻¹)
    have hK1 : 1 ≤ K := le_max_left _ _
    have hKpos : 0 < K := zero_lt_one.trans_le hK1
    refine ⟨K, hK1, fun j ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [hM0, hN0]
    · obtain ⟨hle1, hle2⟩ := hMN j hj
      have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
      have hdiv_nn : 0 ≤ M j / N j := div_nonneg (hM j).le (hN j).le
      have hKC : C ≤ K := (le_max_left C c⁻¹).trans (le_max_right 1 _)
      have hKc : K⁻¹ ≤ c := by
        have hcinv : c⁻¹ ≤ K := (le_max_right C c⁻¹).trans (le_max_right 1 _)
        simpa using inv_anti₀ (inv_pos.mpr hc) hcinv
      have hub : M j / N j ≤ K ^ j := by
        have h1 : (M j / N j) ^ (1 / (j : ℝ)) ≤ K := hle2.trans hKC
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hdiv_nn _) h1 (Nat.cast_nonneg j)
        rwa [← Real.rpow_mul hdiv_nn, one_div_mul_cancel hj0, Real.rpow_one,
          Real.rpow_natCast] at h2
      have hlb : K⁻¹ ^ j ≤ M j / N j := by
        have h1 : K⁻¹ ≤ (M j / N j) ^ (1 / (j : ℝ)) := hKc.trans hle1
        have h2 := Real.rpow_le_rpow (inv_nonneg.mpr hKpos.le) h1 (Nat.cast_nonneg j)
        rwa [← Real.rpow_mul hdiv_nn, one_div_mul_cancel hj0, Real.rpow_one,
          Real.rpow_natCast] at h2
      rw [div_le_iff₀ (hN j)] at hub
      rw [le_div_iff₀ (hN j)] at hlb
      constructor
      · have hmul := mul_le_mul_of_nonneg_left hub (pow_nonneg (inv_nonneg.mpr hKpos.le) j)
        rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hKpos.ne', one_pow, one_mul] at hmul
      · have hmul := mul_le_mul_of_nonneg_left hlb (pow_nonneg hKpos.le j)
        rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hKpos.ne', one_pow, one_mul] at hmul
  · rintro ⟨C, hC1, hC⟩
    have hCpos : 0 < C := zero_lt_one.trans_le hC1
    refine ⟨C⁻¹, inv_pos.mpr hCpos, C, hCpos, fun j hj ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hC j
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
    have hdiv_nn : 0 ≤ M j / N j := div_nonneg (hM j).le (hN j).le
    have hlb_div : C⁻¹ ^ j ≤ M j / N j := by
      rw [le_div_iff₀ (hN j)]
      have hmul := mul_le_mul_of_nonneg_left h2 (pow_nonneg (inv_nonneg.mpr hCpos.le) j)
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hCpos.ne', one_pow, one_mul] at hmul
    have hub_div : M j / N j ≤ C ^ j := by
      rw [div_le_iff₀ (hN j)]
      have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hCpos.le j)
      rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hCpos.ne', one_pow, one_mul] at hmul
    constructor
    · have hr := Real.rpow_le_rpow (z := 1 / (j : ℝ))
        (pow_nonneg (inv_nonneg.mpr hCpos.le) j) hlb_div (one_div_nonneg.mpr hj_pos.le)
      rwa [← Real.rpow_natCast C⁻¹ j, ← Real.rpow_mul (inv_nonneg.mpr hCpos.le),
        mul_one_div_cancel hj_pos.ne', Real.rpow_one] at hr
    · have hr := Real.rpow_le_rpow (z := 1 / (j : ℝ)) hdiv_nn hub_div
        (one_div_nonneg.mpr hj_pos.le)
      rwa [← Real.rpow_natCast C j, ← Real.rpow_mul hCpos.le,
        mul_one_div_cancel hj_pos.ne', Real.rpow_one] at hr

/-- Associated weight function `ω_M : ℝ → ℝ` of a sequence `M : ℕ → ℝ`, defined by `ω_M(0) = 0`
and `ω_M(t) = ⨆ j : ℕ, log (|t|^j / M_j)` for `t ≠ 0`. -/
noncomputable def assocWeightFun (M : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else ⨆ j : ℕ, Real.log (|t| ^ j / M j)

theorem assocWeightFun_def (M : ℕ → ℝ) (t : ℝ) :
    assocWeightFun M t = if t = 0 then 0 else ⨆ j : ℕ, Real.log (|t| ^ j / M j) := rfl

@[simp, grind =]
lemma assocWeightFun_zero (M : ℕ → ℝ) : assocWeightFun M 0 = 0 := by
  simp [assocWeightFun_def]

/-- Evaluation of `assocWeightFun M t` for `t ≠ 0`. -/
lemma assocWeightFun_of_ne_zero {M : ℕ → ℝ} {t : ℝ} (ht : t ≠ 0) :
    assocWeightFun M t = ⨆ j : ℕ, Real.log (|t| ^ j / M j) := by
  simp [assocWeightFun_def, ht]

@[simp, grind =]
lemma assocWeightFun_neg (M : ℕ → ℝ) (t : ℝ) : assocWeightFun M (-t) = assocWeightFun M t := by
  simp [assocWeightFun_def]

@[simp, grind =]
lemma assocWeightFun_abs (M : ℕ → ℝ) (t : ℝ) : assocWeightFun M |t| = assocWeightFun M t := by
  simp [assocWeightFun_def]

/-- For any sequence `M : ℕ → ℝ` with `M 0 = 1` and any `t ≥ 0`, `assocWeightFun M t` coincides
with `assocWeight M t`. -/
theorem assocWeightFun_eq_assocWeight {M : ℕ → ℝ} (hM0 : M 0 = 1) {t : ℝ} (ht : 0 ≤ t) :
    assocWeightFun M t = assocWeight M t := by
  rw [assocWeightFun_def, assocWeight_def]
  split_ifs with ht0
  · subst ht0
    have hzero : (fun k : ℕ ↦ Real.log ((0 : ℝ) ^ k / M k)) = fun _ ↦ 0 := by
      ext k
      rcases k with _ | n
      · simp [hM0]
      · simp
    rw [hzero, ciSup_const]
  · simp [abs_of_nonneg ht]

end

end Ultradifferentiable

end Papers.arxiv_2401_10933

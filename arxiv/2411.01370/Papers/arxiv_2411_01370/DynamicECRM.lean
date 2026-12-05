module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.TotalVariationAmbiguity
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Expected Conditional Risk Measures and Dynamic Time Consistency

This module formalizes coherent one-step conditional risk measures, expected conditional risk
measures (ECRMs) in both summation and nested conditional-expectation form, multi-period dynamic
risk measures, and dynamic time consistency on filtered probability spaces under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2411_01370.IsStageFiltration`, `Papers.arxiv_2411_01370.IsStageRV`,
  `Papers.arxiv_2411_01370.IsAdaptedProcess`, `Papers.arxiv_2411_01370.IsTailAdaptedProcess`:
  finite-horizon filtrations with trivial initial $\sigma$-algebra $\mathcal{F}_1 = \bot$ and full
  terminal $\sigma$-algebra $\mathcal{F}_T = \mathcal{F}$, stagewise integrable measurable random
  variables $\mathcal{Z}_t$, and adapted multi-period cost processes.
- `Papers.arxiv_2411_01370.IsCoherentCondRiskMeasure`,
  `Papers.arxiv_2411_01370.isCoherentCondRiskMeasure_condExp`,
  `Papers.arxiv_2411_01370.finCondMeanCVaR`,
  `Papers.arxiv_2411_01370.isCoherentCondRiskMeasure_finCondMeanCVaR`:
  coherent one-step conditional risk measures mapping $\mathcal{Z}_t \to \mathcal{Z}_{t-1}$,
  almost-everywhere congruence, zero preservation, subadditivity, and instantiations on conditional
  expectation and finite-partition conditional mean-$\mathrm{CVaR}$.
- `Papers.arxiv_2411_01370.ecrmScalar`, `Papers.arxiv_2411_01370.ecrmNestedTail`,
  `Papers.arxiv_2411_01370.ecrmNestedScalar`,
  `Papers.arxiv_2411_01370.ecrmScalar_eq_ecrmNestedScalar`:
  expected conditional risk measures in summation form and nested conditional-expectation form,
  together with their equivalence via the tower property of conditional expectation.
- `Papers.arxiv_2411_01370.IsMultiPeriodCondRiskMeasure`,
  `Papers.arxiv_2411_01370.IsDynamicRiskMeasure`,
  `Papers.arxiv_2411_01370.IsTimeConsistent`,
  `Papers.arxiv_2411_01370.ecrmDynamic`,
  `Papers.arxiv_2411_01370.integral_ecrmDynamic_zero`,
  `Papers.arxiv_2411_01370.ecrmDynamic_zero_ae_eq`,
  `Papers.arxiv_2411_01370.ecrmDynamic_rec_of_lt`,
  `Papers.arxiv_2411_01370.isTimeConsistent_ecrmDynamic`,
  `Papers.arxiv_2411_01370.isTimeConsistent_ecrmDynamic_meanCVaR`:
  multi-period conditional risk measures, dynamic risk measures, Ruszczyński time consistency, the
  dynamic ECRM family $\{\mathbb{F}_{t,T}\}_{t=1}^T$, its initial-stage equivalence with
  `ecrmScalar`, its recursive composition formula, proof of time consistency for coherent one-step
  risk measures, and concrete instantiation on conditional mean-$\mathrm{CVaR}$.

## Source correspondence

Source: Xian Yu and Siqian Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in
Capacity Planning*, `arXiv:2411.01370v1` (`INFORMS-IJOC-Template.tex`):

- Section 2.2 (`INFORMS-IJOC-Template.tex`, lines 261–296):
  - Filtered probability space $(\Xi, \mathcal{F}, P)$ and spaces $\mathcal{Z}_t$:
    `IsStageFiltration`, `eq_const_of_measurable_bot`, `eq_integral_of_measurable_bot`,
    `ae_eq_integral_of_measurable_bot`, `IsStageRV`, `IsAdaptedProcess`, `IsTailAdaptedProcess`.
  - Definition 1 (line 264, coherent conditional risk measure): `IsCoherentCondRiskMeasure`,
    `IsCoherentCondRiskMeasure.ae_congr`, `IsCoherentCondRiskMeasure.map_zero`,
    `IsCoherentCondRiskMeasure.subadditive`, `isCoherentCondRiskMeasure_condExp`.
  - Equation (1) (`\label{ECRMs}`, line 270) and Equation (2) (`\label{eq:obj}`, line 279):
    `ecrmScalar`, `first_two_stages_eq_integral`, `ecrmNestedTail`, `ecrmNestedScalar`,
    `ecrmScalar_eq_ecrmNestedScalar`.
  - Equations (3)–(4) (`\label{eq:rho}`, lines 287–294):
    `finCondProbDist`, `finCondExp`, `finCondCVaR`, `finCondMeanCVaR`,
    `isCoherentCondRiskMeasure_finCondMeanCVaR`.
- Appendix A (`\label{e-companion:ECRMs}`, lines 1230–1274):
  - Definition 2 (line 1234): `IsMultiPeriodCondRiskMeasure`.
  - Definition 3 (line 1238): `IsDynamicRiskMeasure`.
  - Definition 4 (`\label{def:time-consistent}`, line 1241): `IsTimeConsistent`.
  - Theorem 6 (`\label{thm:ECRMs}`, line 1247) and dynamic ECRM recursion (lines 1252–1272):
    `ecrmStepOp`, `ecrmFold`, `ecrmDynamic`, `integral_ecrmDynamic_zero`,
    `ecrmDynamic_zero_ae_eq`, `ecrmDynamic_rec_of_lt`, `isDynamicRiskMeasure_ecrmDynamic`,
    `isTimeConsistent_ecrmDynamic`, `isTimeConsistent_ecrmDynamic_meanCVaR`,
    `exists_three_stage_meanCVaR_timeConsistent_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators

namespace Papers.arxiv_2411_01370

/-! ### Filtered probability space and adapted integrable processes -/

section StageFiltration

variable {T : ℕ} {Ξ : Type*}

/-- A finite-horizon stage filtration $\mathcal{F}_1 \subseteq \mathcal{F}_2 \subseteq \cdots
\subseteq \mathcal{F}_T$ on $(\Xi, \mathcal{F})$ indexed by `Fin T` (for $T > 0$), with trivial
initial $\sigma$-algebra $\mathcal{F}_1 = \bot$ and full terminal $\sigma$-algebra
$\mathcal{F}_T = \mathcal{F}$. -/
def IsStageFiltration (hT : 0 < T) [m₀ : MeasurableSpace Ξ]
    (ℱ : Fin T → MeasurableSpace Ξ) : Prop :=
  (∀ t : Fin T, ℱ t ≤ m₀) ∧ Monotone ℱ ∧ ℱ ⟨0, hT⟩ = ⊥ ∧
    ℱ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = m₀

/-- Unfolding formula for `IsStageFiltration`. -/
lemma isStageFiltration_def (hT : 0 < T) [m₀ : MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) :
    IsStageFiltration hT ℱ = ((∀ t : Fin T, ℱ t ≤ m₀) ∧ Monotone ℱ ∧ ℱ ⟨0, hT⟩ = ⊥ ∧
      ℱ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = m₀) := rfl

/-- Equivalence characterization of `IsStageFiltration`. -/
@[simp, grind =]
lemma isStageFiltration_iff {hT : 0 < T} [m₀ : MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ} :
    IsStageFiltration hT ℱ ↔ (∀ t : Fin T, ℱ t ≤ m₀) ∧ Monotone ℱ ∧ ℱ ⟨0, hT⟩ = ⊥ ∧
      ℱ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = m₀ := Iff.rfl

/-- Every $\sigma$-algebra in a stage filtration is a sub-$\sigma$-algebra of the ambient space. -/
lemma IsStageFiltration.le_ambient {hT : 0 < T} [m₀ : MeasurableSpace Ξ]
    {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ) (t : Fin T) : ℱ t ≤ m₀ := hℱ.1 t

/-- A stage filtration is monotone in the period index. -/
lemma IsStageFiltration.monotone {hT : 0 < T} [m₀ : MeasurableSpace Ξ]
    {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ) : Monotone ℱ := hℱ.2.1

/-- The initial $\sigma$-algebra of a stage filtration is $\bot = \{\emptyset, \Xi\}$. -/
lemma IsStageFiltration.init_eq_bot {hT : 0 < T} [m₀ : MeasurableSpace Ξ]
    {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ) : ℱ ⟨0, hT⟩ = ⊥ := hℱ.2.2.1

/-- The terminal $\sigma$-algebra of a stage filtration coincides with the ambient space. -/
lemma IsStageFiltration.last_eq_ambient {hT : 0 < T} [m₀ : MeasurableSpace Ξ]
    {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ) :
    ℱ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = m₀ := hℱ.2.2.2

/-- Any real-valued function measurable with respect to $\bot$ is constant and equals $W(\xi_0)$
everywhere for every $\xi_0 \in \Xi$. -/
theorem eq_const_of_measurable_bot {W : Ξ → ℝ} (hW : Measurable[⊥] W) (ξ₀ : Ξ) :
    W = fun _ ↦ W ξ₀ := by
  funext ξ
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hW (measurableSet_singleton (W ξ₀))) with
    hemp | huniv
  · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hemp ξ₀ rfl)
  · exact Set.mem_singleton_iff.mp (show ξ ∈ W ⁻¹' {W ξ₀} by rw [huniv]; trivial)

/-- Under a probability measure $P$, any $\bot$-measurable real-valued function equals its
expectation $\int W\,dP$ at every scenario $\xi \in \Xi$. -/
theorem eq_integral_of_measurable_bot [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {W : Ξ → ℝ} (hW : Measurable[⊥] W) (ξ : Ξ) :
    W ξ = ∫ ξ', W ξ' ∂P := by
  conv_rhs => rw [eq_const_of_measurable_bot hW ξ]
  simp

/-- Under a probability measure $P$, any $\bot$-measurable real-valued function is $P$-almost
everywhere equal to the constant function with value $\int W\,dP$. -/
theorem ae_eq_integral_of_measurable_bot [MeasurableSpace Ξ] (P : Measure Ξ)
    [IsProbabilityMeasure P] {W : Ξ → ℝ} (hW : Measurable[⊥] W) :
    W =ᵐ[P] fun _ ↦ ∫ ξ', W ξ' ∂P :=
  ae_of_all P fun ξ ↦ eq_integral_of_measurable_bot P hW ξ

/-- Membership predicate for the stage-$t$ random-variable space $\mathcal{Z}_t$:
$Z : \Xi \to \mathbb{R}$ is $\mathcal{F}_t$-measurable and $P$-integrable. -/
def IsStageRV [MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (t : Fin T) (Z : Ξ → ℝ) : Prop :=
  Measurable[ℱ t] Z ∧ Integrable Z P

/-- Unfolding formula for `IsStageRV`. -/
lemma isStageRV_def [MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (t : Fin T) (Z : Ξ → ℝ) : IsStageRV ℱ P t Z = (Measurable[ℱ t] Z ∧ Integrable Z P) := rfl

/-- Characterization of `IsStageRV` via $\mathcal{F}_t$-measurability and $P$-integrability. -/
@[simp, grind =]
lemma isStageRV_iff [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {t : Fin T} {Z : Ξ → ℝ} : IsStageRV ℱ P t Z ↔ Measurable[ℱ t] Z ∧ Integrable Z P := Iff.rfl

/-- An element of $\mathcal{Z}_t$ is $\mathcal{F}_t$-measurable. -/
lemma IsStageRV.measurable [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {t : Fin T} {Z : Ξ → ℝ} (hZ : IsStageRV ℱ P t Z) : Measurable[ℱ t] Z := hZ.1

/-- An element of $\mathcal{Z}_t$ is $P$-integrable. -/
lemma IsStageRV.integrable [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {t : Fin T} {Z : Ξ → ℝ} (hZ : IsStageRV ℱ P t Z) : Integrable Z P := hZ.2

/-- Monotonicity of $\mathcal{Z}_t$ along a monotone filtration: if $s \le t$, then
$\mathcal{Z}_s \subseteq \mathcal{Z}_t$. -/
lemma IsStageRV.mono [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ}
    (hmono : Monotone ℱ) {P : Measure Ξ} {s t : Fin T} (hst : s ≤ t) {Z : Ξ → ℝ}
    (hZ : IsStageRV ℱ P s Z) : IsStageRV ℱ P t Z :=
  ⟨hZ.1.mono (hmono hst) le_rfl, hZ.2⟩

/-- Constant functions belong to $\mathcal{Z}_t$ on any finite measure space. -/
lemma isStageRV_const [MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    [IsFiniteMeasure P] (t : Fin T) (c : ℝ) : IsStageRV ℱ P t (fun _ ↦ c) :=
  ⟨@measurable_const ℝ Ξ _ (ℱ t) c, integrable_const c⟩

/-- The zero random variable belongs to $\mathcal{Z}_t$. -/
lemma isStageRV_zero [MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (t : Fin T) : IsStageRV ℱ P t 0 :=
  ⟨@measurable_const ℝ Ξ _ (ℱ t) 0, integrable_zero Ξ ℝ P⟩

/-- $\mathcal{Z}_t$ is closed under pointwise addition. -/
lemma IsStageRV.add [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {t : Fin T} {Z₁ Z₂ : Ξ → ℝ} (h₁ : IsStageRV ℱ P t Z₁) (h₂ : IsStageRV ℱ P t Z₂) :
    IsStageRV ℱ P t (fun ξ ↦ Z₁ ξ + Z₂ ξ) :=
  ⟨@Measurable.add ℝ Ξ _ _ (ℱ t) _ _ _ h₁.1 h₂.1, h₁.2.add h₂.2⟩

/-- $\mathcal{Z}_t$ is closed under scalar multiplication. -/
lemma IsStageRV.const_mul [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {t : Fin T} {Z : Ξ → ℝ} (hZ : IsStageRV ℱ P t Z) (γ : ℝ) :
    IsStageRV ℱ P t (fun ξ ↦ γ * Z ξ) :=
  ⟨@Measurable.const_mul ℝ Ξ _ _ (ℱ t) _ _ hZ.1 γ, hZ.2.const_mul γ⟩

/-- Conditional expectation $P[Z \mid \mathcal{F}_t]$ belongs to $\mathcal{Z}_t$. -/
lemma isStageRV_condExp [MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (t : Fin T) (Z : Ξ → ℝ) : IsStageRV ℱ P t (P[Z | ℱ t]) :=
  ⟨stronglyMeasurable_condExp.measurable, integrable_condExp⟩

/-- An adapted integrable multi-period process $g \in \mathcal{Z}_1 \times \cdots \times
\mathcal{Z}_T$, satisfying $g_t \in \mathcal{Z}_t$ for every stage $t$. -/
def IsAdaptedProcess [MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (g : Fin T → Ξ → ℝ) : Prop :=
  ∀ t : Fin T, IsStageRV ℱ P t (g t)

/-- Unfolding formula for `IsAdaptedProcess`. -/
lemma isAdaptedProcess_def [MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (g : Fin T → Ξ → ℝ) : IsAdaptedProcess ℱ P g = ∀ t : Fin T, IsStageRV ℱ P t (g t) := rfl

/-- Characterization of `IsAdaptedProcess`. -/
@[simp, grind =]
lemma isAdaptedProcess_iff [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {g : Fin T → Ξ → ℝ} : IsAdaptedProcess ℱ P g ↔ ∀ t : Fin T, IsStageRV ℱ P t (g t) := Iff.rfl

/-- A tail-adapted integrable process on stages $\{t, \ldots, T\}$, modeling
$\mathcal{Z}_{t, T} = \mathcal{Z}_t \times \cdots \times \mathcal{Z}_T$. -/
def IsTailAdaptedProcess [MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (t : Fin T) (g : Fin T → Ξ → ℝ) : Prop :=
  ∀ s : Fin T, t ≤ s → IsStageRV ℱ P s (g s)

/-- Unfolding formula for `IsTailAdaptedProcess`. -/
lemma isTailAdaptedProcess_def [MeasurableSpace Ξ] (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (t : Fin T) (g : Fin T → Ξ → ℝ) :
    IsTailAdaptedProcess ℱ P t g = ∀ s : Fin T, t ≤ s → IsStageRV ℱ P s (g s) := rfl

/-- Characterization of `IsTailAdaptedProcess`. -/
@[simp, grind =]
lemma isTailAdaptedProcess_iff [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {t : Fin T} {g : Fin T → Ξ → ℝ} :
    IsTailAdaptedProcess ℱ P t g ↔ ∀ s : Fin T, t ≤ s → IsStageRV ℱ P s (g s) := Iff.rfl

/-- Every adapted process is tail-adapted from any starting period $t$. -/
lemma IsAdaptedProcess.isTailAdaptedProcess [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ}
    {P : Measure Ξ} {g : Fin T → Ξ → ℝ} (hg : IsAdaptedProcess ℱ P g) (t : Fin T) :
    IsTailAdaptedProcess ℱ P t g := fun s _ ↦ hg s

/-- Tail-adaptedness is antitone in the starting period: if $l \le k$, a process adapted from $l$
is also adapted from $k$. -/
lemma IsTailAdaptedProcess.mono_start [MeasurableSpace Ξ] {ℱ : Fin T → MeasurableSpace Ξ}
    {P : Measure Ξ} {l k : Fin T} (hlk : l ≤ k) {g : Fin T → Ξ → ℝ}
    (hg : IsTailAdaptedProcess ℱ P l g) : IsTailAdaptedProcess ℱ P k g :=
  fun s hks ↦ hg s (hlk.trans hks)

end StageFiltration

/-! ### Coherent one-step conditional risk measures -/

section CoherentCondRiskMeasure

variable {T : ℕ} {Ξ : Type*} [m₀ : MeasurableSpace Ξ]

/-- A **coherent one-step conditional risk measure** mapping $\mathcal{Z}_{t_{\mathrm{curr}}} \to
\mathcal{Z}_{t_{\mathrm{prev}}}$ with respect to the $P$-almost-everywhere order: it preserves
stagewise measurability and integrability, and satisfies almost-everywhere monotonicity, convexity,
$\mathcal{Z}_{t_{\mathrm{prev}}}$-translation invariance, and nonnegative positive homogeneity. -/
def IsCoherentCondRiskMeasure (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    {t_prev t_curr : Fin T} (ρ : (Ξ → ℝ) → (Ξ → ℝ)) : Prop :=
  (∀ Z, IsStageRV ℱ P t_curr Z → IsStageRV ℱ P t_prev (ρ Z)) ∧
    (∀ Z₁ Z₂, IsStageRV ℱ P t_curr Z₁ → IsStageRV ℱ P t_curr Z₂ →
      Z₂ ≤ᵐ[P] Z₁ → ρ Z₂ ≤ᵐ[P] ρ Z₁) ∧
    (∀ Z₁ Z₂ (γ : ℝ), IsStageRV ℱ P t_curr Z₁ → IsStageRV ℱ P t_curr Z₂ → γ ∈ Set.Icc 0 1 →
      ρ (fun ξ ↦ γ * Z₁ ξ + (1 - γ) * Z₂ ξ) ≤ᵐ[P] fun ξ ↦ γ * ρ Z₁ ξ + (1 - γ) * ρ Z₂ ξ) ∧
    (∀ Z W, IsStageRV ℱ P t_curr Z → IsStageRV ℱ P t_prev W →
      ρ (fun ξ ↦ Z ξ + W ξ) =ᵐ[P] fun ξ ↦ ρ Z ξ + W ξ) ∧
    (∀ Z (γ : ℝ), IsStageRV ℱ P t_curr Z → 0 ≤ γ →
      ρ (fun ξ ↦ γ * Z ξ) =ᵐ[P] fun ξ ↦ γ * ρ Z ξ)

/-- Unfolding formula for `IsCoherentCondRiskMeasure`. -/
lemma isCoherentCondRiskMeasure_def (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    {t_prev t_curr : Fin T} (ρ : (Ξ → ℝ) → (Ξ → ℝ)) :
    IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ =
      ((∀ Z, IsStageRV ℱ P t_curr Z → IsStageRV ℱ P t_prev (ρ Z)) ∧
        (∀ Z₁ Z₂, IsStageRV ℱ P t_curr Z₁ → IsStageRV ℱ P t_curr Z₂ →
          Z₂ ≤ᵐ[P] Z₁ → ρ Z₂ ≤ᵐ[P] ρ Z₁) ∧
        (∀ Z₁ Z₂ (γ : ℝ), IsStageRV ℱ P t_curr Z₁ → IsStageRV ℱ P t_curr Z₂ → γ ∈ Set.Icc 0 1 →
          ρ (fun ξ ↦ γ * Z₁ ξ + (1 - γ) * Z₂ ξ) ≤ᵐ[P] fun ξ ↦ γ * ρ Z₁ ξ + (1 - γ) * ρ Z₂ ξ) ∧
        (∀ Z W, IsStageRV ℱ P t_curr Z → IsStageRV ℱ P t_prev W →
          ρ (fun ξ ↦ Z ξ + W ξ) =ᵐ[P] fun ξ ↦ ρ Z ξ + W ξ) ∧
        (∀ Z (γ : ℝ), IsStageRV ℱ P t_curr Z → 0 ≤ γ →
          ρ (fun ξ ↦ γ * Z ξ) =ᵐ[P] fun ξ ↦ γ * ρ Z ξ)) := rfl

/-- Characterization of `IsCoherentCondRiskMeasure`. -/
@[simp, grind =]
lemma isCoherentCondRiskMeasure_iff {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {t_prev t_curr : Fin T} {ρ : (Ξ → ℝ) → (Ξ → ℝ)} :
    IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ ↔
      (∀ Z, IsStageRV ℱ P t_curr Z → IsStageRV ℱ P t_prev (ρ Z)) ∧
        (∀ Z₁ Z₂, IsStageRV ℱ P t_curr Z₁ → IsStageRV ℱ P t_curr Z₂ →
          Z₂ ≤ᵐ[P] Z₁ → ρ Z₂ ≤ᵐ[P] ρ Z₁) ∧
        (∀ Z₁ Z₂ (γ : ℝ), IsStageRV ℱ P t_curr Z₁ → IsStageRV ℱ P t_curr Z₂ → γ ∈ Set.Icc 0 1 →
          ρ (fun ξ ↦ γ * Z₁ ξ + (1 - γ) * Z₂ ξ) ≤ᵐ[P] fun ξ ↦ γ * ρ Z₁ ξ + (1 - γ) * ρ Z₂ ξ) ∧
        (∀ Z W, IsStageRV ℱ P t_curr Z → IsStageRV ℱ P t_prev W →
          ρ (fun ξ ↦ Z ξ + W ξ) =ᵐ[P] fun ξ ↦ ρ Z ξ + W ξ) ∧
        (∀ Z (γ : ℝ), IsStageRV ℱ P t_curr Z → 0 ≤ γ →
          ρ (fun ξ ↦ γ * Z ξ) =ᵐ[P] fun ξ ↦ γ * ρ Z ξ) := Iff.rfl

namespace IsCoherentCondRiskMeasure

/-- Stagewise codomain property: $\rho$ maps $\mathcal{Z}_{t_{\mathrm{curr}}}$ into
$\mathcal{Z}_{t_{\mathrm{prev}}}$. -/
lemma map_stageRV {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ} {t_prev t_curr : Fin T}
    {ρ : (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ)
    {Z : Ξ → ℝ} (hZ : IsStageRV ℱ P t_curr Z) : IsStageRV ℱ P t_prev (ρ Z) := hρ.1 Z hZ

/-- Almost-everywhere monotonicity of a coherent conditional risk measure. -/
lemma mono_ae {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ} {t_prev t_curr : Fin T}
    {ρ : (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ)
    {Z₁ Z₂ : Ξ → ℝ} (hZ₁ : IsStageRV ℱ P t_curr Z₁) (hZ₂ : IsStageRV ℱ P t_curr Z₂)
    (hle : Z₂ ≤ᵐ[P] Z₁) : ρ Z₂ ≤ᵐ[P] ρ Z₁ := hρ.2.1 Z₁ Z₂ hZ₁ hZ₂ hle

/-- Convexity of a coherent conditional risk measure on $\gamma \in [0, 1]$. -/
lemma convex_ae {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ} {t_prev t_curr : Fin T}
    {ρ : (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ)
    {Z₁ Z₂ : Ξ → ℝ} {γ : ℝ} (hZ₁ : IsStageRV ℱ P t_curr Z₁) (hZ₂ : IsStageRV ℱ P t_curr Z₂)
    (hγ : γ ∈ Set.Icc 0 1) :
    ρ (fun ξ ↦ γ * Z₁ ξ + (1 - γ) * Z₂ ξ) ≤ᵐ[P] fun ξ ↦ γ * ρ Z₁ ξ + (1 - γ) * ρ Z₂ ξ :=
  hρ.2.2.1 Z₁ Z₂ γ hZ₁ hZ₂ hγ

/-- Conditional translation invariance of a coherent conditional risk measure. -/
lemma add_stageRV_ae {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ} {t_prev t_curr : Fin T}
    {ρ : (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ)
    {Z W : Ξ → ℝ} (hZ : IsStageRV ℱ P t_curr Z) (hW : IsStageRV ℱ P t_prev W) :
    ρ (fun ξ ↦ Z ξ + W ξ) =ᵐ[P] fun ξ ↦ ρ Z ξ + W ξ := hρ.2.2.2.1 Z W hZ hW

/-- Nonnegative positive homogeneity of a coherent conditional risk measure. -/
lemma posHom_ae {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ} {t_prev t_curr : Fin T}
    {ρ : (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ)
    {Z : Ξ → ℝ} {γ : ℝ} (hZ : IsStageRV ℱ P t_curr Z) (hγ : 0 ≤ γ) :
    ρ (fun ξ ↦ γ * Z ξ) =ᵐ[P] fun ξ ↦ γ * ρ Z ξ := hρ.2.2.2.2 Z γ hZ hγ

/-- **Almost-everywhere congruence**: if $Z_1 = Z_2$ $P$-almost everywhere for
$Z_1, Z_2 \in \mathcal{Z}_{t_{\mathrm{curr}}}$, then $\rho(Z_1) = \rho(Z_2)$ $P$-almost
everywhere. -/
theorem ae_congr {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ} {t_prev t_curr : Fin T}
    {ρ : (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ)
    {Z₁ Z₂ : Ξ → ℝ} (hZ₁ : IsStageRV ℱ P t_curr Z₁) (hZ₂ : IsStageRV ℱ P t_curr Z₂)
    (heq : Z₁ =ᵐ[P] Z₂) : ρ Z₁ =ᵐ[P] ρ Z₂ :=
  (hρ.mono_ae hZ₂ hZ₁ heq.le).antisymm (hρ.mono_ae hZ₁ hZ₂ heq.symm.le)

/-- **Zero preservation**: $\rho(0) = 0$ $P$-almost everywhere. -/
theorem map_zero {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ} {t_prev t_curr : Fin T}
    {ρ : (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ) :
    ρ 0 =ᵐ[P] 0 := by
  have hhom := hρ.posHom_ae (isStageRV_zero ℱ P t_curr) (le_refl (0 : ℝ))
  have heq : (fun ξ : Ξ ↦ (0 : ℝ) * (0 : Ξ → ℝ) ξ) = 0 := by ext ξ; simp
  rw [heq] at hhom
  filter_upwards [hhom] with ξ hξ using by simpa using hξ

/-- Predictable random variables pass unchanged through a coherent conditional risk measure:
$\rho(W) = W$ $P$-almost everywhere for $W \in \mathcal{Z}_{t_{\mathrm{prev}}}$. -/
theorem map_prev_ae {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {t_prev t_curr : Fin T} {ρ : (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ)
    {W : Ξ → ℝ} (hW : IsStageRV ℱ P t_prev W) : ρ W =ᵐ[P] W := by
  have htr := hρ.add_stageRV_ae (isStageRV_zero ℱ P t_curr) hW
  have heq : (fun ξ : Ξ ↦ (0 : Ξ → ℝ) ξ + W ξ) = W := by ext ξ; simp
  rw [heq] at htr
  filter_upwards [htr, hρ.map_zero] with ξ h1 h0 using by simp [h1, h0]

/-- **Subadditivity**: $\rho(Z_1 + Z_2) \le \rho(Z_1) + \rho(Z_2)$ $P$-almost everywhere, derived
from convexity at $\gamma = 1/2$ and positive homogeneity at $\gamma = 2$. -/
theorem subadditive {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ} {t_prev t_curr : Fin T}
    {ρ : (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr) ρ)
    {Z₁ Z₂ : Ξ → ℝ} (hZ₁ : IsStageRV ℱ P t_curr Z₁) (hZ₂ : IsStageRV ℱ P t_curr Z₂) :
    ρ (fun ξ ↦ Z₁ ξ + Z₂ ξ) ≤ᵐ[P] fun ξ ↦ ρ Z₁ ξ + ρ Z₂ ξ := by
  let halfSum : Ξ → ℝ := fun ξ ↦ (1 / 2 : ℝ) * Z₁ ξ + (1 - 1 / 2) * Z₂ ξ
  have hhalf_rv : IsStageRV ℱ P t_curr halfSum :=
    (hZ₁.const_mul (1 / 2)).add (hZ₂.const_mul (1 - 1 / 2))
  have hconv := hρ.convex_ae hZ₁ hZ₂ (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
  have hhom := hρ.posHom_ae hhalf_rv (show (0 : ℝ) ≤ 2 by norm_num)
  have hsum_eq : (fun ξ ↦ (2 : ℝ) * halfSum ξ) = fun ξ ↦ Z₁ ξ + Z₂ ξ := by
    ext ξ; dsimp only [halfSum]; ring
  rw [hsum_eq] at hhom
  filter_upwards [hhom, hconv] with ξ h₁ h₂
  have hmul : 2 * ρ halfSum ξ ≤ 2 * ((1 / 2 : ℝ) * ρ Z₁ ξ + (1 - 1 / 2) * ρ Z₂ ξ) :=
    mul_le_mul_of_nonneg_left h₂ (by norm_num)
  change ρ (fun ξ ↦ Z₁ ξ + Z₂ ξ) ξ = 2 * ρ halfSum ξ at h₁
  linarith

end IsCoherentCondRiskMeasure

/-- **Conditional expectation is a coherent one-step conditional risk measure** mapping
$\mathcal{Z}_{t_{\mathrm{curr}}} \to \mathcal{Z}_{t_{\mathrm{prev}}}$ on any finite measure space
whenever $\mathcal{F}_{t_{\mathrm{prev}}} \le m_0$. -/
theorem isCoherentCondRiskMeasure_condExp {P : Measure Ξ} [IsFiniteMeasure P]
    (ℱ : Fin T → MeasurableSpace Ξ) {t_prev t_curr : Fin T} (hle : ℱ t_prev ≤ m₀) :
    IsCoherentCondRiskMeasure ℱ P (t_prev := t_prev) (t_curr := t_curr)
      (fun Z ↦ P[Z | ℱ t_prev]) := by
  refine ⟨fun Z _ ↦ isStageRV_condExp ℱ P t_prev Z,
    fun Z₁ Z₂ hZ₁ hZ₂ hle_ae ↦ condExp_mono hZ₂.2 hZ₁.2 hle_ae,
    fun Z₁ Z₂ γ hZ₁ hZ₂ _ ↦ ?_, fun Z W hZ hW ↦ ?_, fun Z γ _ _ ↦ ?_⟩
  · have hadd := condExp_add (hZ₁.2.const_mul γ) (hZ₂.2.const_mul (1 - γ)) (ℱ t_prev)
    have hsmul₁ := condExp_smul γ Z₁ (ℱ t_prev) (μ := P)
    have hsmul₂ := condExp_smul (1 - γ) Z₂ (ℱ t_prev) (μ := P)
    filter_upwards [hadd, hsmul₁, hsmul₂] with ξ ha hs₁ hs₂
    have h1 : (fun ξ ↦ γ * Z₁ ξ + (1 - γ) * Z₂ ξ) = (γ • Z₁) + ((1 - γ) • Z₂) := rfl
    change P[((fun ξ ↦ γ * Z₁ ξ) + (fun ξ ↦ (1 - γ) * Z₂ ξ)) | ℱ t_prev] ξ ≤ _
    rw [ha, Pi.add_apply]
    change P[γ • Z₁ | ℱ t_prev] ξ + P[(1 - γ) • Z₂ | ℱ t_prev] ξ ≤ _
    rw [hs₁, hs₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  · have hadd := condExp_add hZ.2 hW.2 (ℱ t_prev)
    have hW_eq : P[W | ℱ t_prev] = W :=
      condExp_of_stronglyMeasurable hle hW.1.stronglyMeasurable hW.2
    filter_upwards [hadd] with ξ ha
    change P[(Z + W) | ℱ t_prev] ξ = _
    rw [ha, Pi.add_apply, hW_eq]
  · simpa [Pi.smul_def, smul_eq_mul] using condExp_smul γ Z (ℱ t_prev) (μ := P)

end CoherentCondRiskMeasure

/-! ### Finite-partition conditional mean-CVaR coherent risk measure -/

section FinitePartitionMeanCVaR

variable {Ω : Type*} [Fintype Ω]

/-- Conditional probability weight vector $q(\cdot \mid \pi(\omega_0))$ on a finite scenario space
$\Omega$ given the atom $\{ \omega \in \Omega \mid \pi(\omega) = \pi(\omega_0) \}$ of a partition
projection $\pi : \Omega \to \alpha$, falling back to $q$ on zero-probability atoms. -/
noncomputable def finCondProbDist {α : Type*} [DecidableEq α] (q : Ω → ℝ) (π : Ω → α)
    (ω₀ : Ω) : Ω → ℝ :=
  let m := ∑ ω' : Ω, if π ω' = π ω₀ then q ω' else 0
  if m = 0 then q else fun ω ↦ if π ω = π ω₀ then q ω / m else 0

/-- If $\pi(\omega_1) = \pi(\omega_2)$, their conditional probability distributions coincide. -/
lemma finCondProbDist_eq_of_proj_eq {α : Type*} [DecidableEq α] (q : Ω → ℝ) (π : Ω → α)
    {ω₁ ω₂ : Ω} (hπ : π ω₁ = π ω₂) : finCondProbDist q π ω₁ = finCondProbDist q π ω₂ := by
  ext ω; simp [finCondProbDist, hπ]

/-- When $q$ is a probability distribution on $\Omega$, `finCondProbDist q π ω₀` is a probability
distribution on $\Omega$ for every $\omega_0 \in \Omega$. -/
theorem isProbDist_finCondProbDist {α : Type*} [DecidableEq α] {q : Ω → ℝ} (hq : IsProbDist q)
    (π : Ω → α) (ω₀ : Ω) : IsProbDist (finCondProbDist q π ω₀) := by
  dsimp only [finCondProbDist]
  set m := ∑ ω' : Ω, if π ω' = π ω₀ then q ω' else 0
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun ω' _ ↦ by split_ifs <;> [exact hq.nonneg ω'; linarith]
  split_ifs with hm0
  · exact hq
  · refine ⟨fun ω ↦ ?_, ?_⟩
    · dsimp only; split_ifs
      · exact div_nonneg (hq.nonneg ω) hm_nn
      · exact le_rfl
    · have hrew : (∑ ω : Ω, if π ω = π ω₀ then q ω / m else 0) =
          (∑ ω : Ω, if π ω = π ω₀ then q ω else 0) / m := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs <;> simp
      rw [hrew]; exact div_self hm0

private lemma atom_mass_pos_of_pos {α : Type*} [DecidableEq α] {q : Ω → ℝ} (hq : IsProbDist q)
    (π : Ω → α) {ω₀ : Ω} (hpos : 0 < q ω₀) :
    0 < ∑ ω' : Ω, if π ω' = π ω₀ then q ω' else 0 := by
  have hle : q ω₀ ≤ ∑ ω' : Ω, if π ω' = π ω₀ then q ω' else 0 := by
    have hterm : q ω₀ = (if π ω₀ = π ω₀ then q ω₀ else 0) := by simp
    rw [hterm]
    exact Finset.single_le_sum (f := fun ω' : Ω ↦ if π ω' = π ω₀ then q ω' else 0)
      (fun ω' _ ↦ by split_ifs <;> [exact hq.nonneg ω'; exact le_rfl]) (Finset.mem_univ ω₀)
  exact hpos.trans_le hle

private lemma finCondProbDist_eq_zero_of_ne {α : Type*} [DecidableEq α] {q : Ω → ℝ}
    (hq : IsProbDist q) (π : Ω → α) {ω₀ ω : Ω} (hpos : 0 < q ω₀) (hne : π ω ≠ π ω₀) :
    finCondProbDist q π ω₀ ω = 0 := by
  have hm_ne : (∑ ω' : Ω, if π ω' = π ω₀ then q ω' else 0) ≠ 0 :=
    (atom_mass_pos_of_pos hq π hpos).ne'
  simp [finCondProbDist, hm_ne, hne]

/-- Conditional expectation on a finite probability space $(\Omega, q)$ given a projection
$\pi : \Omega \to \alpha$, evaluated via `finCondProbDist`. -/
noncomputable def finCondExp {α : Type*} [DecidableEq α] (q : Ω → ℝ) (π : Ω → α)
    (Z : Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ ω' : Ω, finCondProbDist q π ω ω' * Z ω'

/-- Conditional Value-at-Risk $\mathrm{CVaR}_\beta[Z \mid \pi]$ on a nonempty finite probability
space $(\Omega, q)$ given a projection $\pi : \Omega \to \alpha$, built directly from
`ProbabilityTheory.finCVaR`. -/
noncomputable def finCondCVaR [Nonempty Ω] {α : Type*} [DecidableEq α] (q : Ω → ℝ) (π : Ω → α)
    (β : ℝ) (Z : Ω → ℝ) (ω : Ω) : ℝ :=
  finCVaR (finCondProbDist q π ω) β Z

/-- Single-period conditional mean-$\mathrm{CVaR}$ risk measure
$(1 - \lambda)\,\mathbb{E}[Z \mid \pi] + \lambda\,\mathrm{CVaR}_\beta[Z \mid \pi]$ on a nonempty
finite probability space $(\Omega, q)$. -/
noncomputable def finCondMeanCVaR [Nonempty Ω] {α : Type*} [DecidableEq α] (q : Ω → ℝ)
    (π : Ω → α) (lam β : ℝ) (Z : Ω → ℝ) (ω : Ω) : ℝ :=
  (1 - lam) * finCondExp q π Z ω + lam * finCondCVaR q π β Z ω

/-- Unfolding formula for `finCondMeanCVaR`. -/
lemma finCondMeanCVaR_def [Nonempty Ω] {α : Type*} [DecidableEq α] (q : Ω → ℝ) (π : Ω → α)
    (lam β : ℝ) (Z : Ω → ℝ) :
    finCondMeanCVaR q π lam β Z =
      fun ω ↦ (1 - lam) * finCondExp q π Z ω + lam * finCondCVaR q π β Z ω := rfl

/-- Evaluation formula for `finCondMeanCVaR`. -/
@[simp, grind =]
lemma finCondMeanCVaR_apply [Nonempty Ω] {α : Type*} [DecidableEq α] (q : Ω → ℝ) (π : Ω → α)
    (lam β : ℝ) (Z : Ω → ℝ) (ω : Ω) :
    finCondMeanCVaR q π lam β Z ω =
      (1 - lam) * finCondExp q π Z ω + lam * finCondCVaR q π β Z ω := rfl

private lemma ae_le_toMeasure_iff_forall_pos [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {f g : Ω → ℝ} :
    (f ≤ᵐ[hq.toPMF.toMeasure] g) ↔ ∀ ω : Ω, 0 < q ω → f ω ≤ g ω := by
  rw [Filter.EventuallyLE, eventually_iff_exists_mem]
  refine ⟨fun ⟨S, hS, hle⟩ ω hpos ↦ ?_, fun h ↦ ⟨{ω | 0 < q ω}, ?_, fun ω hω ↦ h ω hω⟩⟩
  · rw [mem_ae_iff] at hS
    by_contra hnot
    have hle_meas : hq.toPMF.toMeasure {ω} ≤ hq.toPMF.toMeasure Sᶜ :=
      measure_mono (Set.singleton_subset_iff.mpr fun hs ↦ hnot (hle ω hs))
    rw [hS, nonpos_iff_eq_zero, PMF.toMeasure_apply_singleton _ ω (measurableSet_singleton ω),
      IsProbDist.toPMF_apply, ENNReal.ofReal_eq_zero] at hle_meas
    linarith
  · rw [mem_ae_iff, PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hpos : 0 < q ω
    · simp [hpos]
    · simp [IsProbDist.toPMF_apply, le_antisymm (not_lt.mp hpos) (hq.nonneg ω)]

private lemma ae_eq_toMeasure_iff_forall_pos [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {q : Ω → ℝ} (hq : IsProbDist q) {f g : Ω → ℝ} :
    (f =ᵐ[hq.toPMF.toMeasure] g) ↔ ∀ ω : Ω, 0 < q ω → f ω = g ω := by
  have h1 := ae_le_toMeasure_iff_forall_pos hq (f := f) (g := g)
  have h2 := ae_le_toMeasure_iff_forall_pos hq (f := g) (g := f)
  constructor
  · intro heq ω hp
    exact le_antisymm (h1.mp heq.le ω hp) (h2.mp heq.symm.le ω hp)
  · intro h
    exact (h1.mpr fun ω hp ↦ (h ω hp).le).antisymm (h2.mpr fun ω hp ↦ (h ω hp).ge)

omit [Fintype Ω] in
private lemma eq_of_measurable_comap_top {α : Type*} {π : Ω → α} {W : Ω → ℝ}
    (hW : Measurable[(⊤ : MeasurableSpace α).comap π] W) {ω₁ ω₂ : Ω} (hπ : π ω₁ = π ω₂) :
    W ω₁ = W ω₂ := by
  rcases hW (measurableSet_singleton (W ω₂)) with ⟨A, _, hA⟩
  have hmem₂ : ω₂ ∈ π ⁻¹' A := by rw [hA]; rfl
  have hmem₁ : ω₁ ∈ W ⁻¹' {W ω₂} := by rw [← hA]; simpa [hπ] using hmem₂
  exact Set.mem_singleton_iff.mp hmem₁

private lemma finCVaR_mono_of_pos [Nonempty Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {Z₁ Z₂ : Ω → ℝ} (hle : ∀ ω, 0 < p ω → Z₂ ω ≤ Z₁ ω) :
    finCVaR p β Z₂ ≤ finCVaR p β Z₁ := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := inferInstance
  let _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  rw [finCVaR_eq_rvExpectedShortfall hp hβ Z₂, finCVaR_eq_rvExpectedShortfall hp hβ Z₁]
  exact rvExpectedShortfall_mono_ae hβ Integrable.of_finite Integrable.of_finite
    ((ae_le_toMeasure_iff_forall_pos hp).mpr hle)

private lemma finCVaR_add_const [Nonempty Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) (c : ℝ) :
    finCVaR p β (fun ω ↦ Z ω + c) = finCVaR p β Z + c := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := inferInstance
  let _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  rw [finCVaR_eq_rvExpectedShortfall hp hβ, finCVaR_eq_rvExpectedShortfall hp hβ]
  exact rvExpectedShortfall_add_const hβ Integrable.of_finite c

private lemma finCVaR_const_mul [Nonempty Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (Z : Ω → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    finCVaR p β (fun ω ↦ γ * Z ω) = γ * finCVaR p β Z := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := inferInstance
  let _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  rw [finCVaR_eq_rvExpectedShortfall hp hβ, finCVaR_eq_rvExpectedShortfall hp hβ]
  exact rvExpectedShortfall_const_mul_of_nonneg hβ Integrable.of_finite hγ

private lemma finCVaR_convex [Nonempty Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (Z₁ Z₂ : Ω → ℝ) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    finCVaR p β (fun ω ↦ γ * Z₁ ω + (1 - γ) * Z₂ ω) ≤
      γ * finCVaR p β Z₁ + (1 - γ) * finCVaR p β Z₂ := by
  let _ : MeasurableSpace Ω := ⊤
  have _ : DiscreteMeasurableSpace Ω := inferInstance
  let _ : IsProbabilityMeasure hp.toPMF.toMeasure := PMF.toMeasure.isProbabilityMeasure hp.toPMF
  rw [finCVaR_eq_rvExpectedShortfall hp hβ, finCVaR_eq_rvExpectedShortfall hp hβ Z₁,
    finCVaR_eq_rvExpectedShortfall hp hβ Z₂]
  have hsub := rvExpectedShortfall_add_le (P := hp.toPMF.toMeasure) hβ
    (Integrable.of_finite (f := fun ω ↦ γ * Z₁ ω))
    (Integrable.of_finite (f := fun ω ↦ (1 - γ) * Z₂ ω))
  rw [rvExpectedShortfall_const_mul_of_nonneg hβ Integrable.of_finite hγ.1,
    rvExpectedShortfall_const_mul_of_nonneg hβ Integrable.of_finite (sub_nonneg.mpr hγ.2)] at hsub
  exact hsub

/-- **Coherence of finite-partition conditional mean-$\mathrm{CVaR}$**: on any nonempty finite
probability space $(\Omega, q)$ equipped with the discrete $\sigma$-algebra and filtration
$\mathcal{F}_t = \sigma(\pi_t)$ generated by projections $\pi_t : \Omega \to \alpha_t$, the
single-period conditional mean-$\mathrm{CVaR}$ operator `finCondMeanCVaR q (π t_prev) lam β`
satisfies `IsCoherentCondRiskMeasure` for all $\lambda \in [0, 1]$ and $\beta \in (0, 1)$. -/
theorem isCoherentCondRiskMeasure_finCondMeanCVaR [Nonempty Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {T : ℕ} {α : Fin T → Type*} [∀ t, DecidableEq (α t)]
    (π : ∀ t : Fin T, Ω → α t) {q : Ω → ℝ} (hq : IsProbDist q)
    (t_prev t_curr : Fin T) {lam β : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let ℱ : Fin T → MeasurableSpace Ω := fun t ↦ (⊤ : MeasurableSpace (α t)).comap (π t)
    IsCoherentCondRiskMeasure ℱ hq.toPMF.toMeasure (t_prev := t_prev) (t_curr := t_curr)
      (finCondMeanCVaR q (π t_prev) lam β) := by
  intro ℱ
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
  have hmeas_prev : ∀ Z : Ω → ℝ, Measurable[ℱ t_prev] (finCondMeanCVaR q (π t_prev) lam β Z) := by
    intro Z
    let g : α t_prev → ℝ := fun a ↦
      if h : ∃ ω, π t_prev ω = a then
        let ω₀ := Classical.choose h
        (1 - lam) * (∑ ω', finCondProbDist q (π t_prev) ω₀ ω' * Z ω') +
          lam * finCVaR (finCondProbDist q (π t_prev) ω₀) β Z
      else 0
    have hcomp : finCondMeanCVaR q (π t_prev) lam β Z = g ∘ π t_prev := by
      ext ω
      have hex : ∃ ω', π t_prev ω' = π t_prev ω := ⟨ω, rfl⟩
      have hp_eq := finCondProbDist_eq_of_proj_eq q (π t_prev) (Classical.choose_spec hex)
      simp only [Function.comp_apply, g, dite_eq_left hex, finCondMeanCVaR_apply, finCondExp,
        finCondCVaR, hp_eq]
    rw [hcomp]
    exact (@measurable_from_top (α t_prev) ℝ _ g).comp (comap_measurable (π t_prev))
  refine ⟨fun Z _ ↦ ⟨hmeas_prev Z, Integrable.of_finite⟩,
    fun Z₁ Z₂ _ _ hle ↦ ?_, fun Z₁ Z₂ γ _ _ hγ ↦ ?_, fun Z W _ hW ↦ ?_, fun Z γ _ hγ ↦ ?_⟩
  · rw [ae_le_toMeasure_iff_forall_pos hq] at hle ⊢
    intro ω₀ hpos₀
    have hp := isProbDist_finCondProbDist hq (π t_prev) ω₀
    have hle_cond : ∀ ω', 0 < finCondProbDist q (π t_prev) ω₀ ω' → Z₂ ω' ≤ Z₁ ω' := by
      intro ω' hp_pos
      by_cases hq_pos : 0 < q ω'
      · exact hle ω' hq_pos
      · have hq0 : q ω' = 0 := le_antisymm (not_lt.mp hq_pos) (hq.nonneg ω')
        have hm_ne := (atom_mass_pos_of_pos hq (π t_prev) hpos₀).ne'
        simp [finCondProbDist, hm_ne, hq0] at hp_pos
    have hexp_le : finCondExp q (π t_prev) Z₂ ω₀ ≤ finCondExp q (π t_prev) Z₁ ω₀ := by
      refine Finset.sum_le_sum fun ω' _ ↦ ?_
      rcases (hp.nonneg ω').eq_or_lt with hp0 | hp_pos
      · simp [← hp0]
      · exact mul_le_mul_of_nonneg_left (hle_cond ω' hp_pos) hp_pos.le
    exact add_le_add (mul_le_mul_of_nonneg_left hexp_le h1lam)
      (mul_le_mul_of_nonneg_left (finCVaR_mono_of_pos hp hβ hle_cond) hlam.1)
  · rw [ae_le_toMeasure_iff_forall_pos hq]
    intro ω₀ _
    have hp := isProbDist_finCondProbDist hq (π t_prev) ω₀
    have hexp_eq : finCondExp q (π t_prev) (fun ω ↦ γ * Z₁ ω + (1 - γ) * Z₂ ω) ω₀ =
        γ * finCondExp q (π t_prev) Z₁ ω₀ + (1 - γ) * finCondExp q (π t_prev) Z₂ ω₀ := by
      simp only [finCondExp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun ω' _ ↦ by ring
    simp only [finCondMeanCVaR_apply, hexp_eq, finCondCVaR]
    linarith [mul_le_mul_of_nonneg_left (finCVaR_convex hp hβ Z₁ Z₂ hγ) hlam.1]
  · rw [ae_eq_toMeasure_iff_forall_pos hq]
    intro ω₀ hpos₀
    have hp := isProbDist_finCondProbDist hq (π t_prev) ω₀
    have hW_const : ∀ ω', finCondProbDist q (π t_prev) ω₀ ω' * W ω' =
        finCondProbDist q (π t_prev) ω₀ ω' * W ω₀ := fun ω' ↦ by
      by_cases hπ_eq : π t_prev ω' = π t_prev ω₀
      · rw [eq_of_measurable_comap_top hW.1 hπ_eq]
      · rw [finCondProbDist_eq_zero_of_ne hq (π t_prev) hpos₀ hπ_eq, zero_mul, zero_mul]
    have hexp_add : finCondExp q (π t_prev) (fun ω ↦ Z ω + W ω) ω₀ =
        finCondExp q (π t_prev) Z ω₀ + W ω₀ := by
      simp only [finCondExp, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun ω' _ ↦ hW_const ω', ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    have hcvar_eq : finCondCVaR q (π t_prev) β (fun ω ↦ Z ω + W ω) ω₀ =
        finCondCVaR q (π t_prev) β (fun ω ↦ Z ω + W ω₀) ω₀ := by
      refine le_antisymm (finCVaR_mono_of_pos hp hβ fun ω' hp_pos ↦ ?_)
        (finCVaR_mono_of_pos hp hβ fun ω' hp_pos ↦ ?_) <;>
      · by_cases hπ_eq : π t_prev ω' = π t_prev ω₀
        · rw [eq_of_measurable_comap_top hW.1 hπ_eq]
        · exact False.elim (hp_pos.ne' (finCondProbDist_eq_zero_of_ne hq (π t_prev) hpos₀ hπ_eq))
    rw [finCondMeanCVaR_apply, finCondMeanCVaR_apply, hexp_add, hcvar_eq, finCondCVaR,
      finCondCVaR, finCVaR_add_const hp hβ Z (W ω₀)]
    ring
  · rw [ae_eq_toMeasure_iff_forall_pos hq]
    intro ω₀ _
    have hp := isProbDist_finCondProbDist hq (π t_prev) ω₀
    have hexp_mul : finCondExp q (π t_prev) (fun ω ↦ γ * Z ω) ω₀ =
        γ * finCondExp q (π t_prev) Z ω₀ := by
      simp only [finCondExp, Finset.mul_sum]; exact Finset.sum_congr rfl fun ω' _ ↦ by ring
    rw [finCondMeanCVaR_apply, finCondMeanCVaR_apply, hexp_mul, finCondCVaR, finCondCVaR,
      finCVaR_const_mul hp hβ Z hγ]
    ring

end FinitePartitionMeanCVaR

/-! ### Expected Conditional Risk Measures: summation form and nested tower form -/

section ECRMForms

variable {T : ℕ} {Ξ : Type*} [m₀ : MeasurableSpace Ξ]

/-- Scalar **Expected Conditional Risk Measure (ECRM)** in summation-of-expectations form:
$$\mathbb{F}(g_1, \ldots, g_T) = \mathbb{E}[g_1] + \sum_{t=2}^{T} \mathbb{E}[\rho_t(g_t)].$$ -/
noncomputable def ecrmScalar (hT : 0 < T) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (g : Fin T → Ξ → ℝ) : ℝ :=
  (∫ ξ, g ⟨0, hT⟩ ξ ∂P) +
    ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val), ∫ ξ, ρ t (g t) ξ ∂P

/-- Unfolding formula for `ecrmScalar`. -/
lemma ecrmScalar_def (hT : 0 < T) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (g : Fin T → Ξ → ℝ) :
    ecrmScalar hT P ρ g = (∫ ξ, g ⟨0, hT⟩ ξ ∂P) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 0 < t.val), ∫ ξ, ρ t (g t) ξ ∂P := rfl

/-- Under $\mathcal{F}_1 = \bot$ on a probability space, the deterministic stage-1 cost $g_1(\xi)$
and stage-2 conditional risk $\rho_2(g_2)(\xi)$ satisfy
$g_1(\xi) + \rho_2(g_2)(\xi) = \int g_1\,dP + \int \rho_2(g_2)\,dP$ at every scenario $\xi \in \Xi$.
-/
theorem first_two_stages_eq_integral {hT2 : 1 < T} (P : Measure Ξ) [IsProbabilityMeasure P]
    {ℱ : Fin T → MeasurableSpace Ξ} (hbot : ℱ ⟨0, Nat.zero_lt_of_lt hT2⟩ = ⊥)
    {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)} {g : Fin T → Ξ → ℝ}
    (hg0 : Measurable[ℱ ⟨0, Nat.zero_lt_of_lt hT2⟩] (g ⟨0, Nat.zero_lt_of_lt hT2⟩))
    (hρ1 : Measurable[ℱ ⟨0, Nat.zero_lt_of_lt hT2⟩] (ρ ⟨1, hT2⟩ (g ⟨1, hT2⟩))) (ξ : Ξ) :
    g ⟨0, Nat.zero_lt_of_lt hT2⟩ ξ + ρ ⟨1, hT2⟩ (g ⟨1, hT2⟩) ξ =
      (∫ ξ', g ⟨0, Nat.zero_lt_of_lt hT2⟩ ξ' ∂P) + ∫ ξ', ρ ⟨1, hT2⟩ (g ⟨1, hT2⟩) ξ' ∂P := by
  have hg0' : Measurable[⊥] (g ⟨0, Nat.zero_lt_of_lt hT2⟩) := hbot ▸ hg0
  have hρ1' : Measurable[⊥] (ρ ⟨1, hT2⟩ (g ⟨1, hT2⟩)) := hbot ▸ hρ1
  rw [eq_integral_of_measurable_bot P hg0' ξ, eq_integral_of_measurable_bot P hρ1' ξ]

/-- Tail recursion for the nested conditional-expectation representation: for $1 \le k$,
`ecrmNestedTail ℱ P ρ k g` represents
$\rho_{k+1}(g_{k+1}) + \mathbb{E}[\rho_{k+2}(g_{k+2}) + \cdots \mid \mathcal{F}_k]$. -/
noncomputable def ecrmNestedTail (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (k : ℕ) (g : Fin T → Ξ → ℝ) : Ξ → ℝ :=
  if hk : k + 1 < T then
    fun ξ ↦ ρ ⟨k + 1, hk⟩ (g ⟨k + 1, hk⟩) ξ +
      P[ecrmNestedTail ℱ P ρ (k + 1) g | ℱ ⟨k, Nat.lt_of_succ_lt hk⟩] ξ
  else 0
termination_by T - k

/-- Scalar nested conditional-expectation form of the ECRM:
$\int g_1\,dP + \int \rho_2(g_2)\,dP + \int \mathbb{E}[\rho_3(g_3) + \mathbb{E}[\cdots \mid
\mathcal{F}_2] \mid \mathcal{F}_1]\,dP$. -/
noncomputable def ecrmNestedScalar (hT : 0 < T) (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (g : Fin T → Ξ → ℝ) : ℝ :=
  (∫ ξ, g ⟨0, hT⟩ ξ ∂P) +
    if h1 : 1 < T then
      (∫ ξ, ρ ⟨1, h1⟩ (g ⟨1, h1⟩) ξ ∂P) + ∫ ξ, P[ecrmNestedTail ℱ P ρ 1 g | ℱ ⟨0, hT⟩] ξ ∂P
    else 0

/-- Unfolding formula for `ecrmNestedScalar`. -/
lemma ecrmNestedScalar_def (hT : 0 < T) (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (g : Fin T → Ξ → ℝ) :
    ecrmNestedScalar hT ℱ P ρ g = (∫ ξ, g ⟨0, hT⟩ ξ ∂P) +
      if h1 : 1 < T then
        (∫ ξ, ρ ⟨1, h1⟩ (g ⟨1, h1⟩) ξ ∂P) + ∫ ξ, P[ecrmNestedTail ℱ P ρ 1 g | ℱ ⟨0, hT⟩] ξ ∂P
      else 0 := rfl

/-- Conditional-expectation tower identity for `ecrmNestedTail`: conditioning
`ecrmNestedTail ℱ P ρ (T - n) g` on $\mathcal{F}_s$ for $s \le T - n$ recovers the sum of
conditional expectations of $\rho_t(g_t)$ for $t > T - n$. -/
theorem condExp_ecrmNestedTail_eq_condExp_sum {P : Measure Ξ} [IsFiniteMeasure P] {hT : 0 < T}
    {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ)
    {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)} {g : Fin T → Ξ → ℝ}
    (hρ_int : ∀ (t : Fin T), 0 < t.val → Integrable (ρ t (g t)) P) :
    ∀ n : ℕ, n ≤ T → ∀ (s : Fin T), s.val ≤ T - n →
      P[ecrmNestedTail ℱ P ρ (T - n) g | ℱ s] =ᵐ[P]
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ T - n < t.val), P[ρ t (g t) | ℱ s]
  | 0, _, s, _ => by
      rw [Nat.sub_zero, ecrmNestedTail, dite_eq_right (by omega : ¬ T + 1 < T), condExp_zero]
      have hemp : (Finset.univ.filter fun t : Fin T ↦ T < t.val) = ∅ := by
        ext t; simp [Nat.not_lt.mpr t.isLt.le]
      rw [hemp, Finset.sum_empty]
  | n + 1, hnT, s, hs => by
      by_cases hlt : T - (n + 1) + 1 < T
      · have hsub_eq : T - (n + 1) + 1 = T - n := by omega
        rw [ecrmNestedTail, dite_eq_left hlt]
        let t₀ : Fin T := ⟨T - (n + 1) + 1, hlt⟩
        let u : Fin T := ⟨T - (n + 1), Nat.lt_of_succ_lt hlt⟩
        have hsu : s ≤ u := hs
        have hadd := condExp_add (hρ_int t₀ (by simp [t₀])) (integrable_condExp (μ := P)
          (m := ℱ u) (f := ecrmNestedTail ℱ P ρ (T - (n + 1) + 1) g)) (ℱ s)
        have htower : P[P[ecrmNestedTail ℱ P ρ (T - (n + 1) + 1) g | ℱ u] | ℱ s] =ᵐ[P]
            P[ecrmNestedTail ℱ P ρ (T - n) g | ℱ s] := by
          rw [hsub_eq]; exact condExp_condExp_of_le (hℱ.monotone hsu) (hℱ.le_ambient u)
        have hih := condExp_ecrmNestedTail_eq_condExp_sum hℱ hρ_int n (by omega) s
          (le_trans hs (Nat.sub_le_sub_left (Nat.le_succ n) T))
        have hfilt : (Finset.univ.filter fun t : Fin T ↦ T - (n + 1) < t.val) =
            insert t₀ (Finset.univ.filter fun t : Fin T ↦ T - n < t.val) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, t₀]; omega
        have hnotMem : t₀ ∉ Finset.univ.filter (fun t : Fin T ↦ T - n < t.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, t₀]; omega
        rw [hfilt, Finset.sum_insert hnotMem]
        exact hadd.trans (EventuallyEq.add EventuallyEq.rfl (htower.trans hih))
      · rw [ecrmNestedTail, dite_eq_right hlt, condExp_zero]
        have hemp : (Finset.univ.filter fun t : Fin T ↦ T - (n + 1) < t.val) = ∅ := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; have := t.isLt; omega
        rw [hemp, Finset.sum_empty]

private lemma integrable_and_integral_sum_condExp {P : Measure Ξ}
    (m : MeasurableSpace Ξ) (f : Fin T → Ξ → ℝ) (S : Finset (Fin T)) :
    Integrable (∑ t ∈ S, P[f t | m]) P ∧
      ∫ ξ, (∑ t ∈ S, P[f t | m]) ξ ∂P = ∑ t ∈ S, ∫ ξ, P[f t | m] ξ ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [integrable_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨integrable_condExp.add ih.1, ?_⟩
    change ∫ ξ, (P[f a | m] ξ + (∑ t ∈ s, P[f t | m]) ξ) ∂P = _
    rw [integral_add integrable_condExp ih.1, ih.2]

/-- **Equivalence of summation and nested conditional-expectation forms of ECRM**: by the tower
property of conditional expectation, `ecrmScalar` equals `ecrmNestedScalar` on any filtered
probability space. -/
theorem ecrmScalar_eq_ecrmNestedScalar {P : Measure Ξ} [IsProbabilityMeasure P] {hT : 0 < T}
    {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ)
    {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)} {g : Fin T → Ξ → ℝ}
    (hρ_int : ∀ (t : Fin T), 0 < t.val → Integrable (ρ t (g t)) P) :
    ecrmScalar hT P ρ g = ecrmNestedScalar hT ℱ P ρ g := by
  rw [ecrmScalar_def, ecrmNestedScalar_def]; congr 1
  by_cases h1 : 1 < T
  · rw [dite_eq_left h1]
    have htower := condExp_ecrmNestedTail_eq_condExp_sum hℱ hρ_int (T - 1) (Nat.sub_le T 1)
      ⟨0, hT⟩ (by simp)
    rw [show T - (T - 1) = 1 by omega] at htower
    have hint_eq : ∫ ξ, P[ecrmNestedTail ℱ P ρ 1 g | ℱ ⟨0, hT⟩] ξ ∂P =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ 1 < t.val), ∫ ξ, ρ t (g t) ξ ∂P := by
      rw [integral_congr_ae htower,
        (integrable_and_integral_sum_condExp (ℱ ⟨0, hT⟩) (fun t ↦ ρ t (g t)) _).2]
      exact Finset.sum_congr rfl fun t _ ↦ integral_condExp (hℱ.le_ambient ⟨0, hT⟩)
    rw [hint_eq]
    let t₁ : Fin T := ⟨1, h1⟩
    have hfilt : (Finset.univ.filter fun t : Fin T ↦ 0 < t.val) =
        insert t₁ (Finset.univ.filter fun t : Fin T ↦ 1 < t.val) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, t₁]; omega
    rw [hfilt, Finset.sum_insert (by simp [t₁])]
  · rw [dite_eq_right h1]
    have hemp : (Finset.univ.filter fun t : Fin T ↦ 0 < t.val) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; have := t.isLt; omega
    simp [hemp]

end ECRMForms

/-! ### Multi-period risk measures, dynamic risk measures, and time consistency -/

section TimeConsistency

variable {T : ℕ} {Ξ : Type*} [m₀ : MeasurableSpace Ξ]

/-- **Multi-period conditional risk measure**: a mapping $\rho_{t,T} : \mathcal{Z}_{t,T} \to
\mathcal{Z}_t$ depending only on tail stages $s \ge t$ and monotone with respect to stagewise
$P$-almost-everywhere dominance. -/
def IsMultiPeriodCondRiskMeasure (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (t : Fin T) (ρ_t : (Fin T → Ξ → ℝ) → (Ξ → ℝ)) : Prop :=
  (∀ Z, IsTailAdaptedProcess ℱ P t Z → IsStageRV ℱ P t (ρ_t Z)) ∧
    (∀ Z W, (∀ s : Fin T, t ≤ s → Z s = W s) → ρ_t Z = ρ_t W) ∧
    (∀ Z W, IsTailAdaptedProcess ℱ P t Z → IsTailAdaptedProcess ℱ P t W →
      (∀ s : Fin T, t ≤ s → Z s ≤ᵐ[P] W s) → ρ_t Z ≤ᵐ[P] ρ_t W)

/-- Unfolding formula for `IsMultiPeriodCondRiskMeasure`. -/
lemma isMultiPeriodCondRiskMeasure_def (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (t : Fin T) (ρ_t : (Fin T → Ξ → ℝ) → (Ξ → ℝ)) :
    IsMultiPeriodCondRiskMeasure ℱ P t ρ_t =
      ((∀ Z, IsTailAdaptedProcess ℱ P t Z → IsStageRV ℱ P t (ρ_t Z)) ∧
        (∀ Z W, (∀ s : Fin T, t ≤ s → Z s = W s) → ρ_t Z = ρ_t W) ∧
        (∀ Z W, IsTailAdaptedProcess ℱ P t Z → IsTailAdaptedProcess ℱ P t W →
          (∀ s : Fin T, t ≤ s → Z s ≤ᵐ[P] W s) → ρ_t Z ≤ᵐ[P] ρ_t W)) := rfl

/-- Characterization of `IsMultiPeriodCondRiskMeasure`. -/
@[simp, grind =]
lemma isMultiPeriodCondRiskMeasure_iff {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {t : Fin T} {ρ_t : (Fin T → Ξ → ℝ) → (Ξ → ℝ)} :
    IsMultiPeriodCondRiskMeasure ℱ P t ρ_t ↔
      (∀ Z, IsTailAdaptedProcess ℱ P t Z → IsStageRV ℱ P t (ρ_t Z)) ∧
        (∀ Z W, (∀ s : Fin T, t ≤ s → Z s = W s) → ρ_t Z = ρ_t W) ∧
        (∀ Z W, IsTailAdaptedProcess ℱ P t Z → IsTailAdaptedProcess ℱ P t W →
          (∀ s : Fin T, t ≤ s → Z s ≤ᵐ[P] W s) → ρ_t Z ≤ᵐ[P] ρ_t W) := Iff.rfl

/-- **Dynamic risk measure**: a family $\{\rho_{t,T}\}_{t=1}^T$ where each $\rho_{t,T}$ is a
multi-period conditional risk measure from $\mathcal{Z}_{t,T}$ into $\mathcal{Z}_t$. -/
def IsDynamicRiskMeasure (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ_dyn : Fin T → (Fin T → Ξ → ℝ) → (Ξ → ℝ)) : Prop :=
  ∀ t : Fin T, IsMultiPeriodCondRiskMeasure ℱ P t (ρ_dyn t)

/-- Unfolding formula for `IsDynamicRiskMeasure`. -/
lemma isDynamicRiskMeasure_def (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ_dyn : Fin T → (Fin T → Ξ → ℝ) → (Ξ → ℝ)) :
    IsDynamicRiskMeasure ℱ P ρ_dyn = ∀ t : Fin T, IsMultiPeriodCondRiskMeasure ℱ P t (ρ_dyn t) :=
  rfl

/-- Characterization of `IsDynamicRiskMeasure`. -/
@[simp, grind =]
lemma isDynamicRiskMeasure_iff {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {ρ_dyn : Fin T → (Fin T → Ξ → ℝ) → (Ξ → ℝ)} :
    IsDynamicRiskMeasure ℱ P ρ_dyn ↔ ∀ t : Fin T, IsMultiPeriodCondRiskMeasure ℱ P t (ρ_dyn t) :=
  Iff.rfl

/-- **Time-consistent dynamic risk measure** (following Ruszczyński 2010): a dynamic risk measure
$\{\rho_{t,T}\}_{t=1}^T$ such that for all periods $1 \le l < k \le T$ and tail-adapted sequences
$Z, W \in \mathcal{Z}_{l,T}$, if $Z_i = W_i$ a.e. for all $l \le i < k$ and
$\rho_{k,T}(Z) \le \rho_{k,T}(W)$ a.e., then $\rho_{l,T}(Z) \le \rho_{l,T}(W)$ a.e. -/
def IsTimeConsistent (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ_dyn : Fin T → (Fin T → Ξ → ℝ) → (Ξ → ℝ)) : Prop :=
  IsDynamicRiskMeasure ℱ P ρ_dyn ∧
    ∀ (l k : Fin T), l < k → ∀ (Z W : Fin T → Ξ → ℝ),
      IsTailAdaptedProcess ℱ P l Z → IsTailAdaptedProcess ℱ P l W →
      (∀ i : Fin T, l ≤ i → i < k → Z i =ᵐ[P] W i) →
      ρ_dyn k Z ≤ᵐ[P] ρ_dyn k W → ρ_dyn l Z ≤ᵐ[P] ρ_dyn l W

/-- Unfolding formula for `IsTimeConsistent`. -/
lemma isTimeConsistent_def (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ_dyn : Fin T → (Fin T → Ξ → ℝ) → (Ξ → ℝ)) :
    IsTimeConsistent ℱ P ρ_dyn =
      (IsDynamicRiskMeasure ℱ P ρ_dyn ∧
        ∀ (l k : Fin T), l < k → ∀ (Z W : Fin T → Ξ → ℝ),
          IsTailAdaptedProcess ℱ P l Z → IsTailAdaptedProcess ℱ P l W →
          (∀ i : Fin T, l ≤ i → i < k → Z i =ᵐ[P] W i) →
          ρ_dyn k Z ≤ᵐ[P] ρ_dyn k W → ρ_dyn l Z ≤ᵐ[P] ρ_dyn l W) := rfl

/-- Characterization of `IsTimeConsistent`. -/
@[simp, grind =]
lemma isTimeConsistent_iff {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {ρ_dyn : Fin T → (Fin T → Ξ → ℝ) → (Ξ → ℝ)} :
    IsTimeConsistent ℱ P ρ_dyn ↔
      IsDynamicRiskMeasure ℱ P ρ_dyn ∧
        ∀ (l k : Fin T), l < k → ∀ (Z W : Fin T → Ξ → ℝ),
          IsTailAdaptedProcess ℱ P l Z → IsTailAdaptedProcess ℱ P l W →
          (∀ i : Fin T, l ≤ i → i < k → Z i =ᵐ[P] W i) →
          ρ_dyn k Z ≤ᵐ[P] ρ_dyn k W → ρ_dyn l Z ≤ᵐ[P] ρ_dyn l W := Iff.rfl

/-- One-step ECRM operator linking stage $s + 1$ back to stage $s$:
at $s = 0$ it applies $\rho_2 : \mathcal{Z}_2 \to \mathcal{Z}_1$, while for $s \ge 1$ it applies
$\tilde{\rho}_{s+2}(X) := \mathbb{E}[\rho_{s+2}(X) \mid \mathcal{F}_s]$, mapping
$\mathcal{Z}_{s+2} \to \mathcal{Z}_s \subseteq \mathcal{Z}_{s+1}$. -/
noncomputable def ecrmStepOp (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (s : ℕ) (hs : s + 1 < T) (X : Ξ → ℝ) : Ξ → ℝ :=
  if hs0 : s = 0 then ρ ⟨1, by omega⟩ X else P[ρ ⟨s + 1, hs⟩ X | ℱ ⟨s - 1, by omega⟩]

/-- Unfolding formula for `ecrmStepOp`. -/
lemma ecrmStepOp_def (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (s : ℕ) (hs : s + 1 < T) (X : Ξ → ℝ) :
    ecrmStepOp ℱ P ρ s hs X =
      if hs0 : s = 0 then ρ ⟨1, by omega⟩ X else P[ρ ⟨s + 1, hs⟩ X | ℱ ⟨s - 1, by omega⟩] := rfl

/-- Multi-step backward ECRM fold applying $n$ stage transitions starting from stage $s$ onto a
stage-$(s + n)$ random variable $V$. -/
noncomputable def ecrmFold (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (g : Fin T → Ξ → ℝ) :
    (n : ℕ) → (s : ℕ) → (s + n < T) → (Ξ → ℝ) → (Ξ → ℝ)
  | 0, _, _, V => V
  | n + 1, s, hsn, V =>
    have hs1 : s + 1 < T := by omega
    fun ξ ↦ g ⟨s, by omega⟩ ξ +
      ecrmStepOp ℱ P ρ s hs1 (ecrmFold ℱ P ρ g n (s + 1) (by omega) V) ξ

private lemma ecrmFold_congr_n (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (g : Fin T → Ξ → ℝ) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (s : ℕ) (h₁ : s + n₁ < T) (h₂ : s + n₂ < T) (V : Ξ → ℝ) :
    ecrmFold ℱ P ρ g n₁ s h₁ V = ecrmFold ℱ P ρ g n₂ s h₂ V := by subst hn; rfl

private lemma ecrmFold_congr_s (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (g : Fin T → Ξ → ℝ) (n : ℕ) {s₁ s₂ : ℕ} (hs : s₁ = s₂)
    (h₁ : s₁ + n < T) (h₂ : s₂ + n < T) (V : Ξ → ℝ) :
    ecrmFold ℱ P ρ g n s₁ h₁ V = ecrmFold ℱ P ρ g n s₂ h₂ V := by subst hs; rfl

/-- Semigroup composition identity for `ecrmFold`: folding $m + n$ backward transitions from stage
$s$ equals folding $n$ transitions from stage $s + m$ followed by $m$ transitions from stage $s$.
-/
theorem ecrmFold_add (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (g : Fin T → Ξ → ℝ) :
    ∀ (m n s : ℕ) (hmn : s + (m + n) < T) (V : Ξ → ℝ),
      ecrmFold ℱ P ρ g (m + n) s hmn V =
        ecrmFold ℱ P ρ g m s (by omega) (ecrmFold ℱ P ρ g n (s + m) (by omega) V)
  | 0, n, s, hmn, V => by
      rw [ecrmFold_congr_n ℱ P ρ g (Nat.zero_add n) s hmn (by omega),
        ecrmFold_congr_s ℱ P ρ g n (Nat.add_zero s) (by omega) (by omega)]
      rfl
  | m + 1, n, s, hmn, V => by
      rw [ecrmFold_congr_n ℱ P ρ g (Nat.succ_add m n) s hmn (by omega)]
      simp only [ecrmFold]
      rw [ecrmFold_add ℱ P ρ g m n (s + 1) (by omega) V,
        ecrmFold_congr_s ℱ P ρ g n (show s + 1 + m = s + (m + 1) by omega) (by omega) (by omega)]

/-- **Dynamic Expected Conditional Risk Measure** $\{\mathbb{F}_{t,T}\}_{t=1}^T$:
at $t = 0$ ($t = 1$ in 1-indexed notation),
$\mathbb{F}_{1,T}(g) = g_1 + \rho_2(g_2 + \tilde{\rho}_3(g_3 + \cdots + \tilde{\rho}_T(g_T)))$,
while for $t \ge 1$ ($2 \le t \le T$),
$\mathbb{F}_{t,T}(g) = g_t + \tilde{\rho}_{t+1}(g_{t+1} + \cdots + \tilde{\rho}_T(g_T))$. -/
noncomputable def ecrmDynamic (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (t : Fin T) (g : Fin T → Ξ → ℝ) : Ξ → ℝ :=
  ecrmFold ℱ P ρ g (T - 1 - t.val) t.val (by have := t.isLt; omega)
    (g ⟨T - 1, Nat.sub_lt t.pos Nat.one_pos⟩)

/-- Unfolding formula for `ecrmDynamic`. -/
lemma ecrmDynamic_def (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (t : Fin T) (g : Fin T → Ξ → ℝ) :
    ecrmDynamic ℱ P ρ t g =
      ecrmFold ℱ P ρ g (T - 1 - t.val) t.val (by have := t.isLt; omega)
        (g ⟨T - 1, Nat.sub_lt t.pos Nat.one_pos⟩) := rfl

/-- Unfolding formula for `ecrmDynamic` at the terminal period $T - 1$. -/
lemma ecrmDynamic_last {hT : 0 < T} (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) (g : Fin T → Ξ → ℝ) :
    ecrmDynamic ℱ P ρ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ g =
      g ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ := by
  rw [ecrmDynamic_def, ecrmFold_congr_n ℱ P ρ g (Nat.sub_self (T - 1)) (T - 1) _
    (by omega)]
  rfl

/-- **Recursive composition formula** for `ecrmDynamic`: for all periods $l < k$,
$\mathbb{F}_{l,T}(g) = g_l + \tilde{\rho}_{l+1}(g_{l+1} + \cdots +
\tilde{\rho}_k(\mathbb{F}_{k,T}(g)))$. -/
theorem ecrmDynamic_rec_of_lt (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) {l k : Fin T} (hlk : l < k) (g : Fin T → Ξ → ℝ) :
    ecrmDynamic ℱ P ρ l g =
      ecrmFold ℱ P ρ g (k.val - l.val) l.val (by have := k.isLt; omega)
        (ecrmDynamic ℱ P ρ k g) := by
  have hsplit : T - 1 - l.val = (k.val - l.val) + (T - 1 - k.val) := by
    have := k.isLt; have : l.val < k.val := hlk; omega
  have hadd_lk : l.val + (k.val - l.val) = k.val := Nat.add_sub_of_le hlk.le
  rw [ecrmDynamic_def, ecrmFold_congr_n ℱ P ρ g hsplit l.val _ (by have := k.isLt; omega),
    ecrmFold_add, ecrmFold_congr_s ℱ P ρ g (T - 1 - k.val) hadd_lk _ (by have := k.isLt; omega)]
  rfl

/-- One-step unfolding formula for `ecrmDynamic` when $t.\mathrm{val} + 1 < T$. -/
lemma ecrmDynamic_step (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) {t : Fin T} (ht : t.val + 1 < T) (g : Fin T → Ξ → ℝ) :
    ecrmDynamic ℱ P ρ t g =
      fun ξ ↦ g t ξ + ecrmStepOp ℱ P ρ t.val ht (ecrmDynamic ℱ P ρ ⟨t.val + 1, ht⟩ g) ξ := by
  let k : Fin T := ⟨t.val + 1, ht⟩
  have htk : t < k := Nat.lt_succ_self t.val
  rw [ecrmDynamic_rec_of_lt ℱ P ρ htk g,
    ecrmFold_congr_n ℱ P ρ g (show k.val - t.val = 0 + 1 by simp [k]) t.val _ (by omega)]
  rfl

private lemma ecrmStepOp_stageRV_prev {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)} {s : ℕ} (hs_pos : 0 < s) (hs : s + 1 < T) (X : Ξ → ℝ) :
    IsStageRV ℱ P ⟨s - 1, by omega⟩ (ecrmStepOp ℱ P ρ s hs X) := by
  rw [ecrmStepOp_def, dite_eq_right (Nat.ne_of_gt hs_pos)]
  exact isStageRV_condExp ℱ P ⟨s - 1, by omega⟩ _

private lemma ecrmStepOp_stageRV {ℱ : Fin T → MeasurableSpace Ξ} (hmono : Monotone ℱ)
    {P : Measure Ξ} {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : ∀ (t : Fin T) (ht : 0 < t.val),
      IsCoherentCondRiskMeasure ℱ P (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t))
    {s : ℕ} (hs : s + 1 < T) {X : Ξ → ℝ} (hX : IsStageRV ℱ P ⟨s + 1, hs⟩ X) :
    IsStageRV ℱ P ⟨s, Nat.lt_of_succ_lt hs⟩ (ecrmStepOp ℱ P ρ s hs X) := by
  by_cases hs0 : s = 0
  · subst hs0; rw [ecrmStepOp_def, dite_eq_left rfl]
    simpa using (hρ ⟨1, hs⟩ Nat.one_pos).map_stageRV hX
  · exact (ecrmStepOp_stageRV_prev (Nat.pos_of_ne_zero hs0) hs X).mono hmono
      (show (⟨s - 1, by omega⟩ : Fin T) ≤ ⟨s, Nat.lt_of_succ_lt hs⟩ by change s - 1 ≤ s; omega)

private lemma ecrmStepOp_mono_ae {ℱ : Fin T → MeasurableSpace Ξ} {P : Measure Ξ}
    {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : ∀ (t : Fin T) (ht : 0 < t.val),
      IsCoherentCondRiskMeasure ℱ P (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t))
    {s : ℕ} (hs : s + 1 < T) {X Y : Ξ → ℝ}
    (hX : IsStageRV ℱ P ⟨s + 1, hs⟩ X) (hY : IsStageRV ℱ P ⟨s + 1, hs⟩ Y) (hle : X ≤ᵐ[P] Y) :
    ecrmStepOp ℱ P ρ s hs X ≤ᵐ[P] ecrmStepOp ℱ P ρ s hs Y := by
  rw [ecrmStepOp_def, ecrmStepOp_def]
  have hcoh := hρ ⟨s + 1, hs⟩ (Nat.succ_pos s)
  have hρ_le : ρ ⟨s + 1, hs⟩ X ≤ᵐ[P] ρ ⟨s + 1, hs⟩ Y := hcoh.mono_ae hY hX hle
  by_cases hs0 : s = 0
  · subst hs0
    rw [dite_eq_left rfl, dite_eq_left rfl]
    exact hρ_le
  · rw [dite_eq_right hs0, dite_eq_right hs0]
    exact condExp_mono (hcoh.map_stageRV hX).2 (hcoh.map_stageRV hY).2 hρ_le

private lemma ecrmFold_congr_process (ℱ : Fin T → MeasurableSpace Ξ) (P : Measure Ξ)
    (ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)) {Z W : Fin T → Ξ → ℝ} :
    ∀ (m s : ℕ) (hsm : s + m < T) {VZ VW : Ξ → ℝ},
      (∀ i : Fin T, s ≤ i.val → i.val < s + m → Z i = W i) → VZ = VW →
      ecrmFold ℱ P ρ Z m s hsm VZ = ecrmFold ℱ P ρ W m s hsm VW
  | 0, _, _, _, _, _, hV => hV
  | m + 1, s, hsm, VZ, VW, hZW, hV => by
      simp only [ecrmFold]
      have hs_lt : s < T := Nat.lt_of_le_of_lt (Nat.le_add_right s (m + 1)) hsm
      rw [hZW ⟨s, hs_lt⟩ le_rfl (Nat.lt_add_of_pos_right (Nat.succ_pos m)),
        ecrmFold_congr_process ℱ P ρ m (s + 1) (by omega)
          (fun i hi1 hi2 ↦ hZW i (Nat.le_of_succ_le hi1) (by omega)) hV]

private lemma ecrmFold_stageRV_and_mono {ℱ : Fin T → MeasurableSpace Ξ} (hmono : Monotone ℱ)
    {P : Measure Ξ} {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : ∀ (t : Fin T) (ht : 0 < t.val),
      IsCoherentCondRiskMeasure ℱ P (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t)) :
    ∀ (m s : ℕ) (hsm : s + m < T) {Z W : Fin T → Ξ → ℝ} {VZ VW : Ξ → ℝ},
      (∀ i : Fin T, s ≤ i.val → i.val < s + m → IsStageRV ℱ P i (Z i) ∧ IsStageRV ℱ P i (W i)) →
      IsStageRV ℱ P ⟨s + m, hsm⟩ VZ → IsStageRV ℱ P ⟨s + m, hsm⟩ VW →
      (∀ i : Fin T, s ≤ i.val → i.val < s + m → Z i ≤ᵐ[P] W i) → VZ ≤ᵐ[P] VW →
      IsStageRV ℱ P ⟨s, by omega⟩ (ecrmFold ℱ P ρ Z m s hsm VZ) ∧
        IsStageRV ℱ P ⟨s, by omega⟩ (ecrmFold ℱ P ρ W m s hsm VW) ∧
        ecrmFold ℱ P ρ Z m s hsm VZ ≤ᵐ[P] ecrmFold ℱ P ρ W m s hsm VW
  | 0, s, hsm, _, _, VZ, VW, _, hVZ, hVW, _, hVle => ⟨hVZ, hVW, hVle⟩
  | m + 1, s, hsm, Z, W, VZ, VW, hZW_rv, hVZ, hVW, hZW_le, hVle => by
      have hs1 : s + 1 < T := by omega
      have hs0 : s < T := Nat.lt_of_succ_lt hs1
      have hs_lt : s < s + (m + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos m)
      have hadd : (s + 1) + m = s + (m + 1) := by omega
      have hVZ' : IsStageRV ℱ P ⟨(s + 1) + m, by omega⟩ VZ := by
        convert hVZ using 1; ext; exact hadd
      have hVW' : IsStageRV ℱ P ⟨(s + 1) + m, by omega⟩ VW := by
        convert hVW using 1; ext; exact hadd
      obtain ⟨hrecZ, hrecW, hrecle⟩ := ecrmFold_stageRV_and_mono hmono hρ m (s + 1) (by omega)
        (fun i hi1 hi2 ↦ hZW_rv i (Nat.le_of_succ_le hi1) (by omega)) hVZ' hVW'
        (fun i hi1 hi2 ↦ hZW_le i (Nat.le_of_succ_le hi1) (by omega)) hVle
      simp only [ecrmFold]
      obtain ⟨hZs, hWs⟩ := hZW_rv ⟨s, hs0⟩ le_rfl hs_lt
      refine ⟨hZs.add (ecrmStepOp_stageRV hmono hρ hs1 hrecZ),
        hWs.add (ecrmStepOp_stageRV hmono hρ hs1 hrecW), ?_⟩
      filter_upwards [hZW_le ⟨s, hs0⟩ le_rfl hs_lt,
        ecrmStepOp_mono_ae hρ hs1 hrecZ hrecW hrecle] with ξ h1 h2 using add_le_add h1 h2

/-- **The dynamic ECRM family is a dynamic risk measure** (`IsDynamicRiskMeasure`) whenever the
filtration is monotone and each one-step conditional risk measure $\rho_t$ ($t \ge 2$) is coherent.
-/
theorem isDynamicRiskMeasure_ecrmDynamic {ℱ : Fin T → MeasurableSpace Ξ} (hmono : Monotone ℱ)
    {P : Measure Ξ} {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : ∀ (t : Fin T) (ht : 0 < t.val),
      IsCoherentCondRiskMeasure ℱ P (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t)) :
    IsDynamicRiskMeasure ℱ P (ecrmDynamic ℱ P ρ) := by
  intro t
  let last : Fin T := ⟨T - 1, Nat.sub_lt t.pos Nat.one_pos⟩
  have hlast_eq : t.val + (T - 1 - t.val) = last.val := by
    change t.val + (T - 1 - t.val) = T - 1; have := t.isLt; omega
  have ht_last : t ≤ last := by change t.val ≤ T - 1; have := t.isLt; omega
  refine ⟨fun Z hZ ↦ ?_, fun Z W hZW ↦ ?_, fun Z W hZ hW hle ↦ ?_⟩
  · have hV : IsStageRV ℱ P ⟨t.val + (T - 1 - t.val), by have := t.isLt; omega⟩ (Z last) := by
      convert hZ last ht_last using 1; ext; exact hlast_eq
    exact (ecrmFold_stageRV_and_mono hmono hρ (T - 1 - t.val) t.val (by have := t.isLt; omega)
      (fun i hi _ ↦ ⟨hZ i hi, hZ i hi⟩) hV hV (fun _ _ _ ↦ EventuallyLE.rfl) EventuallyLE.rfl).1
  · exact ecrmFold_congr_process ℱ P ρ (T - 1 - t.val) t.val (by have := t.isLt; omega)
      (fun i hi _ ↦ hZW i hi) (hZW last ht_last)
  · have hVZ : IsStageRV ℱ P ⟨t.val + (T - 1 - t.val), by have := t.isLt; omega⟩ (Z last) := by
      convert hZ last ht_last using 1; ext; exact hlast_eq
    have hVW : IsStageRV ℱ P ⟨t.val + (T - 1 - t.val), by have := t.isLt; omega⟩ (W last) := by
      convert hW last ht_last using 1; ext; exact hlast_eq
    exact (ecrmFold_stageRV_and_mono hmono hρ (T - 1 - t.val) t.val (by have := t.isLt; omega)
      (fun i hi _ ↦ ⟨hZ i hi, hW i hi⟩) hVZ hVW (fun i hi _ ↦ hle i hi) (hle last ht_last)).2.2

/-- **Time consistency of Expected Conditional Risk Measures**: if `ℱ` is a stage filtration and
each one-step conditional risk measure $\rho_t$ ($t \ge 2$) is coherent, then
`ecrmDynamic ℱ P ρ` is a time-consistent dynamic risk measure (`IsTimeConsistent`). -/
theorem isTimeConsistent_ecrmDynamic {hT : 0 < T}
    {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ)
    {P : Measure Ξ} {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : ∀ (t : Fin T) (ht : 0 < t.val),
      IsCoherentCondRiskMeasure ℱ P (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t)) :
    IsTimeConsistent ℱ P (ecrmDynamic ℱ P ρ) := by
  have hdyn := isDynamicRiskMeasure_ecrmDynamic hℱ.monotone hρ
  refine ⟨hdyn, fun l k hlk Z W hZ hW heq hkle ↦ ?_⟩
  rw [ecrmDynamic_rec_of_lt ℱ P ρ hlk Z, ecrmDynamic_rec_of_lt ℱ P ρ hlk W]
  have hlk_add : l.val + (k.val - l.val) = k.val := Nat.add_sub_of_le hlk.le
  have hkZ : IsStageRV ℱ P ⟨l.val + (k.val - l.val), by have := k.isLt; omega⟩
      (ecrmDynamic ℱ P ρ k Z) := by
    convert (hdyn k).1 Z (hZ.mono_start hlk.le) using 1; ext; exact hlk_add
  have hkW : IsStageRV ℱ P ⟨l.val + (k.val - l.val), by have := k.isLt; omega⟩
      (ecrmDynamic ℱ P ρ k W) := by
    convert (hdyn k).1 W (hW.mono_start hlk.le) using 1; ext; exact hlk_add
  exact (ecrmFold_stageRV_and_mono hℱ.monotone hρ (k.val - l.val) l.val (by have := k.isLt; omega)
    (fun i hli _ ↦ ⟨hZ i hli, hW i hli⟩) hkZ hkW
    (fun i hli hik ↦ (heq i hli (by change i.val < k.val; omega)).le) hkle).2.2

private lemma integral_rho_ecrmDynamic_eq_sum {P : Measure Ξ} [IsProbabilityMeasure P]
    {hT : 0 < T} {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ)
    {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : ∀ (t : Fin T) (ht : 0 < t.val),
      IsCoherentCondRiskMeasure ℱ P (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t))
    {g : Fin T → Ξ → ℝ} (hg : IsAdaptedProcess ℱ P g) :
    ∀ (n s : ℕ) (_hs_pos : 0 < s) (hs : s < T), T - 1 - s = n →
      ∫ ξ, ρ ⟨s, hs⟩ (ecrmDynamic ℱ P ρ ⟨s, hs⟩ g) ξ ∂P =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ s ≤ t.val), ∫ ξ, ρ t (g t) ξ ∂P
  | 0, s, _, hs, hdiff => by
      have hs_last : s = T - 1 := by omega
      have ht_eq : (⟨s, hs⟩ : Fin T) = ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ := Fin.ext hs_last
      rw [ht_eq, ecrmDynamic_last (hT := hT)]
      let t₀ : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
      have hfilt : (Finset.univ.filter fun t : Fin T ↦ s ≤ t.val) = {t₀} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, t₀]; have := t.isLt; omega
      rw [hfilt, Finset.sum_singleton]
  | n + 1, s, hs_pos, hs, hdiff => by
      have hs1 : s + 1 < T := by omega
      rw [ecrmDynamic_step ℱ P ρ (t := ⟨s, hs⟩) hs1 g]
      have hcoh := hρ ⟨s, hs⟩ hs_pos
      let W : Ξ → ℝ := ecrmStepOp ℱ P ρ s hs1 (ecrmDynamic ℱ P ρ ⟨s + 1, hs1⟩ g)
      have hW_prev : IsStageRV ℱ P ⟨s - 1, by omega⟩ W := ecrmStepOp_stageRV_prev hs_pos hs1 _
      have htr := hcoh.add_stageRV_ae (hg ⟨s, hs⟩) hW_prev
      have hint_W : ∫ ξ, W ξ ∂P =
          ∫ ξ, ρ ⟨s + 1, hs1⟩ (ecrmDynamic ℱ P ρ ⟨s + 1, hs1⟩ g) ξ ∂P := by
        dsimp only [W]; rw [ecrmStepOp_def, dite_eq_right (Nat.ne_of_gt hs_pos)]
        exact integral_condExp (hℱ.le_ambient ⟨s - 1, by omega⟩)
      have hih := integral_rho_ecrmDynamic_eq_sum hℱ hρ hg n (s + 1) (Nat.succ_pos s) hs1 (by omega)
      rw [integral_congr_ae htr, integral_add (hcoh.map_stageRV (hg ⟨s, hs⟩)).2 hW_prev.2,
        hint_W, hih]
      let t₀ : Fin T := ⟨s, hs⟩
      have hfilt : (Finset.univ.filter fun t : Fin T ↦ s ≤ t.val) =
          insert t₀ (Finset.univ.filter fun t : Fin T ↦ s + 1 ≤ t.val) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, t₀]; omega
      have hnotMem : t₀ ∉ Finset.univ.filter (fun t : Fin T ↦ s + 1 ≤ t.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, t₀]; omega
      rw [hfilt, Finset.sum_insert hnotMem]

/-- **Initial-stage expectation equivalence**: at stage $t = 0$ ($t = 1$ in 1-indexed notation),
the expectation of `ecrmDynamic ℱ P ρ ⟨0, hT⟩ g` equals `ecrmScalar hT P ρ g` by conditional
translation invariance of $\rho_t$ and the tower property. -/
theorem integral_ecrmDynamic_zero {P : Measure Ξ} [IsProbabilityMeasure P] {hT : 0 < T}
    {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ)
    {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : ∀ (t : Fin T) (ht : 0 < t.val),
      IsCoherentCondRiskMeasure ℱ P (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t))
    {g : Fin T → Ξ → ℝ} (hg : IsAdaptedProcess ℱ P g) :
    ∫ ξ, ecrmDynamic ℱ P ρ ⟨0, hT⟩ g ξ ∂P = ecrmScalar hT P ρ g := by
  have hdyn := isDynamicRiskMeasure_ecrmDynamic hℱ.monotone hρ
  by_cases h1 : 1 < T
  · rw [ecrmDynamic_step ℱ P ρ (t := ⟨0, hT⟩) h1 g, ecrmScalar_def]
    have hrec_rv : IsStageRV ℱ P ⟨1, h1⟩ (ecrmDynamic ℱ P ρ ⟨1, h1⟩ g) :=
      (hdyn ⟨1, h1⟩).1 g (hg.isTailAdaptedProcess ⟨1, h1⟩)
    have hstep_rv := ecrmStepOp_stageRV hℱ.monotone hρ (s := 0) h1 hrec_rv
    rw [integral_add (hg ⟨0, hT⟩).2 hstep_rv.2]
    congr 1
    rw [ecrmStepOp_def, dite_eq_left rfl]
    have hsum := integral_rho_ecrmDynamic_eq_sum hℱ hρ hg (T - 2) 1 Nat.one_pos h1 (by omega)
    have hfilt : (Finset.univ.filter fun t : Fin T ↦ (1 : ℕ) ≤ t.val) =
        Finset.univ.filter fun t : Fin T ↦ 0 < t.val := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rwa [hfilt] at hsum
  · have hT1 : 0 = T - 1 := by omega
    have h0_eq : (⟨0, hT⟩ : Fin T) = ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ := Fin.ext hT1
    rw [h0_eq, ecrmDynamic_last (hT := hT), ← h0_eq, ecrmScalar_def]
    have hemp : (Finset.univ.filter fun t : Fin T ↦ 0 < t.val) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; have := t.isLt; omega
    simp [hemp]

/-- **Initial-stage almost-everywhere equivalence**: because $\mathcal{F}_1 = \bot$, the initial
dynamic ECRM `ecrmDynamic ℱ P ρ ⟨0, hT⟩ g` is $P$-almost everywhere equal to the deterministic
scalar ECRM `ecrmScalar hT P ρ g`. -/
theorem ecrmDynamic_zero_ae_eq {P : Measure Ξ} [IsProbabilityMeasure P] {hT : 0 < T}
    {ℱ : Fin T → MeasurableSpace Ξ} (hℱ : IsStageFiltration hT ℱ)
    {ρ : Fin T → (Ξ → ℝ) → (Ξ → ℝ)}
    (hρ : ∀ (t : Fin T) (ht : 0 < t.val),
      IsCoherentCondRiskMeasure ℱ P (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t))
    {g : Fin T → Ξ → ℝ} (hg : IsAdaptedProcess ℱ P g) :
    ecrmDynamic ℱ P ρ ⟨0, hT⟩ g =ᵐ[P] fun _ ↦ ecrmScalar hT P ρ g := by
  have hrv : IsStageRV ℱ P ⟨0, hT⟩ (ecrmDynamic ℱ P ρ ⟨0, hT⟩ g) :=
    ((isDynamicRiskMeasure_ecrmDynamic hℱ.monotone hρ) ⟨0, hT⟩).1 g
      (hg.isTailAdaptedProcess ⟨0, hT⟩)
  rw [← integral_ecrmDynamic_zero hℱ hρ hg]
  exact ae_eq_integral_of_measurable_bot P (hℱ.init_eq_bot ▸ hrv.1)

end TimeConsistency

/-! ### Concrete instantiation on finite-partition conditional mean-CVaR -/

section MeanCVaRTimeConsistency

/-- **Dynamic ECRM time consistency on finite-partition conditional mean-$\mathrm{CVaR}$**: let
$(\Omega, q)$ be a nonempty finite probability space equipped with the discrete $\sigma$-algebra,
and let $\pi_t : \Omega \to \alpha_t$ be stage projections such that $\sigma(\pi_t)$ forms a stage
filtration (`IsStageFiltration hT ℱ`). For any risk-aversion weights $\lambda_t \in [0, 1]$ and
confidence levels $\beta_t \in (0, 1)$, the induced dynamic ECRM with
$\rho_t = \mathrm{finCondMeanCVaR}\,q\,\pi_{t-1}\,\lambda_t\,\beta_t$ is time consistent. -/
theorem isTimeConsistent_ecrmDynamic_meanCVaR {T : ℕ} (hT : 0 < T)
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {α : Fin T → Type*} [∀ t, DecidableEq (α t)]
    (π : ∀ t : Fin T, Ω → α t) {q : Ω → ℝ} (hq : IsProbDist q)
    (hℱ : IsStageFiltration hT (fun t ↦ (⊤ : MeasurableSpace (α t)).comap (π t)))
    (lam β : Fin T → ℝ)
    (hlam : ∀ t : Fin T, 0 < t.val → lam t ∈ Set.Icc (0 : ℝ) 1)
    (hβ : ∀ t : Fin T, 0 < t.val → β t ∈ Set.Ioo (0 : ℝ) 1) :
    let ℱ : Fin T → MeasurableSpace Ω := fun t ↦ (⊤ : MeasurableSpace (α t)).comap (π t)
    let P : Measure Ω := hq.toPMF.toMeasure
    let ρ : Fin T → (Ω → ℝ) → (Ω → ℝ) := fun t ↦
      if ht : 0 < t.val then finCondMeanCVaR q (π ⟨t.val - 1, by omega⟩) (lam t) (β t) else id
    IsTimeConsistent ℱ P (ecrmDynamic ℱ P ρ) := by
  intro ℱ P ρ
  refine isTimeConsistent_ecrmDynamic hℱ fun t ht ↦ ?_
  dsimp only [ρ]; rw [dite_eq_left ht]
  exact isCoherentCondRiskMeasure_finCondMeanCVaR π hq ⟨t.val - 1, by omega⟩ t
    (hlam t ht) (hβ t ht)

/-- Non-vacuous multi-period witness ($T = 3$ stages, $|\Omega| = 4$ scenarios on
`Fin 2 × Fin 2`) demonstrating that all hypotheses of `isTimeConsistent_ecrmDynamic_meanCVaR`
are jointly inhabited on a branching scenario tree with strictly refining information
$\bot = \mathcal{F}_1 < \mathcal{F}_2 < \mathcal{F}_3 = \top$. -/
theorem exists_three_stage_meanCVaR_timeConsistent_witness :
    ∃ (q : Fin 2 × Fin 2 → ℝ) (hq : IsProbDist q)
      (ℱ : Fin 3 → MeasurableSpace (Fin 2 × Fin 2))
      (ρ : Fin 3 → (Fin 2 × Fin 2 → ℝ) → (Fin 2 × Fin 2 → ℝ)),
      IsStageFiltration (by decide : 0 < 3) ℱ ∧ ℱ 0 < ℱ 1 ∧ ℱ 1 < ℱ 2 ∧
      (∀ (t : Fin 3) (ht : 0 < t.val),
        IsCoherentCondRiskMeasure ℱ hq.toPMF.toMeasure
          (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t)) ∧
      IsTimeConsistent ℱ hq.toPMF.toMeasure (ecrmDynamic ℱ hq.toPMF.toMeasure ρ) := by
  let Ω := Fin 2 × Fin 2
  let q : Ω → ℝ := fun _ ↦ 1 / 4
  have hq : IsProbDist q := ⟨fun _ ↦ by norm_num, by
    change ∑ x : Fin 2 × Fin 2, (1 / 4 : ℝ) = 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    norm_num⟩
  let α : Fin 3 → Type
    | ⟨0, _⟩ => Unit
    | ⟨1, _⟩ => Fin 2
    | ⟨2, _⟩ => Fin 2 × Fin 2
  let _ : ∀ t, DecidableEq (α t)
    | ⟨0, _⟩ => inferInstanceAs (DecidableEq Unit)
    | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
    | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin 2 × Fin 2))
  let π : ∀ t : Fin 3, Ω → α t
    | ⟨0, _⟩ => fun _ ↦ ()
    | ⟨1, _⟩ => Prod.fst
    | ⟨2, _⟩ => id
  let ℱ : Fin 3 → MeasurableSpace Ω := fun t ↦ (⊤ : MeasurableSpace (α t)).comap (π t)
  have hℱ0 : ℱ 0 = ⊥ := MeasurableSpace.comap_const ()
  have hℱ2 : ℱ 2 = (inferInstance : MeasurableSpace Ω) := by
    ext s
    change MeasurableSet[(⊤ : MeasurableSpace Ω).comap id] s ↔ MeasurableSet s
    rw [MeasurableSpace.comap_id]
    exact ⟨fun _ ↦ MeasurableSet.of_discrete, fun _ ↦ trivial⟩
  have hle_amb : ∀ t : Fin 3, ℱ t ≤ (inferInstance : MeasurableSpace Ω) :=
    fun _ _ _ ↦ MeasurableSet.of_discrete
  have hmono : Monotone ℱ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · rw [hℱ0]; exact bot_le
    · rw [hℱ0]; exact bot_le
    · exact absurd hij (by decide)
    · exact le_rfl
    · rw [hℱ2]; exact hle_amb 1
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
  have hℱ : IsStageFiltration (by decide : 0 < 3) ℱ := ⟨hle_amb, hmono, hℱ0, hℱ2⟩
  have hlt01 : ℱ 0 < ℱ 1 := by
    refine lt_of_le_not_ge (hmono (show (0 : Fin 3) ≤ 1 by decide)) fun hle ↦ ?_
    rw [hℱ0] at hle
    rcases MeasurableSpace.measurableSet_bot_iff.mp
      (hle (Prod.fst ⁻¹' ({0} : Set (Fin 2))) ⟨{0}, trivial, rfl⟩) with hemp | huniv
    · exact Set.eq_empty_iff_forall_notMem.mp hemp (0, 0) rfl
    · have hmem : ((1 : Fin 2), (0 : Fin 2)) ∈ (Prod.fst ⁻¹' ({0} : Set (Fin 2)) : Set Ω) := by
        rw [huniv]; trivial
      simp at hmem
  have hlt12 : ℱ 1 < ℱ 2 := by
    refine lt_of_le_not_ge (hmono (show (1 : Fin 3) ≤ 2 by decide)) fun hle ↦ ?_
    have hm : MeasurableSet[ℱ 1] ({((0 : Fin 2), (0 : Fin 2))} : Set Ω) :=
      hle _ (by rw [hℱ2]; exact MeasurableSet.of_discrete)
    rcases hm with ⟨A, _, hA⟩
    have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ Prod.fst ⁻¹' A := by rw [hA]; rfl
    have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ Prod.fst ⁻¹' A := h00
    rw [hA] at h01
    simp at h01
  let lam : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let β : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let ρ : Fin 3 → (Ω → ℝ) → (Ω → ℝ) := fun t ↦
    if ht : 0 < t.val then finCondMeanCVaR q (π ⟨t.val - 1, by omega⟩) (lam t) (β t) else id
  have hcoh : ∀ (t : Fin 3) (ht : 0 < t.val),
      IsCoherentCondRiskMeasure ℱ hq.toPMF.toMeasure
        (t_prev := ⟨t.val - 1, by omega⟩) (t_curr := t) (ρ t) := by
    intro t ht; dsimp only [ρ]; rw [dite_eq_left ht]
    exact isCoherentCondRiskMeasure_finCondMeanCVaR π hq ⟨t.val - 1, by omega⟩ t
      (by constructor <;> norm_num [lam]) (by constructor <;> norm_num [β])
  have htc := isTimeConsistent_ecrmDynamic_meanCVaR (by decide : 0 < 3) π hq hℱ lam β
    (fun _ _ ↦ by constructor <;> norm_num [lam])
    (fun _ _ ↦ by constructor <;> norm_num [β])
  exact ⟨q, hq, ℱ, ρ, hℱ, hlt01, hlt12, hcoh, htc⟩

end MeanCVaRTimeConsistency

end Papers.arxiv_2411_01370

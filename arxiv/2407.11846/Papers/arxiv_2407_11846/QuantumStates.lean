module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "From
   Classical to Quantum: Polymorphisms in Non-Commutative Probability", arXiv:2407.11846 (v2),
   https://arxiv.org/abs/2407.11846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.OperatorDilation.PartialTrace
public import PaperLib.Analysis.OperatorDilation.ProductOperatorMeasure
public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2407_11846.Classical

import PaperLib.Analysis.PositiveTrace
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Quantum State Polymorphisms, Born-Rule Marginals, and Entanglement (`arXiv:2407.11846v2`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section 5.1 of Palle E. T. Jorgensen and James Tian, *"From Classical to Quantum: Polymorphisms in
Non-Commutative Probability"* (`arXiv:2407.11846v2`, `qpoly.tex`).

## Mathematical Overview

Extending classical measure-theoretic polymorphisms to quantum states on Hilbert spaces:
1. **Quantum states and pure extreme points**: A quantum state on a complex Hilbert space `H` is a
   positive trace-class operator `ρ : TraceClassEnd H` of unit trace (`IsQuantumState ρ`).
   Pure quantum states `ρ = |ψ⟩⟨ψ|` with `‖ψ‖ = 1` (`IsPureQuantumState ρ`) are idempotent rank-one
   projections and lie in `Set.extremePoints ℝ (quantumStateSet H)`.
2. **State polymorphisms `poly(s₁, s₂)`**: Given marginal states `s₁` on `H₁` and `s₂` on `H₂`, a
   bipartite state polymorphism (`IsStatePolymorphism ρ s₁ s₂`) is a density state `ρ` on
   `Completion (H₁ ⊗[ℂ] H₂)` satisfying `partialTraceFirstCLM ρ = s₁` and
   `partialTraceSecondCLM ρ = s₂`. The polymorphism set `statePolymorphismSet s₁ s₂` is convex,
   swap-covariant under `traceClassCompletionTensorSwap`, always contains `s₁ ⊗̂ s₂`, and admits
   every pure state polymorphism as an extreme point.
3. **Born-rule bridge to classical polymorphisms**: Every positive trace-class operator `ρ` and
   POVM `Q : PosOpValMeasure X H` induce a finite positive measure `bornMeasure ρ Q` assigning
   `Tr(ρ Q(E))` to measurable `E`. Whenever `ρ ∈ poly(s₁, s₂)`, for all POVMs `Q₁` and `Q₂`,
   `bornMeasure ρ (Q₁.prod Q₂)` is a classical polymorphism between `bornMeasure s₁ Q₁` and
   `bornMeasure s₂ Q₂`.
4. **Entanglement vs. classical purity on two qubits**: On `EuclideanSpace ℂ (Fin 2)`, the Bell
   state `bellQubitState`, the product state `mixedProductQubitState`, and the classically
   correlated separable state `classicalCorrelatedQubitState` are three distinct elements of
   `statePolymorphismSet halfIdQubitState halfIdQubitState`. Unlike classical Dirac couplings,
   `bellQubitState` is a pure extreme point that equals no tensor product `σ₁ ⊗̂ σ₂` while its
   marginals `halfIdQubitState` are strictly mixed.

## Main declarations

- `Papers.arxiv_2407_11846.IsQuantumState`, `Papers.arxiv_2407_11846.quantumStateSet`,
  `Papers.arxiv_2407_11846.IsPureQuantumState`,
  `Papers.arxiv_2407_11846.IsPureQuantumState.isQuantumState`,
  `Papers.arxiv_2407_11846.IsPureQuantumState.idempotent`,
  `Papers.arxiv_2407_11846.IsPureQuantumState.eq_of_convex_comb`,
  `Papers.arxiv_2407_11846.IsPureQuantumState.mem_extremePoints`.
- `Papers.arxiv_2407_11846.IsStatePolymorphism`,
  `Papers.arxiv_2407_11846.statePolymorphismSet`,
  `Papers.arxiv_2407_11846.IsPureStatePolymorphism`,
  `Papers.arxiv_2407_11846.IsStatePolymorphism.marginals_isQuantumState`,
  `Papers.arxiv_2407_11846.convex_statePolymorphismSet`,
  `Papers.arxiv_2407_11846.productState_mem_statePolymorphismSet`,
  `Papers.arxiv_2407_11846.IsStatePolymorphism.swap`,
  `Papers.arxiv_2407_11846.IsPureStatePolymorphism.mem_extremePoints`.
- `Papers.arxiv_2407_11846.bornMeasure`, `Papers.arxiv_2407_11846.bornMeasure_apply`,
  `Papers.arxiv_2407_11846.toReal_bornMeasure_apply`,
  `Papers.arxiv_2407_11846.IsStatePolymorphism.isClassicalPolymorphism_bornMeasure`.
- `Papers.arxiv_2407_11846.halfIdQubitState`,
  `Papers.arxiv_2407_11846.mixedProductQubitState`,
  `Papers.arxiv_2407_11846.classicalCorrelatedQubitState`,
  `Papers.arxiv_2407_11846.bellVec`, `Papers.arxiv_2407_11846.bellQubitState`,
  `Papers.arxiv_2407_11846.bellQubitState_ne_traceClassCompletionTensor`,
  `Papers.arxiv_2407_11846.isPureStatePolymorphism_bellQubitState`,
  `Papers.arxiv_2407_11846.not_isPureQuantumState_halfIdQubitState`.

## Source correspondence

Corresponds to Section 5.1 (`\label{sec:5}`, lines 630–657) of
`qpoly.tex` (`arXiv:2407.11846v2`):
- Lines 637–649: `IsQuantumState`, `IsPureQuantumState`, `IsStatePolymorphism`,
  `statePolymorphismSet`, `IsPureStatePolymorphism`, convexity, extreme points, and two-qubit
  entanglement witnesses.
- Lines 650–656: `bornMeasure` and `IsStatePolymorphism.isClassicalPolymorphism_bornMeasure`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology UniformSpace
open PaperLib.OperatorIdeal PaperLib.OperatorDilation
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace MeasureTheory NNReal TensorProduct
open scoped PaperLib.OperatorIdeal

namespace Papers.arxiv_2407_11846

/-! ### 1. Quantum states, pure quantum states, and extreme points -/

section QuantumStates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A quantum state on a complex Hilbert space `H` is a density state (a positive trace-class
endomorphism of unit trace). -/
def IsQuantumState (ρ : TraceClassEnd H) : Prop :=
  IsDensityState ρ

@[simp]
theorem isQuantumState_iff {ρ : TraceClassEnd H} :
    IsQuantumState ρ ↔ IsDensityState ρ := Iff.rfl

/-- Characterization of `IsQuantumState` by positivity and unit trace. -/
theorem isQuantumState_iff_pos_and_trace {ρ : TraceClassEnd H} :
    IsQuantumState ρ ↔ IsTraceClassPositive ρ ∧ TauCeti.traceClassTraceCLM ℂ H ρ = 1 :=
  isDensityState_iff

/-- Every quantum state is a positive trace-class operator. -/
theorem IsQuantumState.isTraceClassPositive {ρ : TraceClassEnd H} (hρ : IsQuantumState ρ) :
    IsTraceClassPositive ρ := (isDensityState_iff.mp hρ).1

/-- Every quantum state has unit canonical trace. -/
theorem IsQuantumState.trace_eq_one {ρ : TraceClassEnd H} (hρ : IsQuantumState ρ) :
    TauCeti.traceClassTraceCLM ℂ H ρ = 1 := (isDensityState_iff.mp hρ).2

/-- Every quantum state has unit trace norm. -/
theorem IsQuantumState.norm_eq_one {ρ : TraceClassEnd H} (hρ : IsQuantumState ρ) :
    ‖ρ‖ = 1 := IsDensityState.norm_eq_one hρ

/-- No quantum state is the zero operator. -/
theorem IsQuantumState.ne_zero {ρ : TraceClassEnd H} (hρ : IsQuantumState ρ) :
    ρ ≠ 0 := by
  intro h0
  have htr := hρ.trace_eq_one
  rw [h0, map_zero] at htr
  exact zero_ne_one htr

variable (H) in
/-- The set of all quantum states on `H`. -/
def quantumStateSet : Set (TraceClassEnd H) := {ρ | IsQuantumState ρ}

@[simp]
theorem mem_quantumStateSet_iff {ρ : TraceClassEnd H} :
    ρ ∈ quantumStateSet H ↔ IsQuantumState ρ := Iff.rfl

/-- Convex combinations of quantum states are quantum states. -/
theorem IsQuantumState.convex_comb {σ₁ σ₂ : TraceClassEnd H}
    (h₁ : IsQuantumState σ₁) (h₂ : IsQuantumState σ₂) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsQuantumState (a • σ₁ + b • σ₂) := by
  rw [isQuantumState_iff_pos_and_trace]
  refine ⟨(h₁.isTraceClassPositive.smul_of_nonneg ha).add
    (h₂.isTraceClassPositive.smul_of_nonneg hb), ?_⟩
  rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, h₁.trace_eq_one, h₂.trace_eq_one, mul_one, mul_one, ← Complex.ofReal_add, hab,
    Complex.ofReal_one]

/-- The set of quantum states on `H` is convex over `ℝ`. -/
theorem convex_quantumStateSet : Convex ℝ (quantumStateSet H) :=
  fun _ h₁ _ h₂ _ _ ha hb hab ↦ h₁.convex_comb h₂ ha hb hab

/-- A quantum state is pure if it is a rank-one projection `|ψ⟩⟨ψ|` for a unit vector `ψ : H`. -/
def IsPureQuantumState (ρ : TraceClassEnd H) : Prop :=
  ∃ ψ : H, ‖ψ‖ = 1 ∧ ρ = traceClassRankOne ψ ψ

@[simp]
theorem isPureQuantumState_iff {ρ : TraceClassEnd H} :
    IsPureQuantumState ρ ↔ ∃ ψ : H, ‖ψ‖ = 1 ∧ ρ = traceClassRankOne ψ ψ := Iff.rfl

/-- Rank-one projection onto a unit vector is a pure quantum state. -/
theorem isPureQuantumState_traceClassRankOne {ψ : H} (hψ : ‖ψ‖ = 1) :
    IsPureQuantumState (traceClassRankOne ψ ψ) := ⟨ψ, hψ, rfl⟩

/-- Every pure quantum state is a quantum state. -/
theorem IsPureQuantumState.isQuantumState {ρ : TraceClassEnd H}
    (hρ : IsPureQuantumState ρ) : IsQuantumState ρ := by
  rcases hρ with ⟨ψ, hψ, rfl⟩
  exact isDensityState_traceClassRankOne hψ

/-- The underlying bounded operator of any pure quantum state is idempotent (`ρ² = ρ`). -/
theorem IsPureQuantumState.idempotent {ρ : TraceClassEnd H}
    (hρ : IsPureQuantumState ρ) :
    ρ.toContinuousLinearMap ∘L ρ.toContinuousLinearMap = ρ.toContinuousLinearMap := by
  rcases hρ with ⟨ψ, hψ, rfl⟩
  ext x
  rw [ContinuousLinearMap.comp_apply, toContinuousLinearMap_traceClassRankOne,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right,
    inner_self_eq_norm_sq_to_K, hψ]
  norm_num

private theorem eq_rankOne_of_pos_dom {ψ : H} (hψ : ‖ψ‖ = 1) {σ₁ σ₂ : TraceClassEnd H}
    (hσ₁ : IsQuantumState σ₁) (hσ₂ : IsQuantumState σ₂) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hcomb : a • σ₁ + b • σ₂ = traceClassRankOne ψ ψ) :
    σ₁ = traceClassRankOne ψ ψ := by
  let T₁ : H →L[ℂ] H := σ₁.toContinuousLinearMap
  let T₂ : H →L[ℂ] H := σ₂.toContinuousLinearMap
  have hT₁_pos : T₁.IsPositive := isTraceClassPositive_iff.mp hσ₁.isTraceClassPositive
  have hT₂_pos : T₂.IsPositive := isTraceClassPositive_iff.mp hσ₂.isTraceClassPositive
  have hT₁_nonneg : 0 ≤ T₁ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT₁_pos
  have hT₂_nonneg : 0 ≤ T₂ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hT₂_pos
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hker : ∀ v : H, ⟪ψ, v⟫_ℂ = 0 → T₁ v = 0 := by
    intro v hv
    have happ := DFunLike.congr_fun
      (congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap hcomb) v
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, ← Complex.coe_smul,
      ← Complex.coe_smul, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_traceClassRankOne, add_apply, smul_apply, smul_apply,
      InnerProductSpace.rankOne_apply, hv, zero_smul] at happ
    have hre : a * RCLike.re ⟪T₁ v, v⟫_ℂ + b * RCLike.re ⟪T₂ v, v⟫_ℂ = 0 := by
      have h0 : ⟪(a : ℂ) • T₁ v + (b : ℂ) • T₂ v, v⟫_ℂ = 0 := by rw [happ, inner_zero_left]
      rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal,
        Complex.conj_ofReal] at h0
      simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
        congrArg Complex.re h0
    rw [← ContinuousLinearMap.norm_posSqrt_apply_sq hT₁_nonneg,
      ← ContinuousLinearMap.norm_posSqrt_apply_sq hT₂_nonneg] at hre
    have hterm₂ : 0 ≤ b * ‖T₂.posSqrt v‖ ^ 2 := by positivity
    have hsq0 : ‖T₁.posSqrt v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖T₁.posSqrt v‖]
    have hsqrt0 : T₁.posSqrt v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    calc T₁ v = (T₁.posSqrt ∘L T₁.posSqrt) v := by
          rw [ContinuousLinearMap.posSqrt_comp_posSqrt hT₁_nonneg]
      _ = T₁.posSqrt (T₁.posSqrt v) := rfl
      _ = 0 := by rw [hsqrt0, map_zero]
  have horth_vec : ∀ x : H, ⟪ψ, x - ⟪ψ, x⟫_ℂ • ψ⟫_ℂ = 0 := fun x ↦ by
    rw [inner_sub_right, inner_smul_right, hψψ, mul_one, sub_self]
  have hT₁_apply : ∀ x : H, T₁ x = ⟪ψ, x⟫_ℂ • T₁ ψ := fun x ↦ by
    have h0 := hker (x - ⟪ψ, x⟫_ℂ • ψ) (horth_vec x)
    rwa [map_sub, map_smul, sub_eq_zero] at h0
  have hT₁ψ : T₁ ψ = ⟪ψ, T₁ ψ⟫_ℂ • ψ := by
    let w : H := T₁ ψ - ⟪ψ, T₁ ψ⟫_ℂ • ψ
    have hw_orth : ⟪ψ, w⟫_ℂ = 0 := horth_vec (T₁ ψ)
    have hw_T₁ : ⟪w, T₁ ψ⟫_ℂ = 0 := by
      have hsymm : ⟪T₁ w, ψ⟫_ℂ = ⟪w, T₁ ψ⟫_ℂ := hT₁_pos.isSymmetric w ψ
      rw [← hsymm, hker w hw_orth, inner_zero_left]
    have hw_self : ⟪w, w⟫_ℂ = 0 := by
      change ⟪w, T₁ ψ - ⟪ψ, T₁ ψ⟫_ℂ • ψ⟫_ℂ = 0
      have hconj : ⟪w, ψ⟫_ℂ = 0 := by rw [← inner_conj_symm w ψ, hw_orth, map_zero]
      rw [inner_sub_right, inner_smul_right, hw_T₁, hconj, mul_zero, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hw_self)
  have hT₁_rank : T₁ = ⟪ψ, T₁ ψ⟫_ℂ • InnerProductSpace.rankOne ℂ ψ ψ := by
    ext x
    calc T₁ x = ⟪ψ, x⟫_ℂ • T₁ ψ := hT₁_apply x
      _ = ⟪ψ, x⟫_ℂ • (⟪ψ, T₁ ψ⟫_ℂ • ψ) := congrArg (⟪ψ, x⟫_ℂ • ·) hT₁ψ
      _ = (⟪ψ, T₁ ψ⟫_ℂ • InnerProductSpace.rankOne ℂ ψ ψ) x := by
        rw [smul_apply, InnerProductSpace.rankOne_apply, smul_comm]
  have hσ₁_rank : σ₁ = ⟪ψ, T₁ ψ⟫_ℂ • traceClassRankOne ψ ψ := by
    refine TauCeti.OperatorGauge.Carrier.ext ?_
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_traceClassRankOne]
    exact hT₁_rank
  have hc_one : ⟪ψ, T₁ ψ⟫_ℂ = 1 := by
    have htr := hσ₁.trace_eq_one
    rwa [hσ₁_rank, map_smul, traceClassTraceCLM_traceClassRankOne, hψψ, smul_eq_mul,
      mul_one] at htr
  rw [hσ₁_rank, hc_one, one_smul]

/-- **Extreme-point property of pure quantum states.** If a pure state `ρ` is written as a strict
convex combination `t • σ₁ + (1 - t) • σ₂` (`0 < t < 1`) of two quantum states `σ₁` and `σ₂`, then
`σ₁ = ρ` and `σ₂ = ρ`. -/
theorem IsPureQuantumState.eq_of_convex_comb {ρ σ₁ σ₂ : TraceClassEnd H}
    (hρ : IsPureQuantumState ρ) (hσ₁ : IsQuantumState σ₁) (hσ₂ : IsQuantumState σ₂)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) (hcomb : ρ = t • σ₁ + (1 - t) • σ₂) :
    σ₁ = ρ ∧ σ₂ = ρ := by
  rcases hρ with ⟨ψ, hψ, rfl⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht₁
  refine ⟨eq_rankOne_of_pos_dom hψ hσ₁ hσ₂ ht₀ h1t.le hcomb.symm, ?_⟩
  exact eq_rankOne_of_pos_dom hψ hσ₂ hσ₁ h1t ht₀.le (by rw [add_comm]; exact hcomb.symm)

/-- Every pure quantum state is an extreme point of `quantumStateSet H`. -/
theorem IsPureQuantumState.mem_extremePoints {ρ : TraceClassEnd H}
    (hρ : IsPureQuantumState ρ) :
    ρ ∈ Set.extremePoints ℝ (quantumStateSet H) := by
  rw [_root_.mem_extremePoints]
  refine ⟨hρ.isQuantumState, fun σ₁ hσ₁ σ₂ hσ₂ ⟨a, b, ha, hb, hab, hsum⟩ ↦ ?_⟩
  have ha1 : a < 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq] at hsum
  exact hρ.eq_of_convex_comb hσ₁ hσ₂ ha ha1 hsum.symm

end QuantumStates

/-! ### 2. Bipartite state polymorphisms `poly(s₁, s₂)` -/

section StatePolymorphisms

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- A bipartite density state `ρ` on `Completion (H₁ ⊗[ℂ] H₂)` is a **state polymorphism** for
`s₁, s₂` (`ρ ∈ poly(s₁, s₂)`) if its partial traces over `H₂` and `H₁` recover `s₁` and `s₂`. -/
def IsStatePolymorphism
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)))
    (s₁ : TraceClassEnd H₁) (s₂ : TraceClassEnd H₂) : Prop :=
  IsDensityState ρ ∧
    partialTraceFirstCLM ρ = s₁ ∧
    partialTraceSecondCLM ρ = s₂

@[simp]
theorem isStatePolymorphism_iff
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂} :
    IsStatePolymorphism ρ s₁ s₂ ↔
      IsDensityState ρ ∧
        partialTraceFirstCLM ρ = s₁ ∧
        partialTraceSecondCLM ρ = s₂ := Iff.rfl

/-- The polymorphism set `poly(s₁, s₂)` of bipartite quantum states with marginals `s₁, s₂`. -/
def statePolymorphismSet
    (s₁ : TraceClassEnd H₁) (s₂ : TraceClassEnd H₂) :
    Set (TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))) :=
  {ρ | IsStatePolymorphism ρ s₁ s₂}

@[simp]
theorem mem_statePolymorphismSet_iff
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂} :
    ρ ∈ statePolymorphismSet s₁ s₂ ↔ IsStatePolymorphism ρ s₁ s₂ := Iff.rfl

/-- A pure state polymorphism is a bipartite state polymorphism that is also a pure state. -/
def IsPureStatePolymorphism
    (ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂)))
    (s₁ : TraceClassEnd H₁) (s₂ : TraceClassEnd H₂) : Prop :=
  IsStatePolymorphism ρ s₁ s₂ ∧ IsPureQuantumState ρ

@[simp]
theorem isPureStatePolymorphism_iff
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂} :
    IsPureStatePolymorphism ρ s₁ s₂ ↔ IsStatePolymorphism ρ s₁ s₂ ∧ IsPureQuantumState ρ :=
  Iff.rfl

/-- Every state polymorphism is a quantum state on `Completion (H₁ ⊗[ℂ] H₂)`. -/
theorem IsStatePolymorphism.isQuantumState
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsStatePolymorphism ρ s₁ s₂) : IsQuantumState ρ := h.1

/-- First partial trace of a state polymorphism. -/
theorem IsStatePolymorphism.partialTraceFirst_eq
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsStatePolymorphism ρ s₁ s₂) : partialTraceFirstCLM ρ = s₁ := h.2.1

/-- Second partial trace of a state polymorphism. -/
theorem IsStatePolymorphism.partialTraceSecond_eq
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsStatePolymorphism ρ s₁ s₂) : partialTraceSecondCLM ρ = s₂ := h.2.2

/-- Both marginals `s₁` and `s₂` of any state polymorphism are automatically quantum states. -/
theorem IsStatePolymorphism.marginals_isQuantumState
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsStatePolymorphism ρ s₁ s₂) : IsQuantumState s₁ ∧ IsQuantumState s₂ :=
  ⟨h.partialTraceFirst_eq ▸ isDensityState_partialTraceFirstCLM h.1,
   h.partialTraceSecond_eq ▸ isDensityState_partialTraceSecondCLM h.1⟩

/-- For any `(s₁, s₂)`, the polymorphism set `statePolymorphismSet s₁ s₂` is convex over `ℝ`. -/
theorem convex_statePolymorphismSet
    (s₁ : TraceClassEnd H₁) (s₂ : TraceClassEnd H₂) :
    Convex ℝ (statePolymorphismSet s₁ s₂) := by
  intro ρ₁ h₁ ρ₂ h₂ a b ha hb hab
  refine ⟨IsQuantumState.convex_comb h₁.isQuantumState h₂.isQuantumState ha hb hab, ?_, ?_⟩
  · rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul,
      h₁.partialTraceFirst_eq, h₂.partialTraceFirst_eq, Complex.coe_smul, Complex.coe_smul,
      ← add_smul, hab, one_smul]
  · rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul,
      h₁.partialTraceSecond_eq, h₂.partialTraceSecond_eq, Complex.coe_smul, Complex.coe_smul,
      ← add_smul, hab, one_smul]

/-- The uncorrelated completed tensor product `s₁ ⊗̂ s₂` of two quantum states is a state
polymorphism for `(s₁, s₂)`. -/
theorem isStatePolymorphism_productState
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (hs₁ : IsQuantumState s₁) (hs₂ : IsQuantumState s₂) :
    IsStatePolymorphism (traceClassCompletionTensor s₁ s₂) s₁ s₂ :=
  ⟨isDensityState_traceClassCompletionTensor hs₁ hs₂,
   by rw [partialTraceFirstCLM_traceClassCompletionTensor, hs₂.trace_eq_one,
     one_smul],
   by rw [partialTraceSecondCLM_traceClassCompletionTensor, hs₁.trace_eq_one,
     one_smul]⟩

/-- For any quantum states `s₁` and `s₂`, `s₁ ⊗̂ s₂ ∈ statePolymorphismSet s₁ s₂`. -/
theorem productState_mem_statePolymorphismSet
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (hs₁ : IsQuantumState s₁) (hs₂ : IsQuantumState s₂) :
    traceClassCompletionTensor s₁ s₂ ∈ statePolymorphismSet s₁ s₂ :=
  isStatePolymorphism_productState hs₁ hs₂

/-- `statePolymorphismSet s₁ s₂` is nonempty iff both `s₁` and `s₂` are quantum states. -/
theorem statePolymorphismSet_nonempty_iff
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂} :
    (statePolymorphismSet s₁ s₂).Nonempty ↔ IsQuantumState s₁ ∧ IsQuantumState s₂ :=
  ⟨fun ⟨_, hρ⟩ ↦ hρ.marginals_isQuantumState,
   fun ⟨hs₁, hs₂⟩ ↦ ⟨_, productState_mem_statePolymorphismSet hs₁ hs₂⟩⟩

/-- Tensor product of two pure quantum states is a pure state polymorphism. -/
theorem isPureStatePolymorphism_productState
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (hs₁ : IsPureQuantumState s₁) (hs₂ : IsPureQuantumState s₂) :
    IsPureStatePolymorphism (traceClassCompletionTensor s₁ s₂) s₁ s₂ := by
  refine ⟨isStatePolymorphism_productState hs₁.isQuantumState hs₂.isQuantumState, ?_⟩
  rcases hs₁ with ⟨ψ₁, hψ₁, rfl⟩
  rcases hs₂ with ⟨ψ₂, hψ₂, rfl⟩
  refine ⟨((ψ₁ ⊗ₜ[ℂ] ψ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)), ?_,
    traceClassCompletionTensor_rankOne ψ₁ ψ₁ ψ₂ ψ₂⟩
  rw [Completion.norm_coe, TensorProduct.norm_tmul, hψ₁, hψ₂, mul_one]

/-- Swap covariance of state polymorphisms under `traceClassCompletionTensorSwap`
(lifting `completionTensorSwap`). -/
theorem IsStatePolymorphism.swap
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsStatePolymorphism ρ s₁ s₂) :
    IsStatePolymorphism (traceClassCompletionTensorSwap ρ) s₂ s₁ :=
  ⟨isDensityState_traceClassCompletionTensorSwap h.1,
   by rw [partialTraceFirstCLM_swap, h.partialTraceSecond_eq],
   by rw [partialTraceSecondCLM_swap, h.partialTraceFirst_eq]⟩

/-- Equivalence of `IsStatePolymorphism` under `traceClassCompletionTensorSwap`. -/
theorem isStatePolymorphism_swap_iff
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂} :
    IsStatePolymorphism (traceClassCompletionTensorSwap ρ) s₂ s₁ ↔
      IsStatePolymorphism ρ s₁ s₂ := by
  refine ⟨fun h ↦ ?_, IsStatePolymorphism.swap⟩
  have h' := h.swap
  rwa [← traceClassCompletionTensorSwap_symm,
    LinearIsometryEquiv.symm_apply_apply] at h'

/-- Swap covariance of pure state polymorphisms via `completionTensorSwap`. -/
theorem IsPureStatePolymorphism.swap
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsPureStatePolymorphism ρ s₁ s₂) :
    IsPureStatePolymorphism (traceClassCompletionTensorSwap ρ) s₂ s₁ := by
  rcases h with ⟨hpoly, ⟨Ψ, hΨ, rfl⟩⟩
  refine ⟨hpoly.swap, ⟨completionTensorSwap Ψ, ?_,
    traceClassCompletionTensorSwap_traceClassRankOne Ψ Ψ⟩⟩
  rw [LinearIsometryEquiv.norm_map, hΨ]

/-- `traceClassCompletionTensorSwap` maps `statePolymorphismSet s₁ s₂` bijectively onto
`statePolymorphismSet s₂ s₁`. -/
theorem image_swap_statePolymorphismSet
    (s₁ : TraceClassEnd H₁) (s₂ : TraceClassEnd H₂) :
    traceClassCompletionTensorSwap '' statePolymorphismSet s₁ s₂ =
      statePolymorphismSet s₂ s₁ := by
  ext σ
  refine ⟨fun ⟨_, hρ, heq⟩ ↦ heq ▸ hρ.swap, fun hσ ↦ ⟨_, hσ.swap, ?_⟩⟩
  rw [← traceClassCompletionTensorSwap_symm (H₁ := H₁) (H₂ := H₂)]
  exact (traceClassCompletionTensorSwap (H₁ := H₁) (H₂ := H₂)).apply_symm_apply σ

/-- Every pure state polymorphism `ρ ∈ poly(s₁, s₂)` is an extreme point of
`statePolymorphismSet s₁ s₂`. -/
theorem IsPureStatePolymorphism.mem_extremePoints
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsPureStatePolymorphism ρ s₁ s₂) :
    ρ ∈ Set.extremePoints ℝ (statePolymorphismSet s₁ s₂) := by
  rw [_root_.mem_extremePoints]
  refine ⟨h.1, fun σ₁ hσ₁ σ₂ hσ₂ hseg ↦ ?_⟩
  exact (_root_.mem_extremePoints.mp h.2.mem_extremePoints).2
    σ₁ hσ₁.isQuantumState σ₂ hσ₂.isQuantumState hseg

end StatePolymorphisms

/-! ### 3. Born-rule measure and functorial bridge to classical polymorphisms -/

section BornBridge

universe u v

private theorem exists_spectral_traceClassEnd {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ) :
    ∃ (ι : Type v) (p : (ι → H) × (ι → ℝ)),
      (∀ r, 0 < p.2 r) ∧
      HasSum (fun r ↦ (p.2 r : ℂ) • traceClassRankOne (p.1 r) (p.1 r)) ρ := by
  have hnonneg : 0 ≤ ρ.toContinuousLinearMap :=
    isTraceClassPositive_iff_nonneg.mp hρ
  have hcomp : IsCompactOperator ρ.toContinuousLinearMap :=
    ContinuousLinearMap.isCompactOperator_of_nonneg_of_le_traceClass hnonneg le_rfl
      ρ.mem_finiteSubmodule
  obtain ⟨ι, u, ev, _, hu, hev, _, _, _, hsum_op, _, _⟩ :=
    ContinuousLinearMap.exists_countable_orthonormal_hasSum_rankOne_of_isCompact_nonneg
      hnonneg hcomp
  have hsumm_ev : Summable ev :=
    ContinuousLinearMap.summable_eigenvalues_of_hasSum_rankOne hu hsum_op ρ.mem_finiteSubmodule
  have hsumm_tc : Summable (fun r ↦ (ev r : ℂ) • traceClassRankOne (u r) (u r)) := by
    refine Summable.of_norm (hsumm_ev.congr fun r ↦ ?_)
    rw [norm_smul, norm_traceClassRankOne, hu.1 r, mul_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (hev r).le]
  let σ : TraceClassEnd H :=
    ∑' r, (ev r : ℂ) • traceClassRankOne (u r) (u r)
  let incl := TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
    ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H)
  have hsum_incl :
      HasSum (fun r ↦ (ev r : ℂ) • InnerProductSpace.rankOne ℂ (u r) (u r))
        σ.toContinuousLinearMap := by
    have h := hsumm_tc.hasSum.map incl incl.continuous
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] at h
    refine h.congr_fun fun r ↦ ?_
    dsimp only [Function.comp_apply, incl]
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      toContinuousLinearMap_traceClassRankOne]
  have hσ_eq : σ = ρ := TauCeti.OperatorGauge.Carrier.ext (hsum_incl.unique hsum_op)
  exact ⟨ι, (u, ev), hev, hσ_eq ▸ hsumm_tc.hasSum⟩

section SingleSpaceBorn

variable {X : Type u} [MeasurableSpace X]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem trace_mulRight_rankOne_op
    (Q : OperatorDilation.PosOpValMeasure X H) (ξ : H) {E : Set X} (hE : MeasurableSet E) :
    TauCeti.traceClassTraceCLM ℂ H
      (mulRightCLM (Q.op E hE) (traceClassRankOne ξ ξ)) =
      (((Q.diag ξ) E).toReal : ℂ) := by
  rw [← traceClassTraceCLM_mulLeft_eq_mulRight, TauCeti.traceClassTraceCLM_apply,
    toContinuousLinearMap_mulLeftCLM, toContinuousLinearMap_traceClassRankOne]
  have hcomp : Q.op E hE ∘L InnerProductSpace.rankOne ℂ ξ ξ =
      InnerProductSpace.rankOne ℂ (Q.op E hE ξ) ξ := by
    ext y; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply, map_smul]
  rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne, Q.inner_op E hE ξ]

/-- **Born-rule positive measure** on `X` induced by a trace-class operator `ρ` on `H` and a
POVM `Q : PosOpValMeasure X H`. When `ρ` is positive, `bornMeasure ρ Q` is the countably additive
spectral superposition `∑' r, ev r • Q.diag (u r)` assigning `Tr(ρ Q(E))` to every measurable
event `E`; when `ρ` is not positive, it defaults to `0`. -/
noncomputable def bornMeasure
    (ρ : TraceClassEnd H) (Q : OperatorDilation.PosOpValMeasure X H) : Measure X := by
  classical
  exact if hρ : IsTraceClassPositive ρ then
    let h := exists_spectral_traceClassEnd hρ
    let p := Classical.choose (Classical.choose_spec h)
    Measure.sum (fun r ↦ ENNReal.ofReal (p.2 r) • Q.diag (p.1 r))
  else 0

/-- Outside the cone of positive trace-class operators, `bornMeasure ρ Q` takes the value `0`. -/
theorem bornMeasure_of_not_isTraceClassPositive
    {ρ : TraceClassEnd H} (hρ : ¬ IsTraceClassPositive ρ)
    (Q : OperatorDilation.PosOpValMeasure X H) :
    bornMeasure ρ Q = 0 := by
  rw [bornMeasure]; split_ifs; rfl

private theorem hasSum_born_spectral {ι : Type v} {u : ι → H} {ev : ι → ℝ}
    {ρ : TraceClassEnd H}
    (hsum : HasSum (fun r ↦ (ev r : ℂ) • traceClassRankOne (u r) (u r)) ρ)
    (Q : OperatorDilation.PosOpValMeasure X H) {E : Set X} (hE : MeasurableSet E) :
    HasSum (fun r ↦ ev r * ((Q.diag (u r)) E).toReal)
      (TauCeti.traceClassTraceCLM ℂ H (mulRightCLM (Q.op E hE) ρ)).re := by
  let L : TraceClassEnd H →L[ℂ] ℂ :=
    (TauCeti.traceClassTraceCLM ℂ H).comp (mulRightCLM (Q.op E hE))
  have hre := (hsum.map L L.continuous).map Complex.reCLM Complex.reCLM.continuous
  refine hre.congr_fun fun r ↦ ?_
  symm
  change (TauCeti.traceClassTraceCLM ℂ H
    (mulRightCLM (Q.op E hE)
      ((ev r : ℂ) • traceClassRankOne (u r) (u r)))).re =
    ev r * ((Q.diag (u r)) E).toReal
  rw [map_smul, map_smul, trace_mulRight_rankOne_op Q (u r) hE, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For a positive trace-class operator `ρ` and measurable `E`, `Tr(ρ Q(E))` has nonnegative real
part. -/
theorem re_trace_mulRight_op_nonneg {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) (Q : OperatorDilation.PosOpValMeasure X H)
    {E : Set X} (hE : MeasurableSet E) :
    0 ≤ (TauCeti.traceClassTraceCLM ℂ H (mulRightCLM (Q.op E hE) ρ)).re := by
  obtain ⟨_, ⟨u, ev⟩, hev, hsum⟩ := exists_spectral_traceClassEnd hρ
  rw [← (hasSum_born_spectral hsum Q hE).tsum_eq]
  exact tsum_nonneg fun r ↦ mul_nonneg (hev r).le ENNReal.toReal_nonneg

/-- **Born-rule formula**: for any positive trace-class operator `ρ` and measurable event `E`,
`bornMeasure ρ Q E = ENNReal.ofReal (Tr(ρ Q(E))).re`. -/
theorem bornMeasure_apply {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ)
    (Q : OperatorDilation.PosOpValMeasure X H) {E : Set X} (hE : MeasurableSet E) :
    bornMeasure ρ Q E =
      ENNReal.ofReal (TauCeti.traceClassTraceCLM ℂ H (mulRightCLM (Q.op E hE) ρ)).re := by
  rw [bornMeasure]; split_ifs
  let h := exists_spectral_traceClassEnd hρ
  let p := Classical.choose (Classical.choose_spec h)
  obtain ⟨hev, hsum⟩ := Classical.choose_spec (Classical.choose_spec h)
  have hborn := hasSum_born_spectral hsum Q hE
  rw [Measure.sum_apply _ hE, ← hborn.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg
      (fun r ↦ mul_nonneg (hev r).le ENNReal.toReal_nonneg) hborn.summable]
  refine tsum_congr fun r ↦ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul (hev r).le,
    ENNReal.ofReal_toReal (measure_ne_top (Q.diag (p.1 r)) E)]

/-- Real-valued Born-rule evaluation `(bornMeasure ρ Q E).toReal = (Tr(ρ Q(E))).re`. -/
theorem toReal_bornMeasure_apply {ρ : TraceClassEnd H}
    (hρ : IsTraceClassPositive ρ) (Q : OperatorDilation.PosOpValMeasure X H)
    {E : Set X} (hE : MeasurableSet E) :
    (bornMeasure ρ Q E).toReal =
      (TauCeti.traceClassTraceCLM ℂ H (mulRightCLM (Q.op E hE) ρ)).re := by
  rw [bornMeasure_apply hρ Q hE, ENNReal.toReal_ofReal (re_trace_mulRight_op_nonneg hρ Q hE)]

/-- Total mass of `bornMeasure ρ Q` equals `ENNReal.ofReal (Tr ρ).re`. -/
theorem bornMeasure_univ {ρ : TraceClassEnd H} (hρ : IsTraceClassPositive ρ)
    (Q : OperatorDilation.PosOpValMeasure X H) :
    bornMeasure ρ Q Set.univ = ENNReal.ofReal (TauCeti.traceClassTraceCLM ℂ H ρ).re := by
  rw [bornMeasure_apply hρ Q MeasurableSet.univ, Q.op_univ]
  have hid : mulRightCLM (ContinuousLinearMap.id ℂ H) ρ = ρ :=
    TauCeti.OperatorGauge.Carrier.ext
      (by rw [toContinuousLinearMap_mulRightCLM, ContinuousLinearMap.comp_id])
  rw [hid]

/-- `bornMeasure ρ Q` is always a finite measure. -/
instance instIsFiniteMeasureBornMeasure
    (ρ : TraceClassEnd H) (Q : OperatorDilation.PosOpValMeasure X H) :
    IsFiniteMeasure (bornMeasure ρ Q) := by
  refine ⟨?_⟩
  by_cases hρ : IsTraceClassPositive ρ
  · rw [bornMeasure_univ hρ Q]; exact ENNReal.ofReal_lt_top
  · rw [bornMeasure_of_not_isTraceClassPositive hρ Q]; simp

/-- When `ρ` is a quantum state, `bornMeasure ρ Q` is a probability measure on `X`. -/
theorem IsQuantumState.isProbabilityMeasure_bornMeasure {ρ : TraceClassEnd H}
    (hρ : IsQuantumState ρ) (Q : OperatorDilation.PosOpValMeasure X H) :
    IsProbabilityMeasure (bornMeasure ρ Q) :=
  ⟨by rw [bornMeasure_univ hρ.isTraceClassPositive Q, hρ.trace_eq_one, Complex.one_re,
    ENNReal.ofReal_one]⟩

/-- On a rank-one positive operator `|ψ⟩⟨ψ|`, `bornMeasure` recovers `Q.diag ψ`. -/
@[simp]
theorem bornMeasure_traceClassRankOne_self (ψ : H) (Q : OperatorDilation.PosOpValMeasure X H) :
    bornMeasure (traceClassRankOne ψ ψ) Q = Q.diag ψ := by
  ext E hE
  rw [bornMeasure_apply (isTraceClassPositive_traceClassRankOne_self ψ) Q hE,
    trace_mulRight_rankOne_op Q ψ hE, Complex.ofReal_re,
    ENNReal.ofReal_toReal (measure_ne_top (Q.diag ψ) E)]

/-- Pushforward naturality of `bornMeasure` under measurable maps of the outcome space. -/
theorem bornMeasure_map {Y : Type*} [MeasurableSpace Y]
    (ρ : TraceClassEnd H) (Q : OperatorDilation.PosOpValMeasure X H)
    {f : X → Y} (hf : Measurable f) :
    bornMeasure ρ (Q.map f hf) = (bornMeasure ρ Q).map f := by
  by_cases hρ : IsTraceClassPositive ρ
  · ext B hB
    rw [bornMeasure_apply hρ (Q.map f hf) hB, Measure.map_apply hf hB,
      bornMeasure_apply hρ Q (hf hB), Q.map_op f hf B hB]
  · rw [bornMeasure_of_not_isTraceClassPositive hρ, bornMeasure_of_not_isTraceClassPositive hρ,
      Measure.map_zero]

end SingleSpaceBorn

section BipartiteBorn

variable {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
  {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- First coordinate marginal of `bornMeasure ρ (Q₁.prod Q₂)` equals `bornMeasure s₁ Q₁`. -/
theorem IsStatePolymorphism.bornMeasure_prod_fst
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsStatePolymorphism ρ s₁ s₂)
    (Q₁ : OperatorDilation.PosOpValMeasure X₁ H₁)
    (Q₂ : OperatorDilation.PosOpValMeasure X₂ H₂) :
    (bornMeasure ρ (Q₁.prod Q₂)).fst = bornMeasure s₁ Q₁ := by
  have hs₁_pos := h.marginals_isQuantumState.1.isTraceClassPositive
  have hρ_pos := h.isQuantumState.isTraceClassPositive
  rw [Measure.fst, ← bornMeasure_map ρ (Q₁.prod Q₂) measurable_fst]
  ext A hA
  rw [bornMeasure_apply hρ_pos _ hA, bornMeasure_apply hs₁_pos Q₁ hA,
    OperatorDilation.PosOpValMeasure.prod_map_fst Q₁ Q₂ A hA]
  change ENNReal.ofReal (TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
      (mulRightCLM ((Q₁.op A hA).completionTensor (1 : H₂ →L[ℂ] H₂)) ρ)).re = _
  rw [← traceClassTraceCLM_mulRight_partialTraceFirstCLM (Q₁.op A hA) ρ,
    h.partialTraceFirst_eq]

/-- Second coordinate marginal of `bornMeasure ρ (Q₁.prod Q₂)` equals `bornMeasure s₂ Q₂`. -/
theorem IsStatePolymorphism.bornMeasure_prod_snd
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsStatePolymorphism ρ s₁ s₂)
    (Q₁ : OperatorDilation.PosOpValMeasure X₁ H₁)
    (Q₂ : OperatorDilation.PosOpValMeasure X₂ H₂) :
    (bornMeasure ρ (Q₁.prod Q₂)).snd = bornMeasure s₂ Q₂ := by
  have hs₂_pos := h.marginals_isQuantumState.2.isTraceClassPositive
  have hρ_pos := h.isQuantumState.isTraceClassPositive
  rw [Measure.snd, ← bornMeasure_map ρ (Q₁.prod Q₂) measurable_snd]
  ext B hB
  rw [bornMeasure_apply hρ_pos _ hB, bornMeasure_apply hs₂_pos Q₂ hB,
    OperatorDilation.PosOpValMeasure.prod_map_snd Q₁ Q₂ B hB]
  change ENNReal.ofReal (TauCeti.traceClassTraceCLM ℂ (Completion (H₁ ⊗[ℂ] H₂))
      (mulRightCLM ((1 : H₁ →L[ℂ] H₁).completionTensor (Q₂.op B hB)) ρ)).re = _
  rw [← traceClassTraceCLM_mulRight_partialTraceSecondCLM (Q₂.op B hB) ρ,
    h.partialTraceSecond_eq]

/-- **Born-rule bridge from quantum state polymorphisms to classical polymorphisms.** Whenever
`IsStatePolymorphism ρ s₁ s₂`, for every pair of POVMs `Q₁ : PosOpValMeasure X₁ H₁` and
`Q₂ : PosOpValMeasure X₂ H₂`, `bornMeasure ρ (Q₁.prod Q₂)` is a classical polymorphism with
marginals `bornMeasure s₁ Q₁` and `bornMeasure s₂ Q₂`. -/
theorem IsStatePolymorphism.isClassicalPolymorphism_bornMeasure
    {ρ : TraceClassEnd (Completion (H₁ ⊗[ℂ] H₂))}
    {s₁ : TraceClassEnd H₁} {s₂ : TraceClassEnd H₂}
    (h : IsStatePolymorphism ρ s₁ s₂)
    (Q₁ : OperatorDilation.PosOpValMeasure X₁ H₁)
    (Q₂ : OperatorDilation.PosOpValMeasure X₂ H₂) :
    IsClassicalPolymorphism
      (bornMeasure ρ (Q₁.prod Q₂)) (bornMeasure s₁ Q₁) (bornMeasure s₂ Q₂) :=
  (isClassicalPolymorphism_iff _ _ _).mpr
    ⟨h.bornMeasure_prod_fst Q₁ Q₂, h.bornMeasure_prod_snd Q₁ Q₂⟩

end BipartiteBorn

end BornBridge

/-! ### 4. Entanglement vs. classical purity on two qubits (`EuclideanSpace ℂ (Fin 2)`) -/

section TwoQubitEntanglement

private noncomputable def qubitBasisZero : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℂ)

private noncomputable def qubitBasisOne : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.single (1 : Fin 2) (1 : ℂ)

private theorem inner_qubitBasis_zero_zero : ⟪qubitBasisZero, qubitBasisZero⟫_ℂ = 1 := by
  rw [qubitBasisZero, EuclideanSpace.inner_single_right]; simp

private theorem inner_qubitBasis_one_one : ⟪qubitBasisOne, qubitBasisOne⟫_ℂ = 1 := by
  rw [qubitBasisOne, EuclideanSpace.inner_single_right]; simp

private theorem inner_qubitBasis_zero_one : ⟪qubitBasisZero, qubitBasisOne⟫_ℂ = 0 := by
  rw [qubitBasisOne, EuclideanSpace.inner_single_right]; simp [qubitBasisZero]

private theorem inner_qubitBasis_one_zero : ⟪qubitBasisOne, qubitBasisZero⟫_ℂ = 0 := by
  rw [qubitBasisZero, EuclideanSpace.inner_single_right]; simp [qubitBasisOne]

private theorem norm_qubitBasisZero : ‖qubitBasisZero‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) qubitBasisZero, inner_qubitBasis_zero_zero]; simp

private theorem norm_qubitBasisOne : ‖qubitBasisOne‖ = 1 := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) qubitBasisOne, inner_qubitBasis_one_one]; simp

private noncomputable def qubitTensor00 :
    Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ((qubitBasisZero ⊗ₜ[ℂ] qubitBasisZero :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :
    Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)))

private noncomputable def qubitTensor11 :
    Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ((qubitBasisOne ⊗ₜ[ℂ] qubitBasisOne :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :
    Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)))

private noncomputable def qubitTensor01 :
    Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ((qubitBasisZero ⊗ₜ[ℂ] qubitBasisOne :
    EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :
    Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)))

private theorem traceClassRankOne_add_left {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v₁ v₂ u : H) :
    traceClassRankOne (v₁ + v₂) u =
      traceClassRankOne v₁ u + traceClassRankOne v₂ u := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext x
  simp only [toContinuousLinearMap_traceClassRankOne,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
    InnerProductSpace.rankOne_apply, smul_add]

private theorem traceClassRankOne_add_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (v u₁ u₂ : H) :
    traceClassRankOne v (u₁ + u₂) =
      traceClassRankOne v u₁ + traceClassRankOne v u₂ := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext x
  simp only [toContinuousLinearMap_traceClassRankOne,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, add_apply,
    InnerProductSpace.rankOne_apply, inner_add_left, add_smul]

private theorem traceClassRankOne_smul_left {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (c : ℂ) (v u : H) :
    traceClassRankOne (c • v) u = c • traceClassRankOne v u := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext x
  rw [toContinuousLinearMap_traceClassRankOne,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_traceClassRankOne, smul_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, smul_comm]

private theorem traceClassRankOne_smul_right {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (c : ℂ) (v u : H) :
    traceClassRankOne v (c • u) = star c • traceClassRankOne v u := by
  refine TauCeti.OperatorGauge.Carrier.ext ?_; ext x
  rw [toContinuousLinearMap_traceClassRankOne,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_traceClassRankOne, smul_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
  rfl

/-- Maximally mixed single-qubit state `(1 / 2) • |0⟩⟨0| + (1 / 2) • |1⟩⟨1|` on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def halfIdQubitState : TraceClassEnd (EuclideanSpace ℂ (Fin 2)) :=
  (1 / 2 : ℝ) • traceClassRankOne qubitBasisZero qubitBasisZero +
    (1 / 2 : ℝ) • traceClassRankOne qubitBasisOne qubitBasisOne

/-- Uncorrelated two-qubit product state `halfIdQubitState ⊗̂ halfIdQubitState`. -/
noncomputable def mixedProductQubitState :
    TraceClassEnd
      (Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  traceClassCompletionTensor halfIdQubitState halfIdQubitState

/-- Classically correlated separable two-qubit state
`(1 / 2) • |0 ⊗ 0⟩⟨0 ⊗ 0| + (1 / 2) • |1 ⊗ 1⟩⟨1 ⊗ 1|`. -/
noncomputable def classicalCorrelatedQubitState :
    TraceClassEnd
      (Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  (1 / 2 : ℝ) • traceClassRankOne qubitTensor00 qubitTensor00 +
    (1 / 2 : ℝ) • traceClassRankOne qubitTensor11 qubitTensor11

/-- Unit Bell vector `(1 / √2) • (e₀ ⊗̂ e₀ + e₁ ⊗̂ e₁)` in the completed two-qubit Hilbert space. -/
noncomputable def bellVec :
    Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (qubitTensor00 + qubitTensor11)

/-- Maximally entangled two-qubit Bell state `|bellVec⟩⟨bellVec|`. -/
noncomputable def bellQubitState :
    TraceClassEnd
      (Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  traceClassRankOne bellVec bellVec

/-- `halfIdQubitState` is a quantum state on `EuclideanSpace ℂ (Fin 2)`. -/
theorem isQuantumState_halfIdQubitState : IsQuantumState halfIdQubitState :=
  IsQuantumState.convex_comb
    (isPureQuantumState_traceClassRankOne norm_qubitBasisZero).isQuantumState
    (isPureQuantumState_traceClassRankOne norm_qubitBasisOne).isQuantumState
    (by norm_num) (by norm_num) (by norm_num)

private theorem two_smul_rankOne_apply {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a b : ℝ) (v₁ v₂ x : H) :
    (a • traceClassRankOne v₁ v₁ +
      b • traceClassRankOne v₂ v₂).toContinuousLinearMap x =
      (a : ℂ) • (⟪v₁, x⟫_ℂ • v₁) + (b : ℂ) • (⟪v₂, x⟫_ℂ • v₂) := by
  rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    ← Complex.coe_smul, ← Complex.coe_smul,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_traceClassRankOne,
    toContinuousLinearMap_traceClassRankOne,
    add_apply, smul_apply, smul_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply]

private theorem halfIdQubitState_apply_zero :
    halfIdQubitState.toContinuousLinearMap qubitBasisZero = (2⁻¹ : ℂ) • qubitBasisZero := by
  rw [halfIdQubitState, two_smul_rankOne_apply, inner_qubitBasis_zero_zero,
    inner_qubitBasis_one_zero, one_smul, zero_smul, smul_zero, add_zero]
  congr 1; push_cast; norm_num

private theorem halfIdQubitState_apply_one :
    halfIdQubitState.toContinuousLinearMap qubitBasisOne = (2⁻¹ : ℂ) • qubitBasisOne := by
  rw [halfIdQubitState, two_smul_rankOne_apply, inner_qubitBasis_zero_one,
    inner_qubitBasis_one_one, zero_smul, one_smul, smul_zero, zero_add]
  congr 1; push_cast; norm_num

/-- `halfIdQubitState` satisfies `halfIdQubitState² = (1 / 2) • halfIdQubitState`. -/
theorem halfIdQubitState_comp_self :
    halfIdQubitState.toContinuousLinearMap ∘L halfIdQubitState.toContinuousLinearMap =
      (1 / 2 : ℝ) • halfIdQubitState.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx : x = x.ofLp 0 • qubitBasisZero + x.ofLp 1 • qubitBasisOne := by
    ext i; fin_cases i <;> simp [qubitBasisZero, qubitBasisOne]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_add, map_smul,
    halfIdQubitState_apply_zero, halfIdQubitState_apply_one, ← Complex.coe_smul, smul_smul]
  congr 1 <;> congr 1 <;> push_cast <;> ring

/-- The maximally mixed qubit state `halfIdQubitState` is **not** a pure quantum state. -/
theorem not_isPureQuantumState_halfIdQubitState : ¬ IsPureQuantumState halfIdQubitState := by
  intro hpure
  have hidem := hpure.idempotent
  rw [halfIdQubitState_comp_self] at hidem
  have htr : (halfIdQubitState.toContinuousLinearMap).operatorTrace = 1 := by
    rw [← TauCeti.traceClassTraceCLM_apply]; exact isQuantumState_halfIdQubitState.trace_eq_one
  have hhalf : (((1 / 2 : ℝ) • halfIdQubitState).toContinuousLinearMap).operatorTrace =
      (1 / 2 : ℂ) := by
    rw [← TauCeti.traceClassTraceCLM_apply, ← Complex.coe_smul, map_smul,
      isQuantumState_halfIdQubitState.trace_eq_one, smul_eq_mul, mul_one]
    push_cast; norm_num
  have heq : (((1 / 2 : ℝ) • halfIdQubitState).toContinuousLinearMap).operatorTrace =
      (halfIdQubitState.toContinuousLinearMap).operatorTrace := by
    rw [← Complex.coe_smul, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      Complex.coe_smul, hidem]
  rw [hhalf, htr] at heq; norm_num at heq

/-- `mixedProductQubitState` belongs to `statePolymorphismSet halfIdQubitState halfIdQubitState`. -/
theorem mixedProductQubitState_mem_statePolymorphismSet :
    mixedProductQubitState ∈ statePolymorphismSet halfIdQubitState halfIdQubitState :=
  productState_mem_statePolymorphismSet isQuantumState_halfIdQubitState
    isQuantumState_halfIdQubitState

/-- `classicalCorrelatedQubitState` belongs to
`statePolymorphismSet halfIdQubitState halfIdQubitState`. -/
theorem classicalCorrelatedQubitState_mem_statePolymorphismSet :
    classicalCorrelatedQubitState ∈ statePolymorphismSet halfIdQubitState halfIdQubitState := by
  have h00_norm : ‖qubitTensor00‖ = 1 := by
    rw [qubitTensor00, Completion.norm_coe, TensorProduct.norm_tmul, norm_qubitBasisZero, mul_one]
  have h11_norm : ‖qubitTensor11‖ = 1 := by
    rw [qubitTensor11, Completion.norm_coe, TensorProduct.norm_tmul, norm_qubitBasisOne, mul_one]
  have hlin (L : TraceClassEnd
        (Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))) →L[ℂ]
        TraceClassEnd (EuclideanSpace ℂ (Fin 2))) :
      L classicalCorrelatedQubitState =
        (1 / 2 : ℝ) • L (traceClassRankOne qubitTensor00 qubitTensor00) +
          (1 / 2 : ℝ) • L (traceClassRankOne qubitTensor11 qubitTensor11) := by
    rw [classicalCorrelatedQubitState, map_add, ← Complex.coe_smul, ← Complex.coe_smul,
      map_smul, map_smul, Complex.coe_smul, Complex.coe_smul]
  refine ⟨IsQuantumState.convex_comb
      (isPureQuantumState_traceClassRankOne h00_norm).isQuantumState
      (isPureQuantumState_traceClassRankOne h11_norm).isQuantumState
      (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [hlin partialTraceFirstCLM, qubitTensor00, qubitTensor11,
      partialTraceFirstCLM_traceClassRankOne_coe_tmul,
      partialTraceFirstCLM_traceClassRankOne_coe_tmul,
      inner_qubitBasis_zero_zero, inner_qubitBasis_one_one, one_smul, one_smul]
    rfl
  · rw [hlin partialTraceSecondCLM, qubitTensor00, qubitTensor11,
      partialTraceSecondCLM_traceClassRankOne_coe_tmul,
      partialTraceSecondCLM_traceClassRankOne_coe_tmul,
      inner_qubitBasis_zero_zero, inner_qubitBasis_one_one, one_smul, one_smul]
    rfl

/-- `bellVec` has unit norm in the completed two-qubit Hilbert space. -/
theorem norm_bellVec : ‖bellVec‖ = 1 := by
  have hinner_sum : ⟪qubitTensor00 + qubitTensor11, qubitTensor00 + qubitTensor11⟫_ℂ = 2 := by
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [qubitTensor00, qubitTensor11, Completion.inner_coe, TensorProduct.inner_tmul,
      inner_qubitBasis_zero_zero, inner_qubitBasis_one_one, inner_qubitBasis_zero_one,
      inner_qubitBasis_one_zero]
    norm_num
  have hnorm_sum : ‖qubitTensor00 + qubitTensor11‖ = Real.sqrt 2 := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (qubitTensor00 + qubitTensor11), hinner_sum]; rfl
  rw [bellVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hnorm_sum]
  exact one_div_mul_cancel (Real.sqrt_ne_zero'.mpr zero_lt_two)

/-- `bellQubitState` is a pure quantum state on the completed two-qubit Hilbert space. -/
theorem isPureQuantumState_bellQubitState : IsPureQuantumState bellQubitState :=
  isPureQuantumState_traceClassRankOne norm_bellVec

private theorem bellQubitState_expansion :
    bellQubitState = (2⁻¹ : ℂ) •
      (traceClassRankOne qubitTensor00 qubitTensor00 +
        traceClassRankOne qubitTensor00 qubitTensor11 +
        traceClassRankOne qubitTensor11 qubitTensor00 +
        traceClassRankOne qubitTensor11 qubitTensor11) := by
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc_mul : c * star c = (2⁻¹ : ℂ) := by
    dsimp only [c]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
    have hsq : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 2⁻¹ := by
      field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]; rw [Real.sq_sqrt zero_le_two]
    rw [hsq]; push_cast; rfl
  rw [bellQubitState, bellVec, traceClassRankOne_smul_left, traceClassRankOne_smul_right,
    smul_smul, hc_mul, traceClassRankOne_add_left, traceClassRankOne_add_right,
    traceClassRankOne_add_right]
  congr 1; abel

private theorem halfIdQubitState_eq_inv_two_smul :
    halfIdQubitState = (2⁻¹ : ℂ) •
      (traceClassRankOne qubitBasisZero qubitBasisZero +
        traceClassRankOne qubitBasisOne qubitBasisOne) := by
  rw [halfIdQubitState, ← Complex.coe_smul, ← Complex.coe_smul, ← smul_add]
  congr 1; push_cast; norm_num

/-- `bellQubitState` is a **pure state polymorphism** for `(halfIdQubitState, halfIdQubitState)`. -/
theorem isPureStatePolymorphism_bellQubitState :
    IsPureStatePolymorphism bellQubitState halfIdQubitState halfIdQubitState := by
  refine ⟨⟨isPureQuantumState_bellQubitState.isQuantumState, ?_, ?_⟩,
    isPureQuantumState_bellQubitState⟩
  · rw [bellQubitState_expansion, halfIdQubitState_eq_inv_two_smul, map_smul, map_add, map_add,
      map_add]
    simp only [qubitTensor00, qubitTensor11,
      partialTraceFirstCLM_traceClassRankOne_coe_tmul,
      inner_qubitBasis_zero_zero, inner_qubitBasis_one_one, inner_qubitBasis_zero_one,
      inner_qubitBasis_one_zero, one_smul, zero_smul, add_zero]
  · rw [bellQubitState_expansion, halfIdQubitState_eq_inv_two_smul, map_smul, map_add, map_add,
      map_add]
    simp only [qubitTensor00, qubitTensor11,
      partialTraceSecondCLM_traceClassRankOne_coe_tmul,
      inner_qubitBasis_zero_zero, inner_qubitBasis_one_one, inner_qubitBasis_zero_one,
      inner_qubitBasis_one_zero, one_smul, zero_smul, add_zero]

/-- `bellQubitState` belongs to `statePolymorphismSet halfIdQubitState halfIdQubitState`. -/
theorem bellQubitState_mem_statePolymorphismSet :
    bellQubitState ∈ statePolymorphismSet halfIdQubitState halfIdQubitState :=
  isPureStatePolymorphism_bellQubitState.1

/-- `bellQubitState` is an extreme point of
`statePolymorphismSet halfIdQubitState halfIdQubitState`. -/
theorem bellQubitState_mem_extremePoints :
    bellQubitState ∈ Set.extremePoints ℝ (statePolymorphismSet halfIdQubitState halfIdQubitState) :=
  isPureStatePolymorphism_bellQubitState.mem_extremePoints

private theorem mixedProductQubitState_apply_01 :
    mixedProductQubitState.toContinuousLinearMap qubitTensor01 = (4⁻¹ : ℂ) • qubitTensor01 := by
  rw [mixedProductQubitState, toContinuousLinearMap_traceClassCompletionTensor,
    qubitTensor01, ContinuousLinearMap.completionTensor_coe_tmul, halfIdQubitState_apply_zero,
    halfIdQubitState_apply_one, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    Completion.coe_smul]
  congr 1; norm_num

private theorem zero_ne_quarter_smul_qubitTensor01 :
    (0 : Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))) ≠
      (4⁻¹ : ℂ) • qubitTensor01 := by
  intro h
  have hnorm := congrArg norm h
  have hn01 : ‖qubitTensor01‖ = 1 := by
    rw [qubitTensor01, Completion.norm_coe, TensorProduct.norm_tmul, norm_qubitBasisZero,
      norm_qubitBasisOne, mul_one]
  rw [norm_zero, norm_smul, hn01, mul_one] at hnorm
  norm_num at hnorm

/-- The pure Bell state `bellQubitState` is distinct from `mixedProductQubitState`. -/
theorem bellQubitState_ne_mixedProductQubitState :
    bellQubitState ≠ mixedProductQubitState := by
  intro heq
  have happ := DFunLike.congr_fun
    (congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap heq) qubitTensor01
  have hbell01 : ⟪bellVec, qubitTensor01⟫_ℂ = 0 := by
    rw [bellVec, inner_smul_left, inner_add_left]
    simp only [qubitTensor00, qubitTensor11, qubitTensor01, Completion.inner_coe,
      TensorProduct.inner_tmul, inner_qubitBasis_zero_zero, inner_qubitBasis_zero_one,
      inner_qubitBasis_one_zero, inner_qubitBasis_one_one, mul_zero, zero_mul, add_zero]
  rw [bellQubitState, toContinuousLinearMap_traceClassRankOne,
    InnerProductSpace.rankOne_apply, hbell01, zero_smul, mixedProductQubitState_apply_01] at happ
  exact zero_ne_quarter_smul_qubitTensor01 happ

/-- `classicalCorrelatedQubitState` is distinct from `mixedProductQubitState`. -/
theorem classicalCorrelatedQubitState_ne_mixedProductQubitState :
    classicalCorrelatedQubitState ≠ mixedProductQubitState := by
  intro heq
  have happ := DFunLike.congr_fun
    (congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap heq) qubitTensor01
  have hlhs : classicalCorrelatedQubitState.toContinuousLinearMap qubitTensor01 = 0 := by
    rw [classicalCorrelatedQubitState, two_smul_rankOne_apply]
    simp only [qubitTensor00, qubitTensor11, qubitTensor01, Completion.inner_coe,
      TensorProduct.inner_tmul, inner_qubitBasis_zero_zero, inner_qubitBasis_zero_one,
      inner_qubitBasis_one_zero, inner_qubitBasis_one_one, mul_zero, zero_mul, zero_smul,
      smul_zero, add_zero]
  rw [hlhs, mixedProductQubitState_apply_01] at happ
  exact zero_ne_quarter_smul_qubitTensor01 happ

/-- `bellQubitState` is distinct from `classicalCorrelatedQubitState`. -/
theorem bellQubitState_ne_classicalCorrelatedQubitState :
    bellQubitState ≠ classicalCorrelatedQubitState := by
  intro heq
  have h00_norm : ‖qubitTensor00‖ = 1 := by
    rw [qubitTensor00, Completion.norm_coe, TensorProduct.norm_tmul, norm_qubitBasisZero, mul_one]
  have h11_norm : ‖qubitTensor11‖ = 1 := by
    rw [qubitTensor11, Completion.norm_coe, TensorProduct.norm_tmul, norm_qubitBasisOne, mul_one]
  have hcomb : bellQubitState =
      (1 / 2 : ℝ) • traceClassRankOne qubitTensor00 qubitTensor00 +
        (1 - 1 / 2 : ℝ) • traceClassRankOne qubitTensor11 qubitTensor11 := by
    rw [show (1 - 1 / 2 : ℝ) = (1 / 2 : ℝ) by norm_num]
    exact heq
  obtain ⟨heq00, heq11⟩ := isPureQuantumState_bellQubitState.eq_of_convex_comb
    (isPureQuantumState_traceClassRankOne h00_norm).isQuantumState
    (isPureQuantumState_traceClassRankOne h11_norm).isQuantumState
    (by norm_num) (by norm_num) hcomb
  have happ := DFunLike.congr_fun
    (congrArg TauCeti.OperatorGauge.Carrier.toContinuousLinearMap (heq00.trans heq11.symm))
    qubitTensor00
  simp only [toContinuousLinearMap_traceClassRankOne, InnerProductSpace.rankOne_apply,
    qubitTensor00, qubitTensor11, Completion.inner_coe, TensorProduct.inner_tmul,
    inner_qubitBasis_zero_zero, inner_qubitBasis_one_zero, mul_one, mul_zero, one_smul,
    zero_smul] at happ
  have hnorm := congrArg norm happ
  rw [qubitTensor00] at h00_norm
  rw [h00_norm, norm_zero] at hnorm
  exact one_ne_zero hnorm

/-- **Entanglement of `bellQubitState`**: `bellQubitState` does not factor as a completed tensor
product `σ₁ ⊗̂ σ₂` for **any** trace-class operators `σ₁, σ₂` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem bellQubitState_ne_traceClassCompletionTensor
    (σ₁ σ₂ : TraceClassEnd (EuclideanSpace ℂ (Fin 2))) :
    bellQubitState ≠ traceClassCompletionTensor σ₁ σ₂ := by
  intro heq
  let c₁ : ℂ := TauCeti.traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin 2)) σ₁
  let c₂ : ℂ := TauCeti.traceClassTraceCLM ℂ (EuclideanSpace ℂ (Fin 2)) σ₂
  have hfst : halfIdQubitState = c₂ • σ₁ := by
    rw [← isPureStatePolymorphism_bellQubitState.1.partialTraceFirst_eq, heq,
      partialTraceFirstCLM_traceClassCompletionTensor]
  have hsnd : halfIdQubitState = c₁ • σ₂ := by
    rw [← isPureStatePolymorphism_bellQubitState.1.partialTraceSecond_eq, heq,
      partialTraceSecondCLM_traceClassCompletionTensor]
  have hprod : c₂ * c₁ = 1 := by
    have htr := isQuantumState_halfIdQubitState.trace_eq_one
    rwa [hfst, map_smul, smul_eq_mul] at htr
  have hσ₁ : σ₁ = c₂⁻¹ • halfIdQubitState := by
    rw [hfst, smul_smul, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one hprod), one_smul]
  have hσ₂ : σ₂ = c₁⁻¹ • halfIdQubitState := by
    rw [hsnd, smul_smul, inv_mul_cancel₀ (right_ne_zero_of_mul_eq_one hprod), one_smul]
  have hmixed : traceClassCompletionTensor σ₁ σ₂ = mixedProductQubitState := by
    rw [hσ₁, hσ₂, traceClassCompletionTensor_smul_left,
      traceClassCompletionTensor_smul_right, smul_smul, ← mul_inv, hprod,
      inv_one, one_smul]
    rfl
  exact bellQubitState_ne_mixedProductQubitState (heq.trans hmixed)

/-- Summary of the quantum-vs-classical extreme-point phenomenon on two qubits: `bellQubitState` is
a pure extreme point of `statePolymorphismSet halfIdQubitState halfIdQubitState` that equals no
tensor-product operator, yet its marginals `halfIdQubitState` are strictly mixed. -/
theorem entangled_pure_polymorphism_mixed_marginals :
    IsPureStatePolymorphism bellQubitState halfIdQubitState halfIdQubitState ∧
      bellQubitState ∈ Set.extremePoints ℝ
        (statePolymorphismSet halfIdQubitState halfIdQubitState) ∧
      (∀ σ₁ σ₂ : TraceClassEnd (EuclideanSpace ℂ (Fin 2)),
        bellQubitState ≠ traceClassCompletionTensor σ₁ σ₂) ∧
      ¬ IsPureQuantumState halfIdQubitState :=
  ⟨isPureStatePolymorphism_bellQubitState, bellQubitState_mem_extremePoints,
   bellQubitState_ne_traceClassCompletionTensor, not_isPureQuantumState_halfIdQubitState⟩

end TwoQubitEntanglement

end Papers.arxiv_2407_11846

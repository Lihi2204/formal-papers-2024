module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Approximation of Secrecy Capacity",
   arXiv:2403.13345 (v1), https://arxiv.org/abs/2403.13345v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13345.DivergenceMatrix

import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Wiretap Formulations, Data Processing, and QCQP Equivalence

Wiretap channel optimization formulations, discrete-channel data processing and leakage redundancy
for `R ≤ Θ`, linearized vs. matrix-quadratic equivalence, and alternating QCQP/LP optimization for
`arXiv:2403.13345v1` (*Local Approximation of Secrecy Capacity*).

## Main declarations

- `IsPhysicallyDegraded`, `oneShotSecrecyCapacity`, `IsLeakageConstrainedInput`,
  `leakageConstrainedCapacity`, `IsWiretapEncodingFeasible`, `wiretapEncodingObjective`,
  `wiretapEncodingCapacity`.
- `pmfKLDiv_channelOutputPMF_le`, `channelMutualInfoNat_channelComp_le`,
  `isWiretapEncodingFeasible_iff_of_le`, `wiretapEncodingCapacity_eq_of_le`.
- `isQCQPFeasible_dtmGramMatrix_iff`, `qcqpCost_dtmGramMatrix_eq`,
  `isLinearizedSecrecyFeasible_iff_of_strictlyPositive`, `isQCQPFeasible_iff_of_strictlyPositive`,
  `isLinearizedSecrecyFeasible_iff_of_le`, `qcqpSubproblemFeasible`, `lpSubproblemFeasible`,
  `exists_isMinOn_qcqpSubproblem`, `exists_isMinOn_lpSubproblem`, `alternatingStep_mono`,
  `exists_alternatingStep`.

## Source correspondence

In `manath_LIC.tex` (`arXiv:2403.13345v1`, Sections III–IV, lines
515–621): , ,  (lines 515–563); DPI and
`R ≤ Θ` reduction (line 564); , ,  (lines
571–621).

## Formalization Notes

None in this module.
-/

public section
noncomputable section
namespace Papers.arxiv_2403_13345

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Wiretap channel secrecy capacity and constrained formulations -/
section Secrecy
variable {U X Y Z : Type*}

/-- Channel `We` is physically degraded w.r.t. `Wm` when `We = channelComp Wm Wzy`. -/
def IsPhysicallyDegraded (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) : Prop :=
  ∃ Wzy : DiscreteChannel Y Z, We = channelComp Wm Wzy
/-- Definitional characterization of `IsPhysicallyDegraded`. -/
theorem isPhysicallyDegraded_iff {Wm : DiscreteChannel X Y} {We : DiscreteChannel X Z} :
    IsPhysicallyDegraded Wm We ↔ ∃ Wzy : DiscreteChannel Y Z, We = channelComp Wm Wzy := by rfl

/-- Input distributions `pX` whose leakage `I(X; Z)` across `We` does not exceed `Θ`. -/
def IsLeakageConstrainedInput [Fintype X] [Fintype Z] (We : DiscreteChannel X Z) (Θ : ℝ)
    (pX : PMF X) : Prop := channelMutualInfoNat pX We ≤ Θ
/-- Definitional characterization of `IsLeakageConstrainedInput`. -/
@[simp] theorem isLeakageConstrainedInput_iff [Fintype X] [Fintype Z] {We : DiscreteChannel X Z}
    {Θ : ℝ} {pX : PMF X} : IsLeakageConstrainedInput We Θ pX ↔ channelMutualInfoNat pX We ≤ Θ := by
  rfl

/-- Dirac inputs `PMF.pure x₀` satisfy `IsLeakageConstrainedInput We Θ` whenever `0 ≤ Θ`. -/
theorem pure_mem_isLeakageConstrainedInput [Fintype X] [Fintype Z] (We : DiscreteChannel X Z)
    {Θ : ℝ} (hΘ : 0 ≤ Θ) (x₀ : X) : IsLeakageConstrainedInput We Θ (PMF.pure x₀) := by simp [hΘ]

section FiniteWiretap
variable [Fintype X] [Fintype Y] [Fintype Z]
/-- One-shot secrecy capacity $\sup_{P_X} (I(X; Y) - I(X; Z))$ of `(Wm, We)` in nats. -/
def oneShotSecrecyCapacity (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) : ℝ :=
  sSup (Set.range fun pX : PMF X ↦ channelMutualInfoNat pX Wm - channelMutualInfoNat pX We)
/-- Definitional unfolding of `oneShotSecrecyCapacity`. -/
lemma oneShotSecrecyCapacity_def (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) :
    oneShotSecrecyCapacity Wm We = sSup (Set.range fun pX : PMF X ↦
      channelMutualInfoNat pX Wm - channelMutualInfoNat pX We) := by rfl
/-- The range of one-shot secrecy rates `I(X; Y) - I(X; Z)` is bounded above. -/
theorem bddAbove_range_oneShotSecrecyRate (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) :
    BddAbove (Set.range fun pX : PMF X ↦
      channelMutualInfoNat pX Wm - channelMutualInfoNat pX We) :=
  ⟨Real.log (Fintype.card X), by
    rintro _ ⟨pX, rfl⟩
    linarith [channelMutualInfoNat_le_log_card_left pX Wm, channelMutualInfoNat_nonneg pX We]⟩
/-- On a nonempty finite input alphabet, `0 ≤ oneShotSecrecyCapacity Wm We`. -/
theorem oneShotSecrecyCapacity_nonneg [Nonempty X] (Wm : DiscreteChannel X Y)
    (We : DiscreteChannel X Z) : 0 ≤ oneShotSecrecyCapacity Wm We := by
  let ⟨x₀⟩ := ‹Nonempty X›; rw [oneShotSecrecyCapacity_def]
  exact le_csSup (bddAbove_range_oneShotSecrecyRate Wm We) ⟨PMF.pure x₀, by simp⟩
/-- Leakage-constrained input capacity $\sup_{P_X : I(X; Z) \le \Theta} I(X; Y)$ in nats. -/
def leakageConstrainedCapacity (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z)
    (Θ : ℝ) : ℝ :=
  sSup ((fun pX ↦ channelMutualInfoNat pX Wm) '' {pX | IsLeakageConstrainedInput We Θ pX})
/-- Definitional unfolding of `leakageConstrainedCapacity`. -/
lemma leakageConstrainedCapacity_def (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z)
    (Θ : ℝ) : leakageConstrainedCapacity Wm We Θ = sSup ((fun pX ↦ channelMutualInfoNat pX Wm) ''
      {pX | IsLeakageConstrainedInput We Θ pX}) := by rfl
/-- The objective set in `leakageConstrainedCapacity Wm We Θ` is bounded above. -/
theorem bddAbove_leakageConstrainedCapacity (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z)
    (Θ : ℝ) : BddAbove
      ((fun pX ↦ channelMutualInfoNat pX Wm) '' {pX | IsLeakageConstrainedInput We Θ pX}) :=
  ⟨Real.log (Fintype.card X), by
    rintro _ ⟨pX, _, rfl⟩; exact channelMutualInfoNat_le_log_card_left pX Wm⟩
/-- When `0 ≤ Θ` and `[Nonempty X]`, `0 ≤ leakageConstrainedCapacity Wm We Θ`. -/
theorem leakageConstrainedCapacity_nonneg [Nonempty X] (Wm : DiscreteChannel X Y)
    (We : DiscreteChannel X Z) {Θ : ℝ} (hΘ : 0 ≤ Θ) : 0 ≤ leakageConstrainedCapacity Wm We Θ := by
  let ⟨x₀⟩ := ‹Nonempty X›; rw [leakageConstrainedCapacity_def]
  exact le_csSup (bddAbove_leakageConstrainedCapacity Wm We Θ)
    ⟨PMF.pure x₀, pure_mem_isLeakageConstrainedInput We hΘ x₀, by simp⟩
end FiniteWiretap

/-- Feasible auxiliary pairs `(pU, W_UX)` for the fixed-marginal wiretap problem. -/
def IsWiretapEncodingFeasible [Fintype U] [Fintype X] [Fintype Z] (pX : PMF X)
    (We : DiscreteChannel X Z) (R Θ : ℝ) (pU : PMF U) (W_UX : DiscreteChannel U X) : Prop :=
  channelOutputPMF pU W_UX = pX ∧
    channelMutualInfoNat pU W_UX ≤ R ∧ channelMutualInfoNat pU (channelComp W_UX We) ≤ Θ
/-- Definitional characterization of `IsWiretapEncodingFeasible`. -/
theorem isWiretapEncodingFeasible_def [Fintype U] [Fintype X] [Fintype Z] (pX : PMF X)
    (We : DiscreteChannel X Z) (R Θ : ℝ) (pU : PMF U) (W_UX : DiscreteChannel U X) :
    IsWiretapEncodingFeasible pX We R Θ pU W_UX ↔ channelOutputPMF pU W_UX = pX ∧
      channelMutualInfoNat pU W_UX ≤ R ∧ channelMutualInfoNat pU (channelComp W_UX We) ≤ Θ := by
  rfl
/-- Objective $I(U; Y)$ of the rate-and-leakage constrained wiretap encoding problem. -/
def wiretapEncodingObjective [Fintype U] [Fintype Y] (Wm : DiscreteChannel X Y)
    (pU : PMF U) (W_UX : DiscreteChannel U X) : ℝ := channelMutualInfoNat pU (channelComp W_UX Wm)
/-- Definitional unfolding of `wiretapEncodingObjective`. -/
lemma wiretapEncodingObjective_def [Fintype U] [Fintype Y] (Wm : DiscreteChannel X Y)
    (pU : PMF U) (W_UX : DiscreteChannel U X) : wiretapEncodingObjective Wm pU W_UX =
      channelMutualInfoNat pU (channelComp W_UX Wm) := by rfl
/-- Optimal value of the rate-and-leakage constrained wiretap problem over auxiliary `U`. -/
def wiretapEncodingCapacity (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) (R Θ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (pU : PMF U) (W_UX : DiscreteChannel U X),
    IsWiretapEncodingFeasible pX We R Θ pU W_UX ∧ r = wiretapEncodingObjective Wm pU W_UX}
/-- Definitional unfolding of `wiretapEncodingCapacity`. -/
lemma wiretapEncodingCapacity_def (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) (R Θ : ℝ) :
    wiretapEncodingCapacity U pX Wm We R Θ = sSup {r : ℝ | ∃ (pU : PMF U)
      (W_UX : DiscreteChannel U X), IsWiretapEncodingFeasible pX We R Θ pU W_UX ∧
      r = wiretapEncodingObjective Wm pU W_UX} := by rfl

/-- For `0 ≤ R` and `0 ≤ Θ`, the constant encoding `fun _ ↦ pX` is feasible. -/
theorem const_isWiretapEncodingFeasible [Fintype U] [Fintype X] [Fintype Z] (pX : PMF X)
    (We : DiscreteChannel X Z) {R Θ : ℝ} (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) (pU : PMF U) :
    IsWiretapEncodingFeasible pX We R Θ pU (fun _ ↦ pX) := by
  have hc1 : channelOutputPMF pU (fun _ ↦ pX) = pX := by
    ext x; rw [channelOutputPMF_def, PMF.bind_apply, ENNReal.tsum_mul_right, pU.tsum_coe, one_mul]
  have hc3 : channelOutputPMF pU (channelComp (fun _ ↦ pX) We) = channelOutputPMF pX We := by
    rw [channelOutputPMF_channelComp, hc1]
  rw [isWiretapEncodingFeasible_def]
  refine ⟨hc1, by simp [channelMutualInfoNat_eq_sum_pmfKLDiv, hc1, hR], ?_⟩
  simp_rw [channelMutualInfoNat_eq_sum_pmfKLDiv, hc3, channelComp_apply, ← channelOutputPMF_def]
  simpa using hΘ

/-- When `U` is nonempty, `0 ≤ R`, and `0 ≤ Θ`, `0 ≤ wiretapEncodingCapacity U pX Wm We R Θ`. -/
theorem wiretapEncodingCapacity_nonneg (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty U] (pX : PMF X) (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z)
    {R Θ : ℝ} (hR : 0 ≤ R) (hΘ : 0 ≤ Θ) : 0 ≤ wiretapEncodingCapacity U pX Wm We R Θ := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hbdd : BddAbove {r : ℝ | ∃ (pU : PMF U) (W_UX : DiscreteChannel U X),
      IsWiretapEncodingFeasible pX We R Θ pU W_UX ∧ r = wiretapEncodingObjective Wm pU W_UX} :=
    ⟨Real.log (Fintype.card Y), by
      rintro _ ⟨pU, _, _, rfl⟩
      rw [wiretapEncodingObjective_def]
      exact channelMutualInfoNat_le_log_card_right pU _⟩
  rw [wiretapEncodingCapacity_def, ← channelMutualInfoNat_pure u₀ (channelComp (fun _ ↦ pX) Wm)]
  exact le_csSup hbdd ⟨PMF.pure u₀, fun _ ↦ pX, const_isWiretapEncodingFeasible pX We hR hΘ _, rfl⟩

/-! ### Data processing inequality and redundancy of the leakage constraint -/
/-- **Kullback–Leibler data processing inequality** for discrete channels. -/
theorem pmfKLDiv_channelOutputPMF_le [Fintype X] [Fintype Z] {p q : PMF X}
    (hsupp : ∀ x : X, q x = 0 → p x = 0) (W : DiscreteChannel X Z) :
    pmfKLDiv (channelOutputPMF p W) (channelOutputPMF q W) ≤ pmfKLDiv p q := by
  classical
  have hz (z : Z) : (channelOutputPMF p W z).toReal * Real.log ((channelOutputPMF p W z).toReal /
      (channelOutputPMF q W z).toReal) ≤ ∑ x : X, (p x).toReal * (W x z).toReal *
        Real.log ((p x).toReal / (q x).toReal) := by
    let a x := (p x).toReal * (W x z).toReal; let b x := (q x).toReal * (W x z).toReal
    let s : Finset X := Finset.univ.filter fun x ↦ 0 < b x
    have h0 x (hx : x ∉ s) : a x = 0 ∧ b x = 0 := by
      have hb : b x = 0 := le_antisymm (not_lt.mp (by simpa [s] using hx))
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      exact ⟨(mul_eq_zero.mp hb).elim (fun hq ↦ by simp [a, hsupp x
        (((ENNReal.toReal_eq_zero_iff (q x)).mp hq).resolve_right (q.apply_ne_top x))])
        fun hw ↦ by simp [a, hw], hb⟩
    have hsub (f : X → ℝ) (hf : ∀ x ∉ s, f x = 0) : ∑ x : X, f x = ∑ x ∈ s, f x :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ hf x hx).symm
    rw [toReal_channelOutputPMF_apply, toReal_channelOutputPMF_apply]
    change (∑ x : X, a x) * Real.log ((∑ x : X, a x) / ∑ x : X, b x) ≤ _
    rw [hsub a fun x hx ↦ (h0 x hx).1, hsub b fun x hx ↦ (h0 x hx).2,
      hsub _ fun x hx ↦ mul_eq_zero_of_left (h0 x hx).1 _]
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    · refine (sum_mul_log_div_le hs (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
        ENNReal.toReal_nonneg) fun _ hx ↦ (Finset.mem_filter.mp hx).2).trans_eq ?_
      exact Finset.sum_congr rfl fun x hx ↦ by rw [mul_div_mul_right _ _
        (lt_of_le_of_ne ENNReal.toReal_nonneg fun h ↦ by simp [s, b, ← h] at hx).ne']
  rw [pmfKLDiv_eq_sum, pmfKLDiv_eq_sum]; refine (Finset.sum_le_sum fun z _ ↦ hz z).trans_eq ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  calc ∑ z : Z, (p x).toReal * (W x z).toReal * Real.log ((p x).toReal / (q x).toReal)
      = (∑ z : Z, (W x z).toReal) * ((p x).toReal * Real.log ((p x).toReal / (q x).toReal)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [(W x).sum_toReal_eq_one, one_mul]

/-- **Discrete-channel Data Processing Inequality** in nats: `I(U; Z) ≤ I(U; X)`. -/
theorem channelMutualInfoNat_channelComp_le [Fintype U] [Fintype X] [Fintype Z] (pU : PMF U)
    (W₁ : DiscreteChannel U X) (W₂ : DiscreteChannel X Z) :
    channelMutualInfoNat pU (channelComp W₁ W₂) ≤ channelMutualInfoNat pU W₁ := by
  rw [channelMutualInfoNat_eq_sum_pmfKLDiv, channelMutualInfoNat_eq_sum_pmfKLDiv]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hpu : (pU u).toReal = 0
  · simp [hpu]
  · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hsupp : ∀ x : X, channelOutputPMF pU W₁ x = 0 → W₁ u x = 0 := fun x hx ↦ by
      rw [channelOutputPMF_apply_fintype, Finset.sum_eq_zero_iff] at hx
      exact (mul_eq_zero.mp (hx u (Finset.mem_univ u))).resolve_left fun h0 ↦ hpu (by simp [h0])
    rw [show channelComp W₁ W₂ u = channelOutputPMF (W₁ u) W₂ by
      rw [channelComp_apply, channelOutputPMF_def], channelOutputPMF_channelComp]
    exact pmfKLDiv_channelOutputPMF_le hsupp W₂

/-- In a physically degraded wiretap channel, `I(X; Z) ≤ I(X; Y)` for every input `pX`. -/
theorem IsPhysicallyDegraded.channelMutualInfoNat_le [Fintype X] [Fintype Y] [Fintype Z]
    {Wm : DiscreteChannel X Y} {We : DiscreteChannel X Z} (hdeg : IsPhysicallyDegraded Wm We)
    (pX : PMF X) : channelMutualInfoNat pX We ≤ channelMutualInfoNat pX Wm :=
  let ⟨_, hw⟩ := hdeg; hw ▸ channelMutualInfoNat_channelComp_le pX Wm _

/-- When `R ≤ Θ`, the leakage constraint `I(U; Z) ≤ Θ` is redundant in `IsWiretapEncodingFeasible`.
-/
theorem isWiretapEncodingFeasible_iff_of_le [Fintype U] [Fintype X] [Fintype Z] {pX : PMF X}
    {We : DiscreteChannel X Z} {R Θ : ℝ} (hRΘ : R ≤ Θ) {pU : PMF U} {W_UX : DiscreteChannel U X} :
    IsWiretapEncodingFeasible pX We R Θ pU W_UX ↔
      channelOutputPMF pU W_UX = pX ∧ channelMutualInfoNat pU W_UX ≤ R :=
  ⟨fun ⟨hm, hr, _⟩ ↦ ⟨hm, hr⟩,
    fun ⟨hm, hr⟩ ↦ ⟨hm, hr, (channelMutualInfoNat_channelComp_le pU W_UX We).trans (hr.trans hRΘ)⟩⟩

/-- When `R ≤ Θ`, `wiretapEncodingCapacity` equals the rate-only supremum without `I(U; Z) ≤ Θ`. -/
theorem wiretapEncodingCapacity_eq_of_le (U : Type*) [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pX : PMF X) (Wm : DiscreteChannel X Y) (We : DiscreteChannel X Z) {R Θ : ℝ} (hRΘ : R ≤ Θ) :
    wiretapEncodingCapacity U pX Wm We R Θ = sSup {r : ℝ | ∃ (pU : PMF U)
      (W_UX : DiscreteChannel U X), channelOutputPMF pU W_UX = pX ∧
      channelMutualInfoNat pU W_UX ≤ R ∧ r = wiretapEncodingObjective Wm pU W_UX} := by
  rw [wiretapEncodingCapacity_def]; congr 1; ext r
  simp_rw [isWiretapEncodingFeasible_iff_of_le hRΘ, and_assoc]

end Secrecy

/-! ### Linearized vs. matrix-quadratic equivalence and alternating optimization step -/
section QCQPEquiv
variable {U X Y Z : Type*} [Fintype U] [Fintype X]

private lemma dotProduct_ofLp_self_eq_norm_sq (v : EuclideanSpace ℝ X) :
    dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

/-- Exact equivalence between `IsQCQPFeasible` and `IsLinearizedSecrecyFeasible`. -/
theorem isQCQPFeasible_dtmGramMatrix_iff [Fintype Z] (pX : PMF X) (We : DiscreteChannel X Z)
    (R Θ ε : ℝ) (pU : PMF U) (L : U → EuclideanSpace ℝ X) :
    IsQCQPFeasible (dtmGramMatrix pX We) pX (2 * R / ε ^ 2) (2 * Θ / ε ^ 2) pU L ↔
      IsLinearizedSecrecyFeasible pX We R Θ ε pU L := by
  rw [isQCQPFeasible_def, isLinearizedSecrecyFeasible_def]
  simp_rw [dotProduct_ofLp_self_eq_norm_sq, quadFormVal_def, dotProduct_dtmGramMatrix_mulVec]

/-- Negation identity
`qcqpCost (dtmGramMatrix pX Wm) pU L = -linearizedSecrecyObjective pX Wm pU L`. -/
theorem qcqpCost_dtmGramMatrix_eq [Fintype Y] (pX : PMF X) (Wm : DiscreteChannel X Y)
    (pU : PMF U) (L : U → EuclideanSpace ℝ X) :
    qcqpCost (dtmGramMatrix pX Wm) pU L = -linearizedSecrecyObjective pX Wm pU L := by
  rw [qcqpCost_def, linearizedSecrecyObjective_def]; congr 1
  exact Finset.sum_congr rfl fun u _ ↦ by rw [quadFormVal_def, dotProduct_dtmGramMatrix_mulVec]

/-- Full-rank marginal simplification for `IsLinearizedSecrecyFeasible` under
`IsStrictlyPositivePMF pX`. -/
theorem isLinearizedSecrecyFeasible_iff_of_strictlyPositive [Fintype Z] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (We : DiscreteChannel X Z) (R Θ ε : ℝ) (pU : PMF U)
    (L : U → EuclideanSpace ℝ X) : IsLinearizedSecrecyFeasible pX We R Θ ε pU L ↔
      (∑ u : U, (pU u).toReal * ‖L u‖ ^ 2 ≤ 2 * R / ε ^ 2) ∧ (∑ u : U, (pU u).toReal *
        (∑ z : Z, (divergenceTransferMatrix pX We *ᵥ (L u).ofLp) z ^ 2) ≤ 2 * Θ / ε ^ 2) ∧
        IsValidSphericalFamily pU pX L := by
  rw [isLinearizedSecrecyFeasible_def, isValidSphericalFamily_iff,
    sum_smul_sqrt_eq_zero_iff_sum_smul_eq_zero hpX]

/-- Full-rank marginal simplification for `IsQCQPFeasible` under `IsStrictlyPositivePMF pX`. -/
theorem isQCQPFeasible_iff_of_strictlyPositive {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (Λ : Matrix X X ℝ) (rBound θBound : ℝ) (pU : PMF U) (L : U → EuclideanSpace ℝ X) :
    IsQCQPFeasible Λ pX rBound θBound pU L ↔
      (∑ u : U, (pU u).toReal * dotProduct (L u).ofLp (L u).ofLp ≤ rBound) ∧
        (∑ u : U, (pU u).toReal * quadFormVal Λ (L u) ≤ θBound) ∧
        IsValidSphericalFamily pU pX L := by
  rw [isQCQPFeasible_def, isValidSphericalFamily_iff,
    sum_smul_sqrt_eq_zero_iff_sum_smul_eq_zero hpX]

/-- **Linearized DPI redundancy**: when `R ≤ Θ`, the leakage bound follows from the rate bound. -/
theorem isLinearizedSecrecyFeasible_iff_of_le [Fintype Z] (pX : PMF X) (We : DiscreteChannel X Z)
    {R Θ : ℝ} (hRΘ : R ≤ Θ) (ε : ℝ) (pU : PMF U) (L : U → EuclideanSpace ℝ X) :
    IsLinearizedSecrecyFeasible pX We R Θ ε pU L ↔
      (∑ u : U, (pU u).toReal * ‖L u‖ ^ 2 ≤ 2 * R / ε ^ 2) ∧
        (∀ u : U, inner ℝ (sqrtPMF pX) (L u) = 0) ∧
        (∀ x : X, ∑ u : U, (pU u).toReal * (√(pX x).toReal * L u x) = 0) := by
  rw [isLinearizedSecrecyFeasible_def]
  refine ⟨fun ⟨hr, _, ho, hm⟩ ↦ ⟨hr, ho, hm⟩, fun ⟨hr, ho, hm⟩ ↦ ⟨hr, ?_, ho, hm⟩⟩
  refine (Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans
    (hr.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)))
  refine (sum_sq_divergenceTransferMatrix_mulVec_le pX We _).trans_eq ?_
  rw [← dotProduct_ofLp_self_eq_norm_sq, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq]

/-- Feasible set for the QCQP subproblem minimizing over `L` at fixed `pU`. -/
def qcqpSubproblemFeasible (Λ : Matrix X X ℝ) (pX : PMF X) (rBound θBound : ℝ) (pU : PMF U) :
    Set (U → EuclideanSpace ℝ X) := {L | IsQCQPFeasible Λ pX rBound θBound pU L}
/-- Membership in `qcqpSubproblemFeasible` reduces to `IsQCQPFeasible`. -/
@[simp] theorem mem_qcqpSubproblemFeasible_iff {Λ : Matrix X X ℝ} {pX : PMF X} {rBound θBound : ℝ}
    {pU : PMF U} {L : U → EuclideanSpace ℝ X} :
    L ∈ qcqpSubproblemFeasible Λ pX rBound θBound pU ↔
      IsQCQPFeasible Λ pX rBound θBound pU L := by rfl
/-- Feasible set for the LP subproblem minimizing over `pU` at fixed `L`. -/
def lpSubproblemFeasible (Λ : Matrix X X ℝ) (pX : PMF X) (rBound θBound : ℝ)
    (L : U → EuclideanSpace ℝ X) : Set (PMF U) := {pU | IsQCQPFeasible Λ pX rBound θBound pU L}
/-- Membership in `lpSubproblemFeasible` reduces to `IsQCQPFeasible`. -/
@[simp] theorem mem_lpSubproblemFeasible_iff {Λ : Matrix X X ℝ} {pX : PMF X} {rBound θBound : ℝ}
    {L : U → EuclideanSpace ℝ X} {pU : PMF U} :
    pU ∈ lpSubproblemFeasible Λ pX rBound θBound L ↔
      IsQCQPFeasible Λ pX rBound θBound pU L := by rfl

omit [Fintype U] in
private lemma pmf_mix_toReal {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ : PMF U) (u : U) :
    ((p₁.mix hab p₂) u).toReal = (a : ℝ) * (p₁ u).toReal + (b : ℝ) * (p₂ u).toReal := by
  rw [PMF.mix_apply, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₁.apply_ne_top u))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (p₂.apply_ne_top u)), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Affine linearity of `qcqpCost V · L` under convex mixtures `p₁.mix hab p₂`. -/
theorem qcqpCost_mix (V : Matrix X X ℝ) {a b : ℝ≥0} (hab : a + b = 1) (p₁ p₂ : PMF U)
    (L : U → EuclideanSpace ℝ X) :
    qcqpCost V (p₁.mix hab p₂) L = (a : ℝ) * qcqpCost V p₁ L + (b : ℝ) * qcqpCost V p₂ L := by
  simp only [qcqpCost_def, pmf_mix_toReal, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]; ring

/-- Convexity of the LP subproblem feasible set `lpSubproblemFeasible Λ pX rBound θBound L`. -/
theorem mix_mem_lpSubproblemFeasible (Λ : Matrix X X ℝ) (pX : PMF X) (rBound θBound : ℝ)
    (L : U → EuclideanSpace ℝ X) {a b : ℝ≥0} (hab : a + b = 1) {p₁ p₂ : PMF U}
    (hp₁ : p₁ ∈ lpSubproblemFeasible Λ pX rBound θBound L)
    (hp₂ : p₂ ∈ lpSubproblemFeasible Λ pX rBound θBound L) :
    p₁.mix hab p₂ ∈ lpSubproblemFeasible Λ pX rBound θBound L := by
  rw [mem_lpSubproblemFeasible_iff, isQCQPFeasible_def] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hr₁, hl₁, ho₁, hm₁⟩; rcases hp₂ with ⟨hr₂, hl₂, _, hm₂⟩
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hlin (f : U → ℝ) : ∑ u : U, ((p₁.mix hab p₂) u).toReal * f u =
      (a : ℝ) * ∑ u : U, (p₁ u).toReal * f u + (b : ℝ) * ∑ u : U, (p₂ u).toReal * f u := by
    simp_rw [pmf_mix_toReal, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  refine ⟨(hlin _).trans_le ((add_le_add (mul_le_mul_of_nonneg_left hr₁ a.coe_nonneg)
    (mul_le_mul_of_nonneg_left hr₂ b.coe_nonneg)).trans_eq (by rw [← add_mul, hab_r, one_mul])),
    (hlin _).trans_le ((add_le_add (mul_le_mul_of_nonneg_left hl₁ a.coe_nonneg)
      (mul_le_mul_of_nonneg_left hl₂ b.coe_nonneg)).trans_eq (by rw [← add_mul, hab_r, one_mul])),
    ho₁, fun x ↦ by rw [hlin, hm₁ x, hm₂ x, mul_zero, mul_zero, add_zero]⟩

private lemma restrictToSupp_feasible {Λ : Matrix X X ℝ} {pX : PMF X} {rBound θBound : ℝ}
    {p₀ : PMF U} {L : U → EuclideanSpace ℝ X} (hL : IsQCQPFeasible Λ pX rBound θBound p₀ L) :
    IsQCQPFeasible Λ pX rBound θBound p₀ (fun u ↦ if p₀ u = 0 then 0 else L u) := by
  classical
  rw [isQCQPFeasible_def] at hL ⊢; refine ⟨?_, ?_, fun u ↦ ?_, fun x ↦ ?_⟩
  · convert hL.1 using 2 with u; split_ifs with h <;> simp [h]
  · convert hL.2.1 using 2 with u; split_ifs with h <;> simp [h]
  · split_ifs <;> [simp; exact hL.2.2.1 u]
  · convert hL.2.2.2 x using 2 with u; split_ifs with h <;> simp [h]

private lemma continuous_quadFormVal_sum (M : Matrix X X ℝ) (p₀ : PMF U) :
    Continuous fun L : U → EuclideanSpace ℝ X ↦ ∑ u : U, (p₀ u).toReal * quadFormVal M (L u) := by
  simp_rw [quadFormVal_def, dotProduct, Matrix.mulVec, dotProduct]; fun_prop

/-- **Existence of an optimal QCQP step** on `qcqpSubproblemFeasible Λ pX rBound θBound p₀`. -/
theorem exists_isMinOn_qcqpSubproblem (V Λ : Matrix X X ℝ) (pX : PMF X) (rBound θBound : ℝ)
    {p₀ : PMF U} {L₀ : U → EuclideanSpace ℝ X} (hfeas : IsQCQPFeasible Λ pX rBound θBound p₀ L₀) :
    ∃ L₁ ∈ qcqpSubproblemFeasible Λ pX rBound θBound p₀,
      IsMinOn (qcqpCost V p₀) (qcqpSubproblemFeasible Λ pX rBound θBound p₀) L₁ := by
  classical
  let S : Set (U → EuclideanSpace ℝ X) :=
    {L | IsQCQPFeasible Λ pX rBound θBound p₀ L ∧ ∀ u, p₀ u = 0 → L u = 0}
  let rad : U → ℝ := fun u ↦ if p₀ u = 0 then 0 else √(rBound / (p₀ u).toReal)
  have hS_sub : S ⊆ Set.pi Set.univ fun u ↦ Metric.closedBall 0 (rad u) := fun L ⟨hL, hz⟩ u _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; by_cases hu : p₀ u = 0
    · simp [rad, hu, hz u hu]
    · have hterm : (p₀ u).toReal * ‖L u‖ ^ 2 ≤ rBound := by
        rw [← dotProduct_ofLp_self_eq_norm_sq]
        refine (Finset.single_le_sum (fun u' _ ↦ ?_) (Finset.mem_univ u)).trans
          ((isQCQPFeasible_def Λ pX rBound θBound p₀ L).mp hL).1
        rw [dotProduct_ofLp_self_eq_norm_sq]; exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      simpa [rad, hu] using Real.le_sqrt_of_sq_le
        ((le_div_iff₀' (ENNReal.toReal_pos hu (p₀.apply_ne_top u))).mpr hterm)
  have hS_closed : IsClosed S := by
    rw [show S = {L | ∑ u : U, (p₀ u).toReal * ‖L u‖ ^ 2 ≤ rBound} ∩
        {L | ∑ u : U, (p₀ u).toReal * quadFormVal Λ (L u) ≤ θBound} ∩
        (⋂ u : U, {L | inner ℝ (sqrtPMF pX) (L u) = 0}) ∩
        (⋂ x : X, {L | ∑ u : U, (p₀ u).toReal * (√(pX x).toReal * L u x) = 0}) ∩
        (⋂ u : U, {L | p₀ u = 0 → L u = 0}) by
      ext L; simp [S, isQCQPFeasible_def, dotProduct_ofLp_self_eq_norm_sq, and_assoc]]
    refine ((((isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (continuous_quadFormVal_sum Λ p₀) continuous_const)).inter
      (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun u ↦ ?_)
    by_cases hu : p₀ u = 0
    · simpa [hu] using isClosed_eq (continuous_apply u) continuous_const
    · simp [hu]
  have hS_comp : IsCompact S := (isCompact_univ_pi fun u ↦
    isCompact_closedBall (0 : EuclideanSpace ℝ X) (rad u)).of_isClosed_subset hS_closed hS_sub
  obtain ⟨L₁, hL₁S, hL₁min⟩ := hS_comp.exists_isMinOn
    ⟨fun u ↦ if p₀ u = 0 then 0 else L₀ u, restrictToSupp_feasible hfeas, fun _ hu ↦ ite_eq_left hu⟩
    ((continuous_quadFormVal_sum V p₀).neg.congr fun L ↦ (qcqpCost_def V p₀ L).symm).continuousOn
  refine ⟨L₁, hL₁S.1, fun L hL ↦
    (hL₁min ⟨restrictToSupp_feasible hL, fun _ hu ↦ ite_eq_left hu⟩).trans_eq ?_⟩
  rw [qcqpCost_def, qcqpCost_def]; congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : p₀ u = 0 <;> simp [h]

/-- **Existence of an optimal LP step** on `lpSubproblemFeasible Λ pX rBound θBound L₁`. -/
theorem exists_isMinOn_lpSubproblem (V Λ : Matrix X X ℝ) (pX : PMF X) (rBound θBound : ℝ)
    {p₀ : PMF U} {L₁ : U → EuclideanSpace ℝ X} (hfeas : IsQCQPFeasible Λ pX rBound θBound p₀ L₁) :
    ∃ p₁ ∈ lpSubproblemFeasible Λ pX rBound θBound L₁,
      IsMinOn (fun pU ↦ qcqpCost V pU L₁) (lpSubproblemFeasible Λ pX rBound θBound L₁) p₁ := by
  let F : Set (U → ℝ) := {w : U → ℝ | (∀ u, 0 ≤ w u) ∧ ∑ u : U, w u = 1} ∩
    {w | (∑ u : U, w u * dotProduct (L₁ u).ofLp (L₁ u).ofLp ≤ rBound) ∧
      (∑ u : U, w u * quadFormVal Λ (L₁ u) ≤ θBound) ∧
      (∀ x : X, ∑ u : U, w u * (√(pX x).toReal * L₁ u x) = 0)}
  have hF_closed : IsClosed F := by
    rw [show F = (⋂ u : U, {w : U → ℝ | 0 ≤ w u}) ∩ {w : U → ℝ | ∑ u : U, w u = 1} ∩
        {w : U → ℝ | ∑ u : U, w u * dotProduct (L₁ u).ofLp (L₁ u).ofLp ≤ rBound} ∩
        {w : U → ℝ | ∑ u : U, w u * quadFormVal Λ (L₁ u) ≤ θBound} ∩
        (⋂ x : X, {w : U → ℝ | ∑ u : U, w u * (√(pX x).toReal * L₁ u x) = 0}) by
      ext w; simp [F, and_assoc]]
    exact ((((isClosed_iInter fun u ↦ isClosed_le continuous_const (continuous_apply u)).inter
      (isClosed_eq (by fun_prop) continuous_const)).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const)
  have hF_comp : IsCompact F := isCompact_Icc.of_isClosed_subset hF_closed fun w ⟨⟨hw0, hw1⟩, _⟩ ↦
    ⟨hw0, fun u ↦ (Finset.single_le_sum (fun u' _ ↦ hw0 u') (Finset.mem_univ u)).trans_eq hw1⟩
  have hf' := (isQCQPFeasible_def Λ pX rBound θBound p₀ L₁).mp hfeas
  let Ψ : (U → ℝ) → ℝ := fun w ↦ -∑ u : U, w u * quadFormVal V (L₁ u)
  obtain ⟨w₁, hw₁F, hw₁min⟩ := hF_comp.exists_isMinOn
    ⟨fun u ↦ (p₀ u).toReal, ⟨fun _ ↦ ENNReal.toReal_nonneg, p₀.sum_toReal_eq_one⟩,
      hf'.1, hf'.2.1, hf'.2.2.2⟩
    (show Continuous Ψ by dsimp [Ψ]; fun_prop).continuousOn
  let p₁ : PMF U := PMF.ofFintype (fun u ↦ ENNReal.ofReal (w₁ u)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hw₁F.1.1 u, hw₁F.1.2, ENNReal.ofReal_one])
  have hp₁ : ∀ u, (p₁ u).toReal = w₁ u := fun u ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw₁F.1.1 u)]
  refine ⟨p₁, ?_, fun p hp ↦ ?_⟩
  · rw [mem_lpSubproblemFeasible_iff, isQCQPFeasible_def]
    exact ⟨by simpa [hp₁] using hw₁F.2.1, by simpa [hp₁] using hw₁F.2.2.1, hf'.2.2.1,
      fun x ↦ by simpa [hp₁] using hw₁F.2.2.2 x⟩
  · have hp' := (isQCQPFeasible_def Λ pX rBound θBound p L₁).mp hp
    simpa [Ψ, qcqpCost_def, hp₁] using hw₁min
      ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, p.sum_toReal_eq_one⟩, hp'.1, hp'.2.1, hp'.2.2.2⟩

/-- **Soundness and monotone descent of one alternating QCQP/LP optimization step**. -/
theorem alternatingStep_mono {V Λ : Matrix X X ℝ} {pX : PMF X} {rBound θBound : ℝ}
    {p₀ p₁ : PMF U} {L₀ L₁ : U → EuclideanSpace ℝ X}
    (h₀ : IsQCQPFeasible Λ pX rBound θBound p₀ L₀)
    (hL₁ : L₁ ∈ qcqpSubproblemFeasible Λ pX rBound θBound p₀)
    (hL₁_min : IsMinOn (qcqpCost V p₀) (qcqpSubproblemFeasible Λ pX rBound θBound p₀) L₁)
    (hp₁ : p₁ ∈ lpSubproblemFeasible Λ pX rBound θBound L₁)
    (hp₁_min :
      IsMinOn (fun pU ↦ qcqpCost V pU L₁) (lpSubproblemFeasible Λ pX rBound θBound L₁) p₁) :
    IsQCQPFeasible Λ pX rBound θBound p₁ L₁ ∧ qcqpCost V p₁ L₁ ≤ qcqpCost V p₀ L₁ ∧
      qcqpCost V p₀ L₁ ≤ qcqpCost V p₀ L₀ ∧ qcqpCost V p₁ L₁ ≤ qcqpCost V p₀ L₀ :=
  ⟨hp₁, hp₁_min hL₁, hL₁_min h₀, (hp₁_min hL₁).trans (hL₁_min h₀)⟩

/-- Existence of a feasible alternating QCQP/LP optimization step `(p₀, L₀) ↦ (p₁, L₁)` with
monotone cost descent from any feasible starting point `(p₀, L₀)`. -/
theorem exists_alternatingStep (V Λ : Matrix X X ℝ) (pX : PMF X) (rBound θBound : ℝ)
    {p₀ : PMF U} {L₀ : U → EuclideanSpace ℝ X} (h₀ : IsQCQPFeasible Λ pX rBound θBound p₀ L₀) :
    ∃ (p₁ : PMF U) (L₁ : U → EuclideanSpace ℝ X),
      IsQCQPFeasible Λ pX rBound θBound p₁ L₁ ∧ qcqpCost V p₁ L₁ ≤ qcqpCost V p₀ L₁ ∧
      qcqpCost V p₀ L₁ ≤ qcqpCost V p₀ L₀ ∧ qcqpCost V p₁ L₁ ≤ qcqpCost V p₀ L₀ := by
  obtain ⟨L₁, hL₁, hL₁_min⟩ := exists_isMinOn_qcqpSubproblem V Λ pX rBound θBound h₀
  obtain ⟨p₁, hp₁, hp₁_min⟩ := exists_isMinOn_lpSubproblem V Λ pX rBound θBound hL₁
  exact ⟨p₁, L₁, alternatingStep_mono h₀ hL₁ hL₁_min hp₁ hp₁_min⟩

end QCQPEquiv
end Papers.arxiv_2403_13345
end

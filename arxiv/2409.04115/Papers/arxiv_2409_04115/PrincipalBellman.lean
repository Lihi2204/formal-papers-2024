module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Kjellqvist, Anders Rantzer, "Output
   Feedback Minimax Adaptive Control", arXiv:2409.04115 (v1), https://arxiv.org/abs/2409.04115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2409_04115.Defs

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Minimax Dynamic Programming and Value Iteration for the Principal Problem

Dynamic programming theory, shift-additivity and monotonicity in the information state, uniform
quadratic control coercivity, sup-norm lower semicontinuity, minimax attainment, and all eight
parts of the dynamic programming theorem for the principal minimax control problem in
`arXiv:2409.04115v1`.

## Main declarations

- Shift-additivity, information-state monotonicity, and sandwich inequalities:
  `valueInit_add_const`, `bellmanPolicyOp_add_const`, `bellmanOp_add_const`, `valueIter_add_const`,
  `valueLimit_add_const`, `valueIter_mono_r`, `valueLimit_mono_r`, `valueIter_add_iInf_le`,
  `valueIter_le_add_iSup`, `valueLimit_lt_top_iff`.
- Finite-horizon dynamic programming:
  `consCausalPolicy`, `tailCausalPolicy`, `iInf_iSup_valueInit_principalCost_eq_valueIter`,
  `iInf_iSup_principalCost_eq_valueIter`.
- Sup-norm lower semicontinuity and minimax attainment:
  `IsSupLSC`, `isSupLSC_valueInit`, `lowerSemicontinuous_bellmanPolicyOp`, `isSupLSC_bellmanOp`,
  `isSupLSC_valueIter`, `isSupLSC_valueLimit`, `exists_bellmanPolicyOp_eq_bellmanOp`,
  `optimalFeedbackLaw`, `optimalCausalPolicy`.
- Principal dynamic programming theorem:
  `valueIter_le_succ`, `monotone_valueIter`, `tendsto_valueIter`,
  `exists_tendsto_valueIter_iff_bddAbove`, `principalValue_lt_top_iff_tendsto_valueIter`,
  `principalValue_eq_valueLimit`, `bellmanOp_valueLimit`, `exists_multiple_bellman_fixedPoints`,
  `valueLimit_le_of_bellmanOp_le`, `valueLimit_le_of_isFixedPoint`,
  `principalWorstCost_optimalCausalPolicy_eq_principalValue`.

## Source correspondence

Corresponds to `tex/known_dynamics.tex`
(`\label{thm:known_dynamics}`, items 1–8, and proof equations on lines 111–150).
Source discrepancies: None.
-/

@[expose] public section

open Filter Matrix Topology
open scoped MatrixOrder

namespace Papers.arxiv_2409_04115

/-! ## Monotonicity, Shift-Additivity, and Sandwich Inequalities -/

section ShiftAndMonotonicity

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD] [DecidableEq ιD]

@[simp] theorem infoStep_add_const (P : PrincipalProblem ιZ ιU ιD) (r : P.M → ℝ) (c : ℝ)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    infoStep P (fun H ↦ r H + c) z u d = fun H ↦ infoStep P r z u d H + c := by
  funext H
  simp only [infoStep_apply]
  ring

/-- Shifting the information state by a real constant shifts `valueInit` by the same constant. -/
theorem valueInit_add_const (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) (r : P.M → ℝ) (c : ℝ) :
    valueInit P z (fun H ↦ r H + c) = valueInit P z r + (c : EReal) := by
  rw [valueInit_apply, valueInit_apply, EReal.iSup_add_coe]
  exact iSup_congr fun H ↦ by norm_cast

/-- Shift-additivity of `bellmanPolicyOp` for any shift-additive value function `V`. -/
theorem bellmanPolicyOp_add_const (P : PrincipalProblem ιZ ιU ιD) (u : ιU → ℝ) {V : ValueFun P}
    (hV : ∀ z r (c : ℝ), V z (fun H ↦ r H + c) = V z r + (c : EReal))
    (z : ιZ → ℝ) (r : P.M → ℝ) (c : ℝ) :
    bellmanPolicyOp P u V z (fun H ↦ r H + c) = bellmanPolicyOp P u V z r + (c : EReal) := by
  simp only [bellmanPolicyOp_apply, infoStep_add_const, hV, EReal.iSup_add_coe]

/-- Shift-additivity of `bellmanOp` for any shift-additive value function `V`. -/
theorem bellmanOp_add_const (P : PrincipalProblem ιZ ιU ιD) {V : ValueFun P}
    (hV : ∀ z r (c : ℝ), V z (fun H ↦ r H + c) = V z r + (c : EReal))
    (z : ιZ → ℝ) (r : P.M → ℝ) (c : ℝ) :
    bellmanOp P V z (fun H ↦ r H + c) = bellmanOp P V z r + (c : EReal) := by
  simp only [bellmanOp_apply, bellmanPolicyOp_add_const P _ hV, EReal.iInf_add_coe]

/-- Shifting the information state by a real constant shifts every value iterate `valueIter P k`
by the same constant. -/
theorem valueIter_add_const (P : PrincipalProblem ιZ ιU ιD) (k : ℕ)
    (z : ιZ → ℝ) (r : P.M → ℝ) (c : ℝ) :
    valueIter P k z (fun H ↦ r H + c) = valueIter P k z r + (c : EReal) := by
  induction k generalizing z r c with
  | zero => exact valueInit_add_const P z r c
  | succ k ih => exact bellmanOp_add_const P (fun z' r' c' ↦ ih z' r' c') z r c

/-- Shifting the information state by a real constant shifts `valueLimit P` by the same constant. -/
theorem valueLimit_add_const (P : PrincipalProblem ιZ ιU ιD)
    (z : ιZ → ℝ) (r : P.M → ℝ) (c : ℝ) :
    valueLimit P z (fun H ↦ r H + c) = valueLimit P z r + (c : EReal) := by
  simp only [valueLimit_apply, valueIter_add_const, EReal.iSup_add_coe]

/-- Monotonicity of `infoStep` in the information state `r`. -/
theorem infoStep_mono_r (P : PrincipalProblem ιZ ιU ιD) {r₁ r₂ : P.M → ℝ} (hr : r₁ ≤ r₂)
    (z : ιZ → ℝ) (u : ιU → ℝ) (d : ιD → ℝ) :
    infoStep P r₁ z u d ≤ infoStep P r₂ z u d :=
  fun H ↦ add_le_add_left (hr H) _

/-- Monotonicity of `valueInit` in the information state `r`. -/
theorem valueInit_mono_r (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) {r₁ r₂ : P.M → ℝ}
    (hr : r₁ ≤ r₂) :
    valueInit P z r₁ ≤ valueInit P z r₂ :=
  iSup_mono fun H ↦ EReal.coe_le_coe_iff.mpr (hr H)

/-- Monotonicity in `r` is preserved by `bellmanPolicyOp`. -/
theorem bellmanPolicyOp_mono_r (P : PrincipalProblem ιZ ιU ιD) (u : ιU → ℝ) {V : ValueFun P}
    (hV : ∀ z {r₁ r₂ : P.M → ℝ}, r₁ ≤ r₂ → V z r₁ ≤ V z r₂)
    (z : ιZ → ℝ) {r₁ r₂ : P.M → ℝ} (hr : r₁ ≤ r₂) :
    bellmanPolicyOp P u V z r₁ ≤ bellmanPolicyOp P u V z r₂ :=
  iSup_mono fun d ↦ hV _ (infoStep_mono_r P hr z u d)

/-- Monotonicity in `r` is preserved by `bellmanOp`. -/
theorem bellmanOp_mono_r (P : PrincipalProblem ιZ ιU ιD) {V : ValueFun P}
    (hV : ∀ z {r₁ r₂ : P.M → ℝ}, r₁ ≤ r₂ → V z r₁ ≤ V z r₂)
    (z : ιZ → ℝ) {r₁ r₂ : P.M → ℝ} (hr : r₁ ≤ r₂) :
    bellmanOp P V z r₁ ≤ bellmanOp P V z r₂ :=
  iInf_mono fun u ↦ bellmanPolicyOp_mono_r P u hV z hr

/-- Every value iterate `valueIter P k` is monotone in the information state `r`. -/
theorem valueIter_mono_r (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) (z : ιZ → ℝ) {r₁ r₂ : P.M → ℝ}
    (hr : r₁ ≤ r₂) :
    valueIter P k z r₁ ≤ valueIter P k z r₂ := by
  induction k generalizing z r₁ r₂ with
  | zero => exact valueInit_mono_r P z hr
  | succ k ih => exact bellmanOp_mono_r P (fun z' _ _ hr' ↦ ih z' hr') z hr

/-- The limit value function `valueLimit P` is monotone in the information state `r`. -/
theorem valueLimit_mono_r (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) {r₁ r₂ : P.M → ℝ}
    (hr : r₁ ≤ r₂) :
    valueLimit P z r₁ ≤ valueLimit P z r₂ :=
  iSup_mono fun k ↦ valueIter_mono_r P k z hr

/-- Monotonicity of `bellmanPolicyOp` restricted to bounded information states. -/
theorem bellmanPolicyOp_mono_boundedInfo (P : PrincipalProblem ιZ ιU ιD) (u : ιU → ℝ)
    {V₁ V₂ : ValueFun P} (hV : ∀ z r, BoundedInfo r → V₁ z r ≤ V₂ z r)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    bellmanPolicyOp P u V₁ z r ≤ bellmanPolicyOp P u V₂ z r :=
  iSup_mono fun d ↦ hV _ _ (hr.infoStep z u d)

/-- Monotonicity of `bellmanOp` restricted to bounded information states. -/
theorem bellmanOp_mono_boundedInfo (P : PrincipalProblem ιZ ιU ιD)
    {V₁ V₂ : ValueFun P} (hV : ∀ z r, BoundedInfo r → V₁ z r ≤ V₂ z r)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    bellmanOp P V₁ z r ≤ bellmanOp P V₂ z r :=
  iInf_mono fun u ↦ bellmanPolicyOp_mono_boundedInfo P u hV z hr

/-- The minimax Bellman operator dominates `valueInit`:
`valueInit P ≤ bellmanOp P (valueInit P)`. -/
theorem valueInit_le_bellmanOp (P : PrincipalProblem ιZ ιU ιD) :
    valueInit P ≤ bellmanOp P (valueInit P) :=
  fun z r ↦ le_iInf fun u ↦ valueInit_le_bellmanPolicyOp P u z r

/-- If `valueInit P ≤ V`, then every iterate `(bellmanOp P)^[k] V` dominates `valueInit P`. -/
theorem valueInit_le_bellmanOp_iterate (P : PrincipalProblem ιZ ιU ιD) {V : ValueFun P}
    (hV : valueInit P ≤ V) (k : ℕ) :
    valueInit P ≤ (bellmanOp P)^[k] V := by
  induction k with
  | zero => exact hV
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (valueInit_le_bellmanOp P).trans (bellmanOp_mono P ih)

/-- Value iteration is pointwise nondecreasing: `valueIter P k ≤ valueIter P (k + 1)`. -/
theorem valueIter_le_succ (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) :
    valueIter P k ≤ valueIter P (k + 1) := by
  induction k with
  | zero => exact valueInit_le_bellmanOp P
  | succ k ih => exact bellmanOp_mono P ih

/-- Monotonicity of the value iteration sequence `k ↦ valueIter P k`. -/
theorem monotone_valueIter (P : PrincipalProblem ιZ ιU ιD) :
    Monotone (valueIter P) :=
  monotone_nat_of_le_succ (valueIter_le_succ P)

/-- Every value iterate dominates `valueInit P`. -/
theorem valueInit_le_valueIter (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) :
    valueInit P ≤ valueIter P k :=
  monotone_valueIter P (Nat.zero_le k)

/-- Every value iterate is bounded above by `valueLimit P`. -/
theorem valueIter_le_valueLimit (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) :
    valueIter P k ≤ valueLimit P :=
  fun z r ↦ le_iSup (fun n ↦ valueIter P n z r) k

/-- The limit value function dominates `valueInit P`. -/
theorem valueInit_le_valueLimit (P : PrincipalProblem ιZ ιU ιD) :
    valueInit P ≤ valueLimit P :=
  (valueInit_le_valueIter P 0).trans (valueIter_le_valueLimit P 0)

/-- Nonnegativity of `valueIter P k z 0` at the zero information state. -/
theorem valueIter_zero_nonneg (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) (z : ιZ → ℝ) :
    0 ≤ valueIter P k z 0 := by
  rw [← valueInit_zero P z]
  exact valueInit_le_valueIter P k z 0

/-- Nonnegativity of `valueLimit P z 0` at the zero information state. -/
theorem valueLimit_zero_nonneg (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) :
    0 ≤ valueLimit P z 0 :=
  (valueIter_zero_nonneg P 0 z).trans (valueIter_le_valueLimit P 0 z 0)

/-- Because `P.M` is nonempty, `valueInit P z r` is strictly greater than `⊥`. -/
theorem valueInit_gt_bot (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) (r : P.M → ℝ) :
    ⊥ < valueInit P z r := by
  obtain ⟨H₀, hH₀⟩ := P.nonempty_M
  exact (EReal.bot_lt_coe (r ⟨H₀, hH₀⟩)).trans_le
    (le_iSup (fun H : P.M ↦ (r H : EReal)) ⟨H₀, hH₀⟩)

/-- Every value iterate is strictly greater than `⊥` at every state and information state. -/
theorem valueIter_gt_bot (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) (z : ιZ → ℝ) (r : P.M → ℝ) :
    ⊥ < valueIter P k z r :=
  (valueInit_gt_bot P z r).trans_le (valueInit_le_valueIter P k z r)

/-- The limit value function is strictly greater than `⊥` at every state and information state. -/
theorem valueLimit_gt_bot (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) (r : P.M → ℝ) :
    ⊥ < valueLimit P z r :=
  (valueInit_gt_bot P z r).trans_le (valueInit_le_valueLimit P z r)

/-- Lower sandwich bound on `valueIter P k z r` for bounded information states `r`. -/
theorem valueIter_add_iInf_le (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) (z : ιZ → ℝ)
    {r : P.M → ℝ} (hr : BoundedInfo r) :
    valueIter P k z 0 + ((⨅ H : P.M, r H : ℝ) : EReal) ≤ valueIter P k z r := by
  have hle : (fun H : P.M ↦ (0 : P.M → ℝ) H + ⨅ H' : P.M, r H') ≤ r := by
    intro H
    simpa using ciInf_le hr.2 H
  simpa only [valueIter_add_const] using valueIter_mono_r P k z hle

/-- Upper sandwich bound on `valueIter P k z r` for bounded information states `r`. -/
theorem valueIter_le_add_iSup (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) (z : ιZ → ℝ)
    {r : P.M → ℝ} (hr : BoundedInfo r) :
    valueIter P k z r ≤ valueIter P k z 0 + ((⨆ H : P.M, r H : ℝ) : EReal) := by
  have hle : r ≤ fun H : P.M ↦ (0 : P.M → ℝ) H + ⨆ H' : P.M, r H' := by
    intro H
    simpa using le_ciSup hr.1 H
  simpa only [valueIter_add_const] using valueIter_mono_r P k z hle

/-- Lower sandwich bound on `valueLimit P z r` for bounded information states `r`. -/
theorem valueLimit_add_iInf_le (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ)
    {r : P.M → ℝ} (hr : BoundedInfo r) :
    valueLimit P z 0 + ((⨅ H : P.M, r H : ℝ) : EReal) ≤ valueLimit P z r := by
  rw [valueLimit_apply, valueLimit_apply, EReal.iSup_add_coe]
  exact iSup_mono fun k ↦ valueIter_add_iInf_le P k z hr

/-- Upper sandwich bound on `valueLimit P z r` for bounded information states `r`. -/
theorem valueLimit_le_add_iSup (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ)
    {r : P.M → ℝ} (hr : BoundedInfo r) :
    valueLimit P z r ≤ valueLimit P z 0 + ((⨆ H : P.M, r H : ℝ) : EReal) := by
  rw [valueLimit_apply, valueLimit_apply, EReal.iSup_add_coe]
  exact iSup_mono fun k ↦ valueIter_le_add_iSup P k z hr

/-- For bounded `r`, finiteness of `valueLimit P z r` is equivalent to finiteness at `r = 0`. -/
theorem valueLimit_lt_top_iff (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ)
    {r : P.M → ℝ} (hr : BoundedInfo r) :
    valueLimit P z r < ⊤ ↔ valueLimit P z 0 < ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlt := (valueLimit_add_iInf_le P z hr).trans_lt h
    rw [lt_top_iff_ne_top] at hlt ⊢
    intro htop
    apply hlt
    rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  · exact (valueLimit_le_add_iSup P z hr).trans_lt (EReal.add_lt_top h.ne (EReal.coe_ne_top _))

end ShiftAndMonotonicity

/-! ## Finite-Horizon Dynamic Programming -/

section PolicySplit

variable {ιZ ιU ιD : Type*}

private def dCons (d₀ : ιD → ℝ) (d' : ℕ → ιD → ℝ) : ℕ → ιD → ℝ
  | 0 => d₀
  | t + 1 => d' t

private lemma iSup_dCons_eq {α : Type*} [CompleteLattice α] (f : (ℕ → ιD → ℝ) → α) :
    (⨆ (d₀ : ιD → ℝ) (d' : ℕ → ιD → ℝ), f (dCons d₀ d')) = ⨆ d : ℕ → ιD → ℝ, f d := by
  refine le_antisymm (iSup₂_le fun d₀ d' ↦ le_iSup f (dCons d₀ d')) (iSup_le fun d ↦ ?_)
  have hd : d = dCons (d 0) (fun t ↦ d (t + 1)) := by
    funext n; cases n <;> rfl
  conv_lhs => rw [hd]
  exact le_iSup₂ (f := fun d₀ d' ↦ f (dCons d₀ d')) (d 0) (fun t ↦ d (t + 1))

/-- Assembles an initial control input `u₀` and a first-disturbance-indexed continuation family
`ν` into a causal control policy. -/
def consCausalPolicy (u₀ : ιU → ℝ) (ν : (ιD → ℝ) → CausalPolicy ιZ ιU ιD) :
    CausalPolicy ιZ ιU ιD :=
  fun t ↦ match t with
    | 0 => fun _ _ _ ↦ u₀
    | t + 1 => fun zHist uHist dHist ↦
      ν (dHist 0) t (Fin.tail zHist) (Fin.tail uHist) (Fin.tail dHist)

theorem consCausalPolicy_def (u₀ : ιU → ℝ) (ν : (ιD → ℝ) → CausalPolicy ιZ ιU ιD) :
    consCausalPolicy u₀ ν = fun t ↦ match t with
      | 0 => fun _ _ _ ↦ u₀
      | t + 1 => fun zHist uHist dHist ↦
        ν (dHist 0) t (Fin.tail zHist) (Fin.tail uHist) (Fin.tail dHist) := rfl

/-- Extracts the continuation causal policy after observing initial state `z₀`, initial action
`u₀`, and initial disturbance `d₀`. -/
def tailCausalPolicy (z₀ : ιZ → ℝ) (u₀ : ιU → ℝ) (d₀ : ιD → ℝ) (μ : CausalPolicy ιZ ιU ιD) :
    CausalPolicy ιZ ιU ιD :=
  fun t zHist uHist dHist ↦
    μ (t + 1) (Fin.cons z₀ zHist) (Fin.cons u₀ uHist) (Fin.cons d₀ dHist)

theorem tailCausalPolicy_def (z₀ : ιZ → ℝ) (u₀ : ιU → ℝ) (d₀ : ιD → ℝ)
    (μ : CausalPolicy ιZ ιU ιD) :
    tailCausalPolicy z₀ u₀ d₀ μ = fun t zHist uHist dHist ↦
      μ (t + 1) (Fin.cons z₀ zHist) (Fin.cons u₀ uHist) (Fin.cons d₀ dHist) := rfl

@[simp] private lemma tailCausalPolicy_consCausalPolicy (z₀ : ιZ → ℝ) (u₀ : ιU → ℝ) (d₀ : ιD → ℝ)
    (ν : (ιD → ℝ) → CausalPolicy ιZ ιU ιD) :
    tailCausalPolicy z₀ u₀ d₀ (consCausalPolicy u₀ ν) = ν d₀ := by
  funext t zHist uHist dHist
  simp [tailCausalPolicy, consCausalPolicy]

end PolicySplit

section FiniteHorizonDP

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD] [DecidableEq ιD]

private lemma principalControl_zero_eq (P : PrincipalProblem ιZ ιU ιD)
    (μ : CausalPolicy ιZ ιU ιD) (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) :
    principalControl P μ z₀ d 0 = μ 0 (fun _ ↦ z₀) Fin.elim0 Fin.elim0 := by
  rw [principalControl_eq]
  congr 1
  · funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact principalState_zero P μ z₀ d
  · funext i; exact Fin.elim0 i
  · funext i; exact Fin.elim0 i

private lemma principalTrajectory_succ_eq_tail (P : PrincipalProblem ιZ ιU ιD)
    (μ : CausalPolicy ιZ ιU ιD) (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) :
    let u₀ := μ 0 (fun _ ↦ z₀) Fin.elim0 Fin.elim0
    let z₁ := P.Ahat *ᵥ z₀ + P.Bhat *ᵥ u₀ + P.Ghat *ᵥ d 0
    let μ' := tailCausalPolicy z₀ u₀ (d 0) μ
    let d' := fun t ↦ d (t + 1)
    ∀ t : ℕ,
      (∀ s ≤ t, principalState P μ z₀ d (s + 1) = principalState P μ' z₁ d' s) ∧
        (∀ s < t, principalControl P μ z₀ d (s + 1) = principalControl P μ' z₁ d' s) := by
  intro u₀ z₁ μ' d' t
  induction t with
  | zero =>
    refine ⟨fun s hs ↦ ?_, fun _ hs ↦ absurd hs (Nat.not_lt_zero _)⟩
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    rw [principalState_succ, principalState_zero, principalControl_zero_eq, principalState_zero]
  | succ t ih =>
    obtain ⟨hz_le, hu_lt⟩ := ih
    have hu_t : principalControl P μ z₀ d (t + 1) = principalControl P μ' z₁ d' t := by
      rw [principalControl_eq P μ z₀ d (t + 1), principalControl_eq P μ' z₁ d' t]
      dsimp only [μ', tailCausalPolicy]
      congr 1
      · funext k
        refine Fin.cases ?_ (fun i ↦ ?_) k
        · exact principalState_zero P μ z₀ d
        · exact hz_le i.1 (Nat.lt_succ_iff.mp i.2)
      · funext k
        refine Fin.cases ?_ (fun i ↦ ?_) k
        · exact principalControl_zero_eq P μ z₀ d
        · exact hu_lt i.1 i.2
      · funext k
        exact Fin.cases rfl (fun _ ↦ rfl) k
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
    · rcases Nat.of_le_succ hs with h | rfl
      · exact hz_le s h
      · rw [principalState_succ P μ z₀ d (t + 1), principalState_succ P μ' z₁ d' t,
          hz_le t le_rfl, hu_t]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | rfl
      · exact hu_lt s h
      · exact hu_t

private lemma principalState_succ_eq_tail (P : PrincipalProblem ιZ ιU ιD)
    (μ : CausalPolicy ιZ ιU ιD) (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) :
    let u₀ := μ 0 (fun _ ↦ z₀) Fin.elim0 Fin.elim0
    principalState P μ z₀ d (t + 1) =
      principalState P (tailCausalPolicy z₀ u₀ (d 0) μ)
        (P.Ahat *ᵥ z₀ + P.Bhat *ᵥ u₀ + P.Ghat *ᵥ d 0) (fun s ↦ d (s + 1)) t :=
  (principalTrajectory_succ_eq_tail P μ z₀ d t).1 t le_rfl

private lemma principalCost_succ_eq_tail (P : PrincipalProblem ιZ ιU ιD)
    (μ : CausalPolicy ιZ ιU ιD) (z₀ : ιZ → ℝ)
    (H : Matrix ((ιZ ⊕ ιU) ⊕ ιD) ((ιZ ⊕ ιU) ⊕ ιD) ℝ) (d : ℕ → ιD → ℝ) (N : ℕ) :
    let u₀ := μ 0 (fun _ ↦ z₀) Fin.elim0 Fin.elim0
    principalCost P μ z₀ H d (N + 1) =
      quadForm₃ H z₀ u₀ (d 0) +
        principalCost P (tailCausalPolicy z₀ u₀ (d 0) μ)
          (P.Ahat *ᵥ z₀ + P.Bhat *ᵥ u₀ + P.Ghat *ᵥ d 0) H (fun s ↦ d (s + 1)) N := by
  intro u₀
  rw [principalCost_def, Finset.sum_range_succ', principalState_zero, principalControl_zero_eq,
    add_comm, principalCost_def]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htraj := principalTrajectory_succ_eq_tail P μ z₀ d N
  have htN : t < N := Finset.mem_range.mp ht
  rw [htraj.1 t (Nat.le_of_lt htN), htraj.2 t htN]

/-- Finite-horizon minimax dynamic programming identity with an arbitrary initial information state
`r₀`. -/
theorem iInf_iSup_valueInit_principalCost_eq_valueIter (P : PrincipalProblem ιZ ιU ιD)
    (N : ℕ) (z₀ : ιZ → ℝ) (r₀ : P.M → ℝ) :
    (⨅ μ : CausalPolicy ιZ ιU ιD, ⨆ d : ℕ → ιD → ℝ,
      valueInit P (principalState P μ z₀ d N) (fun H ↦ r₀ H + principalCost P μ z₀ H.1 d N)) =
      valueIter P N z₀ r₀ := by
  induction N generalizing z₀ r₀ with
  | zero =>
    have hpol : Nonempty (CausalPolicy ιZ ιU ιD) := ⟨fun _ _ _ _ ↦ 0⟩
    have hdist : Nonempty (ℕ → ιD → ℝ) := ⟨0⟩
    simp [principalCost_zero]
  | succ N ih =>
    let Φ : (ιZ → ℝ) → (P.M → ℝ) → CausalPolicy ιZ ιU ιD → (ℕ → ιD → ℝ) → EReal :=
      fun z r μ d ↦ valueInit P (principalState P μ z d N)
        (fun H ↦ r H + principalCost P μ z H.1 d N)
    have hstep : ∀ (μ : CausalPolicy ιZ ιU ιD) (d₀ : ιD → ℝ) (d' : ℕ → ιD → ℝ),
        let u₀ := μ 0 (fun _ ↦ z₀) Fin.elim0 Fin.elim0
        valueInit P (principalState P μ z₀ (dCons d₀ d') (N + 1))
          (fun H ↦ r₀ H + principalCost P μ z₀ H.1 (dCons d₀ d') (N + 1)) =
        Φ (P.Ahat *ᵥ z₀ + P.Bhat *ᵥ u₀ + P.Ghat *ᵥ d₀)
          (infoStep P r₀ z₀ u₀ d₀) (tailCausalPolicy z₀ u₀ d₀ μ) d' := by
      intro μ d₀ d' u₀
      dsimp only [Φ]
      rw [principalState_succ_eq_tail]
      congr 1
      · funext H
        rw [principalCost_succ_eq_tail]
        simp only [dCons, infoStep_apply, add_assoc]
        rfl
    rw [valueIter_succ, bellmanOp_apply]
    simp_rw [bellmanPolicyOp_apply, ← ih]
    change (⨅ μ, ⨆ d, valueInit P (principalState P μ z₀ d (N + 1))
        (fun H ↦ r₀ H + principalCost P μ z₀ H.1 d (N + 1))) =
      ⨅ u₀, ⨆ d₀, ⨅ ν', ⨆ d',
        Φ (P.Ahat *ᵥ z₀ + P.Bhat *ᵥ u₀ + P.Ghat *ᵥ d₀) (infoStep P r₀ z₀ u₀ d₀) ν' d'
    simp_rw [iSup_iInf_eq]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun u₀ ν ↦ ?_
      refine (iInf_le _ (consCausalPolicy u₀ ν)).trans ?_
      rw [← iSup_dCons_eq]
      refine iSup₂_mono fun d₀ d' ↦ ?_
      rw [hstep (consCausalPolicy u₀ ν) d₀ d']
      simp [consCausalPolicy]
    · refine le_iInf fun μ ↦ ?_
      let u₀ := μ 0 (fun _ ↦ z₀) Fin.elim0 Fin.elim0
      let ν : (ιD → ℝ) → CausalPolicy ιZ ιU ιD :=
        fun d₀ ↦ tailCausalPolicy z₀ u₀ d₀ μ
      refine (iInf_le _ u₀).trans ((iInf_le _ ν).trans ?_)
      rw [← iSup_dCons_eq]
      refine iSup₂_mono fun d₀ d' ↦ ?_
      rw [hstep μ d₀ d']

/-- Finite-horizon minimax dynamic programming identity at the zero initial information state:
the `N`-step minimax value of `principalCost` equals `valueIter P N z₀ 0`. -/
theorem iInf_iSup_principalCost_eq_valueIter (P : PrincipalProblem ιZ ιU ιD)
    (N : ℕ) (z₀ : ιZ → ℝ) :
    (⨅ μ : CausalPolicy ιZ ιU ιD, ⨆ (H : P.M) (d : ℕ → ιD → ℝ),
      (principalCost P μ z₀ H.1 d N : EReal)) = valueIter P N z₀ 0 := by
  rw [← iInf_iSup_valueInit_principalCost_eq_valueIter P N z₀ 0]
  refine iInf_congr fun μ ↦ ?_
  rw [iSup_comm]
  refine iSup_congr fun d ↦ ?_
  simp [valueInit_apply]

end FiniteHorizonDP

/-! ## Coercivity, Sup-Norm Lower Semicontinuity, and Minimax Attainment -/

section CoercivityAndLSC

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD] [DecidableEq ιD]

/-- Joint `(ε, δ)` sup-norm lower semicontinuity of an information-state value function
`V(z, r)`. -/
def IsSupLSC (P : PrincipalProblem ιZ ιU ιD) (V : ValueFun P) : Prop :=
  ∀ z₀ r₀ (α : ℝ), (α : EReal) < V z₀ r₀ →
    ∃ δ > 0, ∀ z r, (∀ i, |z i - z₀ i| < δ) → (∀ H : P.M, |r H - r₀ H| < δ) →
      (α : EReal) < V z r

theorem isSupLSC_def (P : PrincipalProblem ιZ ιU ιD) (V : ValueFun P) :
    IsSupLSC P V = ∀ z₀ r₀ (α : ℝ), (α : EReal) < V z₀ r₀ →
      ∃ δ > 0, ∀ z r, (∀ i, |z i - z₀ i| < δ) → (∀ H : P.M, |r H - r₀ H| < δ) →
        (α : EReal) < V z r := rfl

theorem isSupLSC_iff (P : PrincipalProblem ιZ ιU ιD) (V : ValueFun P) :
    IsSupLSC P V ↔ ∀ z₀ r₀ (α : ℝ), (α : EReal) < V z₀ r₀ →
      ∃ δ > 0, ∀ z r, (∀ i, |z i - z₀ i| < δ) → (∀ H : P.M, |r H - r₀ H| < δ) →
        (α : EReal) < V z r := Iff.rfl

/-- The base value function `valueInit P` is sup-norm lower semicontinuous. -/
theorem isSupLSC_valueInit (P : PrincipalProblem ιZ ιU ιD) :
    IsSupLSC P (valueInit P) := by
  intro z₀ r₀ α hα
  rw [valueInit_apply, lt_iSup_iff] at hα
  obtain ⟨H₀, hH₀⟩ := hα
  have hlt : α < r₀ H₀ := EReal.coe_lt_coe_iff.mp hH₀
  refine ⟨r₀ H₀ - α, sub_pos.mpr hlt, fun z r _ hr ↦ ?_⟩
  have hr₀ := (abs_lt.mp (hr H₀)).1
  have hαr : (α : EReal) < (r H₀ : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
  exact hαr.trans_le (le_iSup (fun H : P.M ↦ (r H : EReal)) H₀)

private lemma exists_real_btwn_ereal {x y : EReal} (h : x < y) :
    ∃ c : ℝ, x < (c : EReal) ∧ (c : EReal) < y := by
  cases x with
  | bot =>
    cases y with
    | bot => exact absurd h (lt_irrefl _)
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
    | coe b =>
      exact ⟨b - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact absurd h (not_lt_of_ge le_top)
  | coe a =>
    cases y with
    | bot => exact absurd h (not_lt_of_ge bot_le)
    | top =>
      exact ⟨a + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
    | coe b =>
      have hab : a < b := EReal.coe_lt_coe_iff.mp h
      exact ⟨(a + b) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩

private lemma exists_entry_bound_M (P : PrincipalProblem ιZ ιU ιD) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : P.M, ∀ a b, |H.1 a b| ≤ C := by
  have : CompactSpace P.M := isCompact_iff_compactSpace.mp P.compact_M
  let f : P.M → ℝ := fun H ↦ ∑ a, ∑ b, |H.1 a b|
  have hf : Continuous f := by
    have : ∀ a b, Continuous (fun H : P.M ↦ |H.1 a b|) := fun a b ↦
      continuous_abs.comp
        ((continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val))
    unfold f
    fun_prop
  obtain ⟨B, hB⟩ := (isCompact_range hf).bddAbove
  refine ⟨max B 1, by positivity, fun H a b ↦ ?_⟩
  have h1 : |H.1 a b| ≤ ∑ b', |H.1 a b'| :=
    Finset.single_le_sum (f := fun b' ↦ |H.1 a b'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
  have h2 : ∑ b', |H.1 a b'| ≤ f H :=
    Finset.single_le_sum (f := fun a' ↦ ∑ b', |H.1 a' b'|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
  exact (h1.trans h2).trans ((hB ⟨H, rfl⟩).trans (le_max_left B 1))

private lemma vecQuadForm_sub_bound {κ : Type*} [Fintype κ] {H : Matrix κ κ ℝ} {C : ℝ}
    (hH : ∀ a b, |H a b| ≤ C) (v v₀ : κ → ℝ) :
    |vecQuadForm H v - vecQuadForm H v₀| ≤ C * ∑ a, ∑ b, |v a * v b - v₀ a * v₀ b| := by
  have heq : vecQuadForm H v - vecQuadForm H v₀ =
      ∑ a, ∑ b, H a b * (v a * v b - v₀ a * v₀ b) := by
    simp only [vecQuadForm_def, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [heq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hH a b) (abs_nonneg _)

private lemma exists_step_perturbation (P : PrincipalProblem ιZ ιU ιD) {V : ValueFun P}
    (hV : IsSupLSC P V) (z₀ : ιZ → ℝ) (r₀ : P.M → ℝ) (u₀ : ιU → ℝ) (d₀ : ιD → ℝ)
    {α : ℝ} (hα : (α : EReal) < V (P.Ahat *ᵥ z₀ + P.Bhat *ᵥ u₀ + P.Ghat *ᵥ d₀)
      (infoStep P r₀ z₀ u₀ d₀)) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ z r u,
      (∀ i, |z i - z₀ i| < δ) → (∀ H : P.M, |r H - r₀ H| < δ) → (∀ j, |u j - u₀ j| < δ) →
      (α : EReal) < V (P.Ahat *ᵥ z + P.Bhat *ᵥ u + P.Ghat *ᵥ d₀) (infoStep P r z u d₀) := by
  obtain ⟨ε, hε, hVε⟩ := hV _ _ α hα
  obtain ⟨CM, _, hCM⟩ := exists_entry_bound_M P
  let v : (ιZ → ℝ) × (ιU → ℝ) → ((ιZ ⊕ ιU) ⊕ ιD → ℝ) :=
    fun p ↦ Sum.elim (Sum.elim p.1 p.2) d₀
  have hv_cont : Continuous v := by
    refine continuous_pi fun x ↦ ?_
    rcases x with (iz | iu) | id
    · exact (continuous_apply iz).comp continuous_fst
    · exact (continuous_apply iu).comp continuous_snd
    · exact continuous_const
  let zMap : (ιZ → ℝ) × (ιU → ℝ) → (ιZ → ℝ) :=
    fun p ↦ P.Ahat *ᵥ p.1 + P.Bhat *ᵥ p.2 + P.Ghat *ᵥ d₀
  have hz_cont : Continuous zMap := by
    unfold zMap mulVec dotProduct
    fun_prop
  let qDiff : (ιZ → ℝ) × (ιU → ℝ) → ℝ :=
    fun p ↦ CM * ∑ a, ∑ b, |v p a * v p b - v (z₀, u₀) a * v (z₀, u₀) b|
  have hq_cont : Continuous qDiff := by
    have : ∀ a, Continuous (fun p ↦ v p a) := fun a ↦ (continuous_apply a).comp hv_cont
    unfold qDiff
    fun_prop
  let U : Set ((ιZ → ℝ) × (ιU → ℝ)) :=
    (⋂ i : ιZ, { p | |zMap p i - zMap (z₀, u₀) i| < ε }) ∩ { p | qDiff p < ε / 2 }
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt hq_cont continuous_const)
  have hmem : (z₀, u₀) ∈ U := by
    refine ⟨Set.mem_iInter.mpr fun i ↦ by simp [hε], ?_⟩
    simp only [Set.mem_ofPred_eq, qDiff, sub_self, abs_zero, Finset.sum_const_zero, mul_zero]
    linarith
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨δ₀, hδ₀, hball⟩ := hU_open (z₀, u₀) hmem
  let δ := min (min δ₀ (ε / 2)) 1
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, min_le_right _ _, fun z r u hz hr hu ↦ ?_⟩
  have hδ_lt_δ₀ : δ ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lt_ε2 : δ ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hp_dist : dist (z, u) (z₀, u₀) < δ₀ := by
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_pi_lt_iff hδ₀]
      intro i
      simpa [Real.dist_eq] using (hz i).trans_le hδ_lt_δ₀
    · rw [dist_pi_lt_iff hδ₀]
      intro j
      simpa [Real.dist_eq] using (hu j).trans_le hδ_lt_δ₀
  obtain ⟨hz_ε, hq_ε⟩ := hball hp_dist
  refine hVε _ _ (fun i ↦ Set.mem_iInter.mp hz_ε i) fun H ↦ ?_
  have hqH : |quadForm₃ H.1 z u d₀ - quadForm₃ H.1 z₀ u₀ d₀| ≤ qDiff (z, u) :=
    vecQuadForm_sub_bound (hCM H) (v (z, u)) (v (z₀, u₀))
  have hrH : |r H - r₀ H| < ε / 2 := (hr H).trans_le hδ_lt_ε2
  have hq_lt : qDiff (z, u) < ε / 2 := hq_ε
  have htri : |infoStep P r z u d₀ H - infoStep P r₀ z₀ u₀ d₀ H| ≤
      |r H - r₀ H| + |quadForm₃ H.1 z u d₀ - quadForm₃ H.1 z₀ u₀ d₀| := by
    have : infoStep P r z u d₀ H - infoStep P r₀ z₀ u₀ d₀ H =
        (r H - r₀ H) + (quadForm₃ H.1 z u d₀ - quadForm₃ H.1 z₀ u₀ d₀) := by
      simp only [infoStep_apply]; ring
    rw [this]
    exact abs_add_le _ _
  linarith

/-- For any sup-norm lower semicontinuous `V`, `u ↦ bellmanPolicyOp P u V z r` is lower
semicontinuous on `ιU → ℝ`. -/
theorem lowerSemicontinuous_bellmanPolicyOp (P : PrincipalProblem ιZ ιU ιD) {V : ValueFun P}
    (hV : IsSupLSC P V) (z : ιZ → ℝ) (r : P.M → ℝ) :
    LowerSemicontinuous (fun u : ιU → ℝ ↦ bellmanPolicyOp P u V z r) := by
  simp only [bellmanPolicyOp_apply]
  refine lowerSemicontinuous_iSup fun d₀ u₀ y hy ↦ ?_
  obtain ⟨α, hyα, hα⟩ := exists_real_btwn_ereal hy
  obtain ⟨δ, hδ, _, hpert⟩ := exists_step_perturbation P hV z r u₀ d₀ hα
  filter_upwards [Metric.ball_mem_nhds u₀ hδ] with u hu
  have hu' : ∀ j, |u j - u₀ j| < δ := by
    intro j
    have := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hu) j
    simpa [Real.dist_eq] using this
  exact hyα.trans (hpert z r u (fun _ ↦ by simp [hδ]) (fun _ ↦ by simp [hδ]) hu')

private lemma exists_posDef_quadForm_lower_bound [Nonempty ιU] {Q : Matrix ιU ιU ℝ}
    (hQ : Q.PosDef) :
    ∃ c > 0, ∀ u : ιU → ℝ, c * ‖u‖ ^ 2 ≤ vecQuadForm Q u := by
  have hne : (Metric.sphere (0 : ιU → ℝ) 1).Nonempty := by
    refine ⟨fun _ ↦ 1, ?_⟩
    simp only [Metric.mem_sphere, dist_zero_right]
    refine le_antisymm (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ ↦ by simp) ?_
    obtain ⟨i₀⟩ := ‹Nonempty ιU›
    simp
  have hcomp : IsCompact (Metric.sphere (0 : ιU → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    hcomp.exists_isMinOn hne (continuous_vecQuadForm_vec Q).continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀_mem
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
  have hc_pos : 0 < vecQuadForm Q v₀ := vecQuadForm_pos_of_posDef hQ hv₀_ne
  refine ⟨vecQuadForm Q v₀, hc_pos, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu; simp
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let w : ιU → ℝ := ‖u‖⁻¹ • u
    have hw_mem : w ∈ Metric.sphere (0 : ιU → ℝ) 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hunorm.ne']
    have hle : vecQuadForm Q v₀ ≤ vecQuadForm Q w := hv₀_min hw_mem
    have hw_eq : vecQuadForm Q w = (‖u‖⁻¹) ^ 2 * vecQuadForm Q u := by
      simp only [w, vecQuadForm_def, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hw_eq] at hle
    have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hunorm
    calc vecQuadForm Q v₀ * ‖u‖ ^ 2
        ≤ ((‖u‖⁻¹) ^ 2 * vecQuadForm Q u) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle hsq.le
      _ = vecQuadForm Q u := by
          field_simp [hunorm.ne']

private lemma exists_coercivity_radius (P : PrincipalProblem ιZ ιU ιD)
    (z₀ : ιZ → ℝ) (r₀ : P.M → ℝ) (M : ℝ) :
    ∃ R ≥ 0, ∀ z r u,
      (∀ i, |z i - z₀ i| ≤ 1) → (∀ H : P.M, |r H - r₀ H| ≤ 1) →
      (∃ j, R < |u j|) →
      (M : EReal) < bellmanPolicyOp P u (valueInit P) z r := by
  by_cases hU : Nonempty ιU
  · obtain ⟨H₀_mat, hH₀_mem⟩ := P.nonempty_M
    let H₀ : P.M := ⟨H₀_mat, hH₀_mem⟩
    have hH₀ : IsAdmissibleHessian H₀.1 := P.admissible_M H₀.1 hH₀_mem
    let S := schurComplementDD H₀.1
    obtain ⟨c, hc_pos, hc_quad⟩ := exists_posDef_quadForm_lower_bound hH₀.schur_uu_posDef
    let L : (ιZ → ℝ) × (ιU → ℝ) → ℝ :=
      fun p ↦ p.1 ⬝ᵥ (S.toBlocks₁₂ *ᵥ p.2) + p.2 ⬝ᵥ (S.toBlocks₂₁ *ᵥ p.1)
    have hL_cont : Continuous L := by
      unfold L mulVec dotProduct
      fun_prop
    let B : Set ((ιZ → ℝ) × (ιU → ℝ)) :=
      Metric.closedBall z₀ 1 ×ˢ Metric.closedBall (0 : ιU → ℝ) 1
    have hB_comp : IsCompact B := (isCompact_closedBall z₀ 1).prod (isCompact_closedBall 0 1)
    obtain ⟨K₀, hK₀⟩ := (hB_comp.image (continuous_abs.comp hL_cont)).bddAbove
    let K := max K₀ 0
    have hK_nonneg : 0 ≤ K := le_max_right K₀ 0
    let R := max 1 ((K + 1) / c + max 0 (M - r₀ H₀ + 2))
    have hR_nonneg : 0 ≤ R := by positivity
    refine ⟨R, hR_nonneg, fun z r u hz hr ⟨j₀, hj₀⟩ ↦ ?_⟩
    have hunorm_gt : R < ‖u‖ := hj₀.trans_le (norm_le_pi_norm u j₀)
    have hunorm_ge1 : 1 ≤ ‖u‖ := (le_max_left _ _).trans hunorm_gt.le
    have hunorm_pos : 0 < ‖u‖ := zero_lt_one.trans_le hunorm_ge1
    let w : ιU → ℝ := ‖u‖⁻¹ • u
    have hmem_B : (z, w) ∈ B := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
        intro i; simpa [Real.dist_eq] using hz i
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hunorm_pos), inv_mul_cancel₀ hunorm_pos.ne']
    have hLw_le : |L (z, w)| ≤ K :=
      (hK₀ ⟨(z, w), hmem_B, rfl⟩).trans (le_max_left K₀ 0)
    have hLu_eq : L (z, u) = ‖u‖ * L (z, w) := by
      simp only [L, w, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      field_simp [hunorm_pos.ne']
    have hLu_ge : -K * ‖u‖ ≤ L (z, u) := by
      have : |L (z, u)| ≤ ‖u‖ * K := by
        rw [hLu_eq, abs_mul, abs_of_pos hunorm_pos]
        exact mul_le_mul_of_nonneg_left hLw_le hunorm_pos.le
      linarith [(neg_le_of_abs_le this)]
    have hzz_nonneg : 0 ≤ z ⬝ᵥ (S.toBlocks₁₁ *ᵥ z) := by
      have hpsd := vecQuadForm_nonneg_of_posSemidef hH₀.schur_posSemidef (Sum.elim z 0)
      have heq : vecQuadForm S (Sum.elim z 0) = z ⬝ᵥ (S.toBlocks₁₁ *ᵥ z) := by
        have hS : S = fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ :=
          (fromBlocks_toBlocks S).symm
        conv_lhs => rw [vecQuadForm_def, hS, fromBlocks_mulVec]
        simp [dotProduct, Fintype.sum_sum_type]
      linarith
    have hS_decomp : vecQuadForm S (Sum.elim z u) =
        z ⬝ᵥ (S.toBlocks₁₁ *ᵥ z) + L (z, u) + vecQuadForm S.toBlocks₂₂ u := by
      have hS : S = fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ :=
        (fromBlocks_toBlocks S).symm
      have helim : ∀ (x₁ x₂ : ιZ → ℝ) (y₁ y₂ : ιU → ℝ),
          Sum.elim x₁ y₁ ⬝ᵥ Sum.elim x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := fun x₁ x₂ y₁ y₂ ↦ by
        simp [dotProduct, Fintype.sum_sum_type]
      conv_lhs => rw [vecQuadForm_def, hS, fromBlocks_mulVec, helim]
      simp only [L, vecQuadForm_def, dotProduct_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
      ring
    have hS_lower : ‖u‖ * (c * ‖u‖ - K) ≤ vecQuadForm S (Sum.elim z u) := by
      have huu := hc_quad u
      nlinarith
    have hR_bound : (K + 1) / c + max 0 (M - r₀ H₀ + 2) < ‖u‖ :=
      (le_max_right _ _).trans_lt hunorm_gt
    have hc_factor : 1 ≤ c * ‖u‖ - K := by
      have h1 : (K + 1) / c ≤ ‖u‖ := by
        linarith [le_max_left 0 (M - r₀ H₀ + 2)]
      have h2 : K + 1 ≤ ‖u‖ * c := (div_le_iff₀ hc_pos).mp h1
      linarith
    have hquad_gt : M - r₀ H₀ + 2 < vecQuadForm S (Sum.elim z u) := by
      have hpos_div : 0 ≤ (K + 1) / c := by positivity
      have hu_gt : M - r₀ H₀ + 2 < ‖u‖ := by
        linarith [le_max_right 0 (M - r₀ H₀ + 2)]
      nlinarith
    have hrH₀ : r₀ H₀ - 1 ≤ r H₀ := by linarith [(abs_le.mp (hr H₀)).1]
    let dStar : ιD → ℝ := -(H₀.1.toBlocks₂₂⁻¹ *ᵥ (H₀.1.toBlocks₂₁ *ᵥ Sum.elim z u))
    have hdStar : quadForm₃ H₀.1 z u dStar = vecQuadForm S (Sum.elim z u) :=
      quadForm₃_at_argmaxD hH₀ z u
    have hM_lt : (M : EReal) < ((r H₀ + quadForm₃ H₀.1 z u dStar : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    exact hM_lt.trans_le
      ((le_iSup (fun H : P.M ↦ (infoStep P r z u dStar H : EReal)) H₀).trans
        (le_iSup (fun d : ιD → ℝ ↦
          valueInit P (P.Ahat *ᵥ z + P.Bhat *ᵥ u + P.Ghat *ᵥ d) (infoStep P r z u d)) dStar))
  · have : IsEmpty ιU := not_nonempty_iff.mp hU
    exact ⟨0, le_rfl, fun _ _ _ _ _ ⟨j, _⟩ ↦ isEmptyElim j⟩

private lemma exists_isMinOn_ereal {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) {f : X → EReal} (hf : LowerSemicontinuous f) :
    ∃ x₀ ∈ K, ∀ x ∈ K, f x₀ ≤ f x := by
  let m : EReal := ⨅ x ∈ K, f x
  suffices ∃ x₀ ∈ K, f x₀ ≤ m by
    obtain ⟨x₀, hx₀, hle⟩ := this
    exact ⟨x₀, hx₀, fun x hx ↦ hle.trans (iInf₂_le x hx)⟩
  by_contra! hlt
  have hbtwn : ∀ b : K, ∃ c : ℝ, m < (c : EReal) ∧ (c : EReal) < f b.1 :=
    fun b ↦ exists_real_btwn_ereal (hlt b.1 b.2)
  let cFn : K → ℝ := fun b ↦ (hbtwn b).choose
  have hc_gt : ∀ b : K, m < (cFn b : EReal) := fun b ↦ (hbtwn b).choose_spec.1
  have hc_lt : ∀ b : K, (cFn b : EReal) < f b.1 := fun b ↦ (hbtwn b).choose_spec.2
  have hopen : ∀ b : K, IsOpen (f ⁻¹' Set.Ioi (cFn b : EReal)) :=
    fun b ↦ hf.isOpen_preimage _
  have hcov : K ⊆ ⋃ b : K, f ⁻¹' Set.Ioi (cFn b : EReal) :=
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hc_lt ⟨x, hx⟩⟩
  obtain ⟨t, ht_cov⟩ := hK_comp.elim_finite_subcover _ hopen hcov
  obtain ⟨y₀, hy₀⟩ := hK_ne
  obtain ⟨b₀, hb₀_mem, _⟩ := Set.mem_iUnion₂.mp (ht_cov hy₀)
  let cMin : EReal := t.inf' ⟨b₀, hb₀_mem⟩ (fun b ↦ (cFn b : EReal))
  have hm_lt : m < cMin := (Finset.lt_inf'_iff _).mpr fun b _ ↦ hc_gt b
  have hc_le_m : cMin ≤ m := by
    refine le_iInf₂ fun x hx ↦ ?_
    obtain ⟨b, hb_t, hxb⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    exact (Finset.inf'_le _ hb_t).trans (Set.mem_Ioi.mp hxb).le
  exact hm_lt.not_ge hc_le_m

private lemma not_mem_closedBall_zero_iff {R : ℝ} (hR : 0 ≤ R) (u : ιU → ℝ) :
    u ∉ Metric.closedBall (0 : ιU → ℝ) R ↔ ∃ j, R < |u j| := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  simp only [Real.norm_eq_abs]
  push Not
  rfl

/-- The minimax Bellman operator preserves sup-norm lower semicontinuity on functions dominating
`valueInit P`. -/
theorem isSupLSC_bellmanOp (P : PrincipalProblem ιZ ιU ιD) {V : ValueFun P}
    (hV : IsSupLSC P V) (hV₀ : valueInit P ≤ V) :
    IsSupLSC P (bellmanOp P V) := by
  intro z₀ r₀ α hα
  obtain ⟨α₀, hα_lt₀, hα₀_lt⟩ := exists_real_btwn_ereal hα
  let α' := min α₀ (α + 1)
  have hα_lt : α < α' := lt_min (EReal.coe_lt_coe_iff.mp hα_lt₀) (by linarith)
  have hα'_lt_op : (α' : EReal) < bellmanOp P V z₀ r₀ :=
    (EReal.coe_le_coe_iff.mpr (min_le_left _ _)).trans_lt hα₀_lt
  have hα'_le_succ : α' ≤ α + 1 := min_le_right _ _
  obtain ⟨R, hR_nonneg, hcoerc⟩ := exists_coercivity_radius P z₀ r₀ (α + 1)
  let KR : Set (ιU → ℝ) := Metric.closedBall 0 R
  have hKR_comp : IsCompact KR := isCompact_closedBall 0 R
  have hlocal : ∀ b : KR, ∃ δ > 0, δ ≤ 1 ∧ ∀ z r u,
      (∀ i, |z i - z₀ i| < δ) → (∀ H : P.M, |r H - r₀ H| < δ) → (∀ j, |u j - b.1 j| < δ) →
      (α' : EReal) < bellmanPolicyOp P u V z r := by
    intro b
    have hb_lt : (α' : EReal) < bellmanPolicyOp P b.1 V z₀ r₀ :=
      hα'_lt_op.trans_le (iInf_le _ b.1)
    rw [bellmanPolicyOp_apply, lt_iSup_iff] at hb_lt
    obtain ⟨d₀, hd₀⟩ := hb_lt
    obtain ⟨δ, hδ, hδ1, hpert⟩ := exists_step_perturbation P hV z₀ r₀ b.1 d₀ hd₀
    exact ⟨δ, hδ, hδ1, fun z r u hz hr hu ↦
      (hpert z r u hz hr hu).trans_le
        (le_iSup (fun d : ιD → ℝ ↦
          V (P.Ahat *ᵥ z + P.Bhat *ᵥ u + P.Ghat *ᵥ d) (infoStep P r z u d)) d₀)⟩
  let δFn : KR → ℝ := fun b ↦ (hlocal b).choose
  have hδ_pos : ∀ b : KR, 0 < δFn b := fun b ↦ (hlocal b).choose_spec.1
  have hδ_spec : ∀ b : KR, ∀ z r u,
      (∀ i, |z i - z₀ i| < δFn b) → (∀ H : P.M, |r H - r₀ H| < δFn b) →
      (∀ j, |u j - b.1 j| < δFn b) →
      (α' : EReal) < bellmanPolicyOp P u V z r :=
    fun b ↦ (hlocal b).choose_spec.2.2
  let U : KR → Set (ιU → ℝ) := fun b ↦ ⋂ j : ιU, { u | |u j - b.1 j| < δFn b }
  have hU_open : ∀ b : KR, IsOpen (U b) :=
    fun b ↦ isOpen_iInter_of_finite fun j ↦ isOpen_lt (by fun_prop) continuous_const
  have hcov : KR ⊆ ⋃ b : KR, U b :=
    fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Set.mem_iInter.mpr fun _ ↦ by simp [hδ_pos ⟨u, hu⟩]⟩
  obtain ⟨t, ht_cov⟩ := hKR_comp.elim_finite_subcover U hU_open hcov
  have h0_mem : (0 : ιU → ℝ) ∈ KR := Metric.mem_closedBall_self hR_nonneg
  obtain ⟨b₀, hb₀_mem, _⟩ := Set.mem_iUnion₂.mp (ht_cov h0_mem)
  let δ : ℝ := min 1 (t.inf' ⟨b₀, hb₀_mem⟩ δFn)
  have hδ_gt : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun b _ ↦ hδ_pos b)
  refine ⟨δ, hδ_gt, fun z r hz hr ↦ ?_⟩
  refine (EReal.coe_lt_coe_iff.mpr hα_lt).trans_le (le_iInf fun u ↦ ?_)
  by_cases hu : u ∈ KR
  · obtain ⟨b, hb_t, hub⟩ := Set.mem_iUnion₂.mp (ht_cov hu)
    have hδ_le_b : δ ≤ δFn b := (min_le_right _ _).trans (Finset.inf'_le δFn hb_t)
    exact (hδ_spec b z r u
      (fun i ↦ (hz i).trans_le hδ_le_b)
      (fun H ↦ (hr H).trans_le hδ_le_b)
      (fun j ↦ Set.mem_iInter.mp hub j)).le
  · have hu_out : ∃ j, R < |u j| := (not_mem_closedBall_zero_iff hR_nonneg u).mp hu
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hgt := hcoerc z r u
      (fun i ↦ ((hz i).trans_le hδ_le1).le)
      (fun H ↦ ((hr H).trans_le hδ_le1).le)
      hu_out
    exact (EReal.coe_le_coe_iff.mpr hα'_le_succ).trans
      (hgt.le.trans (bellmanPolicyOp_mono P u hV₀ z r))

/-- Iterates `(bellmanOp P)^[k] V` preserve sup-norm lower semicontinuity when `valueInit P ≤ V`. -/
theorem isSupLSC_bellmanOp_iterate (P : PrincipalProblem ιZ ιU ιD) {V : ValueFun P}
    (hV : IsSupLSC P V) (hV₀ : valueInit P ≤ V) (k : ℕ) :
    IsSupLSC P ((bellmanOp P)^[k] V) := by
  induction k with
  | zero => exact hV
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isSupLSC_bellmanOp P ih (valueInit_le_bellmanOp_iterate P hV₀ k)

/-- Every value iterate `valueIter P k` is sup-norm lower semicontinuous. -/
theorem isSupLSC_valueIter (P : PrincipalProblem ιZ ιU ιD) (k : ℕ) :
    IsSupLSC P (valueIter P k) := by
  induction k with
  | zero => exact isSupLSC_valueInit P
  | succ k ih => exact isSupLSC_bellmanOp P ih (valueInit_le_valueIter P k)

/-- The limit value function `valueLimit P` is sup-norm lower semicontinuous. -/
theorem isSupLSC_valueLimit (P : PrincipalProblem ιZ ιU ιD) :
    IsSupLSC P (valueLimit P) := by
  intro z₀ r₀ α hα
  rw [valueLimit_apply, lt_iSup_iff] at hα
  obtain ⟨k, hk⟩ := hα
  obtain ⟨δ, hδ, hpert⟩ := isSupLSC_valueIter P k z₀ r₀ α hk
  exact ⟨δ, hδ, fun z r hz hr ↦ (hpert z r hz hr).trans_le (valueIter_le_valueLimit P k z r)⟩

/-- Exact attainment of the control infimum in `bellmanOp P V z r` for any sup-norm lower
semicontinuous value function `V` dominating `valueInit P`. -/
theorem exists_bellmanPolicyOp_eq_bellmanOp (P : PrincipalProblem ιZ ιU ιD) {V : ValueFun P}
    (hV : IsSupLSC P V) (hV₀ : valueInit P ≤ V) (z : ιZ → ℝ) (r : P.M → ℝ) :
    ∃ u : ιU → ℝ, bellmanPolicyOp P u V z r = bellmanOp P V z r := by
  by_cases htop : bellmanOp P V z r = ⊤
  · refine ⟨0, le_antisymm ?_ (iInf_le _ 0)⟩
    rw [htop]
    exact le_top
  · have hlt_top : bellmanOp P V z r < ⊤ := lt_top_iff_ne_top.mpr htop
    rw [bellmanOp_apply, iInf_lt_iff] at hlt_top
    obtain ⟨u₁, hu₁_top⟩ := hlt_top
    have hu₁_bot : ⊥ < bellmanPolicyOp P u₁ V z r :=
      (valueInit_gt_bot P z r).trans_le
        ((valueInit_le_bellmanPolicyOp P u₁ z r).trans (bellmanPolicyOp_mono P u₁ hV₀ z r))
    let M : ℝ := (bellmanPolicyOp P u₁ V z r).toReal
    have hM_eq : (M : EReal) = bellmanPolicyOp P u₁ V z r :=
      EReal.coe_toReal hu₁_top.ne hu₁_bot.ne'
    obtain ⟨R, hR_nonneg, hcoerc⟩ := exists_coercivity_radius P z r M
    let KR : Set (ιU → ℝ) := Metric.closedBall 0 R
    have hKR_comp : IsCompact KR := isCompact_closedBall 0 R
    have hu₁_KR : u₁ ∈ KR := by
      by_contra hu₁_out
      have hu_out := (not_mem_closedBall_zero_iff hR_nonneg u₁).mp hu₁_out
      have hgt := (hcoerc z r u₁ (fun _ ↦ by simp) (fun _ ↦ by simp) hu_out).trans_le
        (bellmanPolicyOp_mono P u₁ hV₀ z r)
      exact hgt.ne hM_eq
    obtain ⟨uStar, _, huStar_min⟩ :=
      exists_isMinOn_ereal hKR_comp ⟨u₁, hu₁_KR⟩ (lowerSemicontinuous_bellmanPolicyOp P hV z r)
    refine ⟨uStar, le_antisymm ?_ (iInf_le _ uStar)⟩
    refine le_iInf fun u ↦ ?_
    by_cases hu : u ∈ KR
    · exact huStar_min u hu
    · have hu_out := (not_mem_closedBall_zero_iff hR_nonneg u).mp hu
      have hgt := (hcoerc z r u (fun _ ↦ by simp) (fun _ ↦ by simp) hu_out).trans_le
        (bellmanPolicyOp_mono P u hV₀ z r)
      exact (huStar_min u₁ hu₁_KR).trans (hM_eq.symm.le.trans hgt.le)

/-- Pointwise fixed-point equation `bellmanOp P (valueLimit P) z r = valueLimit P z r`. -/
theorem bellmanOp_valueLimit_eq (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) (r : P.M → ℝ) :
    bellmanOp P (valueLimit P) z r = valueLimit P z r := by
  refine le_antisymm ?_ ?_
  · by_cases htop : valueLimit P z r = ⊤
    · rw [htop]
      exact le_top
    · have hlt_top : valueLimit P z r < ⊤ := lt_top_iff_ne_top.mpr htop
      have hgt_bot : ⊥ < valueLimit P z r := valueLimit_gt_bot P z r
      let M : ℝ := (valueLimit P z r).toReal
      have hM_eq : (M : EReal) = valueLimit P z r :=
        EReal.coe_toReal hlt_top.ne hgt_bot.ne'
      obtain ⟨R, hR_nonneg, hcoerc⟩ := exists_coercivity_radius P z r M
      let KR : Set (ιU → ℝ) := Metric.closedBall 0 R
      have hKR_comp : IsCompact KR := isCompact_closedBall 0 R
      let T : ℕ → Set (ιU → ℝ) :=
        fun k ↦ (fun u ↦ bellmanPolicyOp P u (valueIter P k) z r) ⁻¹' Set.Iic (M : EReal)
      have hT_closed : ∀ k, IsClosed (T k) := fun k ↦
        (lowerSemicontinuous_bellmanPolicyOp P (isSupLSC_valueIter P k) z r).isClosed_preimage _
      have hT_anti : ∀ k, T (k + 1) ⊆ T k := fun k u hu ↦
        (bellmanPolicyOp_mono P u (valueIter_le_succ P k) z r).trans hu
      have hT_ne : ∀ k, (T k).Nonempty := by
        intro k
        obtain ⟨u, hu⟩ := exists_bellmanPolicyOp_eq_bellmanOp P
          (isSupLSC_valueIter P k) (valueInit_le_valueIter P k) z r
        refine ⟨u, ?_⟩
        change bellmanPolicyOp P u (valueIter P k) z r ≤ (M : EReal)
        rw [hu, ← valueIter_succ, hM_eq]
        exact valueIter_le_valueLimit P (k + 1) z r
      have hT0_sub : T 0 ⊆ KR := by
        intro u hu
        by_contra hu_out
        have hu_ex := (not_mem_closedBall_zero_iff hR_nonneg u).mp hu_out
        have hgt := hcoerc z r u (fun _ ↦ by simp) (fun _ ↦ by simp) hu_ex
        exact hgt.not_ge hu
      have hT0_comp : IsCompact (T 0) := hKR_comp.of_isClosed_subset (hT_closed 0) hT0_sub
      obtain ⟨uStar, huStar⟩ :=
        IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          T hT_anti hT_ne hT0_comp hT_closed
      have hcomm : bellmanPolicyOp P uStar (valueLimit P) z r =
          ⨆ k : ℕ, bellmanPolicyOp P uStar (valueIter P k) z r := by
        simp only [bellmanPolicyOp_apply, valueLimit_apply]
        exact iSup_comm
      refine (iInf_le _ uStar).trans ?_
      rw [hcomm, ← hM_eq]
      exact iSup_le fun k ↦ Set.mem_iInter.mp huStar k
  · refine iSup_le fun k ↦ ?_
    exact (valueIter_le_succ P k z r).trans
      (bellmanOp_mono P (valueIter_le_valueLimit P k) z r)

/-- The limit value function `valueLimit P` is a fixed point of `bellmanOp P`. -/
theorem bellmanOp_valueLimit (P : PrincipalProblem ιZ ιU ιD) :
    bellmanOp P (valueLimit P) = valueLimit P := by
  funext z r
  exact bellmanOp_valueLimit_eq P z r

/-- Stationary optimal feedback law `η_⋆(z, r)` attaining the control infimum in
`bellmanOp P (valueLimit P) z r`. -/
noncomputable def optimalFeedbackLaw (P : PrincipalProblem ιZ ιU ιD)
    (z : ιZ → ℝ) (r : P.M → ℝ) : ιU → ℝ :=
  (exists_bellmanPolicyOp_eq_bellmanOp P (isSupLSC_valueLimit P) (valueInit_le_valueLimit P)
    z r).choose

theorem optimalFeedbackLaw_def (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) (r : P.M → ℝ) :
    optimalFeedbackLaw P z r =
      (exists_bellmanPolicyOp_eq_bellmanOp P (isSupLSC_valueLimit P) (valueInit_le_valueLimit P)
        z r).choose := rfl

/-- The feedback law `optimalFeedbackLaw P` attains `bellmanOp P (valueLimit P) z r`. -/
theorem bellmanPolicyOp_optimalFeedbackLaw (P : PrincipalProblem ιZ ιU ιD)
    (z : ιZ → ℝ) (r : P.M → ℝ) :
    bellmanPolicyOp P (optimalFeedbackLaw P z r) (valueLimit P) z r =
      bellmanOp P (valueLimit P) z r :=
  (exists_bellmanPolicyOp_eq_bellmanOp P (isSupLSC_valueLimit P) (valueInit_le_valueLimit P)
    z r).choose_spec

/-- Applying `bellmanPolicyOp` along `optimalFeedbackLaw P` reproduces `valueLimit P`. -/
theorem bellmanPolicyOp_optimalFeedbackLaw_eq_valueLimit (P : PrincipalProblem ιZ ιU ιD)
    (z : ιZ → ℝ) (r : P.M → ℝ) :
    bellmanPolicyOp P (optimalFeedbackLaw P z r) (valueLimit P) z r = valueLimit P z r :=
  (bellmanPolicyOp_optimalFeedbackLaw P z r).trans (bellmanOp_valueLimit_eq P z r)

end CoercivityAndLSC

/-! ## Dynamic Programming Theorem for the Principal Problem -/

section KnownDynamicsTheorem

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD] [DecidableEq ιD]

/-- Pointwise convergence of value iteration `valueIter P k z r` to `valueLimit P z r` in
`EReal`. -/
theorem tendsto_valueIter (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) (r : P.M → ℝ) :
    Tendsto (fun k ↦ valueIter P k z r) atTop (𝓝 (valueLimit P z r)) :=
  tendsto_atTop_iSup fun _ _ hk ↦ monotone_valueIter P hk z r

/-- Finiteness of `valueLimit P z r` is equivalent to uniform real boundedness of the sequence
`k ↦ valueIter P k z r`. -/
theorem valueLimit_lt_top_iff_bddAbove (P : PrincipalProblem ιZ ιU ιD) (z : ιZ → ℝ) (r : P.M → ℝ) :
    valueLimit P z r < ⊤ ↔ ∃ B : ℝ, ∀ k, valueIter P k z r ≤ (B : EReal) := by
  refine ⟨fun h ↦ ?_, fun ⟨B, hB⟩ ↦ ?_⟩
  · have hbot : ⊥ < valueLimit P z r := valueLimit_gt_bot P z r
    refine ⟨(valueLimit P z r).toReal, fun k ↦ ?_⟩
    rw [EReal.coe_toReal h.ne hbot.ne']
    exact valueIter_le_valueLimit P k z r
  · exact (iSup_le hB).trans_lt (EReal.coe_lt_top B)

/-- Value iteration at `(z, r)` converges to a finite real limit if and only if
`valueLimit P z r < ⊤`. -/
theorem exists_tendsto_valueIter_iff_lt_top (P : PrincipalProblem ιZ ιU ιD)
    (z : ιZ → ℝ) (r : P.M → ℝ) :
    (∃ L : ℝ, Tendsto (fun k ↦ valueIter P k z r) atTop (𝓝 (L : EReal))) ↔
      valueLimit P z r < ⊤ := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, fun h ↦ ?_⟩
  · have heq : valueLimit P z r = (L : EReal) :=
      tendsto_nhds_unique (tendsto_valueIter P z r) hL
    rw [heq]
    exact EReal.coe_lt_top L
  · have hbot : ⊥ < valueLimit P z r := valueLimit_gt_bot P z r
    refine ⟨(valueLimit P z r).toReal, ?_⟩
    rw [EReal.coe_toReal h.ne hbot.ne']
    exact tendsto_valueIter P z r

/-- Value iteration at `(z, r)` converges to a finite real limit if and only if it is bounded
above by a real constant. -/
theorem exists_tendsto_valueIter_iff_bddAbove (P : PrincipalProblem ιZ ιU ιD)
    (z : ιZ → ℝ) (r : P.M → ℝ) :
    (∃ L : ℝ, Tendsto (fun k ↦ valueIter P k z r) atTop (𝓝 (L : EReal))) ↔
      (∃ B : ℝ, ∀ k, valueIter P k z r ≤ (B : EReal)) :=
  (exists_tendsto_valueIter_iff_lt_top P z r).trans (valueLimit_lt_top_iff_bddAbove P z r)

/-- Any stationary feedback law `η` satisfying `bellmanPolicyOp P (η z r) V z r ≤ V z r` on bounded
information states with `valueInit P ≤ V` achieves infinite-horizon cost at most `V z₀ 0`. -/
theorem principalWorstCost_feedbackCausalPolicy_le (P : PrincipalProblem ιZ ιU ιD)
    (η : (ιZ → ℝ) → (P.M → ℝ) → (ιU → ℝ)) {V : ValueFun P}
    (hV₀ : valueInit P ≤ V)
    (hstep : ∀ z r, BoundedInfo r → bellmanPolicyOp P (η z r) V z r ≤ V z r)
    (z₀ : ιZ → ℝ) :
    principalWorstCost P (feedbackCausalPolicy P (fun _ ↦ η)) z₀ ≤ V z₀ 0 := by
  let μ := feedbackCausalPolicy P (fun _ ↦ η)
  rw [principalWorstCost_def]
  refine iSup₂_le fun H d ↦ iSup_le fun N ↦ ?_
  let zSeq := principalState P μ z₀ d
  let uSeq := principalControl P μ z₀ d
  let rSeq : ℕ → P.M → ℝ := fun t H' ↦ infoState zSeq uSeq d t H'.1
  have hr_bdd : ∀ t, BoundedInfo (rSeq t) := by
    intro t
    induction t with
    | zero =>
      have h0 : rSeq 0 = 0 := by funext H'; simp [rSeq]
      rw [h0]; exact boundedInfo_zero P
    | succ t ih =>
      have heq : rSeq (t + 1) = infoStep P (rSeq t) (zSeq t) (uSeq t) (d t) := by
        funext H'; simp [rSeq, infoStep_apply]
      rw [heq]; exact ih.infoStep (zSeq t) (uSeq t) (d t)
  have htraj : ∀ t, V (zSeq t) (rSeq t) ≤ V z₀ 0 := by
    intro t
    induction t with
    | zero =>
      have hz0 : zSeq 0 = z₀ := principalState_zero P μ z₀ d
      have hr0 : rSeq 0 = 0 := by funext H'; simp [rSeq]
      rw [hz0, hr0]
    | succ t ih =>
      have hz_succ : zSeq (t + 1) = P.Ahat *ᵥ zSeq t + P.Bhat *ᵥ uSeq t + P.Ghat *ᵥ d t :=
        principalState_succ P μ z₀ d t
      have hr_succ : rSeq (t + 1) = infoStep P (rSeq t) (zSeq t) (uSeq t) (d t) := by
        funext H'; simp [rSeq, infoStep_apply]
      have hu_t : uSeq t = η (zSeq t) (rSeq t) :=
        principalControl_feedbackCausalPolicy P (fun _ ↦ η) z₀ d t
      calc V (zSeq (t + 1)) (rSeq (t + 1))
          = V (P.Ahat *ᵥ zSeq t + P.Bhat *ᵥ η (zSeq t) (rSeq t) + P.Ghat *ᵥ d t)
              (infoStep P (rSeq t) (zSeq t) (η (zSeq t) (rSeq t)) (d t)) := by
            rw [hz_succ, hr_succ, hu_t]
        _ ≤ bellmanPolicyOp P (η (zSeq t) (rSeq t)) V (zSeq t) (rSeq t) :=
            le_iSup (fun d' : ιD → ℝ ↦
              V (P.Ahat *ᵥ zSeq t + P.Bhat *ᵥ η (zSeq t) (rSeq t) + P.Ghat *ᵥ d')
                (infoStep P (rSeq t) (zSeq t) (η (zSeq t) (rSeq t)) d')) (d t)
        _ ≤ V (zSeq t) (rSeq t) := hstep (zSeq t) (rSeq t) (hr_bdd t)
        _ ≤ V z₀ 0 := ih
  calc (principalCost P μ z₀ H.1 d N : EReal)
      = (rSeq N H : EReal) := rfl
    _ ≤ valueInit P (zSeq N) (rSeq N) := le_iSup (fun H' : P.M ↦ (rSeq N H' : EReal)) H
    _ ≤ V (zSeq N) (rSeq N) := hV₀ (zSeq N) (rSeq N)
    _ ≤ V z₀ 0 := htraj N

/-- Stationary optimal causal policy induced by `optimalFeedbackLaw P`. -/
noncomputable def optimalCausalPolicy (P : PrincipalProblem ιZ ιU ιD) : CausalPolicy ιZ ιU ιD :=
  feedbackCausalPolicy P (fun _ ↦ optimalFeedbackLaw P)

theorem optimalCausalPolicy_def (P : PrincipalProblem ιZ ιU ιD) :
    optimalCausalPolicy P = feedbackCausalPolicy P (fun _ ↦ optimalFeedbackLaw P) := rfl

private lemma valueLimit_zero_le_principalWorstCost (P : PrincipalProblem ιZ ιU ιD)
    (μ : CausalPolicy ιZ ιU ιD) (z₀ : ιZ → ℝ) :
    valueLimit P z₀ 0 ≤ principalWorstCost P μ z₀ := by
  rw [valueLimit_apply]
  refine iSup_le fun N ↦ ?_
  rw [← iInf_iSup_principalCost_eq_valueIter P N z₀]
  refine (iInf_le _ μ).trans (iSup₂_le fun H d ↦ ?_)
  rw [principalWorstCost_def]
  exact (le_iSup (fun k : ℕ ↦ (principalCost P μ z₀ H.1 d k : EReal)) N).trans
    (le_iSup₂ (f := fun (H' : P.M) (d' : ℕ → ιD → ℝ) ↦
      ⨆ k : ℕ, (principalCost P μ z₀ H'.1 d' k : EReal)) H d)

/-- The infinite-horizon minimax value `principalValue P z₀` equals `valueLimit P z₀ 0`. -/
theorem principalValue_eq_valueLimit (P : PrincipalProblem ιZ ιU ιD) (z₀ : ιZ → ℝ) :
    principalValue P z₀ = valueLimit P z₀ 0 := by
  refine le_antisymm ?_ ?_
  · refine (iInf_le _ (optimalCausalPolicy P)).trans ?_
    exact principalWorstCost_feedbackCausalPolicy_le P (optimalFeedbackLaw P)
      (valueInit_le_valueLimit P)
      (fun z r _ ↦ (bellmanPolicyOp_optimalFeedbackLaw_eq_valueLimit P z r).le) z₀
  · rw [principalValue_def]
    exact le_iInf fun μ ↦ valueLimit_zero_le_principalWorstCost P μ z₀

/-- The stationary policy `optimalCausalPolicy P` achieves worst-case cost `valueLimit P z₀ 0`. -/
theorem principalWorstCost_optimalCausalPolicy_eq_valueLimit (P : PrincipalProblem ιZ ιU ιD)
    (z₀ : ιZ → ℝ) :
    principalWorstCost P (optimalCausalPolicy P) z₀ = valueLimit P z₀ 0 := by
  refine le_antisymm ?_ (valueLimit_zero_le_principalWorstCost P (optimalCausalPolicy P) z₀)
  exact principalWorstCost_feedbackCausalPolicy_le P (optimalFeedbackLaw P)
    (valueInit_le_valueLimit P)
    (fun z r _ ↦ (bellmanPolicyOp_optimalFeedbackLaw_eq_valueLimit P z r).le) z₀

/-- Optimality of `optimalCausalPolicy P`: its worst-case cost equals `principalValue P z₀`. -/
theorem principalWorstCost_optimalCausalPolicy_eq_principalValue (P : PrincipalProblem ιZ ιU ιD)
    (z₀ : ιZ → ℝ) :
    principalWorstCost P (optimalCausalPolicy P) z₀ = principalValue P z₀ := by
  rw [principalWorstCost_optimalCausalPolicy_eq_valueLimit, principalValue_eq_valueLimit]

/-- Finiteness of `principalValue P z₀` for all `z₀` is equivalent to finiteness of
`valueLimit P z₀ 0` for all `z₀`. -/
theorem principalValue_lt_top_iff_valueLimit_lt_top (P : PrincipalProblem ιZ ιU ιD) :
    (∀ z₀, principalValue P z₀ < ⊤) ↔ ∀ z₀, valueLimit P z₀ 0 < ⊤ := by
  simp_rw [principalValue_eq_valueLimit]

/-- The minimax value `principalValue P z₀` is finite for all `z₀` if and only if value iteration
converges to a finite real limit at every state `z` and bounded information state `r`. -/
theorem principalValue_lt_top_iff_tendsto_valueIter (P : PrincipalProblem ιZ ιU ιD) :
    (∀ z₀, principalValue P z₀ < ⊤) ↔
      ∀ z r, BoundedInfo r →
        ∃ L : ℝ, Tendsto (fun k ↦ valueIter P k z r) atTop (𝓝 (L : EReal)) := by
  rw [principalValue_lt_top_iff_valueLimit_lt_top]
  refine ⟨fun h z r hr ↦ ?_, fun h z₀ ↦ ?_⟩
  · exact (exists_tendsto_valueIter_iff_lt_top P z r).mpr
      ((valueLimit_lt_top_iff P z hr).mpr (h z))
  · exact (exists_tendsto_valueIter_iff_lt_top P z₀ 0).mp
      (h z₀ 0 (boundedInfo_zero P))

/-- Any pre-fixed point `V'` of `bellmanOp P` dominating `valueInit P` bounds every value
iterate. -/
theorem valueIter_le_of_bellmanOp_le (P : PrincipalProblem ιZ ιU ιD) {V' : ValueFun P}
    (hV₀ : valueInit P ≤ V') (hBV : bellmanOp P V' ≤ V') (k : ℕ) :
    valueIter P k ≤ V' := by
  induction k with
  | zero => exact hV₀
  | succ k ih => exact (bellmanOp_mono P ih).trans hBV

/-- Minimality of `valueLimit P` among pre-fixed points of `bellmanOp P` dominating
`valueInit P`. -/
theorem valueLimit_le_of_bellmanOp_le (P : PrincipalProblem ιZ ιU ιD) {V' : ValueFun P}
    (hV₀ : valueInit P ≤ V') (hBV : bellmanOp P V' ≤ V') :
    valueLimit P ≤ V' :=
  fun z r ↦ iSup_le fun k ↦ valueIter_le_of_bellmanOp_le P hV₀ hBV k z r

/-- Minimality of `valueLimit P` among fixed points of `bellmanOp P` dominating `valueInit P`. -/
theorem valueLimit_le_of_isFixedPoint (P : PrincipalProblem ιZ ιU ιD) {V' : ValueFun P}
    (hV₀ : valueInit P ≤ V') (hBV : bellmanOp P V' = V') :
    valueLimit P ≤ V' :=
  valueLimit_le_of_bellmanOp_le P hV₀ hBV.le

/-- Minimality of `valueLimit P` on bounded information states for pre-fixed points restricted to
`BoundedInfo`. -/
theorem valueLimit_le_of_bellmanOp_le_boundedInfo (P : PrincipalProblem ιZ ιU ιD) {V' : ValueFun P}
    (hV₀ : ∀ z r, BoundedInfo r → valueInit P z r ≤ V' z r)
    (hBV : ∀ z r, BoundedInfo r → bellmanOp P V' z r ≤ V' z r)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    valueLimit P z r ≤ V' z r := by
  rw [valueLimit_apply]
  refine iSup_le fun k ↦ ?_
  induction k generalizing z r with
  | zero => exact hV₀ z r hr
  | succ k ih =>
    exact (bellmanOp_mono_boundedInfo P (fun z' _ hr' ↦ ih z' hr') z hr).trans (hBV z r hr)

/-- Adding any real constant `c` to `valueLimit P` produces another fixed point of `bellmanOp P`. -/
theorem bellmanOp_valueLimit_add_const (P : PrincipalProblem ιZ ιU ιD) (c : ℝ) :
    bellmanOp P (fun z r ↦ valueLimit P z r + (c : EReal)) =
      fun z r ↦ valueLimit P z r + (c : EReal) := by
  funext z r
  have hpol : ∀ u, bellmanPolicyOp P u (fun z' r' ↦ valueLimit P z' r' + (c : EReal)) z r =
      bellmanPolicyOp P u (valueLimit P) z r + (c : EReal) := fun u ↦ by
    rw [bellmanPolicyOp_apply, bellmanPolicyOp_apply, EReal.iSup_add_coe]
  simp_rw [bellmanOp_apply, hpol, ← EReal.iInf_add_coe, ← bellmanOp_apply,
    bellmanOp_valueLimit_eq]

/-- Fixed points of `bellmanOp P` dominating `valueInit P` are not unique: there exists an
admissible principal problem `P` and a fixed point `V' ≥ valueInit P` with `V' ≠ valueLimit P`. -/
theorem exists_multiple_bellman_fixedPoints :
    ∃ (P : PrincipalProblem Unit Unit Unit) (V' : ValueFun P),
      valueInit P ≤ V' ∧ bellmanOp P V' = V' ∧ V' ≠ valueLimit P := by
  let H₀ : Matrix ((Unit ⊕ Unit) ⊕ Unit) ((Unit ⊕ Unit) ⊕ Unit) ℝ :=
    fromBlocks (fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 1) 0 0 (-1 : Matrix Unit Unit ℝ)
  have hH₀ : IsAdmissibleHessian H₀ := by
    have hinv : (-1 : Matrix Unit Unit ℝ)⁻¹ = -1 := by
      ext i j; fin_cases i; fin_cases j; simp
    have hschur : schurComplementDD H₀ = fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 1 := by
      simp [H₀, schurComplementDD_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      rcases i with (i₁ | i₂) | i₃ <;> rcases j with (j₁ | j₂) | j₃ <;> simp [H₀]
    · simp only [H₀, toBlocks_fromBlocks₂₂, neg_neg]
      exact Matrix.PosDef.one
    · rw [hschur]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
      · ext i j
        rcases i with i₁ | i₂ <;> rcases j with j₁ | j₂ <;> simp
      · simp only [star_trivial, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
          one_mulVec]
        simp [dotProduct, Fintype.sum_sum_type, mul_self_nonneg]
    · rw [hschur, toBlocks_fromBlocks₂₂]
      exact Matrix.PosDef.one
  let P : PrincipalProblem Unit Unit Unit :=
    { Ahat := 0
      Bhat := 0
      Ghat := 0
      M := {H₀}
      nonempty_M := Set.singleton_nonempty H₀
      compact_M := isCompact_singleton
      admissible_M := by
        intro H hH
        rw [Set.mem_singleton_iff.mp hH]
        exact hH₀ }
  let V' : ValueFun P := fun z r ↦ valueLimit P z r + (1 : EReal)
  refine ⟨P, V', ?_, bellmanOp_valueLimit_add_const P 1, ?_⟩
  · intro z r
    calc valueInit P z r
        ≤ valueLimit P z r := valueInit_le_valueLimit P z r
      _ = valueLimit P z r + (0 : EReal) := (add_zero _).symm
      _ ≤ valueLimit P z r + (1 : EReal) :=
          add_le_add_right (by norm_num) (valueLimit P z r)
  · intro heq
    have hcost_le : principalValue P 0 ≤ 0 := by
      let μ₀ : CausalPolicy Unit Unit Unit := fun _ _ _ _ ↦ 0
      refine (iInf_le _ μ₀).trans ?_
      rw [principalWorstCost_def]
      refine iSup₂_le fun H d ↦ iSup_le fun N ↦ ?_
      have hH_eq : H.1 = H₀ := Set.mem_singleton_iff.mp H.2
      rw [hH_eq, principalCost_def]
      refine EReal.coe_nonpos.mpr (Finset.sum_nonpos fun t _ ↦ ?_)
      have hz : principalState P μ₀ 0 d t = 0 := by
        cases t with
        | zero => rfl
        | succ _ => simp [P]
      have hu : principalControl P μ₀ 0 d t = 0 := by
        rw [principalControl_eq]
      have helim0 : Sum.elim (0 : Unit → ℝ) (0 : Unit → ℝ) = 0 := by
        funext x; cases x <;> rfl
      rw [hz, hu]
      exact (quadForm₃_le_schur hH₀ 0 0 (d t)).trans_eq (by rw [helim0, vecQuadForm_zero])
    have hlim_le : valueLimit P 0 0 ≤ 0 := by
      rw [← principalValue_eq_valueLimit]
      exact hcost_le
    have hlim_eq : valueLimit P 0 0 = 0 :=
      le_antisymm hlim_le (valueLimit_zero_nonneg P 0)
    have hV'_at0 : V' 0 0 = valueLimit P 0 0 := by rw [heq]
    simp only [V', hlim_eq, zero_add] at hV'_at0
    norm_num at hV'_at0

end KnownDynamicsTheorem

end Papers.arxiv_2409_04115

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

public import Papers.arxiv_2409_04115.PrincipalBellman

/-!
# Periodic Bellman Inequalities and Periodic Supervisory Control

Formalization of `τ`-periodic feedback supervisors, fixed-law and periodic Bellman operators,
periodic causal policy rollout, periodic Bellman upper-bound inequalities, minimal periodic fixed
points, periodic argmin synthesis, and stationary `1`-periodic Bellman bounds for
`arXiv:2409.04115v1`.

## Main declarations

- Feedback-law and periodic Bellman operators:
  `FeedbackLaw`, `bellmanLawOp`, `bellmanLawOp_mono`, `bellmanOp_le_bellmanLawOp`,
  `valueInit_le_bellmanLawOp`, `bellmanLawOp_iSup`, `PeriodicSupervisor`, `periodicBellmanOp`,
  `bellmanOp_iterate_le_periodicBellmanOp`, `periodicBellmanOp_mono`,
  `valueInit_le_periodicBellmanOp`, `periodicBellmanOp_iSup`.
- Periodic causal rollout and suffix cost bound:
  `periodicCausalPolicy`, `principalControl_periodicCausalPolicy`, `periodicCostBound`.
- Periodic Bellman inequality theorem and corollaries:
  `valueIter_le_of_periodic_bellman_ineq`, `valueLimit_le_of_periodic_bellman_ineq`,
  `tendsto_valueIter_of_periodic_bellman_ineq`, `principalWorstCost_periodicCausalPolicy_le`,
  `principalWorstCost_periodicCausalPolicy_le_bound`,
  `eq_valueLimit_of_isLeast_periodic_fixedPoint`,
  `eq_valueLimit_of_isLeast_periodic_fixedPoint_boundedInfo`,
  `principalWorstCost_periodic_argmin_le`, `periodicOptimalComponents`,
  `principalWorstCost_periodicOptimalComponents_le`,
  `valueIter_le_of_bellmanLawOp_le`, `principalWorstCost_of_bellmanLawOp_le`,
  `exists_bound_valueIter_of_bellmanLawOp_le`.

## Source correspondence

Corresponds to `tex/bellman_inequalities.tex`:
- Equations `\eqref{eq:periodic_compensation}`–`\eqref{eq:periodic_compensation:operators:eta}`:
  `FeedbackLaw`, `bellmanLawOp`, `PeriodicSupervisor`, `periodicBellmanOp`,
  `periodicCausalPolicy`, `principalControl_periodicCausalPolicy`.
- Equation `\eqref{eq:periodic:cost}`: `periodicCostBound`.
- `\label{thm:periodic}` (Part 1 & Part 2): `valueIter_le_of_periodic_bellman_ineq`,
  `valueLimit_le_of_periodic_bellman_ineq`, `tendsto_valueIter_of_periodic_bellman_ineq`,
  `principalWorstCost_periodicCausalPolicy_le`,
  `principalWorstCost_periodicCausalPolicy_le_bound`.
- First corollary after `\label{thm:periodic}` (minimal fixed point of `\mathcal{B}^\tau` above
  `V_0`): `eq_valueLimit_of_isLeast_periodic_fixedPoint`,
  `eq_valueLimit_of_isLeast_periodic_fixedPoint_boundedInfo`.
- Second corollary after `\label{thm:periodic}` (periodic argmin feedback synthesis):
  `principalWorstCost_periodic_argmin_le`, `periodicOptimalComponents`,
  `principalWorstCost_periodicOptimalComponents_le`.
- `\label{col:periodic_1}` (`1-Periodic` Bellman inequality): `valueIter_le_of_bellmanLawOp_le`,
  `principalWorstCost_of_bellmanLawOp_le`, `exists_bound_valueIter_of_bellmanLawOp_le`.

Source discrepancies: In `arXiv:2409.04115v1`, `\label{col:periodic_1}`
(`tex/bellman_inequalities.tex`,
lines 101–115) states that `\mathcal{B}_{\bar\eta} \bar V \leq \bar V` alone implies boundedness of
value iteration and a worst-case cost bound `\bar V(z_0, 0)`, omitting the standing lower-bound
condition `\bar V \geq V_0` present in `\label{thm:periodic}` (without `\bar V \geq V_0`, constant
negative functions `\bar V \equiv c < 0` satisfy `\mathcal{B}_{\bar\eta} \bar V = c \leq \bar V`
even when the minimax value is `+\infty` or `0 > c`). The formalized `1`-periodic theorems include
`valueInit P ≤ Vbar` explicitly.
-/

@[expose] public section

open Filter Matrix Topology
open scoped MatrixOrder

namespace Papers.arxiv_2409_04115

section ListHelpers

private lemma drop_ofFn_eq_cons {α : Type*} {τ : ℕ} (f : Fin τ → α) {s : ℕ} (hs : s < τ) :
    (List.ofFn f).drop s = f ⟨s, hs⟩ :: (List.ofFn f).drop (s + 1) := by
  induction τ generalizing s with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ n ih =>
    rw [List.ofFn_succ]
    cases s with
    | zero => rfl
    | succ s' =>
      rw [List.drop_succ_cons, ih (fun i ↦ f i.succ) (Nat.lt_of_succ_lt_succ hs)]
      rfl

end ListHelpers

/-! ## Feedback Laws, Periodic Supervisors, and Periodic Bellman Operators -/

section Operators

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD] [DecidableEq ιD]

/-- State and information-state feedback law `η : (z, r) ↦ u`. -/
abbrev FeedbackLaw (P : PrincipalProblem ιZ ιU ιD) :=
  (ιZ → ℝ) → (P.M → ℝ) → (ιU → ℝ)

/-- Fixed-feedback-law Bellman operator `B_η V(z, r) = B_{η(z, r)} V(z, r)`. -/
noncomputable def bellmanLawOp (P : PrincipalProblem ιZ ιU ιD)
    (η : FeedbackLaw P) (V : ValueFun P) : ValueFun P :=
  fun z r ↦ bellmanPolicyOp P (η z r) V z r

theorem bellmanLawOp_def (P : PrincipalProblem ιZ ιU ιD) (η : FeedbackLaw P) (V : ValueFun P) :
    bellmanLawOp P η V = fun z r ↦ bellmanPolicyOp P (η z r) V z r := rfl

@[simp] theorem bellmanLawOp_apply (P : PrincipalProblem ιZ ιU ιD) (η : FeedbackLaw P)
    (V : ValueFun P) (z : ιZ → ℝ) (r : P.M → ℝ) :
    bellmanLawOp P η V z r = bellmanPolicyOp P (η z r) V z r := rfl

/-- Monotonicity of `bellmanLawOp` with respect to pointwise order on value functions. -/
theorem bellmanLawOp_mono (P : PrincipalProblem ιZ ιU ιD) (η : FeedbackLaw P)
    {V₁ V₂ : ValueFun P} (hV : V₁ ≤ V₂) :
    bellmanLawOp P η V₁ ≤ bellmanLawOp P η V₂ :=
  fun z r ↦ bellmanPolicyOp_mono P (η z r) hV z r

/-- Monotonicity of `bellmanLawOp` restricted to bounded information states. -/
theorem bellmanLawOp_mono_boundedInfo (P : PrincipalProblem ιZ ιU ιD) (η : FeedbackLaw P)
    {V₁ V₂ : ValueFun P} (hV : ∀ z r, BoundedInfo r → V₁ z r ≤ V₂ z r)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    bellmanLawOp P η V₁ z r ≤ bellmanLawOp P η V₂ z r :=
  bellmanPolicyOp_mono_boundedInfo P (η z r) hV z hr

/-- Congruence of `bellmanLawOp` on functions agreeing on all bounded information states. -/
theorem bellmanLawOp_congr_boundedInfo (P : PrincipalProblem ιZ ιU ιD) (η : FeedbackLaw P)
    {V₁ V₂ : ValueFun P} (hV : ∀ z r, BoundedInfo r → V₁ z r = V₂ z r)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    bellmanLawOp P η V₁ z r = bellmanLawOp P η V₂ z r :=
  le_antisymm
    (bellmanLawOp_mono_boundedInfo P η (fun z' r' hr' ↦ (hV z' r' hr').le) z hr)
    (bellmanLawOp_mono_boundedInfo P η (fun z' r' hr' ↦ (hV z' r' hr').ge) z hr)

/-- Pointwise dominance `bellmanOp P V ≤ bellmanLawOp P η V` for every feedback law `η`. -/
theorem bellmanOp_le_bellmanLawOp (P : PrincipalProblem ιZ ιU ιD) (η : FeedbackLaw P)
    (V : ValueFun P) :
    bellmanOp P V ≤ bellmanLawOp P η V :=
  fun z r ↦ iInf_le (fun u ↦ bellmanPolicyOp P u V z r) (η z r)

/-- Every feedback-law Bellman operator dominates `valueInit P` at `valueInit P`. -/
theorem valueInit_le_bellmanLawOp (P : PrincipalProblem ιZ ιU ιD) (η : FeedbackLaw P) :
    valueInit P ≤ bellmanLawOp P η (valueInit P) :=
  fun z r ↦ valueInit_le_bellmanPolicyOp P (η z r) z r

/-- The operator `bellmanLawOp P η` commutes with arbitrary indexed suprema of value functions. -/
theorem bellmanLawOp_iSup {κ : Sort*} (P : PrincipalProblem ιZ ιU ιD) (η : FeedbackLaw P)
    (f : κ → ValueFun P) :
    bellmanLawOp P η (fun z r ↦ ⨆ i, f i z r) = fun z r ↦ ⨆ i, bellmanLawOp P η (f i) z r := by
  funext z r
  simp only [bellmanLawOp_apply, bellmanPolicyOp_apply]
  exact iSup_comm

/-- A `τ`-periodic supervisor mapping an anchor pair `(z_{k*τ}, r_{k*τ})` to a tuple of `τ`
component feedback laws. -/
abbrev PeriodicSupervisor (P : PrincipalProblem ιZ ιU ιD) (τ : ℕ) :=
  (ιZ → ℝ) → (P.M → ℝ) → (Fin τ → FeedbackLaw P)

/-- Composite `τ`-periodic Bellman operator evaluating `B_{η_0} ⋯ B_{η_{τ-1}} V` at `(z, r)`,
where `η = ηbar z r`. -/
noncomputable def periodicBellmanOp (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (ηbar : PeriodicSupervisor P τ) (V : ValueFun P) : ValueFun P :=
  fun z r ↦ (List.ofFn (ηbar z r)).foldr (bellmanLawOp P) V z r

theorem periodicBellmanOp_def (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (ηbar : PeriodicSupervisor P τ) (V : ValueFun P) :
    periodicBellmanOp P ηbar V =
      fun z r ↦ (List.ofFn (ηbar z r)).foldr (bellmanLawOp P) V z r := rfl

@[simp] theorem periodicBellmanOp_apply (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (ηbar : PeriodicSupervisor P τ) (V : ValueFun P) (z : ιZ → ℝ) (r : P.M → ℝ) :
    periodicBellmanOp P ηbar V z r =
      (List.ofFn (ηbar z r)).foldr (bellmanLawOp P) V z r := rfl

private lemma foldr_bellmanLawOp_mono (P : PrincipalProblem ιZ ιU ιD)
    (L : List (FeedbackLaw P)) {V₁ V₂ : ValueFun P} (hV : V₁ ≤ V₂) :
    L.foldr (bellmanLawOp P) V₁ ≤ L.foldr (bellmanLawOp P) V₂ := by
  induction L with
  | nil => exact hV
  | cons η tl ih => exact bellmanLawOp_mono P η ih

private lemma bellmanOp_iterate_le_foldr_bellmanLawOp (P : PrincipalProblem ιZ ιU ιD)
    (L : List (FeedbackLaw P)) (V : ValueFun P) :
    (bellmanOp P)^[L.length] V ≤ L.foldr (bellmanLawOp P) V := by
  induction L with
  | nil => exact le_rfl
  | cons η tl ih =>
    simp only [List.length_cons, List.foldr_cons, Function.iterate_succ_apply']
    exact (bellmanOp_mono P ih).trans (bellmanOp_le_bellmanLawOp P η _)

private lemma foldr_bellmanLawOp_iSup {κ : Sort*} (P : PrincipalProblem ιZ ιU ιD)
    (L : List (FeedbackLaw P)) (f : κ → ValueFun P) :
    L.foldr (bellmanLawOp P) (fun z r ↦ ⨆ i, f i z r) =
      fun z r ↦ ⨆ i, L.foldr (bellmanLawOp P) (f i) z r := by
  induction L with
  | nil => rfl
  | cons η tl ih =>
    simp only [List.foldr_cons, ih, bellmanLawOp_iSup]

/-- Monotonicity of `periodicBellmanOp` with respect to pointwise order on value functions. -/
theorem periodicBellmanOp_mono (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (ηbar : PeriodicSupervisor P τ) {V₁ V₂ : ValueFun P} (hV : V₁ ≤ V₂) :
    periodicBellmanOp P ηbar V₁ ≤ periodicBellmanOp P ηbar V₂ :=
  fun z r ↦ foldr_bellmanLawOp_mono P (List.ofFn (ηbar z r)) hV z r

/-- The `τ`-fold minimax Bellman iterate `(bellmanOp P)^[τ] V` is bounded above by
`periodicBellmanOp P ηbar V`. -/
theorem bellmanOp_iterate_le_periodicBellmanOp (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (ηbar : PeriodicSupervisor P τ) (V : ValueFun P) :
    (bellmanOp P)^[τ] V ≤ periodicBellmanOp P ηbar V := by
  intro z r
  have hlen : (List.ofFn (ηbar z r)).length = τ := List.length_ofFn
  simpa only [periodicBellmanOp_apply, hlen] using
    bellmanOp_iterate_le_foldr_bellmanLawOp P (List.ofFn (ηbar z r)) V z r

/-- Every `τ`-periodic Bellman operator dominates `valueInit P` at `valueInit P`. -/
theorem valueInit_le_periodicBellmanOp (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (ηbar : PeriodicSupervisor P τ) :
    valueInit P ≤ periodicBellmanOp P ηbar (valueInit P) :=
  (valueInit_le_bellmanOp_iterate P le_rfl τ).trans
    (bellmanOp_iterate_le_periodicBellmanOp P ηbar (valueInit P))

/-- The operator `periodicBellmanOp P ηbar` commutes with arbitrary indexed suprema of value
functions. -/
theorem periodicBellmanOp_iSup {κ : Sort*} (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (ηbar : PeriodicSupervisor P τ) (f : κ → ValueFun P) :
    periodicBellmanOp P ηbar (fun z r ↦ ⨆ i, f i z r) =
      fun z r ↦ ⨆ i, periodicBellmanOp P ηbar (f i) z r := by
  funext z r
  simp only [periodicBellmanOp_apply, foldr_bellmanLawOp_iSup]

end Operators

/-! ## Periodic Causal Policy Rollout and Cost Bound -/

section PeriodicRollout

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD] [DecidableEq ιD]

/-- Causal control policy generated by a `τ`-periodic supervisor `ηbar` for `0 < τ`. -/
def periodicCausalPolicy (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ} (hτ : 0 < τ)
    (ηbar : PeriodicSupervisor P τ) : CausalPolicy ιZ ιU ιD :=
  fun t zHist uHist dHist ↦
    let q := t / τ
    let hqt : q * τ ≤ t := Nat.div_mul_le_self t τ
    let zAnchor := zHist ⟨q * τ, Nat.lt_succ_of_le hqt⟩
    let rAnchor : P.M → ℝ := fun H ↦
      ∑ i : Fin (q * τ),
        quadForm₃ H.1
          (zHist ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt (lt_of_lt_of_le i.2 hqt))⟩)
          (uHist ⟨i.1, lt_of_lt_of_le i.2 hqt⟩)
          (dHist ⟨i.1, lt_of_lt_of_le i.2 hqt⟩)
    let s : Fin τ := ⟨t % τ, Nat.mod_lt t hτ⟩
    let zCurr := zHist (Fin.last t)
    let rCurr : P.M → ℝ := fun H ↦
      ∑ i : Fin t, quadForm₃ H.1 (zHist i.castSucc) (uHist i) (dHist i)
    ηbar zAnchor rAnchor s zCurr rCurr

theorem periodicCausalPolicy_def (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ} (hτ : 0 < τ)
    (ηbar : PeriodicSupervisor P τ) :
    periodicCausalPolicy P hτ ηbar = fun t zHist uHist dHist ↦
      let q := t / τ
      let hqt : q * τ ≤ t := Nat.div_mul_le_self t τ
      let zAnchor := zHist ⟨q * τ, Nat.lt_succ_of_le hqt⟩
      let rAnchor : P.M → ℝ := fun H ↦
        ∑ i : Fin (q * τ),
          quadForm₃ H.1
            (zHist ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt (lt_of_lt_of_le i.2 hqt))⟩)
            (uHist ⟨i.1, lt_of_lt_of_le i.2 hqt⟩)
            (dHist ⟨i.1, lt_of_lt_of_le i.2 hqt⟩)
      let s : Fin τ := ⟨t % τ, Nat.mod_lt t hτ⟩
      let zCurr := zHist (Fin.last t)
      let rCurr : P.M → ℝ := fun H ↦
        ∑ i : Fin t, quadForm₃ H.1 (zHist i.castSucc) (uHist i) (dHist i)
      ηbar zAnchor rAnchor s zCurr rCurr := rfl

private lemma principalControl_periodicCausalPolicy_nat (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) (ηbar : PeriodicSupervisor P τ)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (t : ℕ) :
    let μ := periodicCausalPolicy P hτ ηbar
    let zSeq := principalState P μ z₀ d
    let uSeq := principalControl P μ z₀ d
    let rSeq : ℕ → P.M → ℝ := fun n H ↦ infoState zSeq uSeq d n H.1
    uSeq t = ηbar (zSeq ((t / τ) * τ)) (rSeq ((t / τ) * τ)) ⟨t % τ, Nat.mod_lt t hτ⟩
      (zSeq t) (rSeq t) := by
  intro μ zSeq uSeq rSeq
  dsimp only [uSeq]
  rw [principalControl_eq]
  dsimp only [μ, periodicCausalPolicy, zSeq, rSeq, infoState_def, Fin.val_castSucc, Fin.val_last]
  congr 1
  · funext H
    exact Fin.sum_univ_eq_sum_range (fun s ↦
      quadForm₃ H.1 (principalState P (periodicCausalPolicy P hτ ηbar) z₀ d s)
        (principalControl P (periodicCausalPolicy P hτ ηbar) z₀ d s) (d s)) ((t / τ) * τ)
  · funext H
    exact Fin.sum_univ_eq_sum_range (fun s ↦
      quadForm₃ H.1 (principalState P (periodicCausalPolicy P hτ ηbar) z₀ d s)
        (principalControl P (periodicCausalPolicy P hτ ηbar) z₀ d s) (d s)) t

/-- Along trajectories of `periodicCausalPolicy P hτ ηbar`, the control input at time `k * τ + s`
applies the `s`-th component law selected at `(z_{k*τ}, r_{k*τ})` to
`(z_{k*τ + s}, r_{k*τ + s})`. -/
theorem principalControl_periodicCausalPolicy (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) (ηbar : PeriodicSupervisor P τ)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (k : ℕ) (s : Fin τ) :
    let μ := periodicCausalPolicy P hτ ηbar
    let zSeq := principalState P μ z₀ d
    let uSeq := principalControl P μ z₀ d
    let rSeq : ℕ → P.M → ℝ := fun n H ↦ infoState zSeq uSeq d n H.1
    uSeq (k * τ + s.1) =
      ηbar (zSeq (k * τ)) (rSeq (k * τ)) s (zSeq (k * τ + s.1)) (rSeq (k * τ + s.1)) := by
  intro μ zSeq uSeq rSeq
  have hnat := principalControl_periodicCausalPolicy_nat P hτ ηbar z₀ d (k * τ + s.1)
  dsimp only at hnat
  have hdiv : (k * τ + s.1) / τ = k := by
    rw [mul_comm k τ, Nat.mul_add_div hτ, Nat.div_eq_of_lt s.2, add_zero]
  have hmod : (⟨(k * τ + s.1) % τ, Nat.mod_lt (k * τ + s.1) hτ⟩ : Fin τ) = s := by
    ext
    simp only [mul_comm k τ, Nat.mul_add_mod, Nat.mod_eq_of_lt s.2]
  simpa only [hdiv, hmod] using hnat

/-- Suffix-maximum periodic Bellman cost bound at `(z₀, 0)` over all partial period tails
`B_{η_{m+1}} ⋯ B_{η_{τ-1}} Vbar (z₀, 0)`. -/
noncomputable def periodicCostBound (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (ηbar : PeriodicSupervisor P τ) (Vbar : ValueFun P) (z₀ : ιZ → ℝ) : EReal :=
  Vbar z₀ 0 ⊔ ⨆ m : Fin τ,
    ((List.ofFn (ηbar z₀ 0)).drop (m.1 + 1)).foldr (bellmanLawOp P) Vbar z₀ 0

theorem periodicCostBound_def (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (ηbar : PeriodicSupervisor P τ) (Vbar : ValueFun P) (z₀ : ιZ → ℝ) :
    periodicCostBound P ηbar Vbar z₀ =
      Vbar z₀ 0 ⊔ ⨆ m : Fin τ,
        ((List.ofFn (ηbar z₀ 0)).drop (m.1 + 1)).foldr (bellmanLawOp P) Vbar z₀ 0 := rfl

end PeriodicRollout

/-! ## Periodic Bellman Inequalities, Minimal Fixed Points, and Argmin Synthesis -/

section PeriodicTheorem

variable {ιZ ιU ιD : Type*} [Fintype ιZ] [Fintype ιU] [Fintype ιD] [DecidableEq ιD]

private lemma bellmanOp_iterate_mono (P : PrincipalProblem ιZ ιU ιD) (m : ℕ)
    {V₁ V₂ : ValueFun P} (hV : V₁ ≤ V₂) :
    (bellmanOp P)^[m] V₁ ≤ (bellmanOp P)^[m] V₂ := by
  induction m with
  | zero => exact hV
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bellmanOp_mono P ih

private lemma bellmanOp_iterate_mono_boundedInfo (P : PrincipalProblem ιZ ιU ιD) (m : ℕ)
    {V₁ V₂ : ValueFun P} (hV : ∀ z r, BoundedInfo r → V₁ z r ≤ V₂ z r)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    (bellmanOp P)^[m] V₁ z r ≤ (bellmanOp P)^[m] V₂ z r := by
  induction m generalizing z r with
  | zero => exact hV z r hr
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact bellmanOp_mono_boundedInfo P (fun z' _ hr' ↦ ih z' hr') z hr

private lemma valueIter_eq_bellmanOp_iterate (P : PrincipalProblem ιZ ιU ιD) (n : ℕ) :
    valueIter P n = (bellmanOp P)^[n] (valueInit P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, valueIter_succ]

/-- If `0 < τ`, `valueInit P ≤ Vbar`, and `(bellmanOp P)^[τ] Vbar ≤ Vbar`, then `Vbar` bounds
every value iterate `valueIter P n`. -/
theorem valueIter_le_of_periodic_bellman_ineq (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (hτ : 0 < τ) {Vbar : ValueFun P} (hV₀ : valueInit P ≤ Vbar)
    (hB : (bellmanOp P)^[τ] Vbar ≤ Vbar) (n : ℕ) :
    valueIter P n ≤ Vbar := by
  have hmul : ∀ k : ℕ, (bellmanOp P)^[k * τ] Vbar ≤ Vbar := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hadd : (k + 1) * τ = τ + k * τ := by ring
      rw [hadd, Function.iterate_add_apply]
      exact (bellmanOp_iterate_mono P τ ih).trans hB
  have hle_mult : n ≤ (n / τ + 1) * τ := by
    have hdiv := Nat.div_add_mod n τ
    have hmod := Nat.mod_lt n hτ
    calc n = τ * (n / τ) + n % τ := hdiv.symm
      _ ≤ τ * (n / τ) + τ := Nat.add_le_add_left hmod.le _
      _ = (n / τ + 1) * τ := by ring
  calc valueIter P n
      ≤ valueIter P ((n / τ + 1) * τ) := monotone_valueIter P hle_mult
    _ = (bellmanOp P)^[(n / τ + 1) * τ] (valueInit P) :=
        valueIter_eq_bellmanOp_iterate P _
    _ ≤ (bellmanOp P)^[(n / τ + 1) * τ] Vbar :=
        bellmanOp_iterate_mono P _ hV₀
    _ ≤ Vbar := hmul (n / τ + 1)

/-- If `0 < τ`, `valueInit P ≤ Vbar`, and `(bellmanOp P)^[τ] Vbar ≤ Vbar`, then
`valueLimit P ≤ Vbar`. -/
theorem valueLimit_le_of_periodic_bellman_ineq (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (hτ : 0 < τ) {Vbar : ValueFun P} (hV₀ : valueInit P ≤ Vbar)
    (hB : (bellmanOp P)^[τ] Vbar ≤ Vbar) :
    valueLimit P ≤ Vbar :=
  fun z r ↦ iSup_le fun n ↦ valueIter_le_of_periodic_bellman_ineq P hτ hV₀ hB n z r

/-- Bounded-information-state version of `valueLimit_le_of_periodic_bellman_ineq`. -/
theorem valueLimit_le_of_periodic_bellman_ineq_boundedInfo (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) {Vbar : ValueFun P}
    (hV₀ : ∀ z r, BoundedInfo r → valueInit P z r ≤ Vbar z r)
    (hB : ∀ z r, BoundedInfo r → (bellmanOp P)^[τ] Vbar z r ≤ Vbar z r)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    valueLimit P z r ≤ Vbar z r := by
  have hmul : ∀ (k : ℕ) z' {r' : P.M → ℝ}, BoundedInfo r' →
      (bellmanOp P)^[k * τ] Vbar z' r' ≤ Vbar z' r' := by
    intro k
    induction k with
    | zero => intro z' r' _; simp
    | succ k ih =>
      intro z' r' hr'
      have hadd : (k + 1) * τ = τ + k * τ := by ring
      rw [hadd, Function.iterate_add_apply]
      exact (bellmanOp_iterate_mono_boundedInfo P τ (fun z'' _ hr'' ↦ ih z'' hr'') z' hr').trans
        (hB z' r' hr')
  rw [valueLimit_apply]
  refine iSup_le fun n ↦ ?_
  have hle_mult : n ≤ (n / τ + 1) * τ := by
    have hdiv := Nat.div_add_mod n τ
    have hmod := Nat.mod_lt n hτ
    calc n = τ * (n / τ) + n % τ := hdiv.symm
      _ ≤ τ * (n / τ) + τ := Nat.add_le_add_left hmod.le _
      _ = (n / τ + 1) * τ := by ring
  calc valueIter P n z r
      ≤ valueIter P ((n / τ + 1) * τ) z r := monotone_valueIter P hle_mult z r
    _ = (bellmanOp P)^[(n / τ + 1) * τ] (valueInit P) z r := by
        rw [valueIter_eq_bellmanOp_iterate]
    _ ≤ (bellmanOp P)^[(n / τ + 1) * τ] Vbar z r :=
        bellmanOp_iterate_mono_boundedInfo P _ hV₀ z hr
    _ ≤ Vbar z r := hmul (n / τ + 1) z hr

/-- Under a finite-valued `τ`-periodic Bellman upper bound `Vbar ≥ valueInit P`, value iteration
converges to a finite real limit bounded by `Vbar z r` at every bounded information state `r`. -/
theorem tendsto_valueIter_of_periodic_bellman_ineq (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ}
    (hτ : 0 < τ) {Vbar : ValueFun P} (hV₀ : valueInit P ≤ Vbar)
    (hB : (bellmanOp P)^[τ] Vbar ≤ Vbar)
    (hfin : ∀ z r, BoundedInfo r → Vbar z r < ⊤)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    ∃ L : ℝ, Tendsto (fun k ↦ valueIter P k z r) atTop (𝓝 (L : EReal)) ∧
      (L : EReal) = valueLimit P z r ∧ valueLimit P z r ≤ Vbar z r := by
  have hle : valueLimit P z r ≤ Vbar z r :=
    valueLimit_le_of_periodic_bellman_ineq P hτ hV₀ hB z r
  have hlt : valueLimit P z r < ⊤ := hle.trans_lt (hfin z r hr)
  have hbot : ⊥ < valueLimit P z r := valueLimit_gt_bot P z r
  refine ⟨(valueLimit P z r).toReal, ?_, EReal.coe_toReal hlt.ne hbot.ne', hle⟩
  rw [EReal.coe_toReal hlt.ne hbot.ne']
  exact tendsto_valueIter P z r

private lemma iSup_principalCost_mono_horizon (P : PrincipalProblem ιZ ιU ιD)
    (μ : CausalPolicy ιZ ιU ιD) (z₀ : ιZ → ℝ) (H : P.M) :
    Monotone (fun N ↦ ⨆ d : ℕ → ιD → ℝ, (principalCost P μ z₀ H.1 d N : EReal)) := by
  refine monotone_nat_of_le_succ fun N ↦ iSup_le fun d ↦ ?_
  classical
  let zN := principalState P μ z₀ d N
  let uN := principalControl P μ z₀ d N
  let dStar : ιD → ℝ := -(H.1.toBlocks₂₂⁻¹ *ᵥ (H.1.toBlocks₂₁ *ᵥ Sum.elim zN uN))
  let d' : ℕ → ιD → ℝ := Function.update d N dStar
  have hd_lt : ∀ s < N, d' s = d s :=
    fun s hs ↦ Function.update_of_ne (Nat.ne_of_lt hs) dStar d
  obtain ⟨hz_eq, hu_lt⟩ := principalState_congr_d P μ z₀ hd_lt
  have hu_N : principalControl P μ z₀ d' N = uN := by
    dsimp only [uN]
    rw [principalControl_eq, principalControl_eq]
    congr 1
    · funext i; exact hz_eq i.1 (Nat.lt_succ_iff.mp i.2)
    · funext i; exact hu_lt i.1 i.2
    · funext i; exact hd_lt i.1 i.2
  have hcost_N : principalCost P μ z₀ H.1 d' N = principalCost P μ z₀ H.1 d N := by
    rw [principalCost_def, principalCost_def]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsN : s < N := Finset.mem_range.mp hs
    rw [hz_eq s (Nat.le_of_lt hsN), hu_lt s hsN, hd_lt s hsN]
  have hH : IsAdmissibleHessian H.1 := P.admissible_M H.1 H.2
  have hquad_nonneg : 0 ≤ quadForm₃ H.1 zN uN dStar := by
    rw [quadForm₃_at_argmaxD hH zN uN]
    exact vecQuadForm_nonneg_of_posSemidef hH.schur_posSemidef _
  have hle : principalCost P μ z₀ H.1 d N ≤ principalCost P μ z₀ H.1 d' (N + 1) := by
    rw [principalCost_succ, hcost_N, hz_eq N le_rfl, hu_N]
    have hd'_N : d' N = dStar := Function.update_self N dStar d
    rw [hd'_N]
    dsimp only [zN] at hquad_nonneg
    linarith
  exact (EReal.coe_le_coe_iff.mpr hle).trans
    (le_iSup (fun d'' : ℕ → ιD → ℝ ↦ (principalCost P μ z₀ H.1 d'' (N + 1) : EReal)) d')

private lemma period_step_le_periodicBellmanOp (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) (ηbar : PeriodicSupervisor P τ) (V : ValueFun P)
    (z₀ : ιZ → ℝ) (d : ℕ → ιD → ℝ) (k : ℕ) :
    let μ := periodicCausalPolicy P hτ ηbar
    let zSeq := principalState P μ z₀ d
    let uSeq := principalControl P μ z₀ d
    let rSeq : ℕ → P.M → ℝ := fun n H ↦ infoState zSeq uSeq d n H.1
    V (zSeq ((k + 1) * τ)) (rSeq ((k + 1) * τ)) ≤
      periodicBellmanOp P ηbar V (zSeq (k * τ)) (rSeq (k * τ)) := by
  intro μ zSeq uSeq rSeq
  let L : List (FeedbackLaw P) := List.ofFn (ηbar (zSeq (k * τ)) (rSeq (k * τ)))
  let W : ℕ → ValueFun P := fun s ↦ (L.drop s).foldr (bellmanLawOp P) V
  have hstep : ∀ s ≤ τ,
      W s (zSeq (k * τ + s)) (rSeq (k * τ + s)) ≤
        W 0 (zSeq (k * τ)) (rSeq (k * τ)) := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      have hs_lt : s < τ := Nat.lt_of_succ_le hs
      have hdrop : L.drop s =
          ηbar (zSeq (k * τ)) (rSeq (k * τ)) ⟨s, hs_lt⟩ :: L.drop (s + 1) :=
        drop_ofFn_eq_cons _ hs_lt
      have hW_eq : W s (zSeq (k * τ + s)) (rSeq (k * τ + s)) =
          bellmanPolicyOp P (uSeq (k * τ + s)) (W (s + 1))
            (zSeq (k * τ + s)) (rSeq (k * τ + s)) := by
        dsimp only [W]
        rw [hdrop, List.foldr_cons, bellmanLawOp_apply]
        have hu := principalControl_periodicCausalPolicy P hτ ηbar z₀ d k ⟨s, hs_lt⟩
        dsimp only at hu
        rw [← hu]
      have hz_next : zSeq (k * τ + (s + 1)) =
          P.Ahat *ᵥ zSeq (k * τ + s) + P.Bhat *ᵥ uSeq (k * τ + s) +
            P.Ghat *ᵥ d (k * τ + s) := by
        rw [← Nat.add_assoc]
        exact principalState_succ P μ z₀ d (k * τ + s)
      have hr_next : rSeq (k * τ + (s + 1)) =
          infoStep P (rSeq (k * τ + s)) (zSeq (k * τ + s))
            (uSeq (k * τ + s)) (d (k * τ + s)) := by
        rw [← Nat.add_assoc]
        funext H
        simp [rSeq, infoStep_apply]
      calc W (s + 1) (zSeq (k * τ + (s + 1))) (rSeq (k * τ + (s + 1)))
          ≤ bellmanPolicyOp P (uSeq (k * τ + s)) (W (s + 1))
              (zSeq (k * τ + s)) (rSeq (k * τ + s)) := by
            rw [hz_next, hr_next]
            exact le_iSup (fun d' : ιD → ℝ ↦
              W (s + 1) (P.Ahat *ᵥ zSeq (k * τ + s) + P.Bhat *ᵥ uSeq (k * τ + s) +
                P.Ghat *ᵥ d')
                (infoStep P (rSeq (k * τ + s)) (zSeq (k * τ + s)) (uSeq (k * τ + s)) d'))
              (d (k * τ + s))
        _ = W s (zSeq (k * τ + s)) (rSeq (k * τ + s)) := hW_eq.symm
        _ ≤ W 0 (zSeq (k * τ)) (rSeq (k * τ)) := ih (Nat.le_of_lt hs_lt)
  have hend := hstep τ le_rfl
  have hWτ : W τ = V := by
    dsimp only [W, L]
    rw [List.drop_eq_nil_of_le (by simp)]
    rfl
  have hmul : k * τ + τ = (k + 1) * τ := by ring
  simpa only [hWτ, hmul, W, L, List.drop_zero, periodicBellmanOp_apply] using hend

/-- Bounded-information-state periodic Bellman policy cost bound: if `0 < τ`, `valueInit P ≤ Vbar`,
and `periodicBellmanOp P ηbar Vbar ≤ Vbar` on all bounded information states, then
`periodicCausalPolicy P hτ ηbar` achieves infinite-horizon cost at most `Vbar z₀ 0`. -/
theorem principalWorstCost_periodicCausalPolicy_le_of_boundedInfo
    (P : PrincipalProblem ιZ ιU ιD) {τ : ℕ} (hτ : 0 < τ)
    (ηbar : PeriodicSupervisor P τ) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar)
    (hPB : ∀ z r, BoundedInfo r → periodicBellmanOp P ηbar Vbar z r ≤ Vbar z r)
    (z₀ : ιZ → ℝ) :
    principalWorstCost P (periodicCausalPolicy P hτ ηbar) z₀ ≤ Vbar z₀ 0 := by
  let μ := periodicCausalPolicy P hτ ηbar
  have hmult_cost : ∀ (H : P.M) (m : ℕ),
      (⨆ d : ℕ → ιD → ℝ, (principalCost P μ z₀ H.1 d (m * τ) : EReal)) ≤ Vbar z₀ 0 := by
    intro H m
    refine iSup_le fun d ↦ ?_
    let zSeq := principalState P μ z₀ d
    let uSeq := principalControl P μ z₀ d
    let rSeq : ℕ → P.M → ℝ := fun n H' ↦ infoState zSeq uSeq d n H'.1
    have hr_bdd : ∀ n, BoundedInfo (rSeq n) := by
      intro n
      induction n with
      | zero =>
        have h0 : rSeq 0 = 0 := by funext H'; simp [rSeq]
        rw [h0]; exact boundedInfo_zero P
      | succ n ih =>
        have heq : rSeq (n + 1) = infoStep P (rSeq n) (zSeq n) (uSeq n) (d n) := by
          funext H'; simp [rSeq, infoStep_apply]
        rw [heq]; exact ih.infoStep (zSeq n) (uSeq n) (d n)
    have hperiod : ∀ j, Vbar (zSeq (j * τ)) (rSeq (j * τ)) ≤ Vbar z₀ 0 := by
      intro j
      induction j with
      | zero =>
        have hz0 : zSeq 0 = z₀ := principalState_zero P μ z₀ d
        have hr0 : rSeq 0 = 0 := by funext H'; simp [rSeq]
        simp [hz0, hr0]
      | succ j ih =>
        exact (period_step_le_periodicBellmanOp P hτ ηbar Vbar z₀ d j).trans
          ((hPB _ _ (hr_bdd (j * τ))).trans ih)
    calc (principalCost P μ z₀ H.1 d (m * τ) : EReal)
        = (rSeq (m * τ) H : EReal) := rfl
      _ ≤ valueInit P (zSeq (m * τ)) (rSeq (m * τ)) :=
          le_iSup (fun H' : P.M ↦ (rSeq (m * τ) H' : EReal)) H
      _ ≤ Vbar (zSeq (m * τ)) (rSeq (m * τ)) := hV₀ _ _
      _ ≤ Vbar z₀ 0 := hperiod m
  rw [principalWorstCost_def]
  refine iSup_le fun H ↦ ?_
  rw [iSup_comm]
  refine iSup_le fun N ↦ ?_
  have hle_mult : N ≤ (N / τ + 1) * τ := by
    have hdiv := Nat.div_add_mod N τ
    have hmod := Nat.mod_lt N hτ
    calc N = τ * (N / τ) + N % τ := hdiv.symm
      _ ≤ τ * (N / τ) + τ := Nat.add_le_add_left hmod.le _
      _ = (N / τ + 1) * τ := by ring
  exact (iSup_principalCost_mono_horizon P μ z₀ H hle_mult).trans (hmult_cost H (N / τ + 1))

/-- If `0 < τ`, `valueInit P ≤ Vbar`, and `periodicBellmanOp P ηbar Vbar ≤ Vbar`, then
`(bellmanOp P)^[τ] Vbar ≤ Vbar` and `periodicCausalPolicy P hτ ηbar` achieves cost at most
`Vbar z₀ 0`. -/
theorem principalWorstCost_periodicCausalPolicy_le (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) (ηbar : PeriodicSupervisor P τ) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar) (hPB : periodicBellmanOp P ηbar Vbar ≤ Vbar)
    (z₀ : ιZ → ℝ) :
    (bellmanOp P)^[τ] Vbar ≤ Vbar ∧
      principalWorstCost P (periodicCausalPolicy P hτ ηbar) z₀ ≤ Vbar z₀ 0 :=
  ⟨(bellmanOp_iterate_le_periodicBellmanOp P ηbar Vbar).trans hPB,
   principalWorstCost_periodicCausalPolicy_le_of_boundedInfo P hτ ηbar hV₀
     (fun z r _ ↦ hPB z r) z₀⟩

/-- Under `0 < τ`, `valueInit P ≤ Vbar`, and `periodicBellmanOp P ηbar Vbar ≤ Vbar`, the policy
`periodicCausalPolicy P hτ ηbar` achieves cost at most `periodicCostBound P ηbar Vbar z₀`. -/
theorem principalWorstCost_periodicCausalPolicy_le_bound (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) (ηbar : PeriodicSupervisor P τ) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar) (hPB : periodicBellmanOp P ηbar Vbar ≤ Vbar)
    (z₀ : ιZ → ℝ) :
    principalWorstCost P (periodicCausalPolicy P hτ ηbar) z₀ ≤
      periodicCostBound P ηbar Vbar z₀ :=
  (principalWorstCost_periodicCausalPolicy_le P hτ ηbar hV₀ hPB z₀).2.trans le_sup_left

private lemma bellmanOp_iterate_valueLimit (P : PrincipalProblem ιZ ιU ιD) (τ : ℕ) :
    (bellmanOp P)^[τ] (valueLimit P) = valueLimit P := by
  induction τ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, bellmanOp_valueLimit]

/-- If `Vbar` is the smallest fixed point of `(bellmanOp P)^[τ]` (`0 < τ`) dominating
`valueInit P`, then `Vbar = valueLimit P`. -/
theorem eq_valueLimit_of_isLeast_periodic_fixedPoint (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar)
    (hfix : (bellmanOp P)^[τ] Vbar = Vbar)
    (hmin : ∀ W : ValueFun P, valueInit P ≤ W → (bellmanOp P)^[τ] W = W → Vbar ≤ W) :
    Vbar = valueLimit P :=
  le_antisymm
    (hmin (valueLimit P) (valueInit_le_valueLimit P) (bellmanOp_iterate_valueLimit P τ))
    (valueLimit_le_of_periodic_bellman_ineq P hτ hV₀ hfix.le)

/-- Bounded-information-state version: if `Vbar` dominates `valueInit P`, satisfies
`(bellmanOp P)^[τ] Vbar z r = Vbar z r` on bounded information states (`0 < τ`), and is minimal on
bounded information states among such functions, then `Vbar` agrees with `valueLimit P` on all
bounded information states. -/
theorem eq_valueLimit_of_isLeast_periodic_fixedPoint_boundedInfo (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar)
    (hfix : ∀ z r, BoundedInfo r → (bellmanOp P)^[τ] Vbar z r = Vbar z r)
    (hmin : ∀ W : ValueFun P, valueInit P ≤ W →
      (∀ z r, BoundedInfo r → (bellmanOp P)^[τ] W z r = W z r) →
      ∀ z r, BoundedInfo r → Vbar z r ≤ W z r)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    Vbar z r = valueLimit P z r := by
  refine le_antisymm ?_ ?_
  · exact hmin (valueLimit P) (valueInit_le_valueLimit P)
      (fun z' r' _ ↦ congrFun (congrFun (bellmanOp_iterate_valueLimit P τ) z') r') z r hr
  · exact valueLimit_le_of_periodic_bellman_ineq_boundedInfo P hτ
      (fun z' r' _ ↦ hV₀ z' r') (fun z' r' hr' ↦ (hfix z' r' hr').le) z hr

/-- Given `0 < τ`, `valueInit P ≤ Vbar`, `(bellmanOp P)^[τ] Vbar ≤ Vbar`, and any family of
component feedback laws `η : Fin τ → FeedbackLaw P` attaining `(bellmanOp P)^[τ - s.1] Vbar` on
bounded information states, the constant-tuple periodic policy achieves cost at most `Vbar z₀ 0`
and at most `⨆ s : Fin τ, (bellmanOp P)^[s.1] Vbar z₀ 0`. -/
theorem principalWorstCost_periodic_argmin_le (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar) (hB : (bellmanOp P)^[τ] Vbar ≤ Vbar)
    (η : Fin τ → FeedbackLaw P)
    (hη : ∀ (s : Fin τ) z r, BoundedInfo r →
      bellmanPolicyOp P (η s z r) ((bellmanOp P)^[τ - 1 - s.1] Vbar) z r =
        (bellmanOp P)^[τ - s.1] Vbar z r)
    (z₀ : ιZ → ℝ) :
    principalWorstCost P (periodicCausalPolicy P hτ (fun _ _ ↦ η)) z₀ ≤ Vbar z₀ 0 ∧
      principalWorstCost P (periodicCausalPolicy P hτ (fun _ _ ↦ η)) z₀ ≤
        ⨆ s : Fin τ, (bellmanOp P)^[s.1] Vbar z₀ 0 := by
  have htail : ∀ k ≤ τ, ∀ z r, BoundedInfo r →
      ((List.ofFn η).drop (τ - k)).foldr (bellmanLawOp P) Vbar z r =
        (bellmanOp P)^[k] Vbar z r := by
    intro k hk
    induction k with
    | zero =>
      intro z r _
      simp [List.drop_eq_nil_of_le (by simp : (List.ofFn η).length ≤ τ)]
    | succ k ih =>
      intro z r hr
      have hm_lt : τ - (k + 1) < τ := by omega
      have hm_succ : τ - (k + 1) + 1 = τ - k := by omega
      have hidx1 : τ - 1 - (τ - (k + 1)) = k := by omega
      have hidx2 : τ - (τ - (k + 1)) = k + 1 := by omega
      let s : Fin τ := ⟨τ - (k + 1), hm_lt⟩
      rw [drop_ofFn_eq_cons η hm_lt, hm_succ, List.foldr_cons]
      have hcongr := bellmanLawOp_congr_boundedInfo P (η s) (ih (Nat.le_of_succ_le hk)) z hr
      rw [hcongr, bellmanLawOp_apply]
      have hstep := hη s z r hr
      simpa only [s, hidx1, hidx2] using hstep
  have hPB_bdd : ∀ z r, BoundedInfo r →
      periodicBellmanOp P (fun _ _ ↦ η) Vbar z r ≤ Vbar z r := by
    intro z r hr
    have heq := htail τ le_rfl z r hr
    simp only [Nat.sub_self, List.drop_zero] at heq
    rw [periodicBellmanOp_apply, heq]
    exact hB z r
  have hcost : principalWorstCost P (periodicCausalPolicy P hτ (fun _ _ ↦ η)) z₀ ≤ Vbar z₀ 0 :=
    principalWorstCost_periodicCausalPolicy_le_of_boundedInfo P hτ (fun _ _ ↦ η) hV₀ hPB_bdd z₀
  refine ⟨hcost, hcost.trans ?_⟩
  let s0 : Fin τ := ⟨0, hτ⟩
  exact le_iSup (fun s : Fin τ ↦ (bellmanOp P)^[s.1] Vbar z₀ 0) s0

/-- Canonical `τ`-tuple of component feedback laws attaining the stagewise Bellman infima
`bellmanOp P ((bellmanOp P)^[τ - 1 - s.1] Vbar)` when `Vbar` is sup-norm lower semicontinuous and
dominates `valueInit P`. -/
noncomputable def periodicOptimalComponents (P : PrincipalProblem ιZ ιU ιD)
    (τ : ℕ) (Vbar : ValueFun P) (hV₀ : valueInit P ≤ Vbar) (hLSC : IsSupLSC P Vbar) :
    Fin τ → FeedbackLaw P :=
  fun s z r ↦
    (exists_bellmanPolicyOp_eq_bellmanOp P
      (isSupLSC_bellmanOp_iterate P hLSC hV₀ (τ - 1 - s.1))
      (valueInit_le_bellmanOp_iterate P hV₀ (τ - 1 - s.1)) z r).choose

theorem periodicOptimalComponents_def (P : PrincipalProblem ιZ ιU ιD)
    (τ : ℕ) (Vbar : ValueFun P) (hV₀ : valueInit P ≤ Vbar) (hLSC : IsSupLSC P Vbar) :
    periodicOptimalComponents P τ Vbar hV₀ hLSC = fun s z r ↦
      (exists_bellmanPolicyOp_eq_bellmanOp P
        (isSupLSC_bellmanOp_iterate P hLSC hV₀ (τ - 1 - s.1))
        (valueInit_le_bellmanOp_iterate P hV₀ (τ - 1 - s.1)) z r).choose := rfl

/-- Stagewise attainment identity for `periodicOptimalComponents`. -/
theorem bellmanPolicyOp_periodicOptimalComponents (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} {Vbar : ValueFun P} (hV₀ : valueInit P ≤ Vbar) (hLSC : IsSupLSC P Vbar)
    (s : Fin τ) (z : ιZ → ℝ) (r : P.M → ℝ) :
    bellmanPolicyOp P (periodicOptimalComponents P τ Vbar hV₀ hLSC s z r)
      ((bellmanOp P)^[τ - 1 - s.1] Vbar) z r = (bellmanOp P)^[τ - s.1] Vbar z r := by
  have hspec := (exists_bellmanPolicyOp_eq_bellmanOp P
    (isSupLSC_bellmanOp_iterate P hLSC hV₀ (τ - 1 - s.1))
    (valueInit_le_bellmanOp_iterate P hV₀ (τ - 1 - s.1)) z r).choose_spec
  have hidx : τ - s.1 = (τ - 1 - s.1) + 1 := by omega
  rw [periodicOptimalComponents_def, hspec, hidx, Function.iterate_succ_apply']

/-- Unconditional periodic argmin synthesis for sup-norm lower semicontinuous `Vbar`: if `0 < τ`,
`valueInit P ≤ Vbar`, and `(bellmanOp P)^[τ] Vbar ≤ Vbar`, then `periodicOptimalComponents`
achieves worst-case cost at most `Vbar z₀ 0` and at most
`⨆ s : Fin τ, (bellmanOp P)^[s.1] Vbar z₀ 0`. -/
theorem principalWorstCost_periodicOptimalComponents_le (P : PrincipalProblem ιZ ιU ιD)
    {τ : ℕ} (hτ : 0 < τ) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar) (hLSC : IsSupLSC P Vbar) (hB : (bellmanOp P)^[τ] Vbar ≤ Vbar)
    (z₀ : ιZ → ℝ) :
    principalWorstCost P
      (periodicCausalPolicy P hτ (fun _ _ ↦ periodicOptimalComponents P τ Vbar hV₀ hLSC)) z₀ ≤
        Vbar z₀ 0 ∧
      principalWorstCost P
        (periodicCausalPolicy P hτ (fun _ _ ↦ periodicOptimalComponents P τ Vbar hV₀ hLSC)) z₀ ≤
          ⨆ s : Fin τ, (bellmanOp P)^[s.1] Vbar z₀ 0 :=
  principalWorstCost_periodic_argmin_le P hτ hV₀ hB
    (periodicOptimalComponents P τ Vbar hV₀ hLSC)
    (fun s z r _ ↦ bellmanPolicyOp_periodicOptimalComponents P hV₀ hLSC s z r) z₀

/-! ## Stationary 1-Periodic Bellman Inequality -/

/-- Stationary `1`-periodic Bellman bound (with `valueInit P ≤ Vbar` restored): if
`bellmanLawOp P η Vbar ≤ Vbar`, then every value iterate `valueIter P k` is bounded above by
`Vbar`. -/
theorem valueIter_le_of_bellmanLawOp_le (P : PrincipalProblem ιZ ιU ιD)
    (η : FeedbackLaw P) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar) (hη : bellmanLawOp P η Vbar ≤ Vbar) (k : ℕ) :
    valueIter P k ≤ Vbar :=
  valueIter_le_of_bellmanOp_le P hV₀ ((bellmanOp_le_bellmanLawOp P η Vbar).trans hη) k

/-- Stationary `1`-periodic Bellman synthesis (with `valueInit P ≤ Vbar` restored): if
`bellmanLawOp P η Vbar ≤ Vbar`, then `valueLimit P ≤ Vbar` and the stationary feedback policy
`u_t = η(z_t, r_t)` achieves infinite-horizon cost at most `Vbar z₀ 0`. -/
theorem principalWorstCost_of_bellmanLawOp_le (P : PrincipalProblem ιZ ιU ιD)
    (η : FeedbackLaw P) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar) (hη : bellmanLawOp P η Vbar ≤ Vbar) (z₀ : ιZ → ℝ) :
    valueLimit P ≤ Vbar ∧
      principalWorstCost P (feedbackCausalPolicy P (fun _ ↦ η)) z₀ ≤ Vbar z₀ 0 :=
  ⟨valueLimit_le_of_bellmanOp_le P hV₀ ((bellmanOp_le_bellmanLawOp P η Vbar).trans hη),
   principalWorstCost_feedbackCausalPolicy_le P η hV₀ (fun z r _ ↦ hη z r) z₀⟩

/-- Under `valueInit P ≤ Vbar`, `bellmanLawOp P η Vbar ≤ Vbar`, and finiteness of `Vbar` on bounded
information states, value iteration is bounded above by a real constant at every bounded
information state. -/
theorem exists_bound_valueIter_of_bellmanLawOp_le (P : PrincipalProblem ιZ ιU ιD)
    (η : FeedbackLaw P) {Vbar : ValueFun P}
    (hV₀ : valueInit P ≤ Vbar) (hη : bellmanLawOp P η Vbar ≤ Vbar)
    (hfin : ∀ z r, BoundedInfo r → Vbar z r < ⊤)
    (z : ιZ → ℝ) {r : P.M → ℝ} (hr : BoundedInfo r) :
    ∃ B : ℝ, ∀ k, valueIter P k z r ≤ (B : EReal) := by
  rw [← valueLimit_lt_top_iff_bddAbove]
  exact ((principalWorstCost_of_bellmanLawOp_le P η hV₀ hη z).1 z r).trans_lt (hfin z r hr)

end PeriodicTheorem

end Papers.arxiv_2409_04115

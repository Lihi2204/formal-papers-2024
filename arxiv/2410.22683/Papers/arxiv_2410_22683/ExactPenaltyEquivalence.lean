module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22683.ExactPenalty

/-!
# Exact Penalty Conic Reformulations and Bounded-Trace Dual Equivalence

This module formalizes the penalized conic program reformulations `(P_g)` and `(D_h)`
(`eq:conic-r-p`, `eq:conic-r-d`), the bounded-trace dual `(D_2)` (`eq:dual-relaxed-2`), and the
exact penalty equivalence results (`eq:equivalence-penalty`, `prop:exact-penalty-fucntion`,
`remark:exact-penalty`) of Liao–Ding–Zheng (`arXiv:2410.22683v1`):

1. **Penalized conic programs `(P_g)`, `(D_h)`, and `(D_2)`**: `primalPenalizedObj`,
   `primalPenalizedOptVal`, `primalPenalizedSolSet`, `dualPenalizedObj`, `dualPenalizedOptVal`,
   `dualPenalizedSolSet`, `dualTraceBoundedFeasible`, `dualTraceBoundedOptVal`, and
   `dualTraceBoundedSolSet`.
2. **Indicator reformulations (`eq:equivalence-penalty`)**: unconditional equivalence of optimal
   values and optimal solution sets when `g = δ_{S^n_+}` or `h = δ_{S^n_+}`.
3. **Primal exact penalty equivalence (`prop:exact-penalty-fucntion`)**: under strong duality, for
   any dual optimal `(y★, Z★) ∈ Ω_D` and `ρ > tr(Z★)`, the exact penalty program `(P_l)` agrees
   with `(P)` in optimal value, primal solution set, KKT subdifferential-preimage factorization
   `{X | A X = b} ∩ (∂l)⁻¹(-Z★)`, and dual optimal value of `(D_2)`, with `Ω_{D_2} ⊆ Ω_D`.
4. **Dual bounded-trace remark (`remark:exact-penalty`)**: `Ω_{D_2} = Ω_D` whenever `Ω_D` is
   nonempty and every `(y★, Z★) ∈ Ω_D` satisfies `tr(Z★) ≤ ρ`, together with an explicit `Fin 2`
   witness showing strict inclusion `Ω_{D_2} ⊂ Ω_D` when `ρ > tr(Z★)` holds for one optimal dual
   solution but fails for another even under both Slater conditions and strict complementarity.
5. **Dual exact penalty equivalence (`eq:equivalence-penalty`)**: under strong duality, for any
   primal optimal `X★ ∈ Ω_P` and `ρ > tr(X★)`, `(D_l)` agrees with `(D)` in optimal value and dual
   solution set.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2410_22683

section PrimalPenalizedPrograms

variable {n F : Type*} [Fintype n]

/-- Objective of the penalized primal conic program `(P_g)` (`eq:conic-r-p`):
`f_P(X) = ⟪C, X⟫ + g(X)`. -/
noncomputable def primalPenalizedObj (C : Matrix.SymmFrobenius n)
    (g : Matrix.SymmFrobenius n → EReal) (X : Matrix.SymmFrobenius n) : EReal :=
  (inner ℝ C X : EReal) + g X

section PrimalF

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Optimal value `f_P★` of `(P_g)` over `{X | A X = b}`. -/
noncomputable def primalPenalizedOptVal (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (g : Matrix.SymmFrobenius n → EReal) : EReal :=
  sInf ((primalPenalizedObj C g) '' {X : Matrix.SymmFrobenius n | A X = b})

/-- Optimal solution set `Ω_{P_2}` of `(P_g)` (`eq:conic-r-p`). Requiring finite objective
`primalPenalizedObj C g X ≠ ⊤` ensures infeasible points are excluded when `(P)` is infeasible. -/
def primalPenalizedSolSet (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (g : Matrix.SymmFrobenius n → EReal) :
    Set (Matrix.SymmFrobenius n) :=
  {X : Matrix.SymmFrobenius n |
    A X = b ∧ primalPenalizedObj C g X ≠ ⊤ ∧
      ∀ X' : Matrix.SymmFrobenius n, A X' = b →
        primalPenalizedObj C g X ≤ primalPenalizedObj C g X'}

@[simp] lemma mem_primalPenalizedSolSet_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {g : Matrix.SymmFrobenius n → EReal}
    {X : Matrix.SymmFrobenius n} :
    X ∈ primalPenalizedSolSet A b C g ↔
      A X = b ∧ primalPenalizedObj C g X ≠ ⊤ ∧
        ∀ X' : Matrix.SymmFrobenius n, A X' = b →
          primalPenalizedObj C g X ≤ primalPenalizedObj C g X' := .rfl

end PrimalF

end PrimalPenalizedPrograms

section DualPenalizedPrograms

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- Objective of the penalized dual conic program `(D_h)` (`eq:conic-r-d`):
`f_D(y, Z) = ⟪-b, y⟫ + h(Z)`. -/
noncomputable def dualPenalizedObj (b : F) (h : Matrix.SymmFrobenius n → EReal)
    (w : WithLp 2 (F × Matrix.SymmFrobenius n)) : EReal :=
  (inner ℝ (-b) w.fst : EReal) + h w.snd

/-- Optimal value `f_D★` of `(D_h)` over `{(y, Z) | A*(y) + Z = C}`. -/
noncomputable def dualPenalizedOptVal (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (h : Matrix.SymmFrobenius n → EReal) : EReal :=
  sInf ((dualPenalizedObj b h) ''
    {w : WithLp 2 (F × Matrix.SymmFrobenius n) | A.adjoint w.fst + w.snd = C})

/-- Optimal solution set of `(D_h)` (`eq:conic-r-d`). Requiring finite objective
`dualPenalizedObj b h w ≠ ⊤` ensures conic-infeasible pairs are excluded when `(D)` is infeasible.
-/
def dualPenalizedSolSet (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (h : Matrix.SymmFrobenius n → EReal) :
    Set (WithLp 2 (F × Matrix.SymmFrobenius n)) :=
  {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
    A.adjoint w.fst + w.snd = C ∧ dualPenalizedObj b h w ≠ ⊤ ∧
      ∀ w' : WithLp 2 (F × Matrix.SymmFrobenius n),
        A.adjoint w'.fst + w'.snd = C → dualPenalizedObj b h w ≤ dualPenalizedObj b h w'}

/-- Feasible set of the trace-bounded dual `(D_2)` (`eq:dual-relaxed-2`) of `(P_g)`. -/
def dualTraceBoundedFeasible (A : Matrix.SymmFrobenius n →L[ℝ] F)
    (C : Matrix.SymmFrobenius n) (ρ : ℝ) : Set (WithLp 2 (F × Matrix.SymmFrobenius n)) :=
  {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
    A.adjoint w.fst + w.snd = C ∧ w.snd ∈ ProperCone.psdCone n ∧ w.snd.toMatrix.trace ≤ ρ}

/-- Optimal value of the trace-bounded dual `(D_2)` (`eq:dual-relaxed-2`). -/
noncomputable def dualTraceBoundedOptVal (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (ρ : ℝ) : EReal :=
  sSup ((fun w : WithLp 2 (F × Matrix.SymmFrobenius n) ↦ (inner ℝ b w.fst : EReal)) ''
    dualTraceBoundedFeasible A C ρ)

/-- Optimal solution set `Ω_{D_2}` of the trace-bounded dual `(D_2)` (`eq:dual-relaxed-2`). -/
def dualTraceBoundedSolSet (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) (ρ : ℝ) : Set (WithLp 2 (F × Matrix.SymmFrobenius n)) :=
  {w ∈ dualTraceBoundedFeasible A C ρ |
    ∀ w' ∈ dualTraceBoundedFeasible A C ρ, inner ℝ b w'.fst ≤ inner ℝ b w.fst}

@[simp] lemma mem_dualPenalizedSolSet_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {h : Matrix.SymmFrobenius n → EReal}
    {w : WithLp 2 (F × Matrix.SymmFrobenius n)} :
    w ∈ dualPenalizedSolSet A b C h ↔
      A.adjoint w.fst + w.snd = C ∧ dualPenalizedObj b h w ≠ ⊤ ∧
        ∀ w' : WithLp 2 (F × Matrix.SymmFrobenius n),
          A.adjoint w'.fst + w'.snd = C → dualPenalizedObj b h w ≤ dualPenalizedObj b h w' := .rfl

@[simp] lemma mem_dualTraceBoundedFeasible_iff {A : Matrix.SymmFrobenius n →L[ℝ] F}
    {C : Matrix.SymmFrobenius n} {ρ : ℝ} {w : WithLp 2 (F × Matrix.SymmFrobenius n)} :
    w ∈ dualTraceBoundedFeasible A C ρ ↔
      A.adjoint w.fst + w.snd = C ∧ w.snd ∈ ProperCone.psdCone n ∧ w.snd.toMatrix.trace ≤ ρ :=
  .rfl

@[simp] lemma mem_dualTraceBoundedSolSet_iff {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {ρ : ℝ} {w : WithLp 2 (F × Matrix.SymmFrobenius n)} :
    w ∈ dualTraceBoundedSolSet A b C ρ ↔
      w ∈ dualTraceBoundedFeasible A C ρ ∧
        ∀ w' ∈ dualTraceBoundedFeasible A C ρ, inner ℝ b w'.fst ≤ inner ℝ b w.fst := .rfl

end DualPenalizedPrograms

/-! ### Indicator Equivalence (`eq:equivalence-penalty`) -/

section IndicatorEquivalence

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F]

section PrimalIndicator

variable [NormedSpace ℝ F]

/-- Indicator equivalence on `(P_g)` (`eq:equivalence-penalty`): `f_{P,δ}` has optimal value `p★`
and optimal solution set `Ω_P`. -/
theorem primalPenalized_indicator_eq (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) :
    primalPenalizedOptVal A b C (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) =
        (ProperCone.psdCone n).primalOptVal A b C ∧
      primalPenalizedSolSet A b C (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) =
        primalSolSet A b C := by
  have hval : primalPenalizedOptVal A b C
      (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) =
      (ProperCone.psdCone n).primalOptVal A b C := by
    rw [primalPenalizedOptVal, ProperCone.primalOptVal_def]
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨X, hX, rfl⟩
      rw [ProperCone.mem_primalFeasible_iff] at hX
      refine sInf_le ⟨X, hX.2, ?_⟩
      simp [primalPenalizedObj, MonotoneOperator.indicatorEReal_of_mem hX.1]
    · refine le_sInf ?_
      rintro _ ⟨X, hAX, rfl⟩
      by_cases hXK : X ∈ ProperCone.psdCone n
      · rw [primalPenalizedObj, MonotoneOperator.indicatorEReal_of_mem hXK, add_zero]
        exact sInf_le ⟨X, ⟨hXK, hAX⟩, rfl⟩
      · rw [primalPenalizedObj, MonotoneOperator.indicatorEReal_of_notMem hXK,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  refine ⟨hval, ?_⟩
  ext X
  simp only [mem_primalPenalizedSolSet_iff, mem_primalSolSet_iff, ProperCone.isPrimalOptimal_iff,
    ProperCone.mem_primalFeasible_iff, primalPenalizedObj]
  constructor
  · rintro ⟨hAX, hne, hmin⟩
    have hXK : X ∈ ProperCone.psdCone n := by
      by_contra hnot
      rw [MonotoneOperator.indicatorEReal_of_notMem hnot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hne
      exact hne rfl
    refine ⟨⟨hXK, hAX⟩, fun X' ⟨hX'K, hAX'⟩ ↦ ?_⟩
    have hle := hmin X' hAX'
    rwa [MonotoneOperator.indicatorEReal_of_mem hXK, add_zero,
      MonotoneOperator.indicatorEReal_of_mem hX'K, add_zero, EReal.coe_le_coe_iff] at hle
  · rintro ⟨⟨hXK, hAX⟩, hmin⟩
    refine ⟨hAX, ?_, fun X' hAX' ↦ ?_⟩
    · rw [MonotoneOperator.indicatorEReal_of_mem hXK, add_zero]
      exact EReal.coe_ne_top _
    · rw [MonotoneOperator.indicatorEReal_of_mem hXK, add_zero]
      by_cases hX'K : X' ∈ ProperCone.psdCone n
      · rw [MonotoneOperator.indicatorEReal_of_mem hX'K, add_zero, EReal.coe_le_coe_iff]
        exact hmin X' ⟨hX'K, hAX'⟩
      · rw [MonotoneOperator.indicatorEReal_of_notMem hX'K,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top

end PrimalIndicator

section DualIndicator

variable [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Indicator equivalence on `(D_h)` (`eq:equivalence-penalty`): `f_{D,δ}` has optimal value
`-d★` and optimal solution set `Ω_D`. -/
theorem dualPenalized_indicator_eq (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F)
    (C : Matrix.SymmFrobenius n) :
    dualPenalizedOptVal A b C (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) =
        -(ProperCone.psdCone n).dualOptVal A b C ∧
      dualPenalizedSolSet A b C (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) =
        dualSolSet A b C := by
  have hval : dualPenalizedOptVal A b C
      (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) =
      -(ProperCone.psdCone n).dualOptVal A b C := by
    refine le_antisymm ?_ ?_
    · rw [EReal.le_neg, ProperCone.dualOptVal_le_iff]
      intro y hy
      rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff] at hy
      let w : WithLp 2 (F × Matrix.SymmFrobenius n) := WithLp.toLp 2 (y, C - A.adjoint y)
      have hfeas : A.adjoint w.fst + w.snd = C := add_sub_cancel _ _
      have hle : dualPenalizedOptVal A b C
          (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) ≤
          dualPenalizedObj b (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) w :=
        sInf_le ⟨w, hfeas, rfl⟩
      have hw_val : dualPenalizedObj b
          (MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)) w =
          -(inner ℝ b y : EReal) := by
        simp [dualPenalizedObj, w, MonotoneOperator.indicatorEReal_of_mem hy, inner_neg_left]
      rw [hw_val] at hle
      exact EReal.le_neg.mp hle
    · refine le_sInf ?_
      rintro _ ⟨w, heq, rfl⟩
      by_cases hZK : w.snd ∈ ProperCone.psdCone n
      · rw [dualPenalizedObj, MonotoneOperator.indicatorEReal_of_mem hZK, add_zero,
          inner_neg_left, EReal.coe_neg, EReal.neg_le_neg_iff]
        have hy : w.fst ∈ (ProperCone.psdCone n).dualFeasible A C := by
          rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff]
          rwa [sub_eq_of_eq_add' heq.symm]
        exact ProperCone.le_dualOptVal_of_mem hy
      · rw [dualPenalizedObj, MonotoneOperator.indicatorEReal_of_notMem hZK,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
  refine ⟨hval, ?_⟩
  ext w
  simp only [mem_dualPenalizedSolSet_iff, mem_dualSolSet_iff, ProperCone.isDualOptimal_iff,
    ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff, dualPenalizedObj]
  constructor
  · rintro ⟨heq, hne, hmin⟩
    have hZK : w.snd ∈ ProperCone.psdCone n := by
      by_contra hnot
      rw [MonotoneOperator.indicatorEReal_of_notMem hnot,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hne
      exact hne rfl
    have hfeas : C - A.adjoint w.fst ∈ ProperCone.psdCone n := by
      rwa [sub_eq_of_eq_add' heq.symm]
    refine ⟨⟨hfeas, fun y' hy' ↦ ?_⟩, heq⟩
    let w' : WithLp 2 (F × Matrix.SymmFrobenius n) := WithLp.toLp 2 (y', C - A.adjoint y')
    have hle := hmin w' (add_sub_cancel _ _)
    have hw'_Z : w'.snd ∈ ProperCone.psdCone n := hy'
    rw [MonotoneOperator.indicatorEReal_of_mem hZK, add_zero,
      MonotoneOperator.indicatorEReal_of_mem hw'_Z, add_zero, inner_neg_left, inner_neg_left,
      EReal.coe_le_coe_iff] at hle
    exact neg_le_neg_iff.mp hle
  · rintro ⟨⟨hfeas, hmax⟩, heq⟩
    have hZK : w.snd ∈ ProperCone.psdCone n := by rwa [sub_eq_of_eq_add' heq.symm] at hfeas
    refine ⟨heq, ?_, fun w' heq' ↦ ?_⟩
    · rw [MonotoneOperator.indicatorEReal_of_mem hZK, add_zero]
      exact EReal.coe_ne_top _
    · rw [MonotoneOperator.indicatorEReal_of_mem hZK, add_zero]
      by_cases hZ'K : w'.snd ∈ ProperCone.psdCone n
      · rw [MonotoneOperator.indicatorEReal_of_mem hZ'K, add_zero, inner_neg_left, inner_neg_left,
          EReal.coe_le_coe_iff, neg_le_neg_iff]
        have hy' : C - A.adjoint w'.fst ∈ ProperCone.psdCone n := by
          rwa [sub_eq_of_eq_add' heq'.symm]
        exact hmax w'.fst hy'
      · rw [MonotoneOperator.indicatorEReal_of_notMem hZ'K,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top

end DualIndicator

end IndicatorEquivalence

/-! ### Exact Penalty Equivalences (`prop:exact-penalty-fucntion`, `remark:exact-penalty`) -/

section ExactPenaltyEquivalence

variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

private lemma dual_pairing_le_primalPenalizedObj {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {w : WithLp 2 (F × Matrix.SymmFrobenius n)}
    (hwZ : w.snd ∈ ProperCone.psdCone n) (hwEq : A.adjoint w.fst + w.snd = C) {ρ : ℝ}
    {X : Matrix.SymmFrobenius n} (hAX : A X = b) :
    inner ℝ b w.fst + (ρ - w.snd.toMatrix.trace) * nonnegNegMaxEig X ≤
      inner ℝ C X + exactPenalty ρ X := by
  have hCX : inner ℝ C X = inner ℝ b w.fst - inner ℝ w.snd (-X) := by
    calc inner ℝ C X = inner ℝ (A.adjoint w.fst + w.snd) X := by rw [hwEq]
      _ = inner ℝ (A.adjoint w.fst) X + inner ℝ w.snd X := inner_add_left _ _ _
      _ = inner ℝ w.fst (A X) - inner ℝ w.snd (-X) := by
            rw [A.adjoint_inner_left, inner_neg_right, sub_neg_eq_add]
      _ = inner ℝ b w.fst - inner ℝ w.snd (-X) := by rw [hAX, real_inner_comm]
  have hneg := inner_neg_le_nonnegNegMaxEig_mul_trace X hwZ
  rw [hCX, exactPenalty_def]
  linarith

/-- **Primal exact penalty equivalence (`prop:exact-penalty-fucntion`, `eq:equivalence-penalty`)**:
under strong duality, given any dual optimal `(y★, Z★) ∈ Ω_D` and `ρ > tr(Z★)`:
1. `f_{P,l}★ = p★` and `Ω_{P_2} = Ω_P`;
2. `(D_2)` has optimal value `d★`, `Ω_{D_2} ⊆ Ω_D`, and `(y★, Z★) ∈ Ω_{D_2}`;
3. `Ω_{P_2} = {X | A X = b} ∩ (∂l)⁻¹(-Z★)`. -/
theorem primalPenalized_exactPenalty_eq {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {w : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hw : w ∈ dualSolSet A b C)
    (hρ : w.snd.toMatrix.trace < ρ) :
    let g : Matrix.SymmFrobenius n → EReal := fun Y ↦ (exactPenalty ρ Y : EReal)
    primalPenalizedOptVal A b C g = (ProperCone.psdCone n).primalOptVal A b C ∧
      primalPenalizedSolSet A b C g = primalSolSet A b C ∧
      dualTraceBoundedOptVal A b C ρ = (ProperCone.psdCone n).dualOptVal A b C ∧
      dualTraceBoundedSolSet A b C ρ ⊆ dualSolSet A b C ∧
      w ∈ dualTraceBoundedSolSet A b C ρ ∧
      primalPenalizedSolSet A b C g =
        {X : Matrix.SymmFrobenius n | A X = b} ∩
          {X : Matrix.SymmFrobenius n |
            -w.snd ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n)) g X} := by
  intro g
  obtain ⟨hwZ, hwEq, hwVal⟩ := mem_dualSolSet_iff_val.mp hw
  have hgap_pos : 0 < ρ - w.snd.toMatrix.trace := sub_pos.mpr hρ
  have hoptVal : primalPenalizedOptVal A b C g = (ProperCone.psdCone n).primalOptVal A b C := by
    rw [primalPenalizedOptVal, ProperCone.primalOptVal_def]
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨X, hX, rfl⟩
      rw [ProperCone.mem_primalFeasible_iff] at hX
      refine sInf_le ⟨X, hX.2, ?_⟩
      simp [primalPenalizedObj, g, exactPenalty_of_mem_psdCone ρ hX.1]
    · rw [← ProperCone.primalOptVal_def, hsd, hwVal]
      refine le_sInf ?_
      rintro _ ⟨X, hAX, rfl⟩
      change (inner ℝ b w.fst : EReal) ≤ (inner ℝ C X : EReal) + (exactPenalty ρ X : EReal)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hbound := dual_pairing_le_primalPenalizedObj hwZ hwEq (ρ := ρ) hAX
      have hnn : 0 ≤ (ρ - w.snd.toMatrix.trace) * nonnegNegMaxEig X :=
        mul_nonneg hgap_pos.le (nonnegNegMaxEig_nonneg X)
      linarith
  have hsolEq : primalPenalizedSolSet A b C g = primalSolSet A b C := by
    ext X
    simp only [mem_primalPenalizedSolSet_iff, mem_primalSolSet_iff_val, primalPenalizedObj, g]
    constructor
    · rintro ⟨hAX, _, hmin⟩
      have hle_opt : (inner ℝ C X : EReal) + (exactPenalty ρ X : EReal) ≤
          (ProperCone.psdCone n).primalOptVal A b C := by
        rw [← hoptVal, primalPenalizedOptVal]
        exact le_sInf fun v ⟨X', hAX', hv⟩ ↦ hv ▸ hmin X' hAX'
      rw [hsd, hwVal, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_opt
      have hbound := dual_pairing_le_primalPenalizedObj hwZ hwEq (ρ := ρ) hAX
      have hmul_le : (ρ - w.snd.toMatrix.trace) * nonnegNegMaxEig X ≤ 0 := by linarith
      have hnonneg0 : nonnegNegMaxEig X = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hmul_le hgap_pos) (nonnegNegMaxEig_nonneg X)
      have hXK : X ∈ ProperCone.psdCone n := nonnegNegMaxEig_eq_zero_iff.mp hnonneg0
      rw [exactPenalty_of_mem_psdCone ρ hXK, add_zero] at hle_opt
      have hval_ge : inner ℝ b w.fst ≤ inner ℝ C X := by
        have h1 : inner ℝ b w.fst + 0 ≤ inner ℝ C X + 0 := by
          simpa [hnonneg0, exactPenalty_of_mem_psdCone ρ hXK] using hbound
        linarith
      refine ⟨hXK, hAX, ?_⟩
      rw [hsd, hwVal, EReal.coe_eq_coe_iff]
      linarith
    · rintro ⟨hXK, hAX, hval⟩
      refine ⟨hAX, by rw [← EReal.coe_add]; exact EReal.coe_ne_top _, fun X' hAX' ↦ ?_⟩
      rw [exactPenalty_of_mem_psdCone ρ hXK, EReal.coe_zero, add_zero, ← hval, hsd, hwVal]
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hbound := dual_pairing_le_primalPenalizedObj hwZ hwEq (ρ := ρ) hAX'
      have hnn : 0 ≤ (ρ - w.snd.toMatrix.trace) * nonnegNegMaxEig X' :=
        mul_nonneg hgap_pos.le (nonnegNegMaxEig_nonneg X')
      linarith
  have hw_feas : w ∈ dualTraceBoundedFeasible A C ρ := ⟨hwEq, hwZ, hρ.le⟩
  have hD2_val : dualTraceBoundedOptVal A b C ρ = (ProperCone.psdCone n).dualOptVal A b C := by
    refine le_antisymm ?_ ?_
    · refine sSup_le ?_
      rintro _ ⟨w', hw', rfl⟩
      have hy' : w'.fst ∈ (ProperCone.psdCone n).dualFeasible A C := by
        rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff]
        have heq : C - A.adjoint w'.fst = w'.snd := sub_eq_of_eq_add' hw'.1.symm
        rw [heq]; exact hw'.2.1
      exact ProperCone.le_dualOptVal_of_mem hy'
    · rw [hwVal]
      exact le_sSup ⟨w, hw_feas, rfl⟩
  have hw_D2 : w ∈ dualTraceBoundedSolSet A b C ρ := by
    refine ⟨hw_feas, fun w' hw' ↦ ?_⟩
    have hle := le_sSup (s := (fun u : WithLp 2 (F × Matrix.SymmFrobenius n) ↦
        (inner ℝ b u.fst : EReal)) '' dualTraceBoundedFeasible A C ρ) ⟨w', hw', rfl⟩
    change (inner ℝ b w'.fst : EReal) ≤ dualTraceBoundedOptVal A b C ρ at hle
    rw [hD2_val, hwVal, EReal.coe_le_coe_iff] at hle
    exact hle
  have hD2_sub : dualTraceBoundedSolSet A b C ρ ⊆ dualSolSet A b C := by
    intro w' hw'
    rw [mem_dualSolSet_iff_val]
    refine ⟨hw'.1.2.1, hw'.1.1, ?_⟩
    have hge : inner ℝ b w.fst ≤ inner ℝ b w'.fst := hw'.2 w hw_feas
    have hle : inner ℝ b w'.fst ≤ inner ℝ b w.fst := hw_D2.2 w' hw'.1
    rw [hwVal, EReal.coe_eq_coe_iff]
    exact le_antisymm hge hle
  have hkkt : primalPenalizedSolSet A b C g =
      {X : Matrix.SymmFrobenius n | A X = b} ∩
        {X : Matrix.SymmFrobenius n |
          -w.snd ∈ TauCeti.subdifferential (innerₗ (Matrix.SymmFrobenius n)) g X} := by
    rw [hsolEq, primalSolSet_eq_affine_inter_normalCone hsd hw,
      (preimage_subdifferential_exactPenalty_eq hwZ hρ).1,
      (preimage_subdifferential_exactPenalty_eq hwZ hρ).2]
  exact ⟨hoptVal, hsolEq, hD2_val, hD2_sub, hw_D2, hkkt⟩

/-- **Remark on `(D_2)` (`remark:exact-penalty`)**: if `Ω_D` is nonempty and every optimal dual
solution `(y★, Z★) ∈ Ω_D` satisfies `tr(Z★) ≤ ρ`, then `(D_2)` has the same optimal value and
solution set as `(D)` (`Ω_{D_2} = Ω_D`). -/
theorem dualTraceBoundedSolSet_eq_dualSolSet {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {ρ : ℝ} (hD_ne : (dualSolSet A b C).Nonempty)
    (hbound : ∀ w ∈ dualSolSet A b C, w.snd.toMatrix.trace ≤ ρ) :
    dualTraceBoundedOptVal A b C ρ = (ProperCone.psdCone n).dualOptVal A b C ∧
      dualTraceBoundedSolSet A b C ρ = dualSolSet A b C := by
  obtain ⟨w₀, hw₀⟩ := hD_ne
  obtain ⟨hw₀Z, hw₀Eq, hw₀Val⟩ := mem_dualSolSet_iff_val.mp hw₀
  have hw₀_feas : w₀ ∈ dualTraceBoundedFeasible A C ρ := ⟨hw₀Eq, hw₀Z, hbound w₀ hw₀⟩
  have hval : dualTraceBoundedOptVal A b C ρ = (ProperCone.psdCone n).dualOptVal A b C := by
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨w', hw', rfl⟩
      have hy' : w'.fst ∈ (ProperCone.psdCone n).dualFeasible A C := by
        rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff,
          sub_eq_of_eq_add' hw'.1.symm]
        exact hw'.2.1
      exact ProperCone.le_dualOptVal_of_mem hy'
    · rw [hw₀Val]
      exact le_sSup ⟨w₀, hw₀_feas, rfl⟩
  refine ⟨hval, ?_⟩
  ext w
  simp only [mem_dualTraceBoundedSolSet_iff, mem_dualTraceBoundedFeasible_iff,
    mem_dualSolSet_iff_val]
  refine ⟨fun ⟨⟨heq, hZ, _⟩, hmax⟩ ↦ ⟨hZ, heq, ?_⟩, fun ⟨hZ, heq, hvalw⟩ ↦ ⟨⟨heq, hZ, ?_⟩, ?_⟩⟩
  · have hge : inner ℝ b w₀.fst ≤ inner ℝ b w.fst := hmax w₀ hw₀_feas
    have hy : w.fst ∈ (ProperCone.psdCone n).dualFeasible A C := by
      rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff,
        sub_eq_of_eq_add' heq.symm]
      exact hZ
    have hle := ProperCone.le_dualOptVal_of_mem (b := b) hy
    rw [hw₀Val, EReal.coe_le_coe_iff] at hle
    rw [hw₀Val, EReal.coe_eq_coe_iff]
    exact le_antisymm hge hle
  · exact hbound w (mem_dualSolSet_iff_val.mpr ⟨hZ, heq, hvalw⟩)
  · intro w' hw'
    have hy' : w'.fst ∈ (ProperCone.psdCone n).dualFeasible A C := by
      rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff,
        sub_eq_of_eq_add' hw'.1.symm]
      exact hw'.2.1
    have hle := ProperCone.le_dualOptVal_of_mem (b := b) hy'
    rw [hvalw, EReal.coe_le_coe_iff] at hle
    exact hle

/-- Explicit `Fin 2` witness for `remark:exact-penalty`: a strictly feasible, strictly
complementary SDP with `ρ = 3` satisfying `tr(Z★) < ρ` for `(y★, Z★) = (1, diag(0, 2)) ∈ Ω_D`
while `(-1, diag(4, 0)) ∈ Ω_D \ Ω_{D_2}`, giving `Ω_{D_2} ⊂ Ω_D`. -/
theorem dualTraceBoundedSolSet_ssubset_witness :
    ∃ (A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] ℝ) (b : ℝ) (C : Matrix.SymmFrobenius (Fin 2))
      (ρ : ℝ) (w₁ w₂ : WithLp 2 (ℝ × Matrix.SymmFrobenius (Fin 2))),
      (ProperCone.psdCone (Fin 2)).HasPrimalSlater A b ∧
      (ProperCone.psdCone (Fin 2)).HasDualSlater A C ∧
      sdpStrongDuality A b C ∧
      IsStrictComplementarity A b C ∧
      w₁ ∈ dualSolSet A b C ∧ w₁.snd.toMatrix.trace < ρ ∧
      dualTraceBoundedSolSet A b C ρ ⊂ dualSolSet A b C ∧
      w₂ ∈ dualSolSet A b C ∧ w₂ ∉ dualTraceBoundedSolSet A b C ρ := by
  let mkDiag : (Fin 2 → ℝ) → Matrix.SymmFrobenius (Fin 2) := fun d ↦
    Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal d)
      (by rw [Matrix.IsSymm, Matrix.diagonal_transpose])
  let A₁ : Matrix.SymmFrobenius (Fin 2) := mkDiag fun i ↦ if i = 0 then 2 else -1
  let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun X := inner ℝ A₁ X
        map_add' _ _ := inner_add_right _ _ _
        map_smul' _ _ := inner_smul_right _ _ _ }
  have hAdj (y : ℝ) : A.adjoint y = y • A₁ := by
    apply ext_inner_left ℝ; intro X
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right]
    change inner ℝ (inner ℝ A₁ X) y = y * inner ℝ X A₁
    rw [RCLike.inner_apply, conj_trivial, real_inner_comm X A₁, mul_comm]
  let b : ℝ := 0
  let C : Matrix.SymmFrobenius (Fin 2) := mkDiag fun i ↦ if i = 0 then 2 else 1
  let ρ : ℝ := 3
  let X_sl : Matrix.SymmFrobenius (Fin 2) := mkDiag fun i ↦ if i = 0 then 1 else 2
  have hAX_sl : A X_sl = b := by
    change inner ℝ A₁ X_sl = 0
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
    dsimp only [A₁, X_sl, mkDiag]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hX_sl_pd : X_sl.toMatrix.PosDef := by
    dsimp only [X_sl, mkDiag]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hP_sl : (ProperCone.psdCone (Fin 2)).HasPrimalSlater A b :=
    ProperCone.hasPrimalSlater_psdCone_iff.mpr ⟨X_sl, hX_sl_pd, hAX_sl⟩
  have hC_pd : (C - A.adjoint 0).toMatrix.PosDef := by
    rw [map_zero, sub_zero]
    dsimp only [C, mkDiag]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hD_sl : (ProperCone.psdCone (Fin 2)).HasDualSlater A C :=
    ProperCone.hasDualSlater_psdCone_iff.mpr ⟨0, hC_pd⟩
  have hsd : sdpStrongDuality A b C :=
    (ProperCone.HasDualSlater.dualOptVal_eq_primalOptVal hD_sl).symm
  have hkkt0 : (ProperCone.psdCone (Fin 2)).IsPrimalOptimal A b C 0 ∧
      (ProperCone.psdCone (Fin 2)).IsDualOptimal A b C 0 := by
    have hk := (ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff (A := A) (b := b)
      (C := C) (X := 0) (y := 0)).mpr ⟨Matrix.PosSemidef.zero, by simp [b], hC_pd.posSemidef,
        by simp⟩
    exact ⟨hk.1, hk.2.1⟩
  have hSC : IsStrictComplementarity A b C := by
    refine ⟨0, WithLp.toLp 2 (0, C), hkkt0.1, ⟨hkkt0.2, by simp [hAdj]⟩, ?_⟩
    simpa [map_zero, sub_zero] using hC_pd
  have hdual_val : (ProperCone.psdCone (Fin 2)).dualOptVal A b C = (0 : EReal) := by
    rw [(ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hkkt0.2).2]
    simp [b]
  let Z₁ : Matrix.SymmFrobenius (Fin 2) := mkDiag fun i ↦ if i = 0 then 0 else 2
  let Z₂ : Matrix.SymmFrobenius (Fin 2) := mkDiag fun i ↦ if i = 0 then 4 else 0
  let w₁ : WithLp 2 (ℝ × Matrix.SymmFrobenius (Fin 2)) := WithLp.toLp 2 (1, Z₁)
  let w₂ : WithLp 2 (ℝ × Matrix.SymmFrobenius (Fin 2)) := WithLp.toLp 2 (-1, Z₂)
  have hZ₁_psd : Z₁ ∈ ProperCone.psdCone (Fin 2) := by
    rw [ProperCone.mem_psdCone_iff]
    dsimp only [Z₁, mkDiag]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hZ₂_psd : Z₂ ∈ ProperCone.psdCone (Fin 2) := by
    rw [ProperCone.mem_psdCone_iff]
    dsimp only [Z₂, mkDiag]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hw₁_fst : w₁.fst = 1 := rfl
  have hw₁_snd : w₁.snd = Z₁ := rfl
  have hw₂_fst : w₂.fst = -1 := rfl
  have hw₂_snd : w₂.snd = Z₂ := rfl
  have heq₁ : A.adjoint w₁.fst + w₁.snd = C := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [hw₁_fst, hw₁_snd, hAdj, one_smul, map_add]
    dsimp only [A₁, Z₁, C, mkDiag]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]); norm_num
  have heq₂ : A.adjoint w₂.fst + w₂.snd = C := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [hw₂_fst, hw₂_snd, hAdj, map_add, map_smul]
    dsimp only [A₁, Z₂, C, mkDiag]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]); norm_num
  have hw₁_mem : w₁ ∈ dualSolSet A b C :=
    mem_dualSolSet_iff_val.mpr ⟨hZ₁_psd, heq₁, by rw [hdual_val]; simp [b]⟩
  have hw₂_mem : w₂ ∈ dualSolSet A b C :=
    mem_dualSolSet_iff_val.mpr ⟨hZ₂_psd, heq₂, by rw [hdual_val]; simp [b]⟩
  have htr₁ : w₁.snd.toMatrix.trace < ρ := by
    rw [hw₁_snd]
    dsimp only [Z₁, mkDiag, ρ]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have htr₂ : ρ < w₂.snd.toMatrix.trace := by
    rw [hw₂_snd]
    dsimp only [Z₂, mkDiag, ρ]
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.trace_diagonal, Fin.sum_univ_two]
    norm_num
  have hsub := (primalPenalized_exactPenalty_eq hsd hw₁_mem htr₁).2.2.2.1
  have hw₂_not : w₂ ∉ dualTraceBoundedSolSet A b C ρ := fun hmem ↦ by
    linarith [hmem.1.2.2]
  exact ⟨A, b, C, ρ, w₁, w₂, hP_sl, hD_sl, hsd, hSC, hw₁_mem, htr₁,
    ⟨hsub, fun hsup ↦ hw₂_not (hsup hw₂_mem)⟩, hw₂_mem, hw₂_not⟩

private lemma primal_pairing_le_dualPenalizedObj {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X : Matrix.SymmFrobenius n} (hXK : X ∈ ProperCone.psdCone n) (hAX : A X = b) {ρ : ℝ}
    {w : WithLp 2 (F × Matrix.SymmFrobenius n)} (heq : A.adjoint w.fst + w.snd = C) :
    -inner ℝ C X + (ρ - X.toMatrix.trace) * nonnegNegMaxEig w.snd ≤
      inner ℝ (-b) w.fst + exactPenalty ρ w.snd := by
  have hby : inner ℝ (-b) w.fst = -inner ℝ C X - inner ℝ X (-w.snd) := by
    calc inner ℝ (-b) w.fst = -inner ℝ (A X) w.fst := by rw [inner_neg_left, hAX]
      _ = -inner ℝ X (A.adjoint w.fst) := by rw [← A.adjoint_inner_right]
      _ = -inner ℝ X (C - w.snd) := by rw [sub_eq_of_eq_add heq.symm]
      _ = -(inner ℝ X C - inner ℝ X w.snd) := by rw [inner_sub_right]
      _ = -inner ℝ C X - inner ℝ X (-w.snd) := by
            rw [real_inner_comm X C, inner_neg_right]; ring
  have hneg := inner_neg_le_nonnegNegMaxEig_mul_trace w.snd hXK
  rw [hby, exactPenalty_def]
  linarith

/-- **Dual exact penalty equivalence (`eq:equivalence-penalty`)**: under strong duality, for any
primal optimal `X★ ∈ Ω_P` and `ρ > tr(X★)`, the exact-penalized dual problem `(D_l)` has optimal
value `-d★` and optimal solution set `Ω_D`. -/
theorem dualPenalized_exactPenalty_eq {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X : Matrix.SymmFrobenius n} {ρ : ℝ} (hsd : sdpStrongDuality A b C)
    (hX : X ∈ primalSolSet A b C) (hρ : X.toMatrix.trace < ρ) :
    let h : Matrix.SymmFrobenius n → EReal := fun Z ↦ (exactPenalty ρ Z : EReal)
    dualPenalizedOptVal A b C h = -(ProperCone.psdCone n).dualOptVal A b C ∧
      dualPenalizedSolSet A b C h = dualSolSet A b C := by
  intro h
  obtain ⟨hXK, hAX, hXval⟩ := mem_primalSolSet_iff_val.mp hX
  have hgap_pos : 0 < ρ - X.toMatrix.trace := sub_pos.mpr hρ
  have hoptVal : dualPenalizedOptVal A b C h = -(ProperCone.psdCone n).dualOptVal A b C := by
    refine le_antisymm ?_ ?_
    · rw [EReal.le_neg, ProperCone.dualOptVal_le_iff]
      intro y hy
      rw [ProperCone.mem_dualFeasible_psdCone_iff, ← ProperCone.mem_psdCone_iff] at hy
      let w : WithLp 2 (F × Matrix.SymmFrobenius n) := WithLp.toLp 2 (y, C - A.adjoint y)
      have hfeas : A.adjoint w.fst + w.snd = C := add_sub_cancel _ _
      have hle : dualPenalizedOptVal A b C h ≤ dualPenalizedObj b h w := sInf_le ⟨w, hfeas, rfl⟩
      have hw_val : dualPenalizedObj b h w = -(inner ℝ b y : EReal) := by
        simp [dualPenalizedObj, h, w, exactPenalty_of_mem_psdCone ρ hy, inner_neg_left]
      rw [hw_val] at hle
      exact EReal.le_neg.mp hle
    · rw [← hsd, hXval]
      refine le_sInf ?_
      rintro _ ⟨w, heq, rfl⟩
      change (-(inner ℝ C X : EReal)) ≤
        (inner ℝ (-b) w.fst : EReal) + (exactPenalty ρ w.snd : EReal)
      rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hbound := primal_pairing_le_dualPenalizedObj hXK hAX (ρ := ρ) heq
      have hnn : 0 ≤ (ρ - X.toMatrix.trace) * nonnegNegMaxEig w.snd :=
        mul_nonneg hgap_pos.le (nonnegNegMaxEig_nonneg w.snd)
      linarith
  refine ⟨hoptVal, ?_⟩
  ext w
  simp only [mem_dualPenalizedSolSet_iff, mem_dualSolSet_iff_val, dualPenalizedObj, h]
  constructor
  · rintro ⟨heq, _, hmin⟩
    have hle_opt : (inner ℝ (-b) w.fst : EReal) + (exactPenalty ρ w.snd : EReal) ≤
        -(ProperCone.psdCone n).dualOptVal A b C := by
      rw [← hoptVal, dualPenalizedOptVal]
      exact le_sInf fun v ⟨w', heq', hv⟩ ↦ hv ▸ hmin w' heq'
    rw [← hsd, hXval, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_opt
    have hbound := primal_pairing_le_dualPenalizedObj hXK hAX (ρ := ρ) heq
    have hmul_le : (ρ - X.toMatrix.trace) * nonnegNegMaxEig w.snd ≤ 0 := by linarith
    have hnonneg0 : nonnegNegMaxEig w.snd = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hmul_le hgap_pos) (nonnegNegMaxEig_nonneg w.snd)
    have hZK : w.snd ∈ ProperCone.psdCone n := nonnegNegMaxEig_eq_zero_iff.mp hnonneg0
    rw [exactPenalty_of_mem_psdCone ρ hZK, add_zero, inner_neg_left] at hle_opt
    have hval_le : inner ℝ b w.fst ≤ inner ℝ C X := by
      have h1 : -inner ℝ C X + 0 ≤ -inner ℝ b w.fst + 0 := by
        simpa [hnonneg0, exactPenalty_of_mem_psdCone ρ hZK, inner_neg_left] using hbound
      linarith
    refine ⟨hZK, heq, ?_⟩
    rw [← hsd, hXval, EReal.coe_eq_coe_iff]
    linarith
  · rintro ⟨hZK, heq, hval⟩
    refine ⟨heq, by rw [← EReal.coe_add]; exact EReal.coe_ne_top _, fun w' heq' ↦ ?_⟩
    rw [exactPenalty_of_mem_psdCone ρ hZK, EReal.coe_zero, add_zero, inner_neg_left, EReal.coe_neg,
      ← hval, ← hsd, hXval]
    change (-(inner ℝ C X : EReal)) ≤
      (inner ℝ (-b) w'.fst : EReal) + (exactPenalty ρ w'.snd : EReal)
    rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hbound := primal_pairing_le_dualPenalizedObj hXK hAX (ρ := ρ) heq'
    have hnn : 0 ≤ (ρ - X.toMatrix.trace) * nonnegNegMaxEig w'.snd :=
      mul_nonneg hgap_pos.le (nonnegNegMaxEig_nonneg w'.snd)
    linarith

end ExactPenaltyEquivalence

end Papers.arxiv_2410_22683

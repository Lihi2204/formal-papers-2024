module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.TaylorModelArith

import Mathlib.Data.Fintype.BigOperators

/-!
# Arithmetic Circuit Evaluation on Taylor Models

Formalizes `ArithCircuit.evalTM`, `ArithCircuit.evalJacTM`, and `ArithCircuit.evalParamJacTM`
along with enclosure soundness, representability, and uniform `O(h + u)` convergence to box
evaluation (`Section 6.2` of `arXiv:2401.17973v1`).

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

/-! ### Part 4: Circuit evaluation on Taylor models (`evalTM`, `evalJacTM`, `evalParamJacTM`) -/

section CircuitTaylorModels

private def evalTMNodeAux {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) {ν : ℕ} (X : Fin n → TaylorModel ν)
    {size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    TaylorModel ν :=
  match nodes ⟨k, hk⟩ with
  | .input v => X v
  | .const c => constTM (ComplexRectInterval.singleton c)
  | .add a b => addTM mInt u hu0 hu1
      (evalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
      (evalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk))
  | .mul a b => mulTM mInt u hu0 hu1 I
      (evalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
      (evalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk))
termination_by k
decreasing_by all_goals exact Fin.isLt _

private lemma evalTMNodeAux_eq {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) {ν : ℕ} (X : Fin n → TaylorModel ν)
    {size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1) (k : ℕ) (hk : k < size) :
    evalTMNodeAux mInt u hu0 hu1 I X nodes k hk =
      match nodes ⟨k, hk⟩ with
      | .input v => X v
      | .const c => constTM (ComplexRectInterval.singleton c)
      | .add a b => addTM mInt u hu0 hu1
          (evalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
          (evalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk))
      | .mul a b => mulTM mInt u hu0 hu1 I
          (evalTMNodeAux mInt u hu0 hu1 I X nodes a.1 (Nat.lt_trans a.isLt hk))
          (evalTMNodeAux mInt u hu0 hu1 I X nodes b.1 (Nat.lt_trans b.isLt hk)) := by
  conv_lhs => unfold evalTMNodeAux

/-- Evaluate `C : ArithCircuit n m` in order-`ν` Taylor model arithmetic on `I`
(`Section 6.2`). -/
def ArithCircuit.evalTM {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    {ν : ℕ} (X : Fin n → TaylorModel ν) : Fin m → TaylorModel ν :=
  fun i ↦ evalTMNodeAux mInt u hu0 hu1 I X C.nodes (C.outputs i).1 (C.outputs i).2

/-- Evaluate the forward-AD Jacobian of `C` in order-`ν` Taylor model arithmetic on `I`. -/
@[expose] def ArithCircuit.evalJacTM {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    {ν : ℕ} (X : Fin n → TaylorModel ν) : Matrix (Fin m) (Fin n) (TaylorModel ν) :=
  fun i j ↦ (C.partialCircuit j).evalTM mInt u hu0 hu1 I X i

/-- Entrywise evaluation of `ArithCircuit.evalJacTM`. -/
@[simp] theorem ArithCircuit.evalJacTM_apply {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    {ν : ℕ} (X : Fin n → TaylorModel ν) (i : Fin m) (j : Fin n) :
    C.evalJacTM mInt u hu0 hu1 I X i j = (C.partialCircuit j).evalTM mInt u hu0 hu1 I X i := rfl

/-- Spatial Taylor-model Jacobian `□dF_{t+η}(X)` of `F_circ : ArithCircuit (n + 1) n` on `Y`. -/
@[expose] def ArithCircuit.evalParamJacTM {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    {ν : ℕ} (Y : Fin (n + 1) → TaylorModel ν) : Matrix (Fin n) (Fin n) (TaylorModel ν) :=
  fun i j ↦ (F_circ.partialCircuit (Fin.succ j)).evalTM mInt u hu0 hu1 I Y i

/-- Entrywise evaluation of `ArithCircuit.evalParamJacTM`. -/
@[simp] theorem ArithCircuit.evalParamJacTM_apply {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (I : RealInterval) {ν : ℕ} (Y : Fin (n + 1) → TaylorModel ν) (i j : Fin n) :
    F_circ.evalParamJacTM mInt u hu0 hu1 I Y i j =
      (F_circ.partialCircuit (Fin.succ j)).evalTM mInt u hu0 hu1 I Y i := rfl

private lemma evalTMNodeAux_zero {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    {ν : ℕ} (X : Fin n → TaylorModel ν) :
    ∀ (k : ℕ) (hk : k < C.size),
      evalTMNodeAux mInt u hu0 hu1 I X C.nodes k hk 0 =
        C.evalBoxNode mInt u hu0 hu1 (fun v ↦ X v 0) ⟨k, hk⟩ := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; rw [evalTMNodeAux_eq, C.evalBoxNode_eq]
    cases C.nodes ⟨k, hk⟩ with
    | input _ | const _ => rfl
    | add a b =>
      exact congrArg₂ (mInt.boxCAdd u hu0 hu1) (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
        (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
    | mul a b =>
      dsimp only; rw [mulTM_zero]
      exact congrArg₂ (mInt.boxCMul u hu0 hu1) (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
        (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))

/-- Constant-term (`k = 0`) slice of `C.evalTM` equals `C.evalBox` at the constant-term slice. -/
@[simp] theorem ArithCircuit.evalTM_zero {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval)
    {ν : ℕ} (X : Fin n → TaylorModel ν) (i : Fin m) :
    C.evalTM mInt u hu0 hu1 I X i 0 = C.evalBox mInt u hu0 hu1 (fun v ↦ X v 0) i := by
  rw [C.evalBox_apply]
  exact evalTMNodeAux_zero C mInt u hu0 hu1 I X (C.outputs i).1 (C.outputs i).2

/-- Enclosure soundness of `ArithCircuit.evalTM`. -/
theorem ArithCircuit.encloses_evalTM {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval}
    {ν : ℕ} {X : Fin n → TaylorModel ν} {g : Fin n → ℝ → ℂ}
    (hg : ∀ v : Fin n, Encloses (X v) I (g v)) (i : Fin m) :
    Encloses (C.evalTM mInt u hu0 hu1 I X i) I (fun η ↦ C.eval (fun v ↦ g v η) i) := by
  have hnode : ∀ (k : ℕ) (hk : k < C.size),
      Encloses (evalTMNodeAux mInt u hu0 hu1 I X C.nodes k hk) I
        (fun η ↦ C.evalNodeRing (RingHom.id ℂ) (fun v ↦ g v η) ⟨k, hk⟩) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rw [evalTMNodeAux_eq]
      have hring : (fun η ↦ C.evalNodeRing (RingHom.id ℂ) (fun v ↦ g v η) ⟨k, hk⟩) =
          match C.nodes ⟨k, hk⟩ with
          | .input v => g v
          | .const c => fun _ ↦ c
          | .add a b => fun η ↦
              C.evalNodeRing (RingHom.id ℂ) (fun v ↦ g v η) ⟨a.1, Nat.lt_trans a.isLt hk⟩ +
                C.evalNodeRing (RingHom.id ℂ) (fun v ↦ g v η) ⟨b.1, Nat.lt_trans b.isLt hk⟩
          | .mul a b => fun η ↦
              C.evalNodeRing (RingHom.id ℂ) (fun v ↦ g v η) ⟨a.1, Nat.lt_trans a.isLt hk⟩ *
                C.evalNodeRing (RingHom.id ℂ) (fun v ↦ g v η) ⟨b.1, Nat.lt_trans b.isLt hk⟩ := by
        ext η; rw [C.evalNodeRing_eq]; cases C.nodes ⟨k, hk⟩ <;> rfl
      rw [hring]; cases C.nodes ⟨k, hk⟩ with
      | input v => exact hg v
      | const c => exact encloses_constTM I ((ComplexRectInterval.mem_singleton c c).mpr rfl)
      | add a b =>
        exact encloses_addTM mInt hu0 hu1 (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
          (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
        exact encloses_mulTM mInt hu0 hu1 (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
          (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
  dsimp only [evalTM]; simpa only [← C.eval_apply] using hnode (C.outputs i).1 (C.outputs i).2

/-- Vector-enclosure form of `ArithCircuit.encloses_evalTM`. -/
theorem ArithCircuit.enclosesVec_evalTM {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval}
    {ν : ℕ} {X : Fin n → TaylorModel ν} {g : ℝ → Fin n → ℂ} (hg : EnclosesVec X I g) :
    EnclosesVec (C.evalTM mInt u hu0 hu1 I X) I (fun η ↦ C.eval (g η)) :=
  fun i ↦ C.encloses_evalTM mInt hu0 hu1 (fun v ↦ hg v) i

/-- Enclosure soundness of `ArithCircuit.evalJacTM` against `TauCeti.jacobiMatrixAt`. -/
theorem ArithCircuit.enclosesMat_evalJacTM {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval}
    {ν : ℕ} {X : Fin n → TaylorModel ν} {g : ℝ → Fin n → ℂ} (hg : EnclosesVec X I g) :
    EnclosesMat (C.evalJacTM mInt u hu0 hu1 I X) I
      (fun η ↦ TauCeti.jacobiMatrixAt C.toMvPolynomial (g η)) := fun i j ↦ by
  simpa only [evalJacTM_apply, eval_partialCircuit, ← TauCeti.jacobiMatrixAt_apply] using
    (C.partialCircuit j).encloses_evalTM mInt hu0 hu1 (fun v ↦ hg v) i

/-- Enclosure soundness of `ArithCircuit.evalParamJacTM` against the spatial Jacobian
submatrix. -/
theorem ArithCircuit.enclosesMat_evalParamJacTM {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {I : RealInterval} {ν : ℕ} {Y : Fin (n + 1) → TaylorModel ν} {g : ℝ → Fin (n + 1) → ℂ}
    (hg : EnclosesVec Y I g) :
    EnclosesMat (F_circ.evalParamJacTM mInt u hu0 hu1 I Y) I
      (fun η ↦ (TauCeti.jacobiMatrixAt F_circ.toMvPolynomial (g η)).submatrix id Fin.succ) :=
  fun i j ↦ F_circ.enclosesMat_evalJacTM mInt hu0 hu1 hg i (Fin.succ j)

/-- Representability preservation of `ArithCircuit.evalTM`. -/
theorem ArithCircuit.rep_evalTM {n m : ℕ} {C : ArithCircuit n m} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval}
    (hI : IsRepReal F I) (hC : C.HasRepConsts F) {ν : ℕ} {X : Fin n → TaylorModel ν}
    (hX : IsRepVecTM F X) : IsRepVecTM F (C.evalTM mInt u hu0 hu1 I X) := by
  have hnode : ∀ (k : ℕ) (hk : k < C.size),
      IsRepTM F (evalTMNodeAux mInt u hu0 hu1 I X C.nodes k hk) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rw [evalTMNodeAux_eq]; have hc_rep := hC ⟨k, hk⟩
      cases hnd : C.nodes ⟨k, hk⟩ with
      | input v => exact hX v
      | const _ =>
        rw [hnd] at hc_rep; exact rep_constTM mInt (complexRectInterval_singleton_rep hc_rep)
      | add a b =>
        exact rep_addTM mInt hu0 hu1 (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
          (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
        exact rep_mulTM mInt hu0 hu1 hI (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
          (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
  exact fun i ↦ hnode (C.outputs i).1 (C.outputs i).2

/-- Representability preservation of `ArithCircuit.evalJacTM`. -/
theorem ArithCircuit.rep_evalJacTM {n m : ℕ} {C : ArithCircuit n m} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval}
    (hI : IsRepReal F I) (hC : C.HasRepConsts F) {ν : ℕ} {X : Fin n → TaylorModel ν}
    (hX : IsRepVecTM F X) : IsRepMatTM F (C.evalJacTM mInt u hu0 hu1 I X) :=
  fun i j ↦ (C.partialCircuit j).rep_evalTM mInt hu0 hu1 hI
    (hasRepConsts_partialCircuit hC mInt.zero_mem mInt.one_mem j) hX i

/-- Representability preservation of `ArithCircuit.evalParamJacTM`. -/
theorem ArithCircuit.rep_evalParamJacTM {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval}
    (hI : IsRepReal F I) (hF : F_circ.HasRepConsts F) {ν : ℕ} {Y : Fin (n + 1) → TaylorModel ν}
    (hY : IsRepVecTM F Y) : IsRepMatTM F (F_circ.evalParamJacTM mInt u hu0 hu1 I Y) :=
  fun i j ↦ F_circ.rep_evalJacTM mInt hu0 hu1 hI hF hY i (Fin.succ j)

end CircuitTaylorModels

private lemma evalTMNodeAux_norm_bound {n : ℕ} {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {size : ℕ} (nodes : (i : Fin size) → CircuitNode n i.1) (ν : ℕ) {M₀ H₀ : ℝ}
    (hM₀ : 1 ≤ M₀) (hH₀ : 0 ≤ H₀) :
    ∀ (k : ℕ) (hk : k < size), ∃ B ≥ 1,
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval} {X : Fin n → TaylorModel ν},
        I.abs.hi ≤ H₀ → (∀ v j, complexBoxNorm (X v j) ≤ M₀) →
        ∀ j : Fin (ν + 2),
          complexBoxNorm (evalTMNodeAux mInt u hu0 hu1 I X nodes k hk j) ≤ B := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; cases hnd : nodes ⟨k, hk⟩ with
    | input v => exact ⟨M₀, hM₀, fun {_} _ _ {_ _} _ hX j ↦ by
        rw [evalTMNodeAux_eq, hnd]; exact hX v j⟩
    | const c =>
      refine ⟨max 1 (max |c.re| |c.im|), le_max_left _ _, fun {_} _ _ {_ _} _ _ j ↦ ?_⟩
      rw [evalTMNodeAux_eq, hnd]
      exact complexBoxNorm_constTM_le (le_trans zero_le_one (le_max_left _ _))
        (by rw [complexBoxNorm_singleton]; exact le_max_right _ _) j
    | add a b =>
      obtain ⟨Ba, hBa1, hBa⟩ := ih a.1 a.isLt (Nat.lt_trans a.isLt hk)
      obtain ⟨Bb, hBb1, hBb⟩ := ih b.1 b.isLt (Nat.lt_trans b.isLt hk)
      set C := max Ba Bb; have hC1 : 1 ≤ C := hBa1.trans (le_max_left _ _)
      refine ⟨3 * C, by linarith, fun {_} hu0 hu1 {_ _} hI hX j ↦ ?_⟩
      rw [evalTMNodeAux_eq, hnd]; dsimp only [addTM_apply]
      exact complexBoxNorm_boxCAdd_bound mInt hu0 hu1 hC1
        ((hBa hu0 hu1 hI hX j).trans (le_max_left _ _))
        ((hBb hu0 hu1 hI hX j).trans (le_max_right _ _))
    | mul a b =>
      obtain ⟨Ba, hBa1, hBa⟩ := ih a.1 a.isLt (Nat.lt_trans a.isLt hk)
      obtain ⟨Bb, hBb1, hBb⟩ := ih b.1 b.isLt (Nat.lt_trans b.isLt hk)
      obtain ⟨B, hB1, hB⟩ := tm_norm_mulTM mInt hH₀ ν hBa1 hBb1
      refine ⟨B, hB1, fun {_} hu0 hu1 {_ _} hI hX j ↦ ?_⟩
      rw [evalTMNodeAux_eq, hnd]; exact hB hu0 hu1 hI (hBa hu0 hu1 hI hX) (hBb hu0 hu1 hI hX) j

/-- Uniform coefficient bound for `C.evalTM` on bounded Taylor-model inputs and bounded `I`. -/
theorem ArithCircuit.evalTM_coeff_bound {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (ν : ℕ) {M₀ H₀ : ℝ} (hM₀ : 1 ≤ M₀) (hH₀ : 0 ≤ H₀) :
    ∃ B ≥ 1, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval} {X : Fin n → TaylorModel ν},
      I.abs.hi ≤ H₀ → (∀ v k, complexBoxNorm (X v k) ≤ M₀) →
      ∀ i k, complexBoxNorm (C.evalTM mInt u hu0 hu1 I X i k) ≤ B := by
  have hex : ∀ i : Fin m, ∃ Bi ≥ 1, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I : RealInterval}
      {X : Fin n → TaylorModel ν}, I.abs.hi ≤ H₀ → (∀ v k, complexBoxNorm (X v k) ≤ M₀) →
      ∀ k, complexBoxNorm (C.evalTM mInt u hu0 hu1 I X i k) ≤ Bi := fun i ↦
    evalTMNodeAux_norm_bound mInt C.nodes ν hM₀ hH₀ (C.outputs i).1 (C.outputs i).2
  choose Bs hBs1 hBs using hex
  refine ⟨max 1 (∑ i : Fin m, Bs i), le_max_left _ _, fun {_} hu0 hu1 {_ _} hI hX i k ↦
    (hBs i hu0 hu1 hI hX k).trans ((Finset.single_le_sum (f := Bs)
      (fun _ _ ↦ le_trans zero_le_one (hBs1 _)) (Finset.mem_univ i)).trans (le_max_right _ _))⟩

/-- Uniform `O(h + u)` convergence of `evalVecBoxTM` of `C.evalTM` to `C.evalBox` at the
constant-term slice `fun v ↦ X v 0`, on bounded Taylor models and subintervals `J ⊆ I`. -/
theorem vecBoxDist_evalVecBoxTM_evalTM_le {n m : ℕ} (C : ArithCircuit n m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (ν : ℕ) {M₀ H₀ : ℝ} (hM₀ : 1 ≤ M₀) (hH₀ : 0 ≤ H₀) :
    ∃ L ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {I J : RealInterval}
      {X : Fin n → TaylorModel ν}, I.abs.hi ≤ H₀ → J.abs.hi ≤ H₀ →
      (∀ v k, complexBoxNorm (X v k) ≤ M₀) →
        vecBoxDist (evalVecBoxTM mInt u hu0 hu1 (C.evalTM mInt u hu0 hu1 I X) J)
          (C.evalBox mInt u hu0 hu1 (fun v ↦ X v 0)) ≤ L * (J.abs.hi + u) := by
  obtain ⟨B, hB1, hB⟩ := C.evalTM_coeff_bound mInt ν hM₀ hH₀
  obtain ⟨L, hL0, hL⟩ := complexBoxDist_evalBoxTM_zero_le mInt (ν := ν) hB1 hH₀
  refine ⟨L, hL0, fun {u} hu0 hu1 {I J X} hI hJ hX ↦ ?_⟩
  have hJ0 : 0 ≤ J.abs.hi := le_trans J.abs_lo_nonneg J.abs.le
  rw [vecBoxDist_le_iff (mul_nonneg hL0 (by linarith))]; intro i
  have hi := hL hu0 hu1 (hB hu0 hu1 hI hX i) hJ
  rw [ArithCircuit.evalTM_zero] at hi
  exact ⟨(le_max_left _ _).trans hi, (le_max_right _ _).trans hi⟩


end

end Papers.arxiv_2401_17973

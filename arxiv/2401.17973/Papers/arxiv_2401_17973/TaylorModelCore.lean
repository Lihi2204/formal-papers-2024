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

public import Papers.arxiv_2401_17973.CircuitsAndMooreBoxes

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Parameterized Circuits, Taylor Models, and Horner Evaluation

Formalizes parameter specialization of `ArithCircuit` (`Section 5.1--5.2`) together with the core
order-`ν` Taylor model type, enclosure predicate, Horner interval evaluation, degree reduction
(`squeezeTM`), and uniform `O(|J| + u)` Horner convergence (`Section 6.2`).

## Source correspondence

- Section 5.1--5.2 (`path-continuation.tex:890-944`): `ArithCircuit.specializeParam`,
  `ArithCircuit.evalParamJacBox`.
- Section 6.2 (`path-continuation.tex:1166-1192`): `TaylorModel`, `IsRepTM`, `Encloses`,
  `evalBoxTM`, `mem_evalBoxTM`, `squeezeTM`, `encloses_squeezeTM`,
  `complexBoxDist_evalBoxTM_zero_le`.

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

/-! ### Part 1: Parameterized circuit helpers (`F_t` and spatial Jacobian) -/

section ParameterizedCircuits

/-- Specialize parameter input `0 : Fin (n + 1)` of `C : ArithCircuit (n + 1) m` to `c₀ : ℂ`
(`Section 5.1`, `path-continuation.tex:891-892`). -/
@[expose] def ArithCircuit.specializeParam {n m : ℕ} (C : ArithCircuit (n + 1) m) (c₀ : ℂ) :
    ArithCircuit n m where
  size := C.size
  nodes := fun i ↦ match C.nodes i with
    | .input v => Fin.cases (.const c₀) .input v
    | .const c => .const c
    | .add a b => .add a b
    | .mul a b => .mul a b
  outputs := C.outputs

/-- Parameter specialization preserves representable constants when `c₀` is representable. -/
theorem ArithCircuit.hasRepConsts_specializeParam {n m : ℕ} {C : ArithCircuit (n + 1) m}
    {F : Set ℝ} (hC : C.HasRepConsts F) {c₀ : ℂ} (hc₀ : IsRepComplexPt F c₀) :
    (C.specializeParam c₀).HasRepConsts F := by
  intro i; have hi := hC i; dsimp only [specializeParam]
  cases hnd : C.nodes i with
  | input v => exact Fin.cases hc₀ (fun _ ↦ True.intro) v
  | const _ => rwa [hnd] at hi
  | add _ _ | mul _ _ => exact True.intro

private lemma evalNodeRing_specializeParam {n m : ℕ} {R : Type*} [CommRing R]
    (C : ArithCircuit (n + 1) m) (cMap : ℂ →+* R) (c₀ : ℂ) (x : Fin n → R) :
    ∀ (k : ℕ) (hk : k < C.size), (C.specializeParam c₀).evalNodeRing cMap x ⟨k, hk⟩ =
      C.evalNodeRing cMap (Fin.cons (cMap c₀) x) ⟨k, hk⟩ := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; rw [ArithCircuit.evalNodeRing_eq, ArithCircuit.evalNodeRing_eq]
    dsimp only [ArithCircuit.specializeParam]
    cases C.nodes ⟨k, hk⟩ with
    | input v => exact Fin.cases rfl (fun _ ↦ rfl) v
    | const _ => rfl
    | add a b =>
      exact congrArg₂ (· + ·)
        (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
    | mul a b =>
      exact congrArg₂ (· * ·)
        (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))

/-- Evaluating `C.specializeParam c₀` at `z` equals evaluating `C` at `Fin.cons c₀ z`. -/
@[simp] theorem ArithCircuit.eval_specializeParam {n m : ℕ} (C : ArithCircuit (n + 1) m)
    (c₀ : ℂ) (z : Fin n → ℂ) : (C.specializeParam c₀).eval z = C.eval (Fin.cons c₀ z) := by
  ext i; rw [eval_apply, eval_apply]
  exact evalNodeRing_specializeParam C (RingHom.id ℂ) c₀ z (C.outputs i).1 (C.outputs i).2

/-- Polynomial representation of `C.specializeParam c₀` substitutes `c₀` into variable `0`. -/
theorem ArithCircuit.toMvPolynomial_specializeParam {n m : ℕ} (C : ArithCircuit (n + 1) m)
    (c₀ : ℂ) (i : Fin m) :
    (C.specializeParam c₀).toMvPolynomial i = MvPolynomial.eval₂ MvPolynomial.C
      (Fin.cons (MvPolynomial.C c₀) MvPolynomial.X) (C.toMvPolynomial i) := by
  have hnode : ∀ (k : ℕ) (hk : k < C.size),
      (C.specializeParam c₀).evalNodeRing MvPolynomial.C MvPolynomial.X ⟨k, hk⟩ =
        MvPolynomial.eval₂ MvPolynomial.C (Fin.cons (MvPolynomial.C c₀) MvPolynomial.X)
          (C.evalNodeRing MvPolynomial.C MvPolynomial.X ⟨k, hk⟩) := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rw [evalNodeRing_specializeParam, ArithCircuit.evalNodeRing_eq]
      conv_rhs => rw [ArithCircuit.evalNodeRing_eq]
      cases C.nodes ⟨k, hk⟩ with
      | input v => refine Fin.cases ?_ (fun _ ↦ ?_) v <;> simp
      | const _ => simp
      | add a b =>
        rw [MvPolynomial.eval₂_add]
        exact congrArg₂ (· + ·)
          (by rw [← evalNodeRing_specializeParam]; exact ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
          (by rw [← evalNodeRing_specializeParam]; exact ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
        rw [MvPolynomial.eval₂_mul]
        exact congrArg₂ (· * ·)
          (by rw [← evalNodeRing_specializeParam]; exact ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
          (by rw [← evalNodeRing_specializeParam]; exact ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
  rw [toMvPolynomial_apply, toMvPolynomial_apply]; exact hnode (C.outputs i).1 (C.outputs i).2

private lemma evalBoxNode_specializeParam {n m : ℕ} (C : ArithCircuit (n + 1) m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (c₀ : ℂ)
    (X : Fin n → ComplexRectInterval) :
    ∀ (k : ℕ) (hk : k < C.size), (C.specializeParam c₀).evalBoxNode mInt u hu0 hu1 X ⟨k, hk⟩ =
      C.evalBoxNode mInt u hu0 hu1 (Fin.cons (ComplexRectInterval.singleton c₀) X) ⟨k, hk⟩ := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; rw [ArithCircuit.evalBoxNode_eq, ArithCircuit.evalBoxNode_eq]
    dsimp only [ArithCircuit.specializeParam]
    cases C.nodes ⟨k, hk⟩ with
    | input v => exact Fin.cases rfl (fun _ ↦ rfl) v
    | const _ => rfl
    | add a b =>
      exact congrArg₂ (mInt.boxCAdd u hu0 hu1)
        (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
    | mul a b =>
      exact congrArg₂ (mInt.boxCMul u hu0 hu1)
        (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))

/-- Interval evaluation of `C.specializeParam c₀` at `X` equals `C.evalBox` at
`Fin.cons (singleton c₀) X`. -/
theorem ArithCircuit.evalBox_specializeParam {n m : ℕ} (C : ArithCircuit (n + 1) m) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (c₀ : ℂ)
    (X : Fin n → ComplexRectInterval) :
    (C.specializeParam c₀).evalBox mInt u hu0 hu1 X =
      C.evalBox mInt u hu0 hu1 (Fin.cons (ComplexRectInterval.singleton c₀) X) := by
  funext i; rw [evalBox_apply, evalBox_apply]
  exact evalBoxNode_specializeParam C mInt u hu0 hu1 c₀ X (C.outputs i).1 (C.outputs i).2

/-- Spatial interval Jacobian `□dF_T(X)` of `F_circ : ArithCircuit (n + 1) n` on `Y`. -/
@[expose] def ArithCircuit.evalParamJacBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (Y : Fin (n + 1) → ComplexRectInterval) : Matrix (Fin n) (Fin n) ComplexRectInterval :=
  fun i j ↦ (F_circ.partialCircuit (Fin.succ j)).evalBox mInt u hu0 hu1 Y i

/-- Entrywise evaluation of `ArithCircuit.evalParamJacBox`. -/
@[simp] theorem ArithCircuit.evalParamJacBox_apply {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (Y : Fin (n + 1) → ComplexRectInterval) (i j : Fin n) :
    F_circ.evalParamJacBox mInt u hu0 hu1 Y i j =
      (F_circ.partialCircuit (Fin.succ j)).evalBox mInt u hu0 hu1 Y i := rfl

/-- Soundness of `evalParamJacBox` against the spatial submatrix of `TauCeti.jacobiMatrixAt`. -/
theorem ArithCircuit.memMatBox_evalParamJacBox {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {Y : Fin (n + 1) → ComplexRectInterval} {w : Fin (n + 1) → ℂ} (hw : memVecBox Y w) :
    memMatBox (F_circ.evalParamJacBox mInt u hu0 hu1 Y)
      ((TauCeti.jacobiMatrixAt F_circ.toMvPolynomial w).submatrix id Fin.succ) := by
  rw [memMatBox_def]; intro i j
  simp only [evalParamJacBox_apply, Matrix.submatrix_apply, id_eq, TauCeti.jacobiMatrixAt_apply,
    ← eval_partialCircuit]
  exact (F_circ.partialCircuit (Fin.succ j)).memVecBox_evalBox mInt hu0 hu1 hw i

/-- Representability preservation of `evalParamJacBox`. -/
theorem ArithCircuit.rep_evalParamJacBox {n : ℕ} {F_circ : ArithCircuit (n + 1) n} {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (hF : F_circ.HasRepConsts F) {Y : Fin (n + 1) → ComplexRectInterval}
    (hY : IsRepComplexVec F Y) : IsRepComplexMat F (F_circ.evalParamJacBox mInt u hu0 hu1 Y) := by
  rw [IsRepComplexMat_def]; intro i j
  exact (F_circ.partialCircuit (Fin.succ j)).rep_evalBox mInt hu0 hu1
    (hasRepConsts_partialCircuit hF mInt.zero_mem mInt.one_mem (Fin.succ j)) hY i

/-- Jacobian matrix of `C.specializeParam c₀` at `z` equals the spatial submatrix at
`Fin.cons c₀ z`. -/
@[simp] theorem ArithCircuit.jacobiMatrixAt_specializeParam {n m : ℕ} (C : ArithCircuit (n + 1) m)
    (c₀ : ℂ) (z : Fin n → ℂ) :
    TauCeti.jacobiMatrixAt (C.specializeParam c₀).toMvPolynomial z =
      (TauCeti.jacobiMatrixAt C.toMvPolynomial (Fin.cons c₀ z)).submatrix id Fin.succ := by
  have hpderiv : ∀ (q : MvPolynomial (Fin (n + 1)) ℂ) (j : Fin n),
      MvPolynomial.pderiv j (MvPolynomial.eval₂ MvPolynomial.C
          (Fin.cons (MvPolynomial.C c₀) MvPolynomial.X) q) =
        MvPolynomial.eval₂ MvPolynomial.C (Fin.cons (MvPolynomial.C c₀) MvPolynomial.X)
          (MvPolynomial.pderiv (Fin.succ j) q) := by
    intro q j; induction q using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | mul_X p v ih =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Derivation.leibniz, Derivation.leibniz, ih]
      simp only [smul_eq_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, MvPolynomial.pderiv_X]
      refine Fin.cases (by simp) (fun w ↦ ?_) v
      by_cases hw : w = j
      · subst hw; simp
      · simp [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne (fun h ↦ hw (Fin.succ_inj.mp h))]
  ext i j
  rw [Matrix.submatrix_apply, id_eq, TauCeti.jacobiMatrixAt_apply, TauCeti.jacobiMatrixAt_apply,
    toMvPolynomial_specializeParam, hpderiv, MvPolynomial.eval_eval₂]
  have hf : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℂ := by ext c; simp
  have hg : (fun v : Fin (n + 1) ↦ MvPolynomial.eval z
      (Fin.cons (α := fun _ ↦ MvPolynomial (Fin n) ℂ)
        (MvPolynomial.C c₀) MvPolynomial.X v)) = Fin.cons c₀ z := by
    ext v; refine Fin.cases ?_ (fun _ ↦ ?_) v <;> simp
  rw [hf, hg, MvPolynomial.eval₂_id]

/-- Interval Jacobian `evalJacBox` of `F_circ.specializeParam c₀` coincides with `evalParamJacBox`
at `Fin.cons (singleton c₀) X`. -/
theorem ArithCircuit.evalJacBox_specializeParam {n : ℕ} (F_circ : ArithCircuit (n + 1) n)
    {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (c₀ : ℂ)
    (X : Fin n → ComplexRectInterval) :
    (F_circ.specializeParam c₀).evalJacBox mInt u hu0 hu1 X =
      F_circ.evalParamJacBox mInt u hu0 hu1 (Fin.cons (ComplexRectInterval.singleton c₀) X) := by
  have hderiv : ∀ (j : Fin n) (k : ℕ) (hk : k < F_circ.size),
      ((F_circ.specializeParam c₀).partialCircuit j).evalBoxNode mInt u hu0 hu1 X
          ((F_circ.specializeParam c₀).partialDerivIdx j ⟨k, hk⟩) =
        (F_circ.partialCircuit (Fin.succ j)).evalBoxNode mInt u hu0 hu1
          (Fin.cons (ComplexRectInterval.singleton c₀) X)
          (F_circ.partialDerivIdx (Fin.succ j) ⟨k, hk⟩) := by
    intro j k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; rw [evalBoxNode_partialDerivIdx, evalBoxNode_partialDerivIdx]
      dsimp only [specializeParam]
      cases F_circ.nodes ⟨k, hk⟩ with
      | input v =>
        refine Fin.cases ?_ (fun _ ↦ by simp [Fin.succ_inj]) v
        have hne : (0 : Fin (n + 1)) ≠ Fin.succ j := (Fin.succ_ne_zero j).symm; simp [hne]
      | const _ => rfl
      | add a b =>
        exact congrArg₂ (mInt.boxCAdd u hu0 hu1)
          (ih a.1 a.isLt (Nat.lt_trans a.isLt hk)) (ih b.1 b.isLt (Nat.lt_trans b.isLt hk))
      | mul a b =>
        exact congrArg₂ (mInt.boxCAdd u hu0 hu1)
          (congrArg₂ (mInt.boxCMul u hu0 hu1) (ih a.1 a.isLt (Nat.lt_trans a.isLt hk))
            (evalBoxNode_specializeParam F_circ mInt u hu0 hu1 c₀ X b.1
              (Nat.lt_trans b.isLt hk)))
          (congrArg₂ (mInt.boxCMul u hu0 hu1)
            (evalBoxNode_specializeParam F_circ mInt u hu0 hu1 c₀ X a.1
              (Nat.lt_trans a.isLt hk))
            (ih b.1 b.isLt (Nat.lt_trans b.isLt hk)))
  funext i j; rw [evalJacBox_apply, evalParamJacBox_apply, evalBox_apply, evalBox_apply,
    partialCircuit_outputs, partialCircuit_outputs]
  exact hderiv j (F_circ.outputs i).1 (F_circ.outputs i).2

end ParameterizedCircuits

/-! ### Part 2: Taylor models, enclosures, Horner evaluation, and degree reduction -/

section TaylorModelCore

/-- A Taylor model of order `ν` (`Section 6.2`, `path-continuation.tex:1169-1170`), representing
`P(η) = a_0 + a_1 η + ⋯ + a_{ν+1} η^{ν+1}` with complex rectangular interval coefficients. -/
abbrev TaylorModel (ν : ℕ) : Type := Fin (ν + 2) → ComplexRectInterval

/-- Representability of all coefficients of an order-`ν` Taylor model relative to `F ⊆ ℝ`. -/
@[expose] def IsRepTM (F : Set ℝ) {ν : ℕ} (P : TaylorModel ν) : Prop :=
  ∀ k : Fin (ν + 2), IsRepComplex F (P k)

/-- Definitional expansion of `IsRepTM`. -/
theorem IsRepTM_def (F : Set ℝ) {ν : ℕ} (P : TaylorModel ν) :
    IsRepTM F P ↔ ∀ k : Fin (ν + 2), IsRepComplex F (P k) := Iff.rfl

/-- Representability of a vector of Taylor models. -/
@[expose] def IsRepVecTM {n ν : ℕ} (F : Set ℝ) (X : Fin n → TaylorModel ν) : Prop :=
  ∀ i : Fin n, IsRepTM F (X i)

/-- Representability of a matrix of Taylor models. -/
@[expose] def IsRepMatTM {n m ν : ℕ} (F : Set ℝ) (M : Matrix (Fin n) (Fin m) (TaylorModel ν)) :
    Prop := ∀ i : Fin n, ∀ j : Fin m, IsRepTM F (M i j)

/-- A Taylor model `P` encloses `f : ℝ → ℂ` on `I` (`path-continuation.tex:1171-1173`). -/
@[expose] def Encloses {ν : ℕ} (P : TaylorModel ν) (I : RealInterval) (f : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, I.mem t → ∃ a : Fin (ν + 2) → ℂ, (∀ k : Fin (ν + 2), (P k).mem (a k)) ∧
    f t = ∑ k : Fin (ν + 2), a k * (t : ℂ) ^ k.1

/-- Definitional expansion of `Encloses`. -/
theorem Encloses_def {ν : ℕ} (P : TaylorModel ν) (I : RealInterval) (f : ℝ → ℂ) :
    Encloses P I f ↔ ∀ t : ℝ, I.mem t →
      ∃ a : Fin (ν + 2) → ℂ, (∀ k : Fin (ν + 2), (P k).mem (a k)) ∧
        f t = ∑ k : Fin (ν + 2), a k * (t : ℂ) ^ k.1 := Iff.rfl

/-- Coordinatewise enclosure of `f : ℝ → Fin n → ℂ` by a vector of Taylor models. -/
@[expose] def EnclosesVec {n ν : ℕ} (X : Fin n → TaylorModel ν) (I : RealInterval)
    (f : ℝ → Fin n → ℂ) : Prop := ∀ i : Fin n, Encloses (X i) I (fun t ↦ f t i)

/-- Entrywise enclosure of `A : ℝ → Matrix (Fin n) (Fin m) ℂ` by a matrix of Taylor models. -/
@[expose] def EnclosesMat {n m ν : ℕ} (M : Matrix (Fin n) (Fin m) (TaylorModel ν))
    (I : RealInterval) (A : ℝ → Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∀ i : Fin n, ∀ j : Fin m, Encloses (M i j) I (fun t ↦ A t i j)

/-- Monotonicity of `Encloses` under restriction to a subinterval `J ⊆ I`. -/
theorem Encloses.mono {ν : ℕ} {P : TaylorModel ν} {I J : RealInterval} {f : ℝ → ℂ}
    (h : Encloses P I f) (hJI : ∀ t, J.mem t → I.mem t) : Encloses P J f :=
  fun t ht ↦ h t (hJI t ht)

private def hornerBoxAux {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) :
    (m : ℕ) → (Fin (m + 1) → ComplexRectInterval) → RealInterval → ComplexRectInterval
  | 0, coeffs, _ => coeffs 0
  | m + 1, coeffs, J => mInt.boxCAdd u hu0 hu1 (coeffs 0)
      (mInt.boxSmulRealInterval u hu0 hu1 J
        (hornerBoxAux mInt u hu0 hu1 m (fun i ↦ coeffs i.succ) J))

private lemma mem_hornerBoxAux {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ (m : ℕ) {coeffs : Fin (m + 1) → ComplexRectInterval} {a : Fin (m + 1) → ℂ}
      {J : RealInterval} {t : ℝ},
      (∀ k : Fin (m + 1), (coeffs k).mem (a k)) → J.mem t →
      (hornerBoxAux mInt u hu0 hu1 m coeffs J).mem (∑ k : Fin (m + 1), a k * (t : ℂ) ^ k.1)
  | 0, _, _, _, _, ha, _ => by simp [hornerBoxAux, ha 0]
  | m + 1, _, a, _, t, ha, ht => by
      have hsum : (∑ k : Fin (m + 2), a k * (t : ℂ) ^ k.1) =
          a 0 + (t : ℂ) * ∑ i : Fin (m + 1), a i.succ * (t : ℂ) ^ i.1 := by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.val_succ, pow_succ']; ring
      rw [hsum]; exact mInt.mem_boxCAdd hu0 hu1 (ha 0) (mInt.mem_boxSmulRealInterval hu0 hu1 ht
        (mem_hornerBoxAux mInt hu0 hu1 m (fun i ↦ ha i.succ) ht))

private lemma rep_hornerBoxAux {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    ∀ (m : ℕ) {coeffs : Fin (m + 1) → ComplexRectInterval} {J : RealInterval},
      (∀ k : Fin (m + 1), IsRepComplex F (coeffs k)) → IsRepReal F J →
      IsRepComplex F (hornerBoxAux mInt u hu0 hu1 m coeffs J)
  | 0, _, _, hc, _ => hc 0
  | m + 1, _, _, hc, hJ => mInt.rep_boxCAdd hu0 hu1 (hc 0)
      (mInt.rep_boxSmulRealInterval hu0 hu1 hJ
        (rep_hornerBoxAux mInt hu0 hu1 m (fun i ↦ hc i.succ) hJ))

/-- Interval evaluation `P(J)` of an order-`ν` Taylor model on `J` via Horner's scheme. -/
def evalBoxTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    {ν : ℕ} (P : TaylorModel ν) (J : RealInterval) : ComplexRectInterval :=
  hornerBoxAux mInt u hu0 hu1 (ν + 1) P J

/-- Coordinatewise interval evaluation `X(J)` of a vector of Taylor models. -/
@[expose] def evalVecBoxTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {n ν : ℕ} (X : Fin n → TaylorModel ν) (J : RealInterval) :
    Fin n → ComplexRectInterval := fun i ↦ evalBoxTM mInt u hu0 hu1 (X i) J

/-- Coordinatewise evaluation of `evalVecBoxTM`. -/
@[simp] theorem evalVecBoxTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) {n ν : ℕ} (X : Fin n → TaylorModel ν) (J : RealInterval)
    (i : Fin n) : evalVecBoxTM mInt u hu0 hu1 X J i = evalBoxTM mInt u hu0 hu1 (X i) J := rfl

/-- Entrywise interval evaluation `M(J)` of a matrix of Taylor models. -/
@[expose] def evalMatBoxTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) {n m ν : ℕ} (M : Matrix (Fin n) (Fin m) (TaylorModel ν)) (J : RealInterval) :
    Matrix (Fin n) (Fin m) ComplexRectInterval := fun i j ↦ evalBoxTM mInt u hu0 hu1 (M i j) J

/-- Entrywise evaluation of `evalMatBoxTM`. -/
@[simp] theorem evalMatBoxTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) {n m ν : ℕ} (M : Matrix (Fin n) (Fin m) (TaylorModel ν))
    (J : RealInterval) (i : Fin n) (j : Fin m) :
    evalMatBoxTM mInt u hu0 hu1 M J i j = evalBoxTM mInt u hu0 hu1 (M i j) J := rfl

/-- Subinterval evaluation soundness (`path-continuation.tex:1174-1175`). -/
theorem mem_evalBoxTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} {P : TaylorModel ν} {I J : RealInterval} {f : ℝ → ℂ}
    (henc : Encloses P I f) (hsub : ∀ s, J.mem s → I.mem s) {t : ℝ} (ht : J.mem t) :
    (evalBoxTM mInt u hu0 hu1 P J).mem (f t) := by
  obtain ⟨a, ha, hft⟩ := henc t (hsub t ht); rw [hft]
  exact mem_hornerBoxAux mInt hu0 hu1 (ν + 1) ha ht

/-- Endpoint-ordered subinterval evaluation soundness for `evalBoxTM`. -/
theorem mem_evalBoxTM_of_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} {P : TaylorModel ν} {I J : RealInterval} {f : ℝ → ℂ}
    (henc : Encloses P I f) (hlo : I.lo ≤ J.lo) (hhi : J.hi ≤ I.hi) {t : ℝ} (ht : J.mem t) :
    (evalBoxTM mInt u hu0 hu1 P J).mem (f t) :=
  mem_evalBoxTM mInt hu0 hu1 henc (fun _ hs ↦ RealInterval.mem_of_le hlo hhi hs) ht

/-- Vector subinterval evaluation soundness for `evalVecBoxTM`. -/
theorem memVecBox_evalVecBoxTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {n ν : ℕ} {X : Fin n → TaylorModel ν} {I J : RealInterval}
    {f : ℝ → Fin n → ℂ} (henc : EnclosesVec X I f) (hsub : ∀ s, J.mem s → I.mem s) {t : ℝ}
    (ht : J.mem t) : memVecBox (evalVecBoxTM mInt u hu0 hu1 X J) (f t) :=
  fun i ↦ mem_evalBoxTM mInt hu0 hu1 (henc i) hsub ht

/-- Matrix subinterval evaluation soundness for `evalMatBoxTM`. -/
theorem memMatBox_evalMatBoxTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) {n ν : ℕ} {M : Matrix (Fin n) (Fin n) (TaylorModel ν)}
    {I J : RealInterval} {A : ℝ → Matrix (Fin n) (Fin n) ℂ} (henc : EnclosesMat M I A)
    (hsub : ∀ s, J.mem s → I.mem s) {t : ℝ} (ht : J.mem t) :
    memMatBox (evalMatBoxTM mInt u hu0 hu1 M J) (A t) :=
  fun i j ↦ mem_evalBoxTM mInt hu0 hu1 (henc i j) hsub ht

/-- Representability preservation for `evalBoxTM`. -/
theorem rep_evalBoxTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {ν : ℕ} {P : TaylorModel ν} {J : RealInterval}
    (hP : IsRepTM F P) (hJ : IsRepReal F J) : IsRepComplex F (evalBoxTM mInt u hu0 hu1 P J) :=
  rep_hornerBoxAux mInt hu0 hu1 (ν + 1) hP hJ

/-- Representability preservation for `evalVecBoxTM`. -/
theorem rep_evalVecBoxTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {n ν : ℕ} {X : Fin n → TaylorModel ν} {J : RealInterval}
    (hX : IsRepVecTM F X) (hJ : IsRepReal F J) :
    IsRepComplexVec F (evalVecBoxTM mInt u hu0 hu1 X J) :=
  fun i ↦ rep_evalBoxTM mInt hu0 hu1 (hX i) hJ

/-- Representability preservation for `evalMatBoxTM`. -/
theorem rep_evalMatBoxTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {n ν : ℕ} {M : Matrix (Fin n) (Fin n) (TaylorModel ν)} {J : RealInterval}
    (hM : IsRepMatTM F M) (hJ : IsRepReal F J) :
    IsRepComplexMat F (evalMatBoxTM mInt u hu0 hu1 M J) :=
  fun i j ↦ rep_evalBoxTM mInt hu0 hu1 (hM i j) hJ

/-- Degree reduction (`squeeze`) of an order-`(ν + 1)` Taylor model into order `ν` on `I`
(`path-continuation.tex:1177-1179`). -/
@[expose] def squeezeTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) {ν : ℕ} (P : TaylorModel (ν + 1)) : TaylorModel ν :=
  fun k ↦ if _ : k.1 < ν + 1 then P ⟨k.1, by omega⟩
    else mInt.boxCAdd u hu0 hu1 (P ⟨ν + 1, by omega⟩)
      (mInt.boxSmulRealInterval u hu0 hu1 I (P ⟨ν + 2, by omega⟩))

/-- Coefficient evaluation of `squeezeTM`. -/
theorem squeezeTM_apply {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) {ν : ℕ} (P : TaylorModel (ν + 1)) (k : Fin (ν + 2)) :
    squeezeTM mInt u hu0 hu1 I P k = if _ : k.1 < ν + 1 then P ⟨k.1, by omega⟩
      else mInt.boxCAdd u hu0 hu1 (P ⟨ν + 1, by omega⟩)
        (mInt.boxSmulRealInterval u hu0 hu1 I (P ⟨ν + 2, by omega⟩)) := rfl

/-- Constant-term (`k = 0`) invariance under `squeezeTM`. -/
@[simp] theorem squeezeTM_zero {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) {ν : ℕ} (P : TaylorModel (ν + 1)) :
    squeezeTM mInt u hu0 hu1 I P 0 = P 0 := by
  dsimp only [squeezeTM]; split_ifs with h0
  · rfl
  · exact absurd (Nat.zero_lt_succ ν) h0

/-- Soundness of `squeezeTM` (`path-continuation.tex:1179`). -/
theorem encloses_squeezeTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {I : RealInterval} {ν : ℕ} {P : TaylorModel (ν + 1)} {f : ℝ → ℂ}
    (henc : Encloses P I f) : Encloses (squeezeTM mInt u hu0 hu1 I P) I f := by
  intro t ht; obtain ⟨a, ha, hft⟩ := henc t ht
  let b : Fin (ν + 2) → ℂ := fun k ↦ if _ : k.1 < ν + 1 then a ⟨k.1, by omega⟩
    else a ⟨ν + 1, by omega⟩ + (t : ℂ) * a ⟨ν + 2, by omega⟩
  refine ⟨b, fun k ↦ ?_, ?_⟩
  · dsimp only [squeezeTM, b]; split_ifs
    · exact ha ⟨k.1, by omega⟩
    · exact mInt.mem_boxCAdd hu0 hu1 (ha ⟨ν + 1, by omega⟩)
        (mInt.mem_boxSmulRealInterval hu0 hu1 ht (ha ⟨ν + 2, by omega⟩))
  · rw [hft, Fin.sum_univ_castSucc (n := ν + 2), Fin.sum_univ_castSucc (n := ν + 1)]
    symm; rw [Fin.sum_univ_castSucc (n := ν + 1)]
    have hsum_eq : (∑ i : Fin (ν + 1), b i.castSucc * (t : ℂ) ^ (i.castSucc : Fin (ν + 2)).1) =
        ∑ i : Fin (ν + 1), a i.castSucc.castSucc *
          (t : ℂ) ^ (i.castSucc.castSucc : Fin (ν + 3)).1 :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [b]; split_ifs with hi <;> [rfl; exact absurd i.isLt hi]
    have hlast : b (Fin.last (ν + 1)) = a ⟨ν + 1, by omega⟩ + (t : ℂ) * a ⟨ν + 2, by omega⟩ := by
      have hno : ¬ ((Fin.last (ν + 1) : Fin (ν + 2)).1 < ν + 1) := by simp [Fin.last]
      dsimp only [b]; rw [dite_eq_right_of_eq_false (eq_false hno)]
    rw [hsum_eq, hlast]; simp only [Fin.val_last, Fin.val_castSucc]
    change (∑ i : Fin (ν + 1), a i.castSucc.castSucc * (t : ℂ) ^ i.1) +
        (a ⟨ν + 1, by omega⟩ + (t : ℂ) * a ⟨ν + 2, by omega⟩) * (t : ℂ) ^ (ν + 1) =
      (∑ i : Fin (ν + 1), a i.castSucc.castSucc * (t : ℂ) ^ i.1) +
        a ⟨ν + 1, by omega⟩ * (t : ℂ) ^ (ν + 1) + a ⟨ν + 2, by omega⟩ * (t : ℂ) ^ (ν + 2)
    rw [pow_succ' (t : ℂ) (ν + 1)]; ring

/-- Representability preservation for `squeezeTM`. -/
theorem rep_squeezeTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {I : RealInterval} {ν : ℕ} {P : TaylorModel (ν + 1)}
    (hI : IsRepReal F I) (hP : IsRepTM F P) : IsRepTM F (squeezeTM mInt u hu0 hu1 I P) := by
  intro k; dsimp only [squeezeTM]; split_ifs
  · exact hP ⟨k.1, by omega⟩
  · exact mInt.rep_boxCAdd hu0 hu1 (hP ⟨ν + 1, by omega⟩)
      (mInt.rep_boxSmulRealInterval hu0 hu1 hI (hP ⟨ν + 2, by omega⟩))

/-- Iterated degree reduction (`squeeze`) applied `d` times (`TaylorModel (ν + d)` to `ν`). -/
@[expose] def squeezeIterTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ) (hu0 : 0 < u)
    (hu1 : u < 1) (I : RealInterval) {ν : ℕ} : (d : ℕ) → TaylorModel (ν + d) → TaylorModel ν
  | 0, P => P
  | d + 1, P => squeezeIterTM mInt u hu0 hu1 I d (squeezeTM mInt u hu0 hu1 I P)

/-- Constant-term (`k = 0`) invariance under `squeezeIterTM`. -/
@[simp] theorem squeezeIterTM_zero {F : Set ℝ} (mInt : AdaptiveIntervalModel F) (u : ℝ)
    (hu0 : 0 < u) (hu1 : u < 1) (I : RealInterval) {ν : ℕ} :
    ∀ (d : ℕ) (P : TaylorModel (ν + d)), squeezeIterTM mInt u hu0 hu1 I d P 0 = P 0
  | 0, _ => rfl
  | d + 1, _ => by
      dsimp only [squeezeIterTM]; rw [squeezeIterTM_zero mInt u hu0 hu1 I d, squeezeTM_zero]

/-- Enclosure preservation under `squeezeIterTM`. -/
theorem encloses_squeezeIterTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {I : RealInterval} {ν : ℕ} :
    ∀ {d : ℕ} {P : TaylorModel (ν + d)} {f : ℝ → ℂ},
      Encloses P I f → Encloses (squeezeIterTM mInt u hu0 hu1 I d P) I f
  | 0, _, _, h => h
  | d + 1, _, _, h =>
      encloses_squeezeIterTM mInt hu0 hu1 (d := d) (encloses_squeezeTM mInt hu0 hu1 h)

/-- Representability preservation under `squeezeIterTM`. -/
theorem rep_squeezeIterTM {F : Set ℝ} (mInt : AdaptiveIntervalModel F) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) {I : RealInterval} (hI : IsRepReal F I) {ν : ℕ} :
    ∀ {d : ℕ} {P : TaylorModel (ν + d)},
      IsRepTM F P → IsRepTM F (squeezeIterTM mInt u hu0 hu1 I d P)
  | 0, _, hP => hP
  | d + 1, _, hP => rep_squeezeIterTM mInt hu0 hu1 hI (d := d) (rep_squeezeTM mInt hu0 hu1 hI hP)

end TaylorModelCore

/-! #### Quantitative `O(h + u)` convergence of `evalBoxTM` to the constant term -/

/-- Box norm of a singleton complex interval. -/
theorem complexBoxNorm_singleton (z : ℂ) :
    complexBoxNorm (ComplexRectInterval.singleton z) = max |z.re| |z.im| := by
  rw [complexBoxNorm_def, ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
    RealInterval.abs_hi_eq_max_abs, RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo,
    RealInterval.singleton_hi, RealInterval.singleton_lo, RealInterval.singleton_hi, max_self,
    max_self]

private lemma realInterval_abs_hi_boxAdd_le' {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M) {I J : RealInterval}
    (hI : I.abs.hi ≤ M) (hJ : J.abs.hi ≤ M) :
    (mInt.boxAdd u hu0 hu1 I J).abs.hi ≤ 3 * M := by
  have hb := mInt.boxAdd_bound hu0 hu1 hM (fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hI)
    (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hJ)
  have hI_lo := abs_le.mp ((RealInterval.abs_le_of_mem I.mem_lo).trans hI)
  have hI_hi := abs_le.mp ((RealInterval.abs_le_of_mem I.mem_hi).trans hI)
  have hJ_lo := abs_le.mp ((RealInterval.abs_le_of_mem J.mem_lo).trans hJ)
  have hJ_hi := abs_le.mp ((RealInterval.abs_le_of_mem J.mem_hi).trans hJ)
  have hMu : M * u ≤ M := mul_le_of_le_one_right (by linarith) hu1.le
  have hle := (mInt.boxAdd u hu0 hu1 I J).le; rw [RealInterval.abs_hi_eq_max_abs]
  exact max_le (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)

private lemma realInterval_abs_hi_boxMul_le' {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {I J : RealInterval} (hI : I.abs.hi ≤ M₁) (hJ : J.abs.hi ≤ M₂) :
    (mInt.boxMul u hu0 hu1 I J).abs.hi ≤ M₁ * M₂ + max 1 (M₁ * M₂) * u := by
  have hb := mInt.boxMul_bound hu0 hu1 hM₁ hM₂
    (fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hI)
    (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hJ)
  have hmul : (I.mul J).abs.hi ≤ M₁ * M₂ := by
    have hp : ∀ a b : ℝ, |a| ≤ M₁ → |b| ≤ M₂ → |a * b| ≤ M₁ * M₂ :=
      fun a b ha hb ↦ by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hM₁
    have h1 := abs_le.mp <| hp I.lo J.lo ((RealInterval.abs_le_of_mem I.mem_lo).trans hI)
      ((RealInterval.abs_le_of_mem J.mem_lo).trans hJ)
    have h2 := abs_le.mp <| hp I.lo J.hi ((RealInterval.abs_le_of_mem I.mem_lo).trans hI)
      ((RealInterval.abs_le_of_mem J.mem_hi).trans hJ)
    have h3 := abs_le.mp <| hp I.hi J.lo ((RealInterval.abs_le_of_mem I.mem_hi).trans hI)
      ((RealInterval.abs_le_of_mem J.mem_lo).trans hJ)
    have h4 := abs_le.mp <| hp I.hi J.hi ((RealInterval.abs_le_of_mem I.mem_hi).trans hI)
      ((RealInterval.abs_le_of_mem J.mem_hi).trans hJ)
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.mul_lo, RealInterval.mul_hi]
    exact max_le (abs_le.mpr ⟨le_min (le_min h1.1 h2.1) (le_min h3.1 h4.1),
        (min_le_left _ _).trans ((min_le_left _ _).trans h1.2)⟩)
      (abs_le.mpr ⟨h1.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
        max_le (max_le h1.2 h2.2) (max_le h3.2 h4.2)⟩)
  have hlo := abs_le.mp ((RealInterval.abs_le_of_mem (I.mul J).mem_lo).trans hmul)
  have hhi := abs_le.mp ((RealInterval.abs_le_of_mem (I.mul J).mem_hi).trans hmul)
  have hle := (mInt.boxMul u hu0 hu1 I J).le; rw [RealInterval.abs_hi_eq_max_abs]
  exact max_le (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)
    (abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)

/-- Uniform `3 * M` bound on adaptive complex box addition. -/
theorem complexBoxNorm_boxCAdd_bound {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M) {Z W : ComplexRectInterval}
    (hZ : complexBoxNorm Z ≤ M) (hW : complexBoxNorm W ≤ M) :
    complexBoxNorm (mInt.boxCAdd u hu0 hu1 Z W) ≤ 3 * M := by
  rw [complexBoxNorm_def, mInt.boxCAdd_re, mInt.boxCAdd_im]
  exact max_le
    (realInterval_abs_hi_boxAdd_le' mInt hu0 hu1 hM
      ((le_max_left _ _).trans hZ) ((le_max_left _ _).trans hW))
    (realInterval_abs_hi_boxAdd_le' mInt hu0 hu1 hM
      ((le_max_right _ _).trans hZ) ((le_max_right _ _).trans hW))

/-- Uniform `3 * M` bound on adaptive complex box subtraction. -/
theorem complexBoxNorm_boxCSub_bound {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M) {Z W : ComplexRectInterval}
    (hZ : complexBoxNorm Z ≤ M) (hW : complexBoxNorm W ≤ M) :
    complexBoxNorm (mInt.boxCSub u hu0 hu1 Z W) ≤ 3 * M := by
  have hWn : complexBoxNorm W.neg ≤ M := by
    simpa only [complexBoxNorm_def, ComplexRectInterval.neg_re, ComplexRectInterval.neg_im,
      RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo, RealInterval.neg_hi, abs_neg, max_comm]
      using hW
  rw [complexBoxNorm_def, mInt.boxCSub_re, mInt.boxCSub_im, mInt.boxSub_def, mInt.boxSub_def]
  exact max_le
    (realInterval_abs_hi_boxAdd_le' mInt hu0 hu1 hM
      ((le_max_left _ _).trans hZ) ((le_max_left _ _).trans hWn))
    (realInterval_abs_hi_boxAdd_le' mInt hu0 hu1 hM
      ((le_max_right _ _).trans hZ) ((le_max_right _ _).trans hWn))

/-- Uniform bound on adaptive real-interval scalar product. -/
theorem complexBoxNorm_boxSmulReal_bound {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {I : RealInterval} {Z : ComplexRectInterval} (hI : I.abs.hi ≤ M₁)
    (hZ : complexBoxNorm Z ≤ M₂) :
    complexBoxNorm (mInt.boxSmulRealInterval u hu0 hu1 I Z) ≤ M₁ * M₂ + max 1 (M₁ * M₂) * u := by
  rw [complexBoxNorm_def, mInt.boxSmulRealInterval_re, mInt.boxSmulRealInterval_im]
  exact max_le
    (realInterval_abs_hi_boxMul_le' mInt hu0 hu1 hM₁ hM₂ hI ((le_max_left _ _).trans hZ))
    (realInterval_abs_hi_boxMul_le' mInt hu0 hu1 hM₁ hM₂ hI ((le_max_right _ _).trans hZ))

/-- Uniform bound on adaptive complex box multiplication. -/
theorem complexBoxNorm_boxCMul_bound {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {Z W : ComplexRectInterval} (hZ : complexBoxNorm Z ≤ M₁) (hW : complexBoxNorm W ≤ M₂) :
    complexBoxNorm (mInt.boxCMul u hu0 hu1 Z W) ≤ 3 * (M₁ * M₂ + max 1 (M₁ * M₂)) := by
  set P := max 1 (M₁ * M₂); set Q := M₁ * M₂ + P
  have hQ1 : 1 ≤ Q := le_trans (le_max_left _ _) (le_add_of_nonneg_left (mul_nonneg hM₁ hM₂))
  have hPu : P * u ≤ P := mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le
  have hmk : ∀ {A B : RealInterval}, A.abs.hi ≤ M₁ → B.abs.hi ≤ M₂ →
      (mInt.boxMul u hu0 hu1 A B).abs.hi ≤ Q := fun hA hB ↦
    (realInterval_abs_hi_boxMul_le' mInt hu0 hu1 hM₁ hM₂ hA hB).trans (by linarith)
  have hneg : (mInt.boxMul u hu0 hu1 Z.im W.im).neg.abs.hi ≤ Q := by
    rw [RealInterval.abs_hi_eq_max_abs, RealInterval.neg_lo, RealInterval.neg_hi, abs_neg,
      abs_neg, max_comm, ← RealInterval.abs_hi_eq_max_abs]
    exact hmk ((le_max_right _ _).trans hZ) ((le_max_right _ _).trans hW)
  rw [complexBoxNorm_def, mInt.boxCMul_re, mInt.boxSub_def, mInt.boxCMul_im]
  exact max_le
    (realInterval_abs_hi_boxAdd_le' mInt hu0 hu1 hQ1
      (hmk ((le_max_left _ _).trans hZ) ((le_max_left _ _).trans hW)) hneg)
    (realInterval_abs_hi_boxAdd_le' mInt hu0 hu1 hQ1
      (hmk ((le_max_left _ _).trans hZ) ((le_max_right _ _).trans hW))
      (hmk ((le_max_right _ _).trans hZ) ((le_max_left _ _).trans hW)))

private lemma complexBoxDist_boxCAdd_left_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {M : ℝ} (hM : 1 ≤ M) {Z W : ComplexRectInterval}
    (hZ : complexBoxNorm Z ≤ M) (hW : complexBoxNorm W ≤ M) :
    complexBoxDist (mInt.boxCAdd u hu0 hu1 Z W) Z ≤ complexBoxNorm W + M * u := by
  have h1 : ∀ {A B : RealInterval}, A.abs.hi ≤ M → B.abs.hi ≤ M →
      realIntervalDist (mInt.boxAdd u hu0 hu1 A B) A ≤ B.abs.hi + M * u := fun {A B} hA hB ↦ by
    have hadd := mInt.realIntervalDist_boxAdd_exact hu0 hu1 hM
      (fun _ hx ↦ (RealInterval.abs_le_of_mem hx).trans hA)
      (fun _ hy ↦ (RealInterval.abs_le_of_mem hy).trans hB)
    have hdist : realIntervalDist (A.add B) A ≤ B.abs.hi := by
      rw [realIntervalDist_def, RealInterval.add_lo, RealInterval.add_hi]
      exact max_le (by simpa [add_sub_cancel_left] using RealInterval.abs_le_of_mem B.mem_lo)
        (by simpa [add_sub_cancel_left] using RealInterval.abs_le_of_mem B.mem_hi)
    exact (realIntervalDist_triangle _ (A.add B) _).trans
      ((add_le_add hadd hdist).trans (by linarith))
  rw [complexBoxDist_def, mInt.boxCAdd_re, mInt.boxCAdd_im]
  exact max_le
    ((h1 ((le_max_left _ _).trans hZ) ((le_max_left _ _).trans hW)).trans
      (add_le_add (le_max_left _ _) le_rfl))
    ((h1 ((le_max_right _ _).trans hZ) ((le_max_right _ _).trans hW)).trans
      (add_le_add (le_max_right _ _) le_rfl))

private lemma hornerBoxAux_norm_bound {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {H₀ : ℝ} (hH₀ : 0 ≤ H₀) :
    ∀ (m : ℕ) {M : ℝ}, 1 ≤ M → ∃ C ≥ 1,
      ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {coeffs : Fin (m + 1) → ComplexRectInterval}
        {J : RealInterval},
        (∀ k, complexBoxNorm (coeffs k) ≤ M) → J.abs.hi ≤ H₀ →
        complexBoxNorm (hornerBoxAux mInt u hu0 hu1 m coeffs J) ≤ C
  | 0, M, hM => ⟨M, hM, fun {_} _ _ {_ _} hc _ ↦ hc 0⟩
  | m + 1, M, hM => by
      obtain ⟨C, hC1, hC⟩ := hornerBoxAux_norm_bound mInt hH₀ m hM
      set B := max M (H₀ * C + max 1 (H₀ * C))
      have hB1 : 1 ≤ B := hM.trans (le_max_left _ _)
      refine ⟨3 * B, by linarith, fun {u} hu0 hu1 {coeffs J} hc hJ ↦ ?_⟩
      have htail : complexBoxNorm (mInt.boxSmulRealInterval u hu0 hu1 J
          (hornerBoxAux mInt u hu0 hu1 m (fun i ↦ coeffs i.succ) J)) ≤ B := by
        have hsmul := complexBoxNorm_boxSmulReal_bound mInt hu0 hu1 hH₀ (by linarith) hJ
          (hC hu0 hu1 (fun i ↦ hc i.succ) hJ)
        have hpu : max 1 (H₀ * C) * u ≤ max 1 (H₀ * C) :=
          mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le
        exact hsmul.trans
          ((by linarith : H₀ * C + max 1 (H₀ * C) * u ≤ _).trans (le_max_right _ _))
      exact complexBoxNorm_boxCAdd_bound mInt hu0 hu1 hB1 ((hc 0).trans (le_max_left _ _)) htail

/-- Quantitative `O(|J| + u)` distance bound between `evalBoxTM mInt u P J` and `P 0`, uniform
over all Taylor models with coefficients bounded by `M ≥ 1` and intervals `J` with
`J.abs.hi ≤ H₀`. -/
theorem complexBoxDist_evalBoxTM_zero_le {F : Set ℝ} (mInt : AdaptiveIntervalModel F)
    {ν : ℕ} {M H₀ : ℝ} (hM : 1 ≤ M) (hH₀ : 0 ≤ H₀) :
    ∃ L ≥ 0, ∀ {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {P : TaylorModel ν} {J : RealInterval},
      (∀ k : Fin (ν + 2), complexBoxNorm (P k) ≤ M) → J.abs.hi ≤ H₀ →
        complexBoxDist (evalBoxTM mInt u hu0 hu1 P J) (P 0) ≤ L * (J.abs.hi + u) := by
  obtain ⟨C, hC1, hC⟩ := hornerBoxAux_norm_bound mInt hH₀ ν hM
  set Q := max 1 (H₀ * C); set B := max M (H₀ * C + Q)
  have hB1 : 1 ≤ B := hM.trans (le_max_left _ _)
  refine ⟨C + Q + B, by positivity, fun {u} hu0 hu1 {P J} hP hJ ↦ ?_⟩
  have hJ0 : 0 ≤ J.abs.hi := le_trans J.abs_lo_nonneg J.abs.le
  have hsmul := complexBoxNorm_boxSmulReal_bound mInt hu0 hu1 hJ0 (by linarith) le_rfl
    (hC hu0 hu1 (fun i ↦ hP i.succ) hJ)
  have hmax_le : max 1 (J.abs.hi * C) ≤ Q := max_le (le_max_left _ _)
    ((mul_le_mul_of_nonneg_right hJ (by linarith)).trans (le_max_right _ _))
  have hsmulB : complexBoxNorm (mInt.boxSmulRealInterval u hu0 hu1 J
      (hornerBoxAux mInt u hu0 hu1 ν (fun i ↦ P i.succ) J)) ≤ B := by
    have h1 : J.abs.hi * C ≤ H₀ * C := mul_le_mul_of_nonneg_right hJ (by linarith)
    have h2 : max 1 (J.abs.hi * C) * u ≤ Q :=
      (mul_le_of_le_one_right (le_trans zero_le_one (le_max_left _ _)) hu1.le).trans hmax_le
    exact hsmul.trans ((by linarith : J.abs.hi * C + max 1 (J.abs.hi * C) * u ≤ H₀ * C + Q).trans
      (le_max_right _ _))
  have hdist :=
    complexBoxDist_boxCAdd_left_le mInt hu0 hu1 hB1 ((hP 0).trans (le_max_left _ _)) hsmulB
  have hQu : max 1 (J.abs.hi * C) * u ≤ Q * u := mul_le_mul_of_nonneg_right hmax_le hu0.le
  have hcomb : complexBoxDist (evalBoxTM mInt u hu0 hu1 P J) (P 0) ≤
      C * J.abs.hi + (Q + B) * u := by
    change complexBoxDist (mInt.boxCAdd u hu0 hu1 (P 0) _) (P 0) ≤ _; linarith
  have h1 : 0 ≤ C * u := mul_nonneg (by linarith) hu0.le
  have h2 : 0 ≤ (Q + B) * J.abs.hi := mul_nonneg (by positivity) hJ0; linarith

end

end Papers.arxiv_2401_17973

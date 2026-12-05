module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palle E. T. Jorgensen, James Tian, "From
   Classical to Quantum: Polymorphisms in Non-Commutative Probability", arXiv:2407.11846 (v1),
   https://arxiv.org/abs/2407.11846. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2407_11846.QuantumPolymorphisms

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quantum Polymorphism Witnesses and Radon–Nikodym Counterexamples (`arXiv:2407.11846v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
intended-domain witnesses and compiling source-errata counterexamples for Section 4 of Palle E. T.
Jorgensen and James Tian, *"From Classical to Quantum: Polymorphisms in Non-Commutative
Probability"* (`arXiv:2407.11846v1`, `qpoly.tex`).

## Main declarations

- `Papers.arxiv_2407_11846.qubitProjZ`, `Papers.arxiv_2407_11846.qubitProjX`,
  `Papers.arxiv_2407_11846.qubitJointPOVM`, `Papers.arxiv_2407_11846.qubitFstPOVM`,
  `Papers.arxiv_2407_11846.qubitSndPOVM`,
  `Papers.arxiv_2407_11846.isQuantumPolymorphism_qubitJointPOVM`,
  `Papers.arxiv_2407_11846.qubitFstPOVM_not_comm_qubitSndPOVM`:
  explicit bipartite qubit quantum polymorphism on `Bool × Bool` acting on
  `EuclideanSpace ℂ (Fin 2)` with genuinely non-commuting, non-projective marginals.
- `Papers.arxiv_2407_11846.qubitJointPOVM_naimark_comm`,
  `Papers.arxiv_2407_11846.qubitJointPOVM_op_prod_eq_naimark`,
  `Papers.arxiv_2407_11846.qubitJointPOVM_slice_le`,
  `Papers.arxiv_2407_11846.qubitJointPOVM_pullback_contraction`,
  `Papers.arxiv_2407_11846.qubitJointPOVM_radonNikodym_compression`,
  `Papers.arxiv_2407_11846.qubitJointPOVM_prod_radonNikodym_compression`:
  instantiations of commuting Naimark coordinate dilations, Loewner slice domination, RKHS
  pullback contractions, and single/tensor Radon–Nikodym compression identities on
  `qubitJointPOVM`.
- `Papers.arxiv_2407_11846.uniformBoolMeasure`,
  `Papers.arxiv_2407_11846.uniformBoolProdMeasure`,
  `Papers.arxiv_2407_11846.uniformMarginalPOVM`,
  `Papers.arxiv_2407_11846.uniformQubitPOVM`,
  `Papers.arxiv_2407_11846.isQuantumPolymorphism_uniformQubitPOVM`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_uniformQubitPOVM_true_eq_half_id`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_uniformQubitPOVM_true_not_idempotent`,
  `Papers.arxiv_2407_11846.not_exists_pvm_eq_radonNikodymDeriv_uniformQubitPOVM`,
  `Papers.arxiv_2407_11846.not_exists_pvm_eq_uniformMarginalPOVM`,
  `Papers.arxiv_2407_11846.not_exists_self_space_dilation_uniformQubitPOVM`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_prod_uniformMarginalPOVM_true_eq_half_id`,
  `Papers.arxiv_2407_11846.radonNikodymDeriv_prod_uniformMarginalPOVM_true_not_idempotent`,
  `Papers.arxiv_2407_11846.not_exists_pvm_eq_radonNikodymDeriv_prod_uniformMarginalPOVM`,
  `Papers.arxiv_2407_11846.povm_interKernel_overlapping_sum_ne_sum_norm_sq`:
  compiling counterexamples on `(Bool × Bool, EuclideanSpace ℂ (Fin 2))` demonstrating that the
  canonical RKHS Radon–Nikodym derivatives in Section 4 equal `(1 / 2) • id` (hence are not
  projections), that no projection-valued dilation exists on `H` itself, and that the Naimark
  quadratic-form sum-of-squares simplification requires disjoint sets.

## Source correspondence

Corresponds to Section 4 (`\label{sec:4}`, Definition 4.1, Lemma 4.2, Theorem 4.3 `\label{thm:4-2}`,
Corollary 4.4, Corollary 4.5, and Theorem 4.6 `\label{thm:4-5}`, lines 448–628) of
`qpoly.tex` (`arXiv:2407.11846v1`).

## Formalization Notes

Provides the compiling genuine-carrier counterexamples documented in `QuantumPolymorphisms.lean`
and `README.md#formalization-notes` for Theorem 4.3, Theorem 4.6, and line 494
of the proof of Lemma 4.2, under all standing hypotheses (nonempty standard
Borel spaces `X₁ = X₂ = Bool` and separable complex Hilbert space `H = EuclideanSpace ℂ (Fin 2)`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Set OperatorDilation
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder ComplexConjugate
  TensorProduct

namespace Papers.arxiv_2407_11846

/-! ### 1. Finite-atom POVM helpers and non-commuting qubit quantum polymorphism -/

private noncomputable def boolAtomPOVM {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : Bool → (E →L[ℂ] E)) (w : Bool → E → ℝ≥0)
    (hw : ∀ (b : Bool) (ξ : E), ⟪ξ, a b ξ⟫_ℂ = (((w b ξ : ℝ≥0) : ℝ) : ℂ))
    (hsum : a true + a false = ContinuousLinearMap.id ℂ E) :
    PosOpValMeasure Bool E where
  op B _ := by
    classical
    exact (if true ∈ B then a true else 0) + (if false ∈ B then a false else 0)
  diag ξ := (w true ξ) • Measure.dirac true + (w false ξ) • Measure.dirac false
  diag_finite _ := inferInstance
  inner_op B _ ξ := by
    classical
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B <;>
      simp [ht, hf, inner_add_right, hw, ENNReal.toReal_add]
  op_univ := by
    classical
    simpa using hsum

private lemma boolAtomPOVM_op {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : Bool → (E →L[ℂ] E)) (w : Bool → E → ℝ≥0)
    (hw : ∀ (b : Bool) (ξ : E), ⟪ξ, a b ξ⟫_ℂ = (((w b ξ : ℝ≥0) : ℝ) : ℂ))
    (hsum : a true + a false = ContinuousLinearMap.id ℂ E)
    (B : Set Bool) (hB : MeasurableSet B) [Decidable (true ∈ B)] [Decidable (false ∈ B)] :
    (boolAtomPOVM a w hw hsum).op B hB =
      (if true ∈ B then a true else 0) + (if false ∈ B then a false else 0) := by
  dsimp [boolAtomPOVM]
  split_ifs <;> rfl

private noncomputable def boolProdAtomPOVM {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : Bool × Bool → (E →L[ℂ] E)) (w : Bool × Bool → E → ℝ≥0)
    (hw : ∀ (p : Bool × Bool) (ξ : E), ⟪ξ, a p ξ⟫_ℂ = (((w p ξ : ℝ≥0) : ℝ) : ℂ))
    (hsum : (a (true, true) + a (true, false)) + (a (false, true) + a (false, false)) =
      ContinuousLinearMap.id ℂ E) :
    PosOpValMeasure (Bool × Bool) E where
  op B _ := by
    classical
    exact ((if (true, true) ∈ B then a (true, true) else 0) +
        (if (true, false) ∈ B then a (true, false) else 0)) +
      ((if (false, true) ∈ B then a (false, true) else 0) +
        (if (false, false) ∈ B then a (false, false) else 0))
  diag ξ :=
    ((w (true, true) ξ) • Measure.dirac (true, true) +
        (w (true, false) ξ) • Measure.dirac (true, false)) +
      ((w (false, true) ξ) • Measure.dirac (false, true) +
        (w (false, false) ξ) • Measure.dirac (false, false))
  diag_finite _ := inferInstance
  inner_op B _ ξ := by
    classical
    have hfin₁ : ∀ (p q : Bool × Bool),
        ((w p ξ) • Measure.dirac p) B + ((w q ξ) • Measure.dirac q) B ≠ ⊤ := fun p q ↦ by
      by_cases hp : p ∈ B <;> by_cases hq : q ∈ B <;>
        simp [hp, hq, ENNReal.add_eq_top]
    by_cases htt : (true, true) ∈ B <;> by_cases htf : (true, false) ∈ B <;>
      by_cases hft : (false, true) ∈ B <;> by_cases hff : (false, false) ∈ B
    all_goals
      simp only [htt, htf, hft, hff, ↓reduceIte, add_apply, zero_apply, inner_add_right,
        inner_zero_right, hw]
      rw [ENNReal.toReal_add (hfin₁ (true, true) (true, false))
        (hfin₁ (false, true) (false, false))]
      simp [htt, htf, hft, hff, ENNReal.toReal_add]
  op_univ := by
    classical
    simpa using hsum

private lemma boolProdAtomPOVM_op {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : Bool × Bool → (E →L[ℂ] E)) (w : Bool × Bool → E → ℝ≥0)
    (hw : ∀ (p : Bool × Bool) (ξ : E), ⟪ξ, a p ξ⟫_ℂ = (((w p ξ : ℝ≥0) : ℝ) : ℂ))
    (hsum : (a (true, true) + a (true, false)) + (a (false, true) + a (false, false)) =
      ContinuousLinearMap.id ℂ E)
    (B : Set (Bool × Bool)) (hB : MeasurableSet B)
    [Decidable ((true, true) ∈ B)] [Decidable ((true, false) ∈ B)]
    [Decidable ((false, true) ∈ B)] [Decidable ((false, false) ∈ B)] :
    (boolProdAtomPOVM a w hw hsum).op B hB =
      ((if (true, true) ∈ B then a (true, true) else 0) +
          (if (true, false) ∈ B then a (true, false) else 0)) +
        ((if (false, true) ∈ B then a (false, true) else 0) +
          (if (false, false) ∈ B then a (false, false) else 0)) := by
  dsimp [boolProdAtomPOVM]
  split_ifs <;> rfl

private lemma inner_rankOne_self_eq_nnnorm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u ξ : E) :
    ⟪ξ, InnerProductSpace.rankOne ℂ u u ξ⟫_ℂ = (((‖⟪u, ξ⟫_ℂ‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ) := by
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, ← inner_conj_symm ξ u,
    Complex.mul_conj']
  norm_cast

private noncomputable def qubitBasis : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  EuclideanSpace.basisFun (Fin 2) ℂ

/-- Computational-basis rank-one orthogonal projection `|0⟩⟨0|` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def qubitProjZ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (qubitBasis 0) (qubitBasis 0)

private noncomputable def qubitProjZCompl :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (qubitBasis 1) (qubitBasis 1)

/-- Hadamard-basis rank-one orthogonal projection `|+⟩⟨+|` on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def qubitProjX : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (1 / 2 : ℂ) • InnerProductSpace.rankOne ℂ
    (qubitBasis 0 + qubitBasis 1) (qubitBasis 0 + qubitBasis 1)

private noncomputable def qubitProjXCompl :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (1 / 2 : ℂ) • InnerProductSpace.rankOne ℂ
    (qubitBasis 0 - qubitBasis 1) (qubitBasis 0 - qubitBasis 1)

private lemma qubitProjZ_add_compl :
    qubitProjZ + qubitProjZCompl = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hx := qubitBasis.sum_repr' ξ
  rw [Fin.sum_univ_two] at hx
  simpa [qubitProjZ, qubitProjZCompl, qubitBasis, InnerProductSpace.rankOne_apply] using hx

private lemma qubitProjX_add_compl :
    qubitProjX + qubitProjXCompl = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [← qubitProjZ_add_compl]
  simp only [add_apply, qubitProjX, qubitProjXCompl, qubitProjZ, qubitProjZCompl, smul_apply,
    InnerProductSpace.rankOne_apply, inner_add_left, inner_sub_left]
  module

private noncomputable def qubitJointAtomOp :
    Bool × Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  | (true, true) => 0
  | (true, false) => (1 / 2 : ℂ) • qubitProjZ
  | (false, true) => (1 / 2 : ℂ) • qubitProjX
  | (false, false) => (1 / 2 : ℂ) • qubitProjZCompl + (1 / 2 : ℂ) • qubitProjXCompl

private noncomputable def qubitJointAtomWeight :
    Bool × Bool → EuclideanSpace ℂ (Fin 2) → ℝ≥0
  | (true, true), _ => 0
  | (true, false), ξ => (1 / 2 : ℝ≥0) * ‖⟪qubitBasis 0, ξ⟫_ℂ‖₊ ^ 2
  | (false, true), ξ => (1 / 4 : ℝ≥0) * ‖⟪qubitBasis 0 + qubitBasis 1, ξ⟫_ℂ‖₊ ^ 2
  | (false, false), ξ =>
      (1 / 2 : ℝ≥0) * ‖⟪qubitBasis 1, ξ⟫_ℂ‖₊ ^ 2 +
        (1 / 4 : ℝ≥0) * ‖⟪qubitBasis 0 - qubitBasis 1, ξ⟫_ℂ‖₊ ^ 2

private lemma qubitJointAtomOp_inner (p : Bool × Bool) (ξ : EuclideanSpace ℂ (Fin 2)) :
    ⟪ξ, qubitJointAtomOp p ξ⟫_ℂ = (((qubitJointAtomWeight p ξ : ℝ≥0) : ℝ) : ℂ) := by
  rcases p with ⟨b₁, b₂⟩
  cases b₁ <;> cases b₂
  · simp only [qubitJointAtomOp, qubitJointAtomWeight, add_apply, smul_apply, qubitProjZCompl,
      qubitProjXCompl, inner_add_right, inner_smul_right, inner_rankOne_self_eq_nnnorm_sq,
      NNReal.coe_add, NNReal.coe_mul]
    push_cast
    ring
  · simp only [qubitJointAtomOp, qubitJointAtomWeight, smul_apply, qubitProjX,
      inner_smul_right, inner_rankOne_self_eq_nnnorm_sq, NNReal.coe_mul]
    push_cast
    ring
  · simp only [qubitJointAtomOp, qubitJointAtomWeight, smul_apply, qubitProjZ,
      inner_smul_right, inner_rankOne_self_eq_nnnorm_sq, NNReal.coe_mul]
    push_cast
    ring
  · simp [qubitJointAtomOp, qubitJointAtomWeight]

private lemma qubitJointAtomOp_sum :
    (qubitJointAtomOp (true, true) + qubitJointAtomOp (true, false)) +
        (qubitJointAtomOp (false, true) + qubitJointAtomOp (false, false)) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  have hz := qubitProjZ_add_compl
  have hx := qubitProjX_add_compl
  calc
    (qubitJointAtomOp (true, true) + qubitJointAtomOp (true, false)) +
        (qubitJointAtomOp (false, true) + qubitJointAtomOp (false, false))
        = (1 / 2 : ℂ) • (qubitProjZ + qubitProjZCompl) +
            (1 / 2 : ℂ) • (qubitProjX + qubitProjXCompl) := by
          simp only [qubitJointAtomOp]
          module
    _ = (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) +
          (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
          rw [hz, hx]
    _ = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
          refine ContinuousLinearMap.ext fun ξ ↦ ?_
          simp only [smul_apply, ContinuousLinearMap.id_apply, ← add_smul]
          norm_num

/-- Joint bipartite qubit POVM on `Bool × Bool` acting on `EuclideanSpace ℂ (Fin 2)` with
non-commuting computational-basis and Hadamard-basis marginals. -/
noncomputable def qubitJointPOVM : PosOpValMeasure (Bool × Bool) (EuclideanSpace ℂ (Fin 2)) :=
  boolProdAtomPOVM qubitJointAtomOp qubitJointAtomWeight
    qubitJointAtomOp_inner qubitJointAtomOp_sum

private noncomputable def qubitFstAtomOp :
    Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  | true => (1 / 2 : ℂ) • qubitProjZ
  | false => (1 / 2 : ℂ) • qubitProjZ + qubitProjZCompl

private noncomputable def qubitFstAtomWeight : Bool → EuclideanSpace ℂ (Fin 2) → ℝ≥0
  | true, ξ => (1 / 2 : ℝ≥0) * ‖⟪qubitBasis 0, ξ⟫_ℂ‖₊ ^ 2
  | false, ξ =>
      (1 / 2 : ℝ≥0) * ‖⟪qubitBasis 0, ξ⟫_ℂ‖₊ ^ 2 + ‖⟪qubitBasis 1, ξ⟫_ℂ‖₊ ^ 2

private lemma qubitFstAtomOp_inner (b : Bool) (ξ : EuclideanSpace ℂ (Fin 2)) :
    ⟪ξ, qubitFstAtomOp b ξ⟫_ℂ = (((qubitFstAtomWeight b ξ : ℝ≥0) : ℝ) : ℂ) := by
  cases b
  · simp only [qubitFstAtomOp, qubitFstAtomWeight, add_apply, smul_apply, qubitProjZ,
      qubitProjZCompl, inner_add_right, inner_smul_right, inner_rankOne_self_eq_nnnorm_sq,
      NNReal.coe_add, NNReal.coe_mul]
    push_cast
    ring
  · simp only [qubitFstAtomOp, qubitFstAtomWeight, smul_apply, qubitProjZ,
      inner_smul_right, inner_rankOne_self_eq_nnnorm_sq, NNReal.coe_mul]
    push_cast
    ring

private lemma qubitFstAtomOp_sum :
    qubitFstAtomOp true + qubitFstAtomOp false =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  calc
    qubitFstAtomOp true + qubitFstAtomOp false
        = qubitProjZ + qubitProjZCompl := by
          simp only [qubitFstAtomOp]
          refine ContinuousLinearMap.ext fun ξ ↦ ?_
          simp only [add_apply, smul_apply]
          module
    _ = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := qubitProjZ_add_compl

/-- First marginal qubit POVM on `Bool`, assigning `(1 / 2) • |0⟩⟨0|` to `{true}`. -/
noncomputable def qubitFstPOVM : PosOpValMeasure Bool (EuclideanSpace ℂ (Fin 2)) :=
  boolAtomPOVM qubitFstAtomOp qubitFstAtomWeight qubitFstAtomOp_inner qubitFstAtomOp_sum

private noncomputable def qubitSndAtomOp :
    Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
  | true => (1 / 2 : ℂ) • qubitProjX
  | false => (1 / 2 : ℂ) • qubitProjX + qubitProjXCompl

private noncomputable def qubitSndAtomWeight : Bool → EuclideanSpace ℂ (Fin 2) → ℝ≥0
  | true, ξ => (1 / 4 : ℝ≥0) * ‖⟪qubitBasis 0 + qubitBasis 1, ξ⟫_ℂ‖₊ ^ 2
  | false, ξ =>
      (1 / 4 : ℝ≥0) * ‖⟪qubitBasis 0 + qubitBasis 1, ξ⟫_ℂ‖₊ ^ 2 +
        (1 / 2 : ℝ≥0) * ‖⟪qubitBasis 0 - qubitBasis 1, ξ⟫_ℂ‖₊ ^ 2

private lemma qubitSndAtomOp_inner (b : Bool) (ξ : EuclideanSpace ℂ (Fin 2)) :
    ⟪ξ, qubitSndAtomOp b ξ⟫_ℂ = (((qubitSndAtomWeight b ξ : ℝ≥0) : ℝ) : ℂ) := by
  cases b
  · simp only [qubitSndAtomOp, qubitSndAtomWeight, add_apply, smul_apply, qubitProjX,
      qubitProjXCompl, inner_add_right, inner_smul_right, inner_rankOne_self_eq_nnnorm_sq,
      NNReal.coe_add, NNReal.coe_mul]
    push_cast
    ring
  · simp only [qubitSndAtomOp, qubitSndAtomWeight, smul_apply, qubitProjX,
      inner_smul_right, inner_rankOne_self_eq_nnnorm_sq, NNReal.coe_mul]
    push_cast
    ring

private lemma qubitSndAtomOp_sum :
    qubitSndAtomOp true + qubitSndAtomOp false =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  calc
    qubitSndAtomOp true + qubitSndAtomOp false
        = qubitProjX + qubitProjXCompl := by
          simp only [qubitSndAtomOp]
          refine ContinuousLinearMap.ext fun ξ ↦ ?_
          simp only [add_apply, smul_apply]
          module
    _ = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := qubitProjX_add_compl

/-- Second marginal qubit POVM on `Bool`, assigning `(1 / 2) • |+⟩⟨+|` to `{true}`. -/
noncomputable def qubitSndPOVM : PosOpValMeasure Bool (EuclideanSpace ℂ (Fin 2)) :=
  boolAtomPOVM qubitSndAtomOp qubitSndAtomWeight qubitSndAtomOp_inner qubitSndAtomOp_sum

/-- `(qubitJointPOVM, qubitFstPOVM, qubitSndPOVM)` is a quantum polymorphism on `Bool × Bool`. -/
theorem isQuantumPolymorphism_qubitJointPOVM :
    IsQuantumPolymorphism qubitJointPOVM qubitFstPOVM qubitSndPOVM := by
  rw [isQuantumPolymorphism_iff]
  have hz := qubitProjZ_add_compl
  have hx := qubitProjX_add_compl
  have hfalse₁ : (1 / 2 : ℂ) • qubitProjX + ((1 / 2 : ℂ) • qubitProjZCompl +
      (1 / 2 : ℂ) • qubitProjXCompl) = (1 / 2 : ℂ) • qubitProjZ + qubitProjZCompl := by
    calc
      (1 / 2 : ℂ) • qubitProjX + ((1 / 2 : ℂ) • qubitProjZCompl +
          (1 / 2 : ℂ) • qubitProjXCompl)
          = (1 / 2 : ℂ) • (qubitProjX + qubitProjXCompl) + (1 / 2 : ℂ) • qubitProjZCompl := by
            module
      _ = (1 / 2 : ℂ) • (qubitProjZ + qubitProjZCompl) + (1 / 2 : ℂ) • qubitProjZCompl := by
            rw [hx, hz]
      _ = (1 / 2 : ℂ) • qubitProjZ + qubitProjZCompl := by
            refine ContinuousLinearMap.ext fun ξ ↦ ?_
            simp only [add_apply, smul_apply]
            module
  have hfalse₂ : (1 / 2 : ℂ) • qubitProjZ + ((1 / 2 : ℂ) • qubitProjZCompl +
      (1 / 2 : ℂ) • qubitProjXCompl) = (1 / 2 : ℂ) • qubitProjX + qubitProjXCompl := by
    calc
      (1 / 2 : ℂ) • qubitProjZ + ((1 / 2 : ℂ) • qubitProjZCompl +
          (1 / 2 : ℂ) • qubitProjXCompl)
          = (1 / 2 : ℂ) • (qubitProjZ + qubitProjZCompl) + (1 / 2 : ℂ) • qubitProjXCompl := by
            module
      _ = (1 / 2 : ℂ) • (qubitProjX + qubitProjXCompl) + (1 / 2 : ℂ) • qubitProjXCompl := by
            rw [hz, hx]
      _ = (1 / 2 : ℂ) • qubitProjX + qubitProjXCompl := by
            refine ContinuousLinearMap.ext fun ξ ↦ ?_
            simp only [add_apply, smul_apply]
            module
  refine ⟨PosOpValMeasure.ext fun A hA ↦ ?_, PosOpValMeasure.ext fun B hB ↦ ?_⟩
  · classical
    rw [PosOpValMeasure.map_op, qubitJointPOVM, boolProdAtomPOVM_op, qubitFstPOVM, boolAtomPOVM_op]
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
    · simp only [Set.mem_preimage, ht, hf, ↓reduceIte, zero_add, qubitJointAtomOp, qubitFstAtomOp]
      rw [hfalse₁]
    · simp [ht, hf, qubitJointAtomOp, qubitFstAtomOp]
    · simp only [Set.mem_preimage, ht, hf, ↓reduceIte, zero_add, add_zero, qubitJointAtomOp,
        qubitFstAtomOp]
      rw [hfalse₁]
    · simp [ht, hf]
  · classical
    rw [PosOpValMeasure.map_op, qubitJointPOVM, boolProdAtomPOVM_op, qubitSndPOVM, boolAtomPOVM_op]
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
    · simp only [Set.mem_preimage, ht, hf, ↓reduceIte]
      calc
        (qubitJointAtomOp (true, true) + qubitJointAtomOp (true, false)) +
            (qubitJointAtomOp (false, true) + qubitJointAtomOp (false, false))
            = (qubitJointAtomOp (true, true) + qubitJointAtomOp (false, true)) +
                (qubitJointAtomOp (true, false) + qubitJointAtomOp (false, false)) := by abel
        _ = qubitSndAtomOp true + qubitSndAtomOp false := by
              simp only [qubitJointAtomOp, qubitSndAtomOp, zero_add]
              rw [hfalse₂]
    · simp [ht, hf, qubitJointAtomOp, qubitSndAtomOp]
    · simp only [Set.mem_preimage, ht, hf, ↓reduceIte, zero_add, qubitJointAtomOp,
        qubitSndAtomOp]
      rw [hfalse₂]
    · simp [ht, hf]

/-- Evaluation of `qubitFstPOVM` at `{true}`. -/
theorem qubitFstPOVM_op_true :
    qubitFstPOVM.op {true} (MeasurableSet.singleton true) = (1 / 2 : ℂ) • qubitProjZ := by
  classical
  rw [qubitFstPOVM, boolAtomPOVM_op]
  simp [qubitFstAtomOp]

/-- Evaluation of `qubitSndPOVM` at `{true}`. -/
theorem qubitSndPOVM_op_true :
    qubitSndPOVM.op {true} (MeasurableSet.singleton true) = (1 / 2 : ℂ) • qubitProjX := by
  classical
  rw [qubitSndPOVM, boolAtomPOVM_op]
  simp [qubitSndAtomOp]

/-- **Genuine non-commutativity of `qubitFstPOVM` and `qubitSndPOVM`**: the marginal operators at
`{true}` do not commute on `EuclideanSpace ℂ (Fin 2)`. -/
theorem qubitFstPOVM_not_comm_qubitSndPOVM :
    qubitFstPOVM.op {true} (MeasurableSet.singleton true) *
        qubitSndPOVM.op {true} (MeasurableSet.singleton true) ≠
      qubitSndPOVM.op {true} (MeasurableSet.singleton true) *
        qubitFstPOVM.op {true} (MeasurableSet.singleton true) := by
  rw [qubitFstPOVM_op_true, qubitSndPOVM_op_true]
  intro hcomm
  have heval := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (T (qubitBasis 0)).ofLp 1) hcomm
  have h00 : ⟪qubitBasis 0, qubitBasis 0⟫_ℂ = 1 :=
    orthonormal_iff_ite.mp qubitBasis.orthonormal 0 0
  have h10 : ⟪qubitBasis 1, qubitBasis 0⟫_ℂ = 0 :=
    qubitBasis.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  have hb01 : (qubitBasis 0).ofLp 1 = 0 := by
    simp [qubitBasis]
  have hb11 : (qubitBasis 1).ofLp 1 = 1 := by
    simp [qubitBasis]
  simp only [mul_apply_eq_comp, smul_apply, qubitProjZ, qubitProjX,
    InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_right, h00, h10, add_zero,
    WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, hb01, hb11, smul_eq_mul]
    at heval
  norm_num at heval

/-! ### 2. Instantiations of Naimark disintegration, slice domination, and pullbacks -/

/-- Even though `qubitFstPOVM` and `qubitSndPOVM` do not commute on `EuclideanSpace ℂ (Fin 2)`,
their Naimark coordinate lifts `naimarkFstPVM qubitJointPOVM` and `naimarkSndPVM qubitJointPOVM`
commute on `qubitJointPOVM.NaimarkSpace`. -/
theorem qubitJointPOVM_naimark_comm (A B : Set Bool) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (naimarkFstPVM qubitJointPOVM).proj A hA * (naimarkSndPVM qubitJointPOVM).proj B hB =
      (naimarkSndPVM qubitJointPOVM).proj B hB * (naimarkFstPVM qubitJointPOVM).proj A hA :=
  naimarkFstPVM_proj_comm_naimarkSndPVM_proj qubitJointPOVM A hA B hB

/-- Commuting-PVM rectangle dilation of `qubitJointPOVM` on `qubitJointPOVM.NaimarkSpace`. -/
theorem qubitJointPOVM_op_prod_eq_naimark
    (A B : Set Bool) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    qubitJointPOVM.op (A ×ˢ B) (hA.prod hB) =
      qubitJointPOVM.naimarkIsometry.toContinuousLinearMap.adjoint ∘L
        (naimarkFstPVM qubitJointPOVM).proj A hA ∘L
        (naimarkSndPVM qubitJointPOVM).proj B hB ∘L
        qubitJointPOVM.naimarkIsometry.toContinuousLinearMap :=
  quantumPolymorphism_op_prod_eq_naimark qubitJointPOVM A hA B hB

/-- Loewner slice-kernel domination for `(qubitJointPOVM, qubitFstPOVM, qubitSndPOVM)`. -/
theorem qubitJointPOVM_slice_le (A B : Set Bool) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (qubitFstPOVM.interKernel - sliceFstKernel qubitJointPOVM B hB).PosSemidef ∧
      (qubitSndPOVM.interKernel - sliceSndKernel qubitJointPOVM A hA).PosSemidef :=
  ⟨sliceFst_le_fstMarginal_interKernel isQuantumPolymorphism_qubitJointPOVM B hB,
    sliceSnd_le_sndMarginal_interKernel isQuantumPolymorphism_qubitJointPOVM A hA⟩

/-- Pullback contraction bounds on `qubitFstPOVM.NaimarkSpace` and `qubitSndPOVM.NaimarkSpace`. -/
theorem qubitJointPOVM_pullback_contraction
    (f₁ : qubitFstPOVM.NaimarkSpace) (f₂ : qubitSndPOVM.NaimarkSpace) :
    ‖fstMarginalPullbackIsometry isQuantumPolymorphism_qubitJointPOVM f₁‖ ≤ ‖f₁‖ ∧
      ‖sndMarginalPullbackIsometry isQuantumPolymorphism_qubitJointPOVM f₂‖ ≤ ‖f₂‖ :=
  ⟨norm_fstMarginalPullbackIsometry_le isQuantumPolymorphism_qubitJointPOVM f₁,
    norm_sndMarginalPullbackIsometry_le isQuantumPolymorphism_qubitJointPOVM f₂⟩

/-- Canonical RKHS Radon–Nikodym compression identities for `qubitJointPOVM`. -/
theorem qubitJointPOVM_radonNikodym_compression
    (A B : Set Bool) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (OperatorDilation.radonNikodymDeriv qubitFstPOVM.posSemidef_interKernel
        (posSemidef_sliceFstKernel qubitJointPOVM B hB)
        (sliceFst_le_fstMarginal_interKernel isQuantumPolymorphism_qubitJointPOVM B hB) =
      (fstMarginalPullbackIsometry isQuantumPolymorphism_qubitJointPOVM
          ).toContinuousLinearMap.adjoint ∘L
        (naimarkSndPVM qubitJointPOVM).proj B hB ∘L
        (fstMarginalPullbackIsometry isQuantumPolymorphism_qubitJointPOVM
          ).toContinuousLinearMap) ∧
    (OperatorDilation.radonNikodymDeriv qubitSndPOVM.posSemidef_interKernel
        (posSemidef_sliceSndKernel qubitJointPOVM A hA)
        (sliceSnd_le_sndMarginal_interKernel isQuantumPolymorphism_qubitJointPOVM A hA) =
      (sndMarginalPullbackIsometry isQuantumPolymorphism_qubitJointPOVM
          ).toContinuousLinearMap.adjoint ∘L
        (naimarkFstPVM qubitJointPOVM).proj A hA ∘L
        (sndMarginalPullbackIsometry isQuantumPolymorphism_qubitJointPOVM
          ).toContinuousLinearMap) :=
  ⟨radonNikodymDeriv_sliceFstKernel_eq_compression isQuantumPolymorphism_qubitJointPOVM B hB,
    radonNikodymDeriv_sliceSndKernel_eq_compression isQuantumPolymorphism_qubitJointPOVM A hA⟩

/-- Tensor-product RKHS Radon–Nikodym compression identities for `qubitFstPOVM.prod qubitSndPOVM`.
-/
theorem qubitJointPOVM_prod_radonNikodym_compression (B : Set Bool) (hB : MeasurableSet B) :
    let ι₁ := prodFstRKHSIsometry isQuantumPolymorphism_qubitJointPOVM
      qubitJointPOVM.naimarkIsometry (naimarkFstPVM qubitJointPOVM) (naimarkSndPVM qubitJointPOVM)
      (quantumPolymorphism_op_prod_eq_naimark qubitJointPOVM)
    OperatorDilation.radonNikodymDeriv
        ((qubitFstPOVM.prod qubitSndPOVM).map Prod.fst measurable_fst).posSemidef_interKernel
        (posSemidef_sliceFstKernel (qubitFstPOVM.prod qubitSndPOVM) B hB)
        (sliceFst_le_fstMarginal_interKernel
          (isQuantumPolymorphism_map_marginals (qubitFstPOVM.prod qubitSndPOVM)) B hB) =
      ι₁.toContinuousLinearMap.adjoint ∘L
        ((1 : qubitJointPOVM.NaimarkSpace →L[ℂ] qubitJointPOVM.NaimarkSpace).completionTensor
          ((naimarkSndPVM qubitJointPOVM).proj B hB)) ∘L
        ι₁.toContinuousLinearMap :=
  radonNikodymDeriv_prod_sliceFstKernel_eq_naimark_compression
    isQuantumPolymorphism_qubitJointPOVM B hB

/-! ### 3. Compiling Radon–Nikodym counterexamples on `(Bool × Bool, EuclideanSpace ℂ (Fin 2))` -/

/-- Uniform scalar probability measure on `Bool` assigning `1 / 2` to `true` and `false`. -/
noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0) • Measure.dirac true + (1 / 2 : ℝ≥0) • Measure.dirac false

/-- `uniformBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureUniformBoolMeasure : IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  change ((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true Set.univ +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false Set.univ = 1
  rw [Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, ← ENNReal.coe_add]
  norm_num

/-- Uniform product probability measure on `Bool × Bool` assigning `1 / 4` to each singleton. -/
noncomputable def uniformBoolProdMeasure : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

/-- `uniformBoolProdMeasure` is a probability measure on `Bool × Bool`. -/
instance instIsProbabilityMeasureUniformBoolProdMeasure :
    IsProbabilityMeasure uniformBoolProdMeasure := by
  rw [uniformBoolProdMeasure]
  infer_instance

/-- Uniform marginal qubit POVM on `Bool` acting on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def uniformMarginalPOVM : PosOpValMeasure Bool (EuclideanSpace ℂ (Fin 2)) :=
  scalarMeasurePOVM uniformBoolMeasure (EuclideanSpace ℂ (Fin 2))

/-- Uniform joint qubit POVM on `Bool × Bool` acting on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def uniformQubitPOVM : PosOpValMeasure (Bool × Bool) (EuclideanSpace ℂ (Fin 2)) :=
  scalarMeasurePOVM uniformBoolProdMeasure (EuclideanSpace ℂ (Fin 2))

/-- `(uniformQubitPOVM, uniformMarginalPOVM, uniformMarginalPOVM)` is a quantum polymorphism on
the nonempty standard Borel space `Bool × Bool` and separable Hilbert space
`EuclideanSpace ℂ (Fin 2)`. -/
theorem isQuantumPolymorphism_uniformQubitPOVM :
    IsQuantumPolymorphism uniformQubitPOVM uniformMarginalPOVM uniformMarginalPOVM := by
  rw [uniformQubitPOVM, uniformMarginalPOVM, isQuantumPolymorphism_scalarMeasurePOVM_iff,
    isClassicalPolymorphism_iff, uniformBoolProdMeasure]
  exact ⟨Measure.fst_prod, Measure.snd_prod⟩

private lemma uniformBoolMeasure_real_true :
    uniformBoolMeasure.real {true} = 1 / 2 := by
  simp [Measure.real_def, uniformBoolMeasure]

/-- Evaluation of `uniformMarginalPOVM` at `{true}` equals `(1 / 2) • id`. -/
theorem uniformMarginalPOVM_op_true :
    uniformMarginalPOVM.op {true} (MeasurableSet.singleton true) =
      (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  rw [uniformMarginalPOVM, scalarMeasurePOVM_op, uniformBoolMeasure_real_true]
  push_cast
  rfl

/-- Evaluation of `uniformQubitPOVM` at each singleton `(b₁, b₂)` equals `(1 / 4) • id`. -/
theorem uniformQubitPOVM_op_singleton (b₁ b₂ : Bool) :
    uniformQubitPOVM.op {(b₁, b₂)} (MeasurableSet.singleton (b₁, b₂)) =
      (1 / 4 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
  have hrect : ({(b₁, b₂)} : Set (Bool × Bool)) = {b₁} ×ˢ {b₂} := by
    ext ⟨x₁, x₂⟩
    simp [Prod.ext_iff]
  have hmeas : uniformBoolMeasure {b₁} = (1 / 2 : ℝ≥0) ∧
      uniformBoolMeasure {b₂} = (1 / 2 : ℝ≥0) := by
    constructor
    · cases b₁ <;> simp [uniformBoolMeasure]
    · cases b₂ <;> simp [uniformBoolMeasure]
  rw [uniformQubitPOVM, scalarMeasurePOVM_op, Measure.real_def, hrect, uniformBoolProdMeasure,
    Measure.prod_prod, hmeas.1, hmeas.2, ENNReal.toReal_mul]
  norm_num

private lemma half_smul_id_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :
    (0 : E →L[ℂ] E) ≤ (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E ∧
      (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E ≤ 1 := by
  have hpos : ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E).IsPositive := by
    rw [ContinuousLinearMap.isPositive_def']
    refine ⟨?_, fun x ↦ ?_⟩
    · change IsSelfAdjoint ((1 / 2 : ℂ) • (1 : E →L[ℂ] E))
      rw [IsSelfAdjoint, star_smul, star_one]
      simp
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        RCLike.ofReal_eq_complex_ofReal]
      have hconj : starRingEnd ℂ (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        simp [map_ofNat]
      rw [hconj, ← Complex.ofReal_mul]
      change 0 ≤ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]
      positivity
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos, ?_⟩
  rw [ContinuousLinearMap.le_def]
  have hsub : (1 : E →L[ℂ] E) - (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E =
      (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sub_apply, one_apply_eq_self, smul_apply, ContinuousLinearMap.id_apply]
    module
  rw [hsub]
  exact hpos

private lemma half_smul_id_not_idempotent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : E} (hv : v ≠ 0) :
    ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E) *
        ((1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E) ≠
      (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ E := by
  intro hidem
  have heval := congrArg (fun T : E →L[ℂ] E ↦ T v) hidem
  simp only [mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply, smul_smul] at heval
  have hzero : (((1 / 2 : ℂ) * (1 / 2 : ℂ) - (1 / 2 : ℂ)) • v) = 0 := by
    rw [sub_smul, heval, sub_self]
  rcases smul_eq_zero.mp hzero with hc | hv0
  · norm_num at hc
  · exact hv hv0

private lemma radonNikodymDeriv_eq_half_id_of_eq_half_interKernel
    {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (M : PosOpValMeasure X E)
    {L : Matrix {A : Set X // MeasurableSet A} {A : Set X // MeasurableSet A} (E →L[ℂ] E)}
    (hL : L.PosSemidef) (hML : (M.interKernel - L).PosSemidef)
    (hEq : L = (1 / 2 : ℂ) • M.interKernel) :
    OperatorDilation.radonNikodymDeriv M.posSemidef_interKernel hL hML =
      (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ M.NaimarkSpace := by
  symm
  obtain ⟨h0, h1⟩ := half_smul_id_bounds (E := M.NaimarkSpace)
  refine OperatorDilation.eq_radonNikodymDeriv M.posSemidef_interKernel hL hML h0 h1
    fun A₁ A₂ ↦ ?_
  rw [hEq, Matrix.smul_apply]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hk := congrArg (fun T : E →L[ℂ] E ↦ T w)
    (OperatorDilation.kernelFactor_adjoint_comp M.posSemidef_interKernel A₁ A₂)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
    at hk ⊢
  rw [hk]

/-- For `B = {true}`, `sliceFstKernel uniformQubitPOVM {true} _` equals
`(1 / 2) • uniformMarginalPOVM.interKernel`. -/
theorem sliceFstKernel_uniformQubitPOVM_true :
    sliceFstKernel uniformQubitPOVM {true} (MeasurableSet.singleton true) =
      (1 / 2 : ℂ) • uniformMarginalPOVM.interKernel := by
  refine Matrix.ext fun A₁ A₂ ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sliceFstKernel_apply, Matrix.smul_apply, PosOpValMeasure.interKernel_apply,
    uniformQubitPOVM, uniformMarginalPOVM, scalarMeasurePOVM_op, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  congr 1
  simp only [Measure.real_def, uniformBoolProdMeasure, Measure.prod_prod, ENNReal.toReal_mul]
  have ht : (uniformBoolMeasure {true}).toReal = 1 / 2 := uniformBoolMeasure_real_true
  rw [ht]
  push_cast
  ring

/-- **Counterexample for the single-POVM Radon–Nikodym projection claim**: the canonical RKHS
Radon–Nikodym derivative of `sliceFstKernel uniformQubitPOVM {true} _` with respect to
`uniformMarginalPOVM.interKernel` equals `(1 / 2) • id` on `uniformMarginalPOVM.NaimarkSpace`. -/
theorem radonNikodymDeriv_uniformQubitPOVM_true_eq_half_id :
    OperatorDilation.radonNikodymDeriv uniformMarginalPOVM.posSemidef_interKernel
        (posSemidef_sliceFstKernel uniformQubitPOVM {true} (MeasurableSet.singleton true))
        (sliceFst_le_fstMarginal_interKernel isQuantumPolymorphism_uniformQubitPOVM
          {true} (MeasurableSet.singleton true)) =
      (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ uniformMarginalPOVM.NaimarkSpace :=
  radonNikodymDeriv_eq_half_id_of_eq_half_interKernel uniformMarginalPOVM
    (posSemidef_sliceFstKernel uniformQubitPOVM {true} (MeasurableSet.singleton true))
    (sliceFst_le_fstMarginal_interKernel isQuantumPolymorphism_uniformQubitPOVM
      {true} (MeasurableSet.singleton true))
    sliceFstKernel_uniformQubitPOVM_true

/-- **Non-idempotence of the canonical RKHS Radon–Nikodym derivative**: `Γ * Γ ≠ Γ` on
`uniformMarginalPOVM.NaimarkSpace`. -/
theorem radonNikodymDeriv_uniformQubitPOVM_true_not_idempotent :
    let Γ := OperatorDilation.radonNikodymDeriv uniformMarginalPOVM.posSemidef_interKernel
      (posSemidef_sliceFstKernel uniformQubitPOVM {true} (MeasurableSet.singleton true))
      (sliceFst_le_fstMarginal_interKernel isQuantumPolymorphism_uniformQubitPOVM
        {true} (MeasurableSet.singleton true))
    Γ * Γ ≠ Γ ∧ ¬ IsIdempotentElem Γ := by
  intro Γ
  have hv : uniformMarginalPOVM.naimarkIsometry (qubitBasis 0) ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [uniformMarginalPOVM.naimarkIsometry.norm_map, qubitBasis.orthonormal.1 0, norm_zero] at hn
    exact one_ne_zero hn
  have hneq : Γ * Γ ≠ Γ := by
    rw [show Γ = (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ uniformMarginalPOVM.NaimarkSpace from
      radonNikodymDeriv_uniformQubitPOVM_true_eq_half_id]
    exact half_smul_id_not_idempotent hv
  exact ⟨hneq, hneq⟩

/-- No projection-valued measure `P₂` on `uniformMarginalPOVM.NaimarkSpace` can satisfy
`dQ(· × {true}) / dQ₁ = P₂({true})`. -/
theorem not_exists_pvm_eq_radonNikodymDeriv_uniformQubitPOVM :
    ¬ ∃ P₂ : TauCeti.ProjValMeasure Bool uniformMarginalPOVM.NaimarkSpace,
      OperatorDilation.radonNikodymDeriv uniformMarginalPOVM.posSemidef_interKernel
          (posSemidef_sliceFstKernel uniformQubitPOVM {true} (MeasurableSet.singleton true))
          (sliceFst_le_fstMarginal_interKernel isQuantumPolymorphism_uniformQubitPOVM
            {true} (MeasurableSet.singleton true)) =
        P₂.proj {true} (MeasurableSet.singleton true) := by
  rintro ⟨P₂, hP₂⟩
  have hneq := radonNikodymDeriv_uniformQubitPOVM_true_not_idempotent.1
  rw [hP₂] at hneq
  exact hneq (P₂.proj_idem {true} (MeasurableSet.singleton true))

/-- No projection-valued measure `P₁` on `EuclideanSpace ℂ (Fin 2)` can represent
`uniformMarginalPOVM.op {true} _` directly as `P₁.proj {true} _`. -/
theorem not_exists_pvm_eq_uniformMarginalPOVM :
    ∀ P₁ : TauCeti.ProjValMeasure Bool (EuclideanSpace ℂ (Fin 2)),
      P₁.proj {true} (MeasurableSet.singleton true) ≠
        uniformMarginalPOVM.op {true} (MeasurableSet.singleton true) := by
  intro P₁ hEq
  have hv : qubitBasis 0 ≠ 0 := qubitBasis.orthonormal.ne_zero 0
  have hidem := P₁.proj_idem {true} (MeasurableSet.singleton true)
  rw [hEq, uniformMarginalPOVM_op_true] at hidem
  exact half_smul_id_not_idempotent hv hidem

/-- No Naimark dilation `(V, P₁, P₂)` on `H = EuclideanSpace ℂ (Fin 2)` itself (without enlarging
the Hilbert space) can dilate `uniformQubitPOVM` on rectangles. -/
theorem not_exists_self_space_dilation_uniformQubitPOVM :
    ¬ ∃ (V : EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2))
        (P₁ P₂ : TauCeti.ProjValMeasure Bool (EuclideanSpace ℂ (Fin 2))),
      ∀ (A B : Set Bool) (hA : MeasurableSet A) (hB : MeasurableSet B),
        uniformQubitPOVM.op (A ×ˢ B) (hA.prod hB) =
          V.toContinuousLinearMap.adjoint ∘L P₁.proj A hA ∘L P₂.proj B hB ∘L
            V.toContinuousLinearMap := by
  rintro ⟨V, P₁, P₂, hdil⟩
  have hsurj : Function.Surjective V.toLinearMap :=
    LinearMap.surjective_of_injective V.injective
  have hVVadj : V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun z ↦ ?_
    obtain ⟨w, rfl⟩ := hsurj z
    change ⟪V w, V (V.toContinuousLinearMap.adjoint y)⟫_ℂ = ⟪V w, y⟫_ℂ
    rw [V.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hQ₁ : V.toContinuousLinearMap.adjoint ∘L
      P₁.proj {true} (MeasurableSet.singleton true) ∘L V.toContinuousLinearMap =
      uniformMarginalPOVM.op {true} (MeasurableSet.singleton true) := by
    have h := hdil {true} Set.univ (MeasurableSet.singleton true) MeasurableSet.univ
    rw [P₂.proj_univ, ContinuousLinearMap.id_comp,
      ← isQuantumPolymorphism_uniformQubitPOVM.op_prod_univ] at h
    exact h.symm
  let T := V.toContinuousLinearMap.adjoint ∘L
    P₁.proj {true} (MeasurableSet.singleton true) ∘L V.toContinuousLinearMap
  have hT_idem : T * T = T := by
    change (V.toContinuousLinearMap.adjoint ∘L
        P₁.proj {true} (MeasurableSet.singleton true) ∘L V.toContinuousLinearMap) ∘L
      (V.toContinuousLinearMap.adjoint ∘L
        P₁.proj {true} (MeasurableSet.singleton true) ∘L V.toContinuousLinearMap) = T
    calc
      (V.toContinuousLinearMap.adjoint ∘L
          P₁.proj {true} (MeasurableSet.singleton true) ∘L V.toContinuousLinearMap) ∘L
        (V.toContinuousLinearMap.adjoint ∘L
          P₁.proj {true} (MeasurableSet.singleton true) ∘L V.toContinuousLinearMap)
          = V.toContinuousLinearMap.adjoint ∘L
              P₁.proj {true} (MeasurableSet.singleton true) ∘L
              (V.toContinuousLinearMap ∘L V.toContinuousLinearMap.adjoint) ∘L
              P₁.proj {true} (MeasurableSet.singleton true) ∘L V.toContinuousLinearMap := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = V.toContinuousLinearMap.adjoint ∘L
            (P₁.proj {true} (MeasurableSet.singleton true) *
              P₁.proj {true} (MeasurableSet.singleton true)) ∘L V.toContinuousLinearMap := by
          rw [hVVadj, ContinuousLinearMap.id_comp, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_assoc]
      _ = T := by rw [P₁.proj_idem]
  have hv : qubitBasis 0 ≠ 0 := qubitBasis.orthonormal.ne_zero 0
  change T = uniformMarginalPOVM.op {true} (MeasurableSet.singleton true) at hQ₁
  rw [hQ₁, uniformMarginalPOVM_op_true] at hT_idem
  exact half_smul_id_not_idempotent hv hT_idem

/-- For `B = {true}`, `sliceFstKernel (uniformMarginalPOVM.prod uniformMarginalPOVM) {true} _`
equals `(1 / 2) • ((uniformMarginalPOVM.prod uniformMarginalPOVM).map Prod.fst _).interKernel`. -/
theorem sliceFstKernel_prod_uniformMarginalPOVM_true :
    sliceFstKernel (uniformMarginalPOVM.prod uniformMarginalPOVM) {true}
        (MeasurableSet.singleton true) =
      (1 / 2 : ℂ) •
        ((uniformMarginalPOVM.prod uniformMarginalPOVM).map Prod.fst measurable_fst).interKernel :=
  Matrix.ext fun A₁ A₂ ↦ by
    rw [sliceFstKernel_apply, Matrix.smul_apply, PosOpValMeasure.interKernel_apply,
      PosOpValMeasure.prod_op_prod uniformMarginalPOVM uniformMarginalPOVM
        (A₁.1 ∩ A₂.1) (A₁.2.inter A₂.2) {true} (MeasurableSet.singleton true),
      uniformMarginalPOVM_op_true, ContinuousLinearMap.completionTensor_smul_right,
      PosOpValMeasure.prod_map_fst]

/-- **Counterexample for the tensor-product Radon–Nikodym projection claim**: the canonical RKHS
Radon–Nikodym derivative of `sliceFstKernel (uniformMarginalPOVM.prod uniformMarginalPOVM) {true} _`
with respect to `((uniformMarginalPOVM.prod uniformMarginalPOVM).map Prod.fst _).interKernel`
equals `(1 / 2) • id`. -/
theorem radonNikodymDeriv_prod_uniformMarginalPOVM_true_eq_half_id :
    OperatorDilation.radonNikodymDeriv
        ((uniformMarginalPOVM.prod uniformMarginalPOVM).map Prod.fst
          measurable_fst).posSemidef_interKernel
        (posSemidef_sliceFstKernel (uniformMarginalPOVM.prod uniformMarginalPOVM)
          {true} (MeasurableSet.singleton true))
        (sliceFst_le_fstMarginal_interKernel
          (isQuantumPolymorphism_map_marginals (uniformMarginalPOVM.prod uniformMarginalPOVM))
          {true} (MeasurableSet.singleton true)) =
      (1 / 2 : ℂ) •
        ContinuousLinearMap.id ℂ
          ((uniformMarginalPOVM.prod uniformMarginalPOVM).map Prod.fst
            measurable_fst).NaimarkSpace :=
  radonNikodymDeriv_eq_half_id_of_eq_half_interKernel
    ((uniformMarginalPOVM.prod uniformMarginalPOVM).map Prod.fst measurable_fst)
    (posSemidef_sliceFstKernel (uniformMarginalPOVM.prod uniformMarginalPOVM)
      {true} (MeasurableSet.singleton true))
    (sliceFst_le_fstMarginal_interKernel
      (isQuantumPolymorphism_map_marginals (uniformMarginalPOVM.prod uniformMarginalPOVM))
      {true} (MeasurableSet.singleton true))
    sliceFstKernel_prod_uniformMarginalPOVM_true

/-- **Non-idempotence of the tensor-product RKHS Radon–Nikodym derivative**: `Γ⊗ * Γ⊗ ≠ Γ⊗`. -/
theorem radonNikodymDeriv_prod_uniformMarginalPOVM_true_not_idempotent :
    let Qp := uniformMarginalPOVM.prod uniformMarginalPOVM
    let Γ := OperatorDilation.radonNikodymDeriv
      (Qp.map Prod.fst measurable_fst).posSemidef_interKernel
      (posSemidef_sliceFstKernel Qp {true} (MeasurableSet.singleton true))
      (sliceFst_le_fstMarginal_interKernel (isQuantumPolymorphism_map_marginals Qp)
        {true} (MeasurableSet.singleton true))
    Γ * Γ ≠ Γ ∧ ¬ IsIdempotentElem Γ := by
  intro Qp Γ
  let w₀ : UniformSpace.Completion
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    ((qubitBasis 0 ⊗ₜ[ℂ] qubitBasis 0 :
      EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) : _)
  have hw₀ : ‖w₀‖ = 1 := by
    rw [UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul,
      qubitBasis.orthonormal.1 0, mul_one]
  have hv : (Qp.map Prod.fst measurable_fst).naimarkIsometry w₀ ≠ 0 := by
    intro h0
    have hn := congrArg norm h0
    rw [(Qp.map Prod.fst measurable_fst).naimarkIsometry.norm_map, hw₀, norm_zero] at hn
    exact one_ne_zero hn
  have hneq : Γ * Γ ≠ Γ := by
    dsimp only [Γ, Qp]
    rw [radonNikodymDeriv_prod_uniformMarginalPOVM_true_eq_half_id]
    exact half_smul_id_not_idempotent hv
  exact ⟨hneq, hneq⟩

/-- No projection-valued measure `P` on the marginal RKHS of
`uniformMarginalPOVM.prod uniformMarginalPOVM` can equal its canonical RKHS Radon–Nikodym
derivative at `{true}`. -/
theorem not_exists_pvm_eq_radonNikodymDeriv_prod_uniformMarginalPOVM :
    let Qp := uniformMarginalPOVM.prod uniformMarginalPOVM
    ¬ ∃ P : TauCeti.ProjValMeasure Bool (Qp.map Prod.fst measurable_fst).NaimarkSpace,
      OperatorDilation.radonNikodymDeriv
          (Qp.map Prod.fst measurable_fst).posSemidef_interKernel
          (posSemidef_sliceFstKernel Qp {true} (MeasurableSet.singleton true))
          (sliceFst_le_fstMarginal_interKernel (isQuantumPolymorphism_map_marginals Qp)
            {true} (MeasurableSet.singleton true)) =
        P.proj {true} (MeasurableSet.singleton true) := by
  intro Qp
  rintro ⟨P, hP⟩
  have hneq := radonNikodymDeriv_prod_uniformMarginalPOVM_true_not_idempotent.1
  rw [hP] at hneq
  exact hneq (P.proj_idem {true} (MeasurableSet.singleton true))

/-- Overlapping measurable sets `A₀ = A₁ = Set.univ` demonstrate that the Naimark quadratic form
`∑ i, ∑ j, ⟪h i, Q(A i ∩ A j) (h j)⟫` (`= 4`) strictly exceeds `∑ i, ‖P(A i) (V (h i))‖ ^ 2`
(`= 2`) when `{Aᵢ}` are not pairwise disjoint. -/
theorem povm_interKernel_overlapping_sum_ne_sum_norm_sq :
    let A : Fin 2 → Set Bool := fun _ ↦ Set.univ
    let h : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℂ 0
    (∑ i : Fin 2, ∑ j : Fin 2,
        ⟪h i, uniformMarginalPOVM.op (A i ∩ A j)
          (MeasurableSet.univ.inter MeasurableSet.univ) (h j)⟫_ℂ) ≠
      ∑ i : Fin 2, ((‖uniformMarginalPOVM.naimarkPVM.proj (A i) MeasurableSet.univ
        (uniformMarginalPOVM.naimarkIsometry (h i))‖ ^ 2 : ℝ) : ℂ) := by
  intro A h
  have h00 : ⟪EuclideanSpace.basisFun (Fin 2) ℂ 0, EuclideanSpace.basisFun (Fin 2) ℂ 0⟫_ℂ = 1 :=
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal 0 0
  have hnorm : ‖EuclideanSpace.basisFun (Fin 2) ℂ 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  simp only [A, h, Set.inter_self, PosOpValMeasure.op_univ, ContinuousLinearMap.id_apply, h00,
    TauCeti.ProjValMeasure.proj_univ, LinearIsometry.norm_map, hnorm, one_pow,
    Fin.sum_univ_two]
  norm_num

end Papers.arxiv_2407_11846

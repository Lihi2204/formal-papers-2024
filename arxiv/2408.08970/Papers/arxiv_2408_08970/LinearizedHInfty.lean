module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas A. Corbin, Boris Kramer, "Scalable
   Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems",
   arXiv:2408.08970v1, https://arxiv.org/abs/2408.08970v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import PaperLib.Optimization.RobustControl.HInftyCertificate
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2408_08970.HInftyBalancing

import PaperLib.LinearAlgebra.Matrix.Kronecker
import PaperLib.NumericalAnalysis.LinearAlgebra.CoupledSylvester
import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Linearized $\mathcal{H}_\infty$ AREs, Critical Gain $\gamma_0$, and Accretive Similarity

This module continues `Papers.arxiv-2408.08970.HInftyBalancing` to formalize under standard Lean
axioms the linearized $\mathcal{H}_\infty$ control theory underlying Theorems 1, 2, and 3:

1. **Linearized $\mathcal{H}_\infty$ algebraic Riccati equations**:
   - Past and future $\mathcal{H}_\infty$ ARE residuals `pastAREResidual`, `futureAREResidual`,
     solution predicates `IsPastHInftyARE`, `IsStabilizingPastARE`, `IsFutureHInftyARE`,
     `IsStabilizingFutureARE`, and exact quadratic-form bridge to `pastHJBOp` and `futureHJBOp` on
     `ControlAffineSystem.linear`.
   - Unconditional uniqueness (`IsStabilizingPastARE.eq`, `IsStabilizingFutureARE.eq`) for
     arbitrary `η : ℝ` via coprimality of Hurwitz and anti-Hurwitz characteristic polynomials
     (`isCoprime_charpoly_of_isHurwitzStable_neg`) and the Sylvester–Rosenblum theorem.
   - Existence, uniqueness, and strict positive definiteness for controllable and observable
     `(A, B, C)` both for `1 < γ` (`η > 0`) and in the open-loop Hurwitz regime `η = 0` (`γ = 1`).
2. **Frequency-domain critical gain `gammaZero` and Hurwitz-to-accretive similarity**:
   - Two-block regulated closed-loop frequency response `closedLoopFreqResponse` stacking `[C; K]`,
     stabilizing-controller $\mathcal{H}_\infty$ gain set `hInftyAdmissibleGainSet` (nonempty iff
     `Matrix.IsContinuousStabilizable A B`), and infimal critical gain `gammaZero` with
     nonnegativity under continuous stabilizability.
   - Frequency-domain Riccati completion-of-squares link proving that any stabilizing future ARE
     solution `W₂` for `γ > 0` yields stabilizing state feedback `K = -Bᵀ W₂` with closed-loop
     $\mathcal{H}_\infty$ norm `≤ γ`, hence `gammaZero A B C ≤ γ` (and `gammaZero A B C ≤ 1` for
     controllable/observable `(A, B, C)`).
   - General-linear similarity conjugation transforming `-M` into a strictly accretive matrix for
     every Hurwitz-stable `M` (`exists_gl_conj_isStrictlyAccretive_of_isHurwitzStable`), enabling
     direct inversion of `kWayLyapunov` matrices via Kronecker accretivity.
3. **Concrete `Fin 2` linear $\mathcal{H}_\infty$ witness**:
   - Explicit controllable, observable, Hurwitz planar linear system instantiating admissible
     trajectories, energy bounds, unique stabilizing ARE solutions, `gammaZero ≤ 1`, and strictly
     accretive similarity conjugation.

## Main declarations

- `Papers.arxiv_2408_08970.pastAREResidual`,
  `Papers.arxiv_2408_08970.futureAREResidual`,
  `Papers.arxiv_2408_08970.IsPastHInftyARE`,
  `Papers.arxiv_2408_08970.IsStabilizingPastARE`,
  `Papers.arxiv_2408_08970.IsFutureHInftyARE`,
  `Papers.arxiv_2408_08970.IsStabilizingFutureARE`,
  `Papers.arxiv_2408_08970.pastHJBOp_half_quadForm_eq`,
  `Papers.arxiv_2408_08970.futureHJBOp_half_quadForm_eq`.
- `Papers.arxiv_2408_08970.isCoprime_charpoly_of_isHurwitzStable_neg`,
  `Papers.arxiv_2408_08970.IsStabilizingPastARE.eq`,
  `Papers.arxiv_2408_08970.IsStabilizingFutureARE.eq`,
  `Papers.arxiv_2408_08970.existsUnique_isStabilizingFutureARE_of_one_lt`,
  `Papers.arxiv_2408_08970.existsUnique_isStabilizingPastARE_of_one_lt`,
  `Papers.arxiv_2408_08970.existsUnique_isStabilizingPastARE_zero`,
  `Papers.arxiv_2408_08970.existsUnique_isStabilizingFutureARE_zero`.
- `Papers.arxiv_2408_08970.closedLoopFreqResponse`,
  `Papers.arxiv_2408_08970.hInftyAdmissibleGainSet_nonempty_iff`,
  `Papers.arxiv_2408_08970.gammaZero`,
  `Papers.arxiv_2408_08970.gammaZero_nonneg`,
  `Papers.arxiv_2408_08970.exists_stabilizing_hInftyNorm_lt_of_gammaZero_lt`,
  `Papers.arxiv_2408_08970.gammaZero_le_of_isStabilizingFutureARE`,
  `Papers.arxiv_2408_08970.gammaZero_le_one_of_isControllable_of_isObservable`,
  `Papers.arxiv_2408_08970.exists_gl_conj_isStrictlyAccretive_of_isHurwitzStable`.
- `Papers.arxiv_2408_08970.fin2Witness_linear_hinfinity`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.08970v1`):
- Section III.A & III.B:
  - Theorem 1 (, Eq. (10) , lines 627–658):
    `pastAREResidual`, `IsPastHInftyARE`, `IsStabilizingPastARE`, `pastHJBOp_half_quadForm_eq`,
    `existsUnique_isStabilizingPastARE_of_one_lt`, `existsUnique_isStabilizingPastARE_zero`,
    `gammaZero`.
  - Theorem 2 (, Eq. (12) , lines 659–686):
    `futureAREResidual`, `IsFutureHInftyARE`, `IsStabilizingFutureARE`,
    `futureHJBOp_half_quadForm_eq`, `existsUnique_isStabilizingFutureARE_of_one_lt`,
    `existsUnique_isStabilizingFutureARE_zero`, `gammaZero_le_of_isStabilizingFutureARE`.
  - Theorem 3 (lines 969–978): `exists_gl_conj_isStrictlyAccretive_of_isHurwitzStable`.

## Formalization Notes

In the proof of Theorem 3 (`main.tex:974–976`), the text writes that `A + B Bᵀ V₂` is
asymptotically stable; per Eq. (6) (`main.tex:568`, citing Scherpen 1996, Thm. 5.2), it is the
reverse-time linearization `-(A + B Bᵀ V₂)` that is Hurwitz stable (`IsStabilizingPastARE`), while
`A + B Bᵀ V₂` is anti-Hurwitz. Because `ℒ_k(A + B Bᵀ V₂)ᵀ = -ℒ_k(-(A + B Bᵀ V₂))ᵀ`, Theorem 3's
invertibility and unique-solvability conclusion holds unchanged; see
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2408_08970

private lemma dotProduct_mulVec_symm_fin {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hP.eq, Matrix.vecMul_transpose, dotProduct_comm, hP.eq]

private lemma transpose_mulVec_dotProduct_fin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

/-! ### 1. Linearized $\mathcal{H}_\infty$ AREs and Quadratic HJB Reduction -/

/-- Linearized past $\mathcal{H}_\infty$ algebraic Riccati residual
`Aᵀ * V₂ + V₂ * A - η • (Cᵀ * C) + V₂ * B * Bᵀ * V₂`. -/
def pastAREResidual {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ) (V₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * V₂ + V₂ * A - η • (Cᵀ * C) + V₂ * B * Bᵀ * V₂

/-- Definitional expansion of `pastAREResidual`. -/
theorem pastAREResidual_def {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (V₂ : Matrix (Fin n) (Fin n) ℝ) :
    pastAREResidual A B C η V₂ = Aᵀ * V₂ + V₂ * A - η • (Cᵀ * C) + V₂ * B * Bᵀ * V₂ := rfl

@[simp, grind =]
theorem pastAREResidual_apply {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (V₂ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    pastAREResidual A B C η V₂ i j =
      (Aᵀ * V₂ + V₂ * A - η • (Cᵀ * C) + V₂ * B * Bᵀ * V₂) i j := rfl

/-- Linearized future $\mathcal{H}_\infty$ algebraic Riccati residual
`Aᵀ * W₂ + W₂ * A + Cᵀ * C - η • (W₂ * B * Bᵀ * W₂)`. -/
def futureAREResidual {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ) (W₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * W₂ + W₂ * A + Cᵀ * C - η • (W₂ * B * Bᵀ * W₂)

/-- Definitional expansion of `futureAREResidual`. -/
theorem futureAREResidual_def {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (W₂ : Matrix (Fin n) (Fin n) ℝ) :
    futureAREResidual A B C η W₂ = Aᵀ * W₂ + W₂ * A + Cᵀ * C - η • (W₂ * B * Bᵀ * W₂) := rfl

@[simp, grind =]
theorem futureAREResidual_apply {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (W₂ : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    futureAREResidual A B C η W₂ i j =
      (Aᵀ * W₂ + W₂ * A + Cᵀ * C - η • (W₂ * B * Bᵀ * W₂)) i j := rfl

/-- `V₂` is a symmetric positive-semidefinite solution to the linearized past $\mathcal{H}_\infty$
ARE `Aᵀ V₂ + V₂ A - η Cᵀ C + V₂ B Bᵀ V₂ = 0`. -/
def IsPastHInftyARE {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ) (V₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  V₂.IsSymm ∧ V₂.PosSemidef ∧ pastAREResidual A B C η V₂ = 0

/-- Definitional unfolding of `IsPastHInftyARE`. -/
theorem isPastHInftyARE_def {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (V₂ : Matrix (Fin n) (Fin n) ℝ) :
    IsPastHInftyARE A B C η V₂ =
      (V₂.IsSymm ∧ V₂.PosSemidef ∧ pastAREResidual A B C η V₂ = 0) := rfl

@[simp, grind =]
theorem isPastHInftyARE_iff {n m pOut : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin pOut) (Fin n) ℝ} {η : ℝ}
    {V₂ : Matrix (Fin n) (Fin n) ℝ} :
    IsPastHInftyARE A B C η V₂ ↔
      V₂.IsSymm ∧ V₂.PosSemidef ∧ pastAREResidual A B C η V₂ = 0 := Iff.rfl

/-- `V₂` is a stabilizing solution to the past $\mathcal{H}_\infty$ ARE if `IsPastHInftyARE`
holds and `-(A + B * Bᵀ * V₂)` is Hurwitz stable (i.e., the closed-loop reverse-time drift is
asymptotically stable). -/
def IsStabilizingPastARE {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (V₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPastHInftyARE A B C η V₂ ∧ (-(A + B * Bᵀ * V₂)).IsHurwitzStable

/-- Definitional unfolding of `IsStabilizingPastARE`. -/
theorem isStabilizingPastARE_def {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (V₂ : Matrix (Fin n) (Fin n) ℝ) :
    IsStabilizingPastARE A B C η V₂ =
      (IsPastHInftyARE A B C η V₂ ∧ (-(A + B * Bᵀ * V₂)).IsHurwitzStable) := rfl

@[simp, grind =]
theorem isStabilizingPastARE_iff {n m pOut : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin pOut) (Fin n) ℝ} {η : ℝ}
    {V₂ : Matrix (Fin n) (Fin n) ℝ} :
    IsStabilizingPastARE A B C η V₂ ↔
      IsPastHInftyARE A B C η V₂ ∧ (-(A + B * Bᵀ * V₂)).IsHurwitzStable := Iff.rfl

/-- `W₂` is a symmetric positive-semidefinite solution to the linearized future
$\mathcal{H}_\infty$ ARE `Aᵀ W₂ + W₂ A + Cᵀ C - η W₂ B Bᵀ W₂ = 0`. -/
def IsFutureHInftyARE {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ) (W₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  W₂.IsSymm ∧ W₂.PosSemidef ∧ futureAREResidual A B C η W₂ = 0

/-- Definitional unfolding of `IsFutureHInftyARE`. -/
theorem isFutureHInftyARE_def {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (W₂ : Matrix (Fin n) (Fin n) ℝ) :
    IsFutureHInftyARE A B C η W₂ =
      (W₂.IsSymm ∧ W₂.PosSemidef ∧ futureAREResidual A B C η W₂ = 0) := rfl

@[simp, grind =]
theorem isFutureHInftyARE_iff {n m pOut : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin pOut) (Fin n) ℝ} {η : ℝ}
    {W₂ : Matrix (Fin n) (Fin n) ℝ} :
    IsFutureHInftyARE A B C η W₂ ↔
      W₂.IsSymm ∧ W₂.PosSemidef ∧ futureAREResidual A B C η W₂ = 0 := Iff.rfl

/-- `W₂` is a stabilizing solution to the future $\mathcal{H}_\infty$ ARE if
`IsFutureHInftyARE` holds and `A - η • (B * Bᵀ * W₂)` is Hurwitz stable. -/
def IsStabilizingFutureARE {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (W₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsFutureHInftyARE A B C η W₂ ∧ (A - η • (B * Bᵀ * W₂)).IsHurwitzStable

/-- Definitional unfolding of `IsStabilizingFutureARE`. -/
theorem isStabilizingFutureARE_def {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    (W₂ : Matrix (Fin n) (Fin n) ℝ) :
    IsStabilizingFutureARE A B C η W₂ =
      (IsFutureHInftyARE A B C η W₂ ∧ (A - η • (B * Bᵀ * W₂)).IsHurwitzStable) := rfl

@[simp, grind =]
theorem isStabilizingFutureARE_iff {n m pOut : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin pOut) (Fin n) ℝ} {η : ℝ}
    {W₂ : Matrix (Fin n) (Fin n) ℝ} :
    IsStabilizingFutureARE A B C η W₂ ↔
      IsFutureHInftyARE A B C η W₂ ∧ (A - η • (B * Bᵀ * W₂)).IsHurwitzStable := Iff.rfl

/-- Quadratic-form bridge between `pastHJBOp` on `ControlAffineSystem.linear A B C` and
`pastAREResidual`: for symmetric `V₂`, `pastHJBOp` of `(1 / 2) * (x ⬝ᵥ (V₂ *ᵥ x))` equals
`(1 / 2) * (x ⬝ᵥ (pastAREResidual A B C η V₂ *ᵥ x))`. -/
theorem pastHJBOp_half_quadForm_eq {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    {V₂ : Matrix (Fin n) (Fin n) ℝ} (hV₂ : V₂.IsSymm) (x : Fin n → ℝ) :
    pastHJBOp (ControlAffineSystem.linear A B C) η
        (fun z : Fin n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (V₂ *ᵥ z))) x =
      (1 / 2 : ℝ) * (x ⬝ᵥ (pastAREResidual A B C η V₂ *ᵥ x)) := by
  rw [pastHJBOp_def, coordGrad_half_quadForm hV₂, ControlAffineSystem.linear_drift,
    ControlAffineSystem.linear_inputMap, ControlAffineSystem.linear_outputMap, pastAREResidual_def]
  have hAtV : x ⬝ᵥ ((Aᵀ * V₂) *ᵥ x) = (V₂ *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← transpose_mulVec_dotProduct_fin, Matrix.transpose_transpose,
      dotProduct_comm]
  have hVA : x ⬝ᵥ ((V₂ * A) *ᵥ x) = (V₂ *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_symm_fin hV₂, dotProduct_comm]
  have hCC : x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← transpose_mulVec_dotProduct_fin, Matrix.transpose_transpose]
  have hBB : x ⬝ᵥ ((V₂ * B * Bᵀ * V₂) *ᵥ x) =
      (Bᵀ *ᵥ (V₂ *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ (V₂ *ᵥ x)) := by
    have h1 : (V₂ * B * Bᵀ * V₂) *ᵥ x = V₂ *ᵥ (B *ᵥ (Bᵀ *ᵥ (V₂ *ᵥ x))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, dotProduct_mulVec_symm_fin hV₂, dotProduct_comm, ← transpose_mulVec_dotProduct_fin]
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_add, dotProduct_smul, hAtV, hVA, hCC, hBB,
    smul_eq_mul]
  ring

/-- Quadratic-form bridge between `futureHJBOp` on `ControlAffineSystem.linear A B C` and
`futureAREResidual`: for symmetric `W₂`, `futureHJBOp` of `(1 / 2) * (x ⬝ᵥ (W₂ *ᵥ x))` equals
`(1 / 2) * (x ⬝ᵥ (futureAREResidual A B C η W₂ *ᵥ x))`. -/
theorem futureHJBOp_half_quadForm_eq {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (η : ℝ)
    {W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₂ : W₂.IsSymm) (x : Fin n → ℝ) :
    futureHJBOp (ControlAffineSystem.linear A B C) η
        (fun z : Fin n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (W₂ *ᵥ z))) x =
      (1 / 2 : ℝ) * (x ⬝ᵥ (futureAREResidual A B C η W₂ *ᵥ x)) := by
  rw [futureHJBOp_def, coordGrad_half_quadForm hW₂, ControlAffineSystem.linear_drift,
    ControlAffineSystem.linear_inputMap, ControlAffineSystem.linear_outputMap,
    futureAREResidual_def]
  have hAtW : x ⬝ᵥ ((Aᵀ * W₂) *ᵥ x) = (W₂ *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← transpose_mulVec_dotProduct_fin, Matrix.transpose_transpose,
      dotProduct_comm]
  have hWA : x ⬝ᵥ ((W₂ * A) *ᵥ x) = (W₂ *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_symm_fin hW₂, dotProduct_comm]
  have hCC : x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← transpose_mulVec_dotProduct_fin, Matrix.transpose_transpose]
  have hBB : x ⬝ᵥ ((W₂ * B * Bᵀ * W₂) *ᵥ x) =
      (Bᵀ *ᵥ (W₂ *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ (W₂ *ᵥ x)) := by
    have h1 : (W₂ * B * Bᵀ * W₂) *ᵥ x = W₂ *ᵥ (B *ᵥ (Bᵀ *ᵥ (W₂ *ᵥ x))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, dotProduct_mulVec_symm_fin hW₂, dotProduct_comm, ← transpose_mulVec_dotProduct_fin]
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_add, dotProduct_smul, hAtW, hWA, hCC, hBB,
    smul_eq_mul]
  ring

/-! ### 2. Uniqueness and Existence of Stabilizing $\mathcal{H}_\infty$ ARE Solutions -/

/-- If `L` and `R` are both Hurwitz stable, then `L.charpoly` and `(-R).charpoly` are coprime
over `ℝ` (as all complex roots of `L` have `re < 0` whereas all complex roots of `-R` have
`re > 0`). -/
theorem isCoprime_charpoly_of_isHurwitzStable_neg {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {L : Matrix m m ℝ} {R : Matrix n n ℝ}
    (hL : L.IsHurwitzStable) (hR : R.IsHurwitzStable) :
    IsCoprime L.charpoly (-R).charpoly := by
  rw [Matrix.isCoprime_charpoly_real_iff_disjoint_spectrum_complex, Set.disjoint_left]
  intro μ hμL hμR
  have hrootL : Polynomial.aeval μ L.charpoly = 0 := by
    have hmem := Matrix.mem_spectrum_complex_iff_isRoot_charpoly.mp hμL
    have hmap : Complex.ofReal = (algebraMap ℝ ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def] at hmem
    exact hmem
  have hre_neg : μ.re < 0 := (Matrix.isHurwitzStable_iff.mp hL) μ hrootL
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.mem_spectrum_complex_iff_exists_mulVec_eq_smul.mp hμR
  have hμR_neg : -μ ∈ spectrum ℂ (R.map Complex.ofReal) := by
    refine Matrix.mem_spectrum_complex_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, ?_⟩
    have hmap : ((-R).map Complex.ofReal) = -(R.map Complex.ofReal) := by
      ext i j; simp
    rw [hmap, Matrix.neg_mulVec] at hv_eq
    rw [neg_smul]
    exact neg_eq_iff_eq_neg.mp hv_eq
  have hrootR : Polynomial.aeval (-μ) R.charpoly = 0 := by
    have hmem := Matrix.mem_spectrum_complex_iff_isRoot_charpoly.mp hμR_neg
    have hmap : Complex.ofReal = (algebraMap ℝ ℂ) := rfl
    rw [hmap, Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def] at hmem
    exact hmem
  have hre_neg2 : (-μ).re < 0 := (Matrix.isHurwitzStable_iff.mp hR) (-μ) hrootR
  rw [Complex.neg_re] at hre_neg2
  linarith

private lemma eq_of_sylvester_hurwitz_neg_right {n : ℕ} (L R X : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.IsHurwitzStable) (hR : R.IsHurwitzStable) (hsylv : L * X - X * (-R) = 0) :
    X = 0 := by
  have hcop : IsCoprime L.charpoly (-R).charpoly :=
    isCoprime_charpoly_of_isHurwitzStable_neg hL hR
  exact (Matrix.bijective_sylvesterMap_of_isCoprime_charpoly L (-R) hcop).injective (by
    rw [Matrix.sylvesterMap_apply, Matrix.sylvesterMap_apply, Matrix.mul_zero, Matrix.zero_mul,
      sub_self]
    exact hsylv)

/-- **Unconditional uniqueness of stabilizing past $\mathcal{H}_\infty$ ARE solutions** for all
`η : ℝ`: if `V₁` and `V₂` both satisfy `IsStabilizingPastARE A B C η`, then `V₁ = V₂`. -/
theorem IsStabilizingPastARE.eq {n m pOut : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin pOut) (Fin n) ℝ} {η : ℝ}
    {V₁ V₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsStabilizingPastARE A B C η V₁) (h₂ : IsStabilizingPastARE A B C η V₂) :
    V₁ = V₂ := by
  obtain ⟨⟨hV₁_symm, -, hres₁⟩, hHurw₁⟩ := h₁
  obtain ⟨⟨_, -, hres₂⟩, hHurw₂⟩ := h₂
  have hM₁_tr : (-(A + B * Bᵀ * V₁))ᵀ = -(Aᵀ + V₁ * (B * Bᵀ)) := by
    rw [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hV₁_symm.eq]
  have hsylv :
      (-(A + B * Bᵀ * V₁))ᵀ * (V₁ - V₂) - (V₁ - V₂) * (-(-(A + B * Bᵀ * V₂))) = 0 := by
    rw [hM₁_tr, neg_neg]
    have hr₁ : Aᵀ * V₁ + V₁ * A - η • (Cᵀ * C) + V₁ * (B * Bᵀ) * V₁ = 0 := by
      simpa only [pastAREResidual_def, Matrix.mul_assoc] using hres₁
    have hr₂ : Aᵀ * V₂ + V₂ * A - η • (Cᵀ * C) + V₂ * (B * Bᵀ) * V₂ = 0 := by
      simpa only [pastAREResidual_def, Matrix.mul_assoc] using hres₂
    have hcalc : (-(Aᵀ + V₁ * (B * Bᵀ))) * (V₁ - V₂) - (V₁ - V₂) * (A + B * Bᵀ * V₂) =
        (Aᵀ * V₂ + V₂ * A - η • (Cᵀ * C) + V₂ * (B * Bᵀ) * V₂) -
          (Aᵀ * V₁ + V₁ * A - η • (Cᵀ * C) + V₁ * (B * Bᵀ) * V₁) := by
      rw [Matrix.neg_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_add, Matrix.mul_add]
      simp only [Matrix.mul_assoc]
      abel_nf
    rw [hcalc, hr₁, hr₂, sub_self]
  exact sub_eq_zero.mp (eq_of_sylvester_hurwitz_neg_right (-(A + B * Bᵀ * V₁))ᵀ
    (-(A + B * Bᵀ * V₂)) (V₁ - V₂) hHurw₁.transpose hHurw₂ hsylv)

/-- **Unconditional uniqueness of stabilizing future $\mathcal{H}_\infty$ ARE solutions** for all
`η : ℝ`: if `W₁` and `W₂` both satisfy `IsStabilizingFutureARE A B C η`, then `W₁ = W₂`. -/
theorem IsStabilizingFutureARE.eq {n m pOut : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {C : Matrix (Fin pOut) (Fin n) ℝ} {η : ℝ}
    {W₁ W₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsStabilizingFutureARE A B C η W₁) (h₂ : IsStabilizingFutureARE A B C η W₂) :
    W₁ = W₂ := by
  obtain ⟨⟨hW₁_symm, -, hres₁⟩, hHurw₁⟩ := h₁
  obtain ⟨⟨_, -, hres₂⟩, hHurw₂⟩ := h₂
  have hM₁_tr : (A - η • (B * Bᵀ * W₁))ᵀ = Aᵀ - η • (W₁ * (B * Bᵀ)) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hW₁_symm.eq]
  have hsylv : (A - η • (B * Bᵀ * W₁))ᵀ * (W₁ - W₂) - (W₁ - W₂) * (-(A - η • (B * Bᵀ * W₂))) =
      0 := by
    rw [hM₁_tr]
    have hr₁ : Aᵀ * W₁ + W₁ * A + Cᵀ * C - η • (W₁ * (B * Bᵀ) * W₁) = 0 := by
      simpa only [futureAREResidual_def, Matrix.mul_assoc] using hres₁
    have hr₂ : Aᵀ * W₂ + W₂ * A + Cᵀ * C - η • (W₂ * (B * Bᵀ) * W₂) = 0 := by
      simpa only [futureAREResidual_def, Matrix.mul_assoc] using hres₂
    have hcalc : (Aᵀ - η • (W₁ * (B * Bᵀ))) * (W₁ - W₂) -
          (W₁ - W₂) * (-(A - η • (B * Bᵀ * W₂))) =
        (Aᵀ * W₁ + W₁ * A + Cᵀ * C - η • (W₁ * (B * Bᵀ) * W₁)) -
          (Aᵀ * W₂ + W₂ * A + Cᵀ * C - η • (W₂ * (B * Bᵀ) * W₂)) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_sub, smul_sub,
        Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
      abel_nf
    rw [hcalc, hr₁, hr₂, sub_self]
  exact sub_eq_zero.mp (eq_of_sylvester_hurwitz_neg_right (A - η • (B * Bᵀ * W₁))ᵀ
    (A - η • (B * Bᵀ * W₂)) (W₁ - W₂) hHurw₁.transpose hHurw₂ hsylv)

private lemma posDef_smul_one {k : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
  have hd : (c • (1 : Matrix (Fin k) (Fin k) ℝ)) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hd]
  exact Matrix.PosDef.diagonal fun _ ↦ hc

private lemma inv_smul_one_fin {k : ℕ} {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have hmul : (c • (1 : Matrix (Fin k) (Fin k) ℝ)) * (c⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ)) = 1 :=
    by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      Matrix.mul_one]
  exact Matrix.inv_eq_right_inv hmul

private lemma isHurwitzStable_conj {n : ℕ} {M P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsUnit P.det) (hM : M.IsHurwitzStable) :
    (P * M * P⁻¹).IsHurwitzStable := by
  have hchar : (P * M * P⁻¹).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm (P * M) P⁻¹, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
  rw [Matrix.isHurwitzStable_iff, hchar]
  exact Matrix.isHurwitzStable_iff.mp hM

/-- **Existence, uniqueness, and strict positive definiteness of the stabilizing future
$\mathcal{H}_\infty$ ARE solution for `1 < γ`**: when `(A, B)` is controllable and `(A, C)` is
observable, there exists a unique stabilizing solution `W₂`, and `W₂` is strictly positive definite.
-/
theorem existsUnique_isStabilizingFutureARE_of_one_lt {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin pOut) (Fin n) ℝ} {γ : ℝ}
    (hctrl : A.IsControllable B) (hobs : A.IsObservable C) (hγ : 1 < γ) :
    (∃! W₂ : Matrix (Fin n) (Fin n) ℝ, IsStabilizingFutureARE A B C (etaOfGamma γ) W₂) ∧
      ∀ W₂ : Matrix (Fin n) (Fin n) ℝ,
        IsStabilizingFutureARE A B C (etaOfGamma γ) W₂ → W₂.PosDef := by
  set η := etaOfGamma γ
  have hη : 0 < η := (etaOfGamma_pos_iff (zero_lt_one.trans hγ)).mpr hγ
  let R : Matrix (Fin m) (Fin m) ℝ := η⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hR_pos : R.PosDef := posDef_smul_one (inv_pos.mpr hη)
  have hR_inv : R⁻¹ = η • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    dsimp [R]
    rw [inv_smul_one_fin (inv_ne_zero hη.ne'), inv_inv]
  obtain ⟨⟨Wstar, ⟨hW_pos, hW_care⟩, _⟩, hall_stab⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_of_isObservable (C := C) hR_pos
      hctrl.isContinuousStabilizable hobs
  have hW_stab := hall_stab Wstar hW_pos hW_care
  have hres : futureAREResidual A B C η Wstar = 0 := by
    have hcr := hW_care.2
    rw [Matrix.careResidual_def, hR_inv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.smul_mul] at hcr
    rw [futureAREResidual_def]
    calc Aᵀ * Wstar + Wstar * A + Cᵀ * C - η • (Wstar * B * Bᵀ * Wstar)
        = Aᵀ * Wstar + Wstar * A - η • (Wstar * B * Bᵀ * Wstar) + Cᵀ * C := by abel
      _ = 0 := hcr
  have hcl : A - η • (B * Bᵀ * Wstar) = Matrix.careClosedLoop A B R Wstar := by
    rw [Matrix.careClosedLoop_def, Matrix.careGain_def, hR_inv, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_assoc]
  have hW_fut : IsStabilizingFutureARE A B C η Wstar :=
    ⟨⟨hW_pos.isHermitian.isSymm, hW_pos.posSemidef, hres⟩, hcl ▸ hW_stab.2⟩
  refine ⟨⟨Wstar, hW_fut, fun W hW ↦ hW.eq hW_fut⟩, fun W hW ↦ ?_⟩
  rwa [hW.eq hW_fut]

/-- **Existence, uniqueness, and strict positive definiteness of the stabilizing past
$\mathcal{H}_\infty$ ARE solution for `1 < γ`**: when `(A, B)` is controllable and `(A, C)` is
observable, there exists a unique stabilizing solution `V₂` to the past $\mathcal{H}_\infty$ ARE
(with `-(A + B * Bᵀ * V₂)` Hurwitz stable), and `V₂` is strictly positive definite. -/
theorem existsUnique_isStabilizingPastARE_of_one_lt {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin pOut) (Fin n) ℝ} {γ : ℝ}
    (hctrl : A.IsControllable B) (hobs : A.IsObservable C) (hγ : 1 < γ) :
    (∃! V₂ : Matrix (Fin n) (Fin n) ℝ, IsStabilizingPastARE A B C (etaOfGamma γ) V₂) ∧
      ∀ V₂ : Matrix (Fin n) (Fin n) ℝ,
        IsStabilizingPastARE A B C (etaOfGamma γ) V₂ → V₂.PosDef := by
  set η := etaOfGamma γ
  have hη : 0 < η := (etaOfGamma_pos_iff (zero_lt_one.trans hγ)).mpr hγ
  let R : Matrix (Fin pOut) (Fin pOut) ℝ := η⁻¹ • (1 : Matrix (Fin pOut) (Fin pOut) ℝ)
  have hR_pos : R.PosDef := posDef_smul_one (inv_pos.mpr hη)
  have hR_inv : R⁻¹ = η • (1 : Matrix (Fin pOut) (Fin pOut) ℝ) := by
    dsimp [R]
    rw [inv_smul_one_fin (inv_ne_zero hη.ne'), inv_inv]
  have hstab_dual : Matrix.IsContinuousStabilizable Aᵀ Cᵀ :=
    (Matrix.isObservable_iff_isControllable_transpose_field.mp hobs).isContinuousStabilizable
  have hobs_dual : Aᵀ.IsObservable Bᵀ :=
    Matrix.isControllable_iff_isObservable_transpose_field.mp hctrl
  obtain ⟨⟨P₂, ⟨hP₂_pos, hP₂_care⟩, _⟩, hall_stab⟩ :=
    Matrix.existsUnique_posDef_isContinuousARE_of_isObservable (C := Bᵀ) hR_pos
      hstab_dual hobs_dual
  have hP₂_stab := hall_stab P₂ hP₂_pos hP₂_care
  have hP₂_det : IsUnit P₂.det := (Matrix.isUnit_iff_isUnit_det P₂).mp hP₂_pos.isUnit
  let V₂ : Matrix (Fin n) (Fin n) ℝ := P₂⁻¹
  have hV₂_pos : V₂.PosDef := hP₂_pos.inv
  have hV₂_symm : V₂.IsSymm := hV₂_pos.isHermitian.isSymm
  have hVP : V₂ * P₂ = 1 := Matrix.nonsing_inv_mul P₂ hP₂_det
  have hPV : P₂ * V₂ = 1 := Matrix.mul_nonsing_inv P₂ hP₂_det
  have hP₂_eq : A * P₂ + P₂ * Aᵀ - η • (P₂ * Cᵀ * C * P₂) + B * Bᵀ = 0 := by
    have hcr := hP₂_care.2
    rw [Matrix.careResidual_def, Matrix.transpose_transpose, Matrix.transpose_transpose,
      hR_inv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul] at hcr
    have hBB : Bᵀᵀ * Bᵀ = B * Bᵀ := by rw [Matrix.transpose_transpose]
    rw [hBB] at hcr
    simpa only [Matrix.mul_assoc] using hcr
  have hres : pastAREResidual A B C η V₂ = 0 := by
    have hcongr : V₂ * (A * P₂ + P₂ * Aᵀ - η • (P₂ * Cᵀ * C * P₂) + B * Bᵀ) * V₂ = 0 := by
      rw [hP₂_eq, Matrix.mul_zero, Matrix.zero_mul]
    have ht1 : V₂ * (A * P₂) * V₂ = V₂ * A := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hPV, Matrix.mul_one]
    have ht2 : V₂ * (P₂ * Aᵀ) * V₂ = Aᵀ * V₂ := by
      rw [← Matrix.mul_assoc V₂ P₂, hVP, Matrix.one_mul]
    have ht3 : V₂ * (η • (P₂ * Cᵀ * C * P₂)) * V₂ = η • (Cᵀ * C) := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      have hmid : V₂ * (P₂ * Cᵀ * C * P₂) * V₂ = (V₂ * P₂) * (Cᵀ * C) * (P₂ * V₂) := by
        simp only [Matrix.mul_assoc]
      rw [hmid, hVP, hPV, Matrix.one_mul, Matrix.mul_one]
    have ht4 : V₂ * (B * Bᵀ) * V₂ = V₂ * B * Bᵀ * V₂ := by
      simp only [Matrix.mul_assoc]
    have hexp : V₂ * (A * P₂ + P₂ * Aᵀ - η • (P₂ * Cᵀ * C * P₂) + B * Bᵀ) * V₂ =
        Aᵀ * V₂ + V₂ * A - η • (Cᵀ * C) + V₂ * B * Bᵀ * V₂ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
        Matrix.add_mul, ht1, ht2, ht3, ht4]
      abel
    rw [pastAREResidual_def, ← hexp, hcongr]
  have hcl_conj : P₂ * Matrix.careClosedLoop Aᵀ Cᵀ R P₂ * P₂⁻¹ = -(A + B * Bᵀ * V₂) := by
    have hcl_eq : Matrix.careClosedLoop Aᵀ Cᵀ R P₂ = Aᵀ - η • (Cᵀ * C * P₂) := by
      rw [Matrix.careClosedLoop_def, Matrix.careGain_def, hR_inv, Matrix.smul_mul,
        Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hmid : P₂ * (Aᵀ - η • (Cᵀ * C * P₂)) = -(A * P₂ + B * Bᵀ) := by
      rw [Matrix.mul_sub, Matrix.mul_smul]
      have hsub : A * P₂ + P₂ * Aᵀ - η • (P₂ * Cᵀ * C * P₂) + B * Bᵀ =
          (P₂ * Aᵀ - η • (P₂ * Cᵀ * C * P₂)) + (A * P₂ + B * Bᵀ) := by
        simp only [Matrix.mul_assoc]; abel
      rw [hsub] at hP₂_eq
      simpa only [Matrix.mul_assoc] using eq_neg_of_add_eq_zero_left hP₂_eq
    rw [hcl_eq, hmid, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc, hPV, Matrix.mul_one]
  have hV₂_hurw : (-(A + B * Bᵀ * V₂)).IsHurwitzStable := by
    rw [← hcl_conj]
    exact isHurwitzStable_conj hP₂_det hP₂_stab.2
  have hV₂_past : IsStabilizingPastARE A B C η V₂ :=
    ⟨⟨hV₂_symm, hV₂_pos.posSemidef, hres⟩, hV₂_hurw⟩
  refine ⟨⟨V₂, hV₂_past, fun V hV ↦ hV.eq hV₂_past⟩, fun V hV ↦ ?_⟩
  rwa [hV.eq hV₂_past]

/-- **Open-loop (`η = 0`, `γ = 1`) past ARE existence, uniqueness, and positive definiteness**:
for Hurwitz-stable `A`, controllable `(A, B)`, and observable `(A, C)`, there exists a unique
stabilizing solution `V₂` to `pastAREResidual A B C 0 V₂ = 0`, namely the inverse of the infinite
controllability Gramian of `(A, B)`, and `V₂.PosDef`. -/
theorem existsUnique_isStabilizingPastARE_zero {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin pOut) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hctrl : A.IsControllable B) :
    (∃! V₂ : Matrix (Fin n) (Fin n) ℝ, IsStabilizingPastARE A B C 0 V₂) ∧
      ∀ V₂ : Matrix (Fin n) (Fin n) ℝ,
        IsStabilizingPastARE A B C 0 V₂ → V₂.PosDef := by
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.infiniteControllabilityGramian A B
  have hG_pos : G.PosDef := hA.posDef_infiniteControllabilityGramian hctrl
  have hG_det : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_pos.isUnit
  have hG_eq : A * G + G * Aᵀ = -(B * Bᵀ) :=
    hA.mul_infiniteControllabilityGramian_add_mul_transpose B
  let V₂ : Matrix (Fin n) (Fin n) ℝ := G⁻¹
  have hV₂_pos : V₂.PosDef := hG_pos.inv
  have hV₂_symm : V₂.IsSymm := hV₂_pos.isHermitian.isSymm
  have hVG : V₂ * G = 1 := Matrix.nonsing_inv_mul G hG_det
  have hGV : G * V₂ = 1 := Matrix.mul_nonsing_inv G hG_det
  have hres : pastAREResidual A B C 0 V₂ = 0 := by
    have hcongr : V₂ * (A * G + G * Aᵀ + B * Bᵀ) * V₂ = 0 := by
      have hsum : A * G + G * Aᵀ + B * Bᵀ = 0 := by rw [hG_eq, neg_add_cancel]
      rw [hsum, Matrix.mul_zero, Matrix.zero_mul]
    have ht1 : V₂ * (A * G) * V₂ = V₂ * A := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hGV, Matrix.mul_one]
    have ht2 : V₂ * (G * Aᵀ) * V₂ = Aᵀ * V₂ := by
      rw [← Matrix.mul_assoc V₂ G, hVG, Matrix.one_mul]
    have ht3 : V₂ * (B * Bᵀ) * V₂ = V₂ * B * Bᵀ * V₂ := by
      simp only [Matrix.mul_assoc]
    rw [pastAREResidual_def, zero_smul, sub_zero]
    have hexp : V₂ * (A * G + G * Aᵀ + B * Bᵀ) * V₂ =
        Aᵀ * V₂ + V₂ * A + V₂ * B * Bᵀ * V₂ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, ht1, ht2, ht3]
      abel
    rw [← hexp, hcongr]
  have hcl_conj : G * Aᵀ * G⁻¹ = -(A + B * Bᵀ * V₂) := by
    have hmid : G * Aᵀ = -(A * G + B * Bᵀ) := by
      have hsum : G * Aᵀ + (A * G + B * Bᵀ) = 0 := by
        calc G * Aᵀ + (A * G + B * Bᵀ) = (A * G + G * Aᵀ) + B * Bᵀ := by abel
          _ = 0 := by rw [hG_eq, neg_add_cancel]
      exact eq_neg_of_add_eq_zero_left hsum
    rw [hmid, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc, hGV, Matrix.mul_one]
  have hV₂_hurw : (-(A + B * Bᵀ * V₂)).IsHurwitzStable := by
    rw [← hcl_conj]
    exact isHurwitzStable_conj hG_det hA.transpose
  have hV₂_past : IsStabilizingPastARE A B C 0 V₂ :=
    ⟨⟨hV₂_symm, hV₂_pos.posSemidef, hres⟩, hV₂_hurw⟩
  refine ⟨⟨V₂, hV₂_past, fun V hV ↦ hV.eq hV₂_past⟩, fun V hV ↦ ?_⟩
  rwa [hV.eq hV₂_past]

/-- **Open-loop (`η = 0`, `γ = 1`) future ARE existence, uniqueness, and positive definiteness**:
for Hurwitz-stable `A` and observable `(A, C)`, there exists a unique stabilizing solution `W₂` to
`futureAREResidual A B C 0 W₂ = 0`, namely the infinite observability Gramian of `(A, C)`, and
`W₂.PosDef`. -/
theorem existsUnique_isStabilizingFutureARE_zero {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (B : Matrix (Fin n) (Fin m) ℝ)
    {C : Matrix (Fin pOut) (Fin n) ℝ}
    (hA : A.IsHurwitzStable) (hobs : A.IsObservable C) :
    (∃! W₂ : Matrix (Fin n) (Fin n) ℝ, IsStabilizingFutureARE A B C 0 W₂) ∧
      ∀ W₂ : Matrix (Fin n) (Fin n) ℝ,
        IsStabilizingFutureARE A B C 0 W₂ → W₂.PosDef := by
  let W₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.infiniteControllabilityGramian Aᵀ Cᵀ
  have hctrl_dual : Aᵀ.IsControllable Cᵀ :=
    Matrix.isObservable_iff_isControllable_transpose_field.mp hobs
  have hW₂_pos : W₂.PosDef := hA.transpose.posDef_infiniteControllabilityGramian hctrl_dual
  have hW₂_symm : W₂.IsSymm := hW₂_pos.isHermitian.isSymm
  have hlyap : Aᵀ * W₂ + W₂ * A = -(Cᵀ * C) := by
    simpa only [Matrix.transpose_transpose] using
      hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose Cᵀ
  have hres : futureAREResidual A B C 0 W₂ = 0 := by
    rw [futureAREResidual_def, zero_smul, sub_zero, hlyap, neg_add_cancel]
  have hW₂_fut : IsStabilizingFutureARE A B C 0 W₂ :=
    ⟨⟨hW₂_symm, hW₂_pos.posSemidef, hres⟩, by simpa only [zero_smul, sub_zero] using hA⟩
  refine ⟨⟨W₂, hW₂_fut, fun W hW ↦ hW.eq hW₂_fut⟩, fun W hW ↦ ?_⟩
  rwa [hW.eq hW₂_fut]

/-! ### 3. Critical $\mathcal{H}_\infty$ Gain `gammaZero` and Hurwitz-to-Accretive Similarity -/

/-- Closed-loop frequency-response transfer matrix
`[C; K] * ((i * ω) • I - (A + B * K))⁻¹ * B : Matrix (Fin pOut ⊕ Fin m) (Fin m) ℂ` for the
regulated plant `ẋ = A x + B (u + w)`, `z = [C x; u]` under stabilizing state feedback `u = K x`
at real frequency `ω : ℝ`. -/
noncomputable def closedLoopFreqResponse {n m pOut : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (ω : ℝ) :
    Matrix (Fin pOut ⊕ Fin m) (Fin m) ℂ :=
  Matrix.fromRows (C.map Complex.ofReal) (K.map Complex.ofReal) *
    (((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) -
      ((A + B * K).map Complex.ofReal))⁻¹ *
    (B.map Complex.ofReal)

/-- Definitional expansion of `closedLoopFreqResponse`. -/
theorem closedLoopFreqResponse_def {n m pOut : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (ω : ℝ) :
    closedLoopFreqResponse A B C K ω =
      Matrix.fromRows (C.map Complex.ofReal) (K.map Complex.ofReal) *
        (((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ)) -
          ((A + B * K).map Complex.ofReal))⁻¹ *
        (B.map Complex.ofReal) := rfl

open scoped Matrix.Norms.L2Operator in
/-- Set of positive thresholds `γ̃ > 0` for which there exists a stabilizing state-feedback
controller `u = K x` (meaning `(A + B * K).IsHurwitzStable`) whose closed-loop $\mathcal{H}_\infty$
norm is strictly below `γ̃`. -/
def hInftyAdmissibleGainSet {n m pOut : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) : Set ℝ :=
  {γTilde : ℝ | 0 < γTilde ∧ ∃ K : Matrix (Fin m) (Fin n) ℝ,
    (A + B * K).IsHurwitzStable ∧
      RobustControl.hInftyNorm (closedLoopFreqResponse A B C K) < γTilde}

/-- Critical $\mathcal{H}_\infty$ gain `γ₀` (Theorems 1 & 2): the infimum of all `γ̃ > 0` for
which a stabilizing controller exists achieving closed-loop $\mathcal{H}_\infty$ norm strictly below
`γ̃` (evaluated on stabilizable pairs `(A, B)`, where `hInftyAdmissibleGainSet A B C` is nonempty).
-/
noncomputable def gammaZero {n m pOut : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) : ℝ :=
  sInf (hInftyAdmissibleGainSet A B C)

/-- Definitional expansion of `gammaZero`. -/
theorem gammaZero_def {n m pOut : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) :
    gammaZero A B C = sInf (hInftyAdmissibleGainSet A B C) := rfl

private lemma isUnit_I_mul_one_sub_of_isHurwitzStable {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHurwitzStable) (ω : ℝ) :
    IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - M.map Complex.ofReal) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have hchar : Polynomial.aeval (Complex.I * (ω : ℂ)) M.charpoly = 0 := by
    have hmap : Complex.ofReal = (algebraMap ℝ ℂ) := rfl
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, ← hmap,
      Matrix.eval_charpoly]
    simpa only [Matrix.scalar_apply, smul_eq_mul, mul_one, Matrix.smul_one_eq_diagonal] using hdet
  have hre : (Complex.I * (ω : ℂ)).re < 0 := (Matrix.isHurwitzStable_iff.mp hM) _ hchar
  simp at hre

open scoped Matrix.Norms.L2Operator in
private lemma continuous_closedLoopFreqResponse_of_isHurwitzStable {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin pOut) (Fin n) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    (hK : (A + B * K).IsHurwitzStable) :
    Continuous (closedLoopFreqResponse A B C K) := by
  let R : ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun ω ↦ (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - (A + B * K).map Complex.ofReal
  have hR_cont : Continuous R :=
    ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).sub continuous_const
  have hR_unit : ∀ ω : ℝ, IsUnit (R ω) := isUnit_I_mul_one_sub_of_isHurwitzStable hK
  have hR_det : ∀ ω : ℝ, (R ω).det ≠ 0 := fun ω ↦
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hR_unit ω))
  have hinv_cont : Continuous (fun ω ↦ (R ω)⁻¹) := by
    have h1 : ∀ ω : ℝ, (R ω)⁻¹ = (R ω).det⁻¹ • (R ω).adjugate := fun ω ↦
      Matrix.inv_eq_left_inv (by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hR_det ω), one_smul])
    simp_rw [h1]
    have hdet_cont : Continuous (fun ω ↦ (R ω).det) :=
      Continuous.matrix_det hR_cont
    have hadj_cont : Continuous (fun ω ↦ (R ω).adjugate) :=
      continuous_matrix fun i j ↦ by
        simp only [Matrix.adjugate_apply]
        refine Continuous.matrix_det (continuous_matrix fun a b ↦ ?_)
        by_cases ha : a = j
        · subst ha
          simpa using continuous_const
        · have hent : Continuous (fun ω ↦ R ω a b) :=
            (continuous_apply_apply a b).comp hR_cont
          simpa [Matrix.updateRow_apply, ha] using hent
    exact (hdet_cont.inv₀ hR_det).smul hadj_cont
  exact (continuous_const.matrix_mul hinv_cont).matrix_mul continuous_const

open scoped Matrix.Norms.L2Operator in
/-- When `(A + B * K).IsHurwitzStable`, the frequency-response operator norm
`ω ↦ ‖closedLoopFreqResponse A B C K ω‖` is uniformly bounded above over `ω : ℝ`. -/
theorem closedLoopFreqResponse_bddAbove {n m pOut : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) {K : Matrix (Fin m) (Fin n) ℝ}
    (hK : (A + B * K).IsHurwitzStable) :
    BddAbove (Set.range fun ω : ℝ ↦ ‖closedLoopFreqResponse A B C K ω‖) := by
  let M : Matrix (Fin n) (Fin n) ℝ := A + B * K
  let Mℂ : Matrix (Fin n) (Fin n) ℂ := M.map Complex.ofReal
  let CKℂ : Matrix (Fin pOut ⊕ Fin m) (Fin n) ℂ :=
    Matrix.fromRows (C.map Complex.ofReal) (K.map Complex.ofReal)
  let R₀ : ℝ := 2 * ‖Mℂ‖ + 1
  have hR₀ : 0 < R₀ := by positivity
  have hcont : Continuous (fun ω : ℝ ↦ ‖closedLoopFreqResponse A B C K ω‖) :=
    (continuous_closedLoopFreqResponse_of_isHurwitzStable hK).norm
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).bddAbove_image hcont.continuousOn
  refine ⟨max B₁ (‖CKℂ‖ * 2 * ‖B.map Complex.ofReal‖), ?_⟩
  rintro _ ⟨ω, rfl⟩
  by_cases hmem : ω ∈ Set.Icc (-R₀) R₀
  · exact (hB₁ ⟨ω, hmem, rfl⟩).trans (le_max_left _ _)
  · have hge : R₀ ≤ |ω| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h1_le : 1 ≤ |ω| := by
      have hnn : 0 ≤ ‖Mℂ‖ := norm_nonneg Mℂ
      dsimp [R₀] at hge
      linarith
    have hω : ω ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hge
      linarith
    have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    have hnormIω : ‖Complex.I * (ω : ℂ)‖ = |ω| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    let z : ℂ := Complex.I * (ω : ℂ)
    let Q : Matrix (Fin n) (Fin n) ℂ := z⁻¹ • Mℂ
    have hQ : ‖Q‖ ≤ 1 / 2 := by
      dsimp [Q]
      rw [norm_smul, norm_inv, hnormIω]
      have h1 : ‖Mℂ‖ ≤ (1 / 2 : ℝ) * |ω| := by linarith
      rw [inv_mul_eq_div, div_le_iff₀ (abs_pos.mpr hω)]
      linarith
    have h1Q_norm : ∀ x : EuclideanSpace ℂ (Fin n),
        (1 / 2 : ℝ) * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q) x‖ := by
      intro x
      have htri := norm_sub_norm_le x (Matrix.toEuclideanCLM (𝕜 := ℂ) Q x)
      have hQx : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
        calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q x‖
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖Q‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
          _ ≤ (1 / 2 : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right hQ (norm_nonneg _)
      have hsub_eq : x - Matrix.toEuclideanCLM (𝕜 := ℂ) Q x =
          Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q) x := by
        simp [map_sub]
      rw [hsub_eq] at htri
      linarith
    let S : Matrix (Fin n) (Fin n) ℂ := z • (1 : Matrix (Fin n) (Fin n) ℂ) - Mℂ
    have hS_unit : IsUnit S := isUnit_I_mul_one_sub_of_isHurwitzStable hK ω
    have h1Q_eq : S = z • (1 - Q) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hIω, one_smul]
    have h1Q_unit : IsUnit (1 - Q) := by
      rw [h1Q_eq] at hS_unit
      have hz_inv : z⁻¹ • (z • (1 - Q)) = 1 - Q := by
        rw [smul_smul, inv_mul_cancel₀ hIω, one_smul]
      rw [← hz_inv]
      refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_
      rw [Matrix.det_smul]
      exact IsUnit.mul (IsUnit.pow _ (inv_ne_zero hIω).isUnit)
        ((Matrix.isUnit_iff_isUnit_det _).mp hS_unit)
    have hinv_norm : ‖S⁻¹‖ ≤ 2 := by
      have hSinv_eq : S⁻¹ = z⁻¹ • (1 - Q)⁻¹ := by
        have hmul : S * (z⁻¹ • (1 - Q)⁻¹) = 1 := by
          rw [h1Q_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hIω, one_smul]
          exact Matrix.mul_nonsing_inv (1 - Q) ((Matrix.isUnit_iff_isUnit_det _).mp h1Q_unit)
        exact Matrix.inv_eq_right_inv hmul
      have h1Q_inv_norm : ‖(1 - Q)⁻¹‖ ≤ 2 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
        have hx := h1Q_norm (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q)⁻¹ x)
        have hmul_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - Q)⁻¹ x) = x :=
          Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
            (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h1Q_unit)) x
        rw [hmul_eq] at hx
        linarith
      rw [hSinv_eq, norm_smul, norm_inv, hnormIω]
      have hinv_le : |ω|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
      calc |ω|⁻¹ * ‖(1 - Q)⁻¹‖
          ≤ 1 * 2 := mul_le_mul hinv_le h1Q_inv_norm (norm_nonneg _) zero_le_one
        _ = 2 := one_mul 2
    have hresp : ‖closedLoopFreqResponse A B C K ω‖ ≤
        ‖CKℂ‖ * 2 * ‖B.map Complex.ofReal‖ := by
      rw [closedLoopFreqResponse_def]
      calc ‖CKℂ * S⁻¹ * (B.map Complex.ofReal)‖
          ≤ ‖CKℂ * S⁻¹‖ * ‖B.map Complex.ofReal‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖CKℂ‖ * ‖S⁻¹‖) * ‖B.map Complex.ofReal‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ‖CKℂ‖ * 2 * ‖B.map Complex.ofReal‖ := by
            gcongr
    exact hresp.trans (le_max_right _ _)

open scoped Matrix.Norms.L2Operator in
/-- The admissible $\mathcal{H}_\infty$ gain set `hInftyAdmissibleGainSet A B C` is nonempty if and
only if `(A, B)` is continuously stabilizable. -/
theorem hInftyAdmissibleGainSet_nonempty_iff {n m pOut : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin pOut) (Fin n) ℝ) :
    (hInftyAdmissibleGainSet A B C).Nonempty ↔ Matrix.IsContinuousStabilizable A B := by
  constructor
  · rintro ⟨_, _, K, hK, _⟩
    exact Matrix.isContinuousStabilizable_iff.mpr ⟨K, hK⟩
  · intro hstab
    obtain ⟨K, hK⟩ := Matrix.isContinuousStabilizable_iff.mp hstab
    obtain ⟨M, hM⟩ := closedLoopFreqResponse_bddAbove A B C hK
    have hnorm_le : RobustControl.hInftyNorm (closedLoopFreqResponse A B C K) ≤ max M 0 := by
      rw [RobustControl.hInftyNorm_def]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨ω, rfl⟩
      exact (hM ⟨ω, rfl⟩).trans (le_max_left _ _)
    exact ⟨max M 0 + 1, by positivity, K, hK, by linarith⟩

/-- When `(A, B)` is continuously stabilizable, `gammaZero A B C` is a non-vacuous infimum and
satisfies `0 ≤ gammaZero A B C`. -/
theorem gammaZero_nonneg {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (C : Matrix (Fin pOut) (Fin n) ℝ) (hstab : Matrix.IsContinuousStabilizable A B) :
    0 ≤ gammaZero A B C :=
  le_csInf ((hInftyAdmissibleGainSet_nonempty_iff A B C).mpr hstab) fun _ hx ↦ hx.1.le

open scoped Matrix.Norms.L2Operator in
/-- When `(A, B)` is continuously stabilizable, for every `γ > gammaZero A B C` there exists a
stabilizing state-feedback controller `K` with
`RobustControl.hInftyNorm (closedLoopFreqResponse A B C K) < γ`. -/
theorem exists_stabilizing_hInftyNorm_lt_of_gammaZero_lt {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin pOut) (Fin n) ℝ}
    (hstab : Matrix.IsContinuousStabilizable A B) {γ : ℝ} (hγ : gammaZero A B C < γ) :
    ∃ K : Matrix (Fin m) (Fin n) ℝ,
      (A + B * K).IsHurwitzStable ∧
        RobustControl.hInftyNorm (closedLoopFreqResponse A B C K) < γ := by
  have hne := (hInftyAdmissibleGainSet_nonempty_iff A B C).mpr hstab
  obtain ⟨_, hmem, hlt⟩ := exists_lt_of_csInf_lt hne hγ
  exact ⟨hmem.2.choose, hmem.2.choose_spec.1, hmem.2.choose_spec.2.trans hlt⟩

private lemma re_star_dotProduct_self {k : ℕ} (z : Fin k → ℂ) :
    (star z ⬝ᵥ z).re = ∑ i : Fin k, ‖z i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma map_ofReal_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  change (M * N).map (algebraMap ℝ ℂ) = _
  rw [Matrix.map_mul]
  rfl

private lemma re_inner_skew_smul_hermitian {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsSymm) (ω : ℝ) (x : Fin n → ℂ) :
    (((Complex.I * (ω : ℂ)) • x) ⬝ᵥ star (P.map Complex.ofReal *ᵥ x) +
      (P.map Complex.ofReal *ᵥ x) ⬝ᵥ star ((Complex.I * (ω : ℂ)) • x)).re = 0 := by
  have hherm : (P.map Complex.ofReal).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, hP.apply j i]
  have him0 : (star x ⬝ᵥ (P.map Complex.ofReal *ᵥ x)).im = 0 := by
    simpa using hherm.im_star_dotProduct_mulVec_self x
  let q : ℂ := star x ⬝ᵥ (P.map Complex.ofReal *ᵥ x)
  have h1 : (P.map Complex.ofReal *ᵥ x) ⬝ᵥ star x = q := dotProduct_comm _ _
  have h2 : x ⬝ᵥ star (P.map Complex.ofReal *ᵥ x) = star q := by
    rw [← Matrix.star_dotProduct_star, star_star, dotProduct_comm]
  have hst : star (Complex.I * (ω : ℂ)) = -(Complex.I * (ω : ℂ)) := by simp
  have hcalc : ((Complex.I * (ω : ℂ)) • x) ⬝ᵥ star (P.map Complex.ofReal *ᵥ x) +
      (P.map Complex.ofReal *ᵥ x) ⬝ᵥ star ((Complex.I * (ω : ℂ)) • x) =
      (Complex.I * (ω : ℂ)) * (star q - q) := by
    rw [smul_dotProduct, star_smul, dotProduct_smul, hst, h1, h2, smul_eq_mul, smul_eq_mul]
    ring
  rw [hcalc]
  have him_diff : star q - q = 0 := by
    apply Complex.ext
    · simp
    · simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im]
      linarith [him0]
  rw [him_diff, mul_zero, Complex.zero_re]

private lemma re_star_dotProduct_ofReal_map_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (v : Fin n → ℂ) :
    0 ≤ (star v ⬝ᵥ (W.map Complex.ofReal *ᵥ v)).re := by
  let u₁ : Fin n → ℝ := fun i ↦ (v i).re
  let u₂ : Fin n → ℝ := fun i ↦ (v i).im
  have hu₁ : 0 ≤ u₁ ⬝ᵥ (W *ᵥ u₁) := hW.dotProduct_mulVec_nonneg u₁
  have hu₂ : 0 ≤ u₂ ⬝ᵥ (W *ᵥ u₂) := hW.dotProduct_mulVec_nonneg u₂
  have hre : (star v ⬝ᵥ (W.map Complex.ofReal *ᵥ v)).re =
      u₁ ⬝ᵥ (W *ᵥ u₁) + u₂ ⬝ᵥ (W *ᵥ u₂) := by
    change (∑ i : Fin n, star (v i) * ∑ j : Fin n, (W i j : ℂ) * v j).re =
      (∑ i : Fin n, u₁ i * ∑ j : Fin n, W i j * u₁ j) +
        (∑ i : Fin n, u₂ i * ∑ j : Fin n, W i j * u₂ j)
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, u₁, u₂]
    ring
  rw [hre]
  exact add_nonneg hu₁ hu₂

private lemma symm_quad_bw_eq {n m : ℕ} {B : Matrix (Fin n) (Fin m) ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    W * B * Bᵀ * W = (Bᵀ * W)ᵀ * (Bᵀ * W) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, hW.eq, Matrix.mul_assoc, Matrix.mul_assoc]

private lemma star_ofReal_map_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℂ) :
    star (M.map Complex.ofReal *ᵥ v) = M.map Complex.ofReal *ᵥ star v := by
  ext i
  simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    Complex.star_def, Complex.conj_ofReal]

private lemma map_ofReal_transpose {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    Mᵀ.map Complex.ofReal = (M.map Complex.ofReal)ᵀ := rfl

private lemma ofReal_vec_adj_eq {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℂ) (y : Fin m → ℂ) :
    (B.map Complex.ofReal *ᵥ y) ⬝ᵥ star (W.map Complex.ofReal *ᵥ a) =
      y ⬝ᵥ star ((Bᵀ * W).map Complex.ofReal *ᵥ a) := by
  rw [star_ofReal_map_mulVec, star_ofReal_map_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← map_ofReal_transpose, ← map_ofReal_mul,
    dotProduct_comm, ← Matrix.mulVec_transpose, ← map_ofReal_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]

private lemma ofReal_vec_adj2_eq {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℂ) (y : Fin m → ℂ) :
    (W.map Complex.ofReal *ᵥ a) ⬝ᵥ star (B.map Complex.ofReal *ᵥ y) =
      ((Bᵀ * W).map Complex.ofReal *ᵥ a) ⬝ᵥ star y := by
  rw [star_ofReal_map_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← map_ofReal_transpose, ← map_ofReal_mul,
    ← Matrix.dotProduct_mulVec, dotProduct_comm]

private lemma ofReal_lyap_inner_eq {n : ℕ} (A W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsSymm)
    (a : Fin n → ℂ) :
    (A.map Complex.ofReal *ᵥ a) ⬝ᵥ star (W.map Complex.ofReal *ᵥ a) +
      (W.map Complex.ofReal *ᵥ a) ⬝ᵥ star (A.map Complex.ofReal *ᵥ a) =
      star a ⬝ᵥ ((Aᵀ * W + W * A).map Complex.ofReal *ᵥ a) := by
  have h1 : (A.map Complex.ofReal *ᵥ a) ⬝ᵥ star (W.map Complex.ofReal *ᵥ a) =
      star a ⬝ᵥ ((W * A).map Complex.ofReal *ᵥ a) := by
    rw [star_ofReal_map_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← map_ofReal_transpose, hW.eq,
      ← map_ofReal_mul, ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have h2 : (W.map Complex.ofReal *ᵥ a) ⬝ᵥ star (A.map Complex.ofReal *ᵥ a) =
      star a ⬝ᵥ ((Aᵀ * W).map Complex.ofReal *ᵥ a) := by
    rw [star_ofReal_map_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← map_ofReal_transpose, ← map_ofReal_mul,
      ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have hadd : (Aᵀ * W + W * A).map Complex.ofReal =
      (Aᵀ * W).map Complex.ofReal + (W * A).map Complex.ofReal := by
    ext i j; simp
  rw [h1, h2, hadd, Matrix.add_mulVec, dotProduct_add, add_comm]

private lemma isHurwitzStable_sub_mul_of_isStabilizingFutureARE {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin pOut) (Fin n) ℝ} {γ : ℝ} (hγ : 0 < γ)
    {W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₂ : IsStabilizingFutureARE A B C (etaOfGamma γ) W₂) :
    (A - B * Bᵀ * W₂).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro μ v hv_ne hv_eig
  set η : ℝ := etaOfGamma γ
  let Kcl : Matrix (Fin n) (Fin n) ℝ := A - B * Bᵀ * W₂
  let Keta : Matrix (Fin n) (Fin n) ℝ := A - η • (B * Bᵀ * W₂)
  by_cases hBv : (Bᵀ * W₂).map (algebraMap ℝ ℂ) *ᵥ v = 0
  · have hmap : Keta.map (algebraMap ℝ ℂ) - Kcl.map (algebraMap ℝ ℂ) =
        ((1 - η : ℝ) : ℂ) • (B.map (algebraMap ℝ ℂ) * (Bᵀ * W₂).map (algebraMap ℝ ℂ)) := by
      ext i j
      simp only [Keta, Kcl, Matrix.sub_apply, Matrix.map_apply, Complex.coe_algebraMap,
        Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
      have hmul : (B.map Complex.ofReal * (Bᵀ * W₂).map Complex.ofReal) i j =
          ((B * Bᵀ * W₂) i j : ℂ) := by
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))
          (t := (Finset.univ : Finset (Fin n)))
      change (A i j : ℂ) - (η : ℂ) * ((B * Bᵀ * W₂) i j : ℂ) -
          ((A i j : ℂ) - ((B * Bᵀ * W₂) i j : ℂ)) =
        ((1 : ℂ) - (η : ℂ)) * (B.map Complex.ofReal * (Bᵀ * W₂).map Complex.ofReal) i j
      rw [hmul]; ring
    have hdiff : (Keta.map (algebraMap ℝ ℂ) - Kcl.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
      rw [hmap, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero, smul_zero]
    rw [Matrix.sub_mulVec, sub_eq_zero] at hdiff
    exact (Matrix.isHurwitzStable_iff_forall_eigenvector Keta).mp hW₂.2 μ v hv_ne
      (hdiff.trans hv_eig)
  · have hW₂_symm : W₂.IsSymm := hW₂.1.1
    have hlyap : Kclᵀ * W₂ + W₂ * Kcl = -(Cᵀ * C) - (1 + γ⁻¹ ^ 2) • (W₂ * B * Bᵀ * W₂) := by
      have hare : Aᵀ * W₂ + W₂ * A = -(Cᵀ * C) + η • (W₂ * B * Bᵀ * W₂) := by
        have h0 := hW₂.1.2.2; rw [futureAREResidual_def] at h0
        calc Aᵀ * W₂ + W₂ * A = (Aᵀ * W₂ + W₂ * A + Cᵀ * C - η • (W₂ * B * Bᵀ * W₂)) -
              Cᵀ * C + η • (W₂ * B * Bᵀ * W₂) := by abel
          _ = _ := by rw [h0]; abel
      have hL : Kclᵀ * W₂ = Aᵀ * W₂ - W₂ * B * Bᵀ * W₂ := by
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hW₂_symm.eq, Matrix.sub_mul]
        simp only [Matrix.mul_assoc]
      have hR : W₂ * Kcl = W₂ * A - W₂ * B * Bᵀ * W₂ := by
        rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      rw [hL, hR, show (Aᵀ * W₂ - W₂ * B * Bᵀ * W₂) + (W₂ * A - W₂ * B * Bᵀ * W₂) =
        (Aᵀ * W₂ + W₂ * A) - (2 : ℝ) • (W₂ * B * Bᵀ * W₂) by rw [two_smul]; abel, hare]
      ext i j; simp [η, etaOfGamma_def]; ring
    have hid_re : (star v ⬝ᵥ ((Kclᵀ * W₂ + W₂ * Kcl).map Complex.ofReal *ᵥ v)).re =
        (2 * μ.re) * (star v ⬝ᵥ (W₂.map Complex.ofReal *ᵥ v)).re := by
      have hKcl_c : Kcl.map Complex.ofReal *ᵥ v = μ • v := hv_eig
      have hm : (Kclᵀ * W₂ + W₂ * Kcl).map Complex.ofReal =
          (Kcl.map Complex.ofReal)ᴴ * W₂.map Complex.ofReal +
            W₂.map Complex.ofReal * Kcl.map Complex.ofReal := by
        ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hvm : star v ᵥ* (Kcl.map Complex.ofReal)ᴴ = star (μ • v) := by
        rw [← Matrix.star_mulVec (Kcl.map Complex.ofReal) v, hKcl_c]
      have h1 : star v ⬝ᵥ (((Kcl.map Complex.ofReal)ᴴ * W₂.map Complex.ofReal) *ᵥ v) =
          star μ * (star v ⬝ᵥ (W₂.map Complex.ofReal *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvm, star_smul, smul_dotProduct,
          smul_eq_mul]
      have h2 : star v ⬝ᵥ ((W₂.map Complex.ofReal * Kcl.map Complex.ofReal) *ᵥ v) =
          μ * (star v ⬝ᵥ (W₂.map Complex.ofReal *ᵥ v)) := by
        rw [← Matrix.mulVec_mulVec]
        change star v ⬝ᵥ (W₂.map Complex.ofReal *ᵥ (Kcl.map Complex.ofReal *ᵥ v)) = _
        rw [hKcl_c, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      rw [hm, Matrix.add_mulVec, dotProduct_add, h1, h2, ← add_mul,
        show star μ + μ = ((2 * μ.re : ℝ) : ℂ) by apply Complex.ext <;> simp [two_mul]]
      simp
    have hmap_bw : (W₂ * B * Bᵀ * W₂).map Complex.ofReal =
        ((Bᵀ * W₂).map Complex.ofReal)ᴴ * (Bᵀ * W₂).map Complex.ofReal := by
      rw [symm_quad_bw_eq hW₂_symm, map_ofReal_mul]
      congr 1
      ext i j
      simp [Matrix.conjTranspose_apply, Matrix.mul_apply, hW₂_symm.apply, mul_comm]
    have hmap_cc : (Cᵀ * C).map Complex.ofReal =
        (C.map Complex.ofReal)ᴴ * C.map Complex.ofReal := by
      rw [map_ofReal_mul]
      congr 1
      ext i j; simp [Matrix.conjTranspose_apply]
    have hconj_dot : ∀ {p : ℕ} (M : Matrix (Fin p) (Fin n) ℂ),
        star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := fun M ↦ by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have hlyap_c : (Kclᵀ * W₂ + W₂ * Kcl).map Complex.ofReal =
        -((Cᵀ * C).map Complex.ofReal) -
          ((1 + γ⁻¹ ^ 2 : ℝ) : ℂ) • (W₂ * B * Bᵀ * W₂).map Complex.ofReal := by
      rw [hlyap]; ext i j; simp [Matrix.smul_apply]
    have hquad_rhs : (star v ⬝ᵥ ((Kclᵀ * W₂ + W₂ * Kcl).map Complex.ofReal *ᵥ v)).re =
        -(star (C.map Complex.ofReal *ᵥ v) ⬝ᵥ (C.map Complex.ofReal *ᵥ v)).re -
          (1 + γ⁻¹ ^ 2) * (star ((Bᵀ * W₂).map Complex.ofReal *ᵥ v) ⬝ᵥ
            ((Bᵀ * W₂).map Complex.ofReal *ᵥ v)).re := by
      rw [hlyap_c, Matrix.sub_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_neg, dotProduct_smul, hmap_cc, hmap_bw, hconj_dot, hconj_dot, smul_eq_mul]
      simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hC_nn : 0 ≤ (star (C.map Complex.ofReal *ᵥ v) ⬝ᵥ (C.map Complex.ofReal *ᵥ v)).re := by
      rw [re_star_dotProduct_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB_pos : 0 < (star ((Bᵀ * W₂).map Complex.ofReal *ᵥ v) ⬝ᵥ
        ((Bᵀ * W₂).map Complex.ofReal *ᵥ v)).re := by
      rw [re_star_dotProduct_self]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hBv
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
    have hW_nn : 0 ≤ (star v ⬝ᵥ (W₂.map Complex.ofReal *ᵥ v)).re :=
      re_star_dotProduct_ofReal_map_nonneg hW₂.1.2.1 v
    have hpos_coef : 0 < 1 + γ⁻¹ ^ 2 := by positivity
    have hneg_val : (2 * μ.re) * (star v ⬝ᵥ (W₂.map Complex.ofReal *ᵥ v)).re < 0 := by
      rw [← hid_re, hquad_rhs]; nlinarith
    have hW_pos : 0 < (star v ⬝ᵥ (W₂.map Complex.ofReal *ᵥ v)).re := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) hW_nn, mul_zero] at hneg_val
      exact lt_irrefl 0 hneg_val
    nlinarith

open scoped Matrix.Norms.L2Operator in
/-- **Frequency-domain bounded-real completion of squares**: if `0 < γ` and
`W₂` solves `IsStabilizingFutureARE A B C (etaOfGamma γ) W₂`, then the state feedback
`K := -Bᵀ * W₂` stabilizes `(A, B)` and satisfies
`RobustControl.hInftyNorm (closedLoopFreqResponse A B C (-Bᵀ * W₂)) ≤ γ`, hence
`gammaZero A B C ≤ γ`. -/
theorem gammaZero_le_of_isStabilizingFutureARE {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin pOut) (Fin n) ℝ} {γ : ℝ} (hγ : 0 < γ)
    {W₂ : Matrix (Fin n) (Fin n) ℝ} (hW₂ : IsStabilizingFutureARE A B C (etaOfGamma γ) W₂) :
    (A + B * (-Bᵀ * W₂)).IsHurwitzStable ∧
      RobustControl.hInftyNorm (closedLoopFreqResponse A B C (-Bᵀ * W₂)) ≤ γ ∧
      gammaZero A B C ≤ γ := by
  let K : Matrix (Fin m) (Fin n) ℝ := -Bᵀ * W₂
  have hAK_eq : A + B * K = A - B * Bᵀ * W₂ := by
    dsimp [K]; rw [Matrix.neg_mul, Matrix.mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
  have hK_hurw : (A + B * K).IsHurwitzStable :=
    hAK_eq ▸ isHurwitzStable_sub_mul_of_isStabilizingFutureARE hγ hW₂
  have hbd := closedLoopFreqResponse_bddAbove A B C hK_hurw
  have hω_le : ∀ ω : ℝ, ‖closedLoopFreqResponse A B C K ω‖ ≤ γ := fun ω ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hγ.le fun w ↦ ?_
    let S : Matrix (Fin n) (Fin n) ℂ :=
      (Complex.I * (ω : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) - (A + B * K).map Complex.ofReal
    have hS_det :=
      (Matrix.isUnit_iff_isUnit_det S).mp (isUnit_I_mul_one_sub_of_isHurwitzStable hK_hurw ω)
    set xVec : Fin n → ℂ := (S⁻¹ * B.map Complex.ofReal) *ᵥ w.ofLp
    have hx_eq : S *ᵥ xVec = B.map Complex.ofReal *ᵥ w.ofLp := by
      dsimp [xVec]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hS_det, Matrix.one_mul]
    have hAx_eq : (Complex.I * (ω : ℂ)) • xVec =
        (A + B * K).map Complex.ofReal *ᵥ xVec + B.map Complex.ofReal *ᵥ w.ofLp := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hx_eq
      rw [add_comm]; exact eq_add_of_sub_eq hx_eq
    have hresp : (Matrix.toEuclideanLin (closedLoopFreqResponse A B C K ω) w) =
        WithLp.toLp 2 (Matrix.fromRows (C.map Complex.ofReal) (K.map Complex.ofReal) *ᵥ xVec) := by
      rw [Matrix.toLpLin_apply, closedLoopFreqResponse_def, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hsum_sq : ∀ {k : ℕ} (z : Fin k → ℂ), ‖WithLp.toLp 2 z‖ ^ 2 = (star z ⬝ᵥ z).re :=
      fun z ↦ by rw [EuclideanSpace.norm_sq_eq, re_star_dotProduct_self]
    have hresp_sq : ‖Matrix.toEuclideanLin (closedLoopFreqResponse A B C K ω) w‖ ^ 2 =
        (star (C.map Complex.ofReal *ᵥ xVec) ⬝ᵥ (C.map Complex.ofReal *ᵥ xVec)).re +
          (star (K.map Complex.ofReal *ᵥ xVec) ⬝ᵥ (K.map Complex.ofReal *ᵥ xVec)).re := by
      rw [hresp, EuclideanSpace.norm_sq_eq, re_star_dotProduct_self, re_star_dotProduct_self,
        Fintype.sum_sum_type]
      simp [Matrix.fromRows_mulVec]
    let Wℂ := W₂.map Complex.ofReal
    let Aℂ := A.map Complex.ofReal
    let Bℂ := B.map Complex.ofReal
    let Cℂ := C.map Complex.ofReal
    let Kℂ := K.map Complex.ofReal
    let z : Fin m → ℂ := (Bᵀ * W₂).map Complex.ofReal *ᵥ xVec
    have hK_mul : Kℂ *ᵥ xVec = -z := by
      have hK_eq : Kℂ = -((Bᵀ * W₂).map Complex.ofReal) := by
        ext i j; simp [Kℂ, K, Matrix.mul_apply]
      rw [hK_eq, Matrix.neg_mulVec]
    have hIω_eq : (Complex.I * (ω : ℂ)) • xVec = Aℂ *ᵥ xVec - Bℂ *ᵥ z + Bℂ *ᵥ w.ofLp := by
      have hAK_c : (A + B * K).map Complex.ofReal = Aℂ + Bℂ * Kℂ := by
        ext i j; simp [Aℂ, Bℂ, Kℂ, Matrix.mul_apply]
      rw [hAx_eq, hAK_c, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hK_mul, Matrix.mulVec_neg,
        sub_eq_add_neg]
    have hA_term : (Aℂ *ᵥ xVec) ⬝ᵥ star (Wℂ *ᵥ xVec) + (Wℂ *ᵥ xVec) ⬝ᵥ star (Aℂ *ᵥ xVec) =
        star xVec ⬝ᵥ ((Aᵀ * W₂ + W₂ * A).map Complex.ofReal *ᵥ xVec) :=
      ofReal_lyap_inner_eq A W₂ hW₂.1.1 xVec
    have hB_adj : ∀ y : Fin m → ℂ, (Bℂ *ᵥ y) ⬝ᵥ star (Wℂ *ᵥ xVec) = y ⬝ᵥ star z := fun y ↦
      ofReal_vec_adj_eq B W₂ xVec y
    have hB_adj2 : ∀ y : Fin m → ℂ, (Wℂ *ᵥ xVec) ⬝ᵥ star (Bℂ *ᵥ y) = z ⬝ᵥ star y := fun y ↦
      ofReal_vec_adj2_eq B W₂ xVec y
    have hare_r : Aᵀ * W₂ + W₂ * A = -(Cᵀ * C) + etaOfGamma γ • (W₂ * B * Bᵀ * W₂) := by
      have h0 := hW₂.1.2.2; rw [futureAREResidual_def] at h0
      calc Aᵀ * W₂ + W₂ * A = (Aᵀ * W₂ + W₂ * A + Cᵀ * C - etaOfGamma γ • (W₂ * B * Bᵀ * W₂)) -
            Cᵀ * C + etaOfGamma γ • (W₂ * B * Bᵀ * W₂) := by abel
        _ = _ := by rw [h0]; abel
    have hC_quad : star xVec ⬝ᵥ ((Cᵀ * C).map Complex.ofReal *ᵥ xVec) =
        star (Cℂ *ᵥ xVec) ⬝ᵥ (Cℂ *ᵥ xVec) := by
      have hm : (Cᵀ * C).map Complex.ofReal = Cℂᴴ * Cℂ := by
        rw [map_ofReal_mul]; congr 1; ext i j; simp [Cℂ, Matrix.conjTranspose_apply]
      rw [hm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have hWB_quad : star xVec ⬝ᵥ ((W₂ * B * Bᵀ * W₂).map Complex.ofReal *ᵥ xVec) =
        star z ⬝ᵥ z := by
      have hm : (W₂ * B * Bᵀ * W₂).map Complex.ofReal =
          ((Bᵀ * W₂).map Complex.ofReal)ᴴ * ((Bᵀ * W₂).map Complex.ofReal) := by
        rw [symm_quad_bw_eq hW₂.1.1, map_ofReal_mul]
        congr 1; ext i j
        simp [Matrix.conjTranspose_apply, Matrix.mul_apply, hW₂.1.1.apply, mul_comm]
      rw [hm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    have hexp_re : (0 : ℝ) =
        -(star (Cℂ *ᵥ xVec) ⬝ᵥ (Cℂ *ᵥ xVec)).re - (1 + γ⁻¹ ^ 2) * (star z ⬝ᵥ z).re +
          (w.ofLp ⬝ᵥ star z + z ⬝ᵥ star w.ofLp).re := by
      have hare_c : (Aᵀ * W₂ + W₂ * A).map Complex.ofReal =
          -(Cᵀ * C).map Complex.ofReal +
            ((1 - γ⁻¹ ^ 2 : ℝ) : ℂ) • (W₂ * B * Bᵀ * W₂).map Complex.ofReal := by
        rw [hare_r, etaOfGamma_def]; ext i j; simp [Matrix.smul_apply]
      have hA_val : (Aℂ *ᵥ xVec) ⬝ᵥ star (Wℂ *ᵥ xVec) + (Wℂ *ᵥ xVec) ⬝ᵥ star (Aℂ *ᵥ xVec) =
          -(star (Cℂ *ᵥ xVec) ⬝ᵥ (Cℂ *ᵥ xVec)) + ((1 - γ⁻¹ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ z) := by
        rw [hA_term, hare_c, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec,
          dotProduct_add, dotProduct_neg, dotProduct_smul, hC_quad, hWB_quad, smul_eq_mul]
      have hexp : ((Complex.I * (ω : ℂ)) • xVec) ⬝ᵥ star (Wℂ *ᵥ xVec) +
          (Wℂ *ᵥ xVec) ⬝ᵥ star ((Complex.I * (ω : ℂ)) • xVec) =
          -(star (Cℂ *ᵥ xVec) ⬝ᵥ (Cℂ *ᵥ xVec)) -
            (((1 + γ⁻¹ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ z)) +
            (w.ofLp ⬝ᵥ star z + z ⬝ᵥ star w.ofLp) := by
        rw [hIω_eq, add_dotProduct, sub_dotProduct, star_add, star_sub, dotProduct_add,
          dotProduct_sub, hB_adj z, hB_adj2 z, hB_adj w.ofLp, hB_adj2 w.ofLp]
        have hzz : z ⬝ᵥ star z = star z ⬝ᵥ z := dotProduct_comm _ _
        have hrearr :
            ((Aℂ *ᵥ xVec) ⬝ᵥ star (Wℂ *ᵥ xVec) - z ⬝ᵥ star z + w.ofLp ⬝ᵥ star z) +
              ((Wℂ *ᵥ xVec) ⬝ᵥ star (Aℂ *ᵥ xVec) - z ⬝ᵥ star z + z ⬝ᵥ star w.ofLp) =
            ((Aℂ *ᵥ xVec) ⬝ᵥ star (Wℂ *ᵥ xVec) + (Wℂ *ᵥ xVec) ⬝ᵥ star (Aℂ *ᵥ xVec)) -
              2 * (star z ⬝ᵥ z) + (w.ofLp ⬝ᵥ star z + z ⬝ᵥ star w.ofLp) := by
          rw [hzz]; ring
        rw [hrearr, hA_val]
        push_cast
        ring
      have hr := congr_arg Complex.re hexp
      rw [re_inner_skew_smul_hermitian hW₂.1.1 ω xVec] at hr
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
      rw [Complex.add_re]
      linarith
    have hrem : (star ((γ : ℂ) • w.ofLp - (γ⁻¹ : ℂ) • z) ⬝ᵥ
        ((γ : ℂ) • w.ofLp - (γ⁻¹ : ℂ) • z)).re =
        γ ^ 2 * (star w.ofLp ⬝ᵥ w.ofLp).re - (w.ofLp ⬝ᵥ star z + z ⬝ᵥ star w.ofLp).re +
          γ⁻¹ ^ 2 * (star z ⬝ᵥ z).re := by
      have hinv_c : (γ⁻¹ : ℂ) = ((γ⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      have hst1 : star (γ : ℂ) = (γ : ℂ) := Complex.conj_ofReal _
      have hst2 : star ((γ⁻¹ : ℝ) : ℂ) = ((γ⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
      have hgg : (γ : ℂ) * ((γ⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hγ.ne', Complex.ofReal_one]
      have hwz_re : (star w.ofLp ⬝ᵥ z).re = (w.ofLp ⬝ᵥ star z).re := by
        have hc : star (w.ofLp ⬝ᵥ star z) = star w.ofLp ⬝ᵥ z := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
        rw [← hc]
        exact (Complex.conj_re (w.ofLp ⬝ᵥ star z)).symm
      have hzw_re : (star z ⬝ᵥ w.ofLp).re = (z ⬝ᵥ star w.ofLp).re := by
        have hc : star (z ⬝ᵥ star w.ofLp) = star z ⬝ᵥ w.ofLp := by
          simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
        rw [← hc]
        exact (Complex.conj_re (z ⬝ᵥ star w.ofLp)).symm
      have hc_id :
          star ((γ : ℂ) • w.ofLp - ((γ⁻¹ : ℝ) : ℂ) • z) ⬝ᵥ
              ((γ : ℂ) • w.ofLp - ((γ⁻¹ : ℝ) : ℂ) • z) =
            ((γ ^ 2 : ℝ) : ℂ) * (star w.ofLp ⬝ᵥ w.ofLp) -
              (star w.ofLp ⬝ᵥ z + star z ⬝ᵥ w.ofLp) +
              ((γ⁻¹ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ z) := by
        rw [star_sub, star_smul, star_smul, hst1, hst2, sub_dotProduct, dotProduct_sub,
          dotProduct_sub]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have h1 : (γ : ℂ) * ((γ : ℂ) * (star w.ofLp ⬝ᵥ w.ofLp)) =
            ((γ ^ 2 : ℝ) : ℂ) * (star w.ofLp ⬝ᵥ w.ofLp) := by
          push_cast; ring
        have h2 : ((γ⁻¹ : ℝ) : ℂ) * ((γ : ℂ) * (star w.ofLp ⬝ᵥ z)) = star w.ofLp ⬝ᵥ z := by
          rw [← mul_assoc, mul_comm ((γ⁻¹ : ℝ) : ℂ), hgg, one_mul]
        have h3 : (γ : ℂ) * (((γ⁻¹ : ℝ) : ℂ) * (star z ⬝ᵥ w.ofLp)) = star z ⬝ᵥ w.ofLp := by
          rw [← mul_assoc, hgg, one_mul]
        have h4 : ((γ⁻¹ : ℝ) : ℂ) * (((γ⁻¹ : ℝ) : ℂ) * (star z ⬝ᵥ z)) =
            ((γ⁻¹ ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ z) := by
          push_cast; ring
        rw [h1, h2, h3, h4]
        ring
      rw [hinv_c, hc_id]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hwz_re, hzw_re]
    have hK_norm : (star (Kℂ *ᵥ xVec) ⬝ᵥ (Kℂ *ᵥ xVec)).re = (star z ⬝ᵥ z).re := by
      rw [hK_mul, star_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    have hrem_nn : 0 ≤ (star ((γ : ℂ) • w.ofLp - (γ⁻¹ : ℂ) • z) ⬝ᵥ
        ((γ : ℂ) • w.ofLp - (γ⁻¹ : ℂ) • z)).re := by
      rw [re_star_dotProduct_self]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsq_le :
        ‖Matrix.toEuclideanLin (closedLoopFreqResponse A B C K ω) w‖ ^ 2 ≤ (γ * ‖w‖) ^ 2 := by
      rw [hresp_sq, hK_norm]
      have hw_sq : (star w.ofLp ⬝ᵥ w.ofLp).re = ‖w‖ ^ 2 := by
        simpa using (hsum_sq w.ofLp).symm
      rw [hw_sq] at hrem
      linarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hnorm_le := (RobustControl.hInftyNorm_le_iff hbd hγ.le).mpr hω_le
  refine ⟨hK_hurw, hnorm_le, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
  have hmem : γ + ε / 2 ∈ hInftyAdmissibleGainSet A B C :=
    ⟨by positivity, K, hK_hurw, hnorm_le.trans_lt (by linarith)⟩
  have hbdd : BddBelow (hInftyAdmissibleGainSet A B C) := ⟨0, fun _ hx ↦ hx.1.le⟩
  exact (csInf_le hbdd hmem).trans_lt (by linarith)

/-- When `(A, B)` is controllable and `(A, C)` is observable, `gammaZero A B C ≤ 1`. -/
theorem gammaZero_le_one_of_isControllable_of_isObservable {n m pOut : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {C : Matrix (Fin pOut) (Fin n) ℝ}
    (hctrl : A.IsControllable B) (hobs : A.IsObservable C) : gammaZero A B C ≤ 1 := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨⟨W₂, hW₂, _⟩, _⟩ :=
    existsUnique_isStabilizingFutureARE_of_one_lt hctrl hobs (by linarith : (1 : ℝ) < 1 + ε / 2)
  linarith [(gammaZero_le_of_isStabilizingFutureARE (by linarith) hW₂).2.2]

/-- **Hurwitz-to-strictly-accretive similarity conjugation**: for every Hurwitz-stable real matrix
`M : Matrix (Fin n) (Fin n) ℝ`, there exists an invertible real matrix
`T : Matrix.GeneralLinearGroup (Fin n) ℝ` such that `-(T * M * T⁻¹)` is strictly accretive
(so its symmetric part `-(T * M * T⁻¹ + (T * M * T⁻¹)ᵀ)` is positive definite). -/
theorem exists_gl_conj_isStrictlyAccretive_of_isHurwitzStable {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHurwitzStable) :
    ∃ T : Matrix.GeneralLinearGroup (Fin n) ℝ,
      (-((T : Matrix (Fin n) (Fin n) ℝ) * M *
        ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ))).IsStrictlyAccretive := by
  let P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.infiniteControllabilityGramian M (1 : Matrix (Fin n) (Fin n) ℝ)
  have hctrl : M.IsControllable (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [Matrix.isControllable_iff_isObservable_transpose_field,
      Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    simpa only [Matrix.transpose_one, pow_zero, Matrix.mul_one, Matrix.one_mulVec] using hx 0
  have hP_pos : P.PosDef := hM.posDef_infiniteControllabilityGramian hctrl
  have hP_lyap : M * P + P * Mᵀ = -1 := by
    simpa only [Matrix.transpose_one, Matrix.mul_one] using
      hM.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix (Fin n) (Fin n) ℝ)
  obtain ⟨C, hCCt⟩ := hP_pos.exists_generalLinearGroup_mul_transpose_eq
  let T : Matrix.GeneralLinearGroup (Fin n) ℝ := C⁻¹
  refine ⟨T, ?_⟩
  rw [Matrix.isStrictlyAccretive_iff_posDef_add_conjTranspose]
  have hT_inv : (T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) = C := by simp [T]
  have hCC : (C : Matrix (Fin n) (Fin n) ℝ) * (C : Matrix (Fin n) (Fin n) ℝ)ᵀ = P := hCCt
  have hT_mul_C : (T : Matrix (Fin n) (Fin n) ℝ) * (C : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    change (C⁻¹ * C : Matrix.GeneralLinearGroup (Fin n) ℝ).val = 1
    simp
  have hCt_mul_Tt : (C : Matrix (Fin n) (Fin n) ℝ)ᵀ * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hT_mul_C, Matrix.transpose_one]
  have hsymm_eq :
      (-((T : Matrix (Fin n) (Fin n) ℝ) * M * (C : Matrix (Fin n) (Fin n) ℝ))) +
        (-((T : Matrix (Fin n) (Fin n) ℝ) * M * (C : Matrix (Fin n) (Fin n) ℝ)))ᴴ =
        (T : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ) *
          (T : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_mul]
    have h1 : (T : Matrix (Fin n) (Fin n) ℝ) * M * (C : Matrix (Fin n) (Fin n) ℝ) =
        (T : Matrix (Fin n) (Fin n) ℝ) * (M * P) * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      calc (T : Matrix (Fin n) (Fin n) ℝ) * M * (C : Matrix (Fin n) (Fin n) ℝ)
          = (T : Matrix (Fin n) (Fin n) ℝ) * M *
              ((C : Matrix (Fin n) (Fin n) ℝ) *
                ((C : Matrix (Fin n) (Fin n) ℝ)ᵀ * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
            rw [hCt_mul_Tt, Matrix.mul_one]
        _ = (T : Matrix (Fin n) (Fin n) ℝ) * (M * P) * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [← hCC]
            simp only [Matrix.mul_assoc]
    have h2 : (C : Matrix (Fin n) (Fin n) ℝ)ᵀ * Mᵀ * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ =
        (T : Matrix (Fin n) (Fin n) ℝ) * (P * Mᵀ) * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      calc (C : Matrix (Fin n) (Fin n) ℝ)ᵀ * Mᵀ * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ
          = ((T : Matrix (Fin n) (Fin n) ℝ) * (C : Matrix (Fin n) (Fin n) ℝ)) *
              ((C : Matrix (Fin n) (Fin n) ℝ)ᵀ * Mᵀ * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            rw [hT_mul_C, Matrix.one_mul]
        _ = (T : Matrix (Fin n) (Fin n) ℝ) * (P * Mᵀ) * (T : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [← hCC]
            simp only [Matrix.mul_assoc]
    rw [h1, ← Matrix.mul_assoc ((C : Matrix (Fin n) (Fin n) ℝ)ᵀ) Mᵀ _, h2, ← neg_add,
      ← Matrix.add_mul, ← Matrix.mul_add, hP_lyap, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  change (-((T : Matrix (Fin n) (Fin n) ℝ) * M *
    ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) +
    (-((T : Matrix (Fin n) (Fin n) ℝ) * M *
      ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)))ᴴ).PosDef
  rw [hT_inv, hsymm_eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_assoc]
  · have hTt_ne : (T : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x ≠ 0 := by
      intro h0
      have h1 : x = (C : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ ((T : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x) :=
        by rw [Matrix.mulVec_mulVec, hCt_mul_Tt, Matrix.one_mulVec]
      rw [h0, Matrix.mulVec_zero] at h1
      exact hx h1
    have hdot : star x ⬝ᵥ (((T : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ) *
        (T : Matrix (Fin n) (Fin n) ℝ)ᵀ) *ᵥ x) =
        ((T : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x) ⬝ᵥ
          ((T : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ x) := by
      rw [Matrix.mul_one, ← Matrix.mulVec_mulVec, star_trivial, ← transpose_mulVec_dotProduct_fin]
    rw [hdot]
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      (by
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hTt_ne
        exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)

/-! ### 4. Concrete `Fin 2` Linear $\mathcal{H}_\infty$ Witness -/

/-- Explicit controllable, observable, Hurwitz planar linear witness `(A, B, C)` with
`A = [[-1, 1], [0, -1]]`, `B = [[0], [√2]]`, `C = [[1, 0]]`, verifying non-vacuity of the
stabilizing past and future $\mathcal{H}_\infty$ ARE solutions (both at `η = 0` and for `1 < γ`),
`0 ≤ gammaZero A B C ≤ 1`, and strictly accretive similarity conjugation. -/
theorem fin2Witness_linear_hinfinity :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.hurwitzWitnessBFinTwo
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    A.IsHurwitzStable ∧
      A.IsControllable B ∧
      A.IsObservable C ∧
      (∃! V₂, IsStabilizingPastARE A B C (etaOfGamma 2) V₂) ∧
      (∃! W₂, IsStabilizingFutureARE A B C (etaOfGamma 2) W₂) ∧
      (∃! V₂, IsStabilizingPastARE A B C 0 V₂) ∧
      (∃! W₂, IsStabilizingFutureARE A B C 0 W₂) ∧
      (0 ≤ gammaZero A B C ∧ gammaZero A B C ≤ 1) ∧
      ∃ T : Matrix.GeneralLinearGroup (Fin 2) ℝ,
        (-((T : Matrix (Fin 2) (Fin 2) ℝ) * A *
          ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ))).IsStrictlyAccretive := by
  intro A B C
  have hA_eq : A = Matrix.hurwitzControllableAFinTwo := rfl
  have hA : A.IsHurwitzStable := hA_eq ▸ Matrix.isHurwitzStable_hurwitzControllableAFinTwo
  have hctrl : A.IsControllable B := hA_eq ▸ Matrix.isControllable_hurwitzControllableAFinTwo
  have hobs : A.IsObservable C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h0 := congrFun (hx 0) 0
    have h1 := congrFun (hx 1) 0
    simp only [pow_zero, pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      C, A, Matrix.of_apply, Pi.zero_apply, Matrix.mul_apply, Matrix.one_apply] at h0 h1
    norm_num at h0 h1
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    ext i
    fin_cases i <;> assumption
  exact ⟨hA, hctrl, hobs,
    (existsUnique_isStabilizingPastARE_of_one_lt hctrl hobs (by norm_num : (1 : ℝ) < 2)).1,
    (existsUnique_isStabilizingFutureARE_of_one_lt hctrl hobs (by norm_num : (1 : ℝ) < 2)).1,
    (existsUnique_isStabilizingPastARE_zero hA hctrl).1,
    (existsUnique_isStabilizingFutureARE_zero B hA hobs).1,
    ⟨gammaZero_nonneg C hctrl.isContinuousStabilizable,
      gammaZero_le_one_of_isControllable_of_isObservable hctrl hobs⟩,
    exists_gl_conj_isStrictlyAccretive_of_isHurwitzStable hA⟩

end arxiv_2408_08970

end Papers

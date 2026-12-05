module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2404_00864.LikelihoodDefs

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Log-Likelihood Score Vectors and Exact Hessian Blocks

This module formalizes Theorem `thm:ScoreHess` from Hansen and Tong (`arXiv:2404.00864v1`,
Section 6.2 and Appendix B, lines 973–996 and 1953–2105): exact Fréchet (`HasFDerivAt`) and
coordinate (`HasDerivAt`) derivatives of `convTLogLik`, all three score functions (`scoreMu`,
`scoreXi`, `scoreNu`), all seven second-derivative Hessian blocks (`hasFDerivAt_scoreMu_mu`,
repaired `hasFDerivAt_scoreMu_xi` and `hasDerivAt_scoreMu_nu`, repaired `hasFDerivAt_scoreXi_xi`,
`hasDerivAt_scoreXi_nu`, `hasDerivAt_scoreNu_nu_same`, `hasDerivAt_scoreNu_nu_ne`), and Kronecker /
`vec` representations (`vec_hessMuXiApply_eq`, `vec_hessXiXiApply_eq`). Separating
counterexamples for the statement discrepancies in lines 987, 988, and 989–990 live in
`ScoreCounterexamples.lean`, and the Jacobian formula `lem:JacobianMatrix` for the identified
parameterization $\Xi = \tilde{\Xi} P$ is treated in `JacobianIdentified.lean`.

## Main declarations

* `frobInnerCLM`: Frobenius trace pairing $H \mapsto \mathrm{tr}(M^{\top} H)$ on matrices.
* `scoreMu`, `scoreXi`, `scoreNu`: score functions $\nabla_{\mu}$, $\nabla_{\tilde{\Xi}}$, and
  $\nabla_{\nu_k}$.
* `hasFDerivAt_convTLogLik_mu`, `hasFDerivAt_convTLogLik_xi`, `hasDerivAt_convTLogLik_nu`:
  exact first derivatives of `convTLogLik`.
* `hessMuMu`, `hessMuXiApply`, `hessMuXiCLM`, `hessMuXiMatrix`, `hessXiXiApply`, `hessXiXiCLM`,
  `hessXiXiMatrix`: Hessian block operators and vectorized Kronecker matrices.
* `hasFDerivAt_scoreMu_mu`, `hasFDerivAt_scoreMu_xi`, `vec_hessMuXiApply_eq`,
  `hasDerivAt_scoreMu_nu`, `hasFDerivAt_scoreXi_xi`, `vec_hessXiXiApply_eq`,
  `hasDerivAt_scoreXi_nu`, `hasDerivAt_scoreNu_nu_same`, `hasDerivAt_scoreNu_nu_ne`:
  all seven second-order blocks of `thm:ScoreHess` and their Kronecker forms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace Matrix Kronecker BigOperators Matrix.Norms.Operator

namespace Papers.arxiv_2404_00864

/-! ### 1. Score Functions and Hessian Operators -/

section Definitions

/-- Continuous linear map with canonical normed-space topology and additive group structure. -/
abbrev NormedCLM (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E →L[ℝ] F

/-- Continuous linear map $H \mapsto \mathrm{tr}(M^{\top} H)$ representing the Frobenius
inner product $\langle M, H \rangle_F$ on real matrices. -/
def frobInnerCLM {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    NormedCLM (Matrix m n ℝ) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => (Mᵀ * H).trace
      map_add' := fun H₁ H₂ => by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c H => by
        rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] }

theorem frobInnerCLM_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobInnerCLM M = LinearMap.toContinuousLinearMap
      { toFun := fun H => (Mᵀ * H).trace
        map_add' := fun H₁ H₂ => by rw [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c H => by
          rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply] } := by rfl

@[simp]
theorem frobInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n] (M H : Matrix m n ℝ) :
    frobInnerCLM M H = (Mᵀ * H).trace := by rfl

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Score vector $\nabla_{\mu} = \sum_{k=1}^K W_k A' e_k X_k$ (`Convolt.tex` line 979). -/
def scoreMu (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) : EuclideanSpace ℝ ((k : κ) × ι k) :=
  ∑ k : κ,
    let Xk := convTClusterResponse ι μ Ξ k y
    convTWeight ι (ν k) Xk • (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk

theorem scoreMu_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    scoreMu ι μ Ξ ν y =
      ∑ k : κ,
        let Xk := convTClusterResponse ι μ Ξ k y
        convTWeight ι (ν k) Xk • (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk := by rfl

/-- Score matrix $\nabla_{\tilde{\Xi}} = \sum_{k=1}^K W_k A' e_k X_k X' - A'$ (`Convolt.tex`
line 980). -/
def scoreXi (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
  (∑ k : κ,
    let X := convTResponse ι μ Ξ y
    let Xk := convTClusterResponse ι μ Ξ k y
    convTWeight ι (ν k) Xk •
      ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp)) - Ξ⁻¹ᵀ

theorem scoreXi_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    scoreXi ι μ Ξ ν y =
      (∑ k : κ,
        let X := convTResponse ι μ Ξ y
        let Xk := convTClusterResponse ι μ Ξ k y
        convTWeight ι (ν k) Xk •
          ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp)) - Ξ⁻¹ᵀ := by rfl

/-- Degree-of-freedom score $\nabla_{\nu_k}$ (`Convolt.tex` line 981). -/
def scoreNu (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) (k : κ) : ℝ :=
  let Xk := convTClusterResponse ι μ Ξ k y
  (1 / 2 : ℝ) * (Real.digamma ((ν k + Fintype.card (ι k)) / 2) - Real.digamma (ν k / 2) + 1 -
    convTWeight ι (ν k) Xk - Real.log (1 + ‖Xk‖ ^ 2 / ν k))

theorem scoreNu_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) (k : κ) :
    scoreNu ι μ Ξ ν y k =
      let Xk := convTClusterResponse ι μ Ξ k y
      (1 / 2 : ℝ) * (Real.digamma ((ν k + Fintype.card (ι k)) / 2) - Real.digamma (ν k / 2) +
        1 - convTWeight ι (ν k) Xk - Real.log (1 + ‖Xk‖ ^ 2 / ν k)) := by rfl

/-- Hessian block $\nabla_{\mu\mu'}$ (`Convolt.tex` line 986). -/
def hessMuMu (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
  let A := Ξ⁻¹
  ∑ k : κ,
    let Xk := convTClusterResponse ι μ Ξ k y
    let Wk := convTWeight ι (ν k) Xk
    ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) •
        (Aᵀ * eBlock (ι := ι) k * Matrix.vecMulVec Xk.ofLp Xk.ofLp * (eBlock (ι := ι) k)ᵀ * A) -
      Wk • (Aᵀ * JBlock (ι := ι) k * A))

theorem hessMuMu_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    hessMuMu ι μ Ξ ν y =
      let A := Ξ⁻¹
      ∑ k : κ,
        let Xk := convTClusterResponse ι μ Ξ k y
        let Wk := convTWeight ι (ν k) Xk
        ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) •
            (Aᵀ * eBlock (ι := ι) k * Matrix.vecMulVec Xk.ofLp Xk.ofLp *
              (eBlock (ι := ι) k)ᵀ * A) -
          Wk • (Aᵀ * JBlock (ι := ι) k * A)) := by rfl

/-- Repaired cross-Hessian action $H \mapsto d_{\tilde{\Xi}}(\nabla_\mu)(H)$ (`Convolt.tex` line
987, correcting the sign `+` $\to$ `-` and `A X_k' e_k'` $\to$ `X_k' e_k' A` on term 1). -/
def hessMuXiApply (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k))
    (H : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    EuclideanSpace ℝ ((k : κ) × ι k) :=
  let A := Ξ⁻¹
  let X := convTResponse ι μ Ξ y
  ∑ k : κ,
    let Xk := convTClusterResponse ι μ Ξ k y
    let Wk := convTWeight ι (ν k) Xk
    let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
    (-Wk • (Aᵀ * Hᵀ * Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk +
      ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (Mkᵀ * H).trace) •
        (Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk -
      Wk • (Aᵀ * JBlock (ι := ι) k * A * H).toEuclideanLin X)

theorem hessMuXiApply_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k))
    (H : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    hessMuXiApply ι μ Ξ ν y H =
      let A := Ξ⁻¹
      let X := convTResponse ι μ Ξ y
      ∑ k : κ,
        let Xk := convTClusterResponse ι μ Ξ k y
        let Wk := convTWeight ι (ν k) Xk
        let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
        (-Wk • (Aᵀ * Hᵀ * Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk +
          ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (Mkᵀ * H).trace) •
            (Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk -
          Wk • (Aᵀ * JBlock (ι := ι) k * A * H).toEuclideanLin X) := by rfl

/-- Continuous linear map $H \mapsto d_{\tilde{\Xi}}(\nabla_\mu)(H)$ for `hessMuXiApply`. -/
def hessMuXiCLM (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    NormedCLM (Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
      (EuclideanSpace ℝ ((k : κ) × ι k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := hessMuXiApply ι μ Ξ ν y
      map_add' := fun H₁ H₂ => by
        simp only [hessMuXiApply_def, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
          Matrix.trace_add, map_add, LinearMap.add_apply, smul_add]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [mul_add, add_smul]; abel
      map_smul' := fun c H => by
        simp only [hessMuXiApply_def, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, map_smul, LinearMap.smul_apply, RingHom.id_apply,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [smul_sub, smul_add, smul_smul]; ring_nf }

@[simp]
theorem hessMuXiCLM_apply (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k))
    (H : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    hessMuXiCLM ι μ Ξ ν y H = hessMuXiApply ι μ Ξ ν y H := by rfl

/-- Repaired Kronecker/vec matrix form of $\nabla_{\mu\tilde{\Xi}'}$ (`Convolt.tex` line 987):
$-W_k (X_k' e_k' A \otimes A') K_n + \frac{2 W_k^2}{\nu_k + n_k} (A' e_k X_k)
\mathrm{vec}(A' e_k X_k X')' - W_k (X' \otimes A' J_k A)$. -/
def hessMuXiMatrix (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    Matrix (Unit × ((k : κ) × ι k)) (((k : κ) × ι k) × ((k : κ) × ι k)) ℝ :=
  let A := Ξ⁻¹
  let X := convTResponse ι μ Ξ y
  ∑ k : κ,
    let Xk := convTClusterResponse ι μ Ξ k y
    let Wk := convTWeight ι (ν k) Xk
    let uk := (Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk
    let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
    (-Wk • ((Matrix.replicateRow Unit Xk.ofLp * (eBlock (ι := ι) k)ᵀ * A) ⊗ₖ Aᵀ) *
        Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
      (2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) •
        Matrix.vecMulVec (Matrix.replicateCol Unit uk.ofLp).vec Mk.vec -
      Wk • (Matrix.replicateRow Unit X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A)))

theorem hessMuXiMatrix_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    hessMuXiMatrix ι μ Ξ ν y =
      let A := Ξ⁻¹
      let X := convTResponse ι μ Ξ y
      ∑ k : κ,
        let Xk := convTClusterResponse ι μ Ξ k y
        let Wk := convTWeight ι (ν k) Xk
        let uk := (Aᵀ * eBlock (ι := ι) k).toEuclideanLin Xk
        let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
        (-Wk • ((Matrix.replicateRow Unit Xk.ofLp * (eBlock (ι := ι) k)ᵀ * A) ⊗ₖ Aᵀ) *
            Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
          (2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) •
            Matrix.vecMulVec (Matrix.replicateCol Unit uk.ofLp).vec Mk.vec -
          Wk • (Matrix.replicateRow Unit X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A))) := by rfl

/-- Repaired Hessian action $H \mapsto d_{\tilde{\Xi}}(\nabla_{\tilde{\Xi}})(H)$ (`Convolt.tex`
lines 989–990, correcting the signs of the $(A \otimes A') K_n$ and
$(X X_k' e_k' A \otimes A') K_n$ terms). -/
def hessXiXiApply (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k))
    (H : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
  let A := Ξ⁻¹
  let X := convTResponse ι μ Ξ y
  Aᵀ * Hᵀ * Aᵀ +
    ∑ k : κ,
      let Xk := convTClusterResponse ι μ Ξ k y
      let Wk := convTWeight ι (ν k) Xk
      let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
      (((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (Mkᵀ * H).trace) • Mk -
        Wk • (Aᵀ * Hᵀ * Mk +
          Aᵀ * JBlock (ι := ι) k * A * H * Matrix.vecMulVec X.ofLp X.ofLp + Mk * Hᵀ * Aᵀ))

theorem hessXiXiApply_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k))
    (H : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    hessXiXiApply ι μ Ξ ν y H =
      let A := Ξ⁻¹
      let X := convTResponse ι μ Ξ y
      Aᵀ * Hᵀ * Aᵀ +
        ∑ k : κ,
          let Xk := convTClusterResponse ι μ Ξ k y
          let Wk := convTWeight ι (ν k) Xk
          let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
          (((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (Mkᵀ * H).trace) • Mk -
            Wk • (Aᵀ * Hᵀ * Mk +
              Aᵀ * JBlock (ι := ι) k * A * H * Matrix.vecMulVec X.ofLp X.ofLp +
              Mk * Hᵀ * Aᵀ)) := by rfl

/-- Continuous linear map $H \mapsto d_{\tilde{\Xi}}(\nabla_{\tilde{\Xi}})(H)$ for
`hessXiXiApply`. -/
def hessXiXiCLM (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    NormedCLM (Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
      (Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := hessXiXiApply ι μ Ξ ν y
      map_add' := fun H₁ H₂ => by
        let A := Ξ⁻¹
        let X := convTResponse ι μ Ξ y
        let term (k : κ) (H : Matrix _ _ ℝ) :=
          let Xk := convTClusterResponse ι μ Ξ k y
          let Wk := convTWeight ι (ν k) Xk
          let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
          (((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (Mkᵀ * H).trace) • Mk -
            Wk • (Aᵀ * Hᵀ * Mk +
              Aᵀ * JBlock (ι := ι) k * A * H * Matrix.vecMulVec X.ofLp X.ofLp + Mk * Hᵀ * Aᵀ))
        have hterm (k : κ) : term k (H₁ + H₂) = term k H₁ + term k H₂ := by
          dsimp only [term]
          simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add,
            mul_add, add_smul, smul_add]
          abel
        simp only [hessXiXiApply_def]
        change Aᵀ * (H₁ + H₂)ᵀ * Aᵀ + ∑ k : κ, term k (H₁ + H₂) =
          (Aᵀ * H₁ᵀ * Aᵀ + ∑ k : κ, term k H₁) + (Aᵀ * H₂ᵀ * Aᵀ + ∑ k : κ, term k H₂)
        simp_rw [hterm, Finset.sum_add_distrib, Matrix.transpose_add, Matrix.mul_add,
          Matrix.add_mul]
        abel
      map_smul' := fun c H => by
        simp only [hessXiXiApply_def, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_add, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [smul_sub, smul_add, smul_smul]; ring_nf }

@[simp]
theorem hessXiXiCLM_apply (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k))
    (H : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    hessXiXiCLM ι μ Ξ ν y H = hessXiXiApply ι μ Ξ ν y H := by rfl

/-- Repaired Kronecker/vec matrix form of $\nabla_{\tilde{\Xi}\tilde{\Xi}'}$ (`Convolt.tex`
lines 989–990). -/
def hessXiXiMatrix (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    Matrix (((k : κ) × ι k) × ((k : κ) × ι k))
      (((k : κ) × ι k) × ((k : κ) × ι k)) ℝ :=
  let A := Ξ⁻¹
  let X := convTResponse ι μ Ξ y
  (A ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
    ∑ k : κ,
      let Xk := convTClusterResponse ι μ Ξ k y
      let Wk := convTWeight ι (ν k) Xk
      let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
      ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) • Matrix.vecMulVec Mk.vec Mk.vec -
        Wk • ((Mkᵀ ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
          Matrix.vecMulVec X.ofLp X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A) +
          (A ⊗ₖ Mk) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k)))

theorem hessXiXiMatrix_def (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    hessXiXiMatrix ι μ Ξ ν y =
      let A := Ξ⁻¹
      let X := convTResponse ι μ Ξ y
      (A ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
        ∑ k : κ,
          let Xk := convTClusterResponse ι μ Ξ k y
          let Wk := convTWeight ι (ν k) Xk
          let Mk := (Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
          ((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) • Matrix.vecMulVec Mk.vec Mk.vec -
            Wk • ((Mkᵀ ⊗ₖ Aᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k) +
              Matrix.vecMulVec X.ofLp X.ofLp ⊗ₖ (Aᵀ * JBlock (ι := ι) k * A) +
              (A ⊗ₖ Mk) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k))) := by
  rfl

end Definitions

/-! ### 2. Algebraic and Fréchet Calculus Helpers -/

section Helpers

private lemma inner_toEuclideanLin_left {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    ⟪u, M.toEuclideanLin v⟫ = ⟪Mᵀ.toEuclideanLin u, v⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma toEuclideanLin_vecMulVec {m n : Type*} [Fintype n] [DecidableEq n]
    (u : EuclideanSpace ℝ m) (v w : EuclideanSpace ℝ n) :
    (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin w = ⟪v, w⟫ • u := by
  ext i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma trace_transpose_mul_vecMulVec {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n)
    (H : Matrix m n ℝ) :
    ((Matrix.vecMulVec u.ofLp v.ofLp)ᵀ * H).trace = ⟪u, H.toEuclideanLin v⟫ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma mul_replicateCol {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) :
    M * Matrix.replicateCol Unit v = Matrix.replicateCol Unit (M *ᵥ v) := by
  ext i _
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma mul_vecMulVec {l m n : Type*} [Fintype m] [DecidableEq m]
    (L : Matrix l m ℝ) (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    L * Matrix.vecMulVec u.ofLp v.ofLp = Matrix.vecMulVec (L.toEuclideanLin u).ofLp v.ofLp := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma vecMulVec_mul {l m n : Type*} [Fintype m] [DecidableEq m]
    (u : EuclideanSpace ℝ l) (v : EuclideanSpace ℝ m) (R : Matrix m n ℝ) :
    Matrix.vecMulVec u.ofLp v.ofLp * R = Matrix.vecMulVec u.ofLp (Rᵀ.toEuclideanLin v).ofLp := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma eBlock_mul_transpose {κ : Type*} [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (k : κ) :
    eBlock (ι := ι) k * (eBlock (ι := ι) k)ᵀ = JBlock (ι := ι) k := by
  ext p q
  rw [JBlock_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, eBlock_apply]
  split_ifs with hpq
  · rcases p with ⟨j, i⟩; rcases hpq with ⟨rfl, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [show (⟨j, i⟩ : (l : κ) × ι l) ≠ ⟨j, a⟩ from
        fun h => ha (eq_of_heq (Sigma.mk.inj h).2).symm]
    · simp
  · refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h1 h2 <;>
      [exact False.elim (hpq ⟨h1.trans h2.symm, by simp [h1]⟩); ring; ring; ring]

private lemma eBlock_mul_vecMulVec_cluster {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (k : κ)
    (A : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ)
    (x y : EuclideanSpace ℝ ((j : κ) × ι j)) :
    (Aᵀ * eBlock (ι := ι) k) *
        Matrix.vecMulVec ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x).ofLp y.ofLp =
      Aᵀ * JBlock (ι := ι) k * Matrix.vecMulVec x.ofLp y.ofLp := by
  have hJ := eBlock_mul_transpose (ι := ι) k
  rw [mul_vecMulVec]
  have hL : (Aᵀ * eBlock (ι := ι) k).toEuclideanLin ((eBlock (ι := ι) k)ᵀ.toEuclideanLin x) =
      (Aᵀ * JBlock (ι := ι) k).toEuclideanLin x := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← hJ]
  rw [hL, ← mul_vecMulVec]

private lemma transpose_eBlock_mul_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (k : κ)
    (A : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ)
    (xk : EuclideanSpace ℝ (ι k)) (x : EuclideanSpace ℝ ((j : κ) × ι j)) :
    ((Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec xk.ofLp x.ofLp)ᵀ =
      Matrix.vecMulVec x.ofLp xk.ofLp * (eBlock (ι := ι) k)ᵀ * A := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  congr 1
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

private lemma trace_transpose_eBlock_vecMulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (k : κ)
    (A H : Matrix ((j : κ) × ι j) ((j : κ) × ι j) ℝ)
    (xk : EuclideanSpace ℝ (ι k)) (x : EuclideanSpace ℝ ((j : κ) × ι j)) :
    (((Aᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec xk.ofLp x.ofLp)ᵀ * H).trace =
      ⟪xk, (eBlock (ι := ι) k)ᵀ.toEuclideanLin ((A * H).toEuclideanLin x)⟫ := by
  rw [mul_vecMulVec, trace_transpose_mul_vecMulVec]
  have hL : (Aᵀ * eBlock (ι := ι) k).toEuclideanLin xk =
      Aᵀ.toEuclideanLin ((eBlock (ι := ι) k).toEuclideanLin xk) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hR : (A * H).toEuclideanLin x = A.toEuclideanLin (H.toEuclideanLin x) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hL, hR, ← inner_toEuclideanLin_left A]
  nth_rw 1 [← Matrix.transpose_transpose (eBlock (ι := ι) k)]
  rw [← inner_toEuclideanLin_left (eBlock (ι := ι) k)ᵀ, ← hR]

private lemma nclm_add_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : NormedCLM E F) (x : E) :
    (f + g) x = f x + g x := by rfl
private lemma nclm_sub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f g : NormedCLM E F) (x : E) :
    (f - g) x = f x - g x := by rfl
private lemma nclm_neg_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : NormedCLM E F) (x : E) :
    (-f) x = -(f x) := by rfl
private lemma nclm_zero_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) : (0 : NormedCLM E F) x = 0 := by rfl
private lemma nclm_smul_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R : Type*} [Monoid R] [DistribMulAction R F]
    [SMulCommClass ℝ R F] [ContinuousConstSMul R F] (c : R) (f : NormedCLM E F) (x : E) :
    (c • f) x = c • f x := by rfl
private lemma nclm_sum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    (f : ι → NormedCLM E F) (x : E) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by simp
private lemma nclm_comp_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : NormedCLM F G) (f : NormedCLM E F) (x : E) : (g.comp f) x = g (f x) := by rfl
private lemma nclm_id_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    (ContinuousLinearMap.id ℝ E : NormedCLM E E) x = x := by rfl
private lemma nclm_prod_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : NormedCLM E F) (g : NormedCLM E G) (x : E) : (f.prod g) x = (f x, g x) := by rfl
private lemma nclm_smulRight_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : NormedCLM E ℝ) (f : F) (x : E) :
    (c.smulRight f) x = c x • f := by rfl
private lemma nclm_flip_apply {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : NormedCLM E (NormedCLM F G)) (y : F) (x : E) : f.flip y x = f x y := by rfl
private lemma nclm_mulLeftRight_apply {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (a b x : A) :
    (ContinuousLinearMap.mulLeftRight ℝ A a b : NormedCLM A A) x = a * x * b := by rfl

private def toEuclideanCLM_rect {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) : NormedCLM (EuclideanSpace ℝ n) (EuclideanSpace ℝ m) :=
  M.toEuclideanLin.toContinuousLinearMap

private lemma toEuclideanCLM_rect_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    toEuclideanCLM_rect M v = M.toEuclideanLin v := by rfl

private lemma hasFDerivAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {Ξ : Matrix n n ℝ} (hΞ : Ξ.det ≠ 0) :
    HasFDerivAt (Inv.inv : Matrix n n ℝ → Matrix n n ℝ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) Ξ⁻¹ Ξ⁻¹) Ξ := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det Ξ).mpr (isUnit_iff_ne_zero.mpr hΞ)
  have hinv : (Inv.inv : Matrix n n ℝ → Matrix n n ℝ) = Ring.inverse :=
    funext Matrix.nonsing_inv_eq_ringInverse
  rw [hinv, ← hu, Ring.inverse_unit]
  simpa [hu] using hasFDerivAt_ringInverse (𝕜 := ℝ) u

private def transposeCLM (m n : Type*) [Fintype m] [Fintype n] :
    NormedCLM (Matrix m n ℝ) (Matrix n m ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma transposeCLM_apply (m n : Type*) [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    transposeCLM m n M = Mᵀ := by rfl

private lemma hasFDerivAt_inv_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {Ξ : Matrix n n ℝ} (hΞ : Ξ.det ≠ 0) :
    HasFDerivAt (fun M : Matrix n n ℝ => M⁻¹ᵀ)
      ((transposeCLM n n).comp (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) Ξ⁻¹ Ξ⁻¹)) Ξ :=
  (transposeCLM n n).hasFDerivAt.comp Ξ (hasFDerivAt_matrix_inv hΞ)

private def linVecCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) : NormedCLM (Matrix m n ℝ) (EuclideanSpace ℝ m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.toEuclideanLin v
      map_add' := fun A B => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun c A => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }

private lemma linVecCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) (M : Matrix m n ℝ) :
    linVecCLM v M = M.toEuclideanLin v := by rfl

private def linToEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n] :
    NormedCLM (Matrix n n ℝ) (NormedCLM (EuclideanSpace ℝ n) (EuclideanSpace ℝ n)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => toEuclideanCLM_rect M
      map_add' := fun A B => by ext v; simp [toEuclideanCLM_rect]
      map_smul' := fun c A => by ext v; simp [toEuclideanCLM_rect] }

private lemma linToEuclideanCLM_apply {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    linToEuclideanCLM M = toEuclideanCLM_rect M := by rfl

private def vecMulVecCLM {m n : Type*} [Fintype m] [Fintype n] :
    NormedCLM (EuclideanSpace ℝ m) (NormedCLM (EuclideanSpace ℝ n) (Matrix m n ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => LinearMap.toContinuousLinearMap
        { toFun := fun v => Matrix.vecMulVec u.ofLp v.ofLp
          map_add' := fun v₁ v₂ => by ext i j; simp [Matrix.vecMulVec_apply, mul_add]
          map_smul' := fun c v => by ext i j; simp [Matrix.vecMulVec_apply]; ring }
      map_add' := fun u₁ u₂ => by ext v i j; simp [Matrix.vecMulVec_apply, add_mul]
      map_smul' := fun c u => by ext v i j; simp [Matrix.vecMulVec_apply] }

private lemma isBoundedBilinearMap_vecMulVec (m n : Type*) [Fintype m] [Fintype n] :
    IsBoundedBilinearMap ℝ
      (fun p : EuclideanSpace ℝ m × EuclideanSpace ℝ n =>
        Matrix.vecMulVec p.1.ofLp p.2.ofLp) :=
  (vecMulVecCLM (m := m) (n := n)).isBoundedBilinearMap

private lemma hasFDerivAt_vecMulVec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Fintype m] [Fintype n]
    {f : E → EuclideanSpace ℝ m} {g : E → EuclideanSpace ℝ n}
    {f' : E →L[ℝ] EuclideanSpace ℝ m} {g' : E →L[ℝ] EuclideanSpace ℝ n} {x₀ : E}
    (hf : HasFDerivAt f f' x₀) (hg : HasFDerivAt g g' x₀) :
    HasFDerivAt (fun x => Matrix.vecMulVec (f x).ofLp (g x).ofLp)
      (((isBoundedBilinearMap_vecMulVec m n).deriv (f x₀, g x₀)).comp (f'.prod g')) x₀ := by
  exact ((isBoundedBilinearMap_vecMulVec m n).hasFDerivAt (f x₀, g x₀)).comp x₀ (hf.prodMk hg)

private lemma hasFDerivAt_convTResponse_xi
    {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)]
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun M => convTResponse ι μ M y)
      ((linVecCLM (y - μ)).comp
        (-ContinuousLinearMap.mulLeftRight ℝ _ Ξ⁻¹ Ξ⁻¹)) Ξ := by
  have heq : (fun M => convTResponse ι μ M y) = fun M => linVecCLM (y - μ) M⁻¹ :=
    funext fun M => convTResponse_def ι μ M y
  rw [heq]
  exact (linVecCLM (y - μ)).hasFDerivAt.comp Ξ (hasFDerivAt_matrix_inv hΞ)

private lemma hasFDerivAt_convTClusterResponse_xi
    {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)]
    [∀ k, DecidableEq (ι k)] (k : κ)
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun M => convTClusterResponse ι μ M k y)
      ((toEuclideanCLM_rect (eBlock (ι := ι) k)ᵀ).comp
        ((linVecCLM (y - μ)).comp (-ContinuousLinearMap.mulLeftRight ℝ _ Ξ⁻¹ Ξ⁻¹))) Ξ := by
  have heq : (fun M => convTClusterResponse ι μ M k y) =
      fun M => toEuclideanCLM_rect (eBlock (ι := ι) k)ᵀ (convTResponse ι μ M y) :=
    funext fun M => convTClusterResponse_def ι μ M k y
  rw [heq]
  exact (toEuclideanCLM_rect (eBlock (ι := ι) k)ᵀ).hasFDerivAt.comp Ξ
    (hasFDerivAt_convTResponse_xi μ hΞ y)

private lemma hasFDerivAt_convTWeight_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} {ι : κ → Type*} [∀ k, Fintype (ι k)] {k : κ}
    {νk : ℝ} (hνk : 0 < νk) {f : E → EuclideanSpace ℝ (ι k)} {f' : E →L[ℝ] EuclideanSpace ℝ (ι k)}
    {x₀ : E} (hf : HasFDerivAt f f' x₀) :
    HasFDerivAt (fun x => convTWeight ι νk (f x))
      ((-2 * (convTWeight ι νk (f x₀)) ^ 2 / (νk + Fintype.card (ι k))) •
        (innerSL ℝ (f x₀)).comp f') x₀ := by
  have heq : (fun x => convTWeight ι νk (f x)) =
      fun x => (νk + Fintype.card (ι k)) * (νk + ‖f x‖ ^ 2)⁻¹ := by
    funext x; rw [convTWeight_def, div_eq_mul_inv]
  rw [heq]
  have hden_pos : 0 < νk + ‖f x₀‖ ^ 2 := by positivity
  have hden := ((hasFDerivAt_const νk x₀).add hf.norm_sq).congr_fderiv (zero_add _)
  have hinv := ((hasFDerivAt_inv hden_pos.ne').comp x₀ hden).const_mul (νk + Fintype.card (ι k))
  refine hinv.congr_fderiv ?_
  ext v
  simp only [nclm_smul_apply, nclm_comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply, convTWeight_def, neg_mul]
  have hn : (0 : ℝ) < νk + Fintype.card (ι k) := by positivity
  field_simp [hden_pos.ne', hn.ne']
  ring

private lemma hasDerivAt_convTWeight_nu
    {κ : Type*} {ι : κ → Type*} [∀ k, Fintype (ι k)] {k : κ}
    {νk : ℝ} (hνk : 0 < νk) (xk : EuclideanSpace ℝ (ι k)) :
    let Wk := convTWeight ι νk xk
    HasDerivAt (fun t : ℝ => convTWeight ι t xk)
      ((1 / (νk + Fintype.card (ι k))) * (Wk - Wk ^ 2)) νk := by
  have heq : (fun t : ℝ => convTWeight ι t xk) =
      fun t : ℝ => (t + Fintype.card (ι k)) / (t + ‖xk‖ ^ 2) :=
    funext fun t => convTWeight_def ι t xk
  rw [heq]
  have hden : 0 < νk + ‖xk‖ ^ 2 := by positivity
  have hd := ((hasDerivAt_id νk).add_const (Fintype.card (ι k) : ℝ)).div
    ((hasDerivAt_id νk).add_const (‖xk‖ ^ 2)) hden.ne'
  refine hd.congr_deriv ?_
  rw [convTWeight_def]
  simp only [id_eq]
  have hn : (0 : ℝ) < νk + Fintype.card (ι k) := by positivity
  field_simp [hden.ne', hn.ne']

end Helpers

/-! ### 3. Theorem `thm:ScoreHess`: First-Order Score Derivatives -/

section Scores

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Exact Fréchet derivative of `convTLogLik` with respect to $\mu$:
$D_\mu \ell(\mu, \tilde{\Xi}, \boldsymbol{\nu})(d\mu) = \langle \nabla_\mu, d\mu \rangle$
(`thm:ScoreHess`, `Convolt.tex` line 979). -/
theorem hasFDerivAt_convTLogLik_mu
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun m => convTLogLik ι m Ξ ν y)
      (innerSL ℝ (scoreMu ι μ Ξ ν y)) μ := by
  have heq : (fun m => convTLogLik ι m Ξ ν y) = fun m =>
      -(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det +
        ∑ k : κ, (tLogConst (ν k) (Fintype.card (ι k)) -
          ((ν k + Fintype.card (ι k)) / 2) *
            Real.log (1 + ‖convTClusterResponse ι m Ξ k y‖ ^ 2 / ν k)) :=
    funext fun m => convTLogLik_def ι m Ξ ν y
  rw [heq]
  have hX (m : EuclideanSpace ℝ ((k : κ) × ι k)) :
      convTResponse ι m Ξ y = Ξ⁻¹.toEuclideanLin y - Ξ⁻¹.toEuclideanLin m := by
    rw [convTResponse_def, map_sub]
  have hd_X : HasFDerivAt (fun m => convTResponse ι m Ξ y) (-(toEuclideanCLM_rect Ξ⁻¹)) μ := by
    have hd_sub : HasFDerivAt (fun m => Ξ⁻¹.toEuclideanLin y - toEuclideanCLM_rect Ξ⁻¹ m)
        (0 - toEuclideanCLM_rect Ξ⁻¹) μ :=
      (hasFDerivAt_const (Ξ⁻¹.toEuclideanLin y) μ).sub (toEuclideanCLM_rect Ξ⁻¹).hasFDerivAt
    convert hd_sub using 1
    · funext m
      dsimp only [toEuclideanCLM_rect]
      simp only [LinearMap.coe_toContinuousLinearMap']
      exact hX m
    · ext dμ; simp
  have hd_Xk (k : κ) : HasFDerivAt (fun m => convTClusterResponse ι m Ξ k y)
      (-((toEuclideanCLM_rect (eBlock (ι := ι) k)ᵀ).comp (toEuclideanCLM_rect Ξ⁻¹))) μ := by
    have hd_c := (toEuclideanCLM_rect (eBlock (ι := ι) k)ᵀ).hasFDerivAt.comp μ hd_X
    convert hd_c using 1
    · funext m; rw [convTClusterResponse_def]; rfl
    · ext dμ; simp
  have hd_sum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) => by
    have hq_pos : 0 < 1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / ν k := by
      have := hν k; positivity
    have harg := (hasFDerivAt_const (1 : ℝ) μ).add ((hd_Xk k).norm_sq.mul_const (ν k)⁻¹)
    exact (hasFDerivAt_const (tLogConst (ν k) (Fintype.card (ι k))) μ).sub
      ((harg.log hq_pos.ne').const_mul ((ν k + Fintype.card (ι k)) / 2))
  refine (((hasFDerivAt_const (-(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det) μ).add
    hd_sum).congr_of_eventuallyEq (Filter.Eventually.of_forall fun m => by
      simp [Finset.sum_apply, div_eq_mul_inv])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dμ => ?_
  simp only [zero_add, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, neg_apply, Pi.add_apply, smul_eq_mul, nsmul_eq_mul,
    innerSL_apply_apply, scoreMu_def, sum_inner, inner_smul_left, conj_trivial, zero_sub,
    Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hνk := hν k
  have hinner : ⟪convTClusterResponse ι μ Ξ k y,
      (toEuclideanCLM_rect (eBlock (ι := ι) k)ᵀ) (toEuclideanCLM_rect Ξ⁻¹ dμ)⟫ =
      ⟪(Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y), dμ⟫ := by
    change ⟪convTClusterResponse ι μ Ξ k y,
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin (Ξ⁻¹.toEuclideanLin dμ)⟫ = _
    rw [inner_toEuclideanLin_left, Matrix.transpose_transpose, inner_toEuclideanLin_left]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [← div_eq_mul_inv, inner_neg_right, hinner, convTWeight_def]
  have hden : 0 < ν k + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 := by positivity
  have hfrac : 1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / ν k =
      (ν k + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2) / ν k := by field_simp
  rw [hfrac]
  field_simp [hden.ne', hνk.ne']

/-- Exact Fréchet derivative of `convTLogLik` with respect to $\tilde{\Xi}$:
$D_{\tilde{\Xi}} \ell(\mu, \tilde{\Xi}, \boldsymbol{\nu})(H) =
\mathrm{tr}(\nabla_{\tilde{\Xi}}^{\top} H)$ (`thm:ScoreHess`, `Convolt.tex` line 980). -/
theorem hasFDerivAt_convTLogLik_xi
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun M => convTLogLik ι μ M ν y) (frobInnerCLM (scoreXi ι μ Ξ ν y)) Ξ := by
  have heq : (fun M => convTLogLik ι μ M ν y) = fun M =>
      -(1 / 2 : ℝ) * Real.log (M * Mᵀ).det +
        ∑ k : κ, (tLogConst (ν k) (Fintype.card (ι k)) -
          ((ν k + Fintype.card (ι k)) / 2) *
            Real.log (1 + ‖convTClusterResponse ι μ M k y‖ ^ 2 / ν k)) :=
    funext fun M => convTLogLik_def ι μ M ν y
  rw [heq]
  have hdet_ne : (Ξ * Ξᵀ).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hΞ hΞ
  have hgram := (hasFDerivAt_id Ξ).mul' (transposeCLM _ _).hasFDerivAt
  have hlogdet := ((Matrix.hasFDerivAt_log_det_of_det_ne_zero hdet_ne).comp Ξ hgram).const_mul
    (-(1 / 2 : ℝ))
  have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) => by
    have hq_pos : 0 < 1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / ν k := by
      have := hν k; positivity
    have hd_norm := (hasFDerivAt_convTClusterResponse_xi k μ hΞ y).norm_sq.mul_const (ν k)⁻¹
    exact ((((hasFDerivAt_const (1 : ℝ) Ξ).add hd_norm).congr_fderiv (zero_add _)).log
      hq_pos.ne' |>.const_mul ((ν k + Fintype.card (ι k)) / 2)).const_sub
        (tLogConst (ν k) (Fintype.card (ι k)))
  refine ((hlogdet.add hsum).congr_of_eventuallyEq (Filter.Eventually.of_forall fun m => by
    simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq,
      div_eq_mul_inv, transposeCLM_apply])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun H => ?_
  have hinv_gram : (Ξ * Ξᵀ)⁻¹ = Ξ⁻¹ᵀ * Ξ⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv]
  have htr1 : -(1 / 2 : ℝ) * ((Ξ * Ξᵀ)⁻¹ * (H * Ξᵀ + Ξ * Hᵀ)).trace =
      -((Ξ⁻¹ᵀ)ᵀ * H).trace := by
    rw [hinv_gram, Matrix.mul_add, Matrix.trace_add]
    have ht1 : (Ξ⁻¹ᵀ * Ξ⁻¹ * (H * Ξᵀ)).trace = (Ξ⁻¹ * H).trace := by
      calc (Ξ⁻¹ᵀ * Ξ⁻¹ * (H * Ξᵀ)).trace
          = (H * Ξᵀ * (Ξ⁻¹ᵀ * Ξ⁻¹)).trace := Matrix.trace_mul_comm _ _
        _ = (H * ((Ξᵀ * Ξ⁻¹ᵀ) * Ξ⁻¹)).trace := by simp only [Matrix.mul_assoc]
        _ = (H * Ξ⁻¹).trace := by
              rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _
                (isUnit_iff_ne_zero.mpr hΞ), Matrix.transpose_one, Matrix.one_mul]
        _ = (Ξ⁻¹ * H).trace := Matrix.trace_mul_comm H Ξ⁻¹
    have ht2 : (Ξ⁻¹ᵀ * Ξ⁻¹ * (Ξ * Hᵀ)).trace = (Ξ⁻¹ * H).trace := by
      calc (Ξ⁻¹ᵀ * Ξ⁻¹ * (Ξ * Hᵀ)).trace
          = (Ξ⁻¹ᵀ * (Ξ⁻¹ * Ξ) * Hᵀ).trace := by simp only [Matrix.mul_assoc]
        _ = (Ξ⁻¹ᵀ * Hᵀ).trace := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hΞ), Matrix.mul_one]
        _ = ((H * Ξ⁻¹)ᵀ).trace := by rw [Matrix.transpose_mul]
        _ = (H * Ξ⁻¹).trace := Matrix.trace_transpose _
        _ = (Ξ⁻¹ * H).trace := Matrix.trace_mul_comm H Ξ⁻¹
    rw [ht1, ht2, Matrix.transpose_transpose]
    ring
  rw [frobInnerCLM_apply, scoreXi_def]
  simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.transpose_sum,
    Matrix.sum_mul, Matrix.trace_sum, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, nclm_add_apply, nclm_smul_apply, nclm_comp_apply, nclm_sum_apply,
    nclm_neg_apply, nclm_mulLeftRight_apply, innerSL_apply_apply, Pi.add_apply, nsmul_eq_mul,
    Nat.cast_ofNat, transposeCLM_apply, toEuclideanCLM_rect_apply, linVecCLM_apply, id_eq]
  change -(1 / 2 : ℝ) * ((Ξ * Ξᵀ)⁻¹ * (Ξ * Hᵀ + H * Ξᵀ)).trace + ∑ k : κ, _ = _
  rw [add_comm (Ξ * Hᵀ) (H * Ξᵀ), htr1, add_comm, sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hνk := hν k
  have hden : 0 < ν k + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 := by positivity
  have hfrac : 1 + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2 / ν k =
      (ν k + ‖convTClusterResponse ι μ Ξ k y‖ ^ 2) / ν k := by field_simp
  have htr_k : (((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec
      (convTClusterResponse ι μ Ξ k y).ofLp (convTResponse ι μ Ξ y).ofLp)ᵀ * H).trace =
      ⟪convTClusterResponse ι μ Ξ k y,
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin
          ((Ξ⁻¹ * H * Ξ⁻¹).toEuclideanLin (y - μ))⟫ := by
    rw [trace_transpose_eBlock_vecMulVec k Ξ⁻¹ H
      (convTClusterResponse ι μ Ξ k y) (convTResponse ι μ Ξ y)]
    congr 2
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      convTResponse_def]
  rw [map_neg, LinearMap.neg_apply, map_neg, htr_k, inner_neg_right]
  simp only [← div_eq_mul_inv, hfrac, convTWeight_def]
  field_simp [hden.ne', hνk.ne']
  simp only [sub_eq_add_neg]

/-- Exact derivative of `convTLogLik` with respect to $\nu_k$ (`thm:ScoreHess`, line 981). -/
theorem hasDerivAt_convTLogLik_nu
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasDerivAt (fun t => convTLogLik ι μ Ξ (Function.update ν k t) y)
      (scoreNu ι μ Ξ ν y k) (ν k) := by
  let xk := convTClusterResponse ι μ Ξ k y
  let q := ‖xk‖ ^ 2
  let nk : ℝ := Fintype.card (ι k)
  let term (j : κ) (r : ℝ) : ℝ :=
    tLogConst r (Fintype.card (ι j)) -
      ((r + Fintype.card (ι j)) / 2) *
        Real.log (1 + ‖convTClusterResponse ι μ Ξ j y‖ ^ 2 / r)
  have heq : (fun t => convTLogLik ι μ Ξ (Function.update ν k t) y) =
      fun t => -(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det +
        (term k t + ∑ j ∈ Finset.univ.erase k, term j (ν j)) := by
    funext t
    rw [convTLogLik_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      Function.update_self]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  have hνk := hν k
  have hreg1 : ∀ m : ℕ, (ν k + nk) / 2 ≠ -(m : ℝ) := fun m => by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    dsimp only [nk]
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (ι k))]
  have hreg2 : ∀ m : ℕ, ν k / 2 ≠ -(m : ℝ) := fun m => by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hG1 : HasDerivAt (fun t : ℝ => Real.log (Real.Gamma ((t + nk) / 2)))
      (Real.digamma ((ν k + nk) / 2) * (1 / 2)) (ν k) := by
    have hlin : HasDerivAt (fun t : ℝ => (t + nk) / 2) (1 / 2) (ν k) := by
      simpa using ((hasDerivAt_id (ν k)).add_const nk).div_const 2
    exact (Real.hasDerivAt_log_Gamma hreg1).comp (ν k) hlin
  have hG2 : HasDerivAt (fun t : ℝ => Real.log (Real.Gamma (t / 2)))
      (Real.digamma (ν k / 2) * (1 / 2)) (ν k) := by
    have hlin : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) (ν k) := by
      simpa using (hasDerivAt_id (ν k)).div_const 2
    exact (Real.hasDerivAt_log_Gamma hreg2).comp (ν k) hlin
  have hlogpi : HasDerivAt (fun t : ℝ => (nk / 2) * Real.log (t * π))
      ((nk / 2) * (π / (ν k * π))) (ν k) := by
    have hlin : HasDerivAt (fun t : ℝ => t * π) π (ν k) := by
      simpa using (hasDerivAt_id (ν k)).mul_const π
    exact (hlin.log (mul_pos hνk Real.pi_pos).ne').const_mul (nk / 2)
  have hlogq : HasDerivAt (fun t : ℝ => Real.log (1 + q / t))
      ((-q / ν k ^ 2) / (1 + q / ν k)) (ν k) := by
    have hq_pos : 0 < 1 + q / ν k := by positivity
    have hdiv : HasDerivAt (fun t : ℝ => 1 + q / t) (-q / ν k ^ 2) (ν k) := by
      have hd := (hasDerivAt_const (ν k) q).div (hasDerivAt_id (ν k)) hνk.ne'
      convert (hasDerivAt_const (ν k) (1 : ℝ)).add hd using 1
      · rfl
      · simp only [id_eq]; ring
    exact (hdiv.log hq_pos.ne').congr_deriv (by ring)
  have hterm_k : HasDerivAt (term k) (scoreNu ι μ Ξ ν y k) (ν k) := by
    have hconst : (fun t : ℝ => tLogConst t (Fintype.card (ι k))) =
        fun t => Real.log (Real.Gamma ((t + nk) / 2)) - Real.log (Real.Gamma (t / 2)) -
          (nk / 2) * Real.log (t * π) :=
      funext fun t => tLogConst_def t (Fintype.card (ι k))
    have hd_const := (hG1.sub hG2).sub hlogpi
    have hd_const' : HasDerivAt (fun t => tLogConst t (Fintype.card (ι k)))
        (Real.digamma ((ν k + nk) / 2) * (1 / 2) - Real.digamma (ν k / 2) * (1 / 2) -
          (nk / 2) * (π / (ν k * π))) (ν k) := by
      have hsub := funext fun t => tLogConst_def t (Fintype.card (ι k))
      rw [hsub]
      exact hd_const
    have hd_quad := (((hasDerivAt_id (ν k)).add_const nk).div_const 2).mul hlogq
    refine (hd_const'.sub hd_quad).congr_deriv ?_
    rw [scoreNu_def]
    dsimp only
    rw [convTWeight_def]
    have hden : 0 < ν k + q := by positivity
    have hfrac : 1 + q / ν k = (ν k + q) / ν k := by field_simp
    change Real.digamma ((ν k + nk) / 2) * (1 / 2) - Real.digamma (ν k / 2) * (1 / 2) -
        nk / 2 * (Real.pi / (ν k * Real.pi)) -
        (1 / 2 * Real.log (1 + q / ν k) +
          (ν k + nk) / 2 * (-q / ν k ^ 2 / (1 + q / ν k))) = _
    rw [hfrac]
    field_simp [hνk.ne', hden.ne', Real.pi_ne_zero]
    ring
  convert (hasDerivAt_const (ν k) (-(1 / 2 : ℝ) * Real.log (Ξ * Ξᵀ).det)).add
    (hterm_k.add (hasDerivAt_const (ν k) (∑ j ∈ Finset.univ.erase k, term j (ν j)))) using 1
  simp

end Scores

/-! ### 4. Theorem `thm:ScoreHess`: All Seven Hessian Blocks and Kronecker Forms -/

section Hessians

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Hessian block $\nabla_{\mu\mu'}$ (`thm:ScoreHess`, `Convolt.tex` line 986). -/
theorem hasFDerivAt_scoreMu_mu
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun m => scoreMu ι m Ξ ν y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessMuMu ι μ Ξ ν y)) μ := by
  have heq : (fun m => scoreMu ι m Ξ ν y) = fun m =>
      ∑ k : κ, convTWeight ι (ν k) (convTClusterResponse ι m Ξ k y) •
        (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι m Ξ k y) :=
    funext fun m => scoreMu_def ι m Ξ ν y
  rw [heq]
  have hd_X : HasFDerivAt (fun m => convTResponse ι m Ξ y) (-(toEuclideanCLM_rect Ξ⁻¹)) μ := by
    have hd_sub : HasFDerivAt (fun m => Ξ⁻¹.toEuclideanLin y - toEuclideanCLM_rect Ξ⁻¹ m)
        (0 - toEuclideanCLM_rect Ξ⁻¹) μ :=
      (hasFDerivAt_const (Ξ⁻¹.toEuclideanLin y) μ).sub (toEuclideanCLM_rect Ξ⁻¹).hasFDerivAt
    convert hd_sub using 1
    · funext m
      dsimp only [toEuclideanCLM_rect]
      simp only [LinearMap.coe_toContinuousLinearMap']
      rw [convTResponse_def, map_sub]
    · ext dμ; simp
  have hd_Xk (k : κ) : HasFDerivAt (fun m => convTClusterResponse ι m Ξ k y)
      (-((toEuclideanCLM_rect (eBlock (ι := ι) k)ᵀ).comp (toEuclideanCLM_rect Ξ⁻¹))) μ := by
    have hd_c := (toEuclideanCLM_rect (eBlock (ι := ι) k)ᵀ).hasFDerivAt.comp μ hd_X
    convert hd_c using 1
    · funext m; rw [convTClusterResponse_def]; rfl
    · ext dμ; simp
  have hd_sum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) => by
    have hd_w := hasFDerivAt_convTWeight_comp (hν k) (hd_Xk k)
    have hd_v := (toEuclideanCLM_rect (Ξ⁻¹ᵀ * eBlock (ι := ι) k)).hasFDerivAt.comp μ (hd_Xk k)
    exact hd_w.smul hd_v
  refine (hd_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun m => by
    simp [Finset.sum_apply, toEuclideanCLM_rect_apply])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dμ => ?_
  rw [Matrix.toEuclideanCLM_apply, hessMuMu_def]
  simp only [nclm_sum_apply, nclm_add_apply, nclm_smul_apply,
    nclm_smulRight_apply, Function.comp_apply,
    toEuclideanCLM_rect_apply, map_sum, map_sub, map_smul, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hinner : ⟪convTClusterResponse ι μ Ξ k y,
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin (Ξ⁻¹.toEuclideanLin dμ)⟫ =
      ⟪(Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y), dμ⟫ := by
    rw [inner_toEuclideanLin_left, Matrix.transpose_transpose, inner_toEuclideanLin_left]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hterm1 : (Ξ⁻¹ᵀ * eBlock (ι := ι) k *
      Matrix.vecMulVec (convTClusterResponse ι μ Ξ k y).ofLp
        (convTClusterResponse ι μ Ξ k y).ofLp *
      (eBlock (ι := ι) k)ᵀ * Ξ⁻¹).toEuclideanLin dμ =
      ⟪(Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y), dμ⟫ •
        (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y) := by
    simp only [Matrix.mul_assoc]
    rw [vecMulVec_mul, ← Matrix.mul_assoc _ _ (Matrix.vecMulVec _ _), mul_vecMulVec,
      Matrix.transpose_mul, Matrix.transpose_transpose, toEuclideanLin_vecMulVec]
  have hJ := eBlock_mul_transpose (ι := ι) k
  have hterm2 : (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹).toEuclideanLin dμ =
      (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin
        ((eBlock (ι := ι) k)ᵀ.toEuclideanLin (Ξ⁻¹.toEuclideanLin dμ)) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← hJ]
  have hsc : -2 * convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) ^ 2 /
        (ν k + Fintype.card (ι k)) *
      ⟪convTClusterResponse ι μ Ξ k y,
        -((eBlock (ι := ι) k)ᵀ.toEuclideanLin (Ξ⁻¹.toEuclideanLin dμ))⟫ =
      (2 * convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) ^ 2 /
        (ν k + Fintype.card (ι k))) *
      ⟪(Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y), dμ⟫ := by
    rw [inner_neg_right, hinner]
    ring
  simp only [nclm_comp_apply, nclm_neg_apply, toEuclideanCLM_rect_apply,
    innerSL_apply_apply, smul_eq_mul]
  rw [map_neg, hsc, hterm1, hterm2, smul_neg, smul_smul, sub_eq_add_neg, add_comm]

/-- Repaired cross-Hessian block $\nabla_{\mu\tilde{\Xi}'}$ (`thm:ScoreHess`, `Convolt.tex` line
987): corrects both the missing minus sign on term 1 and `A X_k' e_k'` $\to$ `X_k' e_k' A`. -/
theorem hasFDerivAt_scoreMu_xi
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun M => scoreMu ι μ M ν y) (hessMuXiCLM ι μ Ξ ν y) Ξ := by
  have heq : (fun M => scoreMu ι μ M ν y) = fun M =>
      ∑ k : κ, convTWeight ι (ν k) (convTClusterResponse ι μ M k y) •
        (linToEuclideanCLM M⁻¹ᵀ)
          (toEuclideanCLM_rect (eBlock (ι := ι) k) (convTClusterResponse ι μ M k y)) := by
    funext M
    rw [scoreMu_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [linToEuclideanCLM_apply, toEuclideanCLM_rect_apply, Matrix.toEuclideanLin,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [heq]
  have hd_AT : HasFDerivAt (fun M => linToEuclideanCLM M⁻¹ᵀ)
      ((linToEuclideanCLM (n := (k : κ) × ι k)).comp
        ((transposeCLM _ _).comp (-ContinuousLinearMap.mulLeftRight ℝ _ Ξ⁻¹ Ξ⁻¹))) Ξ :=
    (linToEuclideanCLM (n := (k : κ) × ι k)).hasFDerivAt.comp Ξ (hasFDerivAt_inv_transpose hΞ)
  have hd_sum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) => by
    have hd_Xk := hasFDerivAt_convTClusterResponse_xi k μ hΞ y
    have hd_w := hasFDerivAt_convTWeight_comp (hν k) hd_Xk
    have hd_eXk : HasFDerivAt
        (fun M => toEuclideanCLM_rect (eBlock (ι := ι) k) (convTClusterResponse ι μ M k y))
        ((toEuclideanCLM_rect (eBlock (ι := ι) k)).comp
          ((toEuclideanCLM_rect (eBlock (ι := ι) k)ᵀ).comp
            ((linVecCLM (y - μ)).comp (-ContinuousLinearMap.mulLeftRight ℝ _ Ξ⁻¹ Ξ⁻¹)))) Ξ :=
      (toEuclideanCLM_rect (eBlock (ι := ι) k)).hasFDerivAt.comp Ξ hd_Xk
    exact hd_w.smul (hd_AT.clm_apply hd_eXk)
  refine (hd_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun M => by
    simp [Finset.sum_apply])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun H => ?_
  rw [hessMuXiCLM_apply, hessMuXiApply_def]
  simp only [nclm_sum_apply, nclm_add_apply, nclm_smul_apply, nclm_comp_apply, nclm_flip_apply,
    nclm_smulRight_apply, nclm_neg_apply, nclm_mulLeftRight_apply, innerSL_apply_apply,
    linToEuclideanCLM_apply, toEuclideanCLM_rect_apply, transposeCLM_apply, linVecCLM_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hJ := eBlock_mul_transpose (ι := ι) k
  have hinner : -2 * (convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y)) ^ 2 /
        (ν k + Fintype.card (ι k)) *
      ⟪convTClusterResponse ι μ Ξ k y,
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin
          ((-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ))⟫ =
      (2 * (convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y)) ^ 2 /
        (ν k + Fintype.card (ι k))) *
        ((((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec
          (convTClusterResponse ι μ Ξ k y).ofLp (convTResponse ι μ Ξ y).ofLp)ᵀ * H).trace) := by
    have hlin : (eBlock (ι := ι) k)ᵀ.toEuclideanLin
          ((-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ)) =
        -(eBlock (ι := ι) k)ᵀ.toEuclideanLin
          ((Ξ⁻¹ * H).toEuclideanLin (convTResponse ι μ Ξ y)) := by
      rw [map_neg, LinearMap.neg_apply, map_neg]
      congr 2
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        convTResponse_def]
    rw [hlin, inner_neg_right, trace_transpose_eBlock_vecMulVec k Ξ⁻¹ H
      (convTClusterResponse ι μ Ξ k y) (convTResponse ι μ Ξ y)]
    ring
  have hterm1 : (-(Ξ⁻¹ * H * Ξ⁻¹))ᵀ.toEuclideanLin
      ((eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y)) =
      -((Ξ⁻¹ᵀ * Hᵀ * Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin
        (convTClusterResponse ι μ Ξ k y)) := by
    rw [Matrix.transpose_neg, map_neg, LinearMap.neg_apply, Matrix.transpose_mul,
      Matrix.transpose_mul]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hterm3 : Ξ⁻¹ᵀ.toEuclideanLin ((eBlock (ι := ι) k).toEuclideanLin
      ((eBlock (ι := ι) k)ᵀ.toEuclideanLin ((-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ)))) =
      -((Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹ * H).toEuclideanLin (convTResponse ι μ Ξ y)) := by
    simp only [map_neg, LinearMap.neg_apply]
    congr 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply, ← hJ,
      convTResponse_def]
  have hnorm : Ξ⁻¹ᵀ.toEuclideanLin
      ((eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y)) =
      (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  rw [hinner, hterm1, hterm3, hnorm, smul_add, smul_neg, smul_neg, neg_smul, sub_eq_add_neg]
  abel

/-- Vectorized Kronecker form of the repaired cross-Hessian `hessMuXiApply` (`Convolt.tex` line
987), using `Matrix.vecLinearEquiv` and `Matrix.kroneckerComm`. -/
theorem vec_hessMuXiApply_eq
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k))
    (H : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    (Matrix.replicateCol Unit (hessMuXiApply ι μ Ξ ν y H).ofLp).vec =
      hessMuXiMatrix ι μ Ξ ν y *ᵥ
        Matrix.vecLinearEquiv ℝ ((k : κ) × ι k) ((k : κ) × ι k) H := by
  rw [Matrix.coe_vecLinearEquiv]
  rw [hessMuXiApply_def, hessMuXiMatrix_def, Matrix.sum_mulVec]
  have hlhs : (Matrix.replicateCol Unit
      (∑ k : κ,
        (-convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) •
            (Ξ⁻¹ᵀ * Hᵀ * Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin
              (convTClusterResponse ι μ Ξ k y) +
          (2 * convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) ^ 2 /
            (ν k + Fintype.card (ι k)) *
            (((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec
              (convTClusterResponse ι μ Ξ k y).ofLp (convTResponse ι μ Ξ y).ofLp)ᵀ *
              H).trace) •
            (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y) -
          convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) •
            (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹ * H).toEuclideanLin
              (convTResponse ι μ Ξ y))).ofLp).vec =
      ∑ k : κ, (Matrix.replicateCol Unit
        (-convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) •
            (Ξ⁻¹ᵀ * Hᵀ * Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin
              (convTClusterResponse ι μ Ξ k y) +
          (2 * convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) ^ 2 /
            (ν k + Fintype.card (ι k)) *
            (((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec
              (convTClusterResponse ι μ Ξ k y).ofLp (convTResponse ι μ Ξ y).ofLp)ᵀ *
              H).trace) •
            (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (convTClusterResponse ι μ Ξ k y) -
          convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) •
            (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹ * H).toEuclideanLin
              (convTResponse ι μ Ξ y)).ofLp).vec := by
    ext ⟨_, i⟩
    simp [Matrix.vec, Matrix.replicateCol_apply, WithLp.ofLp_sum, Finset.sum_apply]
  rw [hlhs]
  refine Finset.sum_congr rfl fun k _ => ?_
  set X := convTResponse ι μ Ξ y
  set Xk := convTClusterResponse ι μ Ξ k y
  set Wk := convTWeight ι (ν k) Xk
  set uk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk
  set Mk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
  have h1 : ((Matrix.replicateRow Unit Xk.ofLp * (eBlock (ι := ι) k)ᵀ * Ξ⁻¹) ⊗ₖ Ξ⁻¹ᵀ *
      Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k)) *ᵥ H.vec =
      (Matrix.replicateCol Unit
        ((Ξ⁻¹ᵀ * Hᵀ * Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk).ofLp).vec := by
    rw [← Matrix.mulVec_mulVec, Matrix.kroneckerComm_mulVec_vec, Matrix.kronecker_mulVec_vec,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_replicateRow, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    change ((Ξ⁻¹ᵀ * Hᵀ * Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.replicateCol Unit Xk.ofLp).vec = _
    rw [mul_replicateCol]
    rfl
  have h2 : Matrix.vecMulVec (Matrix.replicateCol Unit uk.ofLp).vec Mk.vec *ᵥ H.vec =
      (Mkᵀ * H).trace • (Matrix.replicateCol Unit uk.ofLp).vec := by
    rw [Matrix.vecMulVec_mulVec, Matrix.vec_dotProduct_vec]
    ext ⟨_, p⟩
    simp [mul_comm]
  have h3 : (Matrix.replicateRow Unit X.ofLp ⊗ₖ (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹)) *ᵥ H.vec =
      (Matrix.replicateCol Unit
        ((Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹ * H).toEuclideanLin X).ofLp).vec := by
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_replicateRow]
    change ((Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹ * H) * Matrix.replicateCol Unit X.ofLp).vec = _
    rw [mul_replicateCol]
    rfl
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mul, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, h1, h2, h3, smul_smul]
  ext ⟨_, p⟩
  simp only [Matrix.vec, Matrix.replicateCol_apply]
  rfl

/-- Repaired cross-Hessian $\nabla_{\mu\nu_k}$ (`thm:ScoreHess`, `Convolt.tex` line 988):
the true derivative has only the single cluster-$k$ term, without the spurious $\sum_{k=1}^K$
sum. -/
theorem hasDerivAt_scoreMu_nu
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    let Xk := convTClusterResponse ι μ Ξ k y
    let Wk := convTWeight ι (ν k) Xk
    HasDerivAt (fun t => scoreMu ι μ Ξ (Function.update ν k t) y)
      (((1 / (ν k + Fintype.card (ι k))) * (Wk - Wk ^ 2)) •
        (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin Xk) (ν k) := by
  let xk := convTClusterResponse ι μ Ξ k y
  let term (j : κ) (r : ℝ) : EuclideanSpace ℝ ((k : κ) × ι k) :=
    convTWeight ι r (convTClusterResponse ι μ Ξ j y) •
      (Ξ⁻¹ᵀ * eBlock (ι := ι) j).toEuclideanLin (convTClusterResponse ι μ Ξ j y)
  have heq : (fun t => scoreMu ι μ Ξ (Function.update ν k t) y) =
      fun t => term k t + ∑ j ∈ Finset.univ.erase k, term j (ν j) := by
    funext t
    rw [scoreMu_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  have hd_k := (hasDerivAt_convTWeight_nu (hν k) xk).smul_const
    ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin xk)
  exact (hd_k.add_const (∑ j ∈ Finset.univ.erase k, term j (ν j))).congr_deriv (by
    change (1 / (ν k + Fintype.card (ι k)) * _) • _ = _
    rfl)

/-- Repaired Hessian block $\nabla_{\tilde{\Xi}\tilde{\Xi}'}$ (`thm:ScoreHess`, `Convolt.tex`
lines 989–990): corrects the flipped minus signs on $(A \otimes A') K_n$ and
$(X X_k' e_k' A \otimes A') K_n$. -/
theorem hasFDerivAt_scoreXi_xi
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    {Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasFDerivAt (fun M => scoreXi ι μ M ν y) (hessXiXiCLM ι μ Ξ ν y) Ξ := by
  have heq : (fun M => scoreXi ι μ M ν y) = fun M =>
      (∑ k : κ, convTWeight ι (ν k) (convTClusterResponse ι μ M k y) •
        (M⁻¹ᵀ * (JBlock (ι := ι) k *
          Matrix.vecMulVec (convTResponse ι μ M y).ofLp (convTResponse ι μ M y).ofLp))) -
        M⁻¹ᵀ := by
    funext M
    rw [scoreXi_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    refine congrArg (convTWeight ι (ν k) (convTClusterResponse ι μ M k y) • ·) ?_
    rw [convTClusterResponse_def]
    rw [eBlock_mul_vecMulVec_cluster, Matrix.mul_assoc]
  rw [heq]
  have hd_AT := hasFDerivAt_inv_transpose hΞ
  have hd_X := hasFDerivAt_convTResponse_xi μ hΞ y
  have hd_XX := hasFDerivAt_vecMulVec hd_X hd_X
  have hd_sum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) => by
    have hd_w := hasFDerivAt_convTWeight_comp (hν k) (hasFDerivAt_convTClusterResponse_xi k μ hΞ y)
    have hd_JXX := hd_XX.const_mul (JBlock (ι := ι) k)
    exact hd_w.smul (hd_AT.mul' hd_JXX)
  refine ((hd_sum.sub hd_AT).congr_of_eventuallyEq (Filter.Eventually.of_forall fun M => by
    simp [Finset.sum_apply])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun H => ?_
  rw [hessXiXiCLM_apply, hessXiXiApply_def]
  simp only [nclm_sub_apply, nclm_sum_apply, nclm_add_apply, nclm_smul_apply, nclm_comp_apply,
    nclm_neg_apply, nclm_smulRight_apply, nclm_mulLeftRight_apply, Pi.mul_apply,
    transposeCLM_apply, Matrix.transpose_neg]
  have hAT_H : -(Ξ⁻¹ * H * Ξ⁻¹)ᵀ = -(Ξ⁻¹ᵀ * Hᵀ * Ξ⁻¹ᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  have hsum_eq :
      ∑ k : κ,
        (convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) •
          (Ξ⁻¹ᵀ * (JBlock (ι := ι) k *
            (Matrix.vecMulVec (convTResponse ι μ Ξ y).ofLp
              ((-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ)).ofLp +
            Matrix.vecMulVec ((-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ)).ofLp
              (convTResponse ι μ Ξ y).ofLp)) +
          (-(Ξ⁻¹ * H * Ξ⁻¹)ᵀ * (JBlock (ι := ι) k *
            Matrix.vecMulVec (convTResponse ι μ Ξ y).ofLp (convTResponse ι μ Ξ y).ofLp))) +
        (-2 * convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y) ^ 2 /
            (ν k + Fintype.card (ι k)) *
          ⟪convTClusterResponse ι μ Ξ k y,
            (eBlock (ι := ι) k)ᵀ.toEuclideanLin
              ((-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ))⟫) •
          (Ξ⁻¹ᵀ * (JBlock (ι := ι) k *
            Matrix.vecMulVec (convTResponse ι μ Ξ y).ofLp (convTResponse ι μ Ξ y).ofLp))) =
      ∑ k : κ,
        let Xk := convTClusterResponse ι μ Ξ k y
        let Wk := convTWeight ι (ν k) Xk
        let Mk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k) *
          Matrix.vecMulVec Xk.ofLp (convTResponse ι μ Ξ y).ofLp
        (((2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (Mkᵀ * H).trace) • Mk -
          Wk • (Ξ⁻¹ᵀ * Hᵀ * Mk +
            Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹ * H *
              Matrix.vecMulVec (convTResponse ι μ Ξ y).ofLp (convTResponse ι μ Ξ y).ofLp +
            Mk * Hᵀ * Ξ⁻¹ᵀ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    set X := convTResponse ι μ Ξ y
    set Xk := convTClusterResponse ι μ Ξ k y
    set Wk := convTWeight ι (ν k) Xk
    set Mk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
    have hMk : Ξ⁻¹ᵀ * (JBlock (ι := ι) k * Matrix.vecMulVec X.ofLp X.ofLp) = Mk := by
      rw [← Matrix.mul_assoc, ← eBlock_mul_vecMulVec_cluster k Ξ⁻¹ X X,
        ← convTClusterResponse_def]
    have hdx : (-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ) =
        -((Ξ⁻¹ * H).toEuclideanLin X) := by
      rw [map_neg, LinearMap.neg_apply]
      congr 1
      dsimp only [X]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        convTResponse_def]
    have hinner : -2 * Wk ^ 2 / (ν k + Fintype.card (ι k)) *
        ⟪Xk, (eBlock (ι := ι) k)ᵀ.toEuclideanLin
          ((-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ))⟫ =
        (2 * Wk ^ 2 / (ν k + Fintype.card (ι k))) * (Mkᵀ * H).trace := by
      rw [hdx, map_neg, inner_neg_right,
        trace_transpose_eBlock_vecMulVec k Ξ⁻¹ H Xk X]
      ring
    have h1 : -(Ξ⁻¹ * H * Ξ⁻¹)ᵀ * (JBlock (ι := ι) k * Matrix.vecMulVec X.ofLp X.ofLp) =
        -(Ξ⁻¹ᵀ * Hᵀ * Mk) := by
      rw [Matrix.neg_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        ← Matrix.mul_assoc, ← hMk]
      simp only [Matrix.mul_assoc]
    have h2 : Ξ⁻¹ᵀ * (JBlock (ι := ι) k *
          Matrix.vecMulVec ((-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ)).ofLp X.ofLp) =
        -(Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹ * H * Matrix.vecMulVec X.ofLp X.ofLp) := by
      rw [hdx]
      have hneg_l : Matrix.vecMulVec (-((Ξ⁻¹ * H).toEuclideanLin X)).ofLp X.ofLp =
          -(Matrix.vecMulVec ((Ξ⁻¹ * H).toEuclideanLin X).ofLp X.ofLp) := by
        ext i j; simp [Matrix.vecMulVec_apply]
      rw [hneg_l, Matrix.mul_neg, Matrix.mul_neg, ← mul_vecMulVec]
      simp only [Matrix.mul_assoc]
    have h3 : Ξ⁻¹ᵀ * (JBlock (ι := ι) k *
          Matrix.vecMulVec X.ofLp ((-(Ξ⁻¹ * H * Ξ⁻¹)).toEuclideanLin (y - μ)).ofLp) =
        -(Mk * Hᵀ * Ξ⁻¹ᵀ) := by
      rw [hdx]
      have hneg_r : Matrix.vecMulVec X.ofLp (-((Ξ⁻¹ * H).toEuclideanLin X)).ofLp =
          -(Matrix.vecMulVec X.ofLp X.ofLp * Hᵀ * Ξ⁻¹ᵀ) := by
        rw [Matrix.mul_assoc, vecMulVec_mul, Matrix.transpose_mul]
        ext i j
        simp [Matrix.vecMulVec_apply]
      rw [hneg_r, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, ← hMk]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.mul_add, hMk, hinner, h1, h2, h3]
    simp only [neg_add, smul_neg, smul_add, sub_eq_add_neg]
    abel
  simp only [smul_eq_mul, nclm_prod_apply, IsBoundedBilinearMap.deriv_apply,
    linVecCLM_apply, nclm_comp_apply, nclm_neg_apply, nclm_mulLeftRight_apply, op_smul_eq_mul,
    innerSL_apply_apply, toEuclideanCLM_rect_apply]
  rw [hsum_eq, hAT_H, sub_neg_eq_add, add_comm]

/-- Vectorized Kronecker form of the repaired Hessian `hessXiXiApply` (`Convolt.tex` lines
989–990), using `Matrix.vecLinearEquiv` and `Matrix.kroneckerComm`. -/
theorem vec_hessXiXiApply_eq
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) (ν : κ → ℝ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k))
    (H : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ) :
    Matrix.vecLinearEquiv ℝ ((k : κ) × ι k) ((k : κ) × ι k) (hessXiXiApply ι μ Ξ ν y H) =
      hessXiXiMatrix ι μ Ξ ν y *ᵥ
        Matrix.vecLinearEquiv ℝ ((k : κ) × ι k) ((k : κ) × ι k) H := by
  rw [Matrix.coe_vecLinearEquiv]
  simp only [hessXiXiApply_def, hessXiXiMatrix_def,
    Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.vec_add, Matrix.vec_sum]
  congr 1
  · rw [← Matrix.mulVec_mulVec, Matrix.kroneckerComm_mulVec_vec, Matrix.kronecker_mulVec_vec]
  · refine Finset.sum_congr rfl fun k _ => ?_
    set X := convTResponse ι μ Ξ y
    set Xk := convTClusterResponse ι μ Ξ k y
    set Wk := convTWeight ι (ν k) Xk
    set Mk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp
    have h1 : Matrix.vecMulVec Mk.vec Mk.vec *ᵥ H.vec = (Mkᵀ * H).trace • Mk.vec := by
      rw [Matrix.vecMulVec_mulVec, Matrix.vec_dotProduct_vec]
      ext p
      simp [mul_comm]
    have h2 : ((Mkᵀ ⊗ₖ Ξ⁻¹ᵀ) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k)) *ᵥ H.vec =
        (Ξ⁻¹ᵀ * Hᵀ * Mk).vec := by
      rw [← Matrix.mulVec_mulVec, Matrix.kroneckerComm_mulVec_vec, Matrix.kronecker_mulVec_vec,
        Matrix.transpose_transpose]
    have h3 : (Matrix.vecMulVec X.ofLp X.ofLp ⊗ₖ (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹)) *ᵥ H.vec =
        (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹ * H * Matrix.vecMulVec X.ofLp X.ofLp).vec := by
      rw [Matrix.kronecker_mulVec_vec]
      have hsym : (Matrix.vecMulVec X.ofLp X.ofLp)ᵀ = Matrix.vecMulVec X.ofLp X.ofLp := by
        ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
      rw [hsym]
    have h4 : ((Ξ⁻¹ ⊗ₖ Mk) * Matrix.kroneckerComm ℝ ((k : κ) × ι k) ((k : κ) × ι k)) *ᵥ H.vec =
        (Mk * Hᵀ * Ξ⁻¹ᵀ).vec := by
      rw [← Matrix.mulVec_mulVec, Matrix.kroneckerComm_mulVec_vec, Matrix.kronecker_mulVec_vec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, h1, h2, h3, h4, Matrix.vec_sub, Matrix.vec_smul, Matrix.vec_smul,
      Matrix.vec_add, Matrix.vec_add, smul_smul]

/-- Hessian block $\nabla_{\tilde{\Xi}\nu_k}$ (`thm:ScoreHess`, `Convolt.tex` line 991). -/
theorem hasDerivAt_scoreXi_nu
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    let X := convTResponse ι μ Ξ y
    let Xk := convTClusterResponse ι μ Ξ k y
    let Wk := convTWeight ι (ν k) Xk
    HasDerivAt (fun t => scoreXi ι μ Ξ (Function.update ν k t) y)
      (((1 / (ν k + Fintype.card (ι k))) * (Wk - Wk ^ 2)) •
        ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec Xk.ofLp X.ofLp)) (ν k) := by
  let x := convTResponse ι μ Ξ y
  let xk := convTClusterResponse ι μ Ξ k y
  let term (j : κ) (r : ℝ) :=
    convTWeight ι r (convTClusterResponse ι μ Ξ j y) •
      ((Ξ⁻¹ᵀ * eBlock (ι := ι) j) *
        Matrix.vecMulVec (convTClusterResponse ι μ Ξ j y).ofLp x.ofLp)
  have heq : (fun t => scoreXi ι μ Ξ (Function.update ν k t) y) =
      fun t => (term k t + ∑ j ∈ Finset.univ.erase k, term j (ν j)) - Ξ⁻¹ᵀ := by
    funext t
    rw [scoreXi_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      Function.update_self]
    congr 2
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  have hd_k := (hasDerivAt_convTWeight_nu (hν k) xk).smul_const
    ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec xk.ofLp x.ofLp)
  exact ((hd_k.add_const (∑ j ∈ Finset.univ.erase k, term j (ν j))).sub_const Ξ⁻¹ᵀ).congr_deriv
    (by rfl)

/-- Diagonal Hessian block $\nabla_{\nu_k \nu_k}$ (`thm:ScoreHess`, `Convolt.tex` line 992). -/
theorem hasDerivAt_scoreNu_nu_same
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    let nk : ℝ := Fintype.card (ι k)
    let Wk := convTWeight ι (ν k) (convTClusterResponse ι μ Ξ k y)
    HasDerivAt (fun t => scoreNu ι μ Ξ (Function.update ν k t) y k)
      ((1 / 4 : ℝ) * Real.polygamma 1 ((ν k + nk) / 2) -
        (1 / 4 : ℝ) * Real.polygamma 1 (ν k / 2) +
        1 / (2 * ν k) + (1 / (2 * (ν k + nk))) * (Wk ^ 2 - 2 * Wk)) (ν k) := by
  let xk := convTClusterResponse ι μ Ξ k y
  let q := ‖xk‖ ^ 2
  let nk : ℝ := Fintype.card (ι k)
  have heq : (fun t => scoreNu ι μ Ξ (Function.update ν k t) y k) =
      fun t => (1 / 2 : ℝ) * (Real.digamma ((t + nk) / 2) - Real.digamma (t / 2) + 1 -
        convTWeight ι t xk - Real.log (1 + q / t)) := by
    funext t
    rw [scoreNu_def, Function.update_self]
  rw [heq]
  have hνk := hν k
  have hdig {z : ℝ} (hz : 0 < z) : HasDerivAt Real.digamma (Real.polygamma 1 z) z := by
    have hreg : ∀ m : ℕ, z + m ≠ 0 := fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd := (Real.differentiableAt_polygamma 0 hreg).hasDerivAt
    have hp0 : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
    rw [hp0, ← Real.polygamma_one] at hd
    exact hd
  have hD1 : HasDerivAt (fun t : ℝ => Real.digamma ((t + nk) / 2))
      (Real.polygamma 1 ((ν k + nk) / 2) * (1 / 2)) (ν k) := by
    have hlin : HasDerivAt (fun t : ℝ => (t + nk) / 2) (1 / 2) (ν k) := by
      simpa using ((hasDerivAt_id (ν k)).add_const nk).div_const 2
    exact (hdig (by positivity)).comp (ν k) hlin
  have hD2 : HasDerivAt (fun t : ℝ => Real.digamma (t / 2))
      (Real.polygamma 1 (ν k / 2) * (1 / 2)) (ν k) := by
    have hlin : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) (ν k) := by
      simpa using (hasDerivAt_id (ν k)).div_const 2
    exact (hdig (by positivity)).comp (ν k) hlin
  have hlogq : HasDerivAt (fun t : ℝ => Real.log (1 + q / t))
      ((-q / ν k ^ 2) / (1 + q / ν k)) (ν k) := by
    have hq_pos : 0 < 1 + q / ν k := by positivity
    have hdiv : HasDerivAt (fun t : ℝ => 1 + q / t) (-q / ν k ^ 2) (ν k) := by
      have hd := (hasDerivAt_const (ν k) q).div (hasDerivAt_id (ν k)) hνk.ne'
      convert (hasDerivAt_const (ν k) (1 : ℝ)).add hd using 1
      · rfl
      · simp only [id_eq]; ring
    exact (hdiv.log hq_pos.ne').congr_deriv (by ring)
  have hd_w := hasDerivAt_convTWeight_nu hνk xk
  have hd_all := ((((hD1.sub hD2).add_const (1 : ℝ)).sub hd_w).sub
    hlogq).const_mul (1 / 2 : ℝ)
  refine hd_all.congr_deriv ?_
  have hden : 0 < ν k + q := by positivity
  have hn : 0 < ν k + nk := by positivity
  have hfrac : 1 + q / ν k = (ν k + q) / ν k := by field_simp
  change (1 / 2 : ℝ) * (Real.polygamma 1 ((ν k + nk) / 2) * (1 / 2) -
      Real.polygamma 1 (ν k / 2) * (1 / 2) -
      1 / (ν k + nk) * (convTWeight ι (ν k) xk - convTWeight ι (ν k) xk ^ 2) -
      (-q / ν k ^ 2 / (1 + q / ν k))) = _
  rw [convTWeight_def, hfrac]
  field_simp [hνk.ne', hden.ne', hn.ne']
  ring

/-- Off-diagonal Hessian block $\nabla_{\nu_k \nu_l} = 0$ for $k \neq l$ (`thm:ScoreHess`, line
993). -/
theorem hasDerivAt_scoreNu_nu_ne
    (μ : EuclideanSpace ℝ ((k : κ) × ι k))
    (Ξ : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ)
    (ν : κ → ℝ) {k l : κ} (hkl : k ≠ l)
    (y : EuclideanSpace ℝ ((k : κ) × ι k)) :
    HasDerivAt (fun t => scoreNu ι μ Ξ (Function.update ν l t) y k) 0 (ν l) := by
  have heq : (fun t => scoreNu ι μ Ξ (Function.update ν l t) y k) =
      fun _ => scoreNu ι μ Ξ ν y k := by
    funext t
    rw [scoreNu_def, scoreNu_def, Function.update_of_ne hkl]
  rw [heq]
  exact hasDerivAt_const (ν l) _

end Hessians

end Papers.arxiv_2404_00864

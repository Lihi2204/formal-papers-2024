module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Ramadan, Mihai Anitescu,
   "Dampening parameter distributional shifts under robust control and gain scheduling",
   arXiv:2411.16566 (v2), https://arxiv.org/abs/2411.16566. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Polytopic Difference Inclusions, Quadratic Stability, and Robust LQR

Formalization of Sections 2 and 3 of Ramadan and Anitescu,
*"Dampening parameter distributional shifts under robust control and gain scheduling"*
(`arXiv:2411.16566v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Polytopic uncertainty and gain-scheduling vertices** (`\label{assumption:diff inclusion}`,
  `\eqref{eq:diff inclusion}`, `\eqref{eq: ABs as jacobians}`): `PolytopicSystem`,
  `PolytopicSystem.uncertaintySet`, `PolytopicSystem.mem_uncertaintySet_iff`,
  `jacobianVertexSystem`, `jacobianVertexSystem_A_eq_of_hasFDerivAt`,
  `jacobianVertexSystem_B_eq_of_hasFDerivAt`.
- **Quadratic stability over polytopic hulls** (Amato et al. 1998, Theorem 1):
  `IsQuadraticallyStabilizing`, `quadratic_stability_convexHull`,
  `quadratic_stability_switching_tendsto_zero`.
- **Controllability-type Gramian and discrete Lyapunov equation**
  (`\eqref{eq:Sigma as state covariance}`, `\eqref{eq:Controllability Lyapunov}`,
  `\eqref{eq:cost Controllability type (i)}`): `vertexNoiseCov`, `vertexGramian`,
  `vertexGramian_eq_tsum`, `vertexGramian_lyapunov_eq`, `eq_vertexGramian_of_lyapunov_eq`,
  `posSemidef_vertexGramian`, `posDef_vertexGramian`, `vertexCost`, `vertexCost_eq_tsum`.
- **Schur complement LMI equivalences and Robust LQR program**
  (`\eqref{eq:Robust LQR problem controllability}`): `lyapunovLMI`,
  `posSemidef_lyapunovLMI_iff`, `posSemidef_lyapunovLMI_convexHull`,
  `isSchurStable_of_posSemidef_lyapunovLMI`,
  `isSchurStable_of_posSemidef_lyapunovLMI_of_isStabilizable`, `costEpigraphLMI`,
  `posSemidef_costEpigraphLMI_iff`, `RobustLQRSpec`, `IsValidRobustLQRSpec`, `RobustLQRPoint`,
  `RobustLQRPoint.gain`, `IsRobustLQRFeasible`, `robustLQRObjective`,
  `trace_mul_nonneg_of_posSemidef`, `trace_mul_le_trace_mul_of_le`,
  `closedLoopCost_le_robustLQRObjective`, `closedLoopCost_eq_robustLQRObjective`,
  `vertexGramian_le_of_posSemidef_lyapunovLMI`, `vertexCost_vertexGramian_le_robustLQRObjective`,
  and `exists_validRobustLQRSpec_and_feasible`.
-/

@[expose] public section

namespace Papers.arxiv_2411_16566

open Filter
open scoped Matrix MatrixOrder Topology

/-! ### Polytopic difference inclusions and gain-scheduling vertices -/

section PolytopicInclusion

/-- Discrete-time polytopic linear difference inclusion with `n` vertex pairs `(A_i, B_i)`
of state dimension `rx` and input dimension `ru`. -/
@[ext]
structure PolytopicSystem (rx ru n : ℕ) where
  /-- State matrices at the `n` vertices. -/
  A : Fin n → Matrix (Fin rx) (Fin rx) ℝ
  /-- Input matrices at the `n` vertices. -/
  B : Fin n → Matrix (Fin rx) (Fin ru) ℝ

/-- Polytopic parameter uncertainty set $\mathbb{C} = \mathrm{conv}\{(A_i, B_i)\}_{i=1}^n$. -/
def PolytopicSystem.uncertaintySet {rx ru n : ℕ} (sys : PolytopicSystem rx ru n) :
    Set (Matrix (Fin rx) (Fin rx) ℝ × Matrix (Fin rx) (Fin ru) ℝ) :=
  convexHull ℝ (Set.range fun i ↦ (sys.A i, sys.B i))

/-- Definitional unfolding of `PolytopicSystem.uncertaintySet`. -/
theorem PolytopicSystem.uncertaintySet_def {rx ru n : ℕ} (sys : PolytopicSystem rx ru n) :
    sys.uncertaintySet = convexHull ℝ (Set.range fun i ↦ (sys.A i, sys.B i)) := rfl

/-- Every vertex `(sys.A i, sys.B i)` belongs to `sys.uncertaintySet`. -/
@[simp]
theorem PolytopicSystem.mem_uncertaintySet_vertex {rx ru n : ℕ}
    (sys : PolytopicSystem rx ru n) (i : Fin n) :
    (sys.A i, sys.B i) ∈ sys.uncertaintySet :=
  subset_convexHull ℝ _ ⟨i, rfl⟩

/-- Characterization of membership in `sys.uncertaintySet` via convex combinations of the `n`
polytope vertices. -/
theorem PolytopicSystem.mem_uncertaintySet_iff {rx ru n : ℕ} {sys : PolytopicSystem rx ru n}
    {A : Matrix (Fin rx) (Fin rx) ℝ} {B : Matrix (Fin rx) (Fin ru) ℝ} :
    (A, B) ∈ sys.uncertaintySet ↔
      ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        A = ∑ i, w i • sys.A i ∧ B = ∑ i, w i • sys.B i := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [PolytopicSystem.uncertaintySet_def, mem_convexHull_iff_exists_fintype] at h
    obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := h
    choose g hg using hz
    let w' : Fin n → ℝ := fun j ↦ ∑ i : ι, if g i = j then w i else 0
    refine ⟨w', fun j ↦ Finset.sum_nonneg fun i _ ↦ ?_, ?_, ?_⟩
    · split_ifs
      · exact hw₀ i
      · exact le_rfl
    · calc (∑ j : Fin n, w' j)
          = ∑ i : ι, ∑ j : Fin n, (if g i = j then w i else 0) := Finset.sum_comm
        _ = ∑ i : ι, w i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp
        _ = 1 := hw₁
    · have hprod : ∑ j : Fin n, w' j • (sys.A j, sys.B j) = (A, B) := by
        calc (∑ j : Fin n, w' j • (sys.A j, sys.B j))
            = ∑ j : Fin n, ∑ i : ι, (if g i = j then w i else 0) • (sys.A j, sys.B j) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_smul]
          _ = ∑ i : ι, ∑ j : Fin n, (if g i = j then w i • (sys.A j, sys.B j) else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs <;> simp
          _ = ∑ i : ι, w i • (sys.A (g i), sys.B (g i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp
          _ = ∑ i : ι, w i • z i :=
              Finset.sum_congr rfl fun i _ ↦ by
                have hgi : (sys.A (g i), sys.B (g i)) = z i := hg i
                rw [hgi]
          _ = (A, B) := hsum
      have hfst := congrArg Prod.fst hprod
      have hsnd := congrArg Prod.snd hprod
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] at hfst hsnd
      exact ⟨hfst.symm, hsnd.symm⟩
  · rintro ⟨w, hw₀, hw₁, rfl, rfl⟩
    exact mem_convexHull_of_exists_fintype w (fun i : Fin n ↦ (sys.A i, sys.B i)) hw₀ hw₁
      (fun i ↦ ⟨i, rfl⟩)
      (Prod.ext (by simp only [Prod.fst_sum, Prod.smul_fst])
        (by simp only [Prod.snd_sum, Prod.smul_snd]))

/-- Gain-scheduling polytopic system formed by evaluating the state and input Jacobians of
`f : (Fin rx → ℝ) → (Fin ru → ℝ) → (Fin rx → ℝ)` at grid points `(xBar i, uBar i)`. -/
noncomputable def jacobianVertexSystem {rx ru n : ℕ}
    (f : (Fin rx → ℝ) → (Fin ru → ℝ) → (Fin rx → ℝ))
    (xBar : Fin n → (Fin rx → ℝ)) (uBar : Fin n → (Fin ru → ℝ)) :
    PolytopicSystem rx ru n where
  A i := LinearMap.toMatrix (Pi.basisFun ℝ (Fin rx)) (Pi.basisFun ℝ (Fin rx))
    (fderiv ℝ (fun x ↦ f x (uBar i)) (xBar i))
  B i := LinearMap.toMatrix (Pi.basisFun ℝ (Fin ru)) (Pi.basisFun ℝ (Fin rx))
    (fderiv ℝ (fun u ↦ f (xBar i) u) (uBar i))

/-- Definitional unfolding of the `i`-th state Jacobian vertex in `jacobianVertexSystem`. -/
theorem jacobianVertexSystem_A_def {rx ru n : ℕ}
    (f : (Fin rx → ℝ) → (Fin ru → ℝ) → (Fin rx → ℝ))
    (xBar : Fin n → (Fin rx → ℝ)) (uBar : Fin n → (Fin ru → ℝ)) (i : Fin n) :
    (jacobianVertexSystem f xBar uBar).A i =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin rx)) (Pi.basisFun ℝ (Fin rx))
        (fderiv ℝ (fun x ↦ f x (uBar i)) (xBar i)) := rfl

/-- Definitional unfolding of the `i`-th input Jacobian vertex in `jacobianVertexSystem`. -/
theorem jacobianVertexSystem_B_def {rx ru n : ℕ}
    (f : (Fin rx → ℝ) → (Fin ru → ℝ) → (Fin rx → ℝ))
    (xBar : Fin n → (Fin rx → ℝ)) (uBar : Fin n → (Fin ru → ℝ)) (i : Fin n) :
    (jacobianVertexSystem f xBar uBar).B i =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin ru)) (Pi.basisFun ℝ (Fin rx))
        (fderiv ℝ (fun u ↦ f (xBar i) u) (uBar i)) := rfl

/-- Evaluation lemma for `(jacobianVertexSystem f xBar uBar).A i`. -/
@[simp, grind =]
theorem jacobianVertexSystem_A_apply {rx ru n : ℕ}
    (f : (Fin rx → ℝ) → (Fin ru → ℝ) → (Fin rx → ℝ))
    (xBar : Fin n → (Fin rx → ℝ)) (uBar : Fin n → (Fin ru → ℝ)) (i : Fin n) :
    (jacobianVertexSystem f xBar uBar).A i =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin rx)) (Pi.basisFun ℝ (Fin rx))
        (fderiv ℝ (fun x ↦ f x (uBar i)) (xBar i)) := rfl

/-- Evaluation lemma for `(jacobianVertexSystem f xBar uBar).B i`. -/
@[simp, grind =]
theorem jacobianVertexSystem_B_apply {rx ru n : ℕ}
    (f : (Fin rx → ℝ) → (Fin ru → ℝ) → (Fin rx → ℝ))
    (xBar : Fin n → (Fin rx → ℝ)) (uBar : Fin n → (Fin ru → ℝ)) (i : Fin n) :
    (jacobianVertexSystem f xBar uBar).B i =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin ru)) (Pi.basisFun ℝ (Fin rx))
        (fderiv ℝ (fun u ↦ f (xBar i) u) (uBar i)) := rfl

/-- State Jacobian matrix formula at vertex `i` when `x ↦ f x (uBar i)` has Fréchet derivative
`f'` at `xBar i`. -/
theorem jacobianVertexSystem_A_eq_of_hasFDerivAt {rx ru n : ℕ}
    {f : (Fin rx → ℝ) → (Fin ru → ℝ) → (Fin rx → ℝ)}
    {xBar : Fin n → (Fin rx → ℝ)} {uBar : Fin n → (Fin ru → ℝ)} {i : Fin n}
    {f' : (Fin rx → ℝ) →L[ℝ] (Fin rx → ℝ)}
    (hf : HasFDerivAt (fun x ↦ f x (uBar i)) f' (xBar i)) :
    (jacobianVertexSystem f xBar uBar).A i =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin rx)) (Pi.basisFun ℝ (Fin rx)) f' := by
  simp [hf.fderiv]

/-- Input Jacobian matrix formula at vertex `i` when `u ↦ f (xBar i) u` has Fréchet derivative
`f'` at `uBar i`. -/
theorem jacobianVertexSystem_B_eq_of_hasFDerivAt {rx ru n : ℕ}
    {f : (Fin rx → ℝ) → (Fin ru → ℝ) → (Fin rx → ℝ)}
    {xBar : Fin n → (Fin rx → ℝ)} {uBar : Fin n → (Fin ru → ℝ)} {i : Fin n}
    {f' : (Fin ru → ℝ) →L[ℝ] (Fin rx → ℝ)}
    (hf : HasFDerivAt (fun u ↦ f (xBar i) u) f' (uBar i)) :
    (jacobianVertexSystem f xBar uBar).B i =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin ru)) (Pi.basisFun ℝ (Fin rx)) f' := by
  simp [hf.fderiv]

end PolytopicInclusion

/-! ### Quadratic stability over polytopic uncertainty sets -/

section QuadraticStability

private lemma quad_convex_comb_le {ι m k : Type*} [Fintype ι] [Finite m] [Fintype k]
    {w : ι → ℝ} (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    {M : Matrix k k ℝ} (hM : M.PosSemidef) (X : ι → Matrix m k ℝ) :
    (∑ i, w i • X i) * M * (∑ i, w i • X i)ᵀ ≤ ∑ i, w i • (X i * M * (X i)ᵀ) := by
  let hfin : Fintype m := Fintype.ofFinite m
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  let Y : Matrix m k ℝ := ∑ i, w i • X i
  have hMsymm : Mᵀ = M := (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq
  have hsymm : (∑ i, w i • (X i * M * (X i)ᵀ) - Y * M * Yᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hMsymm, Matrix.mul_assoc]
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMsymm,
        Matrix.mul_assoc]
  refine ⟨hsymm, fun v ↦ ?_⟩
  rw [star_trivial]
  let z : ι → (k → ℝ) := fun i ↦ (X i)ᵀ *ᵥ v
  let zBar : k → ℝ := Yᵀ *ᵥ v
  have hzBar : zBar = ∑ i, w i • z i := by
    dsimp only [zBar, Y, z]
    rw [Matrix.transpose_sum, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_smul, Matrix.smul_mulVec]
  have hquad_term : ∀ A : Matrix m k ℝ,
      v ⬝ᵥ ((A * M * Aᵀ) *ᵥ v) = (Aᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Aᵀ *ᵥ v)) := fun A ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hdiff_nonneg : ∀ i,
      0 ≤ z i ⬝ᵥ (M *ᵥ z i) - 2 * (zBar ⬝ᵥ (M *ᵥ z i)) + zBar ⬝ᵥ (M *ᵥ zBar) := by
    intro i
    have hpos := hM.dotProduct_mulVec_nonneg (z i - zBar)
    rw [star_trivial] at hpos
    have hcomm : z i ⬝ᵥ (M *ᵥ zBar) = zBar ⬝ᵥ (M *ᵥ z i) := by
      rw [dotProduct_comm zBar (M *ᵥ z i), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hMsymm]
    have hexp : (z i - zBar) ⬝ᵥ (M *ᵥ (z i - zBar)) =
        z i ⬝ᵥ (M *ᵥ z i) - 2 * (zBar ⬝ᵥ (M *ᵥ z i)) + zBar ⬝ᵥ (M *ᵥ zBar) := by
      rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcomm]
      ring
    linarith
  have hsum_nonneg :
      0 ≤ ∑ i, w i * (z i ⬝ᵥ (M *ᵥ z i) - 2 * (zBar ⬝ᵥ (M *ᵥ z i)) +
        zBar ⬝ᵥ (M *ᵥ zBar)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw₀ i) (hdiff_nonneg i)
  have hsum_eq :
      (∑ i, w i * (z i ⬝ᵥ (M *ᵥ z i) - 2 * (zBar ⬝ᵥ (M *ᵥ z i)) +
        zBar ⬝ᵥ (M *ᵥ zBar))) =
        (∑ i, w i * (z i ⬝ᵥ (M *ᵥ z i))) - zBar ⬝ᵥ (M *ᵥ zBar) := by
    have h1 : (∑ i, w i * (2 * (zBar ⬝ᵥ (M *ᵥ z i)))) =
        2 * (zBar ⬝ᵥ (M *ᵥ zBar)) := by
      calc (∑ i, w i * (2 * (zBar ⬝ᵥ (M *ᵥ z i))))
          = 2 * ∑ i, zBar ⬝ᵥ (w i • (M *ᵥ z i)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul]
            ring
        _ = 2 * (zBar ⬝ᵥ (M *ᵥ ∑ i, w i • z i)) := by
            congr 1
            rw [← dotProduct_sum]
            refine congrArg (dotProduct zBar) ?_
            calc (∑ i, w i • (M *ᵥ z i))
                = ∑ i, M *ᵥ (w i • z i) :=
                  Finset.sum_congr rfl fun i _ ↦ (Matrix.mulVec_smul M (w i) (z i)).symm
              _ = M *ᵥ ∑ i, w i • z i := (Matrix.mulVec_sum M Finset.univ (fun i ↦ w i • z i)).symm
        _ = 2 * (zBar ⬝ᵥ (M *ᵥ zBar)) := by rw [← hzBar]
    have h2 : (∑ i, w i * (zBar ⬝ᵥ (M *ᵥ zBar))) = zBar ⬝ᵥ (M *ᵥ zBar) := by
      rw [← Finset.sum_mul, hw₁, one_mul]
    calc (∑ i, w i * (z i ⬝ᵥ (M *ᵥ z i) - 2 * (zBar ⬝ᵥ (M *ᵥ z i)) +
            zBar ⬝ᵥ (M *ᵥ zBar)))
        = (∑ i, w i * (z i ⬝ᵥ (M *ᵥ z i))) -
            (∑ i, w i * (2 * (zBar ⬝ᵥ (M *ᵥ z i)))) +
            (∑ i, w i * (zBar ⬝ᵥ (M *ᵥ zBar))) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ i, w i * (z i ⬝ᵥ (M *ᵥ z i))) - zBar ⬝ᵥ (M *ᵥ zBar) := by
          rw [h1, h2]; ring
  have hform : v ⬝ᵥ ((∑ i, w i • (X i * M * (X i)ᵀ) - Y * M * Yᵀ) *ᵥ v) =
      (∑ i, w i * (z i ⬝ᵥ (M *ᵥ z i))) - zBar ⬝ᵥ (M *ᵥ zBar) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad_term (X i)]
    · exact hquad_term Y
  dsimp only [Y] at hform
  linarith

/-- State-feedback gain `K` **quadratically stabilizes** the polytopic system `sys` with
common quadratic Lyapunov matrix `P ≻ 0` and decay margin `M ≻ 0` if
`(A_i + B_i K)ᵀ P (A_i + B_i K) ≤ P - M` for all vertices `i`. -/
def IsQuadraticallyStabilizing {rx ru n : ℕ} (sys : PolytopicSystem rx ru n)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (P M : Matrix (Fin rx) (Fin rx) ℝ) : Prop :=
  P.PosDef ∧ M.PosDef ∧
    ∀ i : Fin n, (sys.A i + sys.B i * K)ᵀ * P * (sys.A i + sys.B i * K) ≤ P - M

/-- Definitional unfolding of `IsQuadraticallyStabilizing`. -/
theorem isQuadraticallyStabilizing_def {rx ru n : ℕ} (sys : PolytopicSystem rx ru n)
    (K : Matrix (Fin ru) (Fin rx) ℝ) (P M : Matrix (Fin rx) (Fin rx) ℝ) :
    IsQuadraticallyStabilizing sys K P M =
      (P.PosDef ∧ M.PosDef ∧
        ∀ i : Fin n, (sys.A i + sys.B i * K)ᵀ * P * (sys.A i + sys.B i * K) ≤ P - M) := rfl

/-- Characterization of `IsQuadraticallyStabilizing`. -/
@[simp, grind =]
theorem isQuadraticallyStabilizing_iff {rx ru n : ℕ} {sys : PolytopicSystem rx ru n}
    {K : Matrix (Fin ru) (Fin rx) ℝ} {P M : Matrix (Fin rx) (Fin rx) ℝ} :
    IsQuadraticallyStabilizing sys K P M ↔
      P.PosDef ∧ M.PosDef ∧
        ∀ i : Fin n, (sys.A i + sys.B i * K)ᵀ * P * (sys.A i + sys.B i * K) ≤ P - M :=
  Iff.rfl

/-- **Quadratic Stability Theorem** (Amato et al. 1998, Theorem 1): if `K` quadratically
stabilizes `sys` with `(P, M)`, then every `(A, B) ∈ sys.uncertaintySet` satisfies the same
Lyapunov contraction `(A + B K)ᵀ P (A + B K) ≤ P - M` and closed-loop Schur stability
`(A + B K).IsSchurStable`. -/
theorem quadratic_stability_convexHull {rx ru n : ℕ} {sys : PolytopicSystem rx ru n}
    {K : Matrix (Fin ru) (Fin rx) ℝ} {P M : Matrix (Fin rx) (Fin rx) ℝ}
    (hstab : IsQuadraticallyStabilizing sys K P M)
    {A : Matrix (Fin rx) (Fin rx) ℝ} {B : Matrix (Fin rx) (Fin ru) ℝ}
    (hAB : (A, B) ∈ sys.uncertaintySet) :
    (A + B * K)ᵀ * P * (A + B * K) ≤ P - M ∧ (A + B * K).IsSchurStable := by
  obtain ⟨hP, hM, hvert⟩ := isQuadraticallyStabilizing_iff.mp hstab
  obtain ⟨w, hw₀, hw₁, rfl, rfl⟩ := PolytopicSystem.mem_uncertaintySet_iff.mp hAB
  let C : Fin n → Matrix (Fin rx) (Fin rx) ℝ := fun i ↦ sys.A i + sys.B i * K
  have hCsum : (∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K = ∑ i, w i • C i := by
    rw [Matrix.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, ← smul_add]
  have hconv := quad_convex_comb_le hw₀ hw₁ hP.posSemidef (fun i ↦ (C i)ᵀ)
  have hconv' :
      ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K)ᵀ * P *
          ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K) ≤
        ∑ i, w i • ((C i)ᵀ * P * C i) := by
    rw [hCsum]
    simpa [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_transpose] using hconv
  have hbound : ∑ i, w i • ((C i)ᵀ * P * C i) ≤ P - M := by
    rw [Matrix.le_iff]
    have hpm : ∑ i, w i • (P - M) = P - M := by
      rw [← Finset.sum_smul, hw₁, one_smul]
    have hsub : P - M - ∑ i, w i • ((C i)ᵀ * P * C i) =
        ∑ i, w i • (P - M - (C i)ᵀ * P * C i) := by
      calc P - M - ∑ i, w i • ((C i)ᵀ * P * C i)
          = ∑ i, w i • (P - M) - ∑ i, w i • ((C i)ᵀ * P * C i) := by rw [hpm]
        _ = ∑ i, (w i • (P - M) - w i • ((C i)ᵀ * P * C i)) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = ∑ i, w i • (P - M - (C i)ᵀ * P * C i) :=
            Finset.sum_congr rfl fun i _ ↦ (smul_sub (w i) (P - M) ((C i)ᵀ * P * C i)).symm
    rw [hsub]
    exact Matrix.posSemidef_sum Finset.univ fun i _ ↦
      (Matrix.le_iff.mp (hvert i)).smul (hw₀ i)
  have hlyap :
      ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K)ᵀ * P *
          ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K) ≤ P - M :=
    hconv'.trans hbound
  refine ⟨hlyap, ?_⟩
  let Acl : Matrix (Fin rx) (Fin rx) ℝ :=
    (∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K
  have hsub_stein : (Matrix.steinLinearMap Acl P - M).PosSemidef := by
    have hle := Matrix.le_iff.mp hlyap
    have heq : P - M - Aclᵀ * P * Acl = Matrix.steinLinearMap Acl P - M := by
      rw [Matrix.steinLinearMap_apply]
      abel
    rwa [heq] at hle
  have hstein_pos : (Matrix.steinLinearMap Acl P).PosDef :=
    Matrix.posDef_of_posDef_of_posSemidef_sub hM hsub_stein
  exact Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
    ⟨P, Matrix.steinLinearMap Acl P, hP, hstein_pos, rfl⟩

/-- Arbitrary switching stability for polytopic difference inclusions: if `K` quadratically
stabilizes `sys`, then every switched trajectory `x (k + 1) = (F k + G k * K) *ᵥ x k` with
`(F k, G k) ∈ sys.uncertaintySet` converges to `0`. -/
theorem quadratic_stability_switching_tendsto_zero {rx ru n : ℕ} {sys : PolytopicSystem rx ru n}
    {K : Matrix (Fin ru) (Fin rx) ℝ} {P M : Matrix (Fin rx) (Fin rx) ℝ}
    (hstab : IsQuadraticallyStabilizing sys K P M)
    {F : ℕ → Matrix (Fin rx) (Fin rx) ℝ} {G : ℕ → Matrix (Fin rx) (Fin ru) ℝ}
    (hFG : ∀ k : ℕ, (F k, G k) ∈ sys.uncertaintySet)
    {x : ℕ → (Fin rx → ℝ)} (hx : ∀ k : ℕ, x (k + 1) = (F k + G k * K) *ᵥ x k) :
    Tendsto x atTop (𝓝 0) := by
  by_cases hrx : rx = 0
  · subst hrx
    exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim 0 (x k)
  · obtain ⟨hP, hM, -⟩ := isQuadraticallyStabilizing_iff.mp hstab
    let hne : Nonempty (Fin rx) := ⟨⟨0, Nat.pos_of_ne_zero hrx⟩⟩
    have hnorm_sq : ∀ y : Fin rx → ℝ,
        ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin rx))‖ ^ 2 = y ⬝ᵥ y := fun y ↦ by
      simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y)
    obtain ⟨α, β, hα_pos, hβ_pos, hP_bds⟩ :=
      TauCeti.exists_uniform_quadratic_bounds
        (X := Unit) (fun _ ↦ P) continuous_const fun _ ↦ hP
    obtain ⟨μ, _, hμ_pos, _, hM_bds⟩ :=
      TauCeti.exists_uniform_quadratic_bounds
        (X := Unit) (fun _ ↦ M) continuous_const fun _ ↦ hM
    have hα : ∀ y : Fin rx → ℝ, α * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P *ᵥ y) := fun y ↦ by
      simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 y)).1
    have hβ : ∀ y : Fin rx → ℝ, y ⬝ᵥ (P *ᵥ y) ≤ β * (y ⬝ᵥ y) := fun y ↦ by
      simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hP_bds () (WithLp.toLp 2 y)).2
    have hμ : ∀ y : Fin rx → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y) := fun y ↦ by
      simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hM_bds () (WithLp.toLp 2 y)).1
    let r : ℝ := 1 - μ / β
    have hstep : ∀ (k : ℕ) (y : Fin rx → ℝ),
        ((F k + G k * K) *ᵥ y) ⬝ᵥ (P *ᵥ ((F k + G k * K) *ᵥ y)) ≤
          r * (y ⬝ᵥ (P *ᵥ y)) := by
      intro k y
      let Ck : Matrix (Fin rx) (Fin rx) ℝ := F k + G k * K
      have hle := Matrix.le_iff.mp (quadratic_stability_convexHull hstab (hFG k)).1
      have hquad := hle.dotProduct_mulVec_nonneg y
      rw [star_trivial] at hquad
      have hconj : (Ck *ᵥ y) ⬝ᵥ (P *ᵥ (Ck *ᵥ y)) = y ⬝ᵥ ((Ckᵀ * P * Ck) *ᵥ y) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec y Ckᵀ (P *ᵥ (Ck *ᵥ y)), Matrix.vecMul_transpose]
      have hident : y ⬝ᵥ ((P - M - Ckᵀ * P * Ck) *ᵥ y) =
          y ⬝ᵥ (P *ᵥ y) - y ⬝ᵥ (M *ᵥ y) - (Ck *ᵥ y) ⬝ᵥ (P *ᵥ (Ck *ᵥ y)) := by
        rw [Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, ← hconj]
      have hmul : (μ / β) * (y ⬝ᵥ (P *ᵥ y)) ≤ y ⬝ᵥ (M *ᵥ y) := by
        have h1 := mul_le_mul_of_nonneg_left (hβ y) (div_nonneg hμ_pos.le hβ_pos.le)
        have hcancel : (μ / β) * (β * (y ⬝ᵥ y)) = μ * (y ⬝ᵥ y) := by
          field_simp [hβ_pos.ne']
        exact h1.trans (hcancel ▸ hμ y)
      dsimp only [r]
      linarith
    have hr_nonneg : 0 ≤ r := by
      obtain ⟨i₀⟩ := hne
      let e : Fin rx → ℝ := Pi.single i₀ 1
      have h0 : 0 ≤ ((F 0 + G 0 * K) *ᵥ e) ⬝ᵥ (P *ᵥ ((F 0 + G 0 * K) *ᵥ e)) := by
        simpa using hP.posSemidef.dotProduct_mulVec_nonneg ((F 0 + G 0 * K) *ᵥ e)
      have he_pos : 0 < e ⬝ᵥ (P *ᵥ e) := by
        simpa using hP.dotProduct_mulVec_pos
          (fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e] using congr_fun h0 i₀))
      exact nonneg_of_mul_nonneg_left (h0.trans (hstep 0 e)) he_pos
    have hr_lt_one : r < 1 := by dsimp only [r]; linarith [div_pos hμ_pos hβ_pos]
    have horbit : ∀ k : ℕ, x k ⬝ᵥ (P *ᵥ x k) ≤ r ^ k * (x 0 ⬝ᵥ (P *ᵥ x 0)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hx k, pow_succ']
        calc ((F k + G k * K) *ᵥ x k) ⬝ᵥ (P *ᵥ ((F k + G k * K) *ᵥ x k))
            ≤ r * (x k ⬝ᵥ (P *ᵥ x k)) := hstep k (x k)
          _ ≤ r * (r ^ k * (x 0 ⬝ᵥ (P *ᵥ x 0))) := mul_le_mul_of_nonneg_left ih hr_nonneg
          _ = (r * r ^ k) * (x 0 ⬝ᵥ (P *ᵥ x 0)) := (mul_assoc _ _ _).symm
    let c₀ : ℝ := (β / α) * (x 0 ⬝ᵥ x 0)
    have hdot_le : ∀ k : ℕ, x k ⬝ᵥ x k ≤ c₀ * r ^ k := fun k ↦ by
      have hhigh := (horbit k).trans
        (mul_le_mul_of_nonneg_left (hβ (x 0)) (pow_nonneg hr_nonneg k))
      have hcomb : α * (x k ⬝ᵥ x k) ≤ r ^ k * (β * (x 0 ⬝ᵥ x 0)) :=
        (hα (x k)).trans hhigh
      have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hα_pos.le)
      have hleft : α⁻¹ * (α * (x k ⬝ᵥ x k)) = x k ⬝ᵥ x k := by field_simp [hα_pos.ne']
      have hright : α⁻¹ * (r ^ k * (β * (x 0 ⬝ᵥ x 0))) = c₀ * r ^ k := by
        dsimp only [c₀]
        field_simp [hα_pos.ne']
      rwa [hleft, hright] at hdiv
    rw [tendsto_pi_nhds]
    intro i
    have hrhs_tendsto : Tendsto (fun k : ℕ ↦ c₀ * r ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).const_mul c₀
    have hsq_tendsto : Tendsto (fun k : ℕ ↦ (x k i) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hrhs_tendsto
      have hi_le : (x k i) ^ 2 ≤ x k ⬝ᵥ x k := by
        simp only [dotProduct, sq]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
      exact hi_le.trans (hdot_le k)
    have hsqrt : Tendsto (fun k : ℕ ↦ √((x k i) ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    have habs : Tendsto (fun k : ℕ ↦ |x k i|) atTop (𝓝 0) := by
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k ↦ Real.sqrt_sq_eq_abs _
    simpa [Pi.zero_apply] using
      (tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs))

end QuadraticStability

/-! ### Controllability-type Gramian and discrete Lyapunov equation -/

section ControllabilityGramian

/-- Additive closed-loop state noise covariance `B * V * Bᵀ + W`. -/
def vertexNoiseCov {rx ru : ℕ} (B : Matrix (Fin rx) (Fin ru) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ) (W : Matrix (Fin rx) (Fin rx) ℝ) :
    Matrix (Fin rx) (Fin rx) ℝ :=
  B * V * Bᵀ + W

/-- Definitional unfolding of `vertexNoiseCov`. -/
theorem vertexNoiseCov_def {rx ru : ℕ} (B : Matrix (Fin rx) (Fin ru) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ) (W : Matrix (Fin rx) (Fin rx) ℝ) :
    vertexNoiseCov B V W = B * V * Bᵀ + W := rfl

/-- Evaluation equation for `vertexNoiseCov`. -/
@[simp, grind =]
theorem vertexNoiseCov_eq {rx ru : ℕ} (B : Matrix (Fin rx) (Fin ru) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ) (W : Matrix (Fin rx) (Fin rx) ℝ) :
    vertexNoiseCov B V W = B * V * Bᵀ + W := rfl

/-- Symmetry of `vertexNoiseCov B V W` when `V` and `W` are symmetric. -/
theorem isSymm_vertexNoiseCov {rx ru : ℕ} (B : Matrix (Fin rx) (Fin ru) ℝ)
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W : Matrix (Fin rx) (Fin rx) ℝ}
    (hV : V.IsSymm) (hW : W.IsSymm) :
    (vertexNoiseCov B V W).IsSymm := by
  rw [vertexNoiseCov_eq, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hV.eq, hW.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `vertexNoiseCov B V W` when `V` and `W` are positive
semidefinite. -/
theorem posSemidef_vertexNoiseCov {rx ru : ℕ} (B : Matrix (Fin rx) (Fin ru) ℝ)
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W : Matrix (Fin rx) (Fin rx) ℝ}
    (hV : V.PosSemidef) (hW : W.PosSemidef) :
    (vertexNoiseCov B V W).PosSemidef := by
  rw [vertexNoiseCov_eq]
  have hBVB : (B * V * Bᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.mul_mul_conjTranspose_same B
  exact hBVB.add hW

/-- Positive definiteness of `vertexNoiseCov B V W` when `V` is positive semidefinite and
`W` is positive definite. -/
theorem posDef_vertexNoiseCov {rx ru : ℕ} (B : Matrix (Fin rx) (Fin ru) ℝ)
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W : Matrix (Fin rx) (Fin rx) ℝ}
    (hV : V.PosSemidef) (hW : W.PosDef) :
    (vertexNoiseCov B V W).PosDef := by
  rw [vertexNoiseCov_eq, add_comm]
  have hBVB : (B * V * Bᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.mul_mul_conjTranspose_same B
  exact hW.add_posSemidef hBVB

/-- Controllability-type Gramian (steady-state covariance) for vertex `(A, B)` under feedback
gain `K`, input noise covariance `V`, and process noise covariance `W`. -/
noncomputable def vertexGramian {rx ru : ℕ} (A : Matrix (Fin rx) (Fin rx) ℝ)
    (B : Matrix (Fin rx) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ) (W : Matrix (Fin rx) (Fin rx) ℝ) :
    Matrix (Fin rx) (Fin rx) ℝ :=
  Matrix.steinSeries (A + B * K)ᵀ (vertexNoiseCov B V W)

/-- Definitional unfolding of `vertexGramian`. -/
theorem vertexGramian_def {rx ru : ℕ} (A : Matrix (Fin rx) (Fin rx) ℝ)
    (B : Matrix (Fin rx) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ) (W : Matrix (Fin rx) (Fin rx) ℝ) :
    vertexGramian A B K V W = Matrix.steinSeries (A + B * K)ᵀ (vertexNoiseCov B V W) := rfl

/-- Infinite series expansion of `vertexGramian` (`\eqref{eq:Sigma as state covariance}`). -/
theorem vertexGramian_eq_tsum {rx ru : ℕ} (A : Matrix (Fin rx) (Fin rx) ℝ)
    (B : Matrix (Fin rx) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    (V : Matrix (Fin ru) (Fin ru) ℝ) (W : Matrix (Fin rx) (Fin rx) ℝ) :
    vertexGramian A B K V W =
      ∑' k : ℕ, (A + B * K) ^ k * (B * V * Bᵀ + W) * ((A + B * K)ᵀ) ^ k := by
  rw [vertexGramian_def, Matrix.steinSeries_def, vertexNoiseCov_eq, Matrix.transpose_transpose]

/-- Discrete Lyapunov equation satisfied by `vertexGramian` (`\eqref{eq:Controllability Lyapunov}`)
when `A + B * K` is Schur stable. -/
theorem vertexGramian_lyapunov_eq {rx ru : ℕ} {A : Matrix (Fin rx) (Fin rx) ℝ}
    {B : Matrix (Fin rx) (Fin ru) ℝ} {K : Matrix (Fin ru) (Fin rx) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W : Matrix (Fin rx) (Fin rx) ℝ}
    (hK : (A + B * K).IsSchurStable) :
    let «Σ» := vertexGramian A B K V W
    «Σ» = (A + B * K) * «Σ» * (A + B * K)ᵀ + B * V * Bᵀ + W := by
  intro «Σ»
  have hstein := hK.transpose.steinLinearMap_steinSeries (vertexNoiseCov B V W)
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, ← vertexGramian_def,
    vertexNoiseCov_eq] at hstein
  have heq : «Σ» = (A + B * K) * «Σ» * (A + B * K)ᵀ + (B * V * Bᵀ + W) :=
    eq_add_of_sub_eq' hstein
  simpa [add_assoc] using heq

/-- Uniqueness of the discrete Lyapunov solution `vertexGramian` when `A + B * K` is Schur
stable. -/
theorem eq_vertexGramian_of_lyapunov_eq {rx ru : ℕ} {A : Matrix (Fin rx) (Fin rx) ℝ}
    {B : Matrix (Fin rx) (Fin ru) ℝ} {K : Matrix (Fin ru) (Fin rx) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W «Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    (hK : (A + B * K).IsSchurStable)
    (hSigma : «Σ» = (A + B * K) * «Σ» * (A + B * K)ᵀ + B * V * Bᵀ + W) :
    «Σ» = vertexGramian A B K V W := by
  rw [vertexGramian_def]
  refine hK.transpose.eq_steinSeries_of_steinLinearMap_eq ?_
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, vertexNoiseCov_eq]
  nth_rw 1 [hSigma]
  abel

/-- Symmetry of `vertexGramian` when `A + B * K` is Schur stable and `V, W` are symmetric. -/
theorem isSymm_vertexGramian {rx ru : ℕ} {A : Matrix (Fin rx) (Fin rx) ℝ}
    {B : Matrix (Fin rx) (Fin ru) ℝ} {K : Matrix (Fin ru) (Fin rx) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W : Matrix (Fin rx) (Fin rx) ℝ}
    (hK : (A + B * K).IsSchurStable) (hV : V.IsSymm) (hW : W.IsSymm) :
    (vertexGramian A B K V W).IsSymm :=
  hK.transpose.isSymm_steinSeries (isSymm_vertexNoiseCov B hV hW)

/-- Positive semidefiniteness of `vertexGramian` when `A + B * K` is Schur stable and
`V ⪰ 0`, `W ⪰ 0`. -/
theorem posSemidef_vertexGramian {rx ru : ℕ} {A : Matrix (Fin rx) (Fin rx) ℝ}
    {B : Matrix (Fin rx) (Fin ru) ℝ} {K : Matrix (Fin ru) (Fin rx) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W : Matrix (Fin rx) (Fin rx) ℝ}
    (hK : (A + B * K).IsSchurStable) (hV : V.PosSemidef) (hW : W.PosSemidef) :
    (vertexGramian A B K V W).PosSemidef :=
  hK.transpose.posSemidef_steinSeries (posSemidef_vertexNoiseCov B hV hW)

/-- Positive definiteness of `vertexGramian` when `A + B * K` is Schur stable, `V ⪰ 0`, and
`W ≻ 0`. -/
theorem posDef_vertexGramian {rx ru : ℕ} {A : Matrix (Fin rx) (Fin rx) ℝ}
    {B : Matrix (Fin rx) (Fin ru) ℝ} {K : Matrix (Fin ru) (Fin rx) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W : Matrix (Fin rx) (Fin rx) ℝ}
    (hK : (A + B * K).IsSchurStable) (hV : V.PosSemidef) (hW : W.PosDef) :
    (vertexGramian A B K V W).PosDef :=
  hK.transpose.posDef_steinSeries (posDef_vertexNoiseCov B hV hW)

/-- Quadratic LQR cost functional `tr((Q + Kᵀ R K) Σ)`
(`\eqref{eq:cost Controllability type (i)}`). -/
def vertexCost {rx ru : ℕ} (Q : Matrix (Fin rx) (Fin rx) ℝ)
    (R : Matrix (Fin ru) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    («Σ» : Matrix (Fin rx) (Fin rx) ℝ) : ℝ :=
  ((Q + Kᵀ * R * K) * «Σ»).trace

/-- Definitional unfolding of `vertexCost`. -/
theorem vertexCost_def {rx ru : ℕ} (Q : Matrix (Fin rx) (Fin rx) ℝ)
    (R : Matrix (Fin ru) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    («Σ» : Matrix (Fin rx) (Fin rx) ℝ) :
    vertexCost Q R K «Σ» = ((Q + Kᵀ * R * K) * «Σ»).trace := rfl

/-- Evaluation equation for `vertexCost`. -/
@[simp, grind =]
theorem vertexCost_eq {rx ru : ℕ} (Q : Matrix (Fin rx) (Fin rx) ℝ)
    (R : Matrix (Fin ru) (Fin ru) ℝ) (K : Matrix (Fin ru) (Fin rx) ℝ)
    («Σ» : Matrix (Fin rx) (Fin rx) ℝ) :
    vertexCost Q R K «Σ» = ((Q + Kᵀ * R * K) * «Σ»).trace := rfl

/-- Series expansion of `vertexCost Q R K (vertexGramian A B K V W)` when `A + B * K` is Schur
stable. -/
theorem vertexCost_eq_tsum {rx ru : ℕ} (Q : Matrix (Fin rx) (Fin rx) ℝ)
    (R : Matrix (Fin ru) (Fin ru) ℝ) {A : Matrix (Fin rx) (Fin rx) ℝ}
    {B : Matrix (Fin rx) (Fin ru) ℝ} {K : Matrix (Fin ru) (Fin rx) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W : Matrix (Fin rx) (Fin rx) ℝ}
    (hK : (A + B * K).IsSchurStable) :
    vertexCost Q R K (vertexGramian A B K V W) =
      ∑' k : ℕ, ((Q + Kᵀ * R * K) *
        ((A + B * K) ^ k * (B * V * Bᵀ + W) * ((A + B * K)ᵀ) ^ k)).trace := by
  rw [vertexCost_eq, vertexGramian_eq_tsum]
  let L : Matrix (Fin rx) (Fin rx) ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.traceLinearMap (Fin rx) ℝ ℝ ∘ₗ
        LinearMap.mul ℝ (Matrix (Fin rx) (Fin rx) ℝ) (Q + Kᵀ * R * K)
      cont := LinearMap.continuous_of_finiteDimensional _ }
  have hsum : Summable (fun k : ℕ ↦
      (A + B * K) ^ k * (B * V * Bᵀ + W) * ((A + B * K)ᵀ) ^ k) := by
    simpa [Matrix.transpose_transpose, vertexNoiseCov_eq] using
      hK.transpose.summable_steinSeries (vertexNoiseCov B V W)
  exact L.map_tsum hsum

end ControllabilityGramian

/-! ### Schur complement LMI equivalences and Robust LQR problem -/

section SchurComplementAndRobustLQR

private lemma fromBlocks_posSemidef_iff_of_isSymm
    {m k : Type*} [Finite m] [Fintype k] [DecidableEq k]
    {A : Matrix m m ℝ} (hA : A.IsSymm) (B : Matrix m k ℝ)
    {D : Matrix k k ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  classical
  let hfin : Fintype m := Fintype.ofFinite m
  let hinv : Invertible D := hD.isUnit.invertible
  have hDsymm : Dᵀ = D := (Matrix.isHermitian_iff_isSymm.mp hD.isHermitian).eq
  have hDinv_symm : (D⁻¹)ᵀ = D⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hDsymm]
  have hM_herm : (Matrix.fromBlocks A B Bᵀ D).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, hA.eq, Matrix.transpose_transpose, hDsymm]
  have hS_herm : (A - B * D⁻¹ * Bᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDinv_symm, hA.eq,
      Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hschur : ∀ (u : m → ℝ) (v : k → ℝ),
      Sum.elim u v ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D *ᵥ Sum.elim u v) =
        u ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ u) +
          (v + D⁻¹ *ᵥ (Bᵀ *ᵥ u)) ⬝ᵥ (D *ᵥ (v + D⁻¹ *ᵥ (Bᵀ *ᵥ u))) := by
    intro u v
    have hmul : Matrix.fromBlocks A B Bᵀ D *ᵥ Sum.elim u v =
        Sum.elim (A *ᵥ u + B *ᵥ v) (Bᵀ *ᵥ u + D *ᵥ v) := by
      ext x
      rcases x with i | j
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hdot_elim : ∀ (u₁ u₂ : m → ℝ) (v₁ v₂ : k → ℝ),
        Sum.elim u₁ v₁ ⬝ᵥ Sum.elim u₂ v₂ = u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := fun u₁ u₂ v₁ v₂ ↦ by
      simp [dotProduct]
    have hD_inv : D *ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ u)) = Bᵀ *ᵥ u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
    have hinv_D : (D⁻¹ *ᵥ (Bᵀ *ᵥ u)) ⬝ᵥ (D *ᵥ v) = v ⬝ᵥ (Bᵀ *ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hDsymm, Matrix.mulVec_mulVec,
        Matrix.mul_inv_of_invertible, Matrix.one_mulVec, dotProduct_comm]
    have hBu : u ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ (Bᵀ *ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    have hquad_S : u ⬝ᵥ ((B * D⁻¹ * Bᵀ) *ᵥ u) = (D⁻¹ *ᵥ (Bᵀ *ᵥ u)) ⬝ᵥ (Bᵀ *ᵥ u) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [hmul, hdot_elim, dotProduct_add, dotProduct_add, hBu]
    rw [Matrix.sub_mulVec, dotProduct_sub, hquad_S]
    rw [Matrix.mulVec_add, hD_inv, dotProduct_add, add_dotProduct, add_dotProduct, hinv_D]
    ring
  refine ⟨fun ⟨_, hquad⟩ ↦ ⟨hS_herm, fun u ↦ ?_⟩, fun ⟨_, hquad⟩ ↦ ⟨hM_herm, fun x ↦ ?_⟩⟩
  · have h := hquad (Sum.elim u (-(D⁻¹ *ᵥ (Bᵀ *ᵥ u))))
    rw [star_trivial, hschur, neg_add_cancel, Matrix.mulVec_zero, dotProduct_zero, add_zero] at h
    simpa [star_trivial] using h
  · rw [star_trivial]
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
    rw [hx, hschur]
    have h1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ ((A - B * D⁻¹ * Bᵀ) *ᵥ (x ∘ Sum.inl)) := by
      simpa using hquad (x ∘ Sum.inl)
    have h2 : 0 ≤ (x ∘ Sum.inr + D⁻¹ *ᵥ (Bᵀ *ᵥ (x ∘ Sum.inl))) ⬝ᵥ
        (D *ᵥ (x ∘ Sum.inr + D⁻¹ *ᵥ (Bᵀ *ᵥ (x ∘ Sum.inl)))) := by
      simpa using hD.posSemidef.dotProduct_mulVec_nonneg
        (x ∘ Sum.inr + D⁻¹ *ᵥ (Bᵀ *ᵥ (x ∘ Sum.inl)))
    exact add_nonneg h1 h2

/-- Block LMI matrix for the controllability-type Lyapunov inequality
`\eqref{eq:Robust LQR problem controllability}`. -/
def lyapunovLMI {rx ru : ℕ} (A : Matrix (Fin rx) (Fin rx) ℝ)
    (B : Matrix (Fin rx) (Fin ru) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (W «Σ» : Matrix (Fin rx) (Fin rx) ℝ) (L : Matrix (Fin ru) (Fin rx) ℝ) :
    Matrix (Fin rx ⊕ Fin rx) (Fin rx ⊕ Fin rx) ℝ :=
  Matrix.fromBlocks («Σ» - B * V * Bᵀ - W) (A * «Σ» + B * L) («Σ» * Aᵀ + Lᵀ * Bᵀ) «Σ»

/-- Definitional unfolding of `lyapunovLMI`. -/
theorem lyapunovLMI_def {rx ru : ℕ} (A : Matrix (Fin rx) (Fin rx) ℝ)
    (B : Matrix (Fin rx) (Fin ru) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (W «Σ» : Matrix (Fin rx) (Fin rx) ℝ) (L : Matrix (Fin ru) (Fin rx) ℝ) :
    lyapunovLMI A B V W «Σ» L =
      Matrix.fromBlocks («Σ» - B * V * Bᵀ - W) (A * «Σ» + B * L) («Σ» * Aᵀ + Lᵀ * Bᵀ) «Σ» := rfl

/-- Evaluation equation for `lyapunovLMI`. -/
@[simp, grind =]
theorem lyapunovLMI_eq {rx ru : ℕ} (A : Matrix (Fin rx) (Fin rx) ℝ)
    (B : Matrix (Fin rx) (Fin ru) ℝ) (V : Matrix (Fin ru) (Fin ru) ℝ)
    (W «Σ» : Matrix (Fin rx) (Fin rx) ℝ) (L : Matrix (Fin ru) (Fin rx) ℝ) :
    lyapunovLMI A B V W «Σ» L =
      Matrix.fromBlocks («Σ» - B * V * Bᵀ - W) (A * «Σ» + B * L) («Σ» * Aᵀ + Lᵀ * Bᵀ) «Σ» := rfl

/-- Schur complement equivalence between the `lyapunovLMI` constraint and the nonlinear
controllability Lyapunov inequality `(A + B (L Σ⁻¹)) Σ (A + B (L Σ⁻¹))ᵀ + B V Bᵀ + W ≤ Σ`. -/
theorem posSemidef_lyapunovLMI_iff {rx ru : ℕ} {A : Matrix (Fin rx) (Fin rx) ℝ}
    {B : Matrix (Fin rx) (Fin ru) ℝ} {V : Matrix (Fin ru) (Fin ru) ℝ}
    {W «Σ» : Matrix (Fin rx) (Fin rx) ℝ} {L : Matrix (Fin ru) (Fin rx) ℝ}
    (hSigma : «Σ».PosDef) (hV : V.IsSymm) (hW : W.IsSymm) :
    (lyapunovLMI A B V W «Σ» L).PosSemidef ↔
      (A + B * (L * «Σ»⁻¹)) * «Σ» * (A + B * (L * «Σ»⁻¹))ᵀ + B * V * Bᵀ + W ≤ «Σ» := by
  let hinv : Invertible «Σ» := hSigma.isUnit.invertible
  have hSigmaSymm : «Σ»ᵀ = «Σ» := (Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).eq
  have hoff : (A * «Σ» + B * L)ᵀ = «Σ» * Aᵀ + Lᵀ * Bᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hSigmaSymm]
  have htop : («Σ» - B * V * Bᵀ - W).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, hSigmaSymm, hV.eq, hW.eq,
      Matrix.mul_assoc]
  rw [lyapunovLMI_eq, ← hoff, fromBlocks_posSemidef_iff_of_isSymm htop (A * «Σ» + B * L) hSigma,
    Matrix.le_iff]
  have hschur : (A * «Σ» + B * L) * «Σ»⁻¹ * (A * «Σ» + B * L)ᵀ =
      (A + B * (L * «Σ»⁻¹)) * «Σ» * (A + B * (L * «Σ»⁻¹))ᵀ := by
    have hL : (L * «Σ»⁻¹) * «Σ» = L := by
      rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    have h1 : A * «Σ» + B * L = (A + B * (L * «Σ»⁻¹)) * «Σ» := by
      rw [Matrix.add_mul, Matrix.mul_assoc, hL]
    have h2 : (A * «Σ» + B * L)ᵀ = «Σ» * (A + B * (L * «Σ»⁻¹))ᵀ := by
      rw [h1, Matrix.transpose_mul, hSigmaSymm]
    rw [h2]
    nth_rw 1 [h1]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc «Σ» «Σ»⁻¹,
      Matrix.mul_inv_of_invertible, Matrix.one_mul, ← Matrix.mul_assoc]
  have heq : «Σ» - B * V * Bᵀ - W - (A * «Σ» + B * L) * «Σ»⁻¹ * (A * «Σ» + B * L)ᵀ =
      «Σ» - ((A + B * (L * «Σ»⁻¹)) * «Σ» * (A + B * (L * «Σ»⁻¹))ᵀ + B * V * Bᵀ + W) := by
    rw [hschur]
    abel
  rw [heq]

/-- Convexity of the `lyapunovLMI` constraint over `sys.uncertaintySet` whenever `V ⪰ 0`. -/
theorem posSemidef_lyapunovLMI_convexHull {rx ru n : ℕ} {sys : PolytopicSystem rx ru n}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W «Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    {L : Matrix (Fin ru) (Fin rx) ℝ}
    (hSigma : «Σ».PosDef) (hV : V.PosSemidef) (hW : W.IsSymm)
    (hLMI : ∀ i : Fin n, (lyapunovLMI (sys.A i) (sys.B i) V W «Σ» L).PosSemidef)
    {A : Matrix (Fin rx) (Fin rx) ℝ} {B : Matrix (Fin rx) (Fin ru) ℝ}
    (hAB : (A, B) ∈ sys.uncertaintySet) :
    (lyapunovLMI A B V W «Σ» L).PosSemidef := by
  have hVsymm : V.IsSymm := Matrix.isHermitian_iff_isSymm.mp hV.isHermitian
  rw [posSemidef_lyapunovLMI_iff hSigma hVsymm hW]
  obtain ⟨w, hw₀, hw₁, rfl, rfl⟩ := PolytopicSystem.mem_uncertaintySet_iff.mp hAB
  let K : Matrix (Fin ru) (Fin rx) ℝ := L * «Σ»⁻¹
  let C : Fin n → Matrix (Fin rx) (Fin rx) ℝ := fun i ↦ sys.A i + sys.B i * K
  have hCsum : (∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K = ∑ i, w i • C i := by
    rw [Matrix.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.smul_mul, ← smul_add]
  have h1 : ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K) * «Σ» *
      ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K)ᵀ ≤
      ∑ i, w i • (C i * «Σ» * (C i)ᵀ) := by
    rw [hCsum]
    exact quad_convex_comb_le hw₀ hw₁ hSigma.posSemidef C
  have h2 : (∑ i, w i • sys.B i) * V * (∑ i, w i • sys.B i)ᵀ ≤
      ∑ i, w i • (sys.B i * V * (sys.B i)ᵀ) :=
    quad_convex_comb_le hw₀ hw₁ hV sys.B
  have hWsum : ∑ i, w i • W = W := by rw [← Finset.sum_smul, hw₁, one_smul]
  have hSigmaSum : ∑ i, w i • «Σ» = «Σ» := by rw [← Finset.sum_smul, hw₁, one_smul]
  have hcomb :
      ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K) * «Σ» *
          ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K)ᵀ +
        (∑ i, w i • sys.B i) * V * (∑ i, w i • sys.B i)ᵀ + W ≤
        ∑ i, w i • (C i * «Σ» * (C i)ᵀ + sys.B i * V * (sys.B i)ᵀ + W) := by
    calc ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K) * «Σ» *
            ((∑ i, w i • sys.A i) + (∑ i, w i • sys.B i) * K)ᵀ +
          (∑ i, w i • sys.B i) * V * (∑ i, w i • sys.B i)ᵀ + W
        ≤ (∑ i, w i • (C i * «Σ» * (C i)ᵀ)) +
            (∑ i, w i • (sys.B i * V * (sys.B i)ᵀ)) + (∑ i, w i • W) := by
          rw [hWsum]
          exact add_le_add (add_le_add h1 h2) le_rfl
      _ = ∑ i, w i • (C i * «Σ» * (C i)ᵀ + sys.B i * V * (sys.B i)ᵀ + W) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_add, smul_add]
  have hver : ∑ i, w i • (C i * «Σ» * (C i)ᵀ + sys.B i * V * (sys.B i)ᵀ + W) ≤ «Σ» := by
    calc (∑ i, w i • (C i * «Σ» * (C i)ᵀ + sys.B i * V * (sys.B i)ᵀ + W))
        ≤ ∑ i, w i • «Σ» := by
          rw [Matrix.le_iff, ← Finset.sum_sub_distrib]
          refine Matrix.posSemidef_sum Finset.univ fun i _ ↦ ?_
          rw [← smul_sub]
          have hi := (posSemidef_lyapunovLMI_iff hSigma hVsymm hW).mp (hLMI i)
          exact (Matrix.le_iff.mp hi).smul (hw₀ i)
      _ = «Σ» := hSigmaSum
  exact hcomb.trans hver

/-- Closed-loop Schur stability of `A + B (L Σ⁻¹)` from `lyapunovLMI` feasibility when
`Σ ≻ 0`, `V ⪰ 0`, and `W ≻ 0`. -/
theorem isSchurStable_of_posSemidef_lyapunovLMI {rx ru : ℕ}
    {A : Matrix (Fin rx) (Fin rx) ℝ} {B : Matrix (Fin rx) (Fin ru) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W «Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    {L : Matrix (Fin ru) (Fin rx) ℝ}
    (hSigma : «Σ».PosDef) (hV : V.PosSemidef) (hW : W.PosDef)
    (hLMI : (lyapunovLMI A B V W «Σ» L).PosSemidef) :
    (A + B * (L * «Σ»⁻¹)).IsSchurStable := by
  let Acl : Matrix (Fin rx) (Fin rx) ℝ := A + B * (L * «Σ»⁻¹)
  have hle := (posSemidef_lyapunovLMI_iff hSigma
    (Matrix.isHermitian_iff_isSymm.mp hV.isHermitian)
    (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian)).mp hLMI
  have hsub : (Matrix.steinLinearMap Aclᵀ «Σ» - (B * V * Bᵀ + W)).PosSemidef := by
    have h1 := Matrix.le_iff.mp hle
    have heq : «Σ» - (Acl * «Σ» * Aclᵀ + B * V * Bᵀ + W) =
        Matrix.steinLinearMap Aclᵀ «Σ» - (B * V * Bᵀ + W) := by
      rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
      abel
    rwa [heq] at h1
  have hQ : (Matrix.steinLinearMap Aclᵀ «Σ»).PosDef :=
    Matrix.posDef_of_posDef_of_posSemidef_sub (posDef_vertexNoiseCov B hV hW) hsub
  have hAt : Aclᵀ.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr
      ⟨«Σ», Matrix.steinLinearMap Aclᵀ «Σ», hSigma, hQ, rfl⟩
  exact Matrix.isSchurStable_transpose_iff.mp hAt

/-- Closed-loop Schur stability of `A + B (L Σ⁻¹)` from `lyapunovLMI` feasibility when
`Σ ≻ 0`, `V ≻ 0`, `W ⪰ 0`, and `(A, -B)` is stabilizable (i.e., `∃ K₀, A + B K₀` is Schur
stable). -/
theorem isSchurStable_of_posSemidef_lyapunovLMI_of_isStabilizable {rx ru : ℕ}
    {A : Matrix (Fin rx) (Fin rx) ℝ} {B : Matrix (Fin rx) (Fin ru) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W «Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    {L : Matrix (Fin ru) (Fin rx) ℝ}
    (hSigma : «Σ».PosDef) (hV : V.PosDef) (hW : W.PosSemidef)
    (hStab : Matrix.IsStabilizable A (-B))
    (hLMI : (lyapunovLMI A B V W «Σ» L).PosSemidef) :
    (A + B * (L * «Σ»⁻¹)).IsSchurStable := by
  let K : Matrix (Fin ru) (Fin rx) ℝ := L * «Σ»⁻¹
  let Acl : Matrix (Fin rx) (Fin rx) ℝ := A + B * K
  have hVsymm : V.IsSymm := Matrix.isHermitian_iff_isSymm.mp hV.isHermitian
  have hWsymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.isHermitian
  have hle := (posSemidef_lyapunovLMI_iff hSigma hVsymm hWsymm).mp hLMI
  have hstein_BVB : (Matrix.steinLinearMap Aclᵀ «Σ» - B * V * Bᵀ).PosSemidef := by
    have h1 := Matrix.le_iff.mp hle
    have heq : («Σ» - (Acl * «Σ» * Aclᵀ + B * V * Bᵀ + W)) + W =
        Matrix.steinLinearMap Aclᵀ «Σ» - B * V * Bᵀ := by
      rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
      abel
    rw [← heq]
    exact h1.add hW
  obtain ⟨μ, hμ_pos, hV_lower⟩ :
      ∃ μ : ℝ, 0 < μ ∧ (V - μ • (1 : Matrix (Fin ru) (Fin ru) ℝ)).PosSemidef := by
    by_cases hru : ru = 0
    · subst hru
      refine ⟨1, zero_lt_one, ⟨?_, fun x ↦ by simp [Subsingleton.elim x 0]⟩⟩
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, hVsymm.eq]
    · let hne : Nonempty (Fin ru) := ⟨⟨0, Nat.pos_of_ne_zero hru⟩⟩
      have hnorm_sq : ∀ y : Fin ru → ℝ,
          ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin ru))‖ ^ 2 = y ⬝ᵥ y := fun y ↦ by
        simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 y)
      obtain ⟨μ, _, hμ, _, hV_bds⟩ :=
        TauCeti.exists_uniform_quadratic_bounds
          (X := Unit) (fun _ ↦ V) continuous_const fun _ ↦ hV
      refine ⟨μ, hμ, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
          Matrix.transpose_smul, Matrix.transpose_one, hVsymm.eq]
      · have hy := (hV_bds () (WithLp.toLp 2 y)).1
        rw [hnorm_sq, Matrix.toQuadraticForm'_apply] at hy
        rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
        linarith
  have hμinv_pos : 0 < μ⁻¹ := inv_pos.mpr hμ_pos
  let Sigma' : Matrix (Fin rx) (Fin rx) ℝ := μ⁻¹ • «Σ»
  have hSigma' : Sigma'.PosSemidef := hSigma.posSemidef.smul hμinv_pos.le
  have hV_scaled : (μ⁻¹ • V - (1 : Matrix (Fin ru) (Fin ru) ℝ)).PosSemidef := by
    have heq : μ⁻¹ • (V - μ • (1 : Matrix (Fin ru) (Fin ru) ℝ)) =
        μ⁻¹ • V - (1 : Matrix (Fin ru) (Fin ru) ℝ) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
    rw [← heq]
    exact hV_lower.smul hμinv_pos.le
  have hB_scaled : (B * (μ⁻¹ • V) * Bᵀ - (Bᵀ)ᵀ * Bᵀ).PosSemidef := by
    have hconj := hV_scaled.mul_mul_conjTranspose_same B
    have heq : B * (μ⁻¹ • V - 1) * Bᴴ = B * (μ⁻¹ • V) * Bᵀ - (Bᵀ)ᵀ * Bᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, Matrix.transpose_transpose]
    rwa [heq] at hconj
  have hstein' : (Matrix.steinLinearMap Aclᵀ Sigma' - (Bᵀ)ᵀ * Bᵀ).PosSemidef := by
    have hscaled := hstein_BVB.smul hμinv_pos.le
    have heq1 : μ⁻¹ • (Matrix.steinLinearMap Aclᵀ «Σ» - B * V * Bᵀ) =
        Matrix.steinLinearMap Aclᵀ Sigma' - B * (μ⁻¹ • V) * Bᵀ := by
      dsimp only [Sigma']
      rw [smul_sub, map_smul, Matrix.mul_smul, Matrix.smul_mul]
    rw [heq1] at hscaled
    have heq2 : (Matrix.steinLinearMap Aclᵀ Sigma' - B * (μ⁻¹ • V) * Bᵀ) +
        (B * (μ⁻¹ • V) * Bᵀ - (Bᵀ)ᵀ * Bᵀ) =
        Matrix.steinLinearMap Aclᵀ Sigma' - (Bᵀ)ᵀ * Bᵀ := by
      abel
    rw [← heq2]
    exact hscaled.add hB_scaled
  have hdet : Matrix.IsDetectable Aclᵀ Bᵀ := by
    rw [← Matrix.isStabilizable_iff_isDetectable_transpose, Matrix.isStabilizable_iff]
    obtain ⟨K₀, hK₀⟩ := Matrix.isStabilizable_iff.mp hStab
    refine ⟨K - K₀, ?_⟩
    have heq : Acl - B * (K - K₀) = A - (-B) * K₀ := by
      dsimp only [Acl]
      rw [Matrix.mul_sub, Matrix.neg_mul]
      abel
    rwa [heq]
  have hAt : Aclᵀ.IsSchurStable :=
    Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable hSigma' hstein' hdet
  exact Matrix.isSchurStable_transpose_iff.mp hAt

/-- Block LMI matrix for the quadratic control cost epigraph `Z₀ ≥ (L Σ⁻¹) Σ (L Σ⁻¹)ᵀ`. -/
def costEpigraphLMI {rx ru : ℕ} (Z₀ : Matrix (Fin ru) (Fin ru) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) («Σ» : Matrix (Fin rx) (Fin rx) ℝ) :
    Matrix (Fin ru ⊕ Fin rx) (Fin ru ⊕ Fin rx) ℝ :=
  Matrix.fromBlocks Z₀ L Lᵀ «Σ»

/-- Definitional unfolding of `costEpigraphLMI`. -/
theorem costEpigraphLMI_def {rx ru : ℕ} (Z₀ : Matrix (Fin ru) (Fin ru) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) («Σ» : Matrix (Fin rx) (Fin rx) ℝ) :
    costEpigraphLMI Z₀ L «Σ» = Matrix.fromBlocks Z₀ L Lᵀ «Σ» := rfl

/-- Evaluation equation for `costEpigraphLMI`. -/
@[simp, grind =]
theorem costEpigraphLMI_eq {rx ru : ℕ} (Z₀ : Matrix (Fin ru) (Fin ru) ℝ)
    (L : Matrix (Fin ru) (Fin rx) ℝ) («Σ» : Matrix (Fin rx) (Fin rx) ℝ) :
    costEpigraphLMI Z₀ L «Σ» = Matrix.fromBlocks Z₀ L Lᵀ «Σ» := rfl

/-- Schur complement equivalence between `(costEpigraphLMI Z₀ L Σ).PosSemidef` and
`(L Σ⁻¹) Σ (L Σ⁻¹)ᵀ ≤ Z₀`. -/
theorem posSemidef_costEpigraphLMI_iff {rx ru : ℕ} {Z₀ : Matrix (Fin ru) (Fin ru) ℝ}
    {L : Matrix (Fin ru) (Fin rx) ℝ} {«Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    (hSigma : «Σ».PosDef) (hZ₀ : Z₀.IsSymm) :
    (costEpigraphLMI Z₀ L «Σ»).PosSemidef ↔ (L * «Σ»⁻¹) * «Σ» * (L * «Σ»⁻¹)ᵀ ≤ Z₀ := by
  let hinv : Invertible «Σ» := hSigma.isUnit.invertible
  have hSigmaSymm : «Σ»ᵀ = «Σ» := (Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).eq
  have hSigmaInvSymm : («Σ»⁻¹)ᵀ = «Σ»⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSigmaSymm]
  rw [costEpigraphLMI_eq, fromBlocks_posSemidef_iff_of_isSymm hZ₀ L hSigma, Matrix.le_iff]
  have heq : (L * «Σ»⁻¹) * «Σ» * (L * «Σ»⁻¹)ᵀ = L * «Σ»⁻¹ * Lᵀ := by
    rw [Matrix.transpose_mul, hSigmaInvSymm, Matrix.mul_assoc L «Σ»⁻¹ «Σ»,
      Matrix.inv_mul_of_invertible, Matrix.mul_one, ← Matrix.mul_assoc]
  rw [heq]

/-- Problem data for the polytopic Robust LQR program
`\eqref{eq:Robust LQR problem controllability}`. -/
@[ext]
structure RobustLQRSpec (rx ru n : ℕ) where
  /-- Polytopic uncertainty system `(A_i, B_i)`. -/
  sys : PolytopicSystem rx ru n
  /-- State cost weighting matrix `Q`. -/
  Q : Matrix (Fin rx) (Fin rx) ℝ
  /-- Control input cost weighting matrix `R`. -/
  R : Matrix (Fin ru) (Fin ru) ℝ
  /-- Exploratory control noise covariance `V`. -/
  V : Matrix (Fin ru) (Fin ru) ℝ
  /-- Additive process noise covariance `W`. -/
  W : Matrix (Fin rx) (Fin rx) ℝ

/-- Standing definiteness assumptions on a Robust LQR problem specification:
`Q ⪰ 0`, `R ≻ 0`, `V ≻ 0`, and `W ⪰ 0`. -/
def IsValidRobustLQRSpec {rx ru n : ℕ} (spec : RobustLQRSpec rx ru n) : Prop :=
  spec.Q.PosSemidef ∧ spec.R.PosDef ∧ spec.V.PosDef ∧ spec.W.PosSemidef

/-- Definitional unfolding of `IsValidRobustLQRSpec`. -/
theorem isValidRobustLQRSpec_def {rx ru n : ℕ} (spec : RobustLQRSpec rx ru n) :
    IsValidRobustLQRSpec spec =
      (spec.Q.PosSemidef ∧ spec.R.PosDef ∧ spec.V.PosDef ∧ spec.W.PosSemidef) := rfl

/-- Characterization of `IsValidRobustLQRSpec`. -/
@[simp, grind =]
theorem isValidRobustLQRSpec_iff {rx ru n : ℕ} {spec : RobustLQRSpec rx ru n} :
    IsValidRobustLQRSpec spec ↔
      spec.Q.PosSemidef ∧ spec.R.PosDef ∧ spec.V.PosDef ∧ spec.W.PosSemidef :=
  Iff.rfl

/-- Decision variables `(Σ, L, Z₀)` of the SDP parametrization of the Robust LQR problem
`\eqref{eq:Robust LQR problem controllability}`. -/
@[ext]
structure RobustLQRPoint (rx ru : ℕ) where
  /-- Common closed-loop state covariance upper bound `Σ`. -/
  «Σ» : Matrix (Fin rx) (Fin rx) ℝ
  /-- Change-of-variables matrix `L = K Σ`. -/
  L : Matrix (Fin ru) (Fin rx) ℝ
  /-- Epigraph slack matrix `Z₀ ≥ K Σ Kᵀ`. -/
  Z₀ : Matrix (Fin ru) (Fin ru) ℝ

/-- State-feedback gain matrix `K = L Σ⁻¹` recovered from a decision point `(Σ, L, Z₀)`. -/
noncomputable def RobustLQRPoint.gain {rx ru : ℕ} (pt : RobustLQRPoint rx ru) :
    Matrix (Fin ru) (Fin rx) ℝ :=
  pt.L * pt.«Σ»⁻¹

/-- Definitional unfolding of `RobustLQRPoint.gain`. -/
theorem RobustLQRPoint.gain_def {rx ru : ℕ} (pt : RobustLQRPoint rx ru) :
    pt.gain = pt.L * pt.«Σ»⁻¹ := rfl

/-- Evaluation equation for `RobustLQRPoint.gain`. -/
@[simp, grind =]
theorem RobustLQRPoint.gain_eq {rx ru : ℕ} (pt : RobustLQRPoint rx ru) :
    pt.gain = pt.L * pt.«Σ»⁻¹ := rfl

/-- Feasibility predicate for `pt = (Σ, L, Z₀)` in the Robust LQR SDP
`\eqref{eq:Robust LQR problem controllability}`. -/
def IsRobustLQRFeasible {rx ru n : ℕ} (spec : RobustLQRSpec rx ru n)
    (pt : RobustLQRPoint rx ru) : Prop :=
  pt.«Σ».PosDef ∧
    (costEpigraphLMI pt.Z₀ pt.L pt.«Σ»).PosSemidef ∧
    ∀ i : Fin n,
      (lyapunovLMI (spec.sys.A i) (spec.sys.B i) spec.V spec.W pt.«Σ» pt.L).PosSemidef

/-- Definitional unfolding of `IsRobustLQRFeasible`. -/
theorem isRobustLQRFeasible_def {rx ru n : ℕ} (spec : RobustLQRSpec rx ru n)
    (pt : RobustLQRPoint rx ru) :
    IsRobustLQRFeasible spec pt =
      (pt.«Σ».PosDef ∧
        (costEpigraphLMI pt.Z₀ pt.L pt.«Σ»).PosSemidef ∧
        ∀ i : Fin n,
          (lyapunovLMI (spec.sys.A i) (spec.sys.B i) spec.V spec.W pt.«Σ» pt.L).PosSemidef) := rfl

/-- Characterization of `IsRobustLQRFeasible`. -/
@[simp, grind =]
theorem isRobustLQRFeasible_iff {rx ru n : ℕ} {spec : RobustLQRSpec rx ru n}
    {pt : RobustLQRPoint rx ru} :
    IsRobustLQRFeasible spec pt ↔
      pt.«Σ».PosDef ∧
        (costEpigraphLMI pt.Z₀ pt.L pt.«Σ»).PosSemidef ∧
        ∀ i : Fin n,
          (lyapunovLMI (spec.sys.A i) (spec.sys.B i) spec.V spec.W pt.«Σ» pt.L).PosSemidef :=
  Iff.rfl

/-- Linear SDP objective `tr(Q Σ) + tr(R Z₀)` of the Robust LQR problem
`\eqref{eq:Robust LQR problem controllability}`. -/
def robustLQRObjective {rx ru n : ℕ} (spec : RobustLQRSpec rx ru n)
    (pt : RobustLQRPoint rx ru) : ℝ :=
  (spec.Q * pt.«Σ»).trace + (spec.R * pt.Z₀).trace

/-- Definitional unfolding of `robustLQRObjective`. -/
theorem robustLQRObjective_def {rx ru n : ℕ} (spec : RobustLQRSpec rx ru n)
    (pt : RobustLQRPoint rx ru) :
    robustLQRObjective spec pt = (spec.Q * pt.«Σ»).trace + (spec.R * pt.Z₀).trace := rfl

/-- Evaluation equation for `robustLQRObjective`. -/
@[simp, grind =]
theorem robustLQRObjective_eq {rx ru n : ℕ} (spec : RobustLQRSpec rx ru n)
    (pt : RobustLQRPoint rx ru) :
    robustLQRObjective spec pt = (spec.Q * pt.«Σ»).trace + (spec.R * pt.Z₀).trace := rfl

/-- Inner-product nonnegativity of matrix trace: `0 ≤ tr(A B)` for positive semidefinite
matrices `A, B`. -/
theorem trace_mul_nonneg_of_posSemidef {m : Type*} [Fintype m]
    {A B : Matrix m m ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hAeq : A = Xᵀ * X := by simpa [Matrix.star_eq_conjTranspose] using hX
  rw [hAeq, Matrix.mul_assoc Xᵀ X B, Matrix.trace_mul_comm Xᵀ (X * B)]
  exact (hB.mul_mul_conjTranspose_same X).trace_nonneg

/-- Loewner monotonicity of `X ↦ tr(A X)` when `A ⪰ 0`: `B ≤ C → tr(A B) ≤ tr(A C)`. -/
theorem trace_mul_le_trace_mul_of_le {m : Type*} [Fintype m]
    {A B C : Matrix m m ℝ} (hA : A.PosSemidef) (hBC : B ≤ C) :
    (A * B).trace ≤ (A * C).trace := by
  have hnonneg : 0 ≤ (A * (C - B)).trace :=
    trace_mul_nonneg_of_posSemidef hA (Matrix.le_iff.mp hBC)
  rw [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg] at hnonneg
  exact hnonneg

/-- Exact equality between the closed-loop surrogate cost `vertexCost spec.Q spec.R pt.gain pt.Σ`
and the SDP objective `robustLQRObjective spec pt` when the epigraph constraint
`pt.Z₀ = pt.gain * pt.Σ * pt.gainᵀ` is active. -/
theorem closedLoopCost_eq_robustLQRObjective {rx ru n : ℕ} (spec : RobustLQRSpec rx ru n)
    {pt : RobustLQRPoint rx ru} (hZ₀ : pt.Z₀ = pt.gain * pt.«Σ» * pt.gainᵀ) :
    vertexCost spec.Q spec.R pt.gain pt.«Σ» = robustLQRObjective spec pt := by
  rw [vertexCost_eq, robustLQRObjective_eq, Matrix.add_mul, Matrix.trace_add]
  congr 1
  rw [hZ₀, Matrix.mul_assoc pt.gainᵀ, Matrix.mul_assoc pt.gainᵀ,
    Matrix.trace_mul_comm pt.gainᵀ]
  simp only [Matrix.mul_assoc]

/-- Epigraph upper bound: for any feasible point `pt` of a valid Robust LQR specification `spec`,
the closed-loop cost `vertexCost spec.Q spec.R pt.gain pt.Σ` is bounded above by the SDP
objective `robustLQRObjective spec pt`. -/
theorem closedLoopCost_le_robustLQRObjective {rx ru n : ℕ}
    {spec : RobustLQRSpec rx ru n} {pt : RobustLQRPoint rx ru}
    (hspec : IsValidRobustLQRSpec spec) (hfeas : IsRobustLQRFeasible spec pt) :
    vertexCost spec.Q spec.R pt.gain pt.«Σ» ≤ robustLQRObjective spec pt := by
  obtain ⟨-, hR, -, -⟩ := isValidRobustLQRSpec_iff.mp hspec
  obtain ⟨hSigma, hEpi, -⟩ := isRobustLQRFeasible_iff.mp hfeas
  have hZ₀_symm : pt.Z₀.IsSymm := by
    ext i j
    have hij := congrFun (congrFun hEpi.isHermitian (Sum.inl i)) (Sum.inl j)
    simpa [costEpigraphLMI_eq] using hij
  have hle : pt.gain * pt.«Σ» * pt.gainᵀ ≤ pt.Z₀ := by
    rw [RobustLQRPoint.gain_eq]
    exact (posSemidef_costEpigraphLMI_iff hSigma hZ₀_symm).mp hEpi
  have htr : (spec.R * (pt.gain * pt.«Σ» * pt.gainᵀ)).trace ≤ (spec.R * pt.Z₀).trace :=
    trace_mul_le_trace_mul_of_le hR.posSemidef hle
  rw [vertexCost_eq, robustLQRObjective_eq, Matrix.add_mul, Matrix.trace_add]
  have hcyc : ((pt.gainᵀ * spec.R * pt.gain) * pt.«Σ»).trace =
      (spec.R * (pt.gain * pt.«Σ» * pt.gainᵀ)).trace := by
    rw [Matrix.mul_assoc pt.gainᵀ, Matrix.mul_assoc pt.gainᵀ, Matrix.trace_mul_comm pt.gainᵀ]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  exact add_le_add le_rfl htr

/-- Loewner upper bound on the actual closed-loop vertex Gramian: whenever `A + B (L Σ⁻¹)` is
Schur stable and `lyapunovLMI A B V W Σ L` is positive semidefinite,
`vertexGramian A B (L Σ⁻¹) V W ≤ Σ`. -/
theorem vertexGramian_le_of_posSemidef_lyapunovLMI {rx ru : ℕ}
    {A : Matrix (Fin rx) (Fin rx) ℝ} {B : Matrix (Fin rx) (Fin ru) ℝ}
    {V : Matrix (Fin ru) (Fin ru) ℝ} {W «Σ» : Matrix (Fin rx) (Fin rx) ℝ}
    {L : Matrix (Fin ru) (Fin rx) ℝ}
    (hSigma : «Σ».PosDef) (hV : V.IsSymm) (hW : W.IsSymm)
    (hK : (A + B * (L * «Σ»⁻¹)).IsSchurStable)
    (hLMI : (lyapunovLMI A B V W «Σ» L).PosSemidef) :
    vertexGramian A B (L * «Σ»⁻¹) V W ≤ «Σ» := by
  let K : Matrix (Fin ru) (Fin rx) ℝ := L * «Σ»⁻¹
  let Acl : Matrix (Fin rx) (Fin rx) ℝ := A + B * K
  let G : Matrix (Fin rx) (Fin rx) ℝ := vertexGramian A B K V W
  have hle := (posSemidef_lyapunovLMI_iff hSigma hV hW).mp hLMI
  let Δ : Matrix (Fin rx) (Fin rx) ℝ := «Σ» - (Acl * «Σ» * Aclᵀ + B * V * Bᵀ + W)
  have hΔ : Δ.PosSemidef := Matrix.le_iff.mp hle
  have hGeq : G = Acl * G * Aclᵀ + B * V * Bᵀ + W := vertexGramian_lyapunov_eq hK
  have hG_sub : G - Acl * G * Aclᵀ = B * V * Bᵀ + W := by
    nth_rw 1 [hGeq]
    abel
  have hstein : Matrix.steinLinearMap Aclᵀ («Σ» - G) = Δ := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    have hsplit : «Σ» - G - Acl * («Σ» - G) * Aclᵀ =
        («Σ» - Acl * «Σ» * Aclᵀ) - (G - Acl * G * Aclᵀ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsplit, hG_sub]
    dsimp only [Δ]
    abel
  have hdiff : «Σ» - G = Matrix.steinSeries Aclᵀ Δ :=
    hK.transpose.eq_steinSeries_of_steinLinearMap_eq hstein
  rw [Matrix.le_iff, hdiff]
  exact hK.transpose.posSemidef_steinSeries hΔ

/-- True vertex cost upper bound: for any feasible point `pt` of a valid Robust LQR specification
`spec`, if vertex `i` is closed-loop Schur stable under `pt.gain`, then the true vertex LQR cost
at vertex `i` is bounded above by `robustLQRObjective spec pt`. -/
theorem vertexCost_vertexGramian_le_robustLQRObjective {rx ru n : ℕ}
    {spec : RobustLQRSpec rx ru n} {pt : RobustLQRPoint rx ru} {i : Fin n}
    (hspec : IsValidRobustLQRSpec spec) (hfeas : IsRobustLQRFeasible spec pt)
    (hK : (spec.sys.A i + spec.sys.B i * pt.gain).IsSchurStable) :
    vertexCost spec.Q spec.R pt.gain
        (vertexGramian (spec.sys.A i) (spec.sys.B i) pt.gain spec.V spec.W) ≤
      robustLQRObjective spec pt := by
  obtain ⟨hQ, hR, hV, hW⟩ := isValidRobustLQRSpec_iff.mp hspec
  obtain ⟨hSigma, -, hLMI⟩ := isRobustLQRFeasible_iff.mp hfeas
  have hGram_le :
      vertexGramian (spec.sys.A i) (spec.sys.B i) pt.gain spec.V spec.W ≤ pt.«Σ» :=
    vertexGramian_le_of_posSemidef_lyapunovLMI
      hSigma
      (Matrix.isHermitian_iff_isSymm.mp hV.isHermitian)
      (Matrix.isHermitian_iff_isSymm.mp hW.isHermitian)
      hK (hLMI i)
  have hweight : (spec.Q + pt.gainᵀ * spec.R * pt.gain).PosSemidef := by
    have hKRK : (pt.gainᵀ * spec.R * pt.gain).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hR.posSemidef.conjTranspose_mul_mul_same pt.gain
    exact hQ.add hKRK
  have hcost_le :
      vertexCost spec.Q spec.R pt.gain
          (vertexGramian (spec.sys.A i) (spec.sys.B i) pt.gain spec.V spec.W) ≤
        vertexCost spec.Q spec.R pt.gain pt.«Σ» :=
    trace_mul_le_trace_mul_of_le hweight hGram_le
  exact hcost_le.trans (closedLoopCost_le_robustLQRObjective hspec hfeas)

/-- Non-vacuity witness on a non-degenerate two-state, single-input, two-vertex polytopic
system: there exist a valid `RobustLQRSpec 2 1 2` with non-diagonal vertices and a feasible
`RobustLQRPoint 2 1` whose recovered gain quadratically stabilizes the polytopic system and
achieves exact epigraph equality. -/
theorem exists_validRobustLQRSpec_and_feasible :
    ∃ (spec : RobustLQRSpec 2 1 2) (pt : RobustLQRPoint 2 1),
      IsValidRobustLQRSpec spec ∧
        IsRobustLQRFeasible spec pt ∧
        IsQuadraticallyStabilizing spec.sys pt.gain 1 ((1 / 2 : ℝ) • 1) ∧
        vertexCost spec.Q spec.R pt.gain pt.«Σ» = robustLQRObjective spec pt := by
  let sys : PolytopicSystem 2 1 2 :=
    { A := fun k ↦ Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (1 / 2 : ℝ) else if k = 0 then 1 / 4 else -(1 / 4))
        else (if j = 0 then 0 else 1 / 2)
      B := fun _ ↦ Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (0 : ℝ) else 1 }
  let spec : RobustLQRSpec 2 1 2 :=
    { sys := sys
      Q := 1
      R := 1
      V := (1 / 4 : ℝ) • 1
      W := (1 / 4 : ℝ) • 1 }
  let pt : RobustLQRPoint 2 1 :=
    { «Σ» := 1
      L := Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (0 : ℝ) else -(1 / 2)
      Z₀ := (1 / 4 : ℝ) • 1 }
  have hV_pos : spec.V.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hW_pos : spec.W.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hspec : IsValidRobustLQRSpec spec :=
    ⟨Matrix.PosSemidef.one, Matrix.PosDef.one, hV_pos, hW_pos.posSemidef⟩
  have hZ₀_eq : pt.Z₀ = pt.gain * pt.«Σ» * pt.gainᵀ := by
    ext i j
    fin_cases i; fin_cases j
    simp [pt, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
    norm_num
  have hEpi : (costEpigraphLMI pt.Z₀ pt.L pt.«Σ»).PosSemidef := by
    have hZ₀_symm : pt.Z₀.IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (hV_pos.posSemidef.isHermitian)
    rw [posSemidef_costEpigraphLMI_iff Matrix.PosDef.one hZ₀_symm, ← RobustLQRPoint.gain_eq,
      ← hZ₀_eq]
  have hLMI : ∀ i : Fin 2,
      (lyapunovLMI (spec.sys.A i) (spec.sys.B i) spec.V spec.W pt.«Σ» pt.L).PosSemidef := by
    intro i
    rw [posSemidef_lyapunovLMI_iff Matrix.PosDef.one
      (Matrix.isHermitian_iff_isSymm.mp hV_pos.isHermitian)
      (Matrix.isHermitian_iff_isSymm.mp hW_pos.isHermitian), Matrix.le_iff]
    have hsub : pt.«Σ» - ((spec.sys.A i + spec.sys.B i * (pt.L * pt.«Σ»⁻¹)) * pt.«Σ» *
        (spec.sys.A i + spec.sys.B i * (pt.L * pt.«Σ»⁻¹))ᵀ +
        spec.sys.B i * spec.V * (spec.sys.B i)ᵀ + spec.W) =
        Matrix.diagonal ![7 / 16, 1 / 2] := by
      fin_cases i <;>
      · ext r c
        fin_cases r <;> fin_cases c <;>
          simp [spec, sys, pt, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
        all_goals norm_num
    rw [hsub]
    exact Matrix.PosSemidef.diagonal fun r ↦ by fin_cases r <;> norm_num
  have hQuad : IsQuadraticallyStabilizing spec.sys pt.gain 1 ((1 / 2 : ℝ) • 1) := by
    refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), fun i ↦ ?_⟩
    rw [Matrix.le_iff]
    let X : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
        if j = 0 then (1 / 2 : ℝ) else if i = 0 then -(1 / 4) else 1 / 4
    have hdecomp : (1 - (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
        (spec.sys.A i + spec.sys.B i * pt.gain)ᵀ * 1 *
          (spec.sys.A i + spec.sys.B i * pt.gain) =
        Xᴴ * X + Matrix.diagonal ![0, 3 / 8] := by
      fin_cases i <;>
      · ext r c
        fin_cases r <;> fin_cases c <;>
          simp [X, spec, sys, pt, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
        all_goals norm_num
    rw [hdecomp]
    exact (Matrix.posSemidef_conjTranspose_mul_self X).add
      (Matrix.PosSemidef.diagonal fun r ↦ by fin_cases r <;> norm_num)
  exact ⟨spec, pt, hspec, ⟨Matrix.PosDef.one, hEpi, hLMI⟩, hQuad,
    closedLoopCost_eq_robustLQRObjective spec hZ₀_eq⟩

end SchurComplementAndRobustLQR

end Papers.arxiv_2411_16566

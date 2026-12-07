module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "An augmented
   Lagrangian trust-region method with inexact gradient evaluations to accelerate constrained
   optimization problems using model hyperreduction", arXiv:2405.14827 (arXiv:2405.14827v1),
   https://arxiv.org/abs/2405.14827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.Snapshots
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Papers.arxiv_2405_14827.ErrorCorollaries
public import Papers.arxiv_2405_14827.GeneralizedCauchy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hyperreduced Augmented Lagrangian Trust-Region Method (EQP/BTR)

Formalization of Section 4.3 (`trammo.tex` lines 191–393) of Wen & Zahr (`arXiv:2405.14827v1`):
the quadratic trust-region model `m_k`, snapshot matrices and Sirovich POD compressions,
Gram–Schmidt reduced basis construction guarantees, computable EQP tolerance indicators,
Algorithm 3 (`IsHyperreducedTRSeq`), and global convergence (`thm_globconv`, repaired with
uniform-in-`k` EQP regularity and parameter-derivative constants).

## Main declarations

- **Quadratic model**: `Papers.arxiv_2405_14827.hyperreducedQuadModel`,
  `contDiff_hyperreducedQuadModel`, `gradient_hyperreducedQuadModel_center`,
  `gradHessian_hyperreducedQuadModel`.
- **Snapshots, POD & reduced basis**: `primalSnapshots`, `adjointSnapshots`, `vecsToMatrix`,
  `podCompress`, `reducedBasis`, `orthonormal_reducedBasisCols`,
  `norm_matToCLM_reducedBasis_le_one`, `uStar_mem_romBasisRange_reducedBasis`,
  `adjointSol_mem_romBasisRange_reducedBasis`, `reducedBasisDim_le`.
- **Error indicator & Algorithm 3**: `eqpErrorIndicator`, `EqpTolCond`,
  `eqpErrorIndicator_le_of_eqpTolCond`, `IsHyperreducedTRSeq`.
- **Global convergence (`thm:globconv`)**: `UniformEqpBounds`, `thm_globconv`.

## Formalization Notes

- `eqn:tr:mk` (`trammo.tex:198`): the linear Taylor term in the paper omits `^T (μ - μ_k)`;
  `hyperreducedQuadModel` uses the true inner product `⟪∇f̃_{Φ_k}(μ_k), μ - μ_k⟫_ℝ` via
  `Optimization.quadraticModel`.
- `thm:globconv` (`trammo.tex:334-356`): global convergence requires uniform-in-`k` bounds on the
  `(AR)` and `∂_μ r̃_Φ` constants (`UniformEqpBounds`); pointwise-in-`(Φ_k, ρ_k)` `(AR)` is
  insufficient (`ErrataCounterexamples.counterexample_thm_globconv_pointwise_AR`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_14827

noncomputable section

open Filter Finset Set
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Quadratic trust-region model (`eqn:tr:mk`) -/

/-- Quadratic trust-region model `m_k(μ; θ, τ)` around `μk` approximating
`eqpReducedAugLag P Phi yTildeStar · ρ θ τ` (`eqn:tr:mk`, with the true linear term
`⟪∇f̃_Φ(μk), μ - μk⟫_ℝ`). -/
def hyperreducedQuadModel (P : ParametricHDM) {n : ℕ} (Phi : Matrix (Fin P.Nu) (Fin n) ℝ)
    (yTildeStar : E(P.Nμ) → E(n)) (μk : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc))
    (τ : ℝ) : E(P.Nμ) → ℝ :=
  Optimization.quadraticModel (eqpReducedAugLag P Phi yTildeStar μk ρ θ τ)
    (gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk)
    (Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk) μk

/-- Definitional unfolding of `hyperreducedQuadModel`. -/
lemma hyperreducedQuadModel_def (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (yTildeStar : E(P.Nμ) → E(n))
    (μk : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    hyperreducedQuadModel P Phi yTildeStar μk ρ θ τ =
      Optimization.quadraticModel (eqpReducedAugLag P Phi yTildeStar μk ρ θ τ)
        (gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk)
        (Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk)
        μk := by rfl

/-- At the trust-region center `μk`, `hyperreducedQuadModel` agrees with `eqpReducedAugLag`. -/
@[simp] theorem hyperreducedQuadModel_self (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (yTildeStar : E(P.Nμ) → E(n))
    (μk : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    hyperreducedQuadModel P Phi yTildeStar μk ρ θ τ μk =
      eqpReducedAugLag P Phi yTildeStar μk ρ θ τ := by
  rw [hyperreducedQuadModel_def P]
  exact Optimization.quadraticModel_self _ _ _ μk

/-- `hyperreducedQuadModel` is globally smooth (`C^∞`). -/
theorem contDiff_hyperreducedQuadModel (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (yTildeStar : E(P.Nμ) → E(n))
    (μk : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    ContDiff ℝ ⊤ (hyperreducedQuadModel P Phi yTildeStar μk ρ θ τ) := by
  rw [show hyperreducedQuadModel P Phi yTildeStar μk ρ θ τ =
      fun y ↦ eqpReducedAugLag P Phi yTildeStar μk ρ θ τ +
        ⟪gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk, y - μk⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - μk,
          Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk
            (y - μk)⟫_ℝ from
    funext fun y ↦ by rw [hyperreducedQuadModel_def, Optimization.quadraticModel_def]]
  have hdiff : ContDiff ℝ ⊤ (fun y : E(P.Nμ) ↦ y - μk) := contDiff_id.sub contDiff_const
  have hlin : ContDiff ℝ ⊤
      (fun y : E(P.Nμ) ↦
        ⟪gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk, y - μk⟫_ℝ) :=
    (innerSL ℝ _).contDiff.comp hdiff
  have hHdiff : ContDiff ℝ ⊤
      (fun y : E(P.Nμ) ↦
        Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk
          (y - μk)) :=
    (Optimization.gradHessian
      (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk).contDiff.comp hdiff
  have hquad : ContDiff ℝ ⊤
      (fun y : E(P.Nμ) ↦
        (1 / 2 : ℝ) * ⟪y - μk,
          Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk
            (y - μk)⟫_ℝ) :=
    contDiff_const.mul (hdiff.inner ℝ hHdiff)
  exact (contDiff_const.add hlin).add hquad

/-- At the trust-region center `μk`, `gradient (hyperreducedQuadModel ...)` matches
`gradient (eqpReducedAugLag ...)`. -/
theorem gradient_hyperreducedQuadModel_center (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (yTildeStar : E(P.Nμ) → E(n))
    (μk : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ) :
    gradient (hyperreducedQuadModel P Phi yTildeStar μk ρ θ τ) μk =
      gradient (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk := by
  rw [hyperreducedQuadModel_def, Optimization.gradient_quadraticModel_eq_adjoint]
  simp

/-- The Hessian `Optimization.gradHessian` of `hyperreducedQuadModel` at any point `x` equals the
symmetric Hessian `∇² f̃_Φ(μk)` whenever `eqpReducedAugLag` is `C²` at `μk`. -/
theorem gradHessian_hyperreducedQuadModel (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (yTildeStar : E(P.Nμ) → E(n))
    (μk x : E(P.Nμ)) (ρ : E(P.Ne)) (θ : E(P.Nc)) (τ : ℝ)
    (hcd : ContDiffAt ℝ 2 (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk) :
    Optimization.gradHessian (hyperreducedQuadModel P Phi yTildeStar μk ρ θ τ) x =
      Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk := by
  have hsym := Optimization.isSymmetric_gradHessian hcd le_rfl
  rw [hyperreducedQuadModel_def, Optimization.gradHessian_quadraticModel _ _ hsym]

private lemma isSymmetric_gradHessian_eqpReducedAugLag (P : ParametricHDM) {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne)) (Ycal : Set E(n))
    (θ : E(P.Nc)) (τ : ℝ) (yTildeStar : E(P.Nμ) → E(n))
    (hYcal_open : IsOpen Ycal) (hDcal_open : IsOpen P.Dcal)
    (hAR : EqpRegularityAt P Phi ρ Ycal θ τ yTildeStar)
    (hyTilde_mem : ∀ ν ∈ P.Dcal, yTildeStar ν ∈ Ycal)
    {μk : E(P.Nμ)} (hμk : μk ∈ P.Dcal) :
    (Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) μk :
      E(P.Nμ) →ₗ[ℝ] E(P.Nμ)).IsSymmetric := by
  have hyT_diff := hAR.differentiableOn_yTildeStar hYcal_open hDcal_open hyTilde_mem
  have hl_diff : DifferentiableOn ℝ (fun p : E(n) × E(P.Nμ) ↦ eqpAugLag P Phi p.1 p.2 ρ θ τ)
      (Ycal ×ˢ P.Dcal) :=
    hAR.l_contDiff.differentiableOn one_ne_zero
  have hev : ∀ᶠ ν in 𝓝 μk,
      DifferentiableAt ℝ (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) ν := by
    filter_upwards [hDcal_open.mem_nhds hμk] with ν hν
    have h1 := (hl_diff (yTildeStar ν, ν) ⟨hyTilde_mem ν hν, hν⟩).differentiableAt
      ((hYcal_open.prod hDcal_open).mem_nhds ⟨hyTilde_mem ν hν, hν⟩)
    have h2 := hyT_diff.differentiableAt (hDcal_open.mem_nhds hν)
    rw [show (fun ν ↦ eqpReducedAugLag P Phi yTildeStar ν ρ θ τ) =
        fun x ↦ eqpAugLag P Phi (yTildeStar x) x ρ θ τ from
      funext fun x ↦ eqpReducedAugLag_def P Phi yTildeStar x ρ θ τ]
    exact DifferentiableAt.comp ν (f := fun x ↦ (yTildeStar x, x))
      (g := fun p : E(n) × E(P.Nμ) ↦ eqpAugLag P Phi p.1 p.2 ρ θ τ)
      h1 (h2.prodMk differentiableAt_id)
  exact Optimization.isSymmetric_gradHessian_of_eventually hev

/-! ### Snapshots, POD compression, and Gram–Schmidt reduced basis (`eqn:reduc_basis`) -/

/-- Matrix formed from an indexed family of state vectors `v : Fin m → E(Nu)` as columns. -/
def vecsToMatrix {Nu m : ℕ} (v : Fin m → E(Nu)) : Matrix (Fin Nu) (Fin m) ℝ :=
  Matrix.of fun i j ↦ v j i

/-- Action of `matToCLM (vecsToMatrix v)` on standard basis vectors recovers `v j`. -/
@[simp] lemma matToCLM_vecsToMatrix_single {Nu m : ℕ} (v : Fin m → E(Nu)) (j : Fin m) :
    matToCLM (vecsToMatrix v) (EuclideanSpace.single j (1 : ℝ)) = v j := by
  ext i
  simp [matToCLM_apply, vecsToMatrix]

/-- Linear expansion of `matToCLM (vecsToMatrix v) y` as a combination of the columns `v j`. -/
lemma matToCLM_vecsToMatrix_apply {Nu m : ℕ} (v : Fin m → E(Nu)) (y : E(m)) :
    matToCLM (vecsToMatrix v) y = ∑ j : Fin m, y j • v j := by
  have hy : y = ∑ j : Fin m, y j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hy, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, matToCLM_vecsToMatrix_single]

/-- The range of `matToCLM (vecsToMatrix v)` equals `Submodule.span ℝ (Set.range v)`. -/
theorem romBasisRange_vecsToMatrix {Nu m : ℕ} (v : Fin m → E(Nu)) :
    romBasisRange (vecsToMatrix v) = Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · intro u hu
    obtain ⟨y, rfl⟩ := (mem_romBasisRange_iff (vecsToMatrix v) u).mp hu
    rw [matToCLM_vecsToMatrix_apply]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (mem_romBasisRange_iff (vecsToMatrix v) (v j)).mpr
      ⟨EuclideanSpace.single j 1, matToCLM_vecsToMatrix_single v j⟩

private lemma norm_sq_sum_smul_orthonormal {Nu m : ℕ} {v : Fin m → E(Nu)}
    (hv : Orthonormal ℝ v) (y : E(m)) :
    ‖∑ j : Fin m, y j • v j‖ ^ 2 = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hv.inner_sum (fun j ↦ y j) (fun j ↦ y j) Finset.univ,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq]

/-- Orthonormal column vectors yield `‖matToCLM (vecsToMatrix v)‖ ≤ 1`. -/
theorem norm_matToCLM_vecsToMatrix_le_one {Nu m : ℕ} {v : Fin m → E(Nu)}
    (hv : Orthonormal ℝ v) : ‖matToCLM (vecsToMatrix v)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  rw [one_mul, matToCLM_vecsToMatrix_apply]
  exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg y)).mp
    (norm_sq_sum_smul_orthonormal hv y))

/-- Primal snapshot family `U_k = [u*(μ_0), ..., u*(μ_k)]` (`eqn:tr:snapshots`). -/
def primalSnapshots (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (k : ℕ) : Fin (k + 1) → E(P.Nu) :=
  fun j ↦ uStar (μ j.val)

/-- Primal snapshot matrix `U_k ∈ ℝ^{N_u × (k + 1)}` (`eqn:tr:snapshots`). -/
def snapshotMatrixPrimal (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (k : ℕ) : Matrix (Fin P.Nu) (Fin (k + 1)) ℝ :=
  vecsToMatrix (primalSnapshots P uStar μ k)

/-- Adjoint snapshot family `V_k = [λ*(μ_0), ..., λ*(μ_k)]` (`eqn:tr:snapshots`). -/
def adjointSnapshots (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) (k : ℕ) : Fin (k + 1) → E(P.Nu) :=
  fun j ↦ adjointSolOfInvertible P (uStar (μ j.val)) (μ j.val) θ τ

/-- Adjoint snapshot matrix `V_k ∈ ℝ^{N_u × (k + 1)}` (`eqn:tr:snapshots`). -/
def snapshotMatrixAdjoint (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) (k : ℕ) : Matrix (Fin P.Nu) (Fin (k + 1)) ℝ :=
  vecsToMatrix (adjointSnapshots P uStar μ θ τ k)

/-- Previous-iteration primal snapshots `U_{k-1}` (empty at `k = 0`). -/
def prevPrimalSnapshots (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (k : ℕ) : Fin k → E(P.Nu) :=
  fun j ↦ uStar (μ j.val)

/-- Previous-iteration adjoint snapshots `V_{k-1}` (empty at `k = 0`). -/
def prevAdjointSnapshots (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) (k : ℕ) : Fin k → E(P.Nu) :=
  fun j ↦ adjointSolOfInvertible P (uStar (μ j.val)) (μ j.val) θ τ

/-- Leading `p`-mode Sirovich snapshot POD basis (`ReducedOrder.snapshotPodBasis`) for a finite
snapshot ensemble `U : Fin M → E(Nu)` with `p ≤ M`. -/
def podCompress {Nu M : ℕ} (U : Fin M → E(Nu)) (p : ℕ) (hp : p ≤ M) : Fin p → E(Nu) :=
  let heig := PaperLib.ReducedOrder.exists_isCorrelationEigenSystem U
  PaperLib.ReducedOrder.snapshotPodBasis U heig.choose heig.choose_spec.choose p hp

/-- Primal POD basis matrix `Φ_k^p = POD_{p_k}(U_{k-1})` (`eqn:tr:pod_snapshots`). -/
def primalPodBasis (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (k p : ℕ) (hp : p ≤ k) : Matrix (Fin P.Nu) (Fin p) ℝ :=
  vecsToMatrix (podCompress (prevPrimalSnapshots P uStar μ k) p hp)

/-- Adjoint POD basis matrix `Φ_k^a = POD_{q_k}(V_{k-1})` (`eqn:tr:pod_snapshots`). -/
def adjointPodBasis (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) (k q : ℕ) (hq : q ≤ k) :
    Matrix (Fin P.Nu) (Fin q) ℝ :=
  vecsToMatrix (podCompress (prevAdjointSnapshots P uStar μ θ τ k) q hq)

/-- Concatenated column family `[u*(μ_k), λ*(μ_k), ∂_μ u*(μ_0), Φ_k^p, Φ_k^a]` before
Gram–Schmidt orthonormalization (`eqn:reduc_basis`). -/
def reducedBasisRawVecs (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) : Fin (2 + P.Nμ + p + q) → E(P.Nu) :=
  fun i ↦
    if h0 : i.val = 0 then uStar (μ k)
    else if h1 : i.val = 1 then adjointSolOfInvertible P (uStar (μ k)) (μ k) θ τ
    else if hμ : i.val < 2 + P.Nμ then
      fderiv ℝ uStar (μ 0) (EuclideanSpace.single ⟨i.val - 2, by omega⟩ (1 : ℝ))
    else if hp_idx : i.val < 2 + P.Nμ + p then
      podCompress (prevPrimalSnapshots P uStar μ k) p hp ⟨i.val - (2 + P.Nμ), by omega⟩
    else
      podCompress (prevAdjointSnapshots P uStar μ θ τ k) q hq
        ⟨i.val - (2 + P.Nμ + p), by omega⟩

/-- Definitional unfolding of `reducedBasisRawVecs`. -/
lemma reducedBasisRawVecs_apply (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) (i : Fin (2 + P.Nμ + p + q)) :
    reducedBasisRawVecs P uStar μ θ τ k hp hq i =
      if h0 : i.val = 0 then uStar (μ k)
      else if h1 : i.val = 1 then adjointSolOfInvertible P (uStar (μ k)) (μ k) θ τ
      else if hμ : i.val < 2 + P.Nμ then
        fderiv ℝ uStar (μ 0) (EuclideanSpace.single ⟨i.val - 2, by omega⟩ (1 : ℝ))
      else if hp_idx : i.val < 2 + P.Nμ + p then
        podCompress (prevPrimalSnapshots P uStar μ k) p hp ⟨i.val - (2 + P.Nμ), by omega⟩
      else
        podCompress (prevAdjointSnapshots P uStar μ θ τ k) q hq
          ⟨i.val - (2 + P.Nμ + p), by omega⟩ := by rfl

/-- Full raw Gram–Schmidt matrix of dimension `N_u × (2 + N_μ + p + q)` before dropping linearly
dependent zero columns. -/
def reducedBasisRawMatrix (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) : Matrix (Fin P.Nu) (Fin (2 + P.Nμ + p + q)) ℝ :=
  vecsToMatrix (InnerProductSpace.gramSchmidtNormed ℝ
    (reducedBasisRawVecs P uStar μ θ τ k hp hq))

/-- Number of nonzero orthonormal basis vectors produced by `gramSchmidtNormed` on
`reducedBasisRawVecs`. -/
def reducedBasisDim (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) : ℕ :=
  Fintype.card {i : Fin (2 + P.Nμ + p + q) //
    InnerProductSpace.gramSchmidtNormed ℝ (reducedBasisRawVecs P uStar μ θ τ k hp hq) i ≠ 0}

/-- Full-rank orthonormal column vectors extracted from `gramSchmidtNormed`. -/
def reducedBasisCols (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    Fin (reducedBasisDim P uStar μ θ τ k hp hq) → E(P.Nu) :=
  fun j ↦
    InnerProductSpace.gramSchmidtNormed ℝ (reducedBasisRawVecs P uStar μ θ τ k hp hq)
      ((Fintype.equivFin _).symm j).1

/-- Full-rank orthonormal reduced basis matrix `Φ_k ∈ ℝ^{N_u × n_k}` (`eqn:reduc_basis`). -/
def reducedBasis (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    Matrix (Fin P.Nu) (Fin (reducedBasisDim P uStar μ θ τ k hp hq)) ℝ :=
  vecsToMatrix (reducedBasisCols P uStar μ θ τ k hp hq)

/-- Definitional unfolding of `reducedBasis`. -/
lemma reducedBasis_def (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    reducedBasis P uStar μ θ τ k hp hq =
      vecsToMatrix (reducedBasisCols P uStar μ θ τ k hp hq) := by rfl

/-- Dimension bound `n_k ≤ 2 + N_μ + p + q ≤ 2(k + 1) + N_μ` (`trammo.tex:227`). -/
theorem reducedBasisDim_le (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    reducedBasisDim P uStar μ θ τ k hp hq ≤ 2 + P.Nμ + p + q ∧
      reducedBasisDim P uStar μ θ τ k hp hq ≤ 2 * (k + 1) + P.Nμ := by
  have h1 : reducedBasisDim P uStar μ θ τ k hp hq ≤ 2 + P.Nμ + p + q := by
    unfold reducedBasisDim
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  exact ⟨h1, by omega⟩

/-- The columns of `reducedBasis` are orthonormal without any linear-independence assumption. -/
theorem orthonormal_reducedBasisCols (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    Orthonormal ℝ (reducedBasisCols P uStar μ θ τ k hp hq) := by
  let raw := reducedBasisRawVecs P uStar μ θ τ k hp hq
  have horth := InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) raw
  exact horth.comp _ (Fintype.equivFin _).symm.injective

/-- Dimension bound `n_k ≤ N_u` from orthonormality of `reducedBasisCols` in `E(N_u)`. -/
theorem reducedBasisDim_le_Nu (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    reducedBasisDim P uStar μ θ τ k hp hq ≤ P.Nu := by
  have hli := (orthonormal_reducedBasisCols P uStar μ θ τ k hp hq).linearIndependent
  simpa [finrank_euclideanSpace_fin] using hli.fintype_card_le_finrank

/-- Operator norm bound `‖matToCLM (reducedBasis ...)‖ ≤ 1`. -/
theorem norm_matToCLM_reducedBasis_le_one (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    ‖matToCLM (reducedBasis P uStar μ θ τ k hp hq)‖ ≤ 1 :=
  norm_matToCLM_vecsToMatrix_le_one (orthonormal_reducedBasisCols P uStar μ θ τ k hp hq)

/-- `matToCLM (reducedBasis ...)` is injective (full column rank). -/
theorem injective_matToCLM_reducedBasis (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    Function.Injective (matToCLM (reducedBasis P uStar μ θ τ k hp hq)) := by
  have horth := orthonormal_reducedBasisCols P uStar μ θ τ k hp hq
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hsq : ‖y‖ ^ 2 = 0 := by
    rw [← norm_sq_sum_smul_orthonormal horth y, ← matToCLM_vecsToMatrix_apply,
      ← reducedBasis_def, hy, norm_zero, sq]
    ring
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

private lemma range_gramSchmidt_equiv {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [DecidableEq H] (f : Fin N → H) :
    let g := InnerProductSpace.gramSchmidtNormed ℝ f
    let S := {i : Fin N // g i ≠ 0}
    let e := Fintype.equivFin S
    Submodule.span ℝ (Set.range fun j : Fin (Fintype.card S) ↦ g (e.symm j).1) =
      Submodule.span ℝ (Set.range f) := by
  intro g S e
  rw [← InnerProductSpace.span_gramSchmidt ℝ f, ← InnerProductSpace.span_gramSchmidtNormed_range]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩
    exact ⟨(e.symm j).1, rfl⟩
  · rintro _ ⟨i, rfl⟩
    change g i ∈ _
    by_cases h0 : g i = 0
    · rw [h0]; exact Submodule.zero_mem _
    · refine Submodule.subset_span ⟨e ⟨i, h0⟩, ?_⟩
      change g (e.symm (e ⟨i, h0⟩)).1 = g i
      rw [e.symm_apply_apply]

/-- The range of `reducedBasis` equals the full span of `reducedBasisRawVecs`
(`eqn:reduc_basis`). -/
theorem romBasisRange_reducedBasis_eq (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    romBasisRange (reducedBasis P uStar μ θ τ k hp hq) =
      Submodule.span ℝ (Set.range (reducedBasisRawVecs P uStar μ θ τ k hp hq)) := by
  classical
  rw [reducedBasis_def, romBasisRange_vecsToMatrix]
  exact range_gramSchmidt_equiv (reducedBasisRawVecs P uStar μ θ τ k hp hq)

/-- Unconditional primal snapshot inclusion `u*(μ_k) ∈ Ran Φ_k` (`trammo.tex:215`). -/
theorem uStar_mem_romBasisRange_reducedBasis (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu))
    (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ) {p q : ℕ} (k : ℕ)
    (hp : p ≤ k) (hq : q ≤ k) :
    uStar (μ k) ∈ romBasisRange (reducedBasis P uStar μ θ τ k hp hq) := by
  rw [romBasisRange_reducedBasis_eq]
  refine Submodule.subset_span ⟨⟨0, by omega⟩, ?_⟩
  simp [reducedBasisRawVecs]

/-- Unconditional adjoint snapshot inclusion `λ*(μ_k) ∈ Ran Φ_k` (`trammo.tex:215`). -/
theorem adjointSol_mem_romBasisRange_reducedBasis (P : ParametricHDM)
    (uStar : E(P.Nμ) → E(P.Nu)) (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ)
    {p q : ℕ} (k : ℕ) (hp : p ≤ k) (hq : q ≤ k) :
    adjointSolOfInvertible P (uStar (μ k)) (μ k) θ τ ∈
      romBasisRange (reducedBasis P uStar μ θ τ k hp hq) := by
  rw [romBasisRange_reducedBasis_eq]
  refine Submodule.subset_span ⟨⟨1, by omega⟩, ?_⟩
  simp [reducedBasisRawVecs]

/-- Range inclusion for the initial primal parameter sensitivities `∂_μ u*(μ_0)`
(`eqn:reduc_basis`). -/
theorem fderiv_uStar_zero_mem_romBasisRange_reducedBasis (P : ParametricHDM)
    (uStar : E(P.Nμ) → E(P.Nu)) (μ : ℕ → E(P.Nμ)) (θ : E(P.Nc)) (τ : ℝ)
    {p q : ℕ} (k : ℕ) (hp : p ≤ k) (hq : q ≤ k) (v : E(P.Nμ)) :
    fderiv ℝ uStar (μ 0) v ∈ romBasisRange (reducedBasis P uStar μ θ τ k hp hq) := by
  rw [romBasisRange_reducedBasis_eq]
  have hv : v = ∑ j : Fin P.Nμ, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext l; simp [Pi.single_apply]
  rw [hv, map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2 + j.val, by omega⟩, ?_⟩)
  have h2 : (2 + j.val : ℕ) ≠ 1 := by omega
  have h3 : 2 + j.val < 2 + P.Nμ := by omega
  simp [reducedBasisRawVecs, h2, h3]

/-! ### Computable EQP error indicator and Algorithm 3 (`alg:tr_hyp`) -/

/-- Computable EQP error indicator `φ_k` (`eqn:varphi_def`). -/
def eqpErrorIndicator (κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ : ℝ) (δ : EqpTolerances) : ℝ :=
  κ₁ * δ.δrp + κ₂ * δ.δlra + κ₃ * δ.δlga + κ₄ * τ * δ.δc + κ₅ * τ * δ.δdcy + κ₆ * τ * δ.δdcμ

/-- Definitional unfolding of `eqpErrorIndicator`. -/
lemma eqpErrorIndicator_def (κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ : ℝ) (δ : EqpTolerances) :
    eqpErrorIndicator κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ δ =
      κ₁ * δ.δrp + κ₂ * δ.δlra + κ₃ * δ.δlga +
        κ₄ * τ * δ.δc + κ₅ * τ * δ.δdcy + κ₆ * τ * δ.δdcμ := by rfl

/-- Practical EQP tolerance condition (`eqn:eqp_tol_cond` and `eqn:tr:all_constr`). -/
def EqpTolCond (κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ critNorm Δ : ℝ) (δ : EqpTolerances) : Prop :=
  δ.Nonneg ∧ 0 < δ.δdv ∧ 0 < δ.δlq ∧ 0 < δ.δrs ∧
    δ.δrp ≤ (κhat / (6 * κ₁)) * min critNorm Δ ∧
    δ.δlra ≤ (κhat / (6 * κ₂)) * min critNorm Δ ∧
    δ.δlga ≤ (κhat / (6 * κ₃)) * min critNorm Δ ∧
    δ.δc ≤ (κhat / (6 * τ * κ₄)) * min critNorm Δ ∧
    δ.δdcy ≤ (κhat / (6 * τ * κ₅)) * min critNorm Δ ∧
    δ.δdcμ ≤ (κhat / (6 * τ * κ₆)) * min critNorm Δ

/-- Definitional characterization of `EqpTolCond`. -/
theorem eqpTolCond_iff (κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ critNorm Δ : ℝ) (δ : EqpTolerances) :
    EqpTolCond κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ critNorm Δ δ ↔
      δ.Nonneg ∧ 0 < δ.δdv ∧ 0 < δ.δlq ∧ 0 < δ.δrs ∧
        δ.δrp ≤ (κhat / (6 * κ₁)) * min critNorm Δ ∧
        δ.δlra ≤ (κhat / (6 * κ₂)) * min critNorm Δ ∧
        δ.δlga ≤ (κhat / (6 * κ₃)) * min critNorm Δ ∧
        δ.δc ≤ (κhat / (6 * τ * κ₄)) * min critNorm Δ ∧
        δ.δdcy ≤ (κhat / (6 * τ * κ₅)) * min critNorm Δ ∧
        δ.δdcμ ≤ (κhat / (6 * τ * κ₆)) * min critNorm Δ := Iff.rfl

/-- Under `EqpTolCond`, the error indicator `φ_k` satisfies `φ_k ≤ κhat * min critNorm Δ`
(`eqn:tr:varphi`). -/
theorem eqpErrorIndicator_le_of_eqpTolCond {κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ critNorm Δ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hκ₄ : 0 < κ₄) (hκ₅ : 0 < κ₅) (hκ₆ : 0 < κ₆) (hτ : 0 < τ)
    {δ : EqpTolerances} (htol : EqpTolCond κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ critNorm Δ δ) :
    eqpErrorIndicator κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ δ ≤ κhat * min critNorm Δ := by
  rcases htol with ⟨_, _, _, _, h1, h2, h3, h4, h5, h6⟩
  rw [eqpErrorIndicator_def]
  have ha : κ₁ * δ.δrp ≤ (κhat / 6) * min critNorm Δ :=
    (mul_le_mul_of_nonneg_left h1 hκ₁.le).trans_eq (by field_simp [hκ₁.ne'])
  have hb : κ₂ * δ.δlra ≤ (κhat / 6) * min critNorm Δ :=
    (mul_le_mul_of_nonneg_left h2 hκ₂.le).trans_eq (by field_simp [hκ₂.ne'])
  have hc : κ₃ * δ.δlga ≤ (κhat / 6) * min critNorm Δ :=
    (mul_le_mul_of_nonneg_left h3 hκ₃.le).trans_eq (by field_simp [hκ₃.ne'])
  have hd : κ₄ * τ * δ.δc ≤ (κhat / 6) * min critNorm Δ :=
    (mul_le_mul_of_nonneg_left h4 (mul_nonneg hκ₄.le hτ.le)).trans_eq
      (by field_simp [hκ₄.ne', hτ.ne'])
  have he : κ₅ * τ * δ.δdcy ≤ (κhat / 6) * min critNorm Δ :=
    (mul_le_mul_of_nonneg_left h5 (mul_nonneg hκ₅.le hτ.le)).trans_eq
      (by field_simp [hκ₅.ne', hτ.ne'])
  have hf : κ₆ * τ * δ.δdcμ ≤ (κhat / 6) * min critNorm Δ :=
    (mul_le_mul_of_nonneg_left h6 (mul_nonneg hκ₆.le hτ.le)).trans_eq
      (by field_simp [hκ₆.ne', hτ.ne'])
  linarith

/-- Specification of Algorithm 3 (`alg:tr_hyp`): trust-region method with on-the-fly EQP
hyperreduction, snapshot POD basis updates, tolerance-controlled EQP LP weights, generalized
Cauchy step decrease, and inexact trust-region acceptance/radius updates. -/
structure IsHyperreducedTRSeq
    (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu)) (θ : E(P.Nc)) (τ : ℝ)
    (γ₁ γ₂ Δmax η₁ η₂ κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ domainVol : ℝ)
    (elemVol : Fin P.Ne → ℝ) (Rcal : Set E(P.Ne)) (Xi : ℕ → Set E(P.Nμ))
    (μ checkμ : ℕ → E(P.Nμ)) (Δ ϱ : ℕ → ℝ) (p q : ℕ → ℕ)
    (hp : ∀ k, p k ≤ k) (hq : ∀ k, q k ≤ k)
    (yHatStar lamHatStar : ∀ k, E(P.Nμ) → E(reducedBasisDim P uStar μ θ τ k (hp k) (hq k)))
    (dyHatStar : ∀ k, E(P.Nμ) →
      (E(P.Nμ) →L[ℝ] E(reducedBasisDim P uStar μ θ τ k (hp k) (hq k))))
    (yTildeStar : ∀ k, E(P.Ne) → E(P.Nμ) →
      E(reducedBasisDim P uStar μ θ τ k (hp k) (hq k)))
    (δ : ℕ → EqpTolerances) (ρ : ℕ → E(P.Ne)) : Prop where
  /-- Positive frozen penalty parameter `τ > 0`. -/
  τ_pos : 0 < τ
  /-- Positive tolerance scaling parameters `κhat, κ₁, ..., κ₆ > 0`. -/
  κhat_pos : 0 < κhat
  κ₁_pos : 0 < κ₁
  κ₂_pos : 0 < κ₂
  κ₃_pos : 0 < κ₃
  κ₄_pos : 0 < κ₄
  κ₅_pos : 0 < κ₅
  κ₆_pos : 0 < κ₆
  /-- Each EQP training set `Xi k` lies inside `P.Dcal` and contains the current iterate `μ k`. -/
  Xi_sub : ∀ k, Xi k ⊆ P.Dcal
  μ_mem_Xi : ∀ k, μ k ∈ Xi k
  /-- Weight admissibility `allOnesWeights ∈ Rcal` and `∀ k, ρ k ∈ Rcal`. -/
  allOnes_mem_Rcal : allOnesWeights P.Ne ∈ Rcal
  ρ_mem_Rcal : ∀ k, ρ k ∈ Rcal
  /-- EQP tolerances satisfy `EqpTolCond` (`eqn:eqp_tol_cond`) at every step `k`. -/
  eqp_tol_cond : ∀ k,
    let Phi := reducedBasis P uStar μ θ τ k (hp k) (hq k)
    let mk := hyperreducedQuadModel P Phi (yTildeStar k (ρ k)) (μ k) (ρ k) θ τ
    EqpTolCond κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ
      ‖critMeasure mk P.μl P.μu (μ k)‖ (Δ k) (δ k)
  /-- EQP weights `ρ k` solve the EQP training LP (`eqn:tr:compute_eqp_weights`). -/
  eqp_weights_opt : ∀ k,
    let Phi := reducedBasis P uStar μ θ τ k (hp k) (hq k)
    IsEqpOptimalWeights P Phi (Xi k) (yHatStar k) (lamHatStar k) (dyHatStar k)
      θ τ domainVol elemVol (δ k) (ρ k)
  /-- Step 2 of Algorithm 3: `checkμ k` improves on the generalized Cauchy point. -/
  step_cauchy : ∀ k,
    let Phi := reducedBasis P uStar μ θ τ k (hp k) (hq k)
    let mk := hyperreducedQuadModel P Phi (yTildeStar k (ρ k)) (μ k) (ρ k) θ τ
    mk (checkμ k) ≤
      mk (generalizedCauchyPoint P.μl P.μu (μ k) (Δ k)
        (gradient mk (μ k)) (Optimization.gradHessian mk (μ k)))
  /-- Steps 3–5 of Algorithm 3 match Algorithm 1 (`IsInexactTRSeq`). -/
  tr_seq : IsInexactTRSeq (fun ν ↦ reducedAugLag P uStar ν θ τ)
    (fun k ↦ hyperreducedQuadModel P (reducedBasis P uStar μ θ τ k (hp k) (hq k))
      (yTildeStar k (ρ k)) (μ k) (ρ k) θ τ)
    P.μl P.μu P.Dcal γ₁ γ₂ Δmax η₁ η₂ μ checkμ Δ ϱ

/-! ### Global convergence of Algorithm 3 (`thm:globconv`) -/

/-- Uniform-in-`k` `(AR)` Lipschitz, inverse-Jacobian, constraint, and `∂_μ r̃_Φ` constants across
all trust-region iterates `(Φ_k, ρ_k, Ycal_k)`, repairing the missing uniformity requirement in
`thm:globconv` (`trammo.tex:334-356`). -/
def UniformEqpBounds
    (P : ParametricHDM) (θ : E(P.Nc)) (τ : ℝ)
    {n : ℕ → ℕ} (Phi : ∀ k, Matrix (Fin P.Nu) (Fin (n k)) ℝ)
    (Ycal : ∀ k, Set E(n k)) (ρ : ℕ → E(P.Ne)) : Prop :=
  ∃ (LℓT LryT LlyT LrmuT LlmuT : NNReal) (MDT MrmuT ζ1T : ℝ),
    0 ≤ MDT ∧ 0 ≤ MrmuT ∧ 0 ≤ ζ1T ∧
    (∀ k, ∀ ν ∈ P.Dcal,
      LipschitzOnWith LℓT (fun y ↦ eqpAugLag P (Phi k) y ν (ρ k) θ τ) (Ycal k)) ∧
    (∀ k, ∀ ν ∈ P.Dcal,
      LipschitzOnWith LryT
        (fun y ↦ fderiv ℝ (fun w ↦ eqpResidual P (Phi k) w ν (ρ k)) y) (Ycal k)) ∧
    (∀ k, ∀ ν ∈ P.Dcal,
      LipschitzOnWith LlyT
        (fun y ↦ fderiv ℝ (fun w ↦ eqpAugLag P (Phi k) w ν (ρ k) θ τ) y) (Ycal k)) ∧
    (∀ k, ∀ ν ∈ P.Dcal,
      LipschitzOnWith LrmuT
        (fun y ↦ fderiv ℝ (fun ω ↦ eqpResidual P (Phi k) y ω (ρ k)) ν) (Ycal k)) ∧
    (∀ k, ∀ ν ∈ P.Dcal,
      LipschitzOnWith LlmuT
        (fun y ↦ fderiv ℝ (fun ω ↦ eqpAugLag P (Phi k) y ω (ρ k) θ τ) ν) (Ycal k)) ∧
    (∀ k, ∀ y ∈ Ycal k, ∀ ν ∈ P.Dcal,
      ‖eqpSideConstraint P (Phi k) y ν (ρ k)‖ ≤ ζ1T) ∧
    (∀ k, ∀ y₁ ∈ Ycal k, ∀ y₂ ∈ Ycal k, ∀ ν ∈ P.Dcal,
      (eqpJacobianAvg P (Phi k) y₁ y₂ ν (ρ k)).IsInvertible ∧
        ‖(eqpJacobianAvg P (Phi k) y₁ y₂ ν (ρ k)).inverse‖ ≤ MDT) ∧
    (∀ k, ∀ y ∈ Ycal k, ∀ ν ∈ P.Dcal,
      ‖fderiv ℝ (fun ω ↦ eqpResidual P (Phi k) y ω (ρ k)) ν‖ ≤ MrmuT)

/-- Definitional characterization of `UniformEqpBounds`. -/
theorem uniformEqpBounds_iff (P : ParametricHDM) (θ : E(P.Nc)) (τ : ℝ)
    {n : ℕ → ℕ} (Phi : ∀ k, Matrix (Fin P.Nu) (Fin (n k)) ℝ)
    (Ycal : ∀ k, Set E(n k)) (ρ : ℕ → E(P.Ne)) :
    UniformEqpBounds P θ τ Phi Ycal ρ ↔
      ∃ (LℓT LryT LlyT LrmuT LlmuT : NNReal) (MDT MrmuT ζ1T : ℝ),
        0 ≤ MDT ∧ 0 ≤ MrmuT ∧ 0 ≤ ζ1T ∧
        (∀ k, ∀ ν ∈ P.Dcal,
          LipschitzOnWith LℓT (fun y ↦ eqpAugLag P (Phi k) y ν (ρ k) θ τ) (Ycal k)) ∧
        (∀ k, ∀ ν ∈ P.Dcal,
          LipschitzOnWith LryT
            (fun y ↦ fderiv ℝ (fun w ↦ eqpResidual P (Phi k) w ν (ρ k)) y) (Ycal k)) ∧
        (∀ k, ∀ ν ∈ P.Dcal,
          LipschitzOnWith LlyT
            (fun y ↦ fderiv ℝ (fun w ↦ eqpAugLag P (Phi k) w ν (ρ k) θ τ) y) (Ycal k)) ∧
        (∀ k, ∀ ν ∈ P.Dcal,
          LipschitzOnWith LrmuT
            (fun y ↦ fderiv ℝ (fun ω ↦ eqpResidual P (Phi k) y ω (ρ k)) ν) (Ycal k)) ∧
        (∀ k, ∀ ν ∈ P.Dcal,
          LipschitzOnWith LlmuT
            (fun y ↦ fderiv ℝ (fun ω ↦ eqpAugLag P (Phi k) y ω (ρ k) θ τ) ν) (Ycal k)) ∧
        (∀ k, ∀ y ∈ Ycal k, ∀ ν ∈ P.Dcal,
          ‖eqpSideConstraint P (Phi k) y ν (ρ k)‖ ≤ ζ1T) ∧
        (∀ k, ∀ y₁ ∈ Ycal k, ∀ y₂ ∈ Ycal k, ∀ ν ∈ P.Dcal,
          (eqpJacobianAvg P (Phi k) y₁ y₂ ν (ρ k)).IsInvertible ∧
            ‖(eqpJacobianAvg P (Phi k) y₁ y₂ ν (ρ k)).inverse‖ ≤ MDT) ∧
        (∀ k, ∀ y ∈ Ycal k, ∀ ν ∈ P.Dcal,
          ‖fderiv ℝ (fun ω ↦ eqpResidual P (Phi k) y ω (ρ k)) ν‖ ≤ MrmuT) := by rfl

private lemma grad_err_le_scaled_indicator
    {k3 k4 sNu sn sNμ sNc ζ2 ζ3 ζ1T nPhi τ κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ : ℝ} {δ : EqpTolerances}
    (hk3 : 0 < k3) (hk4 : 0 < k4) (hζ2 : 0 ≤ ζ2) (hτ : 0 < τ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hκ₃ : 0 < κ₃)
    (hκ₄ : 0 < κ₄) (hκ₅ : 0 < κ₅) (hκ₆ : 0 < κ₆)
    (hsNc : 0 ≤ sNc) (hsn : sn ≤ sNu) (hnPhi : nPhi ≤ 1)
    (hδrp : 0 ≤ δ.δrp) (hδlra : 0 ≤ δ.δlra) (hδlga : 0 ≤ δ.δlga)
    (hδc : 0 ≤ δ.δc) (hδdcμ : 0 ≤ δ.δdcμ) (hδdcy : 0 ≤ δ.δdcy) :
    let κ₁_ub := k3 * sNu + 1
    let κ₂_ub := k4 * sNu + 1
    let κ₃_ub := sNμ + 1
    let κ₄_ub := (k4 * (ζ2 * sNc) + ζ3 * sNc) / τ + 1
    let κ₅_ub := k4 * (sNc * ζ1T) / τ + 1
    let κ₆_ub := ζ1T * sNc / τ + 1
    let R := max (max (κ₁_ub / κ₁) (κ₂_ub / κ₂))
      (max (max (κ₃_ub / κ₃) (κ₄_ub / κ₄)) (max (κ₅_ub / κ₅) (κ₆_ub / κ₆)))
    (k3 * sn + 1) * δ.δrp + (k4 * sn + 1) * δ.δlra + sNμ * δ.δlga +
        ((k4 * (ζ2 * nPhi * sNc) + ζ3 * sNc) / τ + 1) * τ * δ.δc +
        (k4 * (sNc * ζ1T) / τ + 1) * τ * δ.δdcy +
        (ζ1T * sNc / τ + 1) * τ * δ.δdcμ ≤
      R * eqpErrorIndicator κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ δ := by
  intro κ₁_ub κ₂_ub κ₃_ub κ₄_ub κ₅_ub κ₆_ub R
  have hR1 : κ₁_ub ≤ R * κ₁ := (div_le_iff₀ hκ₁).mp ((le_max_left _ _).trans (le_max_left _ _))
  have hR2 : κ₂_ub ≤ R * κ₂ := (div_le_iff₀ hκ₂).mp ((le_max_right _ _).trans (le_max_left _ _))
  have hR3 : κ₃_ub ≤ R * κ₃ := (div_le_iff₀ hκ₃).mp
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hR4 : κ₄_ub ≤ R * κ₄ := (div_le_iff₀ hκ₄).mp
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hR5 : κ₅_ub ≤ R * κ₅ := (div_le_iff₀ hκ₅).mp
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hR6 : κ₆_ub ≤ R * κ₆ := (div_le_iff₀ hκ₆).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hc1 : k3 * sn + 1 ≤ κ₁_ub := by dsimp [κ₁_ub]; nlinarith
  have hc2 : k4 * sn + 1 ≤ κ₂_ub := by dsimp [κ₂_ub]; nlinarith
  have hc3 : sNμ ≤ κ₃_ub := by dsimp [κ₃_ub]; linarith
  have hc4 : (k4 * (ζ2 * nPhi * sNc) + ζ3 * sNc) / τ + 1 ≤ κ₄_ub := by
    dsimp [κ₄_ub]
    have hmul : ζ2 * nPhi * sNc ≤ ζ2 * sNc :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hζ2 hnPhi) hsNc
    have hnum : k4 * (ζ2 * nPhi * sNc) + ζ3 * sNc ≤ k4 * (ζ2 * sNc) + ζ3 * sNc := by nlinarith
    exact add_le_add_left (div_le_div_of_nonneg_right hnum hτ.le) 1
  have h1 : (k3 * sn + 1) * δ.δrp ≤ R * (κ₁ * δ.δrp) :=
    (mul_le_mul_of_nonneg_right (hc1.trans hR1) hδrp).trans_eq (mul_assoc _ _ _)
  have h2 : (k4 * sn + 1) * δ.δlra ≤ R * (κ₂ * δ.δlra) :=
    (mul_le_mul_of_nonneg_right (hc2.trans hR2) hδlra).trans_eq (mul_assoc _ _ _)
  have h3 : sNμ * δ.δlga ≤ R * (κ₃ * δ.δlga) :=
    (mul_le_mul_of_nonneg_right (hc3.trans hR3) hδlga).trans_eq (mul_assoc _ _ _)
  have h4 : ((k4 * (ζ2 * nPhi * sNc) + ζ3 * sNc) / τ + 1) * τ * δ.δc ≤ R * (κ₄ * τ * δ.δc) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc4.trans hR4) hτ.le) hδc).trans_eq
      (by ring)
  have h5 : (k4 * (sNc * ζ1T) / τ + 1) * τ * δ.δdcy ≤ R * (κ₅ * τ * δ.δdcy) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR5 hτ.le) hδdcy).trans_eq (by ring)
  have h6 : (ζ1T * sNc / τ + 1) * τ * δ.δdcμ ≤ R * (κ₆ * τ * δ.δdcμ) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR6 hτ.le) hδdcμ).trans_eq (by ring)
  rw [eqpErrorIndicator_def]
  linarith

/-- **Theorem 3 (`thm:globconv`), repaired**: under `(AT1)`, `(AT3)`, `(AH1)-(AH11)` +
`HdmParamDerivBounded`, and `(AR1)-(AR11)` with uniform-in-`k` constants `UniformEqpBounds`,
Algorithm 3 (`IsHyperreducedTRSeq`) satisfies `liminf ‖χ_{m_k}(μ_k)‖ = 0` and `liminf ‖χ(μ_k)‖ = 0`
regardless of `p_k, q_k`. -/
theorem thm_globconv
    {P : ParametricHDM} {uStar : E(P.Nμ) → E(P.Nu)} {θ : E(P.Nc)} {τ : ℝ}
    {γ₁ γ₂ Δmax η₁ η₂ κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ domainVol : ℝ}
    {elemVol : Fin P.Ne → ℝ} {Rcal : Set E(P.Ne)} {Xi : ℕ → Set E(P.Nμ)}
    {μ checkμ : ℕ → E(P.Nμ)} {Δ ϱ : ℕ → ℝ} {p q : ℕ → ℕ}
    {hp : ∀ k, p k ≤ k} {hq : ∀ k, q k ≤ k}
    {yHatStar lamHatStar : ∀ k, E(P.Nμ) →
      E(reducedBasisDim P uStar μ θ τ k (hp k) (hq k))}
    {dyHatStar : ∀ k, E(P.Nμ) →
      (E(P.Nμ) →L[ℝ] E(reducedBasisDim P uStar μ θ τ k (hp k) (hq k)))}
    {yTildeStar : ∀ k, E(P.Ne) → E(P.Nμ) →
      E(reducedBasisDim P uStar μ θ τ k (hp k) (hq k))}
    {δ : ℕ → EqpTolerances} {ρ : ℕ → E(P.Ne)}
    (hseq : IsHyperreducedTRSeq P uStar θ τ γ₁ γ₂ Δmax η₁ η₂ κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆
      domainVol elemVol Rcal Xi μ checkμ Δ ϱ p q hp hq yHatStar lamHatStar dyHatStar
      yTildeStar δ ρ)
    {Ucal : Set E(P.Nu)} (hUcal_open : IsOpen Ucal) (hUcal_conv : Convex ℝ Ucal)
    (Ycal : ∀ k, Set E(reducedBasisDim P uStar μ θ τ k (hp k) (hq k)))
    (hYcal_open : ∀ k, IsOpen (Ycal k)) (hYcal_conv : ∀ k, Convex ℝ (Ycal k))
    (hF_cd : ContDiffOn ℝ 2 (fun ν ↦ reducedAugLag P uStar ν θ τ) P.Dcal)
    (hF_bdd : BddBelow ((fun ν ↦ reducedAugLag P uStar ν θ τ) ''
      Optimization.euclideanBox P.μl P.μu))
    (hhess_bnd : ∃ ζ₁ > 0, ∃ ζ₂ > 1,
      (∀ x ∈ P.Dcal, ‖Optimization.gradHessian (fun ν ↦ reducedAugLag P uStar ν θ τ) x‖ ≤ ζ₁) ∧
      (∀ k, ‖Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P
        (reducedBasis P uStar μ θ τ k (hp k) (hq k))
        (yTildeStar k (ρ k)) ν (ρ k) θ τ) (μ k)‖ ≤ ζ₂ - 1))
    (hAH : HdmRegularity P Ucal θ τ uStar)
    (hB_hdm : HdmParamDerivBounded P Ucal)
    (huStar_mem : ∀ ν ∈ P.Dcal, uStar ν ∈ Ucal)
    (hAR : ∀ k, EqpRegularity P (reducedBasis P uStar μ θ τ k (hp k) (hq k))
      Rcal (Ycal k) θ τ (yTildeStar k))
    (hAR_unif : UniformEqpBounds P θ τ
      (fun k ↦ reducedBasis P uStar μ θ τ k (hp k) (hq k)) Ycal ρ)
    (hyHat_sol : ∀ k, IsUniqueRomPrimalSol P
      (reducedBasis P uStar μ θ τ k (hp k) (hq k)) (yHatStar k))
    (hlamHat : ∀ k, ∀ ν ∈ Xi k, romAdjointResidual P
      (reducedBasis P uStar μ θ τ k (hp k) (hq k))
      (lamHatStar k ν) (yHatStar k ν) ν θ τ = 0)
    (hyHat_mem : ∀ k, ∀ ν ∈ Xi k, yHatStar k ν ∈ Ycal k)
    (hyTilde_mem : ∀ k, ∀ ν ∈ P.Dcal, yTildeStar k (ρ k) ν ∈ Ycal k) :
    let F := fun ν ↦ reducedAugLag P uStar ν θ τ
    let m := fun k ↦ hyperreducedQuadModel P
      (reducedBasis P uStar μ θ τ k (hp k) (hq k)) (yTildeStar k (ρ k)) (μ k) (ρ k) θ τ
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun k ↦ ‖critMeasure (m k) P.μl P.μu (μ k)‖) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun k ↦ ‖critMeasure (m k) P.μl P.μu (μ k)‖) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun k ↦ ‖critMeasure F P.μl P.μu (μ k)‖) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun k ↦ ‖critMeasure F P.μl P.μu (μ k)‖) ∧
      Filter.liminf (fun k ↦ ‖critMeasure (m k) P.μl P.μu (μ k)‖) Filter.atTop = 0 ∧
      Filter.liminf (fun k ↦ ‖critMeasure F P.μl P.μu (μ k)‖) Filter.atTop = 0 ∧
      (∀ ε > 0, ∀ K : ℕ, ∃ k ≥ K,
        ‖critMeasure (m k) P.μl P.μu (μ k)‖ < ε ∧ ‖critMeasure F P.μl P.μu (μ k)‖ < ε) := by
  intro F m
  obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hF_hess, hfT_hess⟩ := hhess_bnd
  obtain ⟨ζ1, ζ2, ζ3, _, hζ2_c, hζ3_c, hcb⟩ := hAH.c_bounded
  let Phi := fun k ↦ reducedBasis P uStar μ θ τ k (hp k) (hq k)
  have hsym : ∀ k : ℕ, (Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P (Phi k)
      (yTildeStar k (ρ k)) ν (ρ k) θ τ) (μ k) : E(P.Nμ) →ₗ[ℝ] E(P.Nμ)).IsSymmetric :=
    fun k ↦ isSymmetric_gradHessian_eqpReducedAugLag P (Phi k) (ρ k) (Ycal k) θ τ
      (yTildeStar k (ρ k)) (hYcal_open k) hseq.tr_seq.isOpen_Dcal
      ((eqpRegularity_iff P (Phi k) Rcal (Ycal k) θ τ (yTildeStar k)).mp
        (hAR k) (ρ k) (hseq.ρ_mem_Rcal k))
      (hyTilde_mem k) (hseq.tr_seq.box_subset_Dcal (hseq.tr_seq.μ_mem k))
  have hm_hess : ∀ k : ℕ, ∀ x ∈ P.Dcal, ‖Optimization.gradHessian (m k) x‖ ≤ ζ₂ - 1 := by
    intro k x _
    rw [show m k = hyperreducedQuadModel P (Phi k) (yTildeStar k (ρ k)) (μ k) (ρ k) θ τ from rfl,
      hyperreducedQuadModel_def, Optimization.gradHessian_quadraticModel _ _ (hsym k)]
    exact hfT_hess k
  have hbeta : ∀ k : ℕ,
      betaCurvature (Optimization.euclideanBox P.μl P.μu) (m k) (μ k) (Δ k) ≤ ζ₂ := by
    intro k
    have hle := betaCurvature_le_of_hess_le (C := Optimization.euclideanBox P.μl P.μu)
      (mk := m k) (μk := μ k) (Δk := Δ k) (M := ζ₂ - 1) (by linarith)
      fun x hx ↦ by
        rw [mem_trustRegionSet_iff] at hx
        exact hm_hess k x (hseq.tr_seq.box_subset_Dcal hx.1)
    linarith
  have hgrad_err : ∃ ξ > 0, ∀ k : ℕ,
      ‖gradient (m k) (μ k) - gradient F (μ k)‖ ≤
        ξ * min ‖critMeasure (m k) P.μl P.μu (μ k)‖ (Δ k) := by
    rcases hAR_unif with ⟨LℓT, LryT, LlyT, LrmuT, LlmuT, MDT, MrmuT, ζ1T,
      hMDT_nn, hMrmuT_nn, hζ1T_nn, hl_lip, hr_dy_lip, hl_dy_lip, hr_dmu_lip, hl_dmu_lip,
      hc_bnd, hD_inv_bnd, hr_dmu_bnd⟩
    let k3 := MDT * ((LrmuT : ℝ) * (MDT * LℓT) + LlmuT) +
      MrmuT * (MDT ^ 2 * ((LryT : ℝ) * (MDT * LℓT) + LlyT)) + 1
    let k4 := MrmuT * MDT + 1
    let κ₁_ub := k3 * Real.sqrt P.Nu + 1
    let κ₂_ub := k4 * Real.sqrt P.Nu + 1
    let κ₃_ub := Real.sqrt P.Nμ + 1
    let κ₄_ub := (k4 * (ζ2 * Real.sqrt P.Nc) + ζ3 * Real.sqrt P.Nc) / τ + 1
    let κ₅_ub := k4 * (Real.sqrt P.Nc * ζ1T) / τ + 1
    let κ₆_ub := ζ1T * Real.sqrt P.Nc / τ + 1
    have hτ := hseq.τ_pos
    have hk3_pos : 0 < k3 := by dsimp [k3]; positivity
    have hk4_pos : 0 < k4 := by dsimp [k4]; positivity
    have hκ₁_pos : 0 < κ₁_ub := by dsimp [κ₁_ub]; positivity
    let R := max (max (κ₁_ub / κ₁) (κ₂_ub / κ₂))
      (max (max (κ₃_ub / κ₃) (κ₄_ub / κ₄)) (max (κ₅_ub / κ₅) (κ₆_ub / κ₆)))
    have hR_pos : 0 < R := lt_of_lt_of_le (div_pos hκ₁_pos hseq.κ₁_pos)
      ((le_max_left _ _).trans (le_max_left _ _))
    refine ⟨R * κhat, mul_pos hR_pos hseq.κhat_pos, fun k ↦ ?_⟩
    have hfeas := ((isEqpOptimalWeights_iff P (Phi k) (Xi k) (yHatStar k) (lamHatStar k)
      (dyHatStar k) θ τ domainVol elemVol (δ k) (ρ k)).mp (hseq.eqp_weights_opt k)).1
    rw [eqpFeasibleWeights_def, eqpConstraintIntersection_def] at hfeas
    rcases hfeas with
      ⟨_, ⟨⟨⟨⟨⟨⟨⟨⟨_, h_rp⟩, h_lra⟩, h_lga⟩, h_c⟩, h_dcμ⟩, h_dcy⟩, _⟩, _⟩⟩
    have hARk := (eqpRegularity_iff P (Phi k) Rcal (Ycal k) θ τ (yTildeStar k)).mp
      (hAR k) (ρ k) (hseq.ρ_mem_Rcal k)
    have hrom_inv : ∀ ν ∈ Xi k,
        ((fderiv ℝ (fun w ↦ romResidual P (Phi k) w ν) (yHatStar k ν)).adjoint).IsInvertible :=
      fun ν hνX ↦ romAdjoint_isInvertible_of_eqpRegularity P (Phi k) (hAR k)
        hseq.allOnes_mem_Rcal (hyHat_mem k ν hνX) (hseq.Xi_sub k hνX)
    have hexp := cor_qoi_grad_errbnd_explicit P (Phi k) (ρ k) Ucal (Ycal k) θ τ hτ (Xi k)
      (hseq.Xi_sub k) uStar (yHatStar k) (lamHatStar k) (yTildeStar k (ρ k))
      hUcal_open hUcal_conv (hYcal_open k) (hYcal_conv k) hseq.tr_seq.isOpen_Dcal
      hAH hB_hdm hcb hζ2_c hARk.r_contDiff hARk.l_contDiff hARk.c_contDiff
      (hl_lip k) (hr_dy_lip k) (hl_dy_lip k) (hr_dmu_lip k) (hl_dmu_lip k)
      (fun y hy ν hν ↦ hc_bnd k y hy ν hν) hζ1T_nn hMDT_nn
      (fun y₁ hy₁ y₂ hy₂ ν hν ↦ hD_inv_bnd k y₁ hy₁ y₂ hy₂ ν hν)
      hARk.unique_sol_bounded.1
      (fun y hy ν hν ↦ hr_dmu_bnd k y hy ν hν)
      hMrmuT_nn (hyHat_sol k) hrom_inv (hlamHat k)
      huStar_mem (hyHat_mem k) (hyTilde_mem k)
      ⟨⟨⟨⟨⟨h_rp, h_lra⟩, h_lga⟩, h_c⟩, h_dcμ⟩, h_dcy⟩
      (μ k) (hseq.μ_mem_Xi k)
      (uStar_mem_romBasisRange_reducedBasis P uStar μ θ τ k (hp k) (hq k))
      (adjointSol_mem_romBasisRange_reducedBasis P uStar μ θ τ k (hp k) (hq k))
    have hgrad_eq : gradient (m k) (μ k) =
        gradient (fun ν ↦ eqpReducedAugLag P (Phi k) (yTildeStar k (ρ k)) ν (ρ k) θ τ) (μ k) :=
      gradient_hyperreducedQuadModel_center P (Phi k) _ (μ k) (ρ k) θ τ
    rcases (EqpTolerances.nonneg_iff _).mp (hseq.eqp_tol_cond k).1 with
      ⟨_, hδrp_nn, hδlra_nn, hδlga_nn, hδc_nn, hδdcμ_nn, hδdcy_nn, _, _⟩
    have hn_le : Real.sqrt (reducedBasisDim P uStar μ θ τ k (hp k) (hq k)) ≤ Real.sqrt P.Nu :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (reducedBasisDim_le_Nu P uStar μ θ τ k (hp k) (hq k)))
    have hPhi_le : ‖matToCLM (Phi k)‖ ≤ 1 :=
      norm_matToCLM_reducedBasis_le_one P uStar μ θ τ k (hp k) (hq k)
    have hscale := grad_err_le_scaled_indicator (sNμ := Real.sqrt P.Nμ) (ζ3 := ζ3) (ζ1T := ζ1T)
      hk3_pos hk4_pos hζ2_c hτ hseq.κ₁_pos hseq.κ₂_pos hseq.κ₃_pos hseq.κ₄_pos hseq.κ₅_pos
      hseq.κ₆_pos (Real.sqrt_nonneg P.Nc) hn_le hPhi_le
      hδrp_nn hδlra_nn hδlga_nn hδc_nn hδdcμ_nn hδdcy_nn
    have hind_le : eqpErrorIndicator κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ (δ k) ≤
        κhat * min ‖critMeasure (m k) P.μl P.μu (μ k)‖ (Δ k) :=
      eqpErrorIndicator_le_of_eqpTolCond hseq.κ₁_pos hseq.κ₂_pos hseq.κ₃_pos
        hseq.κ₄_pos hseq.κ₅_pos hseq.κ₆_pos hτ (hseq.eqp_tol_cond k)
    calc ‖gradient (m k) (μ k) - gradient F (μ k)‖
        = ‖gradient F (μ k) -
            gradient (fun ν ↦ eqpReducedAugLag P (Phi k) (yTildeStar k (ρ k)) ν (ρ k) θ τ)
              (μ k)‖ := by rw [hgrad_eq, norm_sub_rev]
      _ ≤ R * eqpErrorIndicator κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ τ (δ k) := hexp.trans hscale
      _ ≤ R * (κhat * min ‖critMeasure (m k) P.μl P.μu (μ k)‖ (Δ k)) :=
          mul_le_mul_of_nonneg_left hind_le hR_pos.le
      _ = (R * κhat) * min ‖critMeasure (m k) P.μl P.μu (μ k)‖ (Δ k) := by ring
  have hcauchy : ∃ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      κ * ‖critMeasure (m k) P.μl P.μu (μ k)‖ *
          min (‖critMeasure (m k) P.μl P.μu (μ k)‖ /
            betaCurvature (Optimization.euclideanBox P.μl P.μu) (m k) (μ k) (Δ k)) (Δ k) ≤
        m k (μ k) - m k (checkμ k) := by
    refine ⟨1 / (4 * (max P.Nμ 1 : ℝ) ^ 2), cauchyDecrease_const_mem_Ioo P.Nμ, fun k ↦ ?_⟩
    have hsymk := hsym k
    have hstep : Optimization.quadraticModel
          (eqpReducedAugLag P (Phi k) (yTildeStar k (ρ k)) (μ k) (ρ k) θ τ)
          (gradient (fun ν ↦ eqpReducedAugLag P (Phi k) (yTildeStar k (ρ k)) ν (ρ k) θ τ) (μ k))
          (Optimization.gradHessian
            (fun ν ↦ eqpReducedAugLag P (Phi k) (yTildeStar k (ρ k)) ν (ρ k) θ τ) (μ k))
          (μ k) (checkμ k) ≤
        Optimization.quadraticModel
          (eqpReducedAugLag P (Phi k) (yTildeStar k (ρ k)) (μ k) (ρ k) θ τ)
          (gradient (fun ν ↦ eqpReducedAugLag P (Phi k) (yTildeStar k (ρ k)) ν (ρ k) θ τ) (μ k))
          (Optimization.gradHessian
            (fun ν ↦ eqpReducedAugLag P (Phi k) (yTildeStar k (ρ k)) ν (ρ k) θ τ) (μ k))
          (μ k)
          (generalizedCauchyPoint P.μl P.μu (μ k) (Δ k)
            (gradient (m k) (μ k)) (Optimization.gradHessian (m k) (μ k))) :=
      hseq.step_cauchy k
    rw [show m k = hyperreducedQuadModel P (Phi k) (yTildeStar k (ρ k)) (μ k) (ρ k) θ τ from rfl,
      gradient_hyperreducedQuadModel_center P (Phi k) _ (μ k) (ρ k) θ τ,
      hyperreducedQuadModel_def, Optimization.gradHessian_quadraticModel _ _ hsymk] at hstep
    exact cauchyDecrease_of_le_generalizedCauchyPoint
      (hseq.tr_seq.μ_mem k) (hseq.tr_seq.radius_pos_and_le_max k).1 _ _ hsymk hstep
  have hreg : InexactTRRegularity F m P.μl P.μu P.Dcal μ checkμ Δ :=
    { F_contDiffOn := hF_cd
      F_bddBelow := hF_bdd
      m_contDiffOn := fun k ↦ (contDiff_hyperreducedQuadModel P (Phi k)
        (yTildeStar k (ρ k)) (μ k) (ρ k) θ τ).contDiffOn.of_le le_top
      exists_hessian_bounds := ⟨ζ₁, hζ₁, ζ₂, hζ₂, hF_hess, hm_hess⟩
      exists_beta_bound := ⟨ζ₂, by linarith, hbeta⟩
      exists_grad_err_bound := hgrad_err
      exists_cauchy_decrease := hcauchy }
  exact thm_xi_m_zero hreg hseq.tr_seq

end

end Papers.arxiv_2405_14827

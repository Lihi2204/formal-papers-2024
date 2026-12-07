module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v3), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14174.LQGDefs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Coupled Kullback–Leibler Regularized Riccati Recursion and Stage Expectation Identities

Stagewise coupled KL-regularized Riccati operators, backward quadratic value recursions,
positive-semidefiniteness and admissibility invariants, and product-measure and Gaussian stage
Bellman expectation identities for Lidard et al., *Blending Data-Driven Priors in Dynamic Games*
(`arXiv:2402.14174v3`).

## Main declarations

* `Papers.arxiv_2402_14174.playerControlHessian`, `Papers.arxiv_2402_14174.eqCov`,
  `Papers.arxiv_2402_14174.coupledRiccatiLin`, `Papers.arxiv_2402_14174.IsStageRiccatiSolution`,
  `Papers.arxiv_2402_14174.existsUnique_stageRiccatiSolution_of_bijective`.
* `Papers.arxiv_2402_14174.closedLoopA`, `Papers.arxiv_2402_14174.closedLoopDrift`,
  `Papers.arxiv_2402_14174.stepZ`, `Papers.arxiv_2402_14174.stepz`,
  `Papers.arxiv_2402_14174.stepEta`, `Papers.arxiv_2402_14174.riccatiZ`,
  `Papers.arxiv_2402_14174.riccatiz`, `Papers.arxiv_2402_14174.riccatiEta`,
  `Papers.arxiv_2402_14174.riccatiGain`, `Papers.arxiv_2402_14174.riccatiOffset`,
  `Papers.arxiv_2402_14174.riccatiCov`, `Papers.arxiv_2402_14174.riccatiPolicy`,
  `Papers.arxiv_2402_14174.ClosedLoopKLLQGGame.HasUniqueRiccatiSolution`,
  `Papers.arxiv_2402_14174.KLLQGGame.HasUniqueRiccatiSolution`.
* `Papers.arxiv_2402_14174.quadraticValue`, `Papers.arxiv_2402_14174.playerLinearGrad`,
  `Papers.arxiv_2402_14174.playerConstTerm`,
  `Papers.arxiv_2402_14174.stage_expectation_quadraticValue`,
  `Papers.arxiv_2402_14174.stage_expectation_add_klDiv_affineGaussianKernel`.

## Source correspondence

* `subtex/formulation.tex` lines 462–497 and lines 556–588.
* `subtex/appendix.tex` lines 94–258 and 325–351.

## Formalization notes

* In `subtex/formulation.tex` lines 580–583, the closed-loop reference
  terms write $(K_t^i + \tilde{K}_t^i)$ and $(\kappa_t^i + \tilde{\kappa}_t^i)$, whereas the mean
  difference $-(K_t^i - \tilde{K}_t^i)x - (\kappa_t^i - \tilde{\kappa}_t^i)$ yields
  $(K_t^i - \tilde{K}_t^i)$ and $(\kappa_t^i - \tilde{\kappa}_t^i)$ in `stepZ`, `stepz`, and
  `stepEta`; line 492 correspondingly has $(\kappa_t^i + \tilde{\mu}_t^i)$
  rather than $(\kappa_t^i - \tilde{\mu}_t^i)$ (`stepz_toClosedLoop`).
* Stagewise unique solvability (`subtex/appendix.tex` line 257) is made explicit via
  `ClosedLoopKLLQGGame.HasUniqueRiccatiSolution` and `KLLQGGame.HasUniqueRiccatiSolution`.
  See `Papers/arxiv_2402_14174/README.md`.
-/

public section

open InformationTheory MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2402_14174

local postfix:1024 "ᴸ" => Matrix.toEuclideanLin
local prefix:max "𝔼 " => EuclideanSpace ℝ

/-! ### 1. Stagewise Coupled KL-Regularized Riccati Operator and Equations -/

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) (x : 𝔼 γ) :
    (M * N)ᴸ x = Mᴸ (Nᴸ x) := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
private lemma isHermitian_transpose_mul_self {α β : Type*} [Fintype α] {M : Matrix α α ℝ}
    (hM : M.IsHermitian) (A : Matrix α β ℝ) : (Aᵀ * M * A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hM ⊢
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]
private lemma posSemidef_transpose_mul_self {α β : Type*} [Fintype α]
    {M : Matrix α α ℝ} (hM : M.PosSemidef) (A : Matrix α β ℝ) : (Aᵀ * M * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
    hM.conjTranspose_mul_mul_same A

section HessianAndCov
variable {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Player `i`'s stage control Hessian matrix $R_t^{ii} + (B_t^i)^\top Z_{t+1}^i B_t^i$. -/
def playerControlHessian (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Znext : Matrix nx nx ℝ) : Matrix (m i) (m i) ℝ := G.R i i t + (G.B i t)ᵀ * Znext * G.B i t
lemma playerControlHessian_def (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Znext : Matrix nx nx ℝ) :
    playerControlHessian G i t Znext = G.R i i t + (G.B i t)ᵀ * Znext * G.B i t := by rfl
private lemma isHermitian_playerControlHessian {G : ClosedLoopKLLQGGame ι T nx m} {i : ι}
    {t : Fin (T + 1)} {Znext : Matrix nx nx ℝ} (hR : (G.R i i t).IsHermitian)
    (hZ : Znext.IsHermitian) : (playerControlHessian G i t Znext).IsHermitian :=
  hR.add (isHermitian_transpose_mul_self hZ (G.B i t))

/-- Positive definiteness of `playerControlHessian` under `PosDef` `R` and `PosSemidef` `Znext`. -/
theorem posDef_playerControlHessian {G : ClosedLoopKLLQGGame ι T nx m} {i : ι} {t : Fin (T + 1)}
    {Znext : Matrix nx nx ℝ} (hR : (G.R i i t).PosDef) (hZ : Znext.PosSemidef) :
    (playerControlHessian G i t Znext).PosDef :=
  hR.add_posSemidef (posSemidef_transpose_mul_self hZ (G.B i t))

/-- Equilibrium Gaussian control covariance of player `i` at stage `t`. -/
noncomputable def eqCov (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Znext : Matrix nx nx ℝ) : Matrix (m i) (m i) ℝ :=
  ((G.regWeight i)⁻¹ • playerControlHessian G i t Znext + (G.refCov i t)⁻¹)⁻¹
lemma eqCov_def (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Znext : Matrix nx nx ℝ) : eqCov G i t Znext =
      ((G.regWeight i)⁻¹ • playerControlHessian G i t Znext + (G.refCov i t)⁻¹)⁻¹ := by rfl

/-- Positive definiteness of `eqCov G i t Znext` under positive weight and covariance hypotheses. -/
theorem posDef_eqCov {G : ClosedLoopKLLQGGame ι T nx m} {i : ι} {t : Fin (T + 1)}
    {Znext : Matrix nx nx ℝ} (hreg : 0 < G.regWeight i) (hR : (G.R i i t).PosDef)
    (href : (G.refCov i t).PosDef) (hZ : Znext.PosSemidef) : (eqCov G i t Znext).PosDef :=
  (((posDef_playerControlHessian hR hZ).smul (inv_pos.mpr hreg)).add href.inv).inv

/-- Precision matrix `(eqCov G i t Znext)⁻¹` equals the regularized Hessian-plus-prior precision. -/
theorem inv_eqCov {G : ClosedLoopKLLQGGame ι T nx m} {i : ι} {t : Fin (T + 1)}
    {Znext : Matrix nx nx ℝ} (hreg : 0 < G.regWeight i) (hR : (G.R i i t).PosDef)
    (href : (G.refCov i t).PosDef) (hZ : Znext.PosSemidef) : (eqCov G i t Znext)⁻¹ =
      (G.regWeight i)⁻¹ • playerControlHessian G i t Znext + (G.refCov i t)⁻¹ :=
  Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    ((((posDef_playerControlHessian hR hZ).smul (inv_pos.mpr hreg)).add href.inv).det_pos.ne'))
end HessianAndCov

section CoupledRiccati
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  (G : ClosedLoopKLLQGGame ι T nx m)

/-- Joint linear operator on $\prod_j \mathbb{R}^{m_j}$ for the stagewise coupled Riccati system. -/
noncomputable def coupledRiccatiLin (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ) :
    (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i)) :=
  LinearMap.pi fun i ↦ ((G.regWeight i • (G.refCov i t)⁻¹ + G.R i i t +
    (G.B i t)ᵀ * Znext i * G.B i t)ᴸ).comp (LinearMap.proj i) +
    ∑ j ∈ Finset.univ.erase i, (((G.B i t)ᵀ * Znext i * G.B j t)ᴸ).comp (LinearMap.proj j)
@[simp] lemma coupledRiccatiLin_apply (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ)
    (v : ∀ j, 𝔼 (m j)) (i : ι) : coupledRiccatiLin G t Znext v i =
      (G.regWeight i • (G.refCov i t)⁻¹ + G.R i i t + (G.B i t)ᵀ * Znext i * G.B i t)ᴸ (v i) +
        ∑ j ∈ Finset.univ.erase i, ((G.B i t)ᵀ * Znext i * G.B j t)ᴸ (v j) := by
  simp [coupledRiccatiLin, LinearMap.sum_apply]

/-- Factored representation of `coupledRiccatiLin` via the aggregate control sum. -/
theorem coupledRiccatiLin_apply_eq (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ)
    (v : ∀ j, 𝔼 (m j)) (i : ι) : coupledRiccatiLin G t Znext v i =
      (G.regWeight i • (G.refCov i t)⁻¹ + G.R i i t)ᴸ (v i) +
        ((G.B i t)ᵀ * Znext i)ᴸ (∑ j, (G.B j t)ᴸ (v j)) := by
  rw [coupledRiccatiLin_apply, map_add, LinearMap.add_apply, add_assoc]; congr 1
  rw [Finset.add_sum_erase Finset.univ (fun j ↦ ((G.B i t)ᵀ * Znext i * G.B j t)ᴸ (v j))
    (Finset.mem_univ i), map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ toEuclideanLin_mul_apply _ _ _

/-- Stagewise coupled KL-regularized Riccati equations for feedback gains `K` and offsets `κ`. -/
def IsStageRiccatiSolution (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ) (znext : ι → 𝔼 nx)
    (K : ∀ i, Matrix (m i) nx ℝ) (κ : ∀ i, 𝔼 (m i)) : Prop :=
  (∀ i, (G.regWeight i • (G.refCov i t)⁻¹ + G.R i i t + (G.B i t)ᵀ * Znext i * G.B i t) * K i +
      ∑ j ∈ Finset.univ.erase i, (G.B i t)ᵀ * Znext i * G.B j t * K j =
    (G.B i t)ᵀ * Znext i * G.A t + G.regWeight i • ((G.refCov i t)⁻¹ * G.refGain i t)) ∧
  ∀ i, (G.regWeight i • (G.refCov i t)⁻¹ + G.R i i t + (G.B i t)ᵀ * Znext i * G.B i t)ᴸ (κ i) +
      ∑ j ∈ Finset.univ.erase i, ((G.B i t)ᵀ * Znext i * G.B j t)ᴸ (κ j) =
    (G.B i t)ᵀᴸ (znext i) + G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t)
@[simp] lemma isStageRiccatiSolution_iff {G : ClosedLoopKLLQGGame ι T nx m} {t : Fin (T + 1)}
    {Znext : ι → Matrix nx nx ℝ} {znext : ι → 𝔼 nx} {K : ∀ i, Matrix (m i) nx ℝ}
    {κ : ∀ i, 𝔼 (m i)} : IsStageRiccatiSolution G t Znext znext K κ ↔
      (∀ i, (G.regWeight i • (G.refCov i t)⁻¹ + G.R i i t + (G.B i t)ᵀ * Znext i * G.B i t) * K i +
          ∑ j ∈ Finset.univ.erase i, (G.B i t)ᵀ * Znext i * G.B j t * K j =
        (G.B i t)ᵀ * Znext i * G.A t + G.regWeight i • ((G.refCov i t)⁻¹ * G.refGain i t)) ∧
      ∀ i, (G.regWeight i • (G.refCov i t)⁻¹ + G.R i i t + (G.B i t)ᵀ * Znext i * G.B i t)ᴸ (κ i) +
          ∑ j ∈ Finset.univ.erase i, ((G.B i t)ᵀ * Znext i * G.B j t)ᴸ (κ j) =
        (G.B i t)ᵀᴸ (znext i) + G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t) := by rfl

/-- Characterization of `IsStageRiccatiSolution` via the joint operator `coupledRiccatiLin`. -/
theorem isStageRiccatiSolution_iff_coupledRiccatiLin (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ)
    (znext : ι → 𝔼 nx) (K : ∀ i, Matrix (m i) nx ℝ) (κ : ∀ i, 𝔼 (m i)) :
    IsStageRiccatiSolution G t Znext znext K κ ↔
      (∀ x, coupledRiccatiLin G t Znext (fun j ↦ (K j)ᴸ x) = fun i ↦
        ((G.B i t)ᵀ * Znext i * G.A t + G.regWeight i • ((G.refCov i t)⁻¹ * G.refGain i t))ᴸ x) ∧
      coupledRiccatiLin G t Znext κ = fun i ↦ (G.B i t)ᵀᴸ (znext i) +
        G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t) := by
  rw [isStageRiccatiSolution_iff]
  refine and_congr ⟨fun hK x ↦ ?_, fun hK i ↦ ?_⟩
    (by simp only [funext_iff, coupledRiccatiLin_apply])
  · funext i; rw [coupledRiccatiLin_apply, ← hK i]
    simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, toEuclideanLin_mul_apply]
  · apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro x
    have hx := congr_fun (hK x) i; rw [coupledRiccatiLin_apply] at hx
    simpa only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
      toEuclideanLin_mul_apply] using hx

private lemma coupledRiccatiLin_neg_apply {G : ClosedLoopKLLQGGame ι T nx m} {t : Fin (T + 1)}
    {Znext : ι → Matrix nx nx ℝ} {znext : ι → 𝔼 nx} {K : ∀ i, Matrix (m i) nx ℝ}
    {κ : ∀ i, 𝔼 (m i)} (hsol : IsStageRiccatiSolution G t Znext znext K κ) (x : 𝔼 nx) :
    coupledRiccatiLin G t Znext (fun j ↦ -(K j)ᴸ x - κ j) =
      fun i ↦ -(((G.B i t)ᵀ * Znext i)ᴸ ((G.A t)ᴸ x) + (G.B i t)ᵀᴸ (znext i)) +
        G.regWeight i • (G.refCov i t)⁻¹ᴸ (-(G.refGain i t)ᴸ x - G.refOffset i t) := by
  obtain ⟨hK, hκ⟩ := (isStageRiccatiSolution_iff_coupledRiccatiLin G t Znext znext K κ).mp hsol
  rw [show (fun j ↦ -(K j)ᴸ x - κ j) = -(fun j ↦ (K j)ᴸ x) - κ from rfl, map_sub, map_neg, hK x,
    hκ]; funext i
  simp only [Pi.sub_apply, Pi.neg_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, toEuclideanLin_mul_apply, map_sub, map_neg]; module

/-- Stage feedback gains $K_t^i$ via `coupledRiccatiLin` inversion when bijective (`0` else). -/
noncomputable def stageGain (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ) :
    ∀ i, Matrix (m i) nx ℝ := by
  classical
  exact if h : Function.Bijective (coupledRiccatiLin G t Znext) then
    let e := LinearEquiv.ofBijective (coupledRiccatiLin G t Znext) h
    let rhs := LinearMap.pi fun k ↦
      ((G.B k t)ᵀ * Znext k * G.A t + G.regWeight k • ((G.refCov k t)⁻¹ * G.refGain k t))ᴸ
    fun i ↦ Matrix.toEuclideanLin.symm ((LinearMap.proj i).comp (e.symm.toLinearMap.comp rhs))
  else 0

/-- Stage affine offsets via `coupledRiccatiLin` inversion when bijective (`0` else). -/
noncomputable def stageOffset (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ) (znext : ι → 𝔼 nx) :
    ∀ i, 𝔼 (m i) := by
  classical
  exact if h : Function.Bijective (coupledRiccatiLin G t Znext) then
    (LinearEquiv.ofBijective (coupledRiccatiLin G t Znext) h).symm
      (fun i ↦ (G.B i t)ᵀᴸ (znext i) + G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t))
  else 0

/-- Under bijectivity of `coupledRiccatiLin`, `(stageGain, stageOffset)` solves the system. -/
theorem isStageRiccatiSolution_stageGain_stageOffset {G : ClosedLoopKLLQGGame ι T nx m}
    {t : Fin (T + 1)} {Znext : ι → Matrix nx nx ℝ} (znext : ι → 𝔼 nx)
    (hbij : Function.Bijective (coupledRiccatiLin G t Znext)) :
    IsStageRiccatiSolution G t Znext znext (stageGain G t Znext) (stageOffset G t Znext znext) := by
  rw [isStageRiccatiSolution_iff_coupledRiccatiLin]
  let e := LinearEquiv.ofBijective (coupledRiccatiLin G t Znext) hbij
  have hL (v : ∀ j, 𝔼 (m j)) : coupledRiccatiLin G t Znext v = e v := rfl
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [show (fun j ↦ (stageGain G t Znext j)ᴸ x) = e.symm (fun k ↦ ((G.B k t)ᵀ * Znext k * G.A t +
        G.regWeight k • ((G.refCov k t)⁻¹ * G.refGain k t))ᴸ x) by
      funext j; dsimp only [stageGain]; split_ifs
      simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        LinearEquiv.coe_coe]; rfl, hL, e.apply_symm_apply]
  · rw [show stageOffset G t Znext znext = e.symm (fun i ↦ (G.B i t)ᵀᴸ (znext i) +
        G.regWeight i • (G.refCov i t)⁻¹ᴸ (G.refOffset i t)) by
      dsimp only [stageOffset]; split_ifs; rfl, hL, e.apply_symm_apply]

/-- Under bijectivity of `coupledRiccatiLin`, `(stageGain, stageOffset)` is the unique solution of
`IsStageRiccatiSolution` and satisfies the equilibrium mean operator identity at every state `x`. -/
theorem existsUnique_stageRiccatiSolution_of_bijective (t : Fin (T + 1))
    (Znext : ι → Matrix nx nx ℝ) (znext : ι → 𝔼 nx)
    (hbij : Function.Bijective (coupledRiccatiLin G t Znext)) :
    (∃! p : (∀ i, Matrix (m i) nx ℝ) × (∀ i, 𝔼 (m i)),
        IsStageRiccatiSolution G t Znext znext p.1 p.2) ∧
      ∀ x, coupledRiccatiLin G t Znext
          (fun j ↦ -(stageGain G t Znext j)ᴸ x - stageOffset G t Znext znext j) =
        fun i ↦ -(((G.B i t)ᵀ * Znext i)ᴸ ((G.A t)ᴸ x) + (G.B i t)ᵀᴸ (znext i)) +
          G.regWeight i • (G.refCov i t)⁻¹ᴸ (-(G.refGain i t)ᴸ x - G.refOffset i t) := by
  have hcanon := isStageRiccatiSolution_stageGain_stageOffset znext hbij
  refine ⟨⟨(stageGain G t Znext, stageOffset G t Znext znext), hcanon, fun ⟨K, κ⟩ hsol ↦ ?_⟩,
    coupledRiccatiLin_neg_apply hcanon⟩
  dsimp only at hsol; rw [isStageRiccatiSolution_iff_coupledRiccatiLin] at hsol hcanon
  refine Prod.ext (funext fun i ↦ Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_))
    (hbij.injective (hsol.2.trans hcanon.2.symm))
  exact congr_fun (hbij.injective ((hsol.1 x).trans (hcanon.1 x).symm)) i
end CoupledRiccati

/-! ### 2. Closed-Loop Value Update and Full Backward Recursion -/

section StepUpdate
variable {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  (G : ClosedLoopKLLQGGame ι T nx m)

/-- Closed-loop state transition matrix $F_t = A_t - \sum_j B_t^j K_t^j$. -/
def closedLoopA (t : Fin (T + 1)) (K : ∀ j, Matrix (m j) nx ℝ) : Matrix nx nx ℝ :=
  G.A t - ∑ j, G.B j t * K j
lemma closedLoopA_def (t : Fin (T + 1)) (K : ∀ j, Matrix (m j) nx ℝ) :
    closedLoopA G t K = G.A t - ∑ j, G.B j t * K j := by rfl

/-- Closed-loop affine state drift $\beta_t = -\sum_j B_t^j \kappa_t^j$. -/
noncomputable def closedLoopDrift (t : Fin (T + 1)) (κ : ∀ j, 𝔼 (m j)) : 𝔼 nx :=
  -∑ j, (G.B j t)ᴸ (κ j)
lemma closedLoopDrift_def (t : Fin (T + 1)) (κ : ∀ j, 𝔼 (m j)) :
    closedLoopDrift G t κ = -∑ j, (G.B j t)ᴸ (κ j) := by rfl

/-- Single-stage backward update of player `i`'s quadratic value matrix $Z_t^i$. -/
noncomputable def stepZ (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ)
    (K : ∀ j, Matrix (m j) nx ℝ) : Matrix nx nx ℝ :=
  G.Q i t + ∑ j, (K j)ᵀ * G.R i j t * K j + (closedLoopA G t K)ᵀ * Znext * closedLoopA G t K +
    G.regWeight i • ((K i - G.refGain i t)ᵀ * (G.refCov i t)⁻¹ * (K i - G.refGain i t))
lemma stepZ_def (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (K : ∀ j, Matrix (m j) nx ℝ) :
    stepZ G i t Znext K = G.Q i t + ∑ j, (K j)ᵀ * G.R i j t * K j +
      (closedLoopA G t K)ᵀ * Znext * closedLoopA G t K +
      G.regWeight i • ((K i - G.refGain i t)ᵀ * (G.refCov i t)⁻¹ * (K i - G.refGain i t)) := by rfl

/-- Single-stage backward update of player `i`'s linear value vector $z_t^i$. -/
noncomputable def stepz (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j)) : 𝔼 nx :=
  ∑ j, ((K j)ᵀ * G.R i j t)ᴸ (κ j) +
    (closedLoopA G t K)ᵀᴸ (znext + Znextᴸ (closedLoopDrift G t κ)) +
    G.regWeight i • (((K i - G.refGain i t)ᵀ * (G.refCov i t)⁻¹)ᴸ (κ i - G.refOffset i t))
lemma stepz_def (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j)) :
    stepz G i t Znext znext K κ = ∑ j, ((K j)ᵀ * G.R i j t)ᴸ (κ j) +
      (closedLoopA G t K)ᵀᴸ (znext + Znextᴸ (closedLoopDrift G t κ)) +
      G.regWeight i • (((K i - G.refGain i t)ᵀ * (G.refCov i t)⁻¹)ᴸ (κ i - G.refOffset i t)) := by
  rfl

/-- Single-stage backward update of player `i`'s scalar value constant $\eta_t^i$. -/
noncomputable def stepEta (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (ηnext : ℝ) (κ : ∀ j, 𝔼 (m j)) (covStar : ∀ j, Matrix (m j) (m j) ℝ) : ℝ :=
  ηnext + 2⁻¹ * ∑ j, ((G.R i j t * covStar j).trace + ⟪κ j, (G.R i j t)ᴸ (κ j)⟫) +
    2⁻¹ * ((Znext * G.distCov).trace + ∑ j, (((G.B j t)ᵀ * Znext * G.B j t) * covStar j).trace +
      ⟪closedLoopDrift G t κ, Znextᴸ (closedLoopDrift G t κ)⟫) +
    ⟪znext, closedLoopDrift G t κ⟫ + 2⁻¹ * G.regWeight i *
      (Real.log ((G.refCov i t).det / (covStar i).det) - (Fintype.card (m i) : ℝ) +
        ((G.refCov i t)⁻¹ * covStar i).trace +
        ⟪κ i - G.refOffset i t, (G.refCov i t)⁻¹ᴸ (κ i - G.refOffset i t)⟫)
lemma stepEta_def (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (ηnext : ℝ)
    (κ : ∀ j, 𝔼 (m j)) (covStar : ∀ j, Matrix (m j) (m j) ℝ) :
    stepEta G i t Znext znext ηnext κ covStar =
      ηnext + 2⁻¹ * ∑ j, ((G.R i j t * covStar j).trace + ⟪κ j, (G.R i j t)ᴸ (κ j)⟫) +
        2⁻¹ * ((Znext * G.distCov).trace + ∑ j, (((G.B j t)ᵀ * Znext * G.B j t) * covStar j).trace +
          ⟪closedLoopDrift G t κ, Znextᴸ (closedLoopDrift G t κ)⟫) +
        ⟪znext, closedLoopDrift G t κ⟫ + 2⁻¹ * G.regWeight i *
          (Real.log ((G.refCov i t).det / (covStar i).det) - (Fintype.card (m i) : ℝ) +
            ((G.refCov i t)⁻¹ * covStar i).trace +
            ⟪κ i - G.refOffset i t, (G.refCov i t)⁻¹ᴸ (κ i - G.refOffset i t)⟫) := by rfl

/-- Under `G.WellPosed`, `stepZ` preserves positive semidefiniteness for any feedback gains `K`. -/
theorem posSemidef_stepZ {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed) (i : ι)
    (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.PosSemidef)
    (K : ∀ j, Matrix (m j) nx ℝ) : (stepZ G i t Znext K).PosSemidef :=
  (((hG.Q_psd i t).add (posSemidef_sum Finset.univ fun j _ ↦
    posSemidef_transpose_mul_self (hG.R_psd i j t) (K j))).add
    (posSemidef_transpose_mul_self hZ (closedLoopA G t K))).add
    ((posSemidef_transpose_mul_self (hG.refCov_pd i t).inv.posSemidef
      (K i - G.refGain i t)).smul (hG.reg_pos i).le)

/-- Specialization of `stepZ` to an open-loop reference game `G₀.toClosedLoop`. -/
theorem stepZ_toClosedLoop (G₀ : KLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Znext : Matrix nx nx ℝ) (K : ∀ j, Matrix (m j) nx ℝ) :
    stepZ G₀.toClosedLoop i t Znext K = G₀.Q i t + ∑ j, (K j)ᵀ * G₀.R i j t * K j +
      (closedLoopA G₀.toClosedLoop t K)ᵀ * Znext * closedLoopA G₀.toClosedLoop t K +
      G₀.regWeight i • ((K i)ᵀ * (G₀.refCov i t)⁻¹ * K i) := by simp [stepZ]

/-- Specialization of `stepz` to `G₀.toClosedLoop`, exhibiting `κ i + G₀.refMean i t`. -/
theorem stepz_toClosedLoop (G₀ : KLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j)) :
    stepz G₀.toClosedLoop i t Znext znext K κ = ∑ j, ((K j)ᵀ * G₀.R i j t)ᴸ (κ j) +
      (closedLoopA G₀.toClosedLoop t K)ᵀᴸ (znext + Znextᴸ (closedLoopDrift G₀.toClosedLoop t κ)) +
      G₀.regWeight i • (((K i)ᵀ * (G₀.refCov i t)⁻¹)ᴸ (κ i + G₀.refMean i t)) := by
  simp [stepz, sub_eq_add_neg]
end StepUpdate

section BackwardRecursion
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  (G : ClosedLoopKLLQGGame ι T nx m)

private noncomputable def riccatiState :
    Fin (T + 2) → (ι → Matrix nx nx ℝ) × (ι → 𝔼 nx) × (ι → ℝ) :=
  Fin.reverseInduction (0, 0, 0) fun t st ↦
    let K := stageGain G t st.1; let κ := stageOffset G t st.1 st.2.1
    (fun i ↦ stepZ G i t (st.1 i) K, fun i ↦ stepz G i t (st.1 i) (st.2.1 i) K κ,
      fun i ↦ stepEta G i t (st.1 i) (st.2.1 i) (st.2.2 i) κ (fun j ↦ eqCov G j t (st.1 j)))

/-- Backward Riccati quadratic value matrices $Z_s^i$ with terminal condition `0`. -/
noncomputable def riccatiZ (s : Fin (T + 2)) : ι → Matrix nx nx ℝ := (riccatiState G s).1
/-- Backward Riccati linear value vectors $z_s^i$ with terminal condition `0`. -/
noncomputable def riccatiz (s : Fin (T + 2)) : ι → 𝔼 nx := (riccatiState G s).2.1
/-- Backward Riccati scalar value constants $\eta_s^i$ with terminal condition `0`. -/
noncomputable def riccatiEta (s : Fin (T + 2)) : ι → ℝ := (riccatiState G s).2.2
/-- Candidate equilibrium feedback gain matrices $K_t^i$ along the backward Riccati recursion. -/
noncomputable def riccatiGain (t : Fin (T + 1)) : ∀ i, Matrix (m i) nx ℝ :=
  stageGain G t (riccatiZ G t.succ)
lemma riccatiGain_def (t : Fin (T + 1)) : riccatiGain G t = stageGain G t (riccatiZ G t.succ) := by
  rfl
/-- Candidate equilibrium affine feedback offsets $\kappa_t^i$ along the backward recursion. -/
noncomputable def riccatiOffset (t : Fin (T + 1)) : ∀ i, 𝔼 (m i) :=
  stageOffset G t (riccatiZ G t.succ) (riccatiz G t.succ)
lemma riccatiOffset_def (t : Fin (T + 1)) :
    riccatiOffset G t = stageOffset G t (riccatiZ G t.succ) (riccatiz G t.succ) := by rfl
/-- Candidate equilibrium control covariance matrices $\Sigma_t^{i*}$ along the recursion. -/
noncomputable def riccatiCov (t : Fin (T + 1)) (i : ι) : Matrix (m i) (m i) ℝ :=
  eqCov G i t (riccatiZ G t.succ i)
lemma riccatiCov_def (t : Fin (T + 1)) (i : ι) :
    riccatiCov G t i = eqCov G i t (riccatiZ G t.succ i) := by rfl
/-- Candidate equilibrium affine-Gaussian feedback policy profile. -/
noncomputable def riccatiPolicy (i : ι) (t : Fin (T + 1)) : Kernel (𝔼 nx) (𝔼 (m i)) :=
  affineGaussianKernel (riccatiGain G t i) (riccatiOffset G t i) (riccatiCov G t i)
lemma riccatiPolicy_def (i : ι) (t : Fin (T + 1)) : riccatiPolicy G i t =
    affineGaussianKernel (riccatiGain G t i) (riccatiOffset G t i) (riccatiCov G t i) := by rfl
@[simp] lemma riccatiPolicy_apply (i : ι) (t : Fin (T + 1)) (x : 𝔼 nx) : riccatiPolicy G i t x =
    multivariateGaussian (-(riccatiGain G t i)ᴸ x - riccatiOffset G t i) (riccatiCov G t i) := by
  simp [riccatiPolicy]
/-- Stagewise Markov property of `riccatiPolicy G i t`. -/
instance instIsMarkovKernelRiccatiPolicy (i : ι) (t : Fin (T + 1)) :
    IsMarkovKernel (riccatiPolicy G i t) := by
  rw [riccatiPolicy_def]; infer_instance
@[simp] lemma riccatiZ_last (i : ι) : riccatiZ G (Fin.last (T + 1)) i = 0 := by
  simp [riccatiZ, riccatiState]
@[simp] lemma riccatiz_last (i : ι) : riccatiz G (Fin.last (T + 1)) i = 0 := by
  simp [riccatiz, riccatiState]
@[simp] lemma riccatiEta_last (i : ι) : riccatiEta G (Fin.last (T + 1)) i = 0 := by
  simp [riccatiEta, riccatiState]
@[simp] lemma riccatiZ_castSucc (t : Fin (T + 1)) (i : ι) :
    riccatiZ G t.castSucc i = stepZ G i t (riccatiZ G t.succ i) (riccatiGain G t) := by
  simp [riccatiZ, riccatiGain, riccatiState]
@[simp] lemma riccatiz_castSucc (t : Fin (T + 1)) (i : ι) : riccatiz G t.castSucc i =
    stepz G i t (riccatiZ G t.succ i) (riccatiz G t.succ i) (riccatiGain G t) (riccatiOffset G t) :=
  by simp [riccatiz, riccatiZ, riccatiGain, riccatiOffset, riccatiState]
@[simp] lemma riccatiEta_castSucc (t : Fin (T + 1)) (i : ι) : riccatiEta G t.castSucc i =
    stepEta G i t (riccatiZ G t.succ i) (riccatiz G t.succ i) (riccatiEta G t.succ i)
      (riccatiOffset G t) (riccatiCov G t) := by
  simp only [riccatiEta, riccatiState, Fin.reverseInduction_castSucc]; rfl

/-- Stagewise unique solvability of `coupledRiccatiLin` along the backward recursion of `G`. -/
def ClosedLoopKLLQGGame.HasUniqueRiccatiSolution : Prop :=
  ∀ t : Fin (T + 1), Function.Bijective (coupledRiccatiLin G t (riccatiZ G t.succ))
lemma ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_def : G.HasUniqueRiccatiSolution =
    ∀ t : Fin (T + 1), Function.Bijective (coupledRiccatiLin G t (riccatiZ G t.succ)) := by rfl
@[simp] lemma ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff
    {G : ClosedLoopKLLQGGame ι T nx m} : G.HasUniqueRiccatiSolution ↔
      ∀ t : Fin (T + 1), Function.Bijective (coupledRiccatiLin G t (riccatiZ G t.succ)) := by rfl
/-- Under `G.HasUniqueRiccatiSolution`, `(riccatiGain, riccatiOffset)` solves every stage. -/
theorem ClosedLoopKLLQGGame.HasUniqueRiccatiSolution.isStageRiccatiSolution
    {G : ClosedLoopKLLQGGame ι T nx m} (hsol : G.HasUniqueRiccatiSolution) (t : Fin (T + 1)) :
    IsStageRiccatiSolution G t (riccatiZ G t.succ) (riccatiz G t.succ)
      (riccatiGain G t) (riccatiOffset G t) :=
  isStageRiccatiSolution_stageGain_stageOffset (riccatiz G t.succ) (hsol t)

/-- Stagewise unique solvability of the coupled Riccati system for an open-loop `KLLQGGame`. -/
def KLLQGGame.HasUniqueRiccatiSolution (G₀ : KLLQGGame ι T nx m) : Prop :=
  G₀.toClosedLoop.HasUniqueRiccatiSolution
lemma KLLQGGame.hasUniqueRiccatiSolution_def (G₀ : KLLQGGame ι T nx m) :
    G₀.HasUniqueRiccatiSolution = G₀.toClosedLoop.HasUniqueRiccatiSolution := by rfl
@[simp] lemma KLLQGGame.hasUniqueRiccatiSolution_iff {G₀ : KLLQGGame ι T nx m} :
    G₀.HasUniqueRiccatiSolution ↔ ∀ t : Fin (T + 1),
      Function.Bijective (coupledRiccatiLin G₀.toClosedLoop t
        (riccatiZ G₀.toClosedLoop t.succ)) := by rfl

/-- Under `G.WellPosed`, every Riccati value matrix `riccatiZ G s i` is positive semidefinite. -/
theorem posSemidef_riccatiZ {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (s : Fin (T + 2)) (i : ι) : (riccatiZ G s i).PosSemidef := by
  induction s using Fin.reverseInduction with
  | last => simp [Matrix.PosSemidef.zero]
  | cast t ih => rw [riccatiZ_castSucc]; exact posSemidef_stepZ hG i t ih (riccatiGain G t)

/-- Under `G.WellPosed`, every control covariance `riccatiCov G t i` is positive definite. -/
theorem posDef_riccatiCov {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed) (t : Fin (T + 1))
    (i : ι) : (riccatiCov G t i).PosDef :=
  posDef_eqCov (hG.reg_pos i) (hG.R_diag_pd i t) (hG.refCov_pd i t)
    (posSemidef_riccatiZ hG t.succ i)

/-- Under `G.WellPosed`, `riccatiPolicy G i` belongs to `IsAdmissibleLQGPolicy`. -/
theorem isAdmissibleLQGPolicy_riccatiPolicy {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i : ι) : IsAdmissibleLQGPolicy (riccatiPolicy G i) :=
  isAdmissibleLQGPolicy_affineGaussianKernel (fun t ↦ riccatiGain G t i)
    (fun t ↦ riccatiOffset G t i) (fun t ↦ riccatiCov G t i)
    (fun t ↦ (posDef_riccatiCov hG t i).posSemidef)

/-- Specialization of `IsStageRiccatiSolution` to an open-loop reference game `G₀.toClosedLoop`. -/
theorem isStageRiccatiSolution_toClosedLoop_iff (G₀ : KLLQGGame ι T nx m) (t : Fin (T + 1))
    (Znext : ι → Matrix nx nx ℝ) (znext : ι → 𝔼 nx) (K : ∀ i, Matrix (m i) nx ℝ)
    (κ : ∀ i, 𝔼 (m i)) : IsStageRiccatiSolution G₀.toClosedLoop t Znext znext K κ ↔
      (∀ i, (G₀.regWeight i • (G₀.refCov i t)⁻¹ + G₀.R i i t + (G₀.B i t)ᵀ * Znext i * G₀.B i t) *
          K i + ∑ j ∈ Finset.univ.erase i, (G₀.B i t)ᵀ * Znext i * G₀.B j t * K j =
        (G₀.B i t)ᵀ * Znext i * G₀.A t) ∧
      ∀ i, (G₀.regWeight i • (G₀.refCov i t)⁻¹ + G₀.R i i t +
          (G₀.B i t)ᵀ * Znext i * G₀.B i t)ᴸ (κ i) +
          ∑ j ∈ Finset.univ.erase i, ((G₀.B i t)ᵀ * Znext i * G₀.B j t)ᴸ (κ j) =
        (G₀.B i t)ᵀᴸ (znext i) - G₀.regWeight i • (G₀.refCov i t)⁻¹ᴸ (G₀.refMean i t) := by
  simp [isStageRiccatiSolution_iff, sub_eq_add_neg]
end BackwardRecursion

/-! ### 3. Quadratic Value Function and Stage Bellman Expectation Identity -/

private lemma inner_transpose_toEuclideanLin {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (x : 𝔼 α) (y : 𝔼 β) : ⟪Aᵀᴸ x, y⟫ = ⟪x, Aᴸ y⟫ :=
  by have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A)
     rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h; rw [h, LinearMap.adjoint_inner_left]
private lemma inner_symm_toEuclideanLin {α : Type*} [Fintype α] [DecidableEq α]
    {M : Matrix α α ℝ} (hM : M.IsHermitian) (x y : 𝔼 α) : ⟪x, Mᴸ y⟫ = ⟪y, Mᴸ x⟫ := by
  have hMT : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  rw [← inner_transpose_toEuclideanLin M x y, hMT, real_inner_comm]
private lemma inner_self_transpose_mul {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) (M : Matrix α α ℝ) (x : 𝔼 β) :
    ⟪Aᴸ x, Mᴸ (Aᴸ x)⟫ = ⟪x, (Aᵀ * M * A)ᴸ x⟫ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.inner_toEuclideanLin_toEuclideanLin A M x
private lemma inner_add_toEuclideanLin_self {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) {S : Matrix α α ℝ} (hS : S.IsHermitian)
    (x : 𝔼 β) (c : 𝔼 α) :
    ⟪Mᴸ x + c, Sᴸ (Mᴸ x + c)⟫ = ⟪x, (Mᵀ * S * M)ᴸ x⟫ + 2 * ⟪(Mᵀ * S)ᴸ c, x⟫ + ⟪c, Sᴸ c⟫ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, inner_self_transpose_mul M S x,
    inner_symm_toEuclideanLin hS c (Mᴸ x), show ⟪Mᴸ x, Sᴸ c⟫ = ⟪(Mᵀ * S)ᴸ c, x⟫ by
      rw [toEuclideanLin_mul_apply, inner_transpose_toEuclideanLin, real_inner_comm]]; ring
private lemma memLp_toEuclideanLin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (A : Matrix α β ℝ) {f : Ω → 𝔼 β}
    (hf : MemLp f 2 P) : MemLp (fun ω ↦ Aᴸ (f ω)) 2 P :=
  hf.continuousLinearMap_comp (LinearMap.toContinuousLinearMap Aᴸ)
private lemma integral_add3 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hh : Integrable h P) :
    ∫ ω, (f ω + g ω + h ω) ∂P = ∫ ω, f ω ∂P + ∫ ω, g ω ∂P + ∫ ω, h ω ∂P := by
  rw [integral_add (f := fun ω ↦ f ω + g ω) (hf.add hg) hh, integral_add hf hg]
private lemma integral_quad_of_memLp_two {d : Type*} [Fintype d] [DecidableEq d]
    {P : Measure (𝔼 d)} [IsProbabilityMeasure P] (hP : MemLp id 2 P) {H : Matrix d d ℝ}
    (hH : H.IsHermitian) (g : 𝔼 d) (c : ℝ) : ∫ u, (2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c) ∂P =
      2⁻¹ * ((H * TauCeti.covMatrix P).trace + ⟪∫ u, u ∂P, Hᴸ (∫ u, u ∂P)⟫) + ⟪g, ∫ u, u ∂P⟫ + c :=
  by have hq : Integrable (fun u ↦ ⟪u, Hᴸ u⟫) P := by
       simpa using integrable_inner_toEuclideanLin_sub_of_memLp_two hP H 0
     have hl : Integrable (fun u ↦ ⟪g, u⟫) P :=
       Integrable.const_inner (𝕜 := ℝ) g (hP.integrable one_le_two)
     rw [integral_add3 (hq.const_mul _) hl (integrable_const c), integral_const_mul,
       show ∫ u, ⟪u, Hᴸ u⟫ ∂P = (H * TauCeti.covMatrix P).trace + ⟪∫ u, u ∂P, Hᴸ (∫ u, u ∂P)⟫ by
         simpa using integral_inner_toEuclideanLin_sub_eq_trace_add hP hH 0,
       show ∫ u, ⟪g, u⟫ ∂P = ⟪g, ∫ u, u ∂P⟫ from
         integral_inner (𝕜 := ℝ) (f := fun u ↦ u) (hP.integrable one_le_two) g,
       integral_const, probReal_univ, one_smul]

section QuadraticValue
variable {nx : Type*} [Fintype nx] [DecidableEq nx]

/-- Quadratic state-value function on `EuclideanSpace ℝ nx`. -/
noncomputable def quadraticValue (Z : Matrix nx nx ℝ) (z : 𝔼 nx) (η : ℝ) (x : 𝔼 nx) : ℝ :=
  2⁻¹ * ⟪x, Zᴸ x⟫ + ⟪z, x⟫ + η
lemma quadraticValue_def (Z : Matrix nx nx ℝ) (z : 𝔼 nx) (η : ℝ) (x : 𝔼 nx) :
    quadraticValue Z z η x = 2⁻¹ * ⟪x, Zᴸ x⟫ + ⟪z, x⟫ + η := by rfl
@[simp] lemma quadraticValue_zero (x : 𝔼 nx) : quadraticValue (0 : Matrix nx nx ℝ) 0 0 x = 0 := by
  simp [quadraticValue]
private lemma quadraticValue_add {Z : Matrix nx nx ℝ} (hZ : Z.IsHermitian) (z : 𝔼 nx) (η : ℝ)
    (w d : 𝔼 nx) :
    quadraticValue Z z η (w + d) = quadraticValue Z (z + Zᴸ w) (quadraticValue Z z η w) d := by
  have hcomm := (real_inner_comm d (Zᴸ w)).trans (inner_symm_toEuclideanLin hZ d w)
  simp only [quadraticValue, map_add, inner_add_left, inner_add_right,
    inner_symm_toEuclideanLin hZ d w, hcomm]; ring

/-- Integrability of `quadraticValue Z z η` under every `multivariateGaussian m S` law. -/
theorem integrable_quadraticValue_multivariateGaussian (Z : Matrix nx nx ℝ) (z : 𝔼 nx) (η : ℝ)
    (m : 𝔼 nx) (S : Matrix nx nx ℝ) :
    Integrable (quadraticValue Z z η) (multivariateGaussian m S) := by
  have hP : MemLp id 2 (multivariateGaussian m S) := IsGaussian.memLp_two_id
  have hq : Integrable (fun x ↦ ⟪x, Zᴸ x⟫) (multivariateGaussian m S) := by
    simpa using integrable_inner_toEuclideanLin_sub_of_memLp_two hP Z 0
  exact ((hq.const_mul (2⁻¹ : ℝ)).add
    (Integrable.const_inner (𝕜 := ℝ) z (hP.integrable one_le_two))).add (integrable_const η)

/-- Closed-form expectation of `quadraticValue Z z η` under `multivariateGaussian m S`. -/
theorem integral_quadraticValue_multivariateGaussian {Z : Matrix nx nx ℝ} (hZ : Z.IsHermitian)
    (z : 𝔼 nx) (η : ℝ) (m : 𝔼 nx) {S : Matrix nx nx ℝ} (hS : S.PosSemidef) :
    ∫ x, quadraticValue Z z η x ∂(multivariateGaussian m S) =
      quadraticValue Z z (η + 2⁻¹ * (Z * S).trace) m := by
  simp_rw [quadraticValue_def]
  rw [integral_quad_of_memLp_two IsGaussian.memLp_two_id hZ z η, integral_id_multivariateGaussian,
    covMatrix_multivariateGaussian m hS]; ring
end QuadraticValue

private lemma integral_inner_pi_zero_of_ne {ι : Type*} [Fintype ι] {nx : Type*} [Fintype nx]
    {m : ι → Type*} [∀ l, MeasurableSpace (𝔼 (m l))] {μ : ∀ l, Measure (𝔼 (m l))}
    [∀ l, IsProbabilityMeasure (μ l)] {j k : ι} (hjk : j ≠ k) {f : 𝔼 (m j) → 𝔼 nx}
    {g : 𝔼 (m k) → 𝔼 nx} (hf_mem : MemLp f 2 (μ j)) (hg_mem : MemLp g 2 (μ k))
    (hf0 : ∫ v, f v ∂μ j = 0) : ∫ u, ⟪f (u j), g (u k)⟫ ∂Measure.pi μ = 0 := by
  classical
  let proj : nx → 𝔼 nx →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ)
  let F (r : nx) (l : ι) (v : 𝔼 (m l)) : ℝ :=
    if hlj : l = j then proj r (f (hlj ▸ v)) else if hlk : l = k then proj r (g (hlk ▸ v)) else 1
  have hF_int (r : nx) (l : ι) : Integrable (F r l) (μ l) := by
    dsimp only [F]; split_ifs with hlj hlk
    · subst hlj; exact (hf_mem.continuousLinearMap_comp (proj r)).integrable one_le_two
    · subst hlk; exact (hg_mem.continuousLinearMap_comp (proj r)).integrable one_le_two
    · exact integrable_const 1
  have hF_prod (r : nx) (u : ∀ l, 𝔼 (m l)) : (∏ l, F r l (u l)) = g (u k) r * f (u j) r := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase (Finset.univ.erase j) _
        (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
      Finset.prod_eq_one fun l hl ↦ by
        simp [F, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1, (Finset.mem_erase.mp hl).1],
      mul_one]; simp [F, proj, hjk.symm, mul_comm]
  rw [show (fun u : ∀ l, 𝔼 (m l) ↦ ⟪f (u j), g (u k)⟫) = fun u ↦ ∑ r : nx, g (u k) r * f (u j) r
      by ext u; simp [PiLp.inner_apply],
    integral_finsetSum Finset.univ fun r _ ↦ by
      simpa only [hF_prod r] using Integrable.fintype_prod_dep (hF_int r)]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp_rw [← hF_prod r]; rw [integral_fintype_prod_eq_prod (F r)]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by
    rw [show F r j = fun v ↦ proj r (f v) by ext v; simp [F],
      (proj r).integral_comp_comm (hf_mem.integrable one_le_two), hf0, map_zero])
private lemma memLp_eval_pi {ι : Type*} [Fintype ι] {m : ι → Type*} [∀ j, Fintype (m j)]
    {μ : ∀ j, Measure (𝔼 (m j))} [∀ j, IsProbabilityMeasure (μ j)] (hμ : ∀ j, MemLp id 2 (μ j))
    (j : ι) : MemLp (fun u : ∀ k, 𝔼 (m k) ↦ u j) 2 (Measure.pi μ) :=
  (hμ j).comp_measurePreserving (measurePreserving_eval μ j)
private lemma integral_eval_quad {ι : Type*} [Fintype ι] {m : ι → Type*} [∀ j, Fintype (m j)]
    [∀ j, DecidableEq (m j)] {μ : ∀ j, Measure (𝔼 (m j))} [∀ j, IsProbabilityMeasure (μ j)]
    (j : ι) (M : Matrix (m j) (m j) ℝ) (c : 𝔼 (m j)) :
    ∫ u : ∀ k, 𝔼 (m k), ⟪u j - c, Mᴸ (u j - c)⟫ ∂Measure.pi μ = ∫ v, ⟪v - c, Mᴸ (v - c)⟫ ∂μ j := by
  have hcont : Continuous (fun v : 𝔼 (m j) ↦ ⟪v - c, Mᴸ (v - c)⟫) :=
    (continuous_id.sub continuous_const).inner
      (Mᴸ.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const))
  exact integral_comp_eval (μ := μ) (i := j) hcont.aestronglyMeasurable

section StageExpectationNoDecEq
variable {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]

/-- Integrability of the stage-plus-continuation quadratic objective on the joint product law. -/
theorem integrable_stageCost_add_quadraticValue (G : ClosedLoopKLLQGGame ι T nx m) (i : ι)
    (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (ηnext : ℝ) (x : 𝔼 nx)
    (μ : ∀ j, Measure (𝔼 (m j))) [∀ j, IsProbabilityMeasure (μ j)] (hμ : ∀ j, MemLp id 2 (μ j)) :
    Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦ G.toKLGame.stageCost i t x p.1 +
      quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2))
      ((Measure.pi μ).prod (G.toKLGame.distLaw t)) := by
  let U := ∀ k, 𝔼 (m k); let P := (Measure.pi μ).prod (G.toKLGame.distLaw t)
  have hd_prob : IsProbabilityMeasure (G.toKLGame.distLaw t) := by
    rw [ClosedLoopKLLQGGame.toKLGame_distLaw]; infer_instance
  have hp1 (j : ι) : MemLp (fun p : U × 𝔼 nx ↦ p.1 j) 2 P :=
    (memLp_eval_pi hμ j).comp_measurePreserving measurePreserving_fst
  have hp2 : MemLp (fun p : U × 𝔼 nx ↦ p.2) 2 P :=
    (by rw [ClosedLoopKLLQGGame.toKLGame_distLaw]; exact IsGaussian.memLp_two_id :
      MemLp id 2 (G.toKLGame.distLaw t)).comp_measurePreserving measurePreserving_snd
  have hcost : Integrable (fun p : U × 𝔼 nx ↦ G.toKLGame.stageCost i t x p.1) P := by
    simp only [ClosedLoopKLLQGGame.toKLGame_stageCost]
    refine ((integrable_const _).add (integrable_finsetSum Finset.univ fun j _ ↦ ?_)).const_mul _
    simpa only [real_inner_comm] using (hp1 j).integrable_inner_toEuclideanLin (G.R i j t)
  have hdyn : MemLp (fun p : U × 𝔼 nx ↦ G.toKLGame.dyn t x p.1 p.2) 2 P := by
    simp only [ClosedLoopKLLQGGame.toKLGame_dyn]
    exact ((memLp_const ((G.A t)ᴸ x)).add
      (memLp_finsetSum Finset.univ fun j _ ↦ memLp_toEuclideanLin (G.B j t) (hp1 j))).add hp2
  have hq : Integrable (fun p : U × 𝔼 nx ↦
      ⟪G.toKLGame.dyn t x p.1 p.2, Znextᴸ (G.toKLGame.dyn t x p.1 p.2)⟫) P := by
    simpa only [real_inner_comm] using hdyn.integrable_inner_toEuclideanLin Znext
  exact hcost.add (((hq.const_mul (2⁻¹ : ℝ)).add
    (Integrable.const_inner (𝕜 := ℝ) znext (hdyn.integrable one_le_two))).add (integrable_const _))

private lemma integral_stage_closed_form {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.IsHermitian) (znext : 𝔼 nx)
    (ηnext : ℝ) (x : 𝔼 nx) (μ : ∀ j, Measure (𝔼 (m j))) [∀ j, IsProbabilityMeasure (μ j)]
    (hμ : ∀ j, MemLp id 2 (μ j)) :
    ∫ p, (G.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2))
        ∂((Measure.pi μ).prod (G.toKLGame.distLaw t)) =
      2⁻¹ * ⟪x, (G.Q i t)ᴸ x⟫ +
        2⁻¹ * ∑ j, ((G.R i j t * TauCeti.covMatrix (μ j)).trace +
          ⟪∫ v, v ∂μ j, (G.R i j t)ᴸ (∫ v, v ∂μ j)⟫) +
        2⁻¹ * ((Znext * G.distCov).trace +
          ∑ j, (((G.B j t)ᵀ * Znext * G.B j t) * TauCeti.covMatrix (μ j)).trace) +
        quadraticValue Znext znext ηnext ((G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (∫ v, v ∂μ j)) := by
  classical
  let U := ∀ k, 𝔼 (m k)
  have hd_prob : IsProbabilityMeasure (G.toKLGame.distLaw t) := by
    rw [ClosedLoopKLLQGGame.toKLGame_distLaw]; infer_instance
  rw [integral_prod _ (integrable_stageCost_add_quadraticValue G i t Znext znext ηnext x μ hμ)]
  let w (u : U) := (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (u j)
  simp_rw [show ∀ u : U, ∫ d, (G.toKLGame.stageCost i t x u +
        quadraticValue Znext znext ηnext (G.toKLGame.dyn t x u d)) ∂(G.toKLGame.distLaw t) =
      G.toKLGame.stageCost i t x u + 2⁻¹ * (Znext * G.distCov).trace +
        quadraticValue Znext znext ηnext (w u) from fun u ↦ by
    rw [ClosedLoopKLLQGGame.toKLGame_distLaw]
    simp_rw [ClosedLoopKLLQGGame.toKLGame_dyn, show ∀ d, (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (u j) + d =
      w u + d from fun _ ↦ rfl, quadraticValue_add hZ znext ηnext (w u)]
    rw [integral_add (integrable_const _)
        (integrable_quadraticValue_multivariateGaussian _ _ _ _ _),
      integral_const, probReal_univ, one_smul,
      integral_quadraticValue_multivariateGaussian hZ _ _ 0 hG.distCov_psd]
    simp only [quadraticValue, map_zero, inner_zero_right, mul_zero, zero_add]; ring]
  let mVec (j : ι) : 𝔼 (m j) := ∫ v, v ∂μ j
  let mAll := (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (mVec j)
  let δ (j : ι) (v : 𝔼 (m j)) := (G.B j t)ᴸ (v - mVec j)
  have hδ_mem (j : ι) : MemLp (δ j) 2 (μ j) :=
    memLp_toEuclideanLin (G.B j t) ((hμ j).sub (memLp_const (mVec j)))
  have hδ_pi (j : ι) : MemLp (fun u : U ↦ δ j (u j)) 2 (Measure.pi μ) :=
    (hδ_mem j).comp_measurePreserving (measurePreserving_eval μ j)
  have hδ0 (j : ι) : ∫ v, δ j v ∂μ j = 0 := by
    let L := (G.B j t)ᴸ.toContinuousLinearMap
    have hsub : Integrable (fun v ↦ v - mVec j) (μ j) :=
      ((hμ j).integrable one_le_two).sub (integrable_const (mVec j))
    change ∫ v, L (v - mVec j) ∂μ j = 0
    rw [L.integral_comp_comm hsub, integral_sub (f := fun v ↦ v) ((hμ j).integrable one_le_two)
      (integrable_const (mVec j)), integral_const, probReal_univ, one_smul, sub_self, map_zero]
  have hj_cost (j : ι) : Integrable (fun u : U ↦ ⟪u j, (G.R i j t)ᴸ (u j)⟫) (Measure.pi μ) := by
    simpa only [real_inner_comm] using
      (memLp_eval_pi hμ j).integrable_inner_toEuclideanLin (G.R i j t)
  have hcost_int : Integrable (fun u : U ↦ G.toKLGame.stageCost i t x u) (Measure.pi μ) := by
    simp only [ClosedLoopKLLQGGame.toKLGame_stageCost]
    exact ((integrable_const _).add
      (integrable_finsetSum Finset.univ fun j _ ↦ hj_cost j)).const_mul _
  have hsum_mem : MemLp (fun u : U ↦ ∑ j, δ j (u j)) 2 (Measure.pi μ) :=
    memLp_finsetSum Finset.univ fun j _ ↦ hδ_pi j
  have hquad_δ : Integrable (fun u : U ↦ ⟪∑ j, δ j (u j), Znextᴸ (∑ l, δ l (u l))⟫)
      (Measure.pi μ) := by
    simpa only [real_inner_comm] using hsum_mem.integrable_inner_toEuclideanLin Znext
  have hlin_δ : Integrable (fun u : U ↦ ⟪znext + Znextᴸ mAll, ∑ j, δ j (u j)⟫) (Measure.pi μ) :=
    Integrable.const_inner (𝕜 := ℝ) (znext + Znextᴸ mAll) (hsum_mem.integrable one_le_two)
  have hqw_eq (u : U) : quadraticValue Znext znext ηnext (w u) =
      2⁻¹ * ⟪∑ j, δ j (u j), Znextᴸ (∑ l, δ l (u l))⟫ + ⟪znext + Znextᴸ mAll, ∑ j, δ j (u j)⟫ +
        quadraticValue Znext znext ηnext mAll := by
    rw [show w u = mAll + ∑ j, δ j (u j) by
      simp only [w, mAll, δ, map_sub, Finset.sum_sub_distrib]; abel,
      quadraticValue_add hZ znext ηnext mAll, quadraticValue]
  have hqw_int : Integrable (fun u : U ↦ quadraticValue Znext znext ηnext (w u))
      (Measure.pi μ) := by
    simp_rw [hqw_eq]; exact ((hquad_δ.const_mul _).add hlin_δ).add (integrable_const _)
  rw [integral_add3 hcost_int (integrable_const _) hqw_int,
    show ∫ u : U, G.toKLGame.stageCost i t x u ∂Measure.pi μ =
      2⁻¹ * ⟪x, (G.Q i t)ᴸ x⟫ + 2⁻¹ * ∑ j, ((G.R i j t * TauCeti.covMatrix (μ j)).trace +
        ⟪mVec j, (G.R i j t)ᴸ (mVec j)⟫) by
      simp only [ClosedLoopKLLQGGame.toKLGame_stageCost]
      rw [integral_const_mul, integral_add (integrable_const _)
        (integrable_finsetSum Finset.univ fun j _ ↦ hj_cost j), integral_const, probReal_univ,
        one_smul, integral_finsetSum Finset.univ fun j _ ↦ hj_cost j, mul_add]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa [mVec, sub_zero] using (integral_eval_quad (μ := μ) j (G.R i j t) 0).trans
        (integral_inner_toEuclideanLin_sub_eq_trace_add (hμ j) (hG.R_psd i j t).isHermitian 0),
    integral_const, probReal_univ, one_smul]
  simp_rw [hqw_eq]
  rw [integral_add3 (hquad_δ.const_mul _) hlin_δ (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul,
    show ∫ u : U, ⟪znext + Znextᴸ mAll, ∑ j, δ j (u j)⟫ ∂Measure.pi μ = 0 by
      rw [integral_inner (𝕜 := ℝ) (hsum_mem.integrable one_le_two),
        integral_finsetSum Finset.univ fun j _ ↦ (hδ_pi j).integrable one_le_two,
        Finset.sum_eq_zero fun j _ ↦ by
          have hc : Continuous (δ j) :=
            (G.B j t)ᴸ.toContinuousLinearMap.continuous.comp (continuous_id.sub continuous_const)
          rw [integral_comp_eval (μ := μ) (i := j) hc.aestronglyMeasurable, hδ0 j],
        inner_zero_right],
    show ∫ u : U, ⟪∑ j, δ j (u j), Znextᴸ (∑ l, δ l (u l))⟫ ∂Measure.pi μ =
      ∑ j, (((G.B j t)ᵀ * Znext * G.B j t) * TauCeti.covMatrix (μ j)).trace by
      simp_rw [fun u : U ↦ show ⟪∑ j, δ j (u j), Znextᴸ (∑ l, δ l (u l))⟫ =
          ∑ j, ∑ l, ⟪δ j (u j), Znextᴸ (δ l (u l))⟫ by
        rw [map_sum, sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ inner_sum _ _ _]
      have hjl (j l : ι) : Integrable (fun u : U ↦ ⟪δ j (u j), Znextᴸ (δ l (u l))⟫)
          (Measure.pi μ) := (hδ_pi j).integrable_inner (memLp_toEuclideanLin Znext (hδ_pi l))
      rw [integral_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ hjl j l]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun l _ ↦ hjl j l,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        Finset.sum_eq_zero fun l hl ↦ integral_inner_pi_zero_of_ne (Finset.ne_of_mem_erase hl).symm
          (hδ_mem j) (memLp_toEuclideanLin Znext (hδ_mem l)) (hδ0 j), add_zero]
      dsimp only [δ]; simp_rw [fun u : U ↦ inner_self_transpose_mul (G.B j t) Znext (u j - mVec j)]
      rw [integral_eval_quad (μ := μ) j ((G.B j t)ᵀ * Znext * G.B j t) (mVec j),
        integral_inner_toEuclideanLin_sub_eq_trace_add (hμ j)
          (isHermitian_transpose_mul_self hZ (G.B j t)) (mVec j)]; simp [mVec]]
  dsimp only [mAll, mVec]; ring

/-- **Affine-Gaussian stage Bellman evaluation**: stage expectation plus real KL penalty equals
`quadraticValue (stepZ ...) (stepz ...) (stepEta ...) x` under positive-definite `covStar`. -/
theorem stage_expectation_add_klDiv_affineGaussianKernel {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.IsHermitian)
    (znext : 𝔼 nx) (ηnext : ℝ) (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j))
    {covStar : ∀ j, Matrix (m j) (m j) ℝ} (hcov : ∀ j, (covStar j).PosDef) (x : 𝔼 nx) :
    (∫ p, (G.toKLGame.stageCost i t x p.1 +
          quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2))
          ∂((Measure.pi (fun j ↦ affineGaussianKernel (K j) (κ j) (covStar j) x)).prod
            (G.toKLGame.distLaw t))) +
        G.regWeight i * (klDiv (affineGaussianKernel (K i) (κ i) (covStar i) x)
          (G.toKLGame.refPolicy i t x)).toReal =
      quadraticValue (stepZ G i t Znext K) (stepz G i t Znext znext K κ)
        (stepEta G i t Znext znext ηnext κ covStar) x := by
  let μ (j : ι) := affineGaussianKernel (K j) (κ j) (covStar j) x
  have hμ_prob (j : ι) : IsProbabilityMeasure (μ j) := by
    dsimp only [μ]; rw [affineGaussianKernel_apply]; infer_instance
  have hμ_mem (j : ι) : MemLp id 2 (μ j) := by
    dsimp only [μ]; rw [affineGaussianKernel_apply]; exact IsGaussian.memLp_two_id
  rw [integral_stage_closed_form hG i t hZ znext ηnext x μ hμ_mem]
  simp_rw [show ∀ j, (∫ v, v ∂μ j) = -(K j)ᴸ x - κ j from fun j ↦ by
      dsimp only [μ]; rw [affineGaussianKernel_apply, integral_id_multivariateGaussian],
    show ∀ j, TauCeti.covMatrix (μ j) = covStar j from fun j ↦ by
      dsimp only [μ]; rw [affineGaussianKernel_apply,
        covMatrix_multivariateGaussian _ (hcov j).posSemidef]]
  rw [ClosedLoopKLLQGGame.toKLGame_refPolicy, affineGaussianKernel_apply,
    affineGaussianKernel_apply, toReal_klDiv_multivariateGaussian _ _ (hcov i) (hG.refCov_pd i t),
    show (-(G.refGain i t)ᴸ x - G.refOffset i t) - (-(K i)ᴸ x - κ i) =
      (K i - G.refGain i t)ᴸ x + (κ i - G.refOffset i t) by rw [map_sub, LinearMap.sub_apply]; abel,
    show (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (-(K j)ᴸ x - κ j) =
      closedLoopDrift G t κ + (closedLoopA G t K)ᴸ x by
      simp only [closedLoopDrift, closedLoopA, sub_eq_add_neg, map_add, map_neg, map_sum,
        LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, toEuclideanLin_mul_apply]; abel,
    quadraticValue_add hZ znext ηnext (closedLoopDrift G t κ)]
  simp_rw [show ∀ j, ⟪-(K j)ᴸ x - κ j, (G.R i j t)ᴸ (-(K j)ᴸ x - κ j)⟫ =
      ⟪x, ((K j)ᵀ * G.R i j t * K j)ᴸ x⟫ + 2 * ⟪((K j)ᵀ * G.R i j t)ᴸ (κ j), x⟫ +
        ⟪κ j, (G.R i j t)ᴸ (κ j)⟫ from fun j ↦ by
      rw [show -(K j)ᴸ x - κ j = -((K j)ᴸ x + κ j) by abel, map_neg, inner_neg_left,
        inner_neg_right, neg_neg]
      exact inner_add_toEuclideanLin_self (K j) (hG.R_psd i j t).isHermitian x (κ j),
    inner_add_toEuclideanLin_self (K i - G.refGain i t)
      (hG.refCov_pd i t).inv.isHermitian x (κ i - G.refOffset i t)]
  have hF_quad := inner_self_transpose_mul (closedLoopA G t K) Znext x
  have hF_lin := (inner_transpose_toEuclideanLin (closedLoopA G t K)
    (znext + Znextᴸ (closedLoopDrift G t κ)) x).symm
  simp only [quadraticValue, stepZ, stepz, stepEta, hF_quad, hF_lin, map_add, map_smul,
    map_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, inner_add_right,
    inner_add_left, inner_smul_right, inner_smul_left, inner_sum, sum_inner,
    Finset.sum_add_distrib, ← Finset.mul_sum, conj_trivial]; ring
end StageExpectationNoDecEq

section StageExpectationDecEq
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
  (G : ClosedLoopKLLQGGame ι T nx m)

/-- Linear gradient coefficient of player `i`'s control in the stage Bellman expectation. -/
noncomputable def playerLinearGrad (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ)
    (znext : 𝔼 nx) (x : 𝔼 nx) (mVec : ∀ j, 𝔼 (m j)) : 𝔼 (m i) :=
  ((G.B i t)ᵀ * Znext)ᴸ ((G.A t)ᴸ x + ∑ j ∈ Finset.univ.erase i, (G.B j t)ᴸ (mVec j)) +
    (G.B i t)ᵀᴸ znext
lemma playerLinearGrad_def (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (x : 𝔼 nx) (mVec : ∀ j, 𝔼 (m j)) : playerLinearGrad G i t Znext znext x mVec =
      ((G.B i t)ᵀ * Znext)ᴸ ((G.A t)ᴸ x + ∑ j ∈ Finset.univ.erase i, (G.B j t)ᴸ (mVec j)) +
        (G.B i t)ᵀᴸ znext := by rfl

/-- `playerLinearGrad` depends only on the opponent control means `mVec j` for `j ≠ i`. -/
theorem playerLinearGrad_congr (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (x : 𝔼 nx) {mVec₁ mVec₂ : ∀ j, 𝔼 (m j)} (h : ∀ j, j ≠ i → mVec₁ j = mVec₂ j) :
    playerLinearGrad G i t Znext znext x mVec₁ = playerLinearGrad G i t Znext znext x mVec₂ := by
  simp only [playerLinearGrad]; congr 3
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.ne_of_mem_erase hj)]

/-- Algebraic decomposition relating `playerControlHessian` and `playerLinearGrad` to
`coupledRiccatiLin`. -/
theorem coupledRiccatiLin_add_playerLinearGrad (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ)
    (znext : ι → 𝔼 nx) (x : 𝔼 nx) (mVec : ∀ j, 𝔼 (m j)) (i : ι) :
    (G.regWeight i • (G.refCov i t)⁻¹ + playerControlHessian G i t (Znext i))ᴸ (mVec i) +
      playerLinearGrad G i t (Znext i) (znext i) x mVec =
    coupledRiccatiLin G t Znext mVec i + ((G.B i t)ᵀ * Znext i)ᴸ ((G.A t)ᴸ x) +
      (G.B i t)ᵀᴸ (znext i) := by
  rw [coupledRiccatiLin_apply, playerLinearGrad_def,
    show ∑ j ∈ Finset.univ.erase i, ((G.B i t)ᵀ * Znext i * G.B j t)ᴸ (mVec j) =
      ((G.B i t)ᵀ * Znext i)ᴸ (∑ j ∈ Finset.univ.erase i, (G.B j t)ᴸ (mVec j)) by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ toEuclideanLin_mul_apply _ _ _,
    show G.regWeight i • (G.refCov i t)⁻¹ + G.R i i t + (G.B i t)ᵀ * Znext i * G.B i t =
      G.regWeight i • (G.refCov i t)⁻¹ + playerControlHessian G i t (Znext i) by
      simp [playerControlHessian, add_assoc]]
  simp only [map_add, LinearMap.add_apply]; abel

/-- First-order optimality identity at any stagewise Riccati solution `(K, κ)`. -/
theorem IsStageRiccatiSolution.first_order_optimality {G : ClosedLoopKLLQGGame ι T nx m}
    {t : Fin (T + 1)} {Znext : ι → Matrix nx nx ℝ} {znext : ι → 𝔼 nx} {K : ∀ j, Matrix (m j) nx ℝ}
    {κ : ∀ j, 𝔼 (m j)} (hsol : IsStageRiccatiSolution G t Znext znext K κ) (i : ι) (x : 𝔼 nx) :
    (playerControlHessian G i t (Znext i))ᴸ (-(K i)ᴸ x - κ i) +
      playerLinearGrad G i t (Znext i) (znext i) x (fun j ↦ -(K j)ᴸ x - κ j) +
      G.regWeight i • (G.refCov i t)⁻¹ᴸ
        ((-(K i)ᴸ x - κ i) - (-(G.refGain i t)ᴸ x - G.refOffset i t)) = 0 := by
  have hi := congr_fun (coupledRiccatiLin_neg_apply hsol x) i
  have hb := coupledRiccatiLin_add_playerLinearGrad G t Znext znext x (fun j ↦ -(K j)ᴸ x - κ j) i
  rw [hi, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply] at hb
  have hb' : G.regWeight i • (G.refCov i t)⁻¹ᴸ (-(K i)ᴸ x - κ i) +
      (playerControlHessian G i t (Znext i))ᴸ (-(K i)ᴸ x - κ i) +
      playerLinearGrad G i t (Znext i) (znext i) x (fun j ↦ -(K j)ᴸ x - κ j) =
      G.regWeight i • (G.refCov i t)⁻¹ᴸ (-(G.refGain i t)ᴸ x - G.refOffset i t) :=
    hb.trans (by abel)
  rw [(G.refCov i t)⁻¹ᴸ.map_sub, smul_sub, ← hb']; abel

/-- Constant term in player `i`'s stage Bellman expectation depending only on `μ j` for `j ≠ i`. -/
noncomputable def playerConstTerm (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ)
    (znext : 𝔼 nx) (ηnext : ℝ) (x : 𝔼 nx) (μ : ∀ j, Measure (𝔼 (m j))) : ℝ :=
  2⁻¹ * ⟪x, (G.Q i t)ᴸ x⟫ +
    2⁻¹ * ∑ j ∈ Finset.univ.erase i, ((G.R i j t * TauCeti.covMatrix (μ j)).trace +
      ⟪∫ v, v ∂μ j, (G.R i j t)ᴸ (∫ v, v ∂μ j)⟫) +
    2⁻¹ * ((Znext * G.distCov).trace +
      ∑ j ∈ Finset.univ.erase i, (((G.B j t)ᵀ * Znext * G.B j t) * TauCeti.covMatrix (μ j)).trace) +
    quadraticValue Znext znext ηnext
      ((G.A t)ᴸ x + ∑ j ∈ Finset.univ.erase i, (G.B j t)ᴸ (∫ v, v ∂μ j))
lemma playerConstTerm_def (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (ηnext : ℝ) (x : 𝔼 nx) (μ : ∀ j, Measure (𝔼 (m j))) :
    playerConstTerm G i t Znext znext ηnext x μ = 2⁻¹ * ⟪x, (G.Q i t)ᴸ x⟫ +
      2⁻¹ * ∑ j ∈ Finset.univ.erase i, ((G.R i j t * TauCeti.covMatrix (μ j)).trace +
        ⟪∫ v, v ∂μ j, (G.R i j t)ᴸ (∫ v, v ∂μ j)⟫) +
      2⁻¹ * ((Znext * G.distCov).trace + ∑ j ∈ Finset.univ.erase i,
        (((G.B j t)ᵀ * Znext * G.B j t) * TauCeti.covMatrix (μ j)).trace) +
      quadraticValue Znext znext ηnext
        ((G.A t)ᴸ x + ∑ j ∈ Finset.univ.erase i, (G.B j t)ᴸ (∫ v, v ∂μ j)) := by rfl

/-- `playerConstTerm` depends only on the opponent control distributions `μ j` for `j ≠ i`. -/
theorem playerConstTerm_congr (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (ηnext : ℝ) (x : 𝔼 nx) {μ₁ μ₂ : ∀ j, Measure (𝔼 (m j))} (h : ∀ j, j ≠ i → μ₁ j = μ₂ j) :
    playerConstTerm G i t Znext znext ηnext x μ₁ = playerConstTerm G i t Znext znext ηnext x μ₂ :=
  by rw [playerConstTerm_def, playerConstTerm_def]
     exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
       (congrArg (2⁻¹ * ·) (Finset.sum_congr rfl fun j hj ↦ by
         rw [h j (Finset.ne_of_mem_erase hj)])))
       (congrArg (2⁻¹ * ·) (congrArg (_ + ·)
         (Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.ne_of_mem_erase hj)]))))
       (congrArg _ (congrArg (_ + ·)
         (Finset.sum_congr rfl fun j hj ↦ by rw [h j (Finset.ne_of_mem_erase hj)])))

/-- **Stage Bellman expectation decomposition**: isolates player `i`'s control distribution `μ i`
as a quadratic integral whose gradient and constant terms depend only on `μ j` for `j ≠ i`. -/
theorem stage_expectation_quadraticValue {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.IsHermitian) (znext : 𝔼 nx)
    (ηnext : ℝ) (x : 𝔼 nx) (μ : ∀ j, Measure (𝔼 (m j))) [∀ j, IsProbabilityMeasure (μ j)]
    (hμ : ∀ j, MemLp id 2 (μ j)) :
    ∫ p, (G.toKLGame.stageCost i t x p.1 +
        quadraticValue Znext znext ηnext (G.toKLGame.dyn t x p.1 p.2))
        ∂((Measure.pi μ).prod (G.toKLGame.distLaw t)) =
      ∫ ui, (2⁻¹ * ⟪ui, (playerControlHessian G i t Znext)ᴸ ui⟫ +
          ⟪playerLinearGrad G i t Znext znext x (fun j ↦ ∫ v, v ∂μ j), ui⟫ +
          playerConstTerm G i t Znext znext ηnext x μ) ∂(μ i) := by
  rw [integral_stage_closed_form hG i t hZ znext ηnext x μ hμ,
    integral_quad_of_memLp_two (hμ i)
      (isHermitian_playerControlHessian (hG.R_diag_pd i t).isHermitian hZ)]
  let mVec (j : ι) : 𝔼 (m j) := ∫ v, v ∂μ j
  let mOther := (G.A t)ᴸ x + ∑ j ∈ Finset.univ.erase i, (G.B j t)ᴸ (mVec j)
  rw [show (G.A t)ᴸ x + ∑ j, (G.B j t)ᴸ (mVec j) = mOther + (G.B i t)ᴸ (mVec i) by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; dsimp only [mOther]; abel,
    quadraticValue_add hZ znext ηnext mOther,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ (G.R i j t * TauCeti.covMatrix (μ j)).trace +
      ⟪mVec j, (G.R i j t)ᴸ (mVec j)⟫) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ
      (fun j ↦ (((G.B j t)ᵀ * Znext * G.B j t) * TauCeti.covMatrix (μ j)).trace)
      (Finset.mem_univ i)]
  change _ = 2⁻¹ * ((playerControlHessian G i t Znext * TauCeti.covMatrix (μ i)).trace +
    ⟪mVec i, (playerControlHessian G i t Znext)ᴸ (mVec i)⟫) +
    ⟪playerLinearGrad G i t Znext znext x mVec, mVec i⟫ +
    playerConstTerm G i t Znext znext ηnext x μ
  rw [show (playerControlHessian G i t Znext * TauCeti.covMatrix (μ i)).trace =
      (G.R i i t * TauCeti.covMatrix (μ i)).trace +
        (((G.B i t)ᵀ * Znext * G.B i t) * TauCeti.covMatrix (μ i)).trace by
      simp [playerControlHessian, add_mul, Matrix.trace_add],
    show ⟪mVec i, (playerControlHessian G i t Znext)ᴸ (mVec i)⟫ =
      ⟪mVec i, (G.R i i t)ᴸ (mVec i)⟫ + ⟪(G.B i t)ᴸ (mVec i), Znextᴸ ((G.B i t)ᴸ (mVec i))⟫ by
      rw [inner_self_transpose_mul (G.B i t) Znext (mVec i)]
      simp [playerControlHessian, map_add, LinearMap.add_apply, inner_add_right],
    show ⟪playerLinearGrad G i t Znext znext x mVec, mVec i⟫ =
      ⟪znext + Znextᴸ mOther, (G.B i t)ᴸ (mVec i)⟫ by
      simp only [playerLinearGrad, mOther, toEuclideanLin_mul_apply, inner_add_left,
        inner_transpose_toEuclideanLin]; ring]
  dsimp only [playerConstTerm, mOther, mVec, quadraticValue]; ring
end StageExpectationDecEq

end Papers.arxiv_2402_14174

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

public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2402_14174.OperatorLimits

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Order.Field

/-!
# MaxEnt / ECE Asymptotic Reduction (Corollary 1)

KL-to-differential-entropy decomposition, coupled Maximum-Entropy / Exploratory Entropic Cost
Equilibrium (*MaxEnt / ECE*) Riccati recursion, positive-semidefinite/definite invariants, and the
infinite-covariance singular-value limit $\sigma_{\min}(\tilde{\Sigma}_t^i) \to \infty$
(Corollary 1, `subtex/formulation.tex`, lines 522–530) for Lidard et al., *Blending Data-Driven
Priors in Dynamic Games* (`arXiv:2402.14174v3`).

## Main declarations

* `Papers.arxiv_2402_14174.klDiv_gaussian_eq_neg_multivariateDiffEntropy_add`: real KL-to-entropy
  decomposition $\lambda D_{\mathrm{KL}}(\mu \,\|\, \mathcal{N}(\tilde{\mu}, \tilde{\Sigma}))
  = -\lambda h(\mu) + \text{quad/logdet terms}$.
* `Papers.arxiv_2402_14174.maxEntRiccatiLin`, `Papers.arxiv_2402_14174.maxEntStageGain`,
  `Papers.arxiv_2402_14174.maxEntStageOffset`, `Papers.arxiv_2402_14174.maxEntStepZ`,
  `Papers.arxiv_2402_14174.maxEntStepz`, `Papers.arxiv_2402_14174.maxEntRiccatiZ`,
  `Papers.arxiv_2402_14174.maxEntRiccatiz`, `Papers.arxiv_2402_14174.maxEntRiccatiGain`,
  `Papers.arxiv_2402_14174.maxEntRiccatiOffset`, `Papers.arxiv_2402_14174.maxEntRiccatiCov`,
  `Papers.arxiv_2402_14174.maxEntRiccatiPolicy`,
  `Papers.arxiv_2402_14174.ClosedLoopKLLQGGame.HasUniqueMaxEntRiccatiSolution`: coupled MaxEnt /
  ECE Riccati recursion and ECE Gaussian feedback policy.
* `Papers.arxiv_2402_14174.posSemidef_maxEntRiccatiZ`,
  `Papers.arxiv_2402_14174.posDef_maxEntRiccatiCov`: PSD and PD invariants along the recursion.
* `Papers.arxiv_2402_14174.closedLoopGameWithRef`,
  `Papers.arxiv_2402_14174.closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue`,
  `Papers.arxiv_2402_14174.openLoop_tendsto_maxEnt_of_tendsto_minSingularValue`,
  `Papers.arxiv_2402_14174.closedLoop_tendsto_maxEnt_fixedRef_of_tendsto_minSingularValue`,
  `Papers.arxiv_2402_14174.openLoop_tendsto_maxEnt_fixedRef_of_tendsto_minSingularValue`:
  Corollary 1 (both varying-reference and fixed-reference formulations).

## Source correspondence

* `subtex/formulation.tex`:
  * Lines 522–530 (Corollary 1, Reduction to the MaxEnt Game):
    `klDiv_gaussian_eq_neg_multivariateDiffEntropy_add`,
    `closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue`,
    `openLoop_tendsto_maxEnt_of_tendsto_minSingularValue`,
    `closedLoop_tendsto_maxEnt_fixedRef_of_tendsto_minSingularValue`,
    `openLoop_tendsto_maxEnt_fixedRef_of_tendsto_minSingularValue`.

## Formalization Notes

* The stagewise coupled MaxEnt Riccati unique-solvability assumption is made explicit via
  `ClosedLoopKLLQGGame.HasUniqueMaxEntRiccatiSolution`, mirroring
  `ClosedLoopKLLQGGame.HasUniqueRiccatiSolution` for Theorem 1.
* When the reference mean/gain/offset are fixed while $\sigma_{\min}(\tilde{\Sigma}_t^i) \to \infty$
  (`closedLoop_tendsto_maxEnt_fixedRef_of_tendsto_minSingularValue` and
  `openLoop_tendsto_maxEnt_fixedRef_of_tendsto_minSingularValue`), only `PosDef` and
  `σ_min(refCov) → ∞` are needed; when the reference mean/gain/offset also vary along the filter,
  vanishing precision-weighted drift is mathematically required.
-/

public section

open Filter InformationTheory MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2402_14174

local postfix:1024 "ᴸ" => Matrix.toEuclideanLin
local prefix:max "𝔼 " => EuclideanSpace ℝ

/-! ### 1. KL-to-Differential-Entropy Bridge and MaxEnt/ECE Riccati Definitions -/

/-- **KL-to-differential-entropy bridge** for Gaussian feedback policies: for any probability
measure `μ` with finite second moment (`MemLp id 2 μ`) and positive-definite reference covariance
`covRef`, `reg * (klDiv μ (N(μref, covRef))).toReal` equals
`-reg * (multivariateDiffEntropy μ).toReal` plus the reference quadratic expectation and
`log det covRef` constant. -/
theorem klDiv_gaussian_eq_neg_multivariateDiffEntropy_add {d : Type*} [Fintype d] [DecidableEq d]
    {μ : Measure (𝔼 d)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (hμ_ent : multivariateDiffEntropy μ ≠ ⊥) (reg : ℝ) (μref : 𝔼 d) {covRef : Matrix d d ℝ}
    (hcovRef : covRef.PosDef) :
    reg * (klDiv μ (multivariateGaussian μref covRef)).toReal =
      -reg * (multivariateDiffEntropy μ).toReal +
        reg * (2⁻¹ * ((covRef⁻¹ * TauCeti.covMatrix μ).trace +
            ⟪(∫ y, y ∂μ) - μref, covRef⁻¹ᴸ ((∫ y, y ∂μ) - μref)⟫) +
          (Fintype.card d : ℝ) / 2 * Real.log (2 * Real.pi) +
          2⁻¹ * Real.log covRef.det) := by
  have hbridge := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add hμ μref hcovRef
  have hne_top_ent : multivariateDiffEntropy μ ≠ ⊤ :=
    multivariateDiffEntropy_ne_top_of_memLp_two hμ
  set C : ℝ := 2⁻¹ * ((covRef⁻¹ * TauCeti.covMatrix μ).trace +
      ⟪(∫ y, y ∂μ) - μref, covRef⁻¹ᴸ ((∫ y, y ∂μ) - μref)⟫) +
    (Fintype.card d : ℝ) / 2 * Real.log (2 * Real.pi) + 2⁻¹ * Real.log covRef.det
  have hkl_ne_top : klDiv μ (multivariateGaussian μref covRef) ≠ ∞ := by
    intro htop
    rw [htop, EReal.coe_ennreal_top] at hbridge
    have hneg_ent : -multivariateDiffEntropy μ ≠ ⊤ := by
      intro hnt
      apply hμ_ent
      simpa using congrArg Neg.neg hnt
    have hsum : -multivariateDiffEntropy μ + (C : EReal) ≠ ⊤ :=
      EReal.add_ne_top hneg_ent (EReal.coe_ne_top C)
    exact hsum hbridge.symm
  have hkl_coe : ((klDiv μ (multivariateGaussian μref covRef) : ℝ≥0∞) : EReal) =
      (((klDiv μ (multivariateGaussian μref covRef)).toReal : ℝ) : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hkl_ne_top]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  have hent_coe : multivariateDiffEntropy μ = (((multivariateDiffEntropy μ).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal hne_top_ent hμ_ent).symm
  rw [hkl_coe, hent_coe, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hbridge
  rw [hbridge]; ring

section MaxEntStepDefs

variable {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  (G : ClosedLoopKLLQGGame ι T nx m)

/-- Single-stage MaxEnt quadratic value matrix update $Z_t^{i,\mathrm{ME}}$. -/
noncomputable def maxEntStepZ (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ)
    (K : ∀ j, Matrix (m j) nx ℝ) : Matrix nx nx ℝ :=
  G.Q i t + ∑ j, (K j)ᵀ * G.R i j t * K j + (closedLoopA G t K)ᵀ * Znext * closedLoopA G t K

lemma maxEntStepZ_def (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ)
    (K : ∀ j, Matrix (m j) nx ℝ) :
    maxEntStepZ G i t Znext K =
      G.Q i t + ∑ j, (K j)ᵀ * G.R i j t * K j + (closedLoopA G t K)ᵀ * Znext * closedLoopA G t K :=
  by rfl

end MaxEntStepDefs

section MaxEntStepzDefs

variable {ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  (G : ClosedLoopKLLQGGame ι T nx m)

/-- Single-stage MaxEnt linear value vector update $z_t^{i,\mathrm{ME}}$. -/
noncomputable def maxEntStepz (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j)) : 𝔼 nx :=
  ∑ j, ((K j)ᵀ * G.R i j t)ᴸ (κ j) +
    (closedLoopA G t K)ᵀᴸ (znext + Znextᴸ (closedLoopDrift G t κ))

lemma maxEntStepz_def (i : ι) (t : Fin (T + 1)) (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx)
    (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j)) :
    maxEntStepz G i t Znext znext K κ =
      ∑ j, ((K j)ᵀ * G.R i j t)ᴸ (κ j) +
        (closedLoopA G t K)ᵀᴸ (znext + Znextᴸ (closedLoopDrift G t κ)) := by rfl

end MaxEntStepzDefs

section MaxEntDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  (G : ClosedLoopKLLQGGame ι T nx m)

/-- Stagewise coupled MaxEnt/ECE Riccati linear operator on $\prod_j \mathbb{R}^{m_j}$, obtained
from `coupledRiccatiLin` in the limit $\tilde{\Sigma}_t^i \to \infty$ (dropping $\lambda^i
(\tilde{\Sigma}_t^i)^{-1}$). -/
noncomputable def maxEntRiccatiLin (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ) :
    (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i)) :=
  LinearMap.pi fun i ↦ ((G.R i i t + (G.B i t)ᵀ * Znext i * G.B i t)ᴸ).comp (LinearMap.proj i) +
    ∑ j ∈ Finset.univ.erase i, (((G.B i t)ᵀ * Znext i * G.B j t)ᴸ).comp (LinearMap.proj j)

@[simp]
lemma maxEntRiccatiLin_apply (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ)
    (v : ∀ j, 𝔼 (m j)) (i : ι) : maxEntRiccatiLin G t Znext v i =
      (G.R i i t + (G.B i t)ᵀ * Znext i * G.B i t)ᴸ (v i) +
        ∑ j ∈ Finset.univ.erase i, ((G.B i t)ᵀ * Znext i * G.B j t)ᴸ (v j) := by
  simp [maxEntRiccatiLin, LinearMap.sum_apply]

/-- Stage MaxEnt feedback gains $K_t^{i,\mathrm{ME}}$ solving `maxEntRiccatiLin` (`0` if
singular). -/
noncomputable def maxEntStageGain (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ) :
    ∀ i, Matrix (m i) nx ℝ := by
  classical
  exact if h : Function.Bijective (maxEntRiccatiLin G t Znext) then
    let e := LinearEquiv.ofBijective (maxEntRiccatiLin G t Znext) h
    let rhs := LinearMap.pi fun k ↦ ((G.B k t)ᵀ * Znext k * G.A t)ᴸ
    fun i ↦ Matrix.toEuclideanLin.symm ((LinearMap.proj i).comp (e.symm.toLinearMap.comp rhs))
  else 0

/-- Stage MaxEnt affine offsets $\kappa_t^{i,\mathrm{ME}}$ solving `maxEntRiccatiLin` (`0` if
singular). -/
noncomputable def maxEntStageOffset (t : Fin (T + 1)) (Znext : ι → Matrix nx nx ℝ)
    (znext : ι → 𝔼 nx) : ∀ i, 𝔼 (m i) := by
  classical
  exact if h : Function.Bijective (maxEntRiccatiLin G t Znext) then
    (LinearEquiv.ofBijective (maxEntRiccatiLin G t Znext) h).symm
      (fun i ↦ (G.B i t)ᵀᴸ (znext i))
  else 0

private noncomputable def maxEntRiccatiState :
    Fin (T + 2) → (ι → Matrix nx nx ℝ) × (ι → 𝔼 nx) :=
  Fin.reverseInduction (0, 0) fun t st ↦
    let K := maxEntStageGain G t st.1; let κ := maxEntStageOffset G t st.1 st.2
    (fun i ↦ maxEntStepZ G i t (st.1 i) K, fun i ↦ maxEntStepz G i t (st.1 i) (st.2 i) K κ)

/-- Backward MaxEnt/ECE Riccati quadratic value matrices $Z_s^{i,\mathrm{ME}}$ (`0` at `T+1`). -/
noncomputable def maxEntRiccatiZ (s : Fin (T + 2)) : ι → Matrix nx nx ℝ :=
  (maxEntRiccatiState G s).1

/-- Backward MaxEnt/ECE Riccati linear value vectors $z_s^{i,\mathrm{ME}}$ (`0` at `T+1`). -/
noncomputable def maxEntRiccatiz (s : Fin (T + 2)) : ι → 𝔼 nx :=
  (maxEntRiccatiState G s).2

/-- Backward MaxEnt/ECE feedback gain matrices $K_t^{i,\mathrm{ME}}$. -/
noncomputable def maxEntRiccatiGain (t : Fin (T + 1)) : ∀ i, Matrix (m i) nx ℝ :=
  maxEntStageGain G t (maxEntRiccatiZ G t.succ)

lemma maxEntRiccatiGain_def (t : Fin (T + 1)) :
    maxEntRiccatiGain G t = maxEntStageGain G t (maxEntRiccatiZ G t.succ) := by rfl

/-- Backward MaxEnt/ECE affine feedback offsets $\kappa_t^{i,\mathrm{ME}}$. -/
noncomputable def maxEntRiccatiOffset (t : Fin (T + 1)) : ∀ i, 𝔼 (m i) :=
  maxEntStageOffset G t (maxEntRiccatiZ G t.succ) (maxEntRiccatiz G t.succ)

lemma maxEntRiccatiOffset_def (t : Fin (T + 1)) :
    maxEntRiccatiOffset G t =
      maxEntStageOffset G t (maxEntRiccatiZ G t.succ) (maxEntRiccatiz G t.succ) := by rfl

/-- Backward MaxEnt/ECE Gaussian covariance matrices $\Sigma_t^{i,\mathrm{ECE}} =
\lambda^i (R_t^{ii} + (B_t^i)^\top Z_{t+1}^{i,\mathrm{ME}} B_t^i)^{-1}$. -/
noncomputable def maxEntRiccatiCov (t : Fin (T + 1)) (i : ι) : Matrix (m i) (m i) ℝ :=
  ((G.regWeight i)⁻¹ • playerControlHessian G i t (maxEntRiccatiZ G t.succ i))⁻¹

lemma maxEntRiccatiCov_def (t : Fin (T + 1)) (i : ι) :
    maxEntRiccatiCov G t i =
      ((G.regWeight i)⁻¹ • playerControlHessian G i t (maxEntRiccatiZ G t.succ i))⁻¹ := by rfl

/-- Backward MaxEnt/ECE Gaussian feedback policy profile. -/
noncomputable def maxEntRiccatiPolicy (i : ι) (t : Fin (T + 1)) : Kernel (𝔼 nx) (𝔼 (m i)) :=
  affineGaussianKernel (maxEntRiccatiGain G t i) (maxEntRiccatiOffset G t i)
    (maxEntRiccatiCov G t i)

lemma maxEntRiccatiPolicy_def (i : ι) (t : Fin (T + 1)) :
    maxEntRiccatiPolicy G i t =
      affineGaussianKernel (maxEntRiccatiGain G t i) (maxEntRiccatiOffset G t i)
        (maxEntRiccatiCov G t i) := by rfl

@[simp]
lemma maxEntRiccatiZ_last (i : ι) : maxEntRiccatiZ G (Fin.last (T + 1)) i = 0 := by
  simp [maxEntRiccatiZ, maxEntRiccatiState]

@[simp]
lemma maxEntRiccatiz_last (i : ι) : maxEntRiccatiz G (Fin.last (T + 1)) i = 0 := by
  simp [maxEntRiccatiz, maxEntRiccatiState]

@[simp]
lemma maxEntRiccatiZ_castSucc (t : Fin (T + 1)) (i : ι) :
    maxEntRiccatiZ G t.castSucc i =
      maxEntStepZ G i t (maxEntRiccatiZ G t.succ i) (maxEntRiccatiGain G t) := by
  simp [maxEntRiccatiZ, maxEntRiccatiGain, maxEntRiccatiState]

@[simp]
lemma maxEntRiccatiz_castSucc (t : Fin (T + 1)) (i : ι) :
    maxEntRiccatiz G t.castSucc i = maxEntStepz G i t (maxEntRiccatiZ G t.succ i)
      (maxEntRiccatiz G t.succ i) (maxEntRiccatiGain G t) (maxEntRiccatiOffset G t) := by
  simp [maxEntRiccatiz, maxEntRiccatiZ, maxEntRiccatiGain, maxEntRiccatiOffset,
    maxEntRiccatiState]

@[simp]
lemma maxEntRiccatiPolicy_apply (i : ι) (t : Fin (T + 1)) (x : 𝔼 nx) :
    maxEntRiccatiPolicy G i t x = multivariateGaussian
      (-(maxEntRiccatiGain G t i)ᴸ x - maxEntRiccatiOffset G t i) (maxEntRiccatiCov G t i) := by
  simp [maxEntRiccatiPolicy]

/-- Stagewise Markov property of `maxEntRiccatiPolicy G i t`. -/
instance instIsMarkovKernelMaxEntRiccatiPolicy (i : ι) (t : Fin (T + 1)) :
    IsMarkovKernel (maxEntRiccatiPolicy G i t) := by
  rw [maxEntRiccatiPolicy_def]; infer_instance

lemma maxEntStageGain_apply_single {t : Fin (T + 1)} {Znext : ι → Matrix nx nx ℝ}
    (hbij : Function.Bijective (maxEntRiccatiLin G t Znext)) (i : ι) (x : 𝔼 nx) :
    (maxEntStageGain G t Znext i)ᴸ x =
      ((LinearEquiv.ofBijective (maxEntRiccatiLin G t Znext) hbij).symm
        (fun k ↦ ((G.B k t)ᵀ * Znext k * G.A t)ᴸ x)) i := by
  dsimp only [maxEntStageGain]
  split_ifs
  simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearEquiv.coe_coe]
  rfl

lemma maxEntStageOffset_eq_symm {t : Fin (T + 1)} {Znext : ι → Matrix nx nx ℝ}
    (znext : ι → 𝔼 nx) (hbij : Function.Bijective (maxEntRiccatiLin G t Znext)) :
    maxEntStageOffset G t Znext znext =
      (LinearEquiv.ofBijective (maxEntRiccatiLin G t Znext) hbij).symm
        (fun i ↦ (G.B i t)ᵀᴸ (znext i)) := by
  dsimp only [maxEntStageOffset]
  split_ifs
  rfl

/-- Characterization of `maxEntStageGain` and `maxEntStageOffset` via the operator equation
`maxEntRiccatiLin`. -/
theorem maxEntRiccatiLin_stageGain_stageOffset {t : Fin (T + 1)} {Znext : ι → Matrix nx nx ℝ}
    (znext : ι → 𝔼 nx) (hbij : Function.Bijective (maxEntRiccatiLin G t Znext)) :
    (∀ x, maxEntRiccatiLin G t Znext (fun j ↦ (maxEntStageGain G t Znext j)ᴸ x) =
        fun k ↦ ((G.B k t)ᵀ * Znext k * G.A t)ᴸ x) ∧
      maxEntRiccatiLin G t Znext (maxEntStageOffset G t Znext znext) =
        fun k ↦ (G.B k t)ᵀᴸ (znext k) := by
  let e := LinearEquiv.ofBijective (maxEntRiccatiLin G t Znext) hbij
  refine ⟨fun x ↦ ?_, ?_⟩
  · have harg : (fun j ↦ (maxEntStageGain G t Znext j)ᴸ x) =
        e.symm (fun k ↦ ((G.B k t)ᵀ * Znext k * G.A t)ᴸ x) := by
      funext j; exact maxEntStageGain_apply_single G hbij j x
    rw [harg]
    exact e.apply_symm_apply _
  · rw [maxEntStageOffset_eq_symm G znext hbij]
    exact e.apply_symm_apply _

/-- Stagewise unique solvability of the MaxEnt/ECE coupled Riccati equations along the backward
recursion of `G`. -/
def ClosedLoopKLLQGGame.HasUniqueMaxEntRiccatiSolution : Prop :=
  ∀ t : Fin (T + 1), Function.Bijective (maxEntRiccatiLin G t (maxEntRiccatiZ G t.succ))

lemma ClosedLoopKLLQGGame.hasUniqueMaxEntRiccatiSolution_def :
    G.HasUniqueMaxEntRiccatiSolution =
      ∀ t : Fin (T + 1), Function.Bijective (maxEntRiccatiLin G t (maxEntRiccatiZ G t.succ)) :=
  by rfl

@[simp]
lemma ClosedLoopKLLQGGame.hasUniqueMaxEntRiccatiSolution_iff
    {G : ClosedLoopKLLQGGame ι T nx m} : G.HasUniqueMaxEntRiccatiSolution ↔
      ∀ t : Fin (T + 1), Function.Bijective (maxEntRiccatiLin G t (maxEntRiccatiZ G t.succ)) :=
  by rfl

/-- Under `G.WellPosed`, every MaxEnt Riccati matrix `maxEntRiccatiZ G s i` is positive
semidefinite. -/
theorem posSemidef_maxEntRiccatiZ {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (s : Fin (T + 2)) (i : ι) : (maxEntRiccatiZ G s i).PosSemidef := by
  induction s using Fin.reverseInduction with
  | last => simp [Matrix.PosSemidef.zero]
  | cast t ih =>
    rw [maxEntRiccatiZ_castSucc, maxEntStepZ]
    refine ((hG.Q_psd i t).add (posSemidef_sum Finset.univ fun j _ ↦ ?_)).add ?_
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        (hG.R_psd i j t).conjTranspose_mul_mul_same (maxEntRiccatiGain G t j)
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        ih.conjTranspose_mul_mul_same (closedLoopA G t (maxEntRiccatiGain G t))

/-- Under `G.WellPosed`, every MaxEnt ECE covariance `maxEntRiccatiCov G t i` is positive
definite. -/
theorem posDef_maxEntRiccatiCov {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (t : Fin (T + 1)) (i : ι) : (maxEntRiccatiCov G t i).PosDef := by
  rw [maxEntRiccatiCov]
  exact ((posDef_playerControlHessian (hG.R_diag_pd i t)
    (posSemidef_maxEntRiccatiZ hG t.succ i)).smul (inv_pos.mpr (hG.reg_pos i))).inv

end MaxEntDefinitions

/-! ### 2. Corollary 1: Infinite-Covariance MaxEnt / ECE Reduction -/

section GameWithRef

variable {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Replace the reference policy `(refGain, refOffset, refCov)` of a `ClosedLoopKLLQGGame` while
keeping all system matrices, costs, and KL weights unchanged. -/
noncomputable def closedLoopGameWithRef
    (Glim : ClosedLoopKLLQGGame ι T nx m) (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ) : ClosedLoopKLLQGGame ι T nx m :=
  { Glim with
    refGain := refGain
    refOffset := refOffset
    refCov := refCov }

@[simp]
lemma closedLoopGameWithRef_A (Glim : ClosedLoopKLLQGGame ι T nx m)
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ) :
    (closedLoopGameWithRef Glim refGain refOffset refCov).A = Glim.A := by rfl

@[simp]
lemma closedLoopGameWithRef_B (Glim : ClosedLoopKLLQGGame ι T nx m)
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ) :
    (closedLoopGameWithRef Glim refGain refOffset refCov).B = Glim.B := by rfl

@[simp]
lemma closedLoopGameWithRef_Q (Glim : ClosedLoopKLLQGGame ι T nx m)
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ) :
    (closedLoopGameWithRef Glim refGain refOffset refCov).Q = Glim.Q := by rfl

@[simp]
lemma closedLoopGameWithRef_R (Glim : ClosedLoopKLLQGGame ι T nx m)
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ) :
    (closedLoopGameWithRef Glim refGain refOffset refCov).R = Glim.R := by rfl

@[simp]
lemma closedLoopGameWithRef_regWeight (Glim : ClosedLoopKLLQGGame ι T nx m)
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ) :
    (closedLoopGameWithRef Glim refGain refOffset refCov).regWeight = Glim.regWeight := by rfl

@[simp]
lemma closedLoopGameWithRef_refGain (Glim : ClosedLoopKLLQGGame ι T nx m)
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ) :
    (closedLoopGameWithRef Glim refGain refOffset refCov).refGain = refGain := by rfl

@[simp]
lemma closedLoopGameWithRef_refOffset (Glim : ClosedLoopKLLQGGame ι T nx m)
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ) :
    (closedLoopGameWithRef Glim refGain refOffset refCov).refOffset = refOffset := by rfl

@[simp]
lemma closedLoopGameWithRef_refCov (Glim : ClosedLoopKLLQGGame ι T nx m)
    (refGain : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ) :
    (closedLoopGameWithRef Glim refGain refOffset refCov).refCov = refCov := by rfl

end GameWithRef

section MaxEntLimit

variable {α ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx]
  [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

private lemma toEuclideanLin_mul_eq {a b c : Type*} [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (M : Matrix a b ℝ) (N : Matrix b c ℝ) (x : 𝔼 c) :
    (M * N)ᴸ x = Mᴸ (Nᴸ x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma tendsto_matrix_mul {α a b c : Type*} [Fintype b] {F : Filter α}
    {A : α → Matrix a b ℝ} {Alim : Matrix a b ℝ} {B : α → Matrix b c ℝ} {Blim : Matrix b c ℝ}
    (hA : Tendsto A F (𝓝 Alim)) (hB : Tendsto B F (𝓝 Blim)) :
    Tendsto (fun k ↦ A k * B k) F (𝓝 (Alim * Blim)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto _).comp (hA.prodMk_nhds hB)

/-- **Corollary 1 (Closed-loop MaxEnt / ECE limit)**: given a well-posed baseline game `Glim`
with uniquely solvable MaxEnt Riccati recursion (`Glim.HasUniqueMaxEntRiccatiSolution`), and a
family of games `Gseq k` sharing `(A, B, Q, R, regWeight)` whose reference covariances satisfy
`σ_min(refCov k i t) → ∞` while the precision-weighted reference drifts
`(refCov k i t)⁻¹ * refGain k i t`, `(refGain k i t)ᵀ * (refCov k i t)⁻¹ * refGain k i t`,
`(refCov k i t)⁻¹ᴸ (refOffset k i t)`, and `((refGain k i t)ᵀ * (refCov k i t)⁻¹)ᴸ (refOffset k i
t)` vanish along `F`, then along `F`:
1. `Gseq k` eventually satisfies `HasUniqueRiccatiSolution`;
2. `riccatiZ`, `riccatiz`, `riccatiGain`, `riccatiOffset`, and `riccatiCov` converge to their MaxEnt
   / ECE counterparts; and
3. At every stage `t`, player `i`, and state `x`, `riccatiPolicy (Gseq k) i t x` converges weakly in
   `ProbabilityMeasure` to `maxEntRiccatiPolicy Glim i t x`. -/
theorem closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue
    {F : Filter α} {Glim : ClosedLoopKLLQGGame ι T nx m} (hGlim : Glim.WellPosed)
    (hME : Glim.HasUniqueMaxEntRiccatiSolution)
    (refGain : α → ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (refOffset : α → ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : α → ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ)
    (hGseq : ∀ k, (closedLoopGameWithRef Glim (refGain k) (refOffset k) (refCov k)).WellPosed)
    (hσ : ∀ i t, Tendsto (fun k ↦ (refCov k i t).minSingularValue) F atTop)
    (hGain : ∀ i t, Tendsto (fun k ↦ (refCov k i t)⁻¹ * refGain k i t) F (𝓝 0))
    (hGainQuad : ∀ i t, Tendsto (fun k ↦ (refGain k i t)ᵀ * (refCov k i t)⁻¹ * refGain k i t)
      F (𝓝 0))
    (hOff : ∀ i t, Tendsto (fun k ↦ (refCov k i t)⁻¹ᴸ (refOffset k i t)) F (𝓝 0))
    (hCrossOff : ∀ i t, Tendsto (fun k ↦
      ((refGain k i t)ᵀ * (refCov k i t)⁻¹)ᴸ (refOffset k i t)) F (𝓝 0)) :
    let Gseq := fun k ↦ closedLoopGameWithRef Glim (refGain k) (refOffset k) (refCov k)
    (∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F (𝓝 (maxEntRiccatiZ Glim s i))) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F (𝓝 (maxEntRiccatiz Glim s i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 (maxEntRiccatiGain Glim t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F (𝓝 (maxEntRiccatiOffset Glim t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F (𝓝 (maxEntRiccatiCov Glim t i))) ∧
    (∀ i t x, Tendsto (fun k ↦ (riccatiPolicy (Gseq k) i t x).toProbabilityMeasure) F
      (𝓝 ((maxEntRiccatiPolicy Glim i t x).toProbabilityMeasure))) := by
  intro Gseq
  have hInv : ∀ i t, Tendsto (fun k ↦ (refCov k i t)⁻¹) F (𝓝 0) :=
    fun i t ↦ inv_tendsto_zero_of_tendsto_minSingularValue (hσ i t)
  have hQuadDrift : ∀ i t {M : α → Matrix (m i) nx ℝ} {Mlim : Matrix (m i) nx ℝ},
      Tendsto M F (𝓝 Mlim) →
      Tendsto (fun k ↦ Glim.regWeight i • ((M k - refGain k i t)ᵀ * (refCov k i t)⁻¹ *
        (M k - refGain k i t))) F (𝓝 0) := by
    intro i t M Mlim hM
    have hMT := (continuous_id.matrix_transpose.tendsto _).comp hM
    have h1 : Tendsto (fun k ↦ (M k)ᵀ * (refCov k i t)⁻¹ * M k) F (𝓝 0) := by
      simpa using tendsto_matrix_mul (tendsto_matrix_mul hMT (hInv i t)) hM
    have h2 : Tendsto (fun k ↦ (M k)ᵀ * ((refCov k i t)⁻¹ * refGain k i t)) F (𝓝 0) := by
      simpa using tendsto_matrix_mul hMT (hGain i t)
    have h3 : Tendsto (fun k ↦ (refGain k i t)ᵀ * (refCov k i t)⁻¹ * M k) F (𝓝 0) := by
      have hsym : ∀ k, (refCov k i t)⁻¹ᵀ = (refCov k i t)⁻¹ := fun k ↦
        ((hGseq k).refCov_pd i t).inv.isHermitian.eq
      have hGT := (continuous_id.matrix_transpose.tendsto _).comp (hGain i t)
      have ht : Tendsto (fun k ↦ ((refCov k i t)⁻¹ * refGain k i t)ᵀ * M k) F (𝓝 0) := by
        simpa using tendsto_matrix_mul hGT hM
      refine ht.congr fun k ↦ ?_
      rw [Matrix.transpose_mul, hsym k]
    have h4 : Tendsto (fun k ↦ (refGain k i t)ᵀ * (refCov k i t)⁻¹ * refGain k i t) F (𝓝 0) :=
      hGainQuad i t
    have hexp : ∀ k, ((M k - refGain k i t)ᵀ * (refCov k i t)⁻¹ * (M k - refGain k i t)) =
        ((M k)ᵀ * (refCov k i t)⁻¹ * M k - (M k)ᵀ * ((refCov k i t)⁻¹ * refGain k i t)) -
        ((refGain k i t)ᵀ * (refCov k i t)⁻¹ * M k -
          (refGain k i t)ᵀ * (refCov k i t)⁻¹ * refGain k i t) := fun k ↦ by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    simp_rw [hexp]
    simpa using (((h1.sub h2).sub (h3.sub h4)).const_smul (Glim.regWeight i))
  have hLinDrift : ∀ i t {M : α → Matrix (m i) nx ℝ} {Mlim : Matrix (m i) nx ℝ}
      {v : α → 𝔼 (m i)} {vlim : 𝔼 (m i)}, Tendsto M F (𝓝 Mlim) → Tendsto v F (𝓝 vlim) →
      Tendsto (fun k ↦ Glim.regWeight i • (((M k - refGain k i t)ᵀ * (refCov k i t)⁻¹)ᴸ
        (v k - refOffset k i t))) F (𝓝 0) := by
    intro i t M Mlim v vlim hM hv
    have hMT := (continuous_id.matrix_transpose.tendsto _).comp hM
    have hsym : ∀ k, (refCov k i t)⁻¹ᵀ = (refCov k i t)⁻¹ := fun k ↦
      ((hGseq k).refCov_pd i t).inv.isHermitian.eq
    have hM_inv : Tendsto (fun k ↦ (M k)ᵀ * (refCov k i t)⁻¹) F (𝓝 0) := by
      simpa using tendsto_matrix_mul hMT (hInv i t)
    have h1 : Tendsto (fun k ↦ ((M k)ᵀ * (refCov k i t)⁻¹)ᴸ (v k)) F (𝓝 0) := by
      simpa using tendsto_toEuclideanLin_mul hM_inv hv
    have h2 : Tendsto (fun k ↦ (M k)ᵀᴸ ((refCov k i t)⁻¹ᴸ (refOffset k i t))) F (𝓝 0) := by
      simpa using tendsto_toEuclideanLin_mul hMT (hOff i t)
    have h3 : Tendsto (fun k ↦ ((refGain k i t)ᵀ * (refCov k i t)⁻¹)ᴸ (v k)) F (𝓝 0) := by
      have hT' : Tendsto (fun k ↦ (refGain k i t)ᵀ * (refCov k i t)⁻¹) F (𝓝 0) := by
        have ht : Tendsto (fun k ↦ ((refCov k i t)⁻¹ * refGain k i t)ᵀ) F (𝓝 0) := by
          rw [← Matrix.transpose_zero]
          exact (continuous_id.matrix_transpose.tendsto _).comp (hGain i t)
        exact ht.congr fun k ↦ by rw [Matrix.transpose_mul, hsym k]
      simpa using tendsto_toEuclideanLin_mul hT' hv
    have h4 : Tendsto (fun k ↦ ((refGain k i t)ᵀ * (refCov k i t)⁻¹)ᴸ (refOffset k i t)) F
        (𝓝 0) :=
      hCrossOff i t
    have hexp : ∀ k, ((M k - refGain k i t)ᵀ * (refCov k i t)⁻¹)ᴸ (v k - refOffset k i t) =
        (((M k)ᵀ * (refCov k i t)⁻¹)ᴸ (v k) - (M k)ᵀᴸ ((refCov k i t)⁻¹ᴸ (refOffset k i t))) -
        (((refGain k i t)ᵀ * (refCov k i t)⁻¹)ᴸ (v k) -
          ((refGain k i t)ᵀ * (refCov k i t)⁻¹)ᴸ (refOffset k i t)) := fun k ↦ by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, map_sub, LinearMap.sub_apply,
        toEuclideanLin_mul_eq]
      abel
    simp_rw [hexp]
    simpa using (((h1.sub h2).sub (h3.sub h4)).const_smul (Glim.regWeight i))
  have hBackward : ∀ s : Fin (T + 2),
      (∀ t : Fin (T + 1), s ≤ t.castSucc →
        (∀ᶠ k in F, Function.Bijective (coupledRiccatiLin (Gseq k) t
          (riccatiZ (Gseq k) t.succ))) ∧
        (∀ i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 (maxEntRiccatiGain Glim t i))) ∧
        (∀ i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F
          (𝓝 (maxEntRiccatiOffset Glim t i)))) ∧
      (∀ i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F (𝓝 (maxEntRiccatiZ Glim s i))) ∧
      (∀ i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F (𝓝 (maxEntRiccatiz Glim s i))) := by
    intro s
    induction s using Fin.reverseInduction with
    | last =>
      refine ⟨fun t ht ↦ absurd ht (not_le_of_gt t.castSucc_lt_last),
        fun i ↦ by simp [riccatiZ_last, maxEntRiccatiZ_last, tendsto_const_nhds],
        fun i ↦ by simp [riccatiz_last, maxEntRiccatiz_last, tendsto_const_nhds]⟩
    | cast t ih =>
      obtain ⟨ih_t, ihZ, ihz⟩ := ih
      have hL : ∀ v i, Tendsto
          (fun k ↦ coupledRiccatiLin (Gseq k) t (riccatiZ (Gseq k) t.succ) v i) F
          (𝓝 (maxEntRiccatiLin Glim t (maxEntRiccatiZ Glim t.succ) v i)) := by
        intro v i
        simp_rw [coupledRiccatiLin_apply]
        rw [maxEntRiccatiLin_apply]
        have hdiagM : Tendsto (fun k ↦ (Gseq k).regWeight i • ((Gseq k).refCov i t)⁻¹ +
            (Gseq k).R i i t + ((Gseq k).B i t)ᵀ * riccatiZ (Gseq k) t.succ i * (Gseq k).B i t) F
            (𝓝 (Glim.R i i t + (Glim.B i t)ᵀ * maxEntRiccatiZ Glim t.succ i * Glim.B i t)) := by
          have h1 : Tendsto (fun k ↦ Glim.regWeight i • (refCov k i t)⁻¹) F (𝓝 0) := by
            simpa using (hInv i t).const_smul (Glim.regWeight i)
          have h2 : Tendsto (fun k ↦ (Glim.B i t)ᵀ * riccatiZ (Gseq k) t.succ i * Glim.B i t) F
              (𝓝 ((Glim.B i t)ᵀ * maxEntRiccatiZ Glim t.succ i * Glim.B i t)) :=
            tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds (ihZ i)) tendsto_const_nhds
          simpa [Gseq] using (h1.add tendsto_const_nhds).add h2
        have hdiagV : Tendsto (fun k ↦ ((Gseq k).regWeight i • ((Gseq k).refCov i t)⁻¹ +
            (Gseq k).R i i t + ((Gseq k).B i t)ᵀ * riccatiZ (Gseq k) t.succ i * (Gseq k).B i t)ᴸ
            (v i)) F
            (𝓝 ((Glim.R i i t + (Glim.B i t)ᵀ * maxEntRiccatiZ Glim t.succ i * Glim.B i t)ᴸ
              (v i))) :=
          tendsto_toEuclideanLin_apply hdiagM
        have hoff : Tendsto (fun k ↦ ∑ j ∈ Finset.univ.erase i,
            (((Gseq k).B i t)ᵀ * riccatiZ (Gseq k) t.succ i * (Gseq k).B j t)ᴸ (v j)) F
            (𝓝 (∑ j ∈ Finset.univ.erase i,
              ((Glim.B i t)ᵀ * maxEntRiccatiZ Glim t.succ i * Glim.B j t)ᴸ (v j))) := by
          refine tendsto_finsetSum (Finset.univ.erase i) fun j _ ↦ ?_
          refine tendsto_toEuclideanLin_apply ?_
          simpa [Gseq] using tendsto_matrix_mul
            (tendsto_matrix_mul tendsto_const_nhds (ihZ i)) tendsto_const_nhds
        exact hdiagV.add hoff
      have hbij_ME := (ClosedLoopKLLQGGame.hasUniqueMaxEntRiccatiSolution_iff.mp hME) t
      have hev_bij_t : ∀ᶠ k in F,
          Function.Bijective (coupledRiccatiLin (Gseq k) t (riccatiZ (Gseq k) t.succ)) :=
        tendsto_blockOp_eventually_bijective hL hbij_ME
      have hrhs_K : ∀ (r : nx) (j : ι), Tendsto (fun k ↦
          (((Gseq k).B j t)ᵀ * riccatiZ (Gseq k) t.succ j * (Gseq k).A t +
            (Gseq k).regWeight j • (((Gseq k).refCov j t)⁻¹ * (Gseq k).refGain j t))ᴸ
            (EuclideanSpace.single r 1)) F
          (𝓝 (((Glim.B j t)ᵀ * maxEntRiccatiZ Glim t.succ j * Glim.A t)ᴸ
            (EuclideanSpace.single r 1))) := by
        intro r j
        refine tendsto_toEuclideanLin_apply ?_
        have h1 : Tendsto (fun k ↦ (Glim.B j t)ᵀ * riccatiZ (Gseq k) t.succ j * Glim.A t) F
            (𝓝 ((Glim.B j t)ᵀ * maxEntRiccatiZ Glim t.succ j * Glim.A t)) :=
          tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds (ihZ j)) tendsto_const_nhds
        have h2 : Tendsto (fun k ↦ Glim.regWeight j • ((refCov k j t)⁻¹ * refGain k j t)) F
            (𝓝 0) := by
          simpa using (hGain j t).const_smul (Glim.regWeight j)
        simpa [Gseq] using h1.add h2
      have hK_lim : ∀ i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F
          (𝓝 (maxEntRiccatiGain Glim t i)) := by
        intro i
        refine tendsto_matrix_of_toEuclideanLin_single fun r ↦ ?_
        have hsol_eq : ∀ᶠ k in F, coupledRiccatiLin (Gseq k) t (riccatiZ (Gseq k) t.succ)
            (fun j ↦ (riccatiGain (Gseq k) t j)ᴸ (EuclideanSpace.single r 1)) =
            fun j ↦ (((Gseq k).B j t)ᵀ * riccatiZ (Gseq k) t.succ j * (Gseq k).A t +
              (Gseq k).regWeight j • (((Gseq k).refCov j t)⁻¹ * (Gseq k).refGain j t))ᴸ
              (EuclideanSpace.single r 1) :=
          hev_bij_t.mono fun k hk ↦ by
            have hst := (isStageRiccatiSolution_iff_coupledRiccatiLin (Gseq k) t
              (riccatiZ (Gseq k) t.succ) (riccatiz (Gseq k) t.succ)
              (riccatiGain (Gseq k) t) (riccatiOffset (Gseq k) t)).mp (by
                rw [riccatiGain_def, riccatiOffset_def]
                exact isStageRiccatiSolution_stageGain_stageOffset _ hk)
            exact hst.1 (EuclideanSpace.single r 1)
        have hsolve := ((continuous_apply i).tendsto _).comp
          (tendsto_blockOp_solve hL (hrhs_K r) hbij_ME hsol_eq)
        rw [maxEntRiccatiGain_def,
          maxEntStageGain_apply_single Glim hbij_ME i (EuclideanSpace.single r 1)]
        exact hsolve
      have hrhs_κ : ∀ j, Tendsto (fun k ↦
          ((Gseq k).B j t)ᵀᴸ (riccatiz (Gseq k) t.succ j) +
            (Gseq k).regWeight j • ((Gseq k).refCov j t)⁻¹ᴸ ((Gseq k).refOffset j t)) F
          (𝓝 ((Glim.B j t)ᵀᴸ (maxEntRiccatiz Glim t.succ j))) := by
        intro j
        have h1 : Tendsto (fun k ↦ (Glim.B j t)ᵀᴸ (riccatiz (Gseq k) t.succ j)) F
            (𝓝 ((Glim.B j t)ᵀᴸ (maxEntRiccatiz Glim t.succ j))) :=
          ((Glim.B j t)ᵀᴸ.toContinuousLinearMap.continuous.tendsto _).comp (ihz j)
        have h2 : Tendsto (fun k ↦ Glim.regWeight j • (refCov k j t)⁻¹ᴸ (refOffset k j t)) F
            (𝓝 0) := by
          simpa using (hOff j t).const_smul (Glim.regWeight j)
        simpa [Gseq] using h1.add h2
      have hκ_lim : ∀ i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F
          (𝓝 (maxEntRiccatiOffset Glim t i)) := by
        intro i
        have hsol_eq : ∀ᶠ k in F, coupledRiccatiLin (Gseq k) t (riccatiZ (Gseq k) t.succ)
            (riccatiOffset (Gseq k) t) = fun j ↦
              ((Gseq k).B j t)ᵀᴸ (riccatiz (Gseq k) t.succ j) +
              (Gseq k).regWeight j • ((Gseq k).refCov j t)⁻¹ᴸ ((Gseq k).refOffset j t) :=
          hev_bij_t.mono fun k hk ↦
            ((isStageRiccatiSolution_iff_coupledRiccatiLin (Gseq k) t
              (riccatiZ (Gseq k) t.succ) (riccatiz (Gseq k) t.succ)
              (riccatiGain (Gseq k) t) (riccatiOffset (Gseq k) t)).mp (by
                rw [riccatiGain_def, riccatiOffset_def]
                exact isStageRiccatiSolution_stageGain_stageOffset _ hk)).2
        have hsolve := ((continuous_apply i).tendsto _).comp
          (tendsto_blockOp_solve hL hrhs_κ hbij_ME hsol_eq)
        rw [maxEntRiccatiOffset_def,
          maxEntStageOffset_eq_symm Glim (maxEntRiccatiz Glim t.succ) hbij_ME]
        exact hsolve
      have hZ_lim : ∀ i, Tendsto (fun k ↦ riccatiZ (Gseq k) t.castSucc i) F
          (𝓝 (maxEntRiccatiZ Glim t.castSucc i)) := by
        intro i
        simp_rw [riccatiZ_castSucc, stepZ_def]
        rw [maxEntRiccatiZ_castSucc, maxEntStepZ_def]
        have hF : Tendsto (fun k ↦ closedLoopA (Gseq k) t (riccatiGain (Gseq k) t)) F
            (𝓝 (closedLoopA Glim t (maxEntRiccatiGain Glim t))) := by
          simp_rw [closedLoopA_def]
          exact tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ fun j _ ↦
            tendsto_matrix_mul tendsto_const_nhds (hK_lim j))
        have hRsum : Tendsto (fun k ↦ ∑ j, (riccatiGain (Gseq k) t j)ᵀ * (Gseq k).R i j t *
            riccatiGain (Gseq k) t j) F
            (𝓝 (∑ j, (maxEntRiccatiGain Glim t j)ᵀ * Glim.R i j t *
              maxEntRiccatiGain Glim t j)) :=
          tendsto_finsetSum Finset.univ fun j _ ↦
            tendsto_matrix_mul
              (tendsto_matrix_mul ((continuous_id.matrix_transpose.tendsto _).comp (hK_lim j))
                tendsto_const_nhds)
              (hK_lim j)
        have hFz : Tendsto (fun k ↦ (closedLoopA (Gseq k) t (riccatiGain (Gseq k) t))ᵀ *
            riccatiZ (Gseq k) t.succ i * closedLoopA (Gseq k) t (riccatiGain (Gseq k) t)) F
            (𝓝 ((closedLoopA Glim t (maxEntRiccatiGain Glim t))ᵀ * maxEntRiccatiZ Glim t.succ i *
              closedLoopA Glim t (maxEntRiccatiGain Glim t))) :=
          tendsto_matrix_mul
            (tendsto_matrix_mul ((continuous_id.matrix_transpose.tendsto _).comp hF) (ihZ i)) hF
        have hreg := hQuadDrift i t (hK_lim i)
        simpa [Gseq] using ((tendsto_const_nhds.add hRsum).add hFz).add hreg
      have hz_lim : ∀ i, Tendsto (fun k ↦ riccatiz (Gseq k) t.castSucc i) F
          (𝓝 (maxEntRiccatiz Glim t.castSucc i)) := by
        intro i
        simp_rw [riccatiz_castSucc, stepz_def]
        rw [maxEntRiccatiz_castSucc, maxEntStepz_def]
        have hcore := tendsto_stepz_core Glim i t (ihZ i) (ihz i) hK_lim hκ_lim
        have hreg := hLinDrift i t (hK_lim i) (hκ_lim i)
        have heq_main : ∀ k, (∑ j, ((riccatiGain (Gseq k) t j)ᵀ * (Gseq k).R i j t)ᴸ
              (riccatiOffset (Gseq k) t j) + (closedLoopA (Gseq k) t (riccatiGain (Gseq k) t))ᵀᴸ
              (riccatiz (Gseq k) t.succ i + (riccatiZ (Gseq k) t.succ i)ᴸ
                (closedLoopDrift (Gseq k) t (riccatiOffset (Gseq k) t)))) =
            (∑ j, ((riccatiGain (Gseq k) t j)ᵀ * Glim.R i j t)ᴸ
              (riccatiOffset (Gseq k) t j) + (closedLoopA Glim t (riccatiGain (Gseq k) t))ᵀᴸ
              (riccatiz (Gseq k) t.succ i + (riccatiZ (Gseq k) t.succ i)ᴸ
                (closedLoopDrift Glim t (riccatiOffset (Gseq k) t)))) := fun k ↦ by
          simp [Gseq, closedLoopA_def, closedLoopDrift_def]
        simp_rw [heq_main]
        simpa [Gseq] using hcore.add hreg
      refine ⟨fun r hr ↦ ?_, hZ_lim, hz_lim⟩
      rcases eq_or_lt_of_le hr with heq | hlt
      · have hrt : r = t := (Fin.castSucc_injective _ heq).symm
        subst hrt
        exact ⟨hev_bij_t, hK_lim, hκ_lim⟩
      · exact ih_t r (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))
  obtain ⟨h0_steps, _, _⟩ := hBackward 0
  have hsteps : ∀ t : Fin (T + 1),
      (∀ᶠ k in F, Function.Bijective (coupledRiccatiLin (Gseq k) t
        (riccatiZ (Gseq k) t.succ))) ∧
      (∀ i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 (maxEntRiccatiGain Glim t i))) ∧
      (∀ i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F (𝓝 (maxEntRiccatiOffset Glim t i))) :=
    fun t ↦ h0_steps t (Fin.zero_le _)
  have hev_sol : ∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution := by
    simp only [ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff]
    exact eventually_all.mpr fun t ↦ (hsteps t).1
  have hZ_all : ∀ s i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F (𝓝 (maxEntRiccatiZ Glim s i)) :=
    fun s i ↦ (hBackward s).2.1 i
  have hz_all : ∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F (𝓝 (maxEntRiccatiz Glim s i)) :=
    fun s i ↦ (hBackward s).2.2 i
  have hCov : ∀ t i, Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F
      (𝓝 (maxEntRiccatiCov Glim t i)) := by
    intro t i
    simp_rw [riccatiCov_def, eqCov_def, playerControlHessian_def]
    rw [maxEntRiccatiCov_def, playerControlHessian_def]
    have hP : Tendsto (fun k ↦ ((Gseq k).regWeight i)⁻¹ •
        ((Gseq k).R i i t + ((Gseq k).B i t)ᵀ * riccatiZ (Gseq k) t.succ i * (Gseq k).B i t) +
        ((Gseq k).refCov i t)⁻¹) F
        (𝓝 ((Glim.regWeight i)⁻¹ •
          (Glim.R i i t + (Glim.B i t)ᵀ * maxEntRiccatiZ Glim t.succ i * Glim.B i t))) := by
      have hH : Tendsto (fun k ↦ (Glim.regWeight i)⁻¹ •
          (Glim.R i i t + (Glim.B i t)ᵀ * riccatiZ (Gseq k) t.succ i * Glim.B i t)) F
          (𝓝 ((Glim.regWeight i)⁻¹ •
            (Glim.R i i t + (Glim.B i t)ᵀ * maxEntRiccatiZ Glim t.succ i * Glim.B i t))) :=
        ((tendsto_const_nhds.add
          (tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds (hZ_all t.succ i))
            tendsto_const_nhds)).const_smul _)
      simpa [Gseq] using hH.add (hInv i t)
    have hdet : ((Glim.regWeight i)⁻¹ •
        (Glim.R i i t + (Glim.B i t)ᵀ * maxEntRiccatiZ Glim t.succ i * Glim.B i t)).det ≠ 0 := by
      have hpd : ((Glim.regWeight i)⁻¹ •
          playerControlHessian Glim i t (maxEntRiccatiZ Glim t.succ i)).PosDef :=
        (posDef_playerControlHessian (hGlim.R_diag_pd i t)
          (posSemidef_maxEntRiccatiZ hGlim t.succ i)).smul (inv_pos.mpr (hGlim.reg_pos i))
      rw [playerControlHessian_def] at hpd
      exact hpd.det_pos.ne'
    exact tendsto_matrix_inv_of_det_ne_zero hP hdet
  refine ⟨hev_sol, hZ_all, hz_all, fun t i ↦ (hsteps t).2.1 i, fun t i ↦ (hsteps t).2.2 i, hCov,
    fun i t x ↦ ?_⟩
  simp_rw [riccatiPolicy_apply, maxEntRiccatiPolicy_apply]
  have hmean : Tendsto (fun k ↦ -(riccatiGain (Gseq k) t i)ᴸ x - riccatiOffset (Gseq k) t i) F
      (𝓝 (-(maxEntRiccatiGain Glim t i)ᴸ x - maxEntRiccatiOffset Glim t i)) :=
    (tendsto_toEuclideanLin_apply ((hsteps t).2.1 i)).neg.sub ((hsteps t).2.2 i)
  exact tendsto_probMeasure_gaussian hmean (hCov t i)
    (fun k ↦ (posDef_riccatiCov (hGseq k) t i).posSemidef)
    (posDef_maxEntRiccatiCov hGlim t i).posSemidef

/-- **Corollary 1 (Open-loop MaxEnt / ECE limit)**: specializes
`closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue` to open-loop `KLLQGGame`s where
$\tilde{K}_t^i = 0$ and $\tilde{\mu}_t^i$ stays controlled while
$\sigma_{\min}(\tilde{\Sigma}_t^i) \to \infty$. -/
theorem openLoop_tendsto_maxEnt_of_tendsto_minSingularValue
    {F : Filter α} {Glim : KLLQGGame ι T nx m} (hGlim : Glim.WellPosed)
    (hME : Glim.toClosedLoop.HasUniqueMaxEntRiccatiSolution)
    (refMean : α → ∀ i, Fin (T + 1) → 𝔼 (m i))
    (refCov : α → ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ)
    (hGseq : ∀ k, (closedLoopGameWithRef Glim.toClosedLoop (fun _ _ ↦ 0)
      (fun i t ↦ -refMean k i t) (refCov k)).WellPosed)
    (hσ : ∀ i t, Tendsto (fun k ↦ (refCov k i t).minSingularValue) F atTop)
    (hOff : ∀ i t, Tendsto (fun k ↦ (refCov k i t)⁻¹ᴸ (refMean k i t)) F (𝓝 0)) :
    let Gseq := fun k ↦ closedLoopGameWithRef Glim.toClosedLoop (fun _ _ ↦ 0)
      (fun i t ↦ -refMean k i t) (refCov k)
    (∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F
      (𝓝 (maxEntRiccatiZ Glim.toClosedLoop s i))) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F
      (𝓝 (maxEntRiccatiz Glim.toClosedLoop s i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F
      (𝓝 (maxEntRiccatiGain Glim.toClosedLoop t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F
      (𝓝 (maxEntRiccatiOffset Glim.toClosedLoop t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F
      (𝓝 (maxEntRiccatiCov Glim.toClosedLoop t i))) ∧
    (∀ i t x, Tendsto (fun k ↦ (riccatiPolicy (Gseq k) i t x).toProbabilityMeasure) F
      (𝓝 ((maxEntRiccatiPolicy Glim.toClosedLoop i t x).toProbabilityMeasure))) :=
  closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue hGlim.toClosedLoop hME (fun _ _ _ ↦ 0)
    (fun k i t ↦ -refMean k i t) refCov hGseq hσ
    (fun _ _ ↦ by simpa using tendsto_const_nhds)
    (fun _ _ ↦ by simpa using tendsto_const_nhds)
    (fun i t ↦ by simpa using (hOff i t).neg)
    (fun _ _ ↦ by simpa using tendsto_const_nhds)

/-- **Corollary 1 (Closed-loop MaxEnt / ECE limit with fixed reference gains/offsets)**:
specializes `closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue` to fixed `(Glim.refGain,
Glim.refOffset)` as $\sigma_{\min}(\tilde{\Sigma}_t^i) \to \infty$, discharging all
precision-weighted drift limits automatically via
`inv_tendsto_zero_of_tendsto_minSingularValue`. -/
theorem closedLoop_tendsto_maxEnt_fixedRef_of_tendsto_minSingularValue
    {F : Filter α} {Glim : ClosedLoopKLLQGGame ι T nx m} (hGlim : Glim.WellPosed)
    (hME : Glim.HasUniqueMaxEntRiccatiSolution)
    (refCov : α → ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ)
    (hcov_pd : ∀ k i t, (refCov k i t).PosDef)
    (hσ : ∀ i t, Tendsto (fun k ↦ (refCov k i t).minSingularValue) F atTop) :
    let Gseq := fun k ↦ closedLoopGameWithRef Glim Glim.refGain Glim.refOffset (refCov k)
    (∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F (𝓝 (maxEntRiccatiZ Glim s i))) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F (𝓝 (maxEntRiccatiz Glim s i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 (maxEntRiccatiGain Glim t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F (𝓝 (maxEntRiccatiOffset Glim t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F (𝓝 (maxEntRiccatiCov Glim t i))) ∧
    (∀ i t x, Tendsto (fun k ↦ (riccatiPolicy (Gseq k) i t x).toProbabilityMeasure) F
      (𝓝 ((maxEntRiccatiPolicy Glim i t x).toProbabilityMeasure))) := by
  have hGseq : ∀ k, (closedLoopGameWithRef Glim Glim.refGain Glim.refOffset
      (refCov k)).WellPosed := fun k ↦ { hGlim with refCov_pd := hcov_pd k }
  have hInv : ∀ i t, Tendsto (fun k ↦ (refCov k i t)⁻¹) F (𝓝 0) :=
    fun i t ↦ inv_tendsto_zero_of_tendsto_minSingularValue (hσ i t)
  exact closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue hGlim hME
    (fun _ ↦ Glim.refGain) (fun _ ↦ Glim.refOffset) refCov hGseq hσ
    (fun i t ↦ by
      simpa only [Matrix.zero_mul] using tendsto_matrix_mul (hInv i t)
        (tendsto_const_nhds (x := Glim.refGain i t)))
    (fun i t ↦ by
      simpa only [Matrix.mul_zero, Matrix.zero_mul] using
        tendsto_matrix_mul (tendsto_matrix_mul (tendsto_const_nhds (x := (Glim.refGain i t)ᵀ))
          (hInv i t)) (tendsto_const_nhds (x := Glim.refGain i t)))
    (fun i t ↦ by
      simpa only [map_zero, LinearMap.zero_apply] using
        tendsto_toEuclideanLin_apply (x := Glim.refOffset i t) (hInv i t))
    (fun i t ↦ by
      simpa only [Matrix.mul_zero, map_zero, LinearMap.zero_apply] using
        tendsto_toEuclideanLin_apply (x := Glim.refOffset i t)
          (tendsto_matrix_mul (tendsto_const_nhds (x := (Glim.refGain i t)ᵀ)) (hInv i t)))

/-- **Corollary 1 (Open-loop MaxEnt / ECE limit with fixed reference means)**: specializes
`openLoop_tendsto_maxEnt_of_tendsto_minSingularValue` to fixed `Glim.refMean` as
$\sigma_{\min}(\tilde{\Sigma}_t^i) \to \infty$. -/
theorem openLoop_tendsto_maxEnt_fixedRef_of_tendsto_minSingularValue
    {F : Filter α} {Glim : KLLQGGame ι T nx m} (hGlim : Glim.WellPosed)
    (hME : Glim.toClosedLoop.HasUniqueMaxEntRiccatiSolution)
    (refCov : α → ∀ i, Fin (T + 1) → Matrix (m i) (m i) ℝ)
    (hcov_pd : ∀ k i t, (refCov k i t).PosDef)
    (hσ : ∀ i t, Tendsto (fun k ↦ (refCov k i t).minSingularValue) F atTop) :
    let Gseq := fun k ↦ closedLoopGameWithRef Glim.toClosedLoop (fun _ _ ↦ 0)
      (fun i t ↦ -Glim.refMean i t) (refCov k)
    (∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F
      (𝓝 (maxEntRiccatiZ Glim.toClosedLoop s i))) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F
      (𝓝 (maxEntRiccatiz Glim.toClosedLoop s i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F
      (𝓝 (maxEntRiccatiGain Glim.toClosedLoop t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F
      (𝓝 (maxEntRiccatiOffset Glim.toClosedLoop t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F
      (𝓝 (maxEntRiccatiCov Glim.toClosedLoop t i))) ∧
    (∀ i t x, Tendsto (fun k ↦ (riccatiPolicy (Gseq k) i t x).toProbabilityMeasure) F
      (𝓝 ((maxEntRiccatiPolicy Glim.toClosedLoop i t x).toProbabilityMeasure))) :=
  openLoop_tendsto_maxEnt_of_tendsto_minSingularValue hGlim hME (fun _ ↦ Glim.refMean) refCov
    (fun k ↦ { hGlim.toClosedLoop with refCov_pd := hcov_pd k }) hσ
    (fun i t ↦ by
      simpa using tendsto_toEuclideanLin_apply (x := Glim.refMean i t)
        (inv_tendsto_zero_of_tendsto_minSingularValue (hσ i t)))

end MaxEntLimit

end Papers.arxiv_2402_14174

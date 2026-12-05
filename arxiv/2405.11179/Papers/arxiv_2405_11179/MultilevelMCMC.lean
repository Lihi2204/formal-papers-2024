module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sohail Reddy, Hillary Fairbanks,
   "Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models",
   arXiv:2405.11179 (v1), https://arxiv.org/abs/2405.11179. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11179.HierarchicalGRF
public import Papers.arxiv_2405_11179.FilteredMCMC
public import TauCeti.Probability.Kernel.Composition.Power

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multilevel Delayed Acceptance MCMC and Hierarchical Detailed Balance

This module formalizes the hierarchical coarse-mode / fine-complement Gaussian product
factorization, Algorithm 2, and Lemma 1 of Sohail Reddy and Hillary Fairbanks,
*Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models*
(`arXiv:2405.11179v1`), under standard Lean axioms. Stationary-distribution consistency across
hierarchies, total-variation ergodicity uniqueness, the literal full-vector pCN counterexample, and
the two-level hierarchy witnesses live in `Papers.arxiv_2405_11179.HierarchyConsistency`.

## Main declarations

- **Hierarchical coarse-mode / fine-complement maps and Gaussian factorization**:
  `Papers.arxiv_2405_11179.coarseModeProj`,
  `Papers.arxiv_2405_11179.coarseSourceLift`,
  `Papers.arxiv_2405_11179.fineComplementProj`,
  `Papers.arxiv_2405_11179.hierarchicalSplit`,
  `Papers.arxiv_2405_11179.hierarchicalMerge`,
  `Papers.arxiv_2405_11179.fineComplementPrior`,
  `Papers.arxiv_2405_11179.map_hierarchicalSplit_multivariateGaussian`,
  `Papers.arxiv_2405_11179.map_hierarchicalMerge_prod_prior`.
- **MLDA proposal/transition kernels, subsampled kernel powers, and Lemma 1**:
  `Papers.arxiv_2405_11179.mldaProposalKernel`,
  `Papers.arxiv_2405_11179.map_conditionedSourceTerm_pcn_eq_mldaProposalKernel`,
  `Papers.arxiv_2405_11179.delayedAcceptanceProb_mlda_apply`,
  `Papers.arxiv_2405_11179.mldaKernel`,
  `Papers.arxiv_2405_11179.isReversible_mldaProposalKernel`,
  `Papers.arxiv_2405_11179.isReversible_pow_kernel`,
  `Papers.arxiv_2405_11179.isReversible_mldaKernel`,
  `Papers.arxiv_2405_11179.isReversible_mldaKernel_filteredMH`,
  `Papers.arxiv_2405_11179.invariant_mldaKernel_filteredMH`,
  `Papers.arxiv_2405_11179.isReversible_mldaKernel_filteredMH_normalizedDensityMeasure`,
  `Papers.arxiv_2405_11179.isReversible_mldaKernel_filteredPCN_gaussianObs`.

## Source correspondence

- `main.tex` (`arXiv:2405.11179v1`), `\label{subsec:MCMC:ML}`
  (Section 2.2, lines 648–651 and 712–736):
  - Hierarchical conditioning and Algorithm 2 (`\label{Alg:HMCMC}`, lines 648–651, 713–728):
    `coarseModeProj`, `coarseSourceLift`, `fineComplementProj`, `hierarchicalSplit`,
    `hierarchicalMerge`, `fineComplementPrior`, `map_hierarchicalSplit_multivariateGaussian`,
    `map_hierarchicalMerge_prod_prior`, `mldaProposalKernel`,
    `map_conditionedSourceTerm_pcn_eq_mldaProposalKernel`, `delayedAcceptanceProb_mlda_apply`,
    `mldaKernel`.
  - Lemma 1 (lines 731–736):
    `isReversible_mldaProposalKernel`, `isReversible_pow_kernel`, `isReversible_mldaKernel`,
    `invariant_mldaKernel`, `isReversible_mldaKernel_normalizedDensityMeasure`,
    `isReversible_mldaKernel_filteredMH`, `invariant_mldaKernel_filteredMH`,
    `isReversible_mldaKernel_filteredMH_normalizedDensityMeasure`,
    `isReversible_mldaKernel_filteredPCN_gaussianObs`.

## Formalization Notes

- **Section 2.2, lines 648–651, Algorithm 2 (`\label{Alg:HMCMC}`, lines 718–722), and Lemma 1
  (lines 731–736) of `arXiv:2405.11179v1`**: The inline formula on line 649 and Algorithm 2 write
  the fine-level proposal as $\vec{\zeta}_L^P = \sqrt{1 - \beta^2}\,\vec{\zeta}_L^C +
  \beta\,\widetilde{\zeta}_L$ applied to the entire conditioned source vector
  $\widetilde{\zeta}_L = \Pi^T \vec{\zeta}_\ell^\star + (I - \Pi^T P^T)\,\vec{\zeta}_L$, while
  computing the multilevel acceptance ratio $\alpha_{ML}$ with
  $\mathcal{L}_\ell(\vec{y}_{\mathrm{obs}} \mid \vec{\zeta}_\ell^C) /
  \mathcal{L}_\ell(\vec{y}_{\mathrm{obs}} \mid \vec{\zeta}_\ell^\star)$. For $|\beta| < 1$,
  applying pCN scaling to the coarse component of $\widetilde{\zeta}_L$ gives
  $P^T \vec{\zeta}_L^P = \sqrt{1 - \beta^2}\,\vec{\zeta}_\ell^C + \beta\,\vec{\zeta}_\ell^\star
  \neq \vec{\zeta}_\ell^\star$, so neither detailed balance nor invariance with respect to
  $\pi_L$ holds (`not_isReversible_literalMLDA_twoLevel_witness` in `HierarchyConsistency`).
  Following Lemma 2.5 of Lykkegaard et al. (*SIAM J. Uncertain. Quantif.* 11(1), 2023) cited in the
  proof of Lemma 1, `mldaProposalKernel` and `mldaKernel` apply the centered pCN update solely to
  the orthogonal fine-level complement while keeping the coarse component equal to
  $\Pi^T \vec{\zeta}_\ell^\star$ ($P^T \vec{\zeta}_L^P = \vec{\zeta}_\ell^\star$), for which
  Lemma 1 holds cleanly. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11179

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ProbabilityTheory

/-! ### 1. Hierarchical Source Decomposition and Gaussian Product Factorization -/

section HierarchicalMaps

variable {κ_c κ_f : Type*} [Fintype κ_c] [Fintype κ_f] [DecidableEq κ_f]

/-- Coarse-mode dual projection $\zeta_L \mapsto P^T \zeta_L$ from the fine source space
`EuclideanSpace ℝ κ_f` to the coarse source space `EuclideanSpace ℝ κ_c`. -/
def coarseModeProj (P : Matrix κ_f κ_c ℝ) :
    EuclideanSpace ℝ κ_f →L[ℝ] EuclideanSpace ℝ κ_c :=
  Pᵀ.toEuclideanLin.toContinuousLinearMap

/-- Definitional expansion of `coarseModeProj`. -/
theorem coarseModeProj_def (P : Matrix κ_f κ_c ℝ) :
    coarseModeProj P = Pᵀ.toEuclideanLin.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `coarseModeProj`. -/
@[simp, grind =]
theorem coarseModeProj_apply (P : Matrix κ_f κ_c ℝ) (ζ_L : EuclideanSpace ℝ κ_f) :
    coarseModeProj P ζ_L = Pᵀ.toEuclideanLin ζ_L := by rfl

variable [DecidableEq κ_c]

/-- Coarse-to-fine source lift $\zeta_\ell \mapsto \Pi^T \zeta_\ell$ using the multigrid
mass-weighted restriction `mgRestriction`. -/
def coarseSourceLift (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    EuclideanSpace ℝ κ_c →L[ℝ] EuclideanSpace ℝ κ_f :=
  (mgRestriction W_c W_f P)ᵀ.toEuclideanLin.toContinuousLinearMap

omit [DecidableEq κ_f] in
/-- Definitional expansion of `coarseSourceLift`. -/
theorem coarseSourceLift_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    coarseSourceLift W_c W_f P =
      (mgRestriction W_c W_f P)ᵀ.toEuclideanLin.toContinuousLinearMap := by rfl

omit [DecidableEq κ_f] in
/-- Pointwise evaluation of `coarseSourceLift`. -/
@[simp, grind =]
theorem coarseSourceLift_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ζ_c : EuclideanSpace ℝ κ_c) :
    coarseSourceLift W_c W_f P ζ_c = (mgRestriction W_c W_f P)ᵀ.toEuclideanLin ζ_c := by rfl

/-- Fine-level complement projection $\zeta_L \mapsto (I - \Pi^T P^T)\,\zeta_L$ onto the
coarse-annihilated fine source subspace. -/
def fineComplementProj (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    EuclideanSpace ℝ κ_f →L[ℝ] EuclideanSpace ℝ κ_f :=
  (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ).toEuclideanLin.toContinuousLinearMap

/-- Definitional expansion of `fineComplementProj`. -/
theorem fineComplementProj_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    fineComplementProj W_c W_f P =
      (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ).toEuclideanLin.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `fineComplementProj`. -/
@[simp, grind =]
theorem fineComplementProj_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ζ_L : EuclideanSpace ℝ κ_f) :
    fineComplementProj W_c W_f P ζ_L =
      (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ).toEuclideanLin ζ_L := by rfl

/-- Decomposition map splitting a fine source vector $\zeta_L$ into its coarse mode $P^T \zeta_L$
and fine complement $(I - \Pi^T P^T)\,\zeta_L$. -/
def hierarchicalSplit (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ζ_L : EuclideanSpace ℝ κ_f) :
    EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f :=
  (coarseModeProj P ζ_L, fineComplementProj W_c W_f P ζ_L)

/-- Definitional expansion of `hierarchicalSplit`. -/
theorem hierarchicalSplit_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    hierarchicalSplit W_c W_f P =
      fun ζ_L ↦ (coarseModeProj P ζ_L, fineComplementProj W_c W_f P ζ_L) := by rfl

/-- Pointwise evaluation of `hierarchicalSplit`. -/
@[simp, grind =]
theorem hierarchicalSplit_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (ζ_L : EuclideanSpace ℝ κ_f) :
    hierarchicalSplit W_c W_f P ζ_L =
      (coarseModeProj P ζ_L, fineComplementProj W_c W_f P ζ_L) := by rfl

/-- Measurability of `hierarchicalSplit`. -/
@[fun_prop]
theorem measurable_hierarchicalSplit (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    Measurable (hierarchicalSplit W_c W_f P) := by
  rw [hierarchicalSplit_def]
  exact (coarseModeProj P).continuous.measurable.prodMk
    (fineComplementProj W_c W_f P).continuous.measurable

/-- Reconstruction map merging a coarse source $\zeta_\ell$ and fine source $\zeta_L$ via
`conditionedSourceTerm`. -/
def hierarchicalMerge (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (p : EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f) :
    EuclideanSpace ℝ κ_f :=
  WithLp.toLp 2 (conditionedSourceTerm W_c W_f P p.1.ofLp p.2.ofLp)

/-- Definitional expansion of `hierarchicalMerge`. -/
theorem hierarchicalMerge_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    hierarchicalMerge W_c W_f P =
      fun p ↦ WithLp.toLp 2 (conditionedSourceTerm W_c W_f P p.1.ofLp p.2.ofLp) := by rfl

/-- Pointwise evaluation of `hierarchicalMerge`. -/
@[simp, grind =]
theorem hierarchicalMerge_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (p : EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f) :
    hierarchicalMerge W_c W_f P p =
      WithLp.toLp 2 (conditionedSourceTerm W_c W_f P p.1.ofLp p.2.ofLp) := by rfl

/-- Linear decomposition of `hierarchicalMerge`:
`hierarchicalMerge W_c W_f P p = coarseSourceLift W_c W_f P p.1 + fineComplementProj W_c W_f P p.2`.
-/
theorem hierarchicalMerge_eq_add (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (p : EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f) :
    hierarchicalMerge W_c W_f P p =
      coarseSourceLift W_c W_f P p.1 + fineComplementProj W_c W_f P p.2 := by
  ext i
  change conditionedSourceTerm W_c W_f P p.1.ofLp p.2.ofLp i =
    (coarseSourceLift W_c W_f P p.1) i + (fineComplementProj W_c W_f P p.2) i
  rw [conditionedSourceTerm_apply, coarseSourceLift_apply, fineComplementProj_apply,
    Matrix.toLpLin_apply, Matrix.toLpLin_apply]

/-- Measurability of `hierarchicalMerge`. -/
@[fun_prop]
theorem measurable_hierarchicalMerge (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    Measurable (hierarchicalMerge W_c W_f P) := by
  have heq : hierarchicalMerge W_c W_f P =
      fun p ↦ coarseSourceLift W_c W_f P p.1 + fineComplementProj W_c W_f P p.2 :=
    funext (hierarchicalMerge_eq_add W_c W_f P)
  rw [heq]
  exact ((coarseSourceLift W_c W_f P).continuous.measurable.comp measurable_fst).add
    ((fineComplementProj W_c W_f P).continuous.measurable.comp measurable_snd)

/-- Idempotence of the fine complement matrix $(I - \Pi^T P^T)^2 = I - \Pi^T P^T$ under nested
mass compatibility. -/
theorem fineComplementProj_comp_self {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    (ζ_L : EuclideanSpace ℝ κ_f) :
    fineComplementProj W_c W_f P (fineComplementProj W_c W_f P ζ_L) =
      fineComplementProj W_c W_f P ζ_L := by
  have hQ : ((mgRestriction W_c W_f P)ᵀ * Pᵀ) * ((mgRestriction W_c W_f P)ᵀ * Pᵀ) =
      (mgRestriction W_c W_f P)ᵀ * Pᵀ := by
    have hPR : Pᵀ * (mgRestriction W_c W_f P)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, mgRestriction_mul_prolongation hWc hcompat, Matrix.transpose_one]
    calc
      ((mgRestriction W_c W_f P)ᵀ * Pᵀ) * ((mgRestriction W_c W_f P)ᵀ * Pᵀ)
        = (mgRestriction W_c W_f P)ᵀ * (Pᵀ * (mgRestriction W_c W_f P)ᵀ) * Pᵀ := by
            simp only [Matrix.mul_assoc]
      _ = (mgRestriction W_c W_f P)ᵀ * Pᵀ := by rw [hPR, Matrix.mul_one]
  have hidem : (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) * (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) =
      1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ, sub_self, sub_zero]
  ext i
  rw [fineComplementProj_apply, fineComplementProj_apply, Matrix.toLpLin_apply,
    Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hidem]

/-- Exact left inverse: merging the split components of $\zeta_L$ recovers $\zeta_L$ identically. -/
theorem hierarchicalMerge_hierarchicalSplit {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    (ζ_L : EuclideanSpace ℝ κ_f) :
    hierarchicalMerge W_c W_f P (hierarchicalSplit W_c W_f P ζ_L) = ζ_L := by
  rw [hierarchicalMerge_eq_add, hierarchicalSplit_apply,
    fineComplementProj_comp_self hWc hcompat ζ_L]
  ext i
  simp only [PiLp.add_apply, coarseSourceLift_apply, coarseModeProj_apply,
    fineComplementProj_apply, Matrix.toLpLin_apply]
  rw [Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply]
  ring

/-- Extracting the coarse mode from `hierarchicalMerge W_c W_f P p` recovers `p.1` identically. -/
theorem coarseModeProj_hierarchicalMerge {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    (p : EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f) :
    coarseModeProj P (hierarchicalMerge W_c W_f P p) = p.1 := by
  ext i
  rw [coarseModeProj_apply, hierarchicalMerge_apply, Matrix.toLpLin_apply]
  exact congrFun
    (prolongation_transpose_mulVec_conditionedSourceTerm hWc hcompat p.1.ofLp p.2.ofLp) i

/-- Splitting a merged pair `(ζ_c, ζ_f)` yields `(ζ_c, fineComplementProj W_c W_f P ζ_f)`. -/
theorem hierarchicalSplit_hierarchicalMerge {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    (p : EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f) :
    hierarchicalSplit W_c W_f P (hierarchicalMerge W_c W_f P p) =
      (p.1, fineComplementProj W_c W_f P p.2) := by
  refine Prod.ext (coarseModeProj_hierarchicalMerge hWc hcompat p) ?_
  rw [hierarchicalSplit_apply]
  dsimp only
  rw [hierarchicalMerge_eq_add, map_add, fineComplementProj_comp_self hWc hcompat p.2]
  have hzero : fineComplementProj W_c W_f P (coarseSourceLift W_c W_f P p.1) = 0 := by
    have hPR : Pᵀ * (mgRestriction W_c W_f P)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, mgRestriction_mul_prolongation hWc hcompat, Matrix.transpose_one]
    have hmat : (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) * (mgRestriction W_c W_f P)ᵀ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hPR, Matrix.mul_one, sub_self]
    ext i
    rw [fineComplementProj_apply, coarseSourceLift_apply, Matrix.toLpLin_apply,
      Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmat, Matrix.zero_mulVec]
    rfl
  rw [hzero, zero_add]

/-- Gaussian prior on the coarse-annihilated fine-complement subspace, defined as the pushforward
of $\mathcal{N}(0, W_L)$ along `fineComplementProj W_c W_f P`. -/
def fineComplementPrior (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) : Measure (EuclideanSpace ℝ κ_f) :=
  (multivariateGaussian 0 W_f).map (fineComplementProj W_c W_f P)

/-- Definitional expansion of `fineComplementPrior`. -/
theorem fineComplementPrior_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) :
    fineComplementPrior W_c W_f P =
      (multivariateGaussian 0 W_f).map (fineComplementProj W_c W_f P) := by rfl

/-- Explicit multivariate Gaussian representation of `fineComplementPrior`:
$\mathcal{N}\bigl(0, (I - \Pi^T P^T)\,W_L\,(I - \Pi^T P^T)^T\bigr)$. -/
theorem fineComplementPrior_eq_multivariateGaussian {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} (hWf : W_f.PosSemidef) (P : Matrix κ_f κ_c ℝ) :
    fineComplementPrior W_c W_f P =
      multivariateGaussian 0
        ((1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ) * W_f *
          (1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ)ᵀ) := by
  let B : Matrix κ_f κ_f ℝ := 1 - (mgRestriction W_c W_f P)ᵀ * Pᵀ
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (m := (0 : EuclideanSpace ℝ κ_f)) hWf B 0
  simp only [add_zero, map_zero] at hmap
  have hfun : (⇑(fineComplementProj W_c W_f P) : EuclideanSpace ℝ κ_f → EuclideanSpace ℝ κ_f) =
      fun x ↦ B.toEuclideanLin x := funext fun x ↦ fineComplementProj_apply W_c W_f P x
  rw [fineComplementPrior_def, hfun]
  exact hmap

/-- `fineComplementPrior` is a centered Gaussian measure whenever `W_f.PosSemidef`. -/
theorem isGaussian_fineComplementPrior {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    (hWf : W_f.PosSemidef) (P : Matrix κ_f κ_c ℝ) :
    IsGaussian (fineComplementPrior W_c W_f P) := by
  rw [fineComplementPrior_eq_multivariateGaussian hWf P]
  infer_instance

/-- Zero mean of `fineComplementPrior` whenever `W_f.PosSemidef`. -/
theorem integral_id_fineComplementPrior {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    (hWf : W_f.PosSemidef) (P : Matrix κ_f κ_c ℝ) :
    ∫ z, z ∂(fineComplementPrior W_c W_f P) = 0 := by
  rw [fineComplementPrior_eq_multivariateGaussian hWf P]
  exact integral_id_multivariateGaussian

/-- `fineComplementPrior` is a probability measure. -/
theorem isProbabilityMeasure_fineComplementPrior (W_c : Matrix κ_c κ_c ℝ)
    (W_f : Matrix κ_f κ_f ℝ) (P : Matrix κ_f κ_c ℝ) :
    IsProbabilityMeasure (fineComplementPrior W_c W_f P) := by
  rw [fineComplementPrior_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (fineComplementProj W_c W_f P).continuous.measurable.aemeasurable).mpr inferInstance

/-- Hierarchical Gaussian product factorization: under nested mass compatibility,
`hierarchicalSplit` pushes $\mathcal{N}(0, W_L)$ forward to the independent product
$\mathcal{N}(0, W_\ell) \otimes \mathrm{fineComplementPrior}(W_\ell, W_L, P)$. -/
theorem map_hierarchicalSplit_multivariateGaussian {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ}
    (hWc : W_c.PosDef) (hWf : W_f.PosDef) (hcompat : Pᵀ * W_f * P = W_c) :
    (multivariateGaussian 0 W_f).map (hierarchicalSplit W_c W_f P) =
      (multivariateGaussian 0 W_c).prod (fineComplementPrior W_c W_f P) := by
  let μ_c := multivariateGaussian 0 W_c
  let μ_f := multivariateGaussian 0 W_f
  have hζc : HasLaw Prod.fst μ_c (μ_c.prod μ_f) :=
    ⟨measurable_fst.aemeasurable, Measure.map_fst_prod.trans (by simp [μ_f])⟩
  have hζf : HasLaw Prod.snd μ_f (μ_c.prod μ_f) :=
    ⟨measurable_snd.aemeasurable, Measure.map_snd_prod.trans (by simp [μ_c])⟩
  have hindep : IndepFun (Prod.fst : EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f → _)
      Prod.snd (μ_c.prod μ_f) :=
    indepFun_prod measurable_id measurable_id
  have hmerge_law : (μ_c.prod μ_f).map (hierarchicalMerge W_c W_f P) = μ_f := by
    have hlaw := hasLaw_conditionedSourceTerm hWc hWf hcompat hζc hζf hindep
    exact hlaw.map_eq
  calc
    μ_f.map (hierarchicalSplit W_c W_f P)
      = ((μ_c.prod μ_f).map (hierarchicalMerge W_c W_f P)).map (hierarchicalSplit W_c W_f P) := by
          rw [hmerge_law]
    _ = (μ_c.prod μ_f).map (Prod.map id (fineComplementProj W_c W_f P)) := by
          rw [Measure.map_map (measurable_hierarchicalSplit W_c W_f P)
            (measurable_hierarchicalMerge W_c W_f P)]
          congr 1
          funext p
          exact hierarchicalSplit_hierarchicalMerge hWc hcompat p
    _ = μ_c.prod (fineComplementPrior W_c W_f P) := by
          rw [← Measure.map_prod_map μ_c μ_f measurable_id
            (fineComplementProj W_c W_f P).continuous.measurable, Measure.map_id,
            fineComplementPrior_def]

/-- Pushing the factored product prior $\mathcal{N}(0, W_\ell) \otimes \mathrm{fineComplementPrior}$
back along `hierarchicalMerge` recovers $\mathcal{N}(0, W_L)$. -/
theorem map_hierarchicalMerge_prod_prior {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ}
    (hWc : W_c.PosDef) (hWf : W_f.PosDef) (hcompat : Pᵀ * W_f * P = W_c) :
    ((multivariateGaussian 0 W_c).prod (fineComplementPrior W_c W_f P)).map
        (hierarchicalMerge W_c W_f P) =
      multivariateGaussian 0 W_f := by
  rw [← map_hierarchicalSplit_multivariateGaussian hWc hWf hcompat,
    Measure.map_map (measurable_hierarchicalMerge W_c W_f P)
      (measurable_hierarchicalSplit W_c W_f P)]
  have hcomp : hierarchicalMerge W_c W_f P ∘ hierarchicalSplit W_c W_f P = id :=
    funext (hierarchicalMerge_hierarchicalSplit hWc hcompat)
  rw [hcomp, Measure.map_id]

/-- Almost-everywhere right-inverse identity on the factored product prior:
`hierarchicalSplit (hierarchicalMerge p) = p` almost everywhere. -/
theorem ae_hierarchicalSplit_hierarchicalMerge {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ}
    (hWc : W_c.PosDef) (hWf : W_f.PosDef) (hcompat : Pᵀ * W_f * P = W_c) :
    ∀ᵐ p ∂((multivariateGaussian 0 W_c).prod (fineComplementPrior W_c W_f P)),
      hierarchicalSplit W_c W_f P (hierarchicalMerge W_c W_f P p) = p := by
  have hmeas_set : MeasurableSet
      {p : EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f |
        hierarchicalSplit W_c W_f P (hierarchicalMerge W_c W_f P p) = p} :=
    measurableSet_eq_fun
      ((measurable_hierarchicalSplit W_c W_f P).comp (measurable_hierarchicalMerge W_c W_f P))
      measurable_id
  rw [← map_hierarchicalSplit_multivariateGaussian hWc hWf hcompat,
    ae_map_iff (measurable_hierarchicalSplit W_c W_f P).aemeasurable hmeas_set]
  exact ae_of_all _ fun ζ_L ↦ by
    simp only [hierarchicalMerge_hierarchicalSplit hWc hcompat]

end HierarchicalMaps

/-! ### 2. MLDA Proposal and Transition Kernels, Kernel Powers, and Detailed Balance -/

section MLDADetailedBalance

section KernelDefinitions

variable {κ_c κ_f : Type*} [Fintype κ_c] [DecidableEq κ_c] [Fintype κ_f] [DecidableEq κ_f]

/-- Fine-level Multilevel Delayed Acceptance (MLDA) proposal kernel: decomposes $\zeta_L^C$ into
its coarse mode $\zeta_\ell^C = P^T \zeta_L^C$ and fine complement, advances the coarse mode via
$K_{\mathrm{coarse}}$ and the fine complement via centered pCN with step size $\beta$, and merges
the result via `hierarchicalMerge`. -/
def mldaProposalKernel (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    (β : ℝ) :
    Kernel (EuclideanSpace ℝ κ_f) (EuclideanSpace ℝ κ_f) :=
  Kernel.map
    (Kernel.comap
      (jointProductProposal K_coarse (pcnProposalKernel (fineComplementPrior W_c W_f P) β 0))
      (hierarchicalSplit W_c W_f P)
      (measurable_hierarchicalSplit W_c W_f P))
    (hierarchicalMerge W_c W_f P)

/-- Definitional expansion of `mldaProposalKernel`. -/
theorem mldaProposalKernel_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    (β : ℝ) :
    mldaProposalKernel W_c W_f P K_coarse β =
      Kernel.map
        (Kernel.comap
          (jointProductProposal K_coarse (pcnProposalKernel (fineComplementPrior W_c W_f P) β 0))
          (hierarchicalSplit W_c W_f P)
          (measurable_hierarchicalSplit W_c W_f P))
        (hierarchicalMerge W_c W_f P) := by rfl

/-- Evaluation of `mldaProposalKernel` at a state $\zeta_L^C$. -/
@[simp, grind =]
theorem mldaProposalKernel_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    [IsSFiniteKernel K_coarse] (β : ℝ) (ζ_C : EuclideanSpace ℝ κ_f) :
    mldaProposalKernel W_c W_f P K_coarse β ζ_C =
      ((K_coarse (coarseModeProj P ζ_C)).prod
        (pcnProposalKernel (fineComplementPrior W_c W_f P) β 0
          (fineComplementProj W_c W_f P ζ_C))).map
        (hierarchicalMerge W_c W_f P) := by
  rw [mldaProposalKernel_def, Kernel.map_apply _ (measurable_hierarchicalMerge W_c W_f P),
    Kernel.comap_apply, jointProductProposal_apply, hierarchicalSplit_apply]

/-- `mldaProposalKernel` is a Markov kernel whenever `K_coarse` is Markov. -/
theorem isMarkovKernel_mldaProposalKernel (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    [IsMarkovKernel K_coarse] (β : ℝ) :
    IsMarkovKernel (mldaProposalKernel W_c W_f P K_coarse β) := by
  have : IsProbabilityMeasure (fineComplementPrior W_c W_f P) :=
    isProbabilityMeasure_fineComplementPrior W_c W_f P
  rw [mldaProposalKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_hierarchicalMerge W_c W_f P)

/-- Explicit hierarchical sampling formula: under nested mass compatibility, drawing
$\zeta_\ell^\star \sim K_{\mathrm{coarse}}(P^T \zeta_L^C)$ and independent
$\xi_f \sim \mathcal{N}(0, W_L)$, then forming
$\Pi^T \zeta_\ell^\star + (I - \Pi^T P^T)(\sqrt{1 - \beta^2}\,\zeta_L^C + \beta \xi_f)$
via `conditionedSourceTerm`, has exact law `mldaProposalKernel W_c W_f P K_coarse β ζ_C`. -/
theorem map_conditionedSourceTerm_pcn_eq_mldaProposalKernel {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ}
    (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    [IsSFiniteKernel K_coarse] (β : ℝ) (ζ_C : EuclideanSpace ℝ κ_f) :
    ((K_coarse (coarseModeProj P ζ_C)).prod (multivariateGaussian 0 W_f)).map
        (fun q : EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f ↦
          WithLp.toLp 2 (conditionedSourceTerm W_c W_f P q.1.ofLp
            (pcnProposalMap β 0 ζ_C q.2).ofLp)) =
      mldaProposalKernel W_c W_f P K_coarse β ζ_C := by
  have hpcn_meas : ∀ x : EuclideanSpace ℝ κ_f, Measurable (pcnProposalMap β 0 x) := fun x ↦ by
    have hfun : pcnProposalMap β 0 x = fun ξ ↦ Real.sqrt (1 - β ^ 2) • x + β • ξ :=
      funext (pcnProposalMap_zero_mean β x)
    rw [hfun]
    exact measurable_const.add (measurable_id.const_smul β)
  have hpcn_comm : ∀ z : EuclideanSpace ℝ κ_f,
      pcnProposalMap β 0 (fineComplementProj W_c W_f P ζ_C) (fineComplementProj W_c W_f P z) =
        fineComplementProj W_c W_f P (pcnProposalMap β 0 ζ_C z) := fun z ↦ by
    rw [pcnProposalMap_zero_mean, pcnProposalMap_zero_mean, map_add, map_smul, map_smul]
  have hpcn_law :
      pcnProposalKernel (fineComplementPrior W_c W_f P) β 0 (fineComplementProj W_c W_f P ζ_C) =
        (multivariateGaussian 0 W_f).map
          (fun z ↦ fineComplementProj W_c W_f P (pcnProposalMap β 0 ζ_C z)) := by
    have : IsProbabilityMeasure (fineComplementPrior W_c W_f P) :=
      isProbabilityMeasure_fineComplementPrior W_c W_f P
    rw [pcnProposalKernel_apply, fineComplementPrior_def,
      Measure.map_map (hpcn_meas _) (fineComplementProj W_c W_f P).continuous.measurable]
    congr 1
    funext z
    exact hpcn_comm z
  rw [mldaProposalKernel_apply, hpcn_law]
  have hg_meas : Measurable (fun z : EuclideanSpace ℝ κ_f ↦
      fineComplementProj W_c W_f P (pcnProposalMap β 0 ζ_C z)) :=
    (fineComplementProj W_c W_f P).continuous.measurable.comp (hpcn_meas ζ_C)
  have hprod :
      (K_coarse (coarseModeProj P ζ_C)).prod
          ((multivariateGaussian 0 W_f).map
            (fun z ↦ fineComplementProj W_c W_f P (pcnProposalMap β 0 ζ_C z))) =
        ((K_coarse (coarseModeProj P ζ_C)).prod (multivariateGaussian 0 W_f)).map
          (Prod.map id (fun z ↦ fineComplementProj W_c W_f P (pcnProposalMap β 0 ζ_C z))) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg_meas, Measure.map_id]
  rw [hprod, Measure.map_map (measurable_hierarchicalMerge W_c W_f P)
    (measurable_id.prodMap hg_meas)]
  have hfun_eq :
      (fun q : EuclideanSpace ℝ κ_c × EuclideanSpace ℝ κ_f ↦
        WithLp.toLp 2 (conditionedSourceTerm W_c W_f P q.1.ofLp
          (pcnProposalMap β 0 ζ_C q.2).ofLp)) =
        hierarchicalMerge W_c W_f P ∘
          Prod.map id (fun z ↦ fineComplementProj W_c W_f P (pcnProposalMap β 0 ζ_C z)) := by
    funext q
    change hierarchicalMerge W_c W_f P (q.1, pcnProposalMap β 0 ζ_C q.2) =
      hierarchicalMerge W_c W_f P
        (q.1, fineComplementProj W_c W_f P (pcnProposalMap β 0 ζ_C q.2))
    rw [hierarchicalMerge_eq_add, hierarchicalMerge_eq_add,
      fineComplementProj_comp_self hWc hcompat]
  rw [hfun_eq]

/-- Multilevel acceptance ratio evaluation: when the candidate state is generated as
$\zeta_L^P = \mathrm{hierarchicalMerge}(\zeta_\ell^\star, z_\perp)$ from coarse draw
$\zeta_\ell^\star$ and current coarse mode $\zeta_\ell^C = P^T \zeta_L^C$, the delayed-acceptance
probability for $\widehat{L}(\zeta_L) = L_\ell(P^T \zeta_L)$ and $L_L$ coincides identically with
$\alpha_{\mathrm{ML}} = \min\bigl(1, \frac{L_L(\zeta_L^P)\,L_\ell(\zeta_\ell^C)}
{L_L(\zeta_L^C)\,L_\ell(\zeta_\ell^\star)}\bigr)$. -/
theorem delayedAcceptanceProb_mlda_apply {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    (L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞) (L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞)
    (ζ_C : EuclideanSpace ℝ κ_f) (ζ_c_star : EuclideanSpace ℝ κ_c)
    (z_perp : EuclideanSpace ℝ κ_f) :
    delayedAcceptanceProb (fun ζ ↦ L_c (coarseModeProj P ζ)) L_f
        ζ_C (hierarchicalMerge W_c W_f P (ζ_c_star, z_perp)) =
      if L_f ζ_C * L_c ζ_c_star = 0 then 1
      else min 1
        ((L_f (hierarchicalMerge W_c W_f P (ζ_c_star, z_perp)) * L_c (coarseModeProj P ζ_C)) /
          (L_f ζ_C * L_c ζ_c_star)) := by
  rw [delayedAcceptanceProb_def, coarseModeProj_hierarchicalMerge hWc hcompat]

/-- Multilevel delayed-acceptance (MLDA) transition kernel: delayed acceptance with fine
likelihood $L_L$ and lifted coarse likelihood $\zeta_L \mapsto L_\ell(P^T \zeta_L)$ applied to
`mldaProposalKernel W_c W_f P K_coarse β`. -/
def mldaKernel (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ) (P : Matrix κ_f κ_c ℝ)
    (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)) (β : ℝ)
    (L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞) (L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞) :
    Kernel (EuclideanSpace ℝ κ_f) (EuclideanSpace ℝ κ_f) :=
  delayedAcceptanceKernel (mldaProposalKernel W_c W_f P K_coarse β)
    (fun ζ ↦ L_c (coarseModeProj P ζ)) L_f

/-- Definitional expansion of `mldaKernel`. -/
theorem mldaKernel_def (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ) (P : Matrix κ_f κ_c ℝ)
    (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)) (β : ℝ)
    (L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞) (L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞) :
    mldaKernel W_c W_f P K_coarse β L_c L_f =
      delayedAcceptanceKernel (mldaProposalKernel W_c W_f P K_coarse β)
        (fun ζ ↦ L_c (coarseModeProj P ζ)) L_f := by rfl

/-- Evaluation of `mldaKernel` at a state $\zeta_L^C$. -/
@[simp, grind =]
theorem mldaKernel_apply (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ) (P : Matrix κ_f κ_c ℝ)
    (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)) (β : ℝ)
    (L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞) (L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞)
    (ζ_C : EuclideanSpace ℝ κ_f) :
    mldaKernel W_c W_f P K_coarse β L_c L_f ζ_C =
      delayedAcceptanceKernel (mldaProposalKernel W_c W_f P K_coarse β)
        (fun ζ ↦ L_c (coarseModeProj P ζ)) L_f ζ_C := by rfl

/-- `mldaKernel` is a Markov kernel whenever `K_coarse` is Markov and $L_\ell, L_L$ are
measurable. -/
theorem isMarkovKernel_mldaKernel (W_c : Matrix κ_c κ_c ℝ) (W_f : Matrix κ_f κ_f ℝ)
    (P : Matrix κ_f κ_c ℝ) (K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c))
    [IsMarkovKernel K_coarse] (β : ℝ)
    {L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞} {L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞}
    (hLc : Measurable L_c) (hLf : Measurable L_f) :
    IsMarkovKernel (mldaKernel W_c W_f P K_coarse β L_c L_f) := by
  have : IsMarkovKernel (mldaProposalKernel W_c W_f P K_coarse β) :=
    isMarkovKernel_mldaProposalKernel W_c W_f P K_coarse β
  rw [mldaKernel_def]
  exact isMarkovKernel_delayedAcceptanceKernel (mldaProposalKernel W_c W_f P K_coarse β)
    (hLc.comp (coarseModeProj P).continuous.measurable) hLf

/-- Detailed balance of the MLDA proposal kernel `mldaProposalKernel` with respect to the
coarse-tilted fine prior $\mathcal{N}(0, W_L).\mathrm{withDensity}(\zeta \mapsto L_\ell(P^T \zeta))$
whenever $K_{\mathrm{coarse}}$ is reversible with respect to
$\mathcal{N}(0, W_\ell).\mathrm{withDensity}(L_\ell)$ and $|\beta| \le 1$. -/
theorem isReversible_mldaProposalKernel {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hWf : W_f.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) {β : ℝ} (hβ : |β| ≤ 1)
    {L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞} (hLc : Measurable L_c)
    (hLc_top : ∀ ζ_c, L_c ζ_c ≠ ⊤)
    {K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)} [IsMarkovKernel K_coarse]
    (hKc_rev : K_coarse.IsReversible ((multivariateGaussian 0 W_c).withDensity L_c)) :
    (mldaProposalKernel W_c W_f P K_coarse β).IsReversible
      ((multivariateGaussian 0 W_f).withDensity (fun ζ ↦ L_c (coarseModeProj P ζ))) := by
  have _ : IsGaussian (fineComplementPrior W_c W_f P) :=
    isGaussian_fineComplementPrior hWf.posSemidef P
  have _ : IsProbabilityMeasure (fineComplementPrior W_c W_f P) :=
    isProbabilityMeasure_fineComplementPrior W_c W_f P
  have _ : SigmaFinite ((multivariateGaussian 0 W_c).withDensity L_c) :=
    SigmaFinite.withDensity_of_ne_top' hLc_top
  let μ_c_tilt := (multivariateGaussian 0 W_c).withDensity L_c
  let μ_perp := fineComplementPrior W_c W_f P
  let μ_prod := μ_c_tilt.prod μ_perp
  let K_perp := pcnProposalKernel μ_perp β 0
  let K_prod := jointProductProposal K_coarse K_perp
  have hKperp_rev : K_perp.IsReversible μ_perp :=
    isReversible_pcnProposalKernel_zero (integral_id_fineComplementPrior hWf.posSemidef P) hβ
  have hKprod_rev : K_prod.IsReversible μ_prod :=
    isReversible_jointProductProposal hKc_rev hKperp_rev
  have hμ_prod_eq : μ_prod =
      ((multivariateGaussian 0 W_c).prod μ_perp).withDensity (fun p ↦ L_c p.1) := by
    dsimp [μ_prod, μ_c_tilt]
    exact prod_withDensity_left hLc
  have hmap_tilt : μ_prod.map (hierarchicalMerge W_c W_f P) =
      (multivariateGaussian 0 W_f).withDensity (fun ζ ↦ L_c (coarseModeProj P ζ)) := by
    have hmerge := measurable_hierarchicalMerge W_c W_f P
    have hLc_lift : Measurable (fun ζ : EuclideanSpace ℝ κ_f ↦ L_c (coarseModeProj P ζ)) :=
      hLc.comp (coarseModeProj P).continuous.measurable
    ext s hs
    rw [Measure.map_apply hmerge hs, hμ_prod_eq, withDensity_apply _ (hmerge hs),
      withDensity_apply _ hs, ← map_hierarchicalMerge_prod_prior hWc hWf hcompat,
      setLIntegral_map hs hLc_lift hmerge]
    refine setLIntegral_congr_fun (hmerge hs) fun p _ ↦ ?_
    rw [coarseModeProj_hierarchicalMerge hWc hcompat]
  have hae_rt : ∀ᵐ p ∂μ_prod,
      hierarchicalSplit W_c W_f P (hierarchicalMerge W_c W_f P p) = p := by
    rw [hμ_prod_eq]
    exact ae_withDensity_iff (hLc.comp measurable_fst) |>.mpr <|
      (ae_hierarchicalSplit_hierarchicalMerge hWc hWf hcompat).mono fun p hp _ ↦ hp
  intro A B hA hB
  rw [← hmap_tilt]
  have hmerge := measurable_hierarchicalMerge W_c W_f P
  have hmeas_eval : ∀ S : Set (EuclideanSpace ℝ κ_f), MeasurableSet S →
      Measurable (fun y ↦ mldaProposalKernel W_c W_f P K_coarse β y S) := fun S hS ↦
    Kernel.measurable_coe _ hS
  have heval : ∀ (S T : Set (EuclideanSpace ℝ κ_f)), MeasurableSet S → MeasurableSet T →
      (∫⁻ y in S, mldaProposalKernel W_c W_f P K_coarse β y T
          ∂(μ_prod.map (hierarchicalMerge W_c W_f P))) =
        ∫⁻ p in hierarchicalMerge W_c W_f P ⁻¹' S,
          K_prod p (hierarchicalMerge W_c W_f P ⁻¹' T) ∂μ_prod := fun S T hS hT ↦ by
    rw [setLIntegral_map hS (hmeas_eval T hT) hmerge]
    refine setLIntegral_congr_fun_ae (hmerge hS) ?_
    filter_upwards [hae_rt] with p hp _
    rw [mldaProposalKernel_def, Kernel.map_apply' _ hmerge _ hT, Kernel.comap_apply, hp]
  rw [heval A B hA hB, heval B A hB hA]
  exact hKprod_rev (hmerge hA) (hmerge hB)

end KernelDefinitions

section KernelPowersAndLemma1

/-- Reversibility of finite kernel powers `K ^ n`: if a finite kernel `K` is reversible with
respect to a $\sigma$-finite measure $\mu$, then every $n$-step subsampled kernel `K ^ n` is also
reversible with respect to $\mu$. -/
theorem isReversible_pow_kernel {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [SigmaFinite μ]
    {K : Kernel Θ Θ} [IsFiniteKernel K] (hrev : K.IsReversible μ) (n : ℕ) :
    (K ^ n : Kernel Θ Θ).IsReversible μ := by
  have hcomp_rev : ∀ {κ η : Kernel Θ Θ} [IsFiniteKernel κ] [IsFiniteKernel η],
      κ.IsReversible μ → η.IsReversible μ → κ ∘ₖ η = η ∘ₖ κ →
      (κ ∘ₖ η).IsReversible μ := by
    intro κ η _ _ hκ hη hcomm A B hA hB
    have hstep : ∀ {P Q : Kernel Θ Θ} [IsFiniteKernel P] [IsFiniteKernel Q],
        P.IsReversible μ → Q.IsReversible μ →
        ∀ {S T : Set Θ}, MeasurableSet S → MeasurableSet T →
        (∫⁻ x in S, (P ∘ₖ Q) x T ∂μ) = ∫⁻ z in T, (Q ∘ₖ P) z S ∂μ := by
      intro P Q _ _ hP hQ S T hS hT
      have h1 : (∫⁻ x in S, (P ∘ₖ Q) x T ∂μ) =
          ∫⁻ p in S ×ˢ Set.univ, P p.2 T ∂(μ ⊗ₘ Q) := by
        rw [Measure.setLIntegral_compProd (f := fun p : Θ × Θ ↦ P p.2 T)
          ((Kernel.measurable_coe P hT).comp measurable_snd) hS MeasurableSet.univ]
        refine lintegral_congr fun x ↦ ?_
        rw [Measure.restrict_univ, Kernel.comp_apply' P Q x hT]
      have hswapQ : (μ ⊗ₘ Q).map Prod.swap = μ ⊗ₘ Q :=
        (isReversible_iff_map_swap_compProd (κ := Q) (μ := μ)).mp hQ
      have h2 : (∫⁻ p in S ×ˢ Set.univ, P p.2 T ∂(μ ⊗ₘ Q)) =
          ∫⁻ y, Q y S * P y T ∂μ := by
        have hswap_int :
            (∫⁻ p in S ×ˢ Set.univ, P p.2 T ∂((μ ⊗ₘ Q).map Prod.swap)) =
              ∫⁻ p in Set.univ ×ˢ S, P p.1 T ∂(μ ⊗ₘ Q) := by
          rw [setLIntegral_map (f := fun p : Θ × Θ ↦ P p.2 T) (hS.prod MeasurableSet.univ)
              ((Kernel.measurable_coe P hT).comp measurable_snd) measurable_swap,
            Set.preimage_swap_prod]
          rfl
        rw [hswapQ] at hswap_int
        rw [hswap_int, Measure.setLIntegral_compProd (f := fun p : Θ × Θ ↦ P p.1 T)
          ((Kernel.measurable_coe P hT).comp measurable_fst) MeasurableSet.univ hS,
          Measure.restrict_univ]
        refine lintegral_congr fun y ↦ ?_
        have hconst_int : (∫⁻ _ in S, P y T ∂(Q y)) = P y T * Q y S := by
          rw [setLIntegral_const]
        rw [hconst_int, mul_comm]
      have h3 : (∫⁻ y, Q y S * P y T ∂μ) =
          ∫⁻ p in Set.univ ×ˢ T, Q p.1 S ∂(μ ⊗ₘ P) := by
        rw [Measure.setLIntegral_compProd (f := fun p : Θ × Θ ↦ Q p.1 S)
          ((Kernel.measurable_coe Q hS).comp measurable_fst) MeasurableSet.univ hT,
          Measure.restrict_univ]
        refine lintegral_congr fun y ↦ ?_
        have hconst_int : (∫⁻ _ in T, Q y S ∂(P y)) = Q y S * P y T := by
          rw [setLIntegral_const]
        exact hconst_int.symm
      have hswapP : (μ ⊗ₘ P).map Prod.swap = μ ⊗ₘ P :=
        (isReversible_iff_map_swap_compProd (κ := P) (μ := μ)).mp hP
      have h4 : (∫⁻ p in Set.univ ×ˢ T, Q p.1 S ∂(μ ⊗ₘ P)) =
          ∫⁻ z in T, (Q ∘ₖ P) z S ∂μ := by
        have hswap_int :
            (∫⁻ p in Set.univ ×ˢ T, Q p.1 S ∂((μ ⊗ₘ P).map Prod.swap)) =
              ∫⁻ p in T ×ˢ Set.univ, Q p.2 S ∂(μ ⊗ₘ P) := by
          rw [setLIntegral_map (f := fun p : Θ × Θ ↦ Q p.1 S) (MeasurableSet.univ.prod hT)
              ((Kernel.measurable_coe Q hS).comp measurable_fst) measurable_swap,
            Set.preimage_swap_prod]
          rfl
        rw [hswapP] at hswap_int
        rw [hswap_int, Measure.setLIntegral_compProd (f := fun p : Θ × Θ ↦ Q p.2 S)
          ((Kernel.measurable_coe Q hS).comp measurable_snd) hT MeasurableSet.univ]
        refine lintegral_congr fun z ↦ ?_
        rw [Measure.restrict_univ, Kernel.comp_apply' Q P z hS]
      rw [h1, h2, h3, h4]
    rw [hstep hκ hη hA hB, hcomm]
  induction n with
  | zero =>
    intro A B hA hB
    have h1 : (K ^ 0 : Kernel Θ Θ) = Kernel.id := rfl
    rw [h1]
    simp_rw [Kernel.id_apply, Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hA]
    rw [lintegral_indicator hB, lintegral_indicator hA, Measure.restrict_restrict hB,
      Measure.restrict_restrict hA, Set.inter_comm]
  | succ n ih =>
    have hpow : (K ^ (n + 1) : Kernel Θ Θ) = (K ^ n) ∘ₖ K := rfl
    have hcomm : (K ^ n : Kernel Θ Θ) ∘ₖ K = K ∘ₖ (K ^ n) := by
      change (K ^ n) * K = K * (K ^ n)
      exact Commute.pow_left rfl n
    rw [hpow]
    exact hcomp_rev ih hrev hcomm

variable {κ_c κ_f : Type*} [Fintype κ_c] [DecidableEq κ_c] [Fintype κ_f] [DecidableEq κ_f]

/-- General MLDA detailed balance: for any coarse Markov kernel $K_{\mathrm{coarse}}$ reversible
with respect to $\mathcal{N}(0, W_\ell).\mathrm{withDensity}(L_\ell)$, step size $|\beta| \le 1$,
nested mass compatibility $P^T W_L P = W_\ell$, measurable finite likelihoods $L_\ell, L_L$, and
support domination $L_\ell(P^T \zeta) = 0 \Rightarrow L_L(\zeta) = 0$ $\mathcal{N}(0, W_L)$-a.e.,
`mldaKernel` is reversible with respect to $\mathcal{N}(0, W_L).\mathrm{withDensity}(L_L)$. -/
theorem isReversible_mldaKernel {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hWf : W_f.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) {β : ℝ} (hβ : |β| ≤ 1)
    {L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞} {L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞}
    (hLc : Measurable L_c) (hLf : Measurable L_f)
    (hLc_top : ∀ ζ_c, L_c ζ_c ≠ ⊤) (hLf_top : ∀ ζ_f, L_f ζ_f ≠ ⊤)
    {K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)} [IsMarkovKernel K_coarse]
    (hKc_rev : K_coarse.IsReversible ((multivariateGaussian 0 W_c).withDensity L_c))
    (hdom : ∀ᵐ ζ ∂(multivariateGaussian 0 W_f), L_c (coarseModeProj P ζ) = 0 → L_f ζ = 0) :
    (mldaKernel W_c W_f P K_coarse β L_c L_f).IsReversible
      ((multivariateGaussian 0 W_f).withDensity L_f) := by
  have : IsMarkovKernel (mldaProposalKernel W_c W_f P K_coarse β) :=
    isMarkovKernel_mldaProposalKernel W_c W_f P K_coarse β
  have hprop_rev := isReversible_mldaProposalKernel hWc hWf hcompat hβ hLc hLc_top hKc_rev
  rw [mldaKernel_def]
  exact isReversible_delayedAcceptanceKernel (multivariateGaussian 0 W_f)
    (mldaProposalKernel W_c W_f P K_coarse β)
    (hLc.comp (coarseModeProj P).continuous.measurable) hLf
    (fun ζ ↦ hLc_top (coarseModeProj P ζ)) hLf_top hprop_rev hdom

/-- Stationarity of $\mathcal{N}(0, W_L).\mathrm{withDensity}(L_L)$ under `mldaKernel`. -/
theorem invariant_mldaKernel {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hWf : W_f.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) {β : ℝ} (hβ : |β| ≤ 1)
    {L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞} {L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞}
    (hLc : Measurable L_c) (hLf : Measurable L_f)
    (hLc_top : ∀ ζ_c, L_c ζ_c ≠ ⊤) (hLf_top : ∀ ζ_f, L_f ζ_f ≠ ⊤)
    {K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)} [IsMarkovKernel K_coarse]
    (hKc_rev : K_coarse.IsReversible ((multivariateGaussian 0 W_c).withDensity L_c))
    (hdom : ∀ᵐ ζ ∂(multivariateGaussian 0 W_f), L_c (coarseModeProj P ζ) = 0 → L_f ζ = 0) :
    (mldaKernel W_c W_f P K_coarse β L_c L_f).Invariant
      ((multivariateGaussian 0 W_f).withDensity L_f) := by
  have : IsMarkovKernel (mldaKernel W_c W_f P K_coarse β L_c L_f) :=
    isMarkovKernel_mldaKernel W_c W_f P K_coarse β hLc hLf
  exact (isReversible_mldaKernel hWc hWf hcompat hβ hLc hLf hLc_top hLf_top hKc_rev hdom).invariant

/-- Detailed balance of `mldaKernel` with respect to the normalized fine posterior
`normalizedDensityMeasure (multivariateGaussian 0 W_f) L_f`. -/
theorem isReversible_mldaKernel_normalizedDensityMeasure {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hWf : W_f.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) {β : ℝ} (hβ : |β| ≤ 1)
    {L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞} {L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞}
    (hLc : Measurable L_c) (hLf : Measurable L_f)
    (hLc_top : ∀ ζ_c, L_c ζ_c ≠ ⊤) (hLf_top : ∀ ζ_f, L_f ζ_f ≠ ⊤)
    {K_coarse : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)} [IsMarkovKernel K_coarse]
    (hKc_rev : K_coarse.IsReversible ((multivariateGaussian 0 W_c).withDensity L_c))
    (hdom : ∀ᵐ ζ ∂(multivariateGaussian 0 W_f), L_c (coarseModeProj P ζ) = 0 → L_f ζ = 0) :
    (mldaKernel W_c W_f P K_coarse β L_c L_f).IsReversible
      (normalizedDensityMeasure (multivariateGaussian 0 W_f) L_f) := by
  rw [normalizedDensityMeasure_def]
  exact isReversible_smul_measure
    (isReversible_mldaKernel hWc hWf hcompat hβ hLc hLf hLc_top hLf_top hKc_rev hdom) _

/-- Coupled MLDA detailed balance with filtered coarse sampling (unnormalized): two-level
MLDA using `filteredMHKernel Q_c L_hat_c L_c` (or its $T$-step subsampled power
`(filteredMHKernel Q_c L_hat_c L_c) ^ T`) on the coarse level simulates a Markov chain in detailed
balance with $\pi_L(\cdot) = \mathcal{N}(0, W_L).\mathrm{withDensity}(L_L)$. -/
theorem isReversible_mldaKernel_filteredMH {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hWf : W_f.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) {β : ℝ} (hβ : |β| ≤ 1)
    {Q_c : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)} [IsMarkovKernel Q_c]
    (hQc_rev : Q_c.IsReversible (multivariateGaussian 0 W_c))
    {L_hat_c L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞} {L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞}
    (hLhatc : Measurable L_hat_c) (hLc : Measurable L_c) (hLf : Measurable L_f)
    (hLhatc_top : ∀ ζ_c, L_hat_c ζ_c ≠ ⊤) (hLc_top : ∀ ζ_c, L_c ζ_c ≠ ⊤)
    (hLf_top : ∀ ζ_f, L_f ζ_f ≠ ⊤)
    (hdom_c : ∀ᵐ ζ_c ∂(multivariateGaussian 0 W_c), L_hat_c ζ_c = 0 → L_c ζ_c = 0)
    (hdom_f : ∀ᵐ ζ ∂(multivariateGaussian 0 W_f), L_c (coarseModeProj P ζ) = 0 → L_f ζ = 0)
    (T : ℕ) :
    (mldaKernel W_c W_f P ((filteredMHKernel Q_c L_hat_c L_c) ^ T) β L_c L_f).IsReversible
      ((multivariateGaussian 0 W_f).withDensity L_f) := by
  have _ : IsMarkovKernel (filteredMHKernel Q_c L_hat_c L_c) :=
    isMarkovKernel_filteredMHKernel Q_c hLhatc hLc
  have _ : SigmaFinite ((multivariateGaussian 0 W_c).withDensity L_c) :=
    SigmaFinite.withDensity_of_ne_top' hLc_top
  have hKc_rev :
      ((filteredMHKernel Q_c L_hat_c L_c) ^ T : Kernel _ _).IsReversible
        ((multivariateGaussian 0 W_c).withDensity L_c) :=
    isReversible_pow_kernel
      (isReversible_filteredMHKernel hQc_rev hLhatc hLc hLhatc_top hLc_top hdom_c) T
  exact isReversible_mldaKernel hWc hWf hcompat hβ hLc hLf hLc_top hLf_top hKc_rev hdom_f

/-- Coupled MLDA stationarity with filtered coarse sampling (including $T$-step subsampling):
leaves $\mathcal{N}(0, W_L).\mathrm{withDensity}(L_L)$ invariant. -/
theorem invariant_mldaKernel_filteredMH {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ}
    {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hWf : W_f.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) {β : ℝ} (hβ : |β| ≤ 1)
    {Q_c : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)} [IsMarkovKernel Q_c]
    (hQc_rev : Q_c.IsReversible (multivariateGaussian 0 W_c))
    {L_hat_c L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞} {L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞}
    (hLhatc : Measurable L_hat_c) (hLc : Measurable L_c) (hLf : Measurable L_f)
    (hLhatc_top : ∀ ζ_c, L_hat_c ζ_c ≠ ⊤) (hLc_top : ∀ ζ_c, L_c ζ_c ≠ ⊤)
    (hLf_top : ∀ ζ_f, L_f ζ_f ≠ ⊤)
    (hdom_c : ∀ᵐ ζ_c ∂(multivariateGaussian 0 W_c), L_hat_c ζ_c = 0 → L_c ζ_c = 0)
    (hdom_f : ∀ᵐ ζ ∂(multivariateGaussian 0 W_f), L_c (coarseModeProj P ζ) = 0 → L_f ζ = 0)
    (T : ℕ) :
    (mldaKernel W_c W_f P ((filteredMHKernel Q_c L_hat_c L_c) ^ T) β L_c L_f).Invariant
      ((multivariateGaussian 0 W_f).withDensity L_f) := by
  have _ : IsMarkovKernel (filteredMHKernel Q_c L_hat_c L_c) :=
    isMarkovKernel_filteredMHKernel Q_c hLhatc hLc
  have _ : IsMarkovKernel
      (mldaKernel W_c W_f P ((filteredMHKernel Q_c L_hat_c L_c) ^ T) β L_c L_f) :=
    isMarkovKernel_mldaKernel W_c W_f P ((filteredMHKernel Q_c L_hat_c L_c) ^ T) β hLc hLf
  exact (isReversible_mldaKernel_filteredMH hWc hWf hcompat hβ hQc_rev hLhatc hLc hLf
    hLhatc_top hLc_top hLf_top hdom_c hdom_f T).invariant

/-- Normalized fine posterior detailed balance for MLDA coupled with filtered coarse sampling:
reversible with respect to `normalizedDensityMeasure (multivariateGaussian 0 W_f) L_f`. -/
theorem isReversible_mldaKernel_filteredMH_normalizedDensityMeasure {W_c : Matrix κ_c κ_c ℝ}
    {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ} (hWc : W_c.PosDef) (hWf : W_f.PosDef)
    (hcompat : Pᵀ * W_f * P = W_c) {β : ℝ} (hβ : |β| ≤ 1)
    {Q_c : Kernel (EuclideanSpace ℝ κ_c) (EuclideanSpace ℝ κ_c)} [IsMarkovKernel Q_c]
    (hQc_rev : Q_c.IsReversible (multivariateGaussian 0 W_c))
    {L_hat_c L_c : EuclideanSpace ℝ κ_c → ℝ≥0∞} {L_f : EuclideanSpace ℝ κ_f → ℝ≥0∞}
    (hLhatc : Measurable L_hat_c) (hLc : Measurable L_c) (hLf : Measurable L_f)
    (hLhatc_top : ∀ ζ_c, L_hat_c ζ_c ≠ ⊤) (hLc_top : ∀ ζ_c, L_c ζ_c ≠ ⊤)
    (hLf_top : ∀ ζ_f, L_f ζ_f ≠ ⊤)
    (hdom_c : ∀ᵐ ζ_c ∂(multivariateGaussian 0 W_c), L_hat_c ζ_c = 0 → L_c ζ_c = 0)
    (hdom_f : ∀ᵐ ζ ∂(multivariateGaussian 0 W_f), L_c (coarseModeProj P ζ) = 0 → L_f ζ = 0)
    (T : ℕ) :
    (mldaKernel W_c W_f P ((filteredMHKernel Q_c L_hat_c L_c) ^ T) β L_c L_f).IsReversible
      (normalizedDensityMeasure (multivariateGaussian 0 W_f) L_f) := by
  rw [normalizedDensityMeasure_def]
  exact isReversible_smul_measure
    (isReversible_mldaKernel_filteredMH hWc hWf hcompat hβ hQc_rev hLhatc hLc hLf
      hLhatc_top hLc_top hLf_top hdom_c hdom_f T) _

/-- Gaussian-observation + pCN specialization of coupled MLDA detailed balance: for noise standard
deviation $\sigma_\eta > 0$, with centered pCN coarse proposals and `gaussianObsLikelihood` on both
levels, coupled filtered MLDA satisfies unconditional detailed balance with respect to the
normalized fine Gaussian-observation posterior. -/
theorem isReversible_mldaKernel_filteredPCN_gaussianObs {Y : Type*} [SeminormedAddCommGroup Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {W_c : Matrix κ_c κ_c ℝ} {W_f : Matrix κ_f κ_f ℝ} {P : Matrix κ_f κ_c ℝ}
    (hWc : W_c.PosDef) (hWf : W_f.PosDef) (hcompat : Pᵀ * W_f * P = W_c)
    {β_c β_f : ℝ} (hβc : |β_c| ≤ 1) (hβf : |β_f| ≤ 1)
    {F_hat_c F_c : EuclideanSpace ℝ κ_c → Y} {F_f : EuclideanSpace ℝ κ_f → Y}
    (hFhatc : Measurable F_hat_c) (hFc : Measurable F_c) (hFf : Measurable F_f)
    (y_obs : Y) {σ_η : ℝ} (hσ : 0 < σ_η) (T : ℕ) :
    (mldaKernel W_c W_f P
      ((filteredMHKernel (pcnProposalKernel (multivariateGaussian 0 W_c) β_c 0)
          (gaussianObsLikelihood F_hat_c y_obs σ_η)
          (gaussianObsLikelihood F_c y_obs σ_η)) ^ T)
      β_f (gaussianObsLikelihood F_c y_obs σ_η) (gaussianObsLikelihood F_f y_obs σ_η)).IsReversible
        (normalizedDensityMeasure (multivariateGaussian 0 W_f)
          (gaussianObsLikelihood F_f y_obs σ_η)) := by
  have hσ2 : 0 < 2 * σ_η ^ 2 := by positivity
  refine isReversible_mldaKernel_filteredMH_normalizedDensityMeasure hWc hWf hcompat hβf
    (isReversible_pcnProposalKernel_multivariateGaussian W_c hβc)
    (measurable_gaussianObsLikelihood hFhatc y_obs σ_η)
    (measurable_gaussianObsLikelihood hFc y_obs σ_η)
    (measurable_gaussianObsLikelihood hFf y_obs σ_η)
    (fun ζ ↦ gaussianObsLikelihood_ne_top F_hat_c y_obs σ_η ζ)
    (fun ζ ↦ gaussianObsLikelihood_ne_top F_c y_obs σ_η ζ)
    (fun ζ ↦ gaussianObsLikelihood_ne_top F_f y_obs σ_η ζ)
    (ae_of_all _ fun ζ h0 ↦ ?_)
    (ae_of_all _ fun ζ h0 ↦
      absurd h0 (gaussianObsLikelihood_pos F_c y_obs σ_η (coarseModeProj P ζ)).ne')
    T
  have hpos : 0 < ENNReal.ofReal (Real.exp (-((‖F_hat_c ζ - y_obs‖ ^ 2 * (2 * σ_η ^ 2)⁻¹) *
      (2 * σ_η ^ 2) / (2 * σ_η ^ 2)))) := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  rw [inv_mul_cancel_right₀ hσ2.ne', ← gaussianMisfitPotential_apply,
    ← gaussianObsLikelihood_apply] at hpos
  exact absurd h0 hpos.ne'

end KernelPowersAndLemma1

end MLDADetailedBalance

end Papers.arxiv_2405_11179

end

end

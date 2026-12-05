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

public import Papers.arxiv_2404_00864.FisherMoments
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Expected Scores and Closed-Form Fisher Information Matrix Blocks

Formalizes the zero-mean score identities and closed-form Fisher information blocks of Theorem
`thm:ExpecScoreHess` (`Convolt.tex` lines 1019–1063, App. B/C lines 2263–2496) under standard Lean
axioms. Expected negative Hessians, the Bartlett identity $\mathcal{I} = \mathcal{J}$, identified
congruence, and rank deficiency are proved in `FisherBartlett.lean`.

## Main declarations
* Zero score expectations: `integral_scoreMu_eq_zero`, `integral_scoreNu_eq_zero`,
  `integral_scoreXi_eq_zero`.
* Closed-form Fisher blocks: `integral_vecMulVec_scoreMu_eq`,
  `integral_vecMulVec_scoreMu_scoreXi_eq_zero`, `integral_scoreNu_smul_scoreMu_eq_zero`,
  `integral_vecMulVec_scoreNu_eq`, `integral_vecMulVec_vec_scoreXi_scoreNu_eq`,
  `integral_vecMulVec_vec_scoreXi_eq`, and `isSymm_fisherXiMatrix`.
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Matrix Kronecker BigOperators

namespace Papers.arxiv_2404_00864

section Helpers
private lemma int_lin {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {μ : Measure α} (L : E →ₗ[ℝ] F) {f : α → E} (hf : Integrable f μ) :
    Integrable (fun x => L (f x)) μ ∧ ∫ x, L (f x) ∂μ = L (∫ x, f x ∂μ) :=
  ⟨L.toContinuousLinearMap.integrable_comp hf, L.toContinuousLinearMap.integral_comp_comm hf⟩
private lemma neg_kronecker {a b c d : Type*} (A : Matrix a b ℝ) (B : Matrix c d ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; simp
end Helpers

/-! ### 1. Expected Scores Under `convTMeasure` -/

section FisherBlocks
open scoped Matrix.Norms.L2Operator
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
local notation "Σι" => (k : κ) × ι k
local notation "EucΞ" => EuclideanSpace ℝ ((k : κ) × ι k)
local notation "MatΞ" => Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ
local notation "MatΞ2" => Matrix (((k : κ) × ι k) × ((k : κ) × ι k))
  (((k : κ) × ι k) × ((k : κ) × ι k)) ℝ
local notation "baseM" => convTBaseMeasure ι
local notation "vecΞ" => Matrix.vecLinearEquiv ℝ ((k : κ) × ι k) ((k : κ) × ι k)

/-- Cluster-`k` projection $e_k^{\top} x$ of a base response vector. -/
abbrev clusterProj (k : κ) (x : EucΞ) := (eBlock (ι := ι) k)ᵀ.toEuclideanLin x
/-- Cluster-`k` $t$-weight $W_k(x) = (\nu_k + n_k) / (\nu_k + \|e_k^{\top} x\|^2)$. -/
abbrev clusterWeight (ν : κ → ℝ) (k : κ) (x : EucΞ) := convTWeight ι (ν k) (clusterProj ι k x)
private abbrev cl (k : κ) (x : EucΞ) := (eBlock (ι := ι) k)ᵀ.toEuclideanLin x
private abbrev tw (ν : κ → ℝ) (k : κ) (x : EucΞ) := convTWeight ι (ν k) (cl ι k x)
private lemma tw_neg (ν : κ → ℝ) (k : κ) (x : EucΞ) : tw ι ν k (-x) = tw ι ν k x := by
  simp only [tw, map_neg, convTWeight_def, norm_neg]
private lemma abs_tw_coord {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (w : Σι) (x : EucΞ) :
    |tw ι ν w.1 x * x w| ≤ (ν w.1 + Fintype.card (ι w.1)) / (2 * √(ν w.1)) := by
  simpa only [tw, cl, toEuclideanLin_transpose_eBlock, WithLp.ofLp_toLp] using
    convTWeight_mul_abs_coord_le ι (hν w.1) (cl ι w.1 x) w.2

private def baseScoreMuVec (ν : κ → ℝ) (x : EucΞ) : EucΞ :=
  ∑ k : κ, tw ι ν k x • (eBlock (ι := ι) k).toEuclideanLin (cl ι k x)
private lemma baseScoreMuVec_apply (ν : κ → ℝ) (x : EucΞ) (a : κ) (i : ι a) :
    baseScoreMuVec ι ν x ⟨a, i⟩ = tw ι ν a x * x ⟨a, i⟩ := by
  change (∑ k : κ, tw ι ν k x • (eBlock (ι := ι) k).toEuclideanLin (cl ι k x)).ofLp ⟨a, i⟩ = _
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single a]
  · change tw ι ν a x * (eBlock (ι := ι) a).toEuclideanLin (cl ι a x) ⟨a, i⟩ = _
    rw [toEuclideanLin_eBlock_apply]; simp [toEuclideanLin_transpose_eBlock]
  · intro k _ hka; change tw ι ν k x * (eBlock (ι := ι) k).toEuclideanLin (cl ι k x) ⟨a, i⟩ = 0
    rw [toEuclideanLin_eBlock_apply]; simp [hka.symm]
  · simp
private lemma baseScoreMuVec_neg (ν : κ → ℝ) (x : EucΞ) :
    baseScoreMuVec ι ν (-x) = -baseScoreMuVec ι ν x := by
  simp only [baseScoreMuVec, tw_neg, map_neg, smul_neg, Finset.sum_neg_distrib]
private lemma scoreMu_affineEquiv (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) (ν : κ → ℝ)
    (x : EucΞ) : scoreMu ι μ Ξ ν (convTAffineEquiv ι μ hΞ x) =
      Ξ⁻¹ᵀ.toEuclideanLin (baseScoreMuVec ι ν x) := by
  rw [scoreMu_def, baseScoreMuVec, map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only; rw [convTClusterResponse_affineEquiv, map_smul]; congr 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
private lemma norm_baseScoreMuVec_le {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (x : EucΞ) :
    ‖baseScoreMuVec ι ν x‖ ≤ ∑ k : κ, (ν k + Fintype.card (ι k)) / (2 * √(ν k)) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (convTWeight_pos ι (hν k) _).le]
  have he : ‖(eBlock (ι := ι) k).toEuclideanLin (cl ι k x)‖ = ‖cl ι k x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, toEuclideanLin_eBlock_apply,
      Fintype.sum_sigma]
    rw [Finset.sum_eq_single k (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h])
      (by simp)]; simp
  exact he ▸ convTWeight_mul_norm_le ι (hν k) _
private lemma scoreMu_int (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 0 < ν k) :
    Integrable (scoreMu ι μ Ξ ν) (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) ∧
      ∫ y, scoreMu ι μ Ξ ν y ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = 0 := by
  have := isProbabilityMeasure_convTBaseMeasure ι (fun k => WithTop.coe_pos.mpr (hν k))
  have hb : Integrable (baseScoreMuVec ι ν) (baseM fun k => (ν k : WithTop ℝ)) :=
    Integrable.of_bound (by unfold baseScoreMuVec; fun_prop : Measurable _).aestronglyMeasurable
      _ (Filter.Eventually.of_forall fun x => norm_baseScoreMuVec_le ι hν x)
  have h_int : Integrable (fun x => scoreMu ι μ Ξ ν (convTAffineEquiv ι μ hΞ x))
      (baseM fun k => (ν k : WithTop ℝ)) := by
    simp_rw [scoreMu_affineEquiv ι μ hΞ ν]
    exact Ξ⁻¹ᵀ.toEuclideanLin.toContinuousLinearMap.integrable_comp hb
  refine ⟨(integrable_convTMeasure_iff ι μ hΞ _ _).mpr h_int, ?_⟩
  rw [integral_convTMeasure_eq ι μ hΞ]
  exact integral_eq_zero_of_neg_convTBaseMeasure ι (fun k => WithTop.coe_pos.mpr (hν k)) h_int
    fun x => by rw [scoreMu_affineEquiv, scoreMu_affineEquiv, baseScoreMuVec_neg, map_neg]
/-- Integrability of `scoreMu` under `convTMeasure` when `∀ k, 0 < ν k`. -/
theorem integrable_scoreMu (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 0 < ν k) : Integrable (scoreMu ι μ Ξ ν)
      (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) := (scoreMu_int ι μ hΞ hν).1
/-- Zero expected location score $\mathbb{E}[\nabla_\mu] = 0$. -/
theorem integral_scoreMu_eq_zero (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 0 < ν k) : ∫ y, scoreMu ι μ Ξ ν y
      ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = 0 := (scoreMu_int ι μ hΞ hν).2

private def baseScoreNu (ν : κ → ℝ) (k : κ) (x : EucΞ) : ℝ :=
  (1 / 2 : ℝ) * (Real.digamma ((ν k + Fintype.card (ι k)) / 2) - Real.digamma (ν k / 2) + 1 -
    tw ι ν k x - Real.log (1 + ‖cl ι k x‖ ^ 2 / ν k))
private lemma scoreNu_affineEquiv (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) (ν : κ → ℝ) (k : κ)
    (x : EucΞ) : scoreNu ι μ Ξ ν (convTAffineEquiv ι μ hΞ x) k = baseScoreNu ι ν k x := by
  rw [scoreNu_def, baseScoreNu, convTClusterResponse_affineEquiv]
private lemma baseScoreNu_int {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ) :
    Integrable (baseScoreNu ι ν k) (baseM fun j => (ν j : WithTop ℝ)) ∧
      ∫ x, baseScoreNu ι ν k x ∂(baseM fun j => (ν j : WithTop ℝ)) = 0 := by
  have hν' : ∀ j, (0 : WithTop ℝ) < (ν j : WithTop ℝ) := fun j => WithTop.coe_pos.mpr (hν j)
  have := isProbabilityMeasure_convTBaseMeasure ι hν'
  have hW := moment_tWeight_base ι hν k
  have hL := integral_log_one_add_cluster_norm_sq_div_convTBaseMeasure ι hν' k rfl
  let c := Real.digamma ((ν k + Fintype.card (ι k)) / 2) - Real.digamma (ν k / 2) + 1
  have hcW : Integrable (fun x => c - tw ι ν k x) (baseM fun j => (ν j : WithTop ℝ)) :=
    (integrable_const c).sub hW.1
  refine ⟨(hcW.sub hL.1).const_mul _, ?_⟩; simp only [baseScoreNu]
  rw [integral_const_mul, integral_sub hcW hL.1, integral_sub (integrable_const c) hW.1,
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
    hW.2, hL.2.1]; ring
/-- Integrability of `scoreNu · k` under `convTMeasure` when `∀ j, 0 < ν j`. -/
theorem integrable_scoreNu (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k : κ) : Integrable (fun y => scoreNu ι μ Ξ ν y k)
      (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) :=
  (integrable_convTMeasure_iff ι μ hΞ _ _).mpr <| by
    simpa only [scoreNu_affineEquiv] using (baseScoreNu_int ι hν k).1
/-- Zero expected degrees-of-freedom score $\mathbb{E}[\nabla_{\nu_k}] = 0$. -/
theorem integral_scoreNu_eq_zero (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k : κ) : ∫ y, scoreNu ι μ Ξ ν y k
      ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) = 0 := by
  rw [integral_convTMeasure_eq ι μ hΞ]; simp_rw [scoreNu_affineEquiv]
  exact (baseScoreNu_int ι hν k).2

/-- Base unstructured scale score $\sum_k W_k(x) e_k x_k x^{\top} - I$. -/
def baseScoreXi (ν : κ → ℝ) (x : EucΞ) : MatΞ :=
  (∑ k : κ, clusterWeight ι ν k x • baseEk ι x k) - 1
/-- Definitional equation for `baseScoreXi`. -/
theorem baseScoreXi_def (ν : κ → ℝ) (x : EucΞ) :
    baseScoreXi ι ν x = (∑ k : κ, clusterWeight ι ν k x • baseEk ι x k) - 1 := by rfl
/-- Affine change-of-variables identity for `scoreXi`. -/
theorem scoreXi_affineEquiv (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) (ν : κ → ℝ)
    (x : EucΞ) : scoreXi ι μ Ξ ν (convTAffineEquiv ι μ hΞ x) = Ξ⁻¹ᵀ * baseScoreXi ι ν x := by
  rw [scoreXi_def, baseScoreXi, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sum]
  refine congrArg (· - Ξ⁻¹ᵀ) (Finset.sum_congr rfl fun k _ => ?_)
  dsimp only; rw [convTResponse_affineEquiv, convTClusterResponse_affineEquiv, Matrix.mul_smul,
    Matrix.mul_assoc]
  congr 2
  ext ⟨a, r⟩ q
  rw [baseEk_apply]
  simp only [Matrix.mul_apply, eBlock_apply, Matrix.vecMulVec_apply,
    toEuclideanLin_transpose_eBlock, WithLp.ofLp_toLp]
  by_cases hak : a = k
  · subst hak; simp only [↓reduceIte]; rw [Finset.sum_eq_single r]
    · simp
    · intro i _ hir
      simp [show (⟨a, r⟩ : Σι) ≠ ⟨a, i⟩ from fun h => hir (eq_of_heq (Sigma.mk.inj h).2).symm]
    · intro h; exact False.elim (h (Finset.mem_univ r))
  · simp only [hak, ↓reduceIte]; refine Finset.sum_eq_zero fun i _ => ?_
    simp [show (⟨a, r⟩ : Σι) ≠ ⟨k, i⟩ from fun h => hak (congrArg Sigma.fst h)]
private lemma baseScoreXi_neg (ν : κ → ℝ) (x : EucΞ) :
    baseScoreXi ι ν (-x) = baseScoreXi ι ν x := by
  simp only [baseScoreXi, tw_neg]; congr 1
  exact Finset.sum_congr rfl fun k _ => by congr 1; ext; simp [baseEk_apply]
private lemma baseScoreXi_int {ν : κ → ℝ} (hν : ∀ k, 1 < ν k) :
    Integrable (baseScoreXi ι ν) (baseM fun k => (ν k : WithTop ℝ)) ∧
      ∫ x, baseScoreXi ι ν x ∂(baseM fun k => (ν k : WithTop ℝ)) = 0 := by
  have := isProbabilityMeasure_convTBaseMeasure ι
    (fun k => WithTop.coe_pos.mpr (zero_lt_one.trans (hν k)))
  have hi : ∀ k ∈ Finset.univ, Integrable (fun x => tw ι ν k x • baseEk ι x k)
      (baseM fun k => (ν k : WithTop ℝ)) := fun k _ => (moment_tWeight_baseEk ι hν k).1
  refine ⟨(integrable_finsetSum _ hi).sub (integrable_const _), ?_⟩; simp only [baseScoreXi]
  rw [integral_sub (integrable_finsetSum _ hi) (integrable_const _), integral_finsetSum _ hi,
    integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  simp_rw [fun k => (moment_tWeight_baseEk ι hν k).2, sum_JBlock, sub_self]
private lemma scoreXi_int (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 1 < ν k) :
    Integrable (scoreXi ι μ Ξ ν) (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) ∧
      ∫ y, scoreXi ι μ Ξ ν y ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = 0 := by
  have hlr := integral_matrix_mul_lr Ξ⁻¹ᵀ (1 : MatΞ) (baseScoreXi_int ι hν).1
  simp_rw [Matrix.mul_one] at hlr; rw [integrable_convTMeasure_iff ι μ hΞ,
    integral_convTMeasure_eq ι μ hΞ]; simp_rw [scoreXi_affineEquiv ι μ hΞ ν]
  exact ⟨hlr.1, by rw [hlr.2, (baseScoreXi_int ι hν).2, Matrix.mul_zero]⟩
/-- Integrability of `scoreXi` under `convTMeasure` when `∀ k, 1 < ν k`. -/
theorem integrable_scoreXi (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 1 < ν k) : Integrable (scoreXi ι μ Ξ ν)
      (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) := (scoreXi_int ι μ hΞ hν).1
/-- Zero expected unstructured scale score $\mathbb{E}[\nabla_{\tilde{\Xi}}] = 0$. -/
theorem integral_scoreXi_eq_zero (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 1 < ν k) : ∫ y, scoreXi ι μ Ξ ν y
      ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = 0 := (scoreXi_int ι μ hΞ hν).2

/-! ### 2. Closed-Form Fisher Information Matrix Blocks -/

private lemma vecMulVec_mulVec {m n : Type*} [Fintype n] (M : Matrix m n ℝ) (v : n → ℝ) :
    Matrix.vecMulVec (M *ᵥ v) (M *ᵥ v) = M * Matrix.vecMulVec v v * Mᵀ := by
  ext i j; simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
/-- Kronecker factorization of `(L * B).vec ⊗ (L * B).vec`. -/
theorem vecMulVec_kronecker_one_left {n : Type*} [Fintype n] [DecidableEq n]
    (L B : Matrix n n ℝ) : Matrix.vecMulVec (L * B).vec (L * B).vec =
      ((1 : Matrix n n ℝ) ⊗ₖ L) * Matrix.vecMulVec B.vec B.vec * ((1 : Matrix n n ℝ) ⊗ₖ Lᵀ) := by
  rw [show (L * B).vec = ((1 : Matrix n n ℝ) ⊗ₖ L) *ᵥ B.vec by
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one],
    show ((1 : Matrix n n ℝ) ⊗ₖ Lᵀ) = ((1 : Matrix n n ℝ) ⊗ₖ L)ᵀ by
    rw [Matrix.transpose_kronecker, Matrix.transpose_one], vecMulVec_mulVec]
private lemma integrable_matrix_mul_left {α m₁ m₂ n : Type*} [MeasurableSpace α] [Fintype m₁]
    [Fintype m₂] [Fintype n] [DecidableEq n] {μ : Measure α} (L : Matrix m₂ m₁ ℝ)
    {M : α → Matrix m₁ n ℝ} (hM : Integrable M μ) : Integrable (fun x => L * M x) μ :=
  (integral_matrix_mul_lr L (1 : Matrix n n ℝ) hM).1.congr
    (Filter.Eventually.of_forall fun _ => Matrix.mul_one _)
private lemma kroneckerComm_mul_kronecker {m : Type*} [Fintype m] [DecidableEq m]
    (P Q : Matrix m m ℝ) :
    Matrix.kroneckerComm ℝ m m * (P ⊗ₖ Q) = (Q ⊗ₖ P) * Matrix.kroneckerComm ℝ m m := by
  ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.kroneckerComm_mul, Matrix.mul_kroneckerComm, mul_comm]
/-- Entry formula for `(A ⊗ₖ B) * K`. -/
theorem kronecker_mul_kroneckerComm_apply (A B : MatΞ) (a b c d : Σι) :
    ((A ⊗ₖ B) * Matrix.kroneckerComm ℝ Σι Σι) (a, b) (c, d) = A a d * B b c := by
  simp [Matrix.mul_kroneckerComm, Matrix.kroneckerMap_apply]
private lemma singleClusterFlip_coord (m : κ) (p : Σι) (x : EucΞ) :
    singleClusterFlip ι m x p = (if p.1 = m then (-1 : ℝ) else 1) * x p := by
  rcases p with ⟨c, a⟩; by_cases hcm : c = m
  · subst hcm; simpa [toEuclideanLin_transpose_eBlock] using
      congrFun (congrArg WithLp.ofLp (singleClusterFlip_same ι c x)) a
  · simpa [toEuclideanLin_transpose_eBlock, hcm] using
      congrFun (congrArg WithLp.ofLp (singleClusterFlip_ne ι hcm x)) a
private lemma singleClusterFlip_weight (m c : κ) (r : ℝ) (x : EucΞ) :
    tw ι (fun _ => r) c (singleClusterFlip ι m x) = tw ι (fun _ => r) c x := by
  by_cases hcm : c = m
  · subst hcm; simp only [tw, cl, singleClusterFlip_same, convTWeight_def, norm_neg]
  · simp [tw, cl, singleClusterFlip_ne ι hcm]
omit [DecidableEq κ] in
private lemma integrable_coord_sq_base {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) (q : Σι) :
    Integrable (fun x : EucΞ => x q ^ 2) (baseM fun k => (ν k : WithTop ℝ)) := by
  classical
  have hν0 : ∀ k, 0 < ν k := fun k => by linarith [hν k]
  simpa [sq, toEuclideanLin_transpose_eBlock] using (moment_tWeight_rpow_two_coord ι hν0 q.1
    (p := 0) (by linarith [hν0 q.1]) (by linarith [hν q.1]) q.2 q.2).1
private lemma measurable_toEuclideanLin_baseScoreMuVec (M : MatΞ) (ν : κ → ℝ) (p : Σι) :
    Measurable fun x : EucΞ => M.toEuclideanLin (baseScoreMuVec ι ν x) p :=
  (PiLp.continuous_apply 2 (fun _ : Σι => ℝ) p).measurable.comp
    (M.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      (by unfold baseScoreMuVec; fun_prop : Measurable _))
private lemma abs_toEuclideanLin_baseScoreMuVec_le (M : MatΞ) {ν : κ → ℝ} (hν : ∀ k, 0 < ν k)
    (p : Σι) (x : EucΞ) : |M.toEuclideanLin (baseScoreMuVec ι ν x) p| ≤
      ‖M.toEuclideanLin.toContinuousLinearMap‖ *
        ∑ k : κ, (ν k + Fintype.card (ι k)) / (2 * √(ν k)) :=
  (Real.norm_eq_abs _).symm ▸ (PiLp.norm_apply_le _ p).trans
    ((M.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_baseScoreMuVec_le ι hν x) (norm_nonneg _)))

private lemma baseScoreMuVec_outer_int {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) :
    Integrable (fun x => Matrix.vecMulVec (baseScoreMuVec ι ν x).ofLp
        (baseScoreMuVec ι ν x).ofLp) (baseM fun k => (ν k : WithTop ℝ)) ∧
      ∫ x, Matrix.vecMulVec (baseScoreMuVec ι ν x).ofLp (baseScoreMuVec ι ν x).ofLp
          ∂(baseM fun k => (ν k : WithTop ℝ)) = ∑ k : κ, fisherPhi ι ν k • JBlock (ι := ι) k := by
  have hν' : ∀ k, (0 : WithTop ℝ) < (ν k : WithTop ℝ) := fun k => WithTop.coe_pos.mpr (hν k)
  have := isProbabilityMeasure_convTBaseMeasure ι hν'
  have hm (p : Σι) : Measurable fun x : EucΞ => baseScoreMuVec ι ν x p :=
    (PiLp.continuous_apply 2 (fun _ : Σι => ℝ) p).measurable.comp
      (by unfold baseScoreMuVec; fun_prop : Measurable _)
  have hint : Integrable (fun x => Matrix.vecMulVec (baseScoreMuVec ι ν x).ofLp
      (baseScoreMuVec ι ν x).ofLp) (baseM fun k => (ν k : WithTop ℝ)) := by
    refine integrable_matrix_iff.mpr fun p q => Integrable.of_bound
      ((hm p).mul (hm q)).aestronglyMeasurable
      (((ν p.1 + Fintype.card (ι p.1)) / (2 * √(ν p.1))) *
        ((ν q.1 + Fintype.card (ι q.1)) / (2 * √(ν q.1))))
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Matrix.vecMulVec_apply, baseScoreMuVec_apply, baseScoreMuVec_apply,
      abs_mul]
    have := hν p.1
    exact mul_le_mul (abs_tw_coord ι hν p x) (abs_tw_coord ι hν q x) (abs_nonneg _) (by positivity)
  refine ⟨hint, ?_⟩; ext ⟨a, i⟩ ⟨b, j⟩; rw [integral_matrix_apply hint ⟨a, i⟩ ⟨b, j⟩]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, JBlock_apply]
  by_cases hab : a = b
  · subst hab; rw [Finset.sum_eq_single a (fun k _ hka => by simp [Ne.symm hka]) (by simp)]
    rw [show (fun x : EucΞ => Matrix.vecMulVec (baseScoreMuVec ι ν x).ofLp
        (baseScoreMuVec ι ν x).ofLp ⟨a, i⟩ ⟨a, j⟩) = fun x => tw ι ν a x ^ ((4 : ℝ) / 2) *
        (cl ι a x i * cl ι a x j) by
      funext x; rw [Matrix.vecMulVec_apply, baseScoreMuVec_apply, baseScoreMuVec_apply,
        show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      simp [cl, toEuclideanLin_transpose_eBlock]; ring]
    have hm := (moment_tWeight_rpow_two_coord ι hν a (p := 4)
      (by linarith [hν a]) (by linarith [hν a]) i j).2
    rw [zetaPQ_four_two (hν a) (Fintype.card (ι a)), ← fisherPhi_def ι ν a] at hm
    refine hm.trans ?_; by_cases hij : i = j <;> simp [hij]
  · simp only [show (⟨a, i⟩ : Σι) ≠ ⟨b, j⟩ from fun h => hab (congrArg Sigma.fst h),
      false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    refine integral_eq_zero_of_singleCluster_odd ι hν' a
      ((integrable_matrix_iff.mp hint) ⟨a, i⟩ ⟨b, j⟩) fun x => ?_
    simp only [Matrix.vecMulVec_apply, baseScoreMuVec_apply]
    rw [singleClusterFlip_weight ι a a (ν a) x, singleClusterFlip_weight ι a b (ν b) x,
      singleClusterFlip_coord, singleClusterFlip_coord]; simp [Ne.symm hab]

private lemma scoreMu_outer_int (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 0 < ν k) :
    Integrable (fun y => Matrix.vecMulVec (scoreMu ι μ Ξ ν y).ofLp (scoreMu ι μ Ξ ν y).ofLp)
        (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) ∧
      ∫ y, Matrix.vecMulVec (scoreMu ι μ Ξ ν y).ofLp (scoreMu ι μ Ξ ν y).ofLp
          ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = fisherMuMatrix ι Ξ ν := by
  have hlr := integral_matrix_mul_lr Ξ⁻¹ᵀ Ξ⁻¹ (baseScoreMuVec_outer_int ι hν).1
  rw [integrable_convTMeasure_iff ι μ hΞ, integral_convTMeasure_eq ι μ hΞ]
  simp_rw [scoreMu_affineEquiv ι μ hΞ ν, Matrix.toLpLin_apply, vecMulVec_mulVec,
    Matrix.transpose_transpose]
  refine ⟨hlr.1, hlr.2.trans ?_⟩
  rw [(baseScoreMuVec_outer_int ι hν).2, fisherMuMatrix_def, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Integrability of `scoreMu y ⊗ scoreMu y` under `convTMeasure` when `∀ k, 0 < ν k`. -/
theorem integrable_vecMulVec_scoreMu (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 0 < ν k) : Integrable (fun y => Matrix.vecMulVec (scoreMu ι μ Ξ ν y).ofLp
      (scoreMu ι μ Ξ ν y).ofLp) (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) :=
  (scoreMu_outer_int ι μ hΞ hν).1
/-- Closed-form location Fisher block $\mathbb{E}[\nabla_\mu \nabla_\mu'] = \mathcal{I}_\mu$. -/
theorem integral_vecMulVec_scoreMu_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 0 < ν k) : ∫ y, Matrix.vecMulVec (scoreMu ι μ Ξ ν y).ofLp
      (scoreMu ι μ Ξ ν y).ofLp ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) =
      fisherMuMatrix ι Ξ ν := (scoreMu_outer_int ι μ hΞ hν).2

/-- Integrability of `scoreMu y ⊗ (scoreXi y).vec` under `convTMeasure` when `∀ k, 1 < ν k`. -/
theorem integrable_vecMulVec_scoreMu_scoreXi (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ k, 1 < ν k) :
    Integrable (fun y => Matrix.vecMulVec (scoreMu ι μ Ξ ν y).ofLp (scoreXi ι μ Ξ ν y).vec)
      (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) := by
  have hν0 : ∀ k, 0 < ν k := fun k => zero_lt_one.trans (hν k)
  rw [integrable_convTMeasure_iff ι μ hΞ]; refine integrable_matrix_iff.mpr fun p ⟨q, r⟩ => ?_
  simp only [Matrix.vecMulVec_apply, scoreMu_affineEquiv, scoreXi_affineEquiv, Matrix.vec]
  exact integrable_bdd_mul_real (measurable_toEuclideanLin_baseScoreMuVec ι Ξ⁻¹ᵀ ν p)
    (fun x => abs_toEuclideanLin_baseScoreMuVec_le ι Ξ⁻¹ᵀ hν0 p x)
    (integrable_matrix_iff.mp (integrable_matrix_mul_left Ξ⁻¹ᵀ (baseScoreXi_int ι hν).1) r q)
/-- Vanishing cross-information
$\mathbb{E}[\nabla_\mu (\mathrm{vec}\,\nabla_{\tilde{\Xi}})'] = 0$. -/
theorem integral_vecMulVec_scoreMu_scoreXi_eq_zero (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ k, 1 < ν k) :
    ∫ y, Matrix.vecMulVec (scoreMu ι μ Ξ ν y).ofLp (scoreXi ι μ Ξ ν y).vec
        ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = 0 := by
  rw [integral_convTMeasure_eq ι μ hΞ]
  refine integral_eq_zero_of_neg_convTBaseMeasure ι
    (fun k => WithTop.coe_pos.mpr (zero_lt_one.trans (hν k)))
    ((integrable_convTMeasure_iff ι μ hΞ _ _).mp
      (integrable_vecMulVec_scoreMu_scoreXi ι μ hΞ hν)) fun x => ?_
  simp_rw [scoreMu_affineEquiv ι μ hΞ ν, scoreXi_affineEquiv ι μ hΞ ν]
  rw [baseScoreMuVec_neg, baseScoreXi_neg, map_neg]; ext p q; simp [Matrix.vecMulVec_apply]

/-- Integrability of `scoreNu y k • scoreMu y` under `convTMeasure` when `∀ j, 0 < ν j`. -/
theorem integrable_scoreNu_smul_scoreMu (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k : κ) : Integrable (fun y => scoreNu ι μ Ξ ν y k • scoreMu ι μ Ξ ν y)
      (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) := by
  rw [integrable_convTMeasure_iff ι μ hΞ]; refine integrable_euclideanSpace_iff.mpr fun p => ?_
  simpa only [scoreNu_affineEquiv, scoreMu_affineEquiv, PiLp.smul_apply, smul_eq_mul,
    mul_comm (baseScoreNu ι ν k _)] using integrable_bdd_mul_real
      (measurable_toEuclideanLin_baseScoreMuVec ι Ξ⁻¹ᵀ ν p)
      (fun x => abs_toEuclideanLin_baseScoreMuVec_le ι Ξ⁻¹ᵀ hν p x) (baseScoreNu_int ι hν k).1
/-- Vanishing cross-information $\mathbb{E}[\nabla_{\nu_k} \nabla_\mu] = 0$. -/
theorem integral_scoreNu_smul_scoreMu_eq_zero (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k : κ) : ∫ y, scoreNu ι μ Ξ ν y k • scoreMu ι μ Ξ ν y
      ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) = 0 := by
  rw [integral_convTMeasure_eq ι μ hΞ]
  refine integral_eq_zero_of_neg_convTBaseMeasure ι (fun j => WithTop.coe_pos.mpr (hν j))
    ((integrable_convTMeasure_iff ι μ hΞ _ _).mp (integrable_scoreNu_smul_scoreMu ι μ hΞ hν k))
    fun x => by simp_rw [scoreNu_affineEquiv ι μ hΞ ν k, scoreMu_affineEquiv ι μ hΞ ν,
      baseScoreMuVec_neg, map_neg, smul_neg, baseScoreNu, tw_neg, map_neg, norm_neg]

private lemma digamma_add_one_cluster {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Real.digamma ((r + n) / 2 + 1) = Real.digamma ((r + n) / 2) + 1 / ((r + n) / 2) :=
  Real.digamma_apply_add_one fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith [Nat.cast_nonneg (α := ℝ) n]
private lemma baseScoreNu_sq_int {ν : κ → ℝ} (hν : ∀ j, 0 < ν j) (k : κ) :
    Integrable (fun x => baseScoreNu ι ν k x * baseScoreNu ι ν k x)
        (baseM fun j => (ν j : WithTop ℝ)) ∧
      ∫ x, baseScoreNu ι ν k x * baseScoreNu ι ν k x
          ∂(baseM fun j => (ν j : WithTop ℝ)) = fisherNuDiag ι ν k := by
  have hν' : ∀ j, (0 : WithTop ℝ) < (ν j : WithTop ℝ) := fun j => WithTop.coe_pos.mpr (hν j)
  have := isProbabilityMeasure_convTBaseMeasure ι hν'
  have hW := moment_tWeight_base ι hν k; have hW2 := moment_tWeight_sq_base ι hν k
  have hL := integral_log_one_add_cluster_norm_sq_div_convTBaseMeasure ι hν' k rfl
  have hTL := integral_convTWeight_mul_log_convTBaseMeasure ι hν' k rfl
  let c := Real.digamma ((ν k + Fintype.card (ι k)) / 2) - Real.digamma (ν k / 2) + 1
  let Lf := fun x : EucΞ => Real.log (1 + ‖cl ι k x‖ ^ 2 / ν k)
  have heq : (fun x => baseScoreNu ι ν k x * baseScoreNu ι ν k x) = fun x => (1 / 4 : ℝ) *
      ((c ^ 2 - 2 * c * tw ι ν k x - 2 * c * Lf x + tw ι ν k x ^ 2) +
        (2 * (tw ι ν k x * Lf x) + Lf x ^ 2)) := by funext x; dsimp [baseScoreNu, c, Lf]; ring
  have h1 : Integrable (fun x => c ^ 2 - 2 * c * tw ι ν k x) (baseM fun j => (ν j : WithTop ℝ)) :=
    (integrable_const (c ^ 2)).sub (hW.1.const_mul (2 * c))
  have h2 : Integrable (fun x => c ^ 2 - 2 * c * tw ι ν k x - 2 * c * Lf x)
      (baseM fun j => (ν j : WithTop ℝ)) := h1.sub (hL.1.const_mul (2 * c))
  have h3 : Integrable (fun x => c ^ 2 - 2 * c * tw ι ν k x - 2 * c * Lf x + tw ι ν k x ^ 2)
      (baseM fun j => (ν j : WithTop ℝ)) := h2.add hW2.1
  have h4 : Integrable (fun x => 2 * (tw ι ν k x * Lf x) + Lf x ^ 2)
      (baseM fun j => (ν j : WithTop ℝ)) := (hTL.1.const_mul 2).add hL.2.2.1
  refine ⟨by rw [heq]; exact (h3.add h4).const_mul _, ?_⟩
  rw [heq, integral_const_mul, integral_add h3 h4, integral_add h2 hW2.1,
    integral_sub h1 (hL.1.const_mul _), integral_sub (integrable_const _) (hW.1.const_mul _),
    integral_add (hTL.1.const_mul 2) hL.2.2.1, integral_const, smul_eq_mul, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]
  change (1 / 4 : ℝ) * (c ^ 2 - 2 * c * (∫ x, tw ι ν k x ∂_) - 2 * c * (∫ x, Lf x ∂_) +
    (∫ x, tw ι ν k x ^ 2 ∂_) + (2 * (∫ x, tw ι ν k x * Lf x ∂_) + ∫ x, Lf x ^ 2 ∂_)) = _
  have hd0 : Real.digamma (ν k / 2 + 1) = Real.digamma (ν k / 2) + 1 / (ν k / 2) := by
    simpa using digamma_add_one_cluster (hν k) 0
  rw [hW.2, hL.2.1, hW2.2, hTL.2, hL.2.2.2, digamma_add_one_cluster (hν k) (Fintype.card (ι k)),
    hd0, fisherNuDiag_def]
  have hνk := hν k; have d1 : ν k + Fintype.card (ι k) ≠ 0 := by positivity
  have d2 : ν k + Fintype.card (ι k) + 2 ≠ 0 := by positivity
  dsimp only [c]; field_simp [hνk.ne', d1, d2]; ring
omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma measurable_clusterScoreNu (r : ℝ) (k : κ) :
    Measurable fun z : EuclideanSpace ℝ (ι k) => (1 / 2 : ℝ) * (Real.digamma
      ((r + Fintype.card (ι k)) / 2) - Real.digamma (r / 2) + 1 - convTWeight ι r z -
      Real.log (1 + ‖z‖ ^ 2 / r)) := by fun_prop

/-- Integrability of `scoreNu y k * scoreNu y l` under `convTMeasure` when `∀ j, 0 < ν j`. -/
theorem integrable_scoreNu_mul (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k l : κ) :
    Integrable (fun y => scoreNu ι μ Ξ ν y k * scoreNu ι μ Ξ ν y l)
      (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) := by
  rw [integrable_convTMeasure_iff ι μ hΞ]; simp_rw [scoreNu_affineEquiv ι μ hΞ ν]
  by_cases hkl : k = l
  · subst hkl; exact (baseScoreNu_sq_int ι hν k).1
  · exact integrable_mul_clusters ι hν hkl (measurable_clusterScoreNu ι (ν k) k)
      (measurable_clusterScoreNu ι (ν l) l) (baseScoreNu_int ι hν k).1 (baseScoreNu_int ι hν l).1
/-- Closed-form degrees-of-freedom Fisher entry
$\mathbb{E}[\nabla_{\nu_k} \nabla_{\nu_l}] = \delta_{kl} \mathcal{I}_{\nu_k}$. -/
theorem integral_scoreNu_mul_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k l : κ) :
    ∫ y, scoreNu ι μ Ξ ν y k * scoreNu ι μ Ξ ν y l
        ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) =
      if k = l then fisherNuDiag ι ν k else 0 := by
  rw [integral_convTMeasure_eq ι μ hΞ]; simp_rw [scoreNu_affineEquiv ι μ hΞ ν]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]; exact (baseScoreNu_sq_int ι hν k).2
  · simp only [hkl, ↓reduceIte]; unfold baseScoreNu
    rw [integral_mul_clusters ι hν hkl (measurable_clusterScoreNu ι (ν k) k)
      (measurable_clusterScoreNu ι (ν l) l)]
    change (∫ x, baseScoreNu ι ν k x ∂_) * (∫ x, baseScoreNu ι ν l x ∂_) = 0
    rw [(baseScoreNu_int ι hν k).2, (baseScoreNu_int ι hν l).2, mul_zero]
/-- Integrability of `scoreNu y ⊗ scoreNu y` under `convTMeasure` when `∀ j, 0 < ν j`. -/
theorem integrable_vecMulVec_scoreNu (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) : Integrable (fun y => Matrix.vecMulVec (scoreNu ι μ Ξ ν y)
      (scoreNu ι μ Ξ ν y)) (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) :=
  integrable_matrix_iff.mpr fun k l => integrable_scoreNu_mul ι μ hΞ hν k l
/-- Closed-form degrees-of-freedom Fisher matrix
$\mathbb{E}[\nabla_\nu \nabla_\nu'] = \mathcal{I}_\nu$. -/
theorem integral_vecMulVec_scoreNu_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) : ∫ y, Matrix.vecMulVec (scoreNu ι μ Ξ ν y) (scoreNu ι μ Ξ ν y)
      ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) = fisherNuMatrix ι ν := by
  ext k l; rw [integral_matrix_apply (integrable_vecMulVec_scoreNu ι μ hΞ hν) k l,
    fisherNuMatrix_def, Matrix.diagonal_apply]; exact integral_scoreNu_mul_eq ι μ hΞ hν k l

private lemma baseScoreNu_smul_baseScoreXi {ν : κ → ℝ} (hν : ∀ j, 1 < ν j) (k : κ) :
    Integrable (fun x => baseScoreNu ι ν k x • baseScoreXi ι ν x)
        (baseM fun j => (ν j : WithTop ℝ)) ∧
      ∫ x, baseScoreNu ι ν k x • baseScoreXi ι ν x ∂(baseM fun j => (ν j : WithTop ℝ)) =
        ((fisherPhi ι ν k - 1) / (ν k + Fintype.card (ι k))) • JBlock (ι := ι) k := by
  have hν0 : ∀ j, 0 < ν j := fun j => zero_lt_one.trans (hν j)
  let c := Real.digamma ((ν k + Fintype.card (ι k)) / 2) - Real.digamma (ν k / 2) + 1
  have hterm (l : κ) :
      Integrable (fun x => baseScoreNu ι ν k x • (tw ι ν l x • baseEk ι x l))
          (baseM fun j => (ν j : WithTop ℝ)) ∧
        ∫ x, baseScoreNu ι ν k x • (tw ι ν l x • baseEk ι x l)
            ∂(baseM fun j => (ν j : WithTop ℝ)) =
          (if l = k then (fisherPhi ι ν k - 1) / (ν k + Fintype.card (ι k)) else 0) •
            JBlock (ι := ι) l := by
    have h1 := moment_tWeight_baseEk ι hν l; have h3 := moment_log_baseEk ι hν k l
    have h2 : Integrable (fun x => (tw ι ν k x * tw ι ν l x) • baseEk ι x l)
          (baseM fun j => (ν j : WithTop ℝ)) ∧
        ∫ x, (tw ι ν k x * tw ι ν l x) • baseEk ι x l ∂(baseM fun j => (ν j : WithTop ℝ)) =
          (if l = k then fisherPhi ι ν k else 1) • JBlock (ι := ι) l := by
      by_cases hlk : l = k
      · subst hlk; simpa only [↓reduceIte, sq] using moment_tWeight_sq_baseEk ι hν l
      · simpa only [hlk, ↓reduceIte, one_smul] using
          moment_tWeight_other_baseEk ι hν (Ne.symm hlk)
    have heq : (fun x => baseScoreNu ι ν k x • (tw ι ν l x • baseEk ι x l)) = fun x =>
        ((1 / 2 : ℝ) * c) • (tw ι ν l x • baseEk ι x l) -
          (1 / 2 : ℝ) • ((tw ι ν k x * tw ι ν l x) • baseEk ι x l) -
          (1 / 2 : ℝ) • ((Real.log (1 + ‖cl ι k x‖ ^ 2 / ν k) * tw ι ν l x) • baseEk ι x l) := by
      funext x; rw [baseScoreNu]; simp only [smul_smul, ← sub_smul]; congr 1; ring
    have hs1 : Integrable (fun x => ((1 / 2 : ℝ) * c) • (tw ι ν l x • baseEk ι x l))
        (baseM fun j => (ν j : WithTop ℝ)) := h1.1.smul ((1 / 2 : ℝ) * c)
    have hs2 : Integrable (fun x => (1 / 2 : ℝ) • ((tw ι ν k x * tw ι ν l x) • baseEk ι x l))
        (baseM fun j => (ν j : WithTop ℝ)) := h2.1.smul (1 / 2 : ℝ)
    have hs12 : Integrable (fun x => ((1 / 2 : ℝ) * c) • (tw ι ν l x • baseEk ι x l) -
        (1 / 2 : ℝ) • ((tw ι ν k x * tw ι ν l x) • baseEk ι x l))
        (baseM fun j => (ν j : WithTop ℝ)) := hs1.sub hs2
    have hs3 : Integrable (fun x => (1 / 2 : ℝ) •
        ((Real.log (1 + ‖cl ι k x‖ ^ 2 / ν k) * tw ι ν l x) • baseEk ι x l))
        (baseM fun j => (ν j : WithTop ℝ)) := h3.1.smul (1 / 2 : ℝ)
    refine ⟨by rw [heq]; exact hs12.sub hs3, ?_⟩
    rw [heq, integral_sub hs12 hs3, integral_sub hs1 hs2, integral_smul, integral_smul,
      integral_smul, h1.2, h2.2, h3.2]; simp only [smul_smul, ← sub_smul]; congr 1
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceIte]
      rw [digamma_add_one_cluster (hν0 l) (Fintype.card (ι l)), fisherPhi_def]
      have hνl := hν0 l; have d1 : ν l + Fintype.card (ι l) ≠ 0 := by positivity
      have d2 : ν l + Fintype.card (ι l) + 2 ≠ 0 := by positivity
      dsimp only [c]; field_simp [d1, d2]; ring
    · simp only [hlk, ↓reduceIte, c]; ring
  have hsum : Integrable (fun x => ∑ l : κ, baseScoreNu ι ν k x • (tw ι ν l x • baseEk ι x l))
      (baseM fun j => (ν j : WithTop ℝ)) :=
    integrable_finsetSum _ fun l (_ : l ∈ Finset.univ) => (hterm l).1
  have hone := (baseScoreNu_int ι hν0 k).1.smul_const (1 : MatΞ)
  have heq : (fun x => baseScoreNu ι ν k x • baseScoreXi ι ν x) = fun x =>
      (∑ l : κ, baseScoreNu ι ν k x • (tw ι ν l x • baseEk ι x l)) -
      baseScoreNu ι ν k x • (1 : MatΞ) := by funext x; rw [baseScoreXi, smul_sub, Finset.smul_sum]
  refine ⟨by rw [heq]; exact hsum.sub hone, ?_⟩
  rw [heq, integral_sub hsum hone, integral_finsetSum _ fun l _ => (hterm l).1,
    integral_smul_const, (baseScoreNu_int ι hν0 k).2, zero_smul, sub_zero]
  simp_rw [fun l => (hterm l).2]
  rw [Finset.sum_eq_single k (fun l _ hlk => by simp [hlk]) (by simp)]; simp

private lemma scoreNu_smul_vec_scoreXi_int (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 1 < ν j) (k : κ) :
    Integrable (fun y => scoreNu ι μ Ξ ν y k • (scoreXi ι μ Ξ ν y).vec)
        (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) ∧
      ∫ y, scoreNu ι μ Ξ ν y k • (scoreXi ι μ Ξ ν y).vec
          ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) = fisherXiNuCol ι Ξ ν k := by
  have hmul := integral_matrix_mul_lr Ξ⁻¹ᵀ (1 : MatΞ) (baseScoreNu_smul_baseScoreXi ι hν k).1
  have hvec := integral_matrix_vec ((integrable_matrix_mul_left Ξ⁻¹ᵀ
    (baseScoreNu_smul_baseScoreXi ι hν k).1).congr (Filter.Eventually.of_forall fun _ =>
      Matrix.mul_smul _ _ _))
  rw [integrable_convTMeasure_iff ι μ hΞ, integral_convTMeasure_eq ι μ hΞ]
  simp_rw [scoreNu_affineEquiv, scoreXi_affineEquiv, ← Matrix.vec_smul]
  refine ⟨hvec.1, hvec.2.symm.trans ?_⟩
  have h2 := hmul.2; simp only [Matrix.mul_one, Matrix.mul_smul] at h2
  rw [h2, (baseScoreNu_smul_baseScoreXi ι hν k).2, Matrix.mul_smul, Matrix.vec_smul,
    fisherXiNuCol_def]

/-- Integrability of `scoreNu y k • (scoreXi y).vec` under `convTMeasure`. -/
theorem integrable_scoreNu_smul_vec_scoreXi (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 1 < ν j) (k : κ) : Integrable (fun y => scoreNu ι μ Ξ ν y k •
      (scoreXi ι μ Ξ ν y).vec) (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) :=
  (scoreNu_smul_vec_scoreXi_int ι μ hΞ hν k).1
/-- Closed-form scale-shape Fisher column
$\mathbb{E}[\nabla_{\nu_k}\,\mathrm{vec}(\nabla_{\tilde{\Xi}})] =
\mathcal{I}_{\tilde{\Xi}\nu_k}$. -/
theorem integral_scoreNu_smul_vec_scoreXi_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 1 < ν j) (k : κ) : ∫ y, scoreNu ι μ Ξ ν y k • (scoreXi ι μ Ξ ν y).vec
      ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) = fisherXiNuCol ι Ξ ν k :=
  (scoreNu_smul_vec_scoreXi_int ι μ hΞ hν k).2
/-- Integrability of `(scoreXi y).vec ⊗ scoreNu y` under `convTMeasure` when `∀ j, 1 < ν j`. -/
theorem integrable_vecMulVec_vec_scoreXi_scoreNu (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ j, 1 < ν j) : Integrable (fun y => Matrix.vecMulVec
      (scoreXi ι μ Ξ ν y).vec (scoreNu ι μ Ξ ν y))
      (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) :=
  integrable_matrix_iff.mpr fun p k =>
    (integrable_pi_iff.mp (integrable_scoreNu_smul_vec_scoreXi ι μ hΞ hν k) p).congr
      (Filter.Eventually.of_forall fun _ => by
        simp [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm])
/-- Closed-form scale-shape Fisher cross-information matrix
$\mathbb{E}[\mathrm{vec}(\nabla_{\tilde{\Xi}}) \nabla_\nu'] = \mathcal{I}_{\tilde{\Xi}\nu}$. -/
theorem integral_vecMulVec_vec_scoreXi_scoreNu_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ j, 1 < ν j) : ∫ y, Matrix.vecMulVec (scoreXi ι μ Ξ ν y).vec
      (scoreNu ι μ Ξ ν y) ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) =
      fisherXiNuMatrix ι Ξ ν := by
  ext p k; rw [integral_matrix_apply (integrable_vecMulVec_vec_scoreXi_scoreNu ι μ hΞ hν) p k,
    fisherXiNuMatrix_def]
  have hcol := congrFun (integral_scoreNu_smul_vec_scoreXi_eq ι μ hΞ hν k) p
  rw [eval_integral (integrable_pi_iff.mp (integrable_scoreNu_smul_vec_scoreXi ι μ hΞ hν k))]
    at hcol
  simpa [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hcol

/-- Symmetry of the unstructured scale Fisher matrix `fisherXiMatrix`. -/
theorem isSymm_fisherXiMatrix (Ξ : MatΞ) (ν : κ → ℝ) : (fisherXiMatrix ι Ξ ν).IsSymm := by
  have hK (P Q : MatΞ) : ((P ⊗ₖ Q) * Matrix.kroneckerComm ℝ Σι Σι)ᵀ =
      (Qᵀ ⊗ₖ Pᵀ) * Matrix.kroneckerComm ℝ Σι Σι := by
    rw [Matrix.transpose_mul, Matrix.transpose_kroneckerComm, Matrix.transpose_kronecker,
      kroneckerComm_mul_kronecker]
  rw [Matrix.IsSymm, fisherXiMatrix_def, Matrix.transpose_add, hK, Matrix.transpose_transpose,
    Matrix.transpose_sum]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  rw [fisherXiPsi_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_add]; congr 1
  · congr 1; rw [Matrix.transpose_kronecker, (isSymm_fisherJBullet ι ν k).eq,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, JBlock_transpose,
      Matrix.mul_assoc]
  · congr 1; congr 1
    · rw [hK, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        JBlock_transpose]
    · ext; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Left-right `(1 ⊗ₖ A)` conjugation of `(P ⊗ₖ Q) * K`. -/
theorem kronecker_one_left_conj_K (A B P Q : MatΞ) :
    ((1 : MatΞ) ⊗ₖ A) * ((P ⊗ₖ Q) * Matrix.kroneckerComm ℝ Σι Σι) * ((1 : MatΞ) ⊗ₖ B) =
      ((P * B) ⊗ₖ (A * Q)) * Matrix.kroneckerComm ℝ Σι Σι := by
  calc ((1 : MatΞ) ⊗ₖ A) * ((P ⊗ₖ Q) * Matrix.kroneckerComm ℝ Σι Σι) * ((1 : MatΞ) ⊗ₖ B)
      = ((1 : MatΞ) ⊗ₖ A) * (P ⊗ₖ Q) * (Matrix.kroneckerComm ℝ Σι Σι * ((1 : MatΞ) ⊗ₖ B)) := by
          simp only [Matrix.mul_assoc]
    _ = (P ⊗ₖ (A * Q)) * ((B ⊗ₖ (1 : MatΞ)) * Matrix.kroneckerComm ℝ Σι Σι) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, kroneckerComm_mul_kronecker]
    _ = ((P * B) ⊗ₖ (A * Q)) * Matrix.kroneckerComm ℝ Σι Σι := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- Scale-matrix congruence for `fisherXiMatrix`. -/
theorem kronecker_one_left_fisherXiMatrix (Ξ : MatΞ) (ν : κ → ℝ) :
    ((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ) * fisherXiMatrix ι 1 ν * ((1 : MatΞ) ⊗ₖ Ξ⁻¹) =
      fisherXiMatrix ι Ξ ν := by
  rw [fisherXiMatrix_def, fisherXiMatrix_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sum, Matrix.sum_mul]; congr 1
  · simp only [inv_one, Matrix.transpose_one]
    simpa only [Matrix.one_mul, Matrix.mul_one] using kronecker_one_left_conj_K ι Ξ⁻¹ᵀ Ξ⁻¹ 1 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [fisherXiPsi_def, inv_one, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]; congr 1
    · congr 1; rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_assoc]
    · congr 1; congr 1
      · exact kronecker_one_left_conj_K ι Ξ⁻¹ᵀ Ξ⁻¹ (JBlock (ι := ι) k) (JBlock (ι := ι) k)
      · have hT : ((1 : MatΞ) ⊗ₖ Ξ⁻¹) = ((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ)ᵀ := by
          rw [Matrix.transpose_kronecker, Matrix.transpose_one, Matrix.transpose_transpose]
        have hv : (((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ) *ᵥ (JBlock (ι := ι) k).vec) =
            (Ξ⁻¹ᵀ * JBlock (ι := ι) k).vec := by
          rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]
        rw [hT, ← vecMulVec_mulVec ((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ), hv]

private lemma fisherJBullet_apply (ν : κ → ℝ) (k : κ) (p q : Σι) :
    fisherJBullet ι ν k p q =
      if p = q then (if p.1 = k then 1 else ν p.1 / (ν p.1 - 2)) else 0 := by
  rw [fisherJBullet_def, Matrix.add_apply, Matrix.sum_apply]; by_cases hpq : p = q
  · subst hpq; simp only [Matrix.smul_apply, smul_eq_mul, JBlock_apply, ↓reduceIte, true_and]
    by_cases hpk : p.1 = k
    · rw [Finset.sum_eq_zero fun l hl => by
        simp [show p.1 ≠ l from hpk ▸ (Finset.ne_of_mem_erase hl).symm]]; simp [hpk]
    · simp only [hpk, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single p.1 (fun l _ hlp => by simp [Ne.symm hlp])
        (fun h => False.elim (h (Finset.mem_erase.mpr ⟨hpk, Finset.mem_univ _⟩)))]; simp
  · simp [hpq, JBlock_apply]

/-- Entry formula for `fisherXiMatrix ι 1 ν`. -/
theorem fisherXiMatrix_one_apply (ν : κ → ℝ) (q₁ p₁ q₂ p₂ : Σι) :
    fisherXiMatrix ι 1 ν (q₁, p₁) (q₂, p₂) =
      if p₁.1 = p₂.1 then
        fisherPhi ι ν p₁.1 * (fisherJBullet ι ν p₁.1 q₁ q₂ * (if p₁ = p₂ then 1 else 0)) +
          fisherPhi ι ν p₁.1 * (if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0) +
          (fisherPhi ι ν p₁.1 - 1) * (if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0)
      else if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0 := by
  rw [fisherXiMatrix_def, Matrix.add_apply, inv_one, Matrix.transpose_one,
    kronecker_mul_kroneckerComm_apply, Matrix.sum_apply]; simp_rw [Matrix.one_apply]
  have hK : (if q₁ = p₂ then (1 : ℝ) else 0) * (if p₁ = q₂ then 1 else 0) =
      if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0 := by split_ifs <;> simp_all
  rw [hK, Finset.sum_eq_single p₁.1 (fun k _ hk => by
    simp [fisherXiPsi_def, kronecker_mul_kroneckerComm_apply, Matrix.vecMulVec_apply,
      Matrix.vec, JBlock_apply, hk.symm]) (by simp)]
  simp only [fisherXiPsi_def, inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    kronecker_mul_kroneckerComm_apply, Matrix.vecMulVec_apply, Matrix.vec, JBlock_apply]
  by_cases hp : p₁.1 = p₂.1
  · simp only [hp, ↓reduceIte]; (split_ifs <;> simp_all); ring
  · have hne : p₁ ≠ p₂ := fun h => hp (congrArg Sigma.fst h)
    have hq1 : ¬(q₁ = p₂ ∧ q₁.1 = p₁.1) := fun h => hp (h.2.symm.trans (congrArg Sigma.fst h.1))
    have hp2 : ¬(p₂ = q₂ ∧ p₂.1 = p₁.1) := fun h => hp h.2.symm
    simp [hp, hne, hq1, hp2]

omit [DecidableEq κ] in
private lemma integrable_bdd_two_coord_base {ν : κ → ℝ} (hν : ∀ m, 2 < ν m) {f : EucΞ → ℝ}
    (hf_meas : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hf_bdd : ∀ x, |f x| ≤ C) (p q : Σι) :
    Integrable (fun x : EucΞ => f x * x p * x q) (baseM fun m => (ν m : WithTop ℝ)) := by
  classical
  refine (((integrable_coord_sq_base ι hν p).add (integrable_coord_sq_base ι hν q)).const_mul
    (C / 2)).mono (hf_meas.mul (by fun_prop) |>.mul (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hab : |x p| * |x q| ≤ (x p ^ 2 + x q ^ 2) / 2 := by
    linarith [sq_nonneg (|x p| - |x q|), sq_abs (x p), sq_abs (x q)]
  simp only [Pi.add_apply, Real.norm_eq_abs, mul_assoc, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ C / 2),
    abs_of_nonneg (add_nonneg (sq_nonneg (x p)) (sq_nonneg (x q)))]
  exact (mul_le_mul (hf_bdd x) hab (by positivity) hC).trans_eq (by ring)

/-- Integrability of weighted four-coordinate products under the base measure. -/
theorem integrable_baseCluster_four_general {ν : κ → ℝ} (hν : ∀ k, 2 < ν k)
    (p₁ q₁ p₂ q₂ : Σι) :
    Integrable (fun x : EucΞ =>
        (clusterWeight ι ν p₁.1 x * x p₁ * x q₁) * (clusterWeight ι ν p₂.1 x * x p₂ * x q₂))
      (baseM fun k => (ν k : WithTop ℝ)) := by
  have hν0 : ∀ k, 0 < ν k := fun k => by linarith [hν k]
  have hbdd : ∀ x : EucΞ, |(tw ι ν p₁.1 x * x p₁) * (tw ι ν p₂.1 x * x p₂)| ≤
      ((ν p₁.1 + Fintype.card (ι p₁.1)) / (2 * √(ν p₁.1))) *
        ((ν p₂.1 + Fintype.card (ι p₂.1)) / (2 * √(ν p₂.1))) := fun x =>
    (abs_mul _ _).trans_le (mul_le_mul (abs_tw_coord ι hν0 p₁ x) (abs_tw_coord ι hν0 p₂ x)
      (abs_nonneg _) (by have := hν0 p₁.1; positivity))
  exact (integrable_bdd_two_coord_base ι hν (by fun_prop)
    (by have := hν0 p₁.1; have := hν0 p₂.1; positivity) hbdd q₁ q₂).congr
    (Filter.Eventually.of_forall fun x => by dsimp only; ring)

private lemma integral_tw_two_coord_base {ν : κ → ℝ} (hν : ∀ m, 0 < ν m) (k : κ) (i j : ι k) :
    ∫ x : EucΞ, tw ι ν k x * (cl ι k x i * cl ι k x j) ∂(baseM fun m => (ν m : WithTop ℝ)) =
      if i = j then 1 else 0 := by
  have h := (moment_tWeight_rpow_two_coord ι hν k (p := 2) (by linarith [hν k])
    (by linarith [hν k]) i j).2
  rw [zetaPQ_two_two (hν k), one_mul] at h
  simpa [tw, cl, div_self (two_ne_zero (α := ℝ)), Real.rpow_one] using h

/-- Integrability and closed form of $\mathbb{E}[W_k x x^{\top}] = J_k^\bullet$. -/
theorem integral_tw_vecMulVec_base {ν : κ → ℝ} (hν : ∀ m, 2 < ν m) (k : κ) :
    Integrable (fun x : EucΞ => clusterWeight ι ν k x • Matrix.vecMulVec x.ofLp x.ofLp)
        (baseM fun m => (ν m : WithTop ℝ)) ∧
      ∫ x : EucΞ, clusterWeight ι ν k x • Matrix.vecMulVec x.ofLp x.ofLp
          ∂(baseM fun m => (ν m : WithTop ℝ)) = fisherJBullet ι ν k := by
  have hν0 : ∀ m, 0 < ν m := fun m => by linarith [hν m]
  have hν' : ∀ m, (0 : WithTop ℝ) < (ν m : WithTop ℝ) := fun m => WithTop.coe_pos.mpr (hν0 m)
  have hent (p q : Σι) : Integrable (fun x : EucΞ => tw ι ν k x * (x p * x q))
        (baseM fun m => (ν m : WithTop ℝ)) ∧
      ∫ x : EucΞ, tw ι ν k x * (x p * x q) ∂(baseM fun m => (ν m : WithTop ℝ)) =
        fisherJBullet ι ν k p q := by
    have h_int : Integrable (fun x : EucΞ => tw ι ν k x * (x p * x q))
        (baseM fun m => (ν m : WithTop ℝ)) :=
      (integrable_bdd_two_coord_base ι hν (by fun_prop) (by have := hν0 k; positivity)
        (fun x => (abs_of_pos (convTWeight_pos ι (hν0 k) _)).symm ▸ convTWeight_le ι (hν0 k) _)
        p q).congr (Filter.Eventually.of_forall fun _ => mul_assoc ..)
    refine ⟨h_int, ?_⟩
    rw [fisherJBullet_apply]; by_cases hpq : p.1 = q.1
    · rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩; dsimp only at hpq; cases hpq
      by_cases hak : a = k
      · subst hak; convert integral_tw_two_coord_base ι hν0 a i j using 1
        · congr 1; funext x; simp [cl, toEuclideanLin_transpose_eBlock]
        · by_cases hij : i = j <;> simp [hij]
      · rw [show (fun x : EucΞ => tw ι ν k x * (x ⟨a, i⟩ * x ⟨a, j⟩)) = fun x =>
              tw ι ν k x * (cl ι a x i * cl ι a x j) by
            funext x; simp [cl, toEuclideanLin_transpose_eBlock],
          integral_mul_clusters ι hν0 (Ne.symm hak)
            (f := convTWeight ι (ν k)) (g := fun z => z i * z j) (by fun_prop) (by fun_prop)]
        have hm := (moment_tWeight_rpow_two_coord ι hν0 a (p := 0) (by linarith [hν0 a])
          (by linarith [hν a]) i j).2
        simp only [zero_div, Real.rpow_zero, one_mul, zetaPQ_zero_two (hν a)] at hm
        change (∫ x, tw ι ν k x ∂_) * (∫ x, cl ι a x i * cl ι a x j ∂_) = _
        rw [(moment_tWeight_base ι hν0 k).2, one_mul, hm]
        by_cases hij : i = j <;> simp [hij, hak]
    · simp only [show p ≠ q from fun h => hpq (congrArg Sigma.fst h), ↓reduceIte]
      refine integral_eq_zero_of_singleCluster_odd ι hν' p.1 h_int fun x => ?_
      have hw := singleClusterFlip_weight ι p.1 k (ν k) x; dsimp only [tw] at hw ⊢
      rw [hw, singleClusterFlip_coord, singleClusterFlip_coord]; simp [Ne.symm hpq]
  have hi := integrable_matrix_iff.mpr fun p q => (hent p q).1
  exact ⟨hi, Matrix.ext fun p q => (integral_matrix_apply hi p q).trans (hent p q).2⟩

private lemma integral_singleCluster_odd_four {ν : κ → ℝ} (hν : ∀ m, 0 < ν m)
    (k₁ k₂ m : κ) (p₁ q₁ p₂ q₂ : Σι)
    (hs : (if p₁.1 = m then (-1 : ℝ) else 1) * (if q₁.1 = m then -1 else 1) *
      (if p₂.1 = m then -1 else 1) * (if q₂.1 = m then -1 else 1) = -1)
    (hint : Integrable (fun x : EucΞ => (tw ι ν k₁ x * x p₁ * x q₁) *
      (tw ι ν k₂ x * x p₂ * x q₂)) (baseM fun j => (ν j : WithTop ℝ))) :
    ∫ x : EucΞ, (tw ι ν k₁ x * x p₁ * x q₁) * (tw ι ν k₂ x * x p₂ * x q₂)
      ∂(baseM fun j => (ν j : WithTop ℝ)) = 0 := by
  refine integral_eq_zero_of_singleCluster_odd ι (fun j => WithTop.coe_pos.mpr (hν j)) m
    hint fun x => ?_
  have hw1 := singleClusterFlip_weight ι m k₁ (ν k₁) x
  have hw2 := singleClusterFlip_weight ι m k₂ (ν k₂) x; dsimp only [tw] at hw1 hw2 ⊢
  rw [hw1, hw2, singleClusterFlip_coord, singleClusterFlip_coord, singleClusterFlip_coord,
    singleClusterFlip_coord]; dsimp only
  linear_combination hs * ((tw ι ν k₁ x * x p₁ * x q₁) * (tw ι ν k₂ x * x p₂ * x q₂))

private lemma integral_tw_mul_two_cluster {ν : κ → ℝ} (hν : ∀ m, 0 < ν m) {k l : κ} (hkl : k ≠ l)
    (a b c d : Σι) (ha : a.1 = k) (hb : b.1 = k) (hc : c.1 = l) (hd : d.1 = l) :
    ∫ x : EucΞ, (tw ι ν k x * x a * x b) * (tw ι ν l x * x c * x d)
        ∂(baseM fun m => (ν m : WithTop ℝ)) =
      (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) := by
  rcases a with ⟨_, ia⟩; rcases b with ⟨_, ib⟩; rcases c with ⟨_, ic⟩; rcases d with ⟨_, id'⟩
  dsimp only at ha hb hc hd; cases ha; cases hb; cases hc; cases hd
  let fk (z : EuclideanSpace ℝ (ι k)) := convTWeight ι (ν k) z * (z ia * z ib)
  let fl (z : EuclideanSpace ℝ (ι l)) := convTWeight ι (ν l) z * (z ic * z id')
  rw [show (fun x : EucΞ => (tw ι ν k x * x ⟨k, ia⟩ * x ⟨k, ib⟩) *
        (tw ι ν l x * x ⟨l, ic⟩ * x ⟨l, id'⟩)) = fun x => fk (cl ι k x) * fl (cl ι l x) by
      funext x; simp [fk, fl, tw, cl, toEuclideanLin_transpose_eBlock, mul_assoc],
    integral_mul_clusters ι hν hkl (f := fk) (g := fl) (by fun_prop) (by fun_prop)]
  change (∫ x, tw ι ν k x * (cl ι k x ia * cl ι k x ib) ∂_) *
      (∫ x, tw ι ν l x * (cl ι l x ic * cl ι l x id') ∂_) = _
  rw [integral_tw_two_coord_base ι hν k ia ib, integral_tw_two_coord_base ι hν l ic id']
  congr 1 <;> [by_cases h : ia = ib <;> simp [h]; by_cases h : ic = id' <;> simp [h]]

/-- Closed-form weighted four-coordinate moment under the base convolution-$t$ measure. -/
theorem integral_four_base_coord {ν : κ → ℝ} (hν : ∀ m, 2 < ν m) (p₁ q₁ p₂ q₂ : Σι) :
    ∫ x : EucΞ,
        (clusterWeight ι ν p₁.1 x * x p₁ * x q₁) * (clusterWeight ι ν p₂.1 x * x p₂ * x q₂)
        ∂(baseM fun m => (ν m : WithTop ℝ)) =
      if p₁.1 = p₂.1 then
        fisherPhi ι ν p₁.1 * (fisherJBullet ι ν p₁.1 q₁ q₂ * (if p₁ = p₂ then 1 else 0) +
          (if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0) + (if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0))
      else (if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0) + (if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0) := by
  have hν0 : ∀ m, 0 < ν m := fun m => by linarith [hν m]
  by_cases hkl : p₁.1 = p₂.1
  · simp only [hkl, ↓reduceIte, fisherJBullet_apply]
    rcases p₁ with ⟨k, i₁⟩; rcases p₂ with ⟨k', i₂⟩; dsimp only at hkl; cases hkl
    have hmk {m : κ} (a b : ι m) : (⟨m, a⟩ : Σι) = ⟨m, b⟩ ↔ a = b :=
      ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, congrArg _⟩
    by_cases hqk : q₁.1 = k ∧ q₂.1 = k
    · rcases q₁ with ⟨_, j₁⟩; rcases q₂ with ⟨_, j₂⟩; dsimp only at hqk; cases hqk.1; cases hqk.2
      rw [show (fun x : EucΞ => (tw ι ν k x * x ⟨k, i₁⟩ * x ⟨k, j₁⟩) *
            (tw ι ν k x * x ⟨k, i₂⟩ * x ⟨k, j₂⟩)) = fun x => tw ι ν k x ^ 2 *
            (cl ι k x i₁ * cl ι k x j₁ * cl ι k x i₂ * cl ι k x j₂) by
          funext x; simp [cl, toEuclideanLin_transpose_eBlock]; ring,
        (moment_tWeight_sq_mul_four_coord ι hν0 k i₁ j₁ i₂ j₂).2]
      simp only [hmk, ↓reduceIte]; congr 1
      (by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]); ring
    · by_cases hqq : q₁.1 = q₂.1
      · rcases q₁ with ⟨l, j₁⟩; rcases q₂ with ⟨l', j₂⟩; dsimp only at hqk hqq; cases hqq
        have hlk : l ≠ k := fun h => hqk ⟨h, h⟩
        let f1 (z : EuclideanSpace ℝ (ι k)) := convTWeight ι (ν k) z ^ 2 * (z i₁ * z i₂)
        let f2 (z : EuclideanSpace ℝ (ι l)) := z j₁ * z j₂
        rw [show (fun x : EucΞ => (tw ι ν k x * x ⟨k, i₁⟩ * x ⟨l, j₁⟩) *
              (tw ι ν k x * x ⟨k, i₂⟩ * x ⟨l, j₂⟩)) = fun x => f1 (cl ι k x) * f2 (cl ι l x) by
            funext x; simp [f1, f2, tw, cl, toEuclideanLin_transpose_eBlock]; ring,
          integral_mul_clusters ι hν0 hlk.symm (f := f1) (g := f2) (by fun_prop) (by fun_prop)]
        have g1 := (moment_tWeight_rpow_two_coord ι hν0 k (p := 4) (by linarith [hν0 k])
          (by linarith [hν0 k]) i₁ i₂).2
        have g2 := (moment_tWeight_rpow_two_coord ι hν0 l (p := 0) (by linarith [hν0 l])
          (by linarith [hν l]) j₁ j₂).2
        simp only [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast, zero_div,
          Real.rpow_zero, one_mul, zetaPQ_four_two (hν0 k), ← fisherPhi_def ι ν k,
          zetaPQ_zero_two (hν l)] at g1 g2
        change (∫ x, f1 (cl ι k x) ∂_) * (∫ x, f2 (cl ι l x) ∂_) = _
        have hne (a : ι k) (b : ι l) : (⟨k, a⟩ : Σι) ≠ ⟨l, b⟩ :=
          fun g => hlk (congrArg Sigma.fst g).symm
        rw [g1, g2]; by_cases hii : i₁ = i₂ <;> by_cases hjj : j₁ = j₂ <;>
          simp [hmk, hlk, hii, hjj, hne, fun a b => (hne a b).symm]
      · have hne_q : (q₁ = q₂) ↔ False := ⟨fun h => hqq (congrArg Sigma.fst h), False.elim⟩
        have hf1 : ¬((⟨k, i₁⟩ : Σι) = q₁ ∧ (⟨k, i₂⟩ : Σι) = q₂) :=
          fun g => hqq (by rw [← congrArg Sigma.fst g.1, ← congrArg Sigma.fst g.2])
        have hf2 : ¬((⟨k, i₁⟩ : Σι) = q₂ ∧ q₁ = ⟨k, i₂⟩) :=
          fun g => hqq (by rw [← congrArg Sigma.fst g.1, congrArg Sigma.fst g.2])
        simp only [hne_q, hf1, hf2, ↓reduceIte, zero_mul, add_zero, mul_zero]
        by_cases h1 : q₁.1 = k
        · exact integral_singleCluster_odd_four ι hν0 k k q₂.1 ⟨k, i₁⟩ q₁ ⟨k, i₂⟩ q₂
            (by simp [h1, (show q₂.1 ≠ k from fun h => hqq (h1.trans h.symm)).symm])
            (integrable_baseCluster_four_general ι hν ⟨k, i₁⟩ q₁ ⟨k, i₂⟩ q₂)
        · exact integral_singleCluster_odd_four ι hν0 k k q₁.1 ⟨k, i₁⟩ q₁ ⟨k, i₂⟩ q₂
            (by simp [Ne.symm h1, Ne.symm hqq])
            (integrable_baseCluster_four_general ι hν ⟨k, i₁⟩ q₁ ⟨k, i₂⟩ q₂)
  · simp only [hkl, ↓reduceIte]
    by_cases h1 : q₁.1 = p₁.1 ∧ q₂.1 = p₂.1
    · have hf2 : ¬(p₁ = q₂ ∧ q₁ = p₂) := fun g => hkl ((congrArg Sigma.fst g.1).trans h1.2)
      simp only [hf2, ↓reduceIte, add_zero]
      exact (integral_tw_mul_two_cluster ι hν0 hkl p₁ q₁ p₂ q₂ rfl h1.1 rfl h1.2).trans (by
        by_cases a : p₁ = q₁ <;> by_cases b : p₂ = q₂ <;> simp [a, b])
    · by_cases h2 : q₁.1 = p₂.1 ∧ q₂.1 = p₁.1
      · have hf1 : ¬(p₁ = q₁ ∧ p₂ = q₂) := fun g => hkl ((congrArg Sigma.fst g.1).trans h2.1)
        simp only [hf1, ↓reduceIte, zero_add]
        rw [show (fun x : EucΞ => (tw ι ν p₁.1 x * x p₁ * x q₁) * (tw ι ν p₂.1 x * x p₂ * x q₂)) =
              fun x => (tw ι ν p₁.1 x * x p₁ * x q₂) * (tw ι ν p₂.1 x * x p₂ * x q₁) by
            funext x; ring]
        exact (integral_tw_mul_two_cluster ι hν0 hkl p₁ q₂ p₂ q₁ rfl h2.2 rfl h2.1).trans (by
          by_cases a : p₁ = q₂ <;> by_cases b : q₁ = p₂ <;> simp [a, b, eq_comm])
      · have hf1 : ¬(p₁ = q₁ ∧ p₂ = q₂) :=
          fun g => h1 ⟨(congrArg Sigma.fst g.1).symm, (congrArg Sigma.fst g.2).symm⟩
        have hf2 : ¬(p₁ = q₂ ∧ q₁ = p₂) :=
          fun g => h2 ⟨congrArg Sigma.fst g.2, (congrArg Sigma.fst g.1).symm⟩
        simp only [hf1, hf2, ↓reduceIte, add_zero]
        obtain ⟨m, hm⟩ : ∃ m : κ, (if p₁.1 = m then (-1 : ℝ) else 1) *
            (if q₁.1 = m then -1 else 1) * (if p₂.1 = m then -1 else 1) *
            (if q₂.1 = m then -1 else 1) = -1 := by
          have hk0 : p₂.1 ≠ p₁.1 := fun e => hkl e.symm
          by_cases ha : q₁.1 = p₁.1 <;> by_cases hb : q₂.1 = p₁.1
          · exact ⟨p₁.1, by simp [ha, hb, hk0]⟩
          · have hq12 : q₁.1 ≠ q₂.1 := fun e => hb (e.symm.trans ha)
            have hp2q2 : p₂.1 ≠ q₂.1 := fun e => h1 ⟨ha, e.symm⟩
            exact ⟨q₂.1, by simp [Ne.symm hb, hq12, hp2q2]⟩
          · have hq21 : q₂.1 ≠ q₁.1 := fun e => ha (e.symm.trans hb)
            have hp2q1 : p₂.1 ≠ q₁.1 := fun e => h2 ⟨e.symm, hb⟩
            exact ⟨q₁.1, by simp [Ne.symm ha, hq21, hp2q1]⟩
          · exact ⟨p₁.1, by simp [ha, hb, hk0]⟩
        exact integral_singleCluster_odd_four ι hν0 p₁.1 p₂.1 m p₁ q₁ p₂ q₂ hm
          (integrable_baseCluster_four_general ι hν p₁ q₁ p₂ q₂)

private lemma baseScoreXi_vec_apply (ν : κ → ℝ) (x : EucΞ) (q p : Σι) :
    (baseScoreXi ι ν x).vec (q, p) = tw ι ν p.1 x * x p * x q - if p = q then 1 else 0 := by
  simp only [Matrix.vec, baseScoreXi, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, baseEk_apply, Matrix.one_apply]
  congr 1; rw [Finset.sum_eq_single p.1 (fun k _ hkp => by simp [Ne.symm hkp]) (by simp)]
  simp only [↓reduceIte]; ring

private lemma baseScoreXi_outer_int {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) :
    Integrable (fun x => Matrix.vecMulVec (baseScoreXi ι ν x).vec (baseScoreXi ι ν x).vec)
        (baseM fun k => (ν k : WithTop ℝ)) ∧
      ∫ x, Matrix.vecMulVec (baseScoreXi ι ν x).vec (baseScoreXi ι ν x).vec
          ∂(baseM fun k => (ν k : WithTop ℝ)) = fisherXiMatrix ι 1 ν := by
  have hν1 : ∀ k, 1 < ν k := fun k => one_lt_two.trans (hν k)
  have hν0 : ∀ k, 0 < ν k := fun k => zero_lt_one.trans (hν1 k)
  have := isProbabilityMeasure_convTBaseMeasure ι (fun k => WithTop.coe_pos.mpr (hν0 k))
  let S (x : EucΞ) (u : Σι × Σι) := tw ι ν u.2.1 x * x u.2 * x u.1
  have hS_int (u : Σι × Σι) : Integrable (fun x => S x u) (baseM fun k => (ν k : WithTop ℝ)) :=
    (integrable_bdd_mul_real (by fun_prop) (fun x => abs_tw_coord ι hν0 u.2 x)
      (by simpa only [toEuclideanLin_transpose_eBlock] using
        integrable_coord_base ι hν0 (hν1 u.1.1) u.1.2)).congr
      (Filter.Eventually.of_forall fun x => by simp [S, mul_assoc])
  have hS_eq (u : Σι × Σι) :
      ∫ x, S x u ∂(baseM fun k => (ν k : WithTop ℝ)) = (1 : MatΞ).vec u := by
    have h0 := (integral_matrix_vec (baseScoreXi_int ι hν1).1).2
    rw [(baseScoreXi_int ι hν1).2, Matrix.vec_zero] at h0
    have hu := congrFun h0 u; rw [eval_integral (integrable_pi_iff.mp
      (integral_matrix_vec (baseScoreXi_int ι hν1).1).1) u] at hu
    have heq : (fun x : EucΞ => (baseScoreXi ι ν x).vec u) = fun x => S x u - (1 : MatΞ).vec u :=
      funext fun x => by rcases u with ⟨q, p⟩; simpa [S, Matrix.vec, Matrix.one_apply] using
        baseScoreXi_vec_apply ι ν x q p
    rw [heq, integral_sub (hS_int u) (integrable_const _), integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hu
    exact sub_eq_zero.mp hu.symm
  have hent (u v : Σι × Σι) :
      Integrable (fun x => Matrix.vecMulVec (baseScoreXi ι ν x).vec
          (baseScoreXi ι ν x).vec u v) (baseM fun k => (ν k : WithTop ℝ)) ∧
        ∫ x, Matrix.vecMulVec (baseScoreXi ι ν x).vec (baseScoreXi ι ν x).vec u v
            ∂(baseM fun k => (ν k : WithTop ℝ)) =
          (∫ x, S x u * S x v ∂(baseM fun k => (ν k : WithTop ℝ))) -
            (1 : MatΞ).vec u * (1 : MatΞ).vec v := by
    rcases u with ⟨q₁, p₁⟩; rcases v with ⟨q₂, p₂⟩
    have heq : (fun x => Matrix.vecMulVec (baseScoreXi ι ν x).vec (baseScoreXi ι ν x).vec
          (q₁, p₁) (q₂, p₂)) = fun x => (S x (q₁, p₁) * S x (q₂, p₂) -
          S x (q₁, p₁) * (1 : MatΞ).vec (q₂, p₂)) - (1 : MatΞ).vec (q₁, p₁) * S x (q₂, p₂) +
          (1 : MatΞ).vec (q₁, p₁) * (1 : MatΞ).vec (q₂, p₂) := funext fun x => by
      rw [Matrix.vecMulVec_apply, baseScoreXi_vec_apply, baseScoreXi_vec_apply]
      simp only [S, Matrix.vec, Matrix.one_apply]; ring
    have h4 := integrable_baseCluster_four_general ι hν p₁ q₁ p₂ q₂
    have ha : Integrable (fun x => S x (q₁, p₁) * S x (q₂, p₂) -
        S x (q₁, p₁) * (1 : MatΞ).vec (q₂, p₂)) (baseM fun k => (ν k : WithTop ℝ)) :=
      h4.sub ((hS_int (q₁, p₁)).mul_const ((1 : MatΞ).vec (q₂, p₂)))
    have hb : Integrable (fun x => (S x (q₁, p₁) * S x (q₂, p₂) -
        S x (q₁, p₁) * (1 : MatΞ).vec (q₂, p₂)) - (1 : MatΞ).vec (q₁, p₁) * S x (q₂, p₂))
        (baseM fun k => (ν k : WithTop ℝ)) :=
      ha.sub ((hS_int (q₂, p₂)).const_mul ((1 : MatΞ).vec (q₁, p₁)))
    refine ⟨by rw [heq]; exact hb.add (integrable_const _), ?_⟩
    rw [heq, integral_add hb (integrable_const _), integral_sub ha ((hS_int (q₂, p₂)).const_mul _),
      integral_sub h4 ((hS_int (q₁, p₁)).mul_const _), integral_mul_const, integral_const_mul,
      integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      hS_eq (q₁, p₁), hS_eq (q₂, p₂)]; ring
  have hint := integrable_matrix_iff.mpr fun u v => (hent u v).1; refine ⟨hint, ?_⟩
  ext ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
  rw [integral_matrix_apply hint (q₁, p₁) (q₂, p₂), (hent (q₁, p₁) (q₂, p₂)).2]
  dsimp only [S]; rw [integral_four_base_coord ι hν p₁ q₁ p₂ q₂, fisherXiMatrix_one_apply]
  have h11 : (1 : MatΞ).vec (q₁, p₁) * (1 : MatΞ).vec (q₂, p₂) =
      if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0 := by
    by_cases a : p₁ = q₁ <;> by_cases b : p₂ = q₂ <;> simp [Matrix.vec, Matrix.one_apply, a, b]
  rw [h11]; by_cases hp : p₁.1 = p₂.1 <;> simp only [hp, ↓reduceIte] <;> ring

private lemma scoreXi_outer_int (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 2 < ν k) :
    Integrable (fun y => Matrix.vecMulVec (scoreXi ι μ Ξ ν y).vec (scoreXi ι μ Ξ ν y).vec)
        (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) ∧
      ∫ y, Matrix.vecMulVec (scoreXi ι μ Ξ ν y).vec (scoreXi ι μ Ξ ν y).vec
          ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = fisherXiMatrix ι Ξ ν := by
  have hlr := integral_matrix_mul_lr ((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ) ((1 : MatΞ) ⊗ₖ Ξ⁻¹)
    (baseScoreXi_outer_int ι hν).1
  rw [integrable_convTMeasure_iff ι μ hΞ, integral_convTMeasure_eq ι μ hΞ]
  simp_rw [scoreXi_affineEquiv ι μ hΞ ν, vecMulVec_kronecker_one_left Ξ⁻¹ᵀ,
    Matrix.transpose_transpose]
  exact ⟨hlr.1, by rw [hlr.2, (baseScoreXi_outer_int ι hν).2, kronecker_one_left_fisherXiMatrix]⟩

/-- Integrability of `vec(scoreXi y) ⊗ vec(scoreXi y)` under `convTMeasure`. -/
theorem integrable_vecMulVec_vec_scoreXi (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) :
    Integrable (fun y => Matrix.vecMulVec (scoreXi ι μ Ξ ν y).vec (scoreXi ι μ Ξ ν y).vec)
      (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) := (scoreXi_outer_int ι μ hΞ hν).1
/-- Closed-form unstructured scale Fisher block
$\mathbb{E}[\mathrm{vec}(\nabla_{\tilde{\Xi}})\,\mathrm{vec}(\nabla_{\tilde{\Xi}})'] =
\mathcal{I}_{\tilde{\Xi}}$. -/
theorem integral_vecMulVec_vec_scoreXi_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) :
    ∫ y, Matrix.vecMulVec (scoreXi ι μ Ξ ν y).vec (scoreXi ι μ Ξ ν y).vec
      ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) =
      fisherXiMatrix ι Ξ ν := (scoreXi_outer_int ι μ hΞ hν).2

end FisherBlocks

end Papers.arxiv_2404_00864

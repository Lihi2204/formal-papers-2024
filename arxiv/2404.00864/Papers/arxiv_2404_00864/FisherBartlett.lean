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

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2404_00864.FisherInformation
public import Papers.arxiv_2404_00864.JacobianIdentified

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Expected Negative Hessians, Bartlett Identity, and Identified Scale Congruence

Formalizes the expected negative Hessian identities and Bartlett equality
$\mathcal{I} = \mathcal{J}$ of Theorem `thm:ExpecScoreHess` (`Convolt.tex` Section 3.2,
lines 1019–1063; Appendix lines 2497–2600), the identified congruence
$\mathcal{I}_{\Xi} = M_{\Xi}^{+\prime} \mathcal{I}_{\tilde{\Xi}} M_{\Xi}^+$, and the rank
deficiency of the unstructured scale Fisher matrix (`Convolt.tex` lines 1103–1113) under standard
Lean axioms.

## Main declarations
* Expected negative Hessians and Bartlett equality: `integral_hessMuMu_eq`,
  `integral_hessMuXiMatrix_eq_zero`, `integral_deriv_scoreMu_nu_eq_zero`,
  `integral_hessXiXiMatrix_eq`, `integral_hessXiNuMatrix_eq`, `integral_deriv_scoreNu_nu_eq`.
* Identified scale congruence and rank deficiency: `jacobian_invariant_fisherXiMatrix`,
  `fisherXi_identified_congruence`, `hessXiXi_expected_identified_congruence`,
  `fisherXiNu_identified_congruence`, `det_fisherXiMatrix_eq_zero_of_two_le_card`,
  `rank_fisherXiMatrix_lt_of_two_le_card`.

## Implementation notes
* Bartlett equality $\mathcal{I} = \mathcal{J}$ holds for the repaired Hessians (`hessMuXiMatrix`,
  `hasDerivAt_scoreMu_nu`, `hessXiXiMatrix`) from `ScoreHessian.lean` (`Convolt.tex` lines
  987–990 and sign cancellation claim at line 2554).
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
local notation "MΞ" => identifiedJacobianMatrix ι
local notation "Πsym" => xiDiagSymmProjMatrix ι
local notation "vecΞ" => Matrix.vecLinearEquiv ℝ ((k : κ) × ι k) ((k : κ) × ι k)

private abbrev cl (k : κ) (x : EucΞ) := (eBlock (ι := ι) k)ᵀ.toEuclideanLin x
private abbrev tw (ν : κ → ℝ) (k : κ) (x : EucΞ) := convTWeight ι (ν k) (cl ι k x)
private lemma tw_neg (ν : κ → ℝ) (k : κ) (x : EucΞ) : tw ι ν k (-x) = tw ι ν k x := by
  simp only [tw, cl, map_neg, convTWeight_def, norm_neg]
private lemma abs_tw_coord {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (w : Σι) (x : EucΞ) :
    |tw ι ν w.1 x * x w| ≤ (ν w.1 + Fintype.card (ι w.1)) / (2 * √(ν w.1)) := by
  rcases w with ⟨k, i⟩
  simpa [tw, cl, toEuclideanLin_transpose_eBlock] using
    convTWeight_mul_abs_coord_le ι (hν k) (cl ι k x) i

/-! ### 3. Expected Negative Hessians and Bartlett Equality $\mathcal{I} = \mathcal{J}$ -/

omit [Fintype κ] [DecidableEq κ] [∀ k, DecidableEq (ι k)] in
private lemma two_div_mul_fisherPhi {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) (k : κ) :
    (2 / (ν k + Fintype.card (ι k))) * fisherPhi ι ν k = 1 - fisherPhi ι ν k := by
  have hk := hν k; have h1 : ν k + Fintype.card (ι k) ≠ 0 := by positivity
  have h2 : ν k + Fintype.card (ι k) + 2 ≠ 0 := by positivity
  rw [fisherPhi_def]; field_simp [h1, h2]; ring
private lemma eBlock_vecMulVec_eBlock_apply (k : κ) (x : EucΞ) (p q : Σι) :
    (eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp (cl ι k x).ofLp *
      (eBlock (ι := ι) k)ᵀ) p q = if p.1 = k ∧ q.1 = k then x p * x q else 0 := by
  rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩
  simp only [Matrix.mul_apply, eBlock_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
  by_cases ha : a = k <;> by_cases hb : b = k
  · subst ha; subst hb; simp only [and_self, ↓reduceIte]
    rw [Finset.sum_eq_single j (fun _ _ hr => by
      simp [Sigma.mk.injEq, heq_eq_eq, hr.symm]) (by simp),
      Finset.sum_eq_single i (fun _ _ hr => by
        simp [Sigma.mk.injEq, heq_eq_eq, hr.symm]) (by simp)]
    simp [cl, toEuclideanLin_transpose_eBlock]
  · simp [ha, hb, show ∀ r : ι k, (⟨b, j⟩ : Σι) ≠ ⟨k, r⟩ from fun r e => hb (congrArg Sigma.fst e)]
  · simp [ha, show ∀ r : ι k, (⟨a, i⟩ : Σι) ≠ ⟨k, r⟩ from fun r e => ha (congrArg Sigma.fst e)]
  · simp [ha, show ∀ r : ι k, (⟨a, i⟩ : Σι) ≠ ⟨k, r⟩ from fun r e => ha (congrArg Sigma.fst e)]

private lemma hessMuMu_affineEquiv (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) (ν : κ → ℝ)
    (x : EucΞ) :
    hessMuMu ι μ Ξ ν (convTAffineEquiv ι μ hΞ x) = Ξ⁻¹ᵀ * (∑ k : κ,
      ((2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
        (eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp (cl ι k x).ofLp *
          (eBlock (ι := ι) k)ᵀ) - tw ι ν k x • JBlock (ι := ι) k)) * Ξ⁻¹ := by
  rw [hessMuMu_def, Matrix.mul_sum, Matrix.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
  rw [convTClusterResponse_affineEquiv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]

private lemma baseHessMuMu_int {ν : κ → ℝ} (hν : ∀ k, 0 < ν k) :
    Integrable (fun x : EucΞ => ∑ k : κ, ((2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
        (eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp (cl ι k x).ofLp *
          (eBlock (ι := ι) k)ᵀ) - tw ι ν k x • JBlock (ι := ι) k))
        (baseM fun k => (ν k : WithTop ℝ)) ∧
      ∫ x : EucΞ, (∑ k : κ, ((2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
        (eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp (cl ι k x).ofLp *
          (eBlock (ι := ι) k)ᵀ) - tw ι ν k x • JBlock (ι := ι) k))
          ∂(baseM fun k => (ν k : WithTop ℝ)) =
        -∑ k : κ, fisherPhi ι ν k • JBlock (ι := ι) k := by
  have hk (k : κ) :
      Integrable (fun x : EucΞ => (2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
        (eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp (cl ι k x).ofLp *
          (eBlock (ι := ι) k)ᵀ) - tw ι ν k x • JBlock (ι := ι) k)
        (baseM fun j => (ν j : WithTop ℝ)) ∧
      ∫ x : EucΞ, ((2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
        (eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp (cl ι k x).ofLp *
          (eBlock (ι := ι) k)ᵀ) - tw ι ν k x • JBlock (ι := ι) k)
          ∂(baseM fun j => (ν j : WithTop ℝ)) = -fisherPhi ι ν k • JBlock (ι := ι) k := by
    let A (x : EucΞ) := (2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
      (eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp (cl ι k x).ofLp *
        (eBlock (ι := ι) k)ᵀ)
    have hA_ent (p q : Σι) :
        Integrable (fun x => A x p q) (baseM fun j => (ν j : WithTop ℝ)) ∧
          ∫ x, A x p q ∂(baseM fun j => (ν j : WithTop ℝ)) =
            ((1 - fisherPhi ι ν k) • JBlock (ι := ι) k) p q := by
      rcases p with ⟨a, i⟩; rcases q with ⟨b, j⟩
      by_cases hab : a = k ∧ b = k
      · obtain ⟨ha, hb⟩ := hab; subst a; subst b
        have hm := moment_tWeight_rpow_two_coord ι hν k (p := 4) (by linarith [hν k])
          (by linarith [hν k]) i j
        simp only [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast,
          zetaPQ_four_two (hν k), ← fisherPhi_def ι ν k] at hm
        have hfun : (fun x => A x ⟨k, i⟩ ⟨k, j⟩) = fun x => (2 / (ν k + Fintype.card (ι k))) *
            (tw ι ν k x ^ 2 * (cl ι k x i * cl ι k x j)) := funext fun x => by
          dsimp only [A]; rw [Matrix.smul_apply, smul_eq_mul, eBlock_vecMulVec_eBlock_apply]
          simp [cl, toEuclideanLin_transpose_eBlock]; ring
        refine ⟨by rw [hfun]; exact hm.1.const_mul _, ?_⟩
        rw [hfun, integral_const_mul, hm.2, ← mul_assoc, two_div_mul_fisherPhi ι hν k]
        by_cases hij : i = j <;> simp [JBlock_apply, hij]
      · have hz (x : EucΞ) : A x ⟨a, i⟩ ⟨b, j⟩ = 0 := by
          dsimp only [A]; rw [Matrix.smul_apply, smul_eq_mul, eBlock_vecMulVec_eBlock_apply]
          simp [hab]
        refine ⟨by simp_rw [hz]; exact integrable_zero _ _ _, ?_⟩
        simp_rw [hz, integral_zero, Matrix.smul_apply, smul_eq_mul]
        by_cases hne : (⟨a, i⟩ : Σι) = ⟨b, j⟩
        · have : a ≠ k := fun h => hab ⟨h, h ▸ congrArg Sigma.fst hne.symm⟩
          simp [JBlock_apply, this]
        · simp [JBlock_apply, hne]
    have hA_int := integrable_matrix_iff.mpr fun p q => (hA_ent p q).1
    have hB_int := (moment_tWeight_base ι hν k).1.smul_const (JBlock (ι := ι) k)
    refine ⟨hA_int.sub hB_int, ?_⟩
    rw [integral_sub hA_int hB_int, integral_smul_const, (moment_tWeight_base ι hν k).2, one_smul]
    have hA_eq : ∫ x, A x ∂(baseM fun j => (ν j : WithTop ℝ)) =
        (1 - fisherPhi ι ν k) • JBlock (ι := ι) k :=
      Matrix.ext fun p q => (integral_matrix_apply hA_int p q).trans (hA_ent p q).2
    rw [hA_eq]; nth_rw 2 [← one_smul ℝ (JBlock (ι := ι) k)]; rw [← sub_smul]; simp
  refine ⟨integrable_finsetSum _ fun k _ => (hk k).1, ?_⟩
  rw [integral_finsetSum _ fun k _ => (hk k).1]
  simp_rw [fun k => (hk k).2, neg_smul, Finset.sum_neg_distrib]

/-- Integrability of `hessMuMu` under `convTMeasure` when `∀ k, 0 < ν k`. -/
theorem integrable_hessMuMu (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 0 < ν k) :
    Integrable (hessMuMu ι μ Ξ ν) (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) := by
  rw [integrable_convTMeasure_iff ι μ hΞ]; simp_rw [hessMuMu_affineEquiv ι μ hΞ ν]
  exact (integral_matrix_mul_lr Ξ⁻¹ᵀ Ξ⁻¹ (baseHessMuMu_int ι hν).1).1
/-- Bartlett equality for the location block: $-\mathbb{E}[\nabla_{\mu\mu'}] = \mathcal{I}_\mu$. -/
theorem integral_hessMuMu_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 0 < ν k) : -∫ y, hessMuMu ι μ Ξ ν y
      ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = fisherMuMatrix ι Ξ ν := by
  have hlr := integral_matrix_mul_lr Ξ⁻¹ᵀ Ξ⁻¹ (baseHessMuMu_int ι hν).1
  rw [integral_convTMeasure_eq ι μ hΞ]; simp_rw [hessMuMu_affineEquiv ι μ hΞ ν]
  rw [hlr.2, (baseHessMuMu_int ι hν).2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, fisherMuMatrix_def,
    Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma baseEk_eq (x : EucΞ) (k : κ) :
    baseEk ι x k = eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp x.ofLp := by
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
  · simp only [hak, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun i _ => ?_
    simp [show (⟨a, r⟩ : Σι) ≠ ⟨k, i⟩ from fun h => hak (congrArg Sigma.fst h)]

private lemma hessMuXiMatrix_affineEquiv (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) (ν : κ → ℝ)
    (x : EucΞ) :
    hessMuXiMatrix ι μ Ξ ν (convTAffineEquiv ι μ hΞ x) =
      ∑ k : κ,
        let uk := (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k x)
        let Mk := Ξ⁻¹ᵀ * baseEk ι x k
        (-tw ι ν k x • ((Matrix.replicateRow Unit (cl ι k x).ofLp * (eBlock (ι := ι) k)ᵀ * Ξ⁻¹)
              ⊗ₖ Ξ⁻¹ᵀ) * Matrix.kroneckerComm ℝ Σι Σι +
          (2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
            Matrix.vecMulVec (Matrix.replicateCol Unit uk.ofLp).vec Mk.vec -
          tw ι ν k x • (Matrix.replicateRow Unit x.ofLp ⊗ₖ (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹))) := by
  have hEk (k : κ) :
      baseEk ι x k = eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp x.ofLp :=
    baseEk_eq ι x k
  rw [hessMuXiMatrix_def]; refine Finset.sum_congr rfl fun k _ => ?_; dsimp only
  rw [convTResponse_affineEquiv, convTClusterResponse_affineEquiv, hEk k]
  simp only [tw, cl, Matrix.mul_assoc]

/-- Integrability of `hessMuXiMatrix` under `convTMeasure` when `∀ k, 1 < ν k`. -/
theorem integrable_hessMuXiMatrix (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 1 < ν k) :
    Integrable (hessMuXiMatrix ι μ Ξ ν) (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) := by
  have hν0 : ∀ k, 0 < ν k := fun k => zero_lt_one.trans (hν k)
  have htw_x (k : κ) (q : Σι) :
      Integrable (fun x : EucΞ => tw ι ν k x * x q) (baseM fun j => (ν j : WithTop ℝ)) :=
    integrable_bdd_mul_real (by fun_prop) (fun x =>
      (abs_of_pos (convTWeight_pos ι (hν0 k) _)).symm ▸ convTWeight_le ι (hν0 k) _)
      (by rcases q with ⟨b, j⟩; simpa only [toEuclideanLin_transpose_eBlock] using
        integrable_coord_base ι hν0 (hν b) j)
  rw [integrable_convTMeasure_iff ι μ hΞ]; simp_rw [hessMuXiMatrix_affineEquiv ι μ hΞ ν]
  refine integrable_finsetSum _ fun k _ => integrable_matrix_iff.mpr fun ⟨_, r⟩ ⟨q, p⟩ => ?_
  have h1 : Integrable (fun x : EucΞ => (-tw ι ν k x • ((Matrix.replicateRow Unit (cl ι k x).ofLp *
        (eBlock (ι := ι) k)ᵀ * Ξ⁻¹) ⊗ₖ Ξ⁻¹ᵀ) *
      Matrix.kroneckerComm ℝ Σι Σι) ((), r) (q, p)) (baseM fun j => (ν j : WithTop ℝ)) := by
    let R := (eBlock (ι := ι) k)ᵀ * Ξ⁻¹
    have heq : (fun x : EucΞ => (-tw ι ν k x • ((Matrix.replicateRow Unit (cl ι k x).ofLp *
          (eBlock (ι := ι) k)ᵀ * Ξ⁻¹) ⊗ₖ Ξ⁻¹ᵀ) *
        Matrix.kroneckerComm ℝ Σι Σι) ((), r) (q, p)) = fun x =>
        ∑ i : ι k, (-Ξ⁻¹ᵀ r q * R i p) * (tw ι ν k x * x ⟨k, i⟩) := funext fun x => by
      rw [neg_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_kroneckerComm, Matrix.submatrix_apply,
        id_eq, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kroneckerMap_apply,
        Matrix.mul_assoc (Matrix.replicateRow _ _)]
      change -(tw ι ν k x * ((Matrix.replicateRow Unit (cl ι k x).ofLp * R) () p * Ξ⁻¹ᵀ r q)) = _
      simp only [Matrix.mul_apply, Matrix.replicateRow_apply, toEuclideanLin_transpose_eBlock,
        WithLp.ofLp_toLp, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq]; exact integrable_finsetSum _ fun i _ => (htw_x k ⟨k, i⟩).const_mul _
  have h2 : Integrable (fun x : EucΞ => ((2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
        Matrix.vecMulVec (Matrix.replicateCol Unit
          ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k x)).ofLp).vec
          (Ξ⁻¹ᵀ * baseEk ι x k).vec) ((), r) (q, p)) (baseM fun j => (ν j : WithTop ℝ)) := by
    let M := Ξ⁻¹ᵀ * eBlock (ι := ι) k
    have heq : (fun x : EucΞ => ((2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
          Matrix.vecMulVec (Matrix.replicateCol Unit (M.toEuclideanLin (cl ι k x)).ofLp).vec
            (Ξ⁻¹ᵀ * baseEk ι x k).vec) ((), r) (q, p)) = fun x => ∑ i : ι k, ∑ w : Σι,
          if w.1 = k then ((2 / (ν k + Fintype.card (ι k))) * M r i * Ξ⁻¹ᵀ p w) *
            ((tw ι ν k x * x ⟨k, i⟩ * (tw ι ν k x * x w)) * x q) else 0 := funext fun x => by
      simp_rw [cl, toEuclideanLin_transpose_eBlock]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.vec,
        Matrix.replicateCol_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp, Matrix.mul_apply, baseEk_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w.1 = k
      · simp only [hw, ↓reduceIte]; ring
      · simp [hw]
    rw [heq]; refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun w _ => ?_
    by_cases hw : w.1 = k
    · simp only [hw, ↓reduceIte]
      have hq : Integrable (fun x : EucΞ => x q) (baseM fun j => (ν j : WithTop ℝ)) := by
        simpa only [toEuclideanLin_transpose_eBlock] using integrable_coord_base ι hν0 (hν q.1) q.2
      refine (integrable_bdd_mul_real (by fun_prop) (fun x => (abs_mul _ _).trans_le (mul_le_mul
        (abs_tw_coord ι hν0 ⟨k, i⟩ x) (hw ▸ abs_tw_coord ι hν0 w x)
        (abs_nonneg _) (by have := hν0 k; positivity))) hq).const_mul _
    · simp [hw]
  have h3 : Integrable (fun x : EucΞ => (tw ι ν k x • (Matrix.replicateRow Unit x.ofLp ⊗ₖ
        (Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹))) ((), r) (q, p))
      (baseM fun j => (ν j : WithTop ℝ)) := by
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
      Matrix.replicateRow_apply]
    exact ((htw_x k q).const_mul ((Ξ⁻¹ᵀ * JBlock (ι := ι) k * Ξ⁻¹) r p)).congr
      (Filter.Eventually.of_forall fun _ => by ring)
  exact (h1.add h2).sub h3

/-- Vanishing expected cross-Hessian $-\mathbb{E}[\nabla_{\mu\tilde{\Xi}'}] = 0$. -/
theorem integral_hessMuXiMatrix_eq_zero (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 1 < ν k) :
    -∫ y, hessMuXiMatrix ι μ Ξ ν y ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = 0 := by
  have h_int := (integrable_convTMeasure_iff ι μ hΞ _ _).mp (integrable_hessMuXiMatrix ι μ hΞ hν)
  simp_rw [hessMuXiMatrix_affineEquiv ι μ hΞ ν] at h_int
  rw [neg_eq_zero, integral_convTMeasure_eq ι μ hΞ]; simp_rw [hessMuXiMatrix_affineEquiv ι μ hΞ ν]
  refine integral_eq_zero_of_neg_convTBaseMeasure ι
    (fun k => WithTop.coe_pos.mpr (zero_lt_one.trans (hν k))) h_int fun x => ?_
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
  have hEk : baseEk ι (-x) k = baseEk ι x k := by ext; simp [baseEk_apply]
  have hr1 : Matrix.replicateRow Unit (cl ι k (-x)).ofLp =
      -Matrix.replicateRow Unit (cl ι k x).ofLp := by ext; simp
  have hr2 : Matrix.replicateRow Unit (-x).ofLp = -Matrix.replicateRow Unit x.ofLp := by ext; simp
  have hu : (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k (-x)) =
      -(Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k x) := by simp only [cl, map_neg]
  have hc : Matrix.replicateCol Unit (-(Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k x)).ofLp =
      -Matrix.replicateCol Unit ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k x)).ofLp := by
    ext; simp
  have hv : Matrix.vecMulVec
      (-Matrix.replicateCol Unit ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k x)).ofLp).vec
      (Ξ⁻¹ᵀ * baseEk ι x k).vec = -Matrix.vecMulVec
        (Matrix.replicateCol Unit ((Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k x)).ofLp).vec
        (Ξ⁻¹ᵀ * baseEk ι x k).vec := by ext; simp [Matrix.vecMulVec_apply]
  rw [tw_neg, hEk, hr1, hr2, hu, hc, Matrix.neg_mul, Matrix.neg_mul, neg_kronecker,
    neg_kronecker, hv]
  simp only [smul_neg, neg_smul, neg_neg, Matrix.neg_mul]; abel

private lemma deriv_scoreMu_nu_affineEquiv (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k : κ) (x : EucΞ) :
    deriv (fun t => scoreMu ι μ Ξ (Function.update ν k t) (convTAffineEquiv ι μ hΞ x)) (ν k) =
      ((1 / (ν k + Fintype.card (ι k))) * (tw ι ν k x - tw ι ν k x ^ 2)) •
        (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k x) := by
  rw [(hasDerivAt_scoreMu_nu ι μ Ξ hν k (convTAffineEquiv ι μ hΞ x)).deriv,
    convTClusterResponse_affineEquiv]

/-- Integrability of `deriv (t ↦ scoreMu ... (update ν k t) y) (ν k)` when `∀ j, 0 < ν j`. -/
theorem integrable_deriv_scoreMu_nu (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k : κ) :
    Integrable (fun y => deriv (fun t => scoreMu ι μ Ξ (Function.update ν k t) y) (ν k))
      (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) := by
  have := isProbabilityMeasure_convTBaseMeasure ι (fun j => WithTop.coe_pos.mpr (hν j))
  rw [integrable_convTMeasure_iff ι μ hΞ]; simp_rw [deriv_scoreMu_nu_affineEquiv ι μ hΞ hν k]
  refine integrable_euclideanSpace_iff.mpr fun p => ?_
  have heq : (fun x : EucΞ => (((1 / (ν k + Fintype.card (ι k))) *
      (tw ι ν k x - tw ι ν k x ^ 2)) • (Ξ⁻¹ᵀ * eBlock (ι := ι) k).toEuclideanLin (cl ι k x)) p) =
      fun x => ∑ i : ι k, ((1 / (ν k + Fintype.card (ι k))) *
        (Ξ⁻¹ᵀ * eBlock (ι := ι) k) p i) * ((1 - tw ι ν k x) * (tw ι ν k x * cl ι k x i)) := by
    funext x
    change ((1 / (ν k + Fintype.card (ι k))) * (tw ι ν k x - tw ι ν k x ^ 2)) *
      ∑ i : ι k, (Ξ⁻¹ᵀ * eBlock (ι := ι) k) p i * cl ι k x i = _
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [heq]; refine integrable_finsetSum _ fun i _ => Integrable.of_bound
    (by fun_prop : Measurable _).aestronglyMeasurable
    (|1 / (ν k + Fintype.card (ι k)) * (Ξ⁻¹ᵀ * eBlock (ι := ι) k) p i| *
      ((1 + (ν k + Fintype.card (ι k)) / ν k) * ((ν k + Fintype.card (ι k)) / (2 * √(ν k)))))
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_mul]; refine mul_le_mul ((abs_sub _ _).trans (by
        rw [abs_one, abs_of_pos (convTWeight_pos ι (hν k) _)]
        linarith [convTWeight_le ι (hν k) (cl ι k x)]))
        (by simpa [tw, cl, toEuclideanLin_transpose_eBlock] using
          convTWeight_mul_abs_coord_le ι (hν k) (cl ι k x) i)
        (abs_nonneg _) (by have := hν k; positivity))

/-- Vanishing expected cross-derivative $-\mathbb{E}[\nabla_{\mu\nu_k}] = 0$. -/
theorem integral_deriv_scoreMu_nu_eq_zero (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k : κ) :
    -∫ y, deriv (fun t => scoreMu ι μ Ξ (Function.update ν k t) y) (ν k)
        ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) = 0 := by
  have h_int := (integrable_convTMeasure_iff ι μ hΞ _ _).mp
    (integrable_deriv_scoreMu_nu ι μ hΞ hν k)
  simp_rw [deriv_scoreMu_nu_affineEquiv ι μ hΞ hν k] at h_int
  rw [neg_eq_zero, integral_convTMeasure_eq ι μ hΞ]
  simp_rw [deriv_scoreMu_nu_affineEquiv ι μ hΞ hν k]
  exact integral_eq_zero_of_neg_convTBaseMeasure ι (fun j => WithTop.coe_pos.mpr (hν j)) h_int
    fun x => by simp only [tw_neg, cl, map_neg, smul_neg]

private lemma hessXiXiMatrix_affineEquiv (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) (ν : κ → ℝ)
    (x : EucΞ) :
    hessXiXiMatrix ι μ Ξ ν (convTAffineEquiv ι μ hΞ x) =
      ((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ) *
        ((1 : MatΞ) ⊗ₖ (1 : MatΞ) * Matrix.kroneckerComm ℝ Σι Σι + ∑ k : κ,
          let Bk := baseEk ι x k
          ((2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) • Matrix.vecMulVec Bk.vec Bk.vec -
            tw ι ν k x • ((Bkᵀ ⊗ₖ (1 : MatΞ)) * Matrix.kroneckerComm ℝ Σι Σι +
              Matrix.vecMulVec x.ofLp x.ofLp ⊗ₖ JBlock (ι := ι) k +
              ((1 : MatΞ) ⊗ₖ Bk) * Matrix.kroneckerComm ℝ Σι Σι))) *
        ((1 : MatΞ) ⊗ₖ Ξ⁻¹) := by
  have hEk (k : κ) :
      baseEk ι x k = eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp x.ofLp :=
    baseEk_eq ι x k
  rw [hessXiXiMatrix_def]; dsimp only
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]; congr 1
  · simpa only [Matrix.one_mul, Matrix.mul_one] using
      (kronecker_one_left_conj_K ι Ξ⁻¹ᵀ Ξ⁻¹ 1 1).symm
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [convTResponse_affineEquiv, convTClusterResponse_affineEquiv]
    change _ = ((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ) * ((2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
        Matrix.vecMulVec (baseEk ι x k).vec (baseEk ι x k).vec - tw ι ν k x •
        (((baseEk ι x k)ᵀ ⊗ₖ (1 : MatΞ)) * Matrix.kroneckerComm ℝ Σι Σι +
          Matrix.vecMulVec x.ofLp x.ofLp ⊗ₖ JBlock (ι := ι) k +
          ((1 : MatΞ) ⊗ₖ baseEk ι x k) * Matrix.kroneckerComm ℝ Σι Σι)) * ((1 : MatΞ) ⊗ₖ Ξ⁻¹)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hEk k]; simp only [tw, Matrix.mul_assoc]
    have hv := vecMulVec_kronecker_one_left Ξ⁻¹ᵀ (eBlock (ι := ι) k *
      Matrix.vecMulVec (cl ι k x).ofLp x.ofLp)
    simp only [Matrix.mul_assoc] at hv; rw [hv]; congr 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    congr 1; congr 1
    · congr 1
      · simpa only [Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc] using (kronecker_one_left_conj_K ι Ξ⁻¹ᵀ Ξ⁻¹ (eBlock (ι := ι) k *
            Matrix.vecMulVec (cl ι k x).ofLp x.ofLp)ᵀ 1).symm
      · rw [← Matrix.mul_assoc ((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ), ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul]; simp [Matrix.mul_assoc]
    · simpa only [Matrix.one_mul, Matrix.mul_assoc] using (kronecker_one_left_conj_K ι Ξ⁻¹ᵀ Ξ⁻¹ 1
        (eBlock (ι := ι) k * Matrix.vecMulVec (cl ι k x).ofLp x.ofLp)).symm

private lemma baseHessXiXi_int {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) :
    let K := Matrix.kroneckerComm ℝ Σι Σι
    let F (x : EucΞ) : MatΞ2 := (1 : MatΞ) ⊗ₖ (1 : MatΞ) * K + ∑ k : κ,
      let Bk := baseEk ι x k
      ((2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) • Matrix.vecMulVec Bk.vec Bk.vec -
        tw ι ν k x • ((Bkᵀ ⊗ₖ (1 : MatΞ)) * K +
          Matrix.vecMulVec x.ofLp x.ofLp ⊗ₖ JBlock (ι := ι) k + ((1 : MatΞ) ⊗ₖ Bk) * K))
    Integrable F (baseM fun k => (ν k : WithTop ℝ)) ∧
      ∫ x, F x ∂(baseM fun k => (ν k : WithTop ℝ)) = -fisherXiMatrix ι 1 ν := by
  intro K F
  have hν1 : ∀ k, 1 < ν k := fun k => one_lt_two.trans (hν k)
  have hν0 : ∀ k, 0 < ν k := fun k => zero_lt_one.trans (hν1 k)
  have := isProbabilityMeasure_convTBaseMeasure ι (fun k => WithTop.coe_pos.mpr (hν0 k))
  let T1 (k : κ) (x : EucΞ) : MatΞ2 := (2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k))) •
    Matrix.vecMulVec (baseEk ι x k).vec (baseEk ι x k).vec
  let F24 : MatΞ →ₗ[ℝ] MatΞ2 :=
    { toFun := fun B => ((Bᵀ ⊗ₖ (1 : MatΞ)) + ((1 : MatΞ) ⊗ₖ B)) * K
      map_add' := fun A B => by
        rw [Matrix.transpose_add, Matrix.add_kronecker, Matrix.kronecker_add, add_add_add_comm,
          Matrix.add_mul]
      map_smul' := fun c B => by
        rw [Matrix.transpose_smul, Matrix.smul_kronecker, Matrix.kronecker_smul, ← smul_add,
          Matrix.smul_mul, RingHom.id_apply] }
  let F3 (k : κ) : MatΞ →ₗ[ℝ] MatΞ2 :=
    { toFun := fun B => B ⊗ₖ JBlock (ι := ι) k
      map_add' := fun A B => Matrix.add_kronecker A B _
      map_smul' := fun c B => by rw [Matrix.smul_kronecker, RingHom.id_apply] }
  have hT1_ent (k : κ) (q₁ p₁ q₂ p₂ : Σι) :
      Integrable (fun x => T1 k x (q₁, p₁) (q₂, p₂)) (baseM fun j => (ν j : WithTop ℝ)) ∧
        ∫ x, T1 k x (q₁, p₁) (q₂, p₂) ∂(baseM fun j => (ν j : WithTop ℝ)) =
          if p₁.1 = k ∧ p₂.1 = k then (1 - fisherPhi ι ν k) *
            (fisherJBullet ι ν k q₁ q₂ * (if p₁ = p₂ then 1 else 0) +
              (if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0) +
              (if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0)) else 0 := by
    simp only [T1, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.vec, baseEk_apply]
    by_cases h : p₁.1 = k ∧ p₂.1 = k
    · have heq : (fun x : EucΞ => 2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k)) *
          ((if p₁.1 = k then x p₁ * x q₁ else 0) * (if p₂.1 = k then x p₂ * x q₂ else 0))) =
          fun x => (2 / (ν k + Fintype.card (ι k))) *
            ((tw ι ν p₁.1 x * x p₁ * x q₁) * (tw ι ν p₂.1 x * x p₂ * x q₂)) := by
        funext x; simp only [h.1, h.2, ↓reduceIte]; ring
      rw [heq]; refine ⟨(integrable_baseCluster_four_general ι hν p₁ q₁ p₂ q₂).const_mul _, ?_⟩
      rw [integral_const_mul, integral_four_base_coord ι hν p₁ q₁ p₂ q₂, h.1, h.2]
      simp [two_div_mul_fisherPhi ι hν0 k, ← mul_assoc]
    · have hz : ∀ x : EucΞ, 2 * tw ι ν k x ^ 2 / (ν k + Fintype.card (ι k)) *
          ((if p₁.1 = k then x p₁ * x q₁ else 0) * (if p₂.1 = k then x p₂ * x q₂ else 0)) = 0 :=
        fun x => by by_cases h1 : p₁.1 = k <;> by_cases h2 : p₂.1 = k <;> simp_all
      simp_rw [hz]; exact ⟨integrable_zero _ _ _, by simp [h]⟩
  have hT1_int (k : κ) : Integrable (T1 k) (baseM fun j => (ν j : WithTop ℝ)) :=
    integrable_matrix_iff.mpr fun ⟨q₁, p₁⟩ ⟨q₂, p₂⟩ => (hT1_ent k q₁ p₁ q₂ p₂).1
  have h24 (k : κ) := int_lin F24 (moment_tWeight_baseEk ι hν1 k).1
  have h3 (k : κ) := int_lin (F3 k) (integral_tw_vecMulVec_base ι hν k).1
  have h243 (k : κ) : Integrable (fun x => F24 (tw ι ν k x • baseEk ι x k) +
      F3 k (tw ι ν k x • Matrix.vecMulVec x.ofLp x.ofLp)) (baseM fun j => (ν j : WithTop ℝ)) :=
    (h24 k).1.add (h3 k).1
  have hk_int (k : κ) : Integrable (fun x => T1 k x -
      (F24 (tw ι ν k x • baseEk ι x k) + F3 k (tw ι ν k x • Matrix.vecMulVec x.ofLp x.ofLp)))
      (baseM fun j => (ν j : WithTop ℝ)) := (hT1_int k).sub (h243 k)
  have hF_eq : F = fun x => (1 : MatΞ) ⊗ₖ (1 : MatΞ) * K + ∑ k : κ, (T1 k x -
      (F24 (tw ι ν k x • baseEk ι x k) + F3 k (tw ι ν k x • Matrix.vecMulVec x.ofLp x.ofLp))) := by
    funext x; dsimp only [F]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    simp only [T1, F24, F3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_smul,
      Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mul, smul_add, Matrix.add_mul]
    abel
  have hsum_int : Integrable (fun x => ∑ k : κ, (T1 k x - (F24 (tw ι ν k x • baseEk ι x k) +
      F3 k (tw ι ν k x • Matrix.vecMulVec x.ofLp x.ofLp)))) (baseM fun j => (ν j : WithTop ℝ)) :=
    integrable_finsetSum _ fun k _ => hk_int k
  refine ⟨by rw [hF_eq]; exact (integrable_const _).add hsum_int, ?_⟩
  rw [hF_eq, integral_add (integrable_const _) hsum_int, integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_smul, integral_finsetSum _ fun k _ => hk_int k]
  have hk_eq (k : κ) : ∫ x, T1 k x -
        (F24 (tw ι ν k x • baseEk ι x k) + F3 k (tw ι ν k x • Matrix.vecMulVec x.ofLp x.ofLp))
          ∂(baseM fun j => (ν j : WithTop ℝ)) =
      (∫ x, T1 k x ∂(baseM fun j => (ν j : WithTop ℝ))) -
        (((JBlock (ι := ι) k ⊗ₖ 1) + (1 ⊗ₖ JBlock (ι := ι) k)) * K +
          fisherJBullet ι ν k ⊗ₖ JBlock (ι := ι) k) := by
    rw [integral_sub (hT1_int k) (h243 k), integral_add (h24 k).1 (h3 k).1,
      (h24 k).2, (h3 k).2, (moment_tWeight_baseEk ι hν1 k).2, (integral_tw_vecMulVec_base ι hν k).2]
    simp [F24, F3, JBlock_transpose]
  simp_rw [hk_eq]; ext ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
  have hT1_sum : ∑ k : κ, (∫ x, T1 k x ∂(baseM fun j => (ν j : WithTop ℝ))) (q₁, p₁) (q₂, p₂) =
      if p₁.1 = p₂.1 then (1 - fisherPhi ι ν p₁.1) *
        (fisherJBullet ι ν p₁.1 q₁ q₂ * (if p₁ = p₂ then 1 else 0) +
          (if p₁ = q₁ ∧ p₂ = q₂ then 1 else 0) + (if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0)) else 0 := by
    simp_rw [fun k => (integral_matrix_apply (hT1_int k) (q₁, p₁) (q₂, p₂)).trans
      (hT1_ent k q₁ p₁ q₂ p₂).2]
    by_cases hp : p₁.1 = p₂.1
    · rw [Finset.sum_eq_single p₁.1 (fun k _ hk => by simp [hk.symm]) (by simp)]; simp [hp]
    · simp only [hp, ↓reduceIte]; exact Finset.sum_eq_zero fun k _ => by
        simp [show ¬(p₁.1 = k ∧ p₂.1 = k) from fun g => hp (g.1.trans g.2.symm)]
  have hJ1 : (∑ k : κ, ((JBlock (ι := ι) k ⊗ₖ (1 : MatΞ)) * K) (q₁, p₁) (q₂, p₂)) =
      if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0 := by
    simp only [K, kronecker_mul_kroneckerComm_apply, Matrix.one_apply, ← Finset.sum_mul,
      ← Matrix.sum_apply, sum_JBlock]
    by_cases h1 : q₁ = p₂ <;> by_cases h2 : p₁ = q₂ <;> simp [h1, h2]
  have hJ2 : (∑ k : κ, (((1 : MatΞ) ⊗ₖ JBlock (ι := ι) k) * K) (q₁, p₁) (q₂, p₂)) =
      if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0 := by
    simp only [K, kronecker_mul_kroneckerComm_apply, Matrix.one_apply, ← Finset.mul_sum,
      ← Matrix.sum_apply, sum_JBlock]
    by_cases h1 : q₁ = p₂ <;> by_cases h2 : p₁ = q₂ <;> simp [h1, h2]
  have hJB : (∑ k : κ, (fisherJBullet ι ν k ⊗ₖ JBlock (ι := ι) k) (q₁, p₁) (q₂, p₂)) =
      if p₁.1 = p₂.1 then fisherJBullet ι ν p₁.1 q₁ q₂ * (if p₁ = p₂ then 1 else 0) else 0 := by
    simp only [Matrix.kroneckerMap_apply, JBlock_apply]
    rw [Finset.sum_eq_single p₁.1 (fun k _ hk => by simp [hk.symm]) (by simp)]
    by_cases hp : p₁.1 = p₂.1 <;> by_cases e : p₁ = p₂
    · subst e; simp
    · simp [hp, e]
    · exact False.elim (hp (congrArg Sigma.fst e))
    · simp [hp, e]
  have hK0 : ((1 : MatΞ) ⊗ₖ (1 : MatΞ) * K) (q₁, p₁) (q₂, p₂) =
      if p₁ = q₂ ∧ q₁ = p₂ then 1 else 0 := by
    simp only [K, kronecker_mul_kroneckerComm_apply, Matrix.one_apply]
    by_cases h1 : q₁ = p₂ <;> by_cases h2 : p₁ = q₂ <;> simp [h1, h2]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.neg_apply,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Matrix.add_mul]
  rw [hK0, hT1_sum, hJ1, hJ2, hJB, fisherXiMatrix_one_apply]
  by_cases hp : p₁.1 = p₂.1
  · simp only [hp, ↓reduceIte]; split_ifs <;> ring
  · simp only [hp, ↓reduceIte]; by_cases hsw : p₁ = q₂ ∧ q₁ = p₂ <;> simp [hsw]

/-- Integrability of `hessXiXiMatrix` under `convTMeasure` when `∀ k, 2 < ν k`. -/
theorem integrable_hessXiXiMatrix (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 2 < ν k) :
    Integrable (hessXiXiMatrix ι μ Ξ ν) (convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) := by
  rw [integrable_convTMeasure_iff ι μ hΞ]; simp_rw [hessXiXiMatrix_affineEquiv ι μ hΞ ν]
  exact (integral_matrix_mul_lr ((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ) ((1 : MatΞ) ⊗ₖ Ξ⁻¹)
    (baseHessXiXi_int ι hν).1).1
/-- Bartlett equality for the scale block: $-\mathbb{E}[\nabla_{\tilde{\Xi}\tilde{\Xi}'}] =
\mathcal{I}_{\tilde{\Xi}}$. -/
theorem integral_hessXiXiMatrix_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 2 < ν k) : -∫ y, hessXiXiMatrix ι μ Ξ ν y
      ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ)) = fisherXiMatrix ι Ξ ν := by
  have hlr := integral_matrix_mul_lr ((1 : MatΞ) ⊗ₖ Ξ⁻¹ᵀ) ((1 : MatΞ) ⊗ₖ Ξ⁻¹)
    (baseHessXiXi_int ι hν).1
  rw [integral_convTMeasure_eq ι μ hΞ]; simp_rw [hessXiXiMatrix_affineEquiv ι μ hΞ ν]
  rw [hlr.2, (baseHessXiXi_int ι hν).2, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
    kronecker_one_left_fisherXiMatrix]

private lemma hessXiNuVector_affineEquiv (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) (ν : κ → ℝ)
    (k : κ) (x : EucΞ) :
    hessXiNuVector ι μ Ξ ν (convTAffineEquiv ι μ hΞ x) k =
      ((1 / (ν k + Fintype.card (ι k))) •
        (Ξ⁻¹ᵀ * ((tw ι ν k x - tw ι ν k x ^ 2) • baseEk ι x k))).vec := by
  have hdef : hessXiNuVector ι μ Ξ ν (convTAffineEquiv ι μ hΞ x) k =
      vecΞ (((1 / (ν k + Fintype.card (ι k))) * (tw ι ν k x - tw ι ν k x ^ 2)) •
        ((Ξ⁻¹ᵀ * eBlock (ι := ι) k) * Matrix.vecMulVec (cl ι k x).ofLp x.ofLp)) := by
    rw [hessXiNuVector_def, convTResponse_affineEquiv, convTClusterResponse_affineEquiv]
  rw [hdef, Matrix.coe_vecLinearEquiv, Matrix.mul_assoc, ← baseEk_eq ι x k, Matrix.mul_smul,
    smul_smul, mul_comm]

private lemma hessXiNuVector_int (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 1 < ν j) (k : κ) :
    Integrable (fun y => hessXiNuVector ι μ Ξ ν y k)
        (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) ∧
      -∫ y, hessXiNuVector ι μ Ξ ν y k ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) =
        fisherXiNuCol ι Ξ ν k := by
  have h1 := moment_tWeight_baseEk ι hν k; have h2 := moment_tWeight_sq_baseEk ι hν k
  have hd : Integrable (fun x : EucΞ => (tw ι ν k x - tw ι ν k x ^ 2) • baseEk ι x k)
      (baseM fun j => (ν j : WithTop ℝ)) := by
    simp_rw [sub_smul]; exact h1.1.sub h2.1
  have hmul := integral_matrix_mul_lr Ξ⁻¹ᵀ (1 : MatΞ) hd
  have hvec := integral_matrix_vec (hmul.1.congr (Filter.Eventually.of_forall fun _ =>
    Matrix.mul_one _))
  have hveq : (fun x : EucΞ => ((1 / (ν k + Fintype.card (ι k))) •
      (Ξ⁻¹ᵀ * ((tw ι ν k x - tw ι ν k x ^ 2) • baseEk ι x k))).vec) =
      fun x => (1 / (ν k + Fintype.card (ι k))) •
        (Ξ⁻¹ᵀ * ((tw ι ν k x - tw ι ν k x ^ 2) • baseEk ι x k)).vec :=
    funext fun _ => Matrix.vec_smul ..
  rw [integrable_convTMeasure_iff ι μ hΞ, integral_convTMeasure_eq ι μ hΞ]
  simp_rw [hessXiNuVector_affineEquiv ι μ hΞ ν k, hveq]
  refine ⟨hvec.1.smul (1 / (ν k + Fintype.card (ι k))), ?_⟩
  rw [integral_smul, ← hvec.2]
  have h2m := hmul.2; simp only [Matrix.mul_one] at h2m; rw [h2m]
  have hd_eq : ∫ x : EucΞ, (tw ι ν k x - tw ι ν k x ^ 2) • baseEk ι x k
      ∂(baseM fun j => (ν j : WithTop ℝ)) = (1 - fisherPhi ι ν k) • JBlock (ι := ι) k := by
    simp_rw [sub_smul]; rw [integral_sub h1.1 h2.1, h1.2, h2.2]; simp
  rw [hd_eq, Matrix.mul_smul, Matrix.vec_smul, smul_smul, ← neg_smul, fisherXiNuCol_def]
  congr 1; ring

/-- Integrability of `hessXiNuMatrix` under `convTMeasure` when `∀ j, 1 < ν j`. -/
theorem integrable_hessXiNuMatrix (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 1 < ν j) :
    Integrable (hessXiNuMatrix ι μ Ξ ν) (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) :=
  integrable_matrix_iff.mpr fun p k => by
    simpa only [hessXiNuMatrix_apply] using
      (integrable_pi_iff.mp (hessXiNuVector_int ι μ hΞ hν k).1 p)
/-- Bartlett equality for the scale-shape block:
$-\mathbb{E}[\nabla_{\tilde{\Xi}\nu'}] = \mathcal{I}_{\tilde{\Xi}\nu}$. -/
theorem integral_hessXiNuMatrix_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 1 < ν j) : -∫ y, hessXiNuMatrix ι μ Ξ ν y
      ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) = fisherXiNuMatrix ι Ξ ν := by
  ext p k
  rw [Matrix.neg_apply, integral_matrix_apply (integrable_hessXiNuMatrix ι μ hΞ hν) p k,
    fisherXiNuMatrix_def]
  have hcol := congrFun (hessXiNuVector_int ι μ hΞ hν k).2 p
  simpa only [Pi.neg_apply, hessXiNuMatrix_apply,
    eval_integral (integrable_pi_iff.mp (hessXiNuVector_int ι μ hΞ hν k).1)] using hcol

private lemma deriv_scoreNu_nu_int (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k l : κ) :
    Integrable (fun y => deriv (fun t => scoreNu ι μ Ξ (Function.update ν k t) y l) (ν k))
        (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) ∧
      -∫ y, deriv (fun t => scoreNu ι μ Ξ (Function.update ν k t) y l) (ν k)
          ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) =
        if k = l then fisherNuDiag ι ν k else 0 := by
  have hν' : ∀ j, (0 : WithTop ℝ) < (ν j : WithTop ℝ) := fun j => WithTop.coe_pos.mpr (hν j)
  have := isProbabilityMeasure_convTBaseMeasure ι hν'
  rw [integrable_convTMeasure_iff ι μ hΞ, integral_convTMeasure_eq ι μ hΞ]
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    have hd (x : EucΞ) :
        deriv (fun t => scoreNu ι μ Ξ (Function.update ν k t)
            (convTAffineEquiv ι μ hΞ x) k) (ν k) =
          (1 / 4 : ℝ) * Real.polygamma 1 ((ν k + Fintype.card (ι k)) / 2) -
            (1 / 4 : ℝ) * Real.polygamma 1 (ν k / 2) + 1 / (2 * ν k) +
            (1 / (2 * (ν k + Fintype.card (ι k)))) * (tw ι ν k x ^ 2 - 2 * tw ι ν k x) := by
      rw [(hasDerivAt_scoreNu_nu_same ι μ Ξ hν k (convTAffineEquiv ι μ hΞ x)).deriv,
        convTClusterResponse_affineEquiv]
    simp_rw [hd]
    have hW := moment_tWeight_base ι hν k; have hW2 := moment_tWeight_sq_base ι hν k
    let c := (1 / 4 : ℝ) * Real.polygamma 1 ((ν k + Fintype.card (ι k)) / 2) -
      (1 / 4 : ℝ) * Real.polygamma 1 (ν k / 2) + 1 / (2 * ν k)
    have hsub : Integrable (fun x => tw ι ν k x ^ 2 - 2 * tw ι ν k x)
        (baseM fun j => (ν j : WithTop ℝ)) := hW2.1.sub (hW.1.const_mul 2)
    have ht := hsub.const_mul (1 / (2 * (ν k + Fintype.card (ι k))))
    refine ⟨(integrable_const c).add ht, ?_⟩
    rw [integral_add (integrable_const c) ht, integral_const, smul_eq_mul, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_mul, integral_const_mul,
      integral_sub hW2.1 (hW.1.const_mul 2), integral_const_mul, hW2.2, hW.2, fisherNuDiag_def]
    have hνk := hν k; have d1 : ν k + Fintype.card (ι k) ≠ 0 := by positivity
    have d2 : ν k + Fintype.card (ι k) + 2 ≠ 0 := by positivity
    dsimp only [c]; field_simp [hνk.ne', d1, d2]; ring
  · simp only [hkl, ↓reduceIte]
    have hz (y : EucΞ) : deriv (fun t => scoreNu ι μ Ξ (Function.update ν k t) y l) (ν k) = 0 :=
      (hasDerivAt_scoreNu_nu_ne ι μ Ξ ν (Ne.symm hkl) y).deriv
    simp_rw [hz]; exact ⟨integrable_zero _ _ _, by simp⟩

/-- Integrability of `deriv (t ↦ scoreNu ... (update ν k t) y l) (ν k)` when `∀ j, 0 < ν j`. -/
theorem integrable_deriv_scoreNu_nu (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k l : κ) :
    Integrable (fun y => deriv (fun t => scoreNu ι μ Ξ (Function.update ν k t) y l) (ν k))
      (convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) :=
  (deriv_scoreNu_nu_int ι μ hΞ hν k l).1
/-- Bartlett equality for the degrees-of-freedom block:
$-\mathbb{E}[\nabla_{\nu_k \nu_l}] = \delta_{kl} \mathcal{I}_{\nu_k}$. -/
theorem integral_deriv_scoreNu_nu_eq (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ j, 0 < ν j) (k l : κ) :
    -∫ y, deriv (fun t => scoreNu ι μ Ξ (Function.update ν k t) y l) (ν k)
      ∂(convTMeasure ι μ Ξ fun j => (ν j : WithTop ℝ)) =
      if k = l then fisherNuDiag ι ν k else 0 := (deriv_scoreNu_nu_int ι μ hΞ hν k l).2

/-! ### 4. Identified Scale Congruence and Rank Deficiency -/

/-- Jacobian invariance $M_\Xi' \mathcal{I}_{\tilde{\Xi}} M_\Xi = \mathcal{I}_{\tilde{\Xi}}$. -/
theorem jacobian_invariant_fisherXiMatrix {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) :
    (MΞ Ξ)ᵀ * fisherXiMatrix ι Ξ ν * MΞ Ξ = fisherXiMatrix ι Ξ ν := by
  have hν0 : ∀ k, 0 < ν k := fun k => by linarith [hν k]
  have hint := integrable_vecMulVec_vec_scoreXi ι 0 hΞ hν
  have hlr := integral_matrix_mul_lr (MΞ Ξ)ᵀ (MΞ Ξ) hint
  rw [← integral_vecMulVec_vec_scoreXi_eq ι 0 hΞ hν, ← hlr.2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hs := identifiedJacobianMatrix_transpose_mulVec_scoreXi_self ι 0 hΞ hpd hν0 y
  rw [Matrix.coe_vecLinearEquiv] at hs; dsimp only
  rw [Matrix.mul_vecMulVec, hs, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hs]

/-- Identified Fisher congruence (`Convolt.tex` line 1106):
$M_\Xi^{+\prime} \mathcal{I}_{\tilde{\Xi}} M_\Xi^+ =
\Pi_{\mathrm{sym}} \mathcal{I}_{\tilde{\Xi}} \Pi_{\mathrm{sym}}$. -/
theorem fisherXi_identified_congruence {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) :
    ((MΞ Ξ).pinv)ᵀ * fisherXiMatrix ι Ξ ν * (MΞ Ξ).pinv =
      Πsym * fisherXiMatrix ι Ξ ν * Πsym :=
  identified_congruence_of_jacobian_invariant ι hpd
    (jacobian_invariant_fisherXiMatrix ι hΞ hpd hν)

/-- Expected identified Hessian congruence (`Convolt.tex` line 1106). -/
theorem hessXiXi_expected_identified_congruence (μ : EucΞ) {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 2 < ν k) :
    ((MΞ Ξ).pinv)ᵀ * (-∫ y, hessXiXiMatrix ι μ Ξ ν y
        ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ))) * (MΞ Ξ).pinv =
      Πsym * (-∫ y, hessXiXiMatrix ι μ Ξ ν y
        ∂(convTMeasure ι μ Ξ fun k => (ν k : WithTop ℝ))) * Πsym := by
  rw [integral_hessXiXiMatrix_eq ι μ hΞ hν, fisherXi_identified_congruence ι hΞ hpd hν]

/-- Identified cross-information identity
$M_\Xi^{+\prime} \mathcal{I}_{\tilde{\Xi}\nu} = \Pi_{\mathrm{sym}} \mathcal{I}_{\tilde{\Xi}\nu}$. -/
theorem fisherXiNu_identified_congruence {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0)
    (hpd : ∀ k, (subBlock Ξ k k).PosDef) {ν : κ → ℝ} (hν : ∀ k, 1 < ν k) :
    ((MΞ Ξ).pinv)ᵀ * fisherXiNuMatrix ι Ξ ν = Πsym * fisherXiNuMatrix ι Ξ ν := by
  have hν0 : ∀ k, 0 < ν k := fun k => zero_lt_one.trans (hν k)
  rw [← integral_hessXiNuMatrix_eq ι 0 hΞ hν]
  have hint := integrable_hessXiNuMatrix ι 0 hΞ hν
  have hL := integral_matrix_mul_lr ((MΞ Ξ).pinv)ᵀ (1 : Matrix κ κ ℝ) hint
  have hR := integral_matrix_mul_lr Πsym (1 : Matrix κ κ ℝ) hint
  simp only [Matrix.mul_one] at hL hR
  rw [Matrix.mul_neg, Matrix.mul_neg, ← hL.2, ← hR.2]; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    simpa only [Matrix.coe_vecLinearEquiv] using hessXiNuMatrix_identified_eq ι 0 hΞ hpd hν0 y)

private lemma skew_cluster_annihilates_fisherXiMatrix {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 2 < ν k) {k : κ} {i₁ i₂ : ι k} (hi : i₁ ≠ i₂) :
    ∃ w : (Σι × Σι) → ℝ, w ≠ 0 ∧ fisherXiMatrix ι Ξ ν *ᵥ w = 0 := by
  let B : MatΞ := Matrix.of fun p q =>
    if p = ⟨k, i₁⟩ ∧ q = ⟨k, i₂⟩ then 1 else if p = ⟨k, i₂⟩ ∧ q = ⟨k, i₁⟩ then -1 else 0
  have hp12 : (⟨k, i₁⟩ : Σι) ≠ ⟨k, i₂⟩ := fun h => hi (eq_of_heq (Sigma.mk.inj h).2)
  have hBne : B ≠ 0 := fun h0 => by
    have h1 := congrFun (congrFun h0 ⟨k, i₁⟩) ⟨k, i₂⟩
    simp [B] at h1
  have hHne : (Ξ * B).vec ≠ 0 := fun h0 => hBne <| by
    have hmul : Ξ * B = 0 := Matrix.vec_inj.mp h0
    rw [← Matrix.one_mul B, ← Matrix.nonsing_inv_mul Ξ (isUnit_iff_ne_zero.mpr hΞ),
      Matrix.mul_assoc, hmul, Matrix.mul_zero]
  refine ⟨(Ξ * B).vec, hHne, ?_⟩
  have hdot (y : EucΞ) : (scoreXi ι 0 Ξ ν y).vec ⬝ᵥ (Ξ * B).vec = 0 := by
    let x := (convTAffineEquiv ι 0 hΞ).symm y
    have hy : y = convTAffineEquiv ι 0 hΞ x := ((convTAffineEquiv ι 0 hΞ).apply_symm_apply y).symm
    rw [hy, scoreXi_affineEquiv ι 0 hΞ ν x, Matrix.vec_dotProduct_vec, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Ξ⁻¹,
      Matrix.nonsing_inv_mul Ξ (isUnit_iff_ne_zero.mpr hΞ), Matrix.one_mul]
    rw [baseScoreXi_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.transpose_sum, Matrix.sum_mul, Matrix.trace_sum]
    have htrB : B.trace = 0 := Finset.sum_eq_zero fun p _ => by
      simp only [Matrix.diag_apply, B, Matrix.of_apply]
      split_ifs with h1 h2
      · exact absurd (h1.1.symm.trans h1.2) hp12
      · exact absurd (h2.1.symm.trans h2.2) hp12.symm
      · rfl
    have hsum : ∑ m : κ, ((clusterWeight ι ν m x • baseEk ι x m)ᵀ * B).trace = 0 :=
      Finset.sum_eq_zero fun m _ => by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        suffices htr : ((baseEk ι x m)ᵀ * B).trace = 0 by rw [htr, mul_zero]
        have htr_eq : ((baseEk ι x m)ᵀ * B).trace =
            ∑ p : Σι, ∑ q : Σι, baseEk ι x m q p * B q p := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        rw [htr_eq]
        have hinner (p : Σι) :
            ∑ q : Σι, baseEk ι x m q p * B q p =
              if p = ⟨k, i₂⟩ then baseEk ι x m ⟨k, i₁⟩ ⟨k, i₂⟩
              else if p = ⟨k, i₁⟩ then -baseEk ι x m ⟨k, i₂⟩ ⟨k, i₁⟩ else 0 := by
          by_cases h2 : p = ⟨k, i₂⟩
          · subst h2; simp only [↓reduceIte]
            rw [Finset.sum_eq_single (⟨k, i₁⟩ : Σι)
              (fun q _ hq => by simp [B, hq, hp12.symm]) (by simp)]
            simp [B]
          · simp only [h2, ↓reduceIte]
            by_cases h1 : p = ⟨k, i₁⟩
            · subst h1; simp only [↓reduceIte]
              rw [Finset.sum_eq_single (⟨k, i₂⟩ : Σι)
                (fun q _ hq => by simp [B, hq, hp12]) (by simp)]
              simp [B, hp12.symm]
            · simp only [h1, ↓reduceIte]
              exact Finset.sum_eq_zero fun q _ => by simp [B, h1, h2]
        simp_rw [hinner]
        rw [Finset.sum_eq_add (⟨k, i₂⟩ : Σι) (⟨k, i₁⟩ : Σι) hp12.symm
          (fun p _ h => by simp [h.1, h.2]) (fun h => absurd (Finset.mem_univ _) h)
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, hp12, baseEk_apply]
        by_cases hkm : k = m <;> simp [hkm]; ring
    rw [hsum, htrB, sub_zero]
  let ev : MatΞ2 →ₗ[ℝ] ((Σι × Σι) → ℝ) :=
    { toFun := fun M => M *ᵥ (Ξ * B).vec
      map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ _
      map_smul' := fun c M => Matrix.smul_mulVec c M _ }
  rw [← integral_vecMulVec_vec_scoreXi_eq ι 0 hΞ hν]
  change ev (∫ y, Matrix.vecMulVec (scoreXi ι 0 Ξ ν y).vec (scoreXi ι 0 Ξ ν y).vec
    ∂(convTMeasure ι 0 Ξ fun k => (ν k : WithTop ℝ))) = 0
  rw [← (int_lin ev (integrable_vecMulVec_vec_scoreXi ι 0 hΞ hν)).2]
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_mulVec, hdot,
    MulOpposite.op_zero, zero_smul, integral_zero]

/-- Singular determinant of `fisherXiMatrix` whenever some cluster has size $\ge 2$. -/
theorem det_fisherXiMatrix_eq_zero_of_two_le_card {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 2 < ν k) (hcard : ∃ k : κ, 2 ≤ Fintype.card (ι k)) :
    (fisherXiMatrix ι Ξ ν).det = 0 := by
  obtain ⟨k, hk⟩ := hcard
  have h1 : 1 < Fintype.card (ι k) := by omega
  obtain ⟨i₁, i₂, hi⟩ := Fintype.one_lt_card_iff.mp h1
  exact Matrix.exists_mulVec_eq_zero_iff.mp (skew_cluster_annihilates_fisherXiMatrix ι hΞ hν hi)

/-- Rank deficiency of `fisherXiMatrix` whenever some cluster has size $\ge 2$. -/
theorem rank_fisherXiMatrix_lt_of_two_le_card {Ξ : MatΞ} (hΞ : Ξ.det ≠ 0) {ν : κ → ℝ}
    (hν : ∀ k, 2 < ν k) (hcard : ∃ k : κ, 2 ≤ Fintype.card (ι k)) :
    (fisherXiMatrix ι Ξ ν).rank < Fintype.card (Σι × Σι) := by
  obtain ⟨k, hk⟩ := hcard
  have h1 : 1 < Fintype.card (ι k) := by omega
  obtain ⟨i₁, i₂, hi⟩ := Fintype.one_lt_card_iff.mp h1
  obtain ⟨w, hw_ne, hw0⟩ := skew_cluster_annihilates_fisherXiMatrix ι hΞ hν hi
  let C : Matrix (Σι × Σι) Unit ℝ := Matrix.replicateCol Unit w
  have hmul : fisherXiMatrix ι Ξ ν * C = 0 := by
    ext u _; change (fisherXiMatrix ι Ξ ν *ᵥ w) u = 0; simp [hw0]
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero hmul
  have hC : 0 < C.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have : Nontrivial (Submodule.span ℝ (Set.range C.col)) :=
      ⟨⟨⟨w, Submodule.subset_span ⟨(), rfl⟩⟩, 0,
        fun h => hw_ne (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  omega

end FisherBlocks

end Papers.arxiv_2404_00864

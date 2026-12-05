module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01977.Assumptions
public import Papers.arxiv_2404_01977.PopulationCLT
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Papers.arxiv_2404_01977.MatrixSquareRootSlutsky
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# OLS Estimation Rate under Network Dependency

Root-$n$ and sub-exponentially amplified convergence rates in probability for the ordinary least
squares estimator $\hat{\beta}_n - \beta$ derived from the population whitened CLT
`\label{CLTmixing-reg}` part (a) in Jing Lei, Kehui Chen, and Haeun Moon, "Least Squares Inference
for Data with Network Dependency" (`arXiv:2404.01977v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_01977.scaledCovGram_posDef`: positive definiteness of
  $n^{-1} X_n^{\mathsf{T}} \Sigma_n X_n$ under Assumption 1.
- `Papers.arxiv_2404_01977.measurable_linearModelY`: coordinatewise measurability of
  $Y_n = X_n \beta + \epsilon_n$.
- `Papers.arxiv_2404_01977.norm_olsEstimate_sub_le_of_popOlsPivot`: deterministic bound
  $\|\hat{\beta}_n - \beta\|_2 \le \lambda_{\min}^{-1} \sqrt{c} \, n^{-1/2} \|Z_n\|_2$ in terms
  of `popOlsPivot`.
- `Papers.arxiv_2404_01977.tendsto_measureReal_exp_mul_norm_olsEstimate_sub_ge`: convergence
  $\exp(c_1 m_n / 2) \|\hat{\beta}_n - \beta\|_2 \to_P 0$ for $m_n = C \log n$.

## Source correspondence

From `OLSnetwork.tex` (`arXiv:2404.01977v1`), Appendix A.2
(line 830--832, $\hat{\beta} - \beta = O_P(n^{-1/2})$ and
$e^{c_1 m / 2} \|\hat{\beta} - \beta\| = o_P(1)$).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_01977

/-- Positive definiteness of the normalized noise-projected Gram matrix
$n^{-1} X_n^{\mathsf{T}} \Sigma_n X_n$ for `n > 0` under `IsBoundedDesignAndMoment` (`c > 0`). -/
theorem scaledCovGram_posDef {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {X : ∀ k, Matrix (Fin k) (Fin p) ℝ}
    {ε : ∀ k, Ω k → Fin k → ℝ} {c : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hB : IsBoundedDesignAndMoment P X ε c) :
    ((n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)).PosDef := by
  let S : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ((X n)ᵀ * covMatrix P ε n * X n)
  have hSymm : S.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      covMatrix_transpose, Matrix.transpose_transpose, ← Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun x hx ↦ ?_
  have hLo := (Matrix.le_iff.mp (hB.cov_loewner_lower hn)).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hLo
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hx
  have hxPos : 0 < x ⬝ᵥ x :=
    Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (x k)) ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩
  have hProdPos : 0 < c⁻¹ * (x ⬝ᵥ x) := mul_pos (inv_pos.mpr hc) hxPos
  change 0 < x ⬝ᵥ (S *ᵥ x)
  simp only [S, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

/-- Coordinatewise measurability of the linear-model response `Y k ω i = (X k *ᵥ β + ε k ω) i`. -/
theorem measurable_linearModelY {p : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (X : ∀ k, Matrix (Fin k) (Fin p) ℝ) {ε Y : ∀ k, Ω k → Fin k → ℝ} (β : Fin p → ℝ)
    (hEps : ∀ k (i : Fin k), Measurable (fun ω ↦ ε k ω i))
    (hY : ∀ k ω, Y k ω = X k *ᵥ β + ε k ω) (k : ℕ) (i : Fin k) :
    Measurable (fun ω ↦ Y k ω i) := by
  have hEq : (fun ω ↦ Y k ω i) = fun ω ↦ (X k *ᵥ β) i + ε k ω i := by ext ω; simp [hY k ω]
  rw [hEq]; exact measurable_const.add (hEps k i)

private lemma norm_toLp_inv_mulVec_le_of_loewner_lower {p : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hA : lam • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A) (u : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp)‖ ≤ lam⁻¹ * ‖u‖ := by
  have hApd : A.PosDef := by
    have h1 : (lam • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := Matrix.PosDef.one.smul hlam
    simpa only [add_sub_cancel] using h1.add_posSemidef hA
  have hUnit : IsUnit A.det := isUnit_iff_ne_zero.mpr hApd.det_pos.ne'
  set w : Fin p → ℝ := A⁻¹ *ᵥ u.ofLp
  let wE : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 w
  by_cases hw : wE = 0
  · have hw0 : wE = 0 := hw
    rw [show WithLp.toLp 2 (A⁻¹ *ᵥ u.ofLp) = wE from rfl, hw0, norm_zero]
    positivity
  · have hwNorm : 0 < ‖wE‖ := norm_pos_iff.mpr hw
    have hwSq : ‖wE‖ ^ 2 = w ⬝ᵥ w := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hQuad : lam * (w ⬝ᵥ w) ≤ w ⬝ᵥ (A *ᵥ w) := by
      have hLo := (Matrix.le_iff.mp hA).dotProduct_mulVec_nonneg w
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] at hLo
      linarith
    have hAw : A *ᵥ w = u.ofLp := by
      dsimp only [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec]
    have hInner : w ⬝ᵥ (A *ᵥ w) = ⟪wE, u⟫ := by
      rw [hAw, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hCs : ⟪wE, u⟫ ≤ ‖wE‖ * ‖u‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ norm_inner_le_norm wE u)
    have hMul : lam * (‖wE‖ * ‖wE‖) ≤ ‖wE‖ * ‖u‖ := by
      calc lam * (‖wE‖ * ‖wE‖) = lam * (w ⬝ᵥ w) := by rw [← sq, hwSq]
        _ ≤ w ⬝ᵥ (A *ᵥ w) := hQuad
        _ = ⟪wE, u⟫ := hInner
        _ ≤ ‖wE‖ * ‖u‖ := hCs
    have hDiv : lam * ‖wE‖ ≤ ‖u‖ := by nlinarith
    exact (le_inv_mul_iff₀ hlam).mpr hDiv

private lemma norm_toLp_cfc_sqrt_mulVec_le {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hS : S ∈ loewnerInterval p c) (hSpd : S.PosDef) (v : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp 2 (CFC.sqrt S *ᵥ v.ofLp)‖ ≤ Real.sqrt c * ‖v‖ := by
  let wE : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (CFC.sqrt S *ᵥ v.ofLp)
  have hwSq : ‖wE‖ ^ 2 = (CFC.sqrt S *ᵥ v.ofLp) ⬝ᵥ (CFC.sqrt S *ᵥ v.ofLp) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hQuadEq : (CFC.sqrt S *ᵥ v.ofLp) ⬝ᵥ (CFC.sqrt S *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by
    have hSymmSqrt : (CFC.sqrt S)ᵀ = CFC.sqrt S :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
    calc (CFC.sqrt S *ᵥ v.ofLp) ⬝ᵥ (CFC.sqrt S *ᵥ v.ofLp)
        = (Matrix.vecMul v.ofLp (CFC.sqrt S)) ⬝ᵥ (CFC.sqrt S *ᵥ v.ofLp) := by
          rw [← Matrix.mulVec_transpose, hSymmSqrt]
      _ = v.ofLp ⬝ᵥ ((CFC.sqrt S * CFC.sqrt S) *ᵥ v.ofLp) := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) := by rw [CFC.sqrt_mul_sqrt_self S hSpd.posSemidef.nonneg]
  have hUp := (Matrix.le_iff.mp hS.2).dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hUp
  have hvSq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hSqLe : ‖wE‖ ^ 2 ≤ (Real.sqrt c * ‖v‖) ^ 2 := by
    rw [hwSq, hQuadEq, mul_pow, Real.sq_sqrt hc, ← hvSq]
    linarith
  exact le_of_sq_le_sq hSqLe (by positivity)

/-- Deterministic norm bound relating the OLS estimation error $\hat{\beta}_n - \beta$ to the
population whitened pivot `popOlsPivot`: if `lamMin` is a positive lower eigenvalue bound for
$n^{-1} X_n^{\mathsf{T}} X_n$, then
`‖WithLp.toLp 2 (multipleOlsEstimate (X n) (Y n ω) - β)‖ ≤
  lamMin⁻¹ * Real.sqrt c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖popOlsPivot P X ε Y β ω‖`. -/
theorem norm_olsEstimate_sub_le_of_popOlsPivot
    {p n : ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {X : ∀ k, Matrix (Fin k) (Fin p) ℝ} {ε Y : ∀ k, Ω k → Fin k → ℝ}
    {β : Fin p → ℝ} {c lamMin : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hlam : 0 < lamMin)
    (hB : IsBoundedDesignAndMoment P X ε c)
    (hGramLo : ∀ v : Fin p → ℝ,
      lamMin * (v ⬝ᵥ v) ≤ (n : ℝ)⁻¹ * (v ⬝ᵥ (ProbabilityTheory.gramMatrix (X n) *ᵥ v)))
    (ω : Ω n) :
    ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)‖ ≤
      lamMin⁻¹ * Real.sqrt c * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ‖popOlsPivot P X ε Y β ω‖ := by
  have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : Matrix (Fin p) (Fin p) ℝ := (X n)ᵀ * covMatrix P ε n * X n
  let S : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • M
  let G : Matrix (Fin p) (Fin p) ℝ := (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X n)
  have hS_pd : S.PosDef := scaledCovGram_posDef hn hc hB
  have hM_pd : M.PosDef := by
    have hEq : M = (n : ℝ) • S := (smul_inv_smul₀ hnPos.ne' M).symm
    rw [hEq]; exact hS_pd.smul hnPos
  have hGram_pd : (ProbabilityTheory.gramMatrix (X n)).PosDef :=
    gramMatrix_posDef_of_isBoundedDesignAndMoment hn hc hB
  have hGramUnit : IsUnit (ProbabilityTheory.gramMatrix (X n)).det :=
    isUnit_iff_ne_zero.mpr hGram_pd.det_pos.ne'
  have hSqrtMUnit : IsUnit (CFC.sqrt M).det :=
    isUnit_iff_ne_zero.mpr hM_pd.posDef_cfc_sqrt.det_pos.ne'
  have hSqrtInv : CFC.sqrt M = Real.sqrt n • CFC.sqrt S := by
    have hEq : M = (n : ℝ) • S := (smul_inv_smul₀ hnPos.ne' M).symm
    conv_lhs => rw [hEq]
    exact cfc_sqrt_smul_pos hnPos hS_pd.posSemidef
  have hGramInvScale : (ProbabilityTheory.gramMatrix (X n))⁻¹ = (n : ℝ)⁻¹ • G⁻¹ := by
    have hG_pd : G.PosDef := hGram_pd.smul (inv_pos.mpr hnPos)
    have hGUnit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'
    have hEq : (n : ℝ) • G = ProbabilityTheory.gramMatrix (X n) := smul_inv_smul₀ hnPos.ne' _
    have hInvProd : ((n : ℝ)⁻¹ • G⁻¹) * ProbabilityTheory.gramMatrix (X n) = 1 := by
      rw [← hEq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hnPos.ne', one_smul,
        Matrix.nonsing_inv_mul _ hGUnit]
    calc (ProbabilityTheory.gramMatrix (X n))⁻¹
        = 1 * (ProbabilityTheory.gramMatrix (X n))⁻¹ := (Matrix.one_mul _).symm
      _ = (((n : ℝ)⁻¹ • G⁻¹) * ProbabilityTheory.gramMatrix (X n)) *
            (ProbabilityTheory.gramMatrix (X n))⁻¹ := by rw [hInvProd]
      _ = (n : ℝ)⁻¹ • G⁻¹ := Matrix.mul_nonsing_inv_cancel_right _ _ hGramUnit
  have hDiffEq : ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) • (G⁻¹ *ᵥ (CFC.sqrt S *ᵥ (popOlsPivot P X ε Y β ω).ofLp)) := by
    have hBack : ((ProbabilityTheory.gramMatrix (X n))⁻¹ * CFC.sqrt M) *ᵥ
        (popOlsPivot P X ε Y β ω).ofLp =
        ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β := by
      simp only [popOlsPivot_def]
      have hId : ((ProbabilityTheory.gramMatrix (X n))⁻¹ * CFC.sqrt M) *
          ((CFC.sqrt M)⁻¹ * ProbabilityTheory.gramMatrix (X n)) = 1 := by
        calc ((ProbabilityTheory.gramMatrix (X n))⁻¹ * CFC.sqrt M) *
              ((CFC.sqrt M)⁻¹ * ProbabilityTheory.gramMatrix (X n))
            = (ProbabilityTheory.gramMatrix (X n))⁻¹ *
                (CFC.sqrt M * (CFC.sqrt M)⁻¹) * ProbabilityTheory.gramMatrix (X n) := by
              simp only [Matrix.mul_assoc]
          _ = (ProbabilityTheory.gramMatrix (X n))⁻¹ * ProbabilityTheory.gramMatrix (X n) := by
              rw [Matrix.mul_nonsing_inv _ hSqrtMUnit, Matrix.mul_one]
          _ = 1 := Matrix.nonsing_inv_mul _ hGramUnit
      rw [Matrix.mulVec_mulVec, hId, Matrix.one_mulVec]
    have hPow : (n : ℝ)⁻¹ * Real.sqrt n = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hnPos.le, ← Real.sqrt_eq_rpow]
      calc (n : ℝ)⁻¹ * Real.sqrt n = (Real.sqrt n * Real.sqrt n)⁻¹ * Real.sqrt n := by
            rw [Real.mul_self_sqrt hnPos.le]
        _ = (Real.sqrt n)⁻¹ := by field_simp [(Real.sqrt_pos.mpr hnPos).ne']
    rw [← hBack, hGramInvScale, hSqrtInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPow,
      Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  have hG_loewner : lamMin • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ G := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v ↦ ?_⟩
    · simp only [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
        Matrix.transpose_smul, Matrix.transpose_one, G]
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        (ProbabilityTheory.gramMatrix_posSemidef (X n)).isHermitian.eq]
    · simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, G]
      linarith [hGramLo v]
  have hS_loewner : S ∈ loewnerInterval p c :=
    ⟨hB.cov_loewner_lower hn, hB.cov_loewner_upper hn⟩
  let uVec : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (CFC.sqrt S *ᵥ (popOlsPivot P X ε Y β ω).ofLp)
  let dE : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)
  have hDE_eq : dE = (n : ℝ) ^ (-(1 / 2 : ℝ)) • WithLp.toLp 2 (G⁻¹ *ᵥ uVec.ofLp) := by
    ext j
    simp only [dE, uVec, PiLp.smul_apply, smul_eq_mul, hDiffEq, Pi.smul_apply]
  have hrNn : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hnPos.le _
  have hInvNorm := norm_toLp_inv_mulVec_le_of_loewner_lower hlam hG_loewner uVec
  have hSqrtNorm := norm_toLp_cfc_sqrt_mulVec_le hc.le hS_loewner hS_pd (popOlsPivot P X ε Y β ω)
  calc ‖dE‖
      = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖WithLp.toLp 2 (G⁻¹ *ᵥ uVec.ofLp)‖ := by
        rw [hDE_eq, norm_smul, Real.norm_of_nonneg hrNn]
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (lamMin⁻¹ * ‖uVec‖) :=
        mul_le_mul_of_nonneg_left hInvNorm hrNn
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (lamMin⁻¹ * (Real.sqrt c * ‖popOlsPivot P X ε Y β ω‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqrtNorm (inv_pos.mpr hlam).le) hrNn
    _ = lamMin⁻¹ * Real.sqrt c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖popOlsPivot P X ε Y β ω‖ := by ring

/-- Under bounded design and error moments, exponential correlation decay, sub-exponential
neighborhood growth, and $2 c_1 < \log(\rho^{-1})$, the OLS estimation error converges in
probability to $0$ even when scaled by $\exp(c_1 m_n / 2)$ for $m_n = C \log n$. -/
theorem tendsto_measureReal_exp_mul_norm_olsEstimate_sub_ge
    {p : ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {d : ∀ n, Fin n → Fin n → ℝ≥0∞} {X : ∀ n, Matrix (Fin n) (Fin p) ℝ}
    {ε : ∀ n, Ω n → Fin n → ℝ} {Y : ∀ n, Ω n → Fin n → ℝ}
    {β : Fin p → ℝ} {ρ c c₁ : ℝ}
    (hc : 0 < c) (hc₁ : 0 ≤ c₁) (hρ : ρ ∈ Set.Ioo 0 1) (hRate : 2 * c₁ < Real.log ρ⁻¹)
    (hd : ∀ n, IsNetworkDistance (d n)) (hB : IsBoundedDesignAndMoment P X ε c)
    (hD : IsExpCorrDecay P d ε ρ c) (hN : IsSubExpNeighborGrowth d c c₁)
    (hY : ∀ n ω, Y n ω = X n *ᵥ β + ε n ω) :
    ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω |
      δ ≤ Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ) / 2) *
        ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)‖})
      atTop (𝓝 0) := by
  intro δ hδ
  obtain ⟨lamMin, hlamPos, hGramLo⟩ :=
    uniform_gram_lower_bound_of_assumptions hc hc₁ hρ hRate hd hB hD hN
  have hPop := tendstoInDistribution_popOlsPivot hc hc₁ hρ hRate hd hB hD hN hY
  let a : ℕ → ℝ := fun n ↦ if n = 0 then 1 else
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ) / 2)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by
    by_cases hn : n = 0
    · simp [a, hn]
    · have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [a, hn, ↓reduceIte]
      exact mul_pos (Real.rpow_pos_of_pos hnPos _) (Real.exp_pos _)
  let r : ℕ → ℝ := fun n ↦ (a n)⁻¹
  have hr_lim : Tendsto r atTop atTop := by
    have ha_lim : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a
        ((tendsto_nat_rpow_neg_half_mul_exp_half_truncRadius hc₁ hRate).congr'
          (by filter_upwards [eventually_ge_atTop 1] with n hn; simp [a, Nat.ne_of_gt hn]))
        (Eventually.of_forall ha_pos)
    exact Tendsto.inv_tendsto_nhdsGT_zero ha_lim
  let Y' : ∀ n, Ω n → EuclideanSpace ℝ (Fin p) :=
    fun n ω ↦ a n • popOlsPivot P X ε Y β ω
  have hXZ : MeasureTheory.TendstoInDistribution (fun n ω ↦ r n • (Y' n ω - 0)) atTop
      (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) P
      (ProbabilityTheory.multivariateGaussian 0 1) := by
    have hEq : (fun n ω ↦ r n • (Y' n ω - 0)) = fun n ω ↦ popOlsPivot P X ε Y β ω := by
      ext n ω j
      simp [Y', r, smul_smul, inv_mul_cancel₀ (ha_pos n).ne']
    exact hEq ▸ hPop
  let K : ℝ := lamMin⁻¹ * Real.sqrt c + 1
  have hK_pos : 0 < K := by positivity
  have hY'_prob := MeasureTheory.tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    hr_lim hXZ (div_pos hδ hK_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hY'_prob
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, sub_zero] at hω ⊢
  have hNorm :=
    norm_olsEstimate_sub_le_of_popOlsPivot (Y := Y) (β := β) hn hc hlamPos hB (hGramLo n hn) ω
  have hY'_norm : ‖Y' n ω‖ = a n * ‖popOlsPivot P X ε Y β ω‖ := by
    rw [norm_smul, Real.norm_of_nonneg (ha_pos n).le]
  have ha_eq : a n = (n : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ) / 2) := by
    simp [a, hne]
  have hEstLe : Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ) / 2) *
      ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)‖ ≤
      K * ‖Y' n ω‖ := by
    calc Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ) / 2) *
          ‖WithLp.toLp 2 (ProbabilityTheory.multipleOlsEstimate (X n) (Y n ω) - β)‖
        ≤ Real.exp (c₁ * (truncRadius ρ c₁ n : ℝ) / 2) *
            (lamMin⁻¹ * Real.sqrt c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖popOlsPivot P X ε Y β ω‖) :=
          mul_le_mul_of_nonneg_left hNorm (Real.exp_pos _).le
      _ = (lamMin⁻¹ * Real.sqrt c) * (a n * ‖popOlsPivot P X ε Y β ω‖) := by rw [ha_eq]; ring
      _ ≤ K * ‖Y' n ω‖ := by
          rw [hY'_norm]
          exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith)
            (mul_nonneg (ha_pos n).le (norm_nonneg _))
  exact (div_le_iff₀ hK_pos).mpr ((hω.trans hEstLe).trans_eq (mul_comm _ _))

end Papers.arxiv_2404_01977

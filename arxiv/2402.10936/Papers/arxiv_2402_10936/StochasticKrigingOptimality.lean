module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Calos García-Marino, Carmen
   Calvo-Jurado, Enrique García-Macías, "Sparse Polynomial Chaos Expansion for Universal
   Stochastic Kriging", arXiv:2402.10936 (v1), https://arxiv.org/abs/2402.10936, DOI:
   https://doi.org/10.1016/j.cam.2024.115794. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2402_10936.StochasticKriging
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic

/-!
# Stochastic Kriging Optimality, Gaussian Conditioning, and Errata (`arXiv:2402.10936v1`)

Formalizes known-trend Best Linear Predictor (BLP) optimality and unbiasedness, Universal
Gauss–Markov Best Linear Unbiased Predictor (BLUP) optimality, the joint multivariate Gaussian
conditional distribution theorem, and genuine-carrier counterexamples for two Section 3.3
discrepancies from J. C. García-Merino, C. Calvo-Jurado, and E. García-Macías, *Sparse Polynomial
Chaos Expansion for Universal Stochastic Kriging* (`arXiv:2402.10936v1`,
`aa_R_manuscript_clean.tex`, Section 3.3, lines 283–354).
Formalized under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2402_10936`)

* **Known-trend BLP & Universal BLUP optimality**: `knownTrendSkPred`, `knownTrendSkPred_def`,
  `knownTrendSkMSE`, `knownTrendSkMSE_def`, `skPred_eq_blupWeights_dotProduct`,
  `knownTrendSk_unbiased`, `knownTrendSk_linear_mse_eq`, `knownTrendSk_blp_mse_le`,
  `knownTrendSk_blp_mse_eq_iff`, `skPred_blup_mse_eq`, `skPred_blup_mse_le`,
  `skPred_blup_mse_eq_iff`.
* **Joint multivariate Gaussian conditioning**: `skJointMean`, `skJointMean_def`, `skJointCov`,
  `skJointCov_def`, `posSemidef_skJointCov`, `posDef_skJointCov`, `condDistrib_sk_eq`.
* **Source discrepancies & `M = 2, k = 3` witnesses**: `skLiteralDiscrepancy`,
  `skLiteralDiscrepancy_def`, `skLiteralMSE`, `skLiteralMSE_def`,
  `erratum_larpce_mse_pred_f_vs_psi_ne`, `erratum_jointMean_scalar_vs_design_ne`,
  `exists_sk_gaussian_conditional_witness`.

## Source correspondence

`aa_R_manuscript_clean.tex` (`arXiv:2402.10936v1`):
* `\label{pre_PCE SK}`, `\label{mse-pre_PCE SK}` & BLP proof (lines 283–316):
  `knownTrendSkPred`, `knownTrendSkMSE`, `knownTrendSk_linear_mse_eq`, `knownTrendSk_blp_mse_le`,
  `knownTrendSk_blp_mse_eq_iff`, `knownTrendSk_unbiased`, `skPred_eq_blupWeights_dotProduct`,
  `skPred_blup_mse_eq`, `skPred_blup_mse_le`, `skPred_blup_mse_eq_iff`.
* Joint Gaussian conditional distribution (lines 341–354): `skJointMean`, `skJointCov`,
  `posSemidef_skJointCov`, `posDef_skJointCov`, `condDistrib_sk_eq`,
  `exists_sk_gaussian_conditional_witness`.

## Formalization Notes

Statement discrepancies in Section 3.3 (`\label{sec_LAR-PCE SK}`, see
`README.md#formalization-notes`):
* **Discrepancy 3 (`\label{larpce_mse_pred}`, line 337)**: writes $\bs{\gamma} = \bs{f}(\bs{x}) -
  \bs{\Psi}^\top [\hat{\bs{\Sigma}}_{\mathcal{Z}} + \hat{\bs{\Sigma}}_{\varepsilon}]^{-1}
  \hat{\bs{\Sigma}}_{\mathcal{Z}}(\bs{x}, \cdot)$ with $\bs{f}(\bs{x})$ in place of the LAR-PCE
  trend basis vector $\bs{\Psi}(\bs{x})^\top$; `skMSE` uses the repaired vector $\psi$ and
  `erratum_larpce_mse_pred_f_vs_psi_ne` exhibits an explicit `M = 2, k = 3` genuine-carrier
  counterexample (`skLiteralMSE = 9 ≠ 2 = krigingVariance`).
* **Discrepancy 4 (line 344)**: writes $\bs{\mu} = (\mathcal{M}(\bs{x}), \bs{\Psi}(\bs{x})
  \bs{\beta})$ in place of $(\bs{\Psi}(\bs{x})\bs{\beta}, \bs{\Psi}\bs{\beta}) \in
  \mathbb{R}^{1 + k}$; `condDistrib_sk_eq` uses the repaired joint mean and
  `erratum_jointMean_scalar_vs_design_ne` exhibits the mismatch with a strictly positive-definite
  joint Gaussian covariance at $\sigma_x^2 = 1$ (`0 ≠ -exp(-1)/2`).

## Formalization notes

* Minor summation-index typos on line 304 of the MSE derivation are written in their standard
  indexed forms.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2402_10936

/-! ### 1. Known-Trend BLP Optimality, Unbiasedness, and Universal Gauss–Markov BLUP -/

section KnownTrendAndUniversalBLUP

variable {k s : ℕ}

/-- Known-trend PCE-SK best linear predictor. -/
noncomputable def knownTrendSkPred (psi beta : Fin s → ℝ)
    (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (c Mbar : Fin k → ℝ) : ℝ :=
  psi ⬝ᵥ beta + c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ (Mbar - Psi *ᵥ beta))

lemma knownTrendSkPred_def (psi beta : Fin s → ℝ) (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (c Mbar : Fin k → ℝ) :
    knownTrendSkPred psi beta Sigma_Z Sigma_eps Psi c Mbar =
      psi ⬝ᵥ beta + c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ (Mbar - Psi *ᵥ beta)) := by
  delta knownTrendSkPred; rfl

/-- Known-trend PCE-SK MSE. -/
noncomputable def knownTrendSkMSE (sigmaXSq : ℝ) (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (c : Fin k → ℝ) : ℝ := sigmaXSq - c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c)

lemma knownTrendSkMSE_def (sigmaXSq : ℝ) (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (c : Fin k → ℝ) :
    knownTrendSkMSE sigmaXSq Sigma_Z Sigma_eps c =
      sigmaXSq - c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c) := by
  delta knownTrendSkMSE; rfl

private lemma mulVec_transpose_dotProduct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin n → ℝ) (w : Fin m → ℝ) : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (Aᵀ *ᵥ w) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma symm_mulVec_dotProduct {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M)
    (u v : Fin n → ℝ) : u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, dotProduct_comm]

private lemma quad_complete_sq {Sigma : Matrix (Fin k) (Fin k) ℝ} (hSigma : Sigma.PosDef)
    (c lam : Fin k → ℝ) :
    lam ⬝ᵥ (Sigma *ᵥ lam) - 2 * (lam ⬝ᵥ c) =
      (lam - Sigma⁻¹ *ᵥ c) ⬝ᵥ (Sigma *ᵥ (lam - Sigma⁻¹ *ᵥ c)) - c ⬝ᵥ (Sigma⁻¹ *ᵥ c) := by
  set lamStar := Sigma⁻¹ *ᵥ c
  have hSig : Sigma *ᵥ lamStar = c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSigma.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hsymm_dot : lam ⬝ᵥ (Sigma *ᵥ lamStar) = lamStar ⬝ᵥ (Sigma *ᵥ lam) :=
    (symm_mulVec_dotProduct hSigma.isHermitian.isSymm.eq lam lamStar).trans (dotProduct_comm _ _)
  have hmul : (lam - lamStar) ⬝ᵥ (Sigma *ᵥ (lam - lamStar)) =
      lam ⬝ᵥ (Sigma *ᵥ lam) - 2 * (lam ⬝ᵥ (Sigma *ᵥ lamStar)) + lamStar ⬝ᵥ (Sigma *ᵥ lamStar) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]; linarith
  rw [hmul, hSig, dotProduct_comm lamStar c]; ring

/-- Primal linear representation of `skPred` as $\lambda_*^\top \overline{\mathcal{M}}$ where
$\lambda_* = (\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon)^{-1}(c + \Psi (\Psi^\top
(\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon)^{-1} \Psi)^{-1} \zeta)$ satisfies
$\Psi^\top \lambda_* = \psi$. -/
theorem skPred_eq_blupWeights_dotProduct {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef) {Psi : Matrix (Fin k) (Fin s) ℝ}
    (hPsi : Function.Injective Psi.mulVec) (Mbar : Fin k → ℝ) (psi : Fin s → ℝ) (c : Fin k → ℝ) :
    let Sigma := skTotalCov Sigma_Z Sigma_eps
    let lamStar := Sigma⁻¹ *ᵥ (c + Psi *ᵥ
      ((Psiᵀ * Sigma⁻¹ * Psi)⁻¹ *ᵥ skDiscrepancy Sigma_Z Sigma_eps Psi psi c))
    Psiᵀ *ᵥ lamStar = psi ∧ skPred Sigma_Z Sigma_eps Psi Mbar psi c = lamStar ⬝ᵥ Mbar := by
  intro Sigma lamStar
  set u := skDiscrepancy Sigma_Z Sigma_eps Psi psi c
  set G := Psiᵀ * Sigma⁻¹ * Psi
  set D := G⁻¹
  have hG : G.PosDef := by simpa [G, glsGramMatrix_def] using posDef_glsGramMatrix hSigma hPsi
  have hGD : G * D = 1 := Matrix.mul_nonsing_inv _ hG.det_pos.ne'.isUnit
  have hmul : Psiᵀ *ᵥ (Sigma⁻¹ *ᵥ (Psi *ᵥ (D *ᵥ u))) = u := by
    calc Psiᵀ *ᵥ (Sigma⁻¹ *ᵥ (Psi *ᵥ (D *ᵥ u)))
      _ = (Psiᵀ * (Sigma⁻¹ * (Psi * D))) *ᵥ u := by simp only [Matrix.mulVec_mulVec]
      _ = (G * D) *ᵥ u := by simp only [G, Matrix.mul_assoc]
      _ = u := by rw [hGD, Matrix.one_mulVec]
  have hunb : Psiᵀ *ᵥ lamStar = psi := by
    rw [show lamStar = Sigma⁻¹ *ᵥ c + Sigma⁻¹ *ᵥ (Psi *ᵥ (D *ᵥ u)) from Matrix.mulVec_add _ _ _,
      Matrix.mulVec_add, hmul]; dsimp only [u]; rw [skDiscrepancy_def]; abel
  have hSymm : Sigma⁻¹ᵀ = Sigma⁻¹ := hSigma.inv.isHermitian.isSymm.eq
  have hDsymm : Dᵀ = D := hG.inv.isHermitian.isSymm.eq
  have hbeta : skBetaHat Sigma_Z Sigma_eps Psi Mbar = D *ᵥ (Psiᵀ *ᵥ (Sigma⁻¹ *ᵥ Mbar)) := by
    rw [skBetaHat_def, glsEstimator_def, glsDispersionMatrix_def, glsGramMatrix_def]
  have htrans : ∀ v : Fin s → ℝ,
      v ⬝ᵥ skBetaHat Sigma_Z Sigma_eps Psi Mbar = (Sigma⁻¹ *ᵥ (Psi *ᵥ (D *ᵥ v))) ⬝ᵥ Mbar :=
    fun v ↦ by
      rw [hbeta, symm_mulVec_dotProduct hDsymm v _,
        ← mulVec_transpose_dotProduct Psi (D *ᵥ v) (Sigma⁻¹ *ᵥ Mbar),
        ← symm_mulVec_dotProduct hSymm _ Mbar]
  have h2 : c ⬝ᵥ (Sigma⁻¹ *ᵥ (Psi *ᵥ skBetaHat Sigma_Z Sigma_eps Psi Mbar)) =
      (Sigma⁻¹ *ᵥ (Psi *ᵥ (D *ᵥ (Psiᵀ *ᵥ (Sigma⁻¹ *ᵥ c))))) ⬝ᵥ Mbar := by
    rw [symm_mulVec_dotProduct hSymm c _, dotProduct_comm (Sigma⁻¹ *ᵥ c),
      mulVec_transpose_dotProduct Psi _ (Sigma⁻¹ *ᵥ c), dotProduct_comm _ (Psiᵀ *ᵥ _), htrans]
  refine ⟨hunb, ?_⟩
  rw [skPred_def, Matrix.mulVec_sub, dotProduct_sub, htrans psi, h2,
    symm_mulVec_dotProduct hSymm c Mbar]
  have hlam : lamStar = Sigma⁻¹ *ᵥ c + Sigma⁻¹ *ᵥ (Psi *ᵥ (D *ᵥ psi)) -
      Sigma⁻¹ *ᵥ (Psi *ᵥ (D *ᵥ (Psiᵀ *ᵥ (Sigma⁻¹ *ᵥ c)))) := by
    simp only [lamStar, skDiscrepancy_def, Matrix.mulVec_sub, Matrix.mulVec_add]; abel
  rw [hlam, sub_dotProduct, add_dotProduct]; ring

private lemma skMSE_and_blup_expansion (sigmaXSq : ℝ)
    {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ} (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef)
    {Psi : Matrix (Fin k) (Fin s) ℝ} (hPsi : Function.Injective Psi.mulVec)
    (psi : Fin s → ℝ) (c : Fin k → ℝ) {lam : Fin k → ℝ} (hunb : Psiᵀ *ᵥ lam = psi) :
    let Sigma := skTotalCov Sigma_Z Sigma_eps
    let lamStar := Sigma⁻¹ *ᵥ (c + Psi *ᵥ
      ((Psiᵀ * Sigma⁻¹ * Psi)⁻¹ *ᵥ skDiscrepancy Sigma_Z Sigma_eps Psi psi c))
    sigmaXSq + lam ⬝ᵥ (Sigma *ᵥ lam) - 2 * (lam ⬝ᵥ c) =
      skMSE sigmaXSq Sigma_Z Sigma_eps Psi psi c +
        (lam - lamStar) ⬝ᵥ (Sigma *ᵥ (lam - lamStar)) := by
  intro Sigma lamStar
  set u := skDiscrepancy Sigma_Z Sigma_eps Psi psi c
  set G := Psiᵀ * Sigma⁻¹ * Psi
  set w := G⁻¹ *ᵥ u
  have hunbStar : Psiᵀ *ᵥ lamStar = psi :=
    (skPred_eq_blupWeights_dotProduct hSigma hPsi 0 psi c).1
  have hSig_mul : Sigma *ᵥ lamStar = c + Psi *ᵥ w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSigma.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hSymm : Sigma⁻¹ᵀ = Sigma⁻¹ := hSigma.inv.isHermitian.isSymm.eq
  have hlam_dot_c : lamStar ⬝ᵥ c = c ⬝ᵥ (Sigma⁻¹ *ᵥ c) + (Psiᵀ *ᵥ (Sigma⁻¹ *ᵥ c)) ⬝ᵥ w := by
    rw [show lamStar = Sigma⁻¹ *ᵥ c + Sigma⁻¹ *ᵥ (Psi *ᵥ w) from Matrix.mulVec_add _ _ _,
      add_dotProduct, dotProduct_comm (Sigma⁻¹ *ᵥ c) c,
      ← symm_mulVec_dotProduct hSymm (Psi *ᵥ w) c, mulVec_transpose_dotProduct Psi w _,
      dotProduct_comm w]
  have hlam_quad : lamStar ⬝ᵥ (Sigma *ᵥ lamStar) = lamStar ⬝ᵥ c + psi ⬝ᵥ w := by
    rw [hSig_mul, dotProduct_add, dotProduct_comm lamStar (Psi *ᵥ w),
      mulVec_transpose_dotProduct Psi w lamStar, hunbStar, dotProduct_comm w psi]
  have hsub : psi ⬝ᵥ w - (Psiᵀ *ᵥ (Sigma⁻¹ *ᵥ c)) ⬝ᵥ w = u ⬝ᵥ w := by
    rw [← sub_dotProduct, ← skDiscrepancy_def]
  have horth_Psi : Psiᵀ *ᵥ (lam - lamStar) = 0 := by
    rw [Matrix.mulVec_sub, hunb, hunbStar, sub_self]
  have horth : (lam - lamStar) ⬝ᵥ (Sigma *ᵥ lamStar - c) = 0 := by
    rw [hSig_mul, add_sub_cancel_left, dotProduct_comm,
      mulVec_transpose_dotProduct Psi w (lam - lamStar), horth_Psi, dotProduct_zero]
  have hsymm_dot : lam ⬝ᵥ (Sigma *ᵥ lamStar) = lamStar ⬝ᵥ (Sigma *ᵥ lam) :=
    (symm_mulVec_dotProduct hSigma.isHermitian.isSymm.eq lam lamStar).trans (dotProduct_comm _ _)
  have hquad : (lam - lamStar) ⬝ᵥ (Sigma *ᵥ (lam - lamStar)) =
      lam ⬝ᵥ (Sigma *ᵥ lam) - 2 * (lam ⬝ᵥ (Sigma *ᵥ lamStar)) + lamStar ⬝ᵥ (Sigma *ᵥ lamStar) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]; linarith
  have horth_expand : (lam - lamStar) ⬝ᵥ (Sigma *ᵥ lamStar) = (lam - lamStar) ⬝ᵥ c := by
    rw [dotProduct_sub] at horth; linarith
  rw [sub_dotProduct, sub_dotProduct] at horth_expand
  rw [skMSE_def]; linarith

/-- Unbiasedness of `knownTrendSkPred` for the true response $\psi^\top \beta + Z(x)$. -/
theorem knownTrendSk_unbiased {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (psi beta : Fin s → ℝ) (Psi : Matrix (Fin k) (Fin s) ℝ)
    {Z_x : Ω → ℝ} {Z_sites eps_bar : Fin k → Ω → ℝ}
    (hZx : Integrable Z_x P) (hZs : ∀ i, Integrable (Z_sites i) P)
    (heps : ∀ i, Integrable (eps_bar i) P)
    (hZx0 : ∫ ω, Z_x ω ∂P = 0) (hZs0 : ∀ i, ∫ ω, Z_sites i ω ∂P = 0)
    (heps0 : ∀ i, ∫ ω, eps_bar i ω ∂P = 0)
    (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (hSigmaSymm : (skTotalCov Sigma_Z Sigma_eps).IsSymm) (c : Fin k → ℝ) :
    ∫ ω, knownTrendSkPred psi beta Sigma_Z Sigma_eps Psi c
        (fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω) - (psi ⬝ᵥ beta + Z_x ω) ∂P = 0 := by
  let w : Fin k → ℝ := (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c
  have hform : ∀ ω, knownTrendSkPred psi beta Sigma_Z Sigma_eps Psi c
        (fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω) - (psi ⬝ᵥ beta + Z_x ω) =
      (∑ i : Fin k, w i * (Z_sites i ω + eps_bar i ω)) - Z_x ω := fun ω ↦ by
    rw [knownTrendSkPred_def]
    have hsub : (fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω) - Psi *ᵥ beta =
        fun i ↦ Z_sites i ω + eps_bar i ω := by ext i; simp [add_assoc]
    have hdot : c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ fun i ↦ Z_sites i ω + eps_bar i ω) =
        ∑ i : Fin k, w i * (Z_sites i ω + eps_bar i ω) :=
      symm_mulVec_dotProduct hSigmaSymm.inv.eq c _
    rw [hsub, hdot]; ring
  simp_rw [hform]
  have hterm : ∀ i : Fin k, Integrable (fun ω ↦ w i * (Z_sites i ω + eps_bar i ω)) P :=
    fun i ↦ ((hZs i).add (heps i)).const_mul _
  rw [integral_sub (integrable_finsetSum _ fun i _ ↦ hterm i) hZx, hZx0, sub_zero,
    integral_finsetSum (f := fun i ω ↦ w i * (Z_sites i ω + eps_bar i ω)) Finset.univ
      fun i _ ↦ hterm i]
  simp [integral_const_mul, integral_add (hZs _) (heps _), hZs0, heps0]

section ProbabilisticBLPAndBLUP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z_x : Ω → ℝ} {Z_sites eps_bar : Fin k → Ω → ℝ}
  {sigmaXSq : ℝ} {c : Fin k → ℝ} {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}

private lemma variance_linear_comb_sk
    (hZx : MemLp Z_x 2 P) (hZs : ∀ i, MemLp (Z_sites i) 2 P)
    (heps : ∀ i, MemLp (eps_bar i) 2 P)
    (huncorr : ∀ i j, cov[Z_sites i, eps_bar j; P] = 0)
    (hx_uncorr : ∀ j, cov[Z_x, eps_bar j; P] = 0)
    (hsigmaX : Var[Z_x; P] = sigmaXSq) (hc : ∀ i, cov[Z_x, Z_sites i; P] = c i)
    (hSigmaZ : ∀ i j, cov[Z_sites i, Z_sites j; P] = Sigma_Z i j)
    (hSigmaEps : ∀ i j, cov[eps_bar i, eps_bar j; P] = Sigma_eps i j) (lam : Fin k → ℝ) :
    Var[fun ω ↦ Z_x ω - ∑ i : Fin k, lam i * (Z_sites i ω + eps_bar i ω); P] =
      sigmaXSq + lam ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps) *ᵥ lam) - 2 * (lam ⬝ᵥ c) := by
  let S : Ω → ℝ := fun ω ↦ ∑ i : Fin k, lam i * (Z_sites i ω + eps_bar i ω)
  have hSLp : MemLp S 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ ((hZs i).add (heps i)).const_mul (lam i)
  have hcov_xS : cov[Z_x, S; P] = lam ⬝ᵥ c := by
    rw [covariance_comm]
    have hsum := covariance_fun_sum_left (μ := P)
      (X := fun i ω ↦ lam i * (Z_sites i ω + eps_bar i ω))
      (fun i ↦ ((hZs i).add (heps i)).const_mul (lam i)) hZx
    change cov[S, Z_x; P] = lam ⬝ᵥ c; rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_const_mul_left, covariance_comm,
      show (fun ω ↦ Z_sites i ω + eps_bar i ω) = Z_sites i + eps_bar i from rfl,
      covariance_add_right hZx (hZs i) (heps i), hc i, hx_uncorr i, add_zero]
  have hvarS : Var[S; P] = lam ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps) *ᵥ lam) := by
    have hsum := variance_fun_sum (μ := P)
      (X := fun i ω ↦ lam i * (Z_sites i ω + eps_bar i ω))
      fun i ↦ ((hZs i).add (heps i)).const_mul (lam i)
    change Var[S; P] = _; rw [hsum]
    have hterm : ∀ i j : Fin k,
        cov[fun ω ↦ lam i * (Z_sites i ω + eps_bar i ω),
          fun ω ↦ lam j * (Z_sites j ω + eps_bar j ω); P] =
          lam i * (Sigma_Z i j + Sigma_eps i j) * lam j := fun i j ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right,
        show (fun ω ↦ Z_sites i ω + eps_bar i ω) = Z_sites i + eps_bar i from rfl,
        show (fun ω ↦ Z_sites j ω + eps_bar j ω) = Z_sites j + eps_bar j from rfl,
        covariance_add_left (hZs i) (heps i) ((hZs j).add (heps j)),
        covariance_add_right (hZs i) (hZs j) (heps j),
        covariance_add_right (heps i) (hZs j) (heps j),
        hSigmaZ i j, hSigmaEps i j, huncorr i j, covariance_comm (eps_bar i) (Z_sites j),
        huncorr j i]; ring
    simp only [hterm, dotProduct, Matrix.mulVec, skTotalCov_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [variance_fun_sub hZx hSLp, hsigmaX, hcov_xS, hvarS]; ring

section ZeroMeanModel

variable (hZx : MemLp Z_x 2 P) (hZs : ∀ i, MemLp (Z_sites i) 2 P)
  (heps : ∀ i, MemLp (eps_bar i) 2 P)
  (hZx0 : ∫ ω, Z_x ω ∂P = 0) (hZs0 : ∀ i, ∫ ω, Z_sites i ω ∂P = 0)
  (heps0 : ∀ i, ∫ ω, eps_bar i ω ∂P = 0)
  (huncorr : ∀ i j, cov[Z_sites i, eps_bar j; P] = 0)
  (hx_uncorr : ∀ j, cov[Z_x, eps_bar j; P] = 0)
  (hsigmaX : Var[Z_x; P] = sigmaXSq) (hc : ∀ i, cov[Z_x, Z_sites i; P] = c i)
  (hSigmaZ : ∀ i j, cov[Z_sites i, Z_sites j; P] = Sigma_Z i j)
  (hSigmaEps : ∀ i j, cov[eps_bar i, eps_bar j; P] = Sigma_eps i j)

include hZx hZs heps hZx0 hZs0 heps0 huncorr hx_uncorr hsigmaX hc hSigmaZ hSigmaEps

/-- Exact MSE expansion for any affine predictor $\lambda_0 + \lambda^\top
\overline{\mathcal{M}}$. -/
theorem knownTrendSk_linear_mse_eq (psi beta : Fin s → ℝ) (Psi : Matrix (Fin k) (Fin s) ℝ)
    (lam0 : ℝ) (lam : Fin k → ℝ) :
    ∫ ω, ((psi ⬝ᵥ beta + Z_x ω) -
        (lam0 + lam ⬝ᵥ fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω)) ^ 2 ∂P =
      (psi ⬝ᵥ beta - lam0 - lam ⬝ᵥ (Psi *ᵥ beta)) ^ 2 +
        (sigmaXSq + lam ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps) *ᵥ lam) - 2 * (lam ⬝ᵥ c)) := by
  let W : Ω → ℝ := fun ω ↦ Z_x ω - ∑ i : Fin k, lam i * (Z_sites i ω + eps_bar i ω)
  let b : ℝ := psi ⬝ᵥ beta - lam0 - lam ⬝ᵥ (Psi *ᵥ beta)
  have hterm_int : ∀ i : Fin k, Integrable (fun ω ↦ lam i * (Z_sites i ω + eps_bar i ω)) P :=
    fun i ↦ (((hZs i).integrable one_le_two).add ((heps i).integrable one_le_two)).const_mul _
  have hWLp : MemLp W 2 P :=
    hZx.sub (memLp_finsetSum Finset.univ fun i _ ↦ ((hZs i).add (heps i)).const_mul (lam i))
  have hWmean : ∫ ω, W ω ∂P = 0 := by
    rw [integral_sub (hZx.integrable one_le_two) (integrable_finsetSum _ fun i _ ↦ hterm_int i),
      hZx0, zero_sub]
    have hsum_eq : (∫ a, ∑ i : Fin k, lam i * (Z_sites i a + eps_bar i a) ∂P) = 0 := by
      rw [integral_finsetSum (f := fun i a ↦ lam i * (Z_sites i a + eps_bar i a)) Finset.univ
        fun i _ ↦ hterm_int i]
      simp [integral_const_mul, integral_add ((hZs _).integrable one_le_two)
        ((heps _).integrable one_le_two), hZs0, heps0]
    rw [hsum_eq, neg_zero]
  have hdiff : (fun ω ↦ ((psi ⬝ᵥ beta + Z_x ω) -
      (lam0 + lam ⬝ᵥ fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω)) ^ 2) =
      fun ω ↦ (b ^ 2 + 2 * b * W ω) + W ω ^ 2 := by
    ext ω; simp only [b, W, dotProduct]
    have hsum : ∑ i : Fin k, lam i * ((Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω) =
        (∑ i : Fin k, lam i * (Psi *ᵥ beta) i) +
          ∑ i : Fin k, lam i * (Z_sites i ω + eps_bar i ω) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring
  rw [hdiff]
  have hlin_int : Integrable (fun ω ↦ b ^ 2 + 2 * b * W ω) P :=
    (integrable_const (b ^ 2)).add ((hWLp.integrable one_le_two).const_mul (2 * b))
  have hlin_eq : ∫ ω, b ^ 2 + 2 * b * W ω ∂P = b ^ 2 := by
    rw [integral_add (integrable_const (b ^ 2)) ((hWLp.integrable one_le_two).const_mul (2 * b)),
      integral_const, probReal_univ, one_smul, integral_const_mul, hWmean, mul_zero, add_zero]
  rw [integral_add hlin_int hWLp.integrable_sq, hlin_eq,
    ← variance_of_integral_eq_zero hWLp.aemeasurable hWmean,
    variance_linear_comb_sk hZx hZs heps huncorr hx_uncorr hsigmaX hc hSigmaZ hSigmaEps lam]

/-- Global BLP optimality of `knownTrendSkPred` achieving `knownTrendSkMSE`. -/
theorem knownTrendSk_blp_mse_le (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef)
    (psi beta : Fin s → ℝ) (Psi : Matrix (Fin k) (Fin s) ℝ) (lam0 : ℝ) (lam : Fin k → ℝ) :
    knownTrendSkMSE sigmaXSq Sigma_Z Sigma_eps c ≤
      ∫ ω, ((psi ⬝ᵥ beta + Z_x ω) -
        (lam0 + lam ⬝ᵥ fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω)) ^ 2 ∂P := by
  rw [knownTrendSk_linear_mse_eq hZx hZs heps hZx0 hZs0 heps0 huncorr hx_uncorr
    hsigmaX hc hSigmaZ hSigmaEps, knownTrendSkMSE_def]
  have hquad := quad_complete_sq hSigma c lam
  have hquad_nn : 0 ≤ (lam - (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c) ⬝ᵥ
      (skTotalCov Sigma_Z Sigma_eps *ᵥ (lam - (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c)) := by
    simpa only [star_trivial] using
      hSigma.posSemidef.dotProduct_mulVec_nonneg (lam - (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c)
  linarith [sq_nonneg (psi ⬝ᵥ beta - lam0 - lam ⬝ᵥ (Psi *ᵥ beta))]

/-- Unique BLP optimality (`iff`) for `knownTrendSkPred`: equality with `knownTrendSkMSE` holds iff
$\lambda = (\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon)^{-1} c$ and
$\lambda_0 = \psi^\top \beta - \lambda^\top \Psi \beta$. -/
theorem knownTrendSk_blp_mse_eq_iff (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef)
    (psi beta : Fin s → ℝ) (Psi : Matrix (Fin k) (Fin s) ℝ) (lam0 : ℝ) (lam : Fin k → ℝ) :
    ∫ ω, ((psi ⬝ᵥ beta + Z_x ω) -
        (lam0 + lam ⬝ᵥ fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω)) ^ 2 ∂P =
        knownTrendSkMSE sigmaXSq Sigma_Z Sigma_eps c ↔
      lam0 = psi ⬝ᵥ beta - lam ⬝ᵥ (Psi *ᵥ beta) ∧
        lam = (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c := by
  rw [knownTrendSk_linear_mse_eq hZx hZs heps hZx0 hZs0 heps0 huncorr hx_uncorr
    hsigmaX hc hSigmaZ hSigmaEps, knownTrendSkMSE_def]
  set Sigma := skTotalCov Sigma_Z Sigma_eps
  set lamStar := Sigma⁻¹ *ᵥ c
  have hquad := quad_complete_sq hSigma c lam
  have hquad_nn : 0 ≤ (lam - lamStar) ⬝ᵥ (Sigma *ᵥ (lam - lamStar)) := by
    simpa using hSigma.posSemidef.dotProduct_mulVec_nonneg (lam - lamStar)
  have hsq_nn := sq_nonneg (psi ⬝ᵥ beta - lam0 - lam ⬝ᵥ (Psi *ᵥ beta))
  constructor
  · intro heq
    have hsq0 : (psi ⬝ᵥ beta - lam0 - lam ⬝ᵥ (Psi *ᵥ beta)) ^ 2 = 0 := by linarith
    have hq0 : (lam - lamStar) ⬝ᵥ (Sigma *ᵥ (lam - lamStar)) = 0 := by linarith
    refine ⟨by linarith [sq_eq_zero_iff.mp hsq0], ?_⟩
    by_contra hne
    have hpos := hSigma.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos; linarith
  · rintro ⟨rfl, rfl⟩
    have hq0 : (lamStar - lamStar) ⬝ᵥ (Sigma *ᵥ (lamStar - lamStar)) = 0 := by simp
    linarith

/-- Exact MSE identity for any uniformly unbiased linear predictor
$\lambda^\top \overline{\mathcal{M}}$ satisfying $\Psi^\top \lambda = \psi$. -/
theorem skPred_blup_mse_eq (Psi : Matrix (Fin k) (Fin s) ℝ) (psi : Fin s → ℝ) {lam : Fin k → ℝ}
    (hunb : Psiᵀ *ᵥ lam = psi) (beta : Fin s → ℝ) :
    ∫ ω, ((psi ⬝ᵥ beta + Z_x ω) -
        (lam ⬝ᵥ fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω)) ^ 2 ∂P =
      sigmaXSq + lam ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps) *ᵥ lam) - 2 * (lam ⬝ᵥ c) := by
  have hmean : lam ⬝ᵥ (Psi *ᵥ beta) = psi ⬝ᵥ beta := by
    rw [dotProduct_comm, mulVec_transpose_dotProduct Psi beta lam, hunb, dotProduct_comm]
  have h1 := knownTrendSk_linear_mse_eq hZx hZs heps hZx0 hZs0 heps0 huncorr
    hx_uncorr hsigmaX hc hSigmaZ hSigmaEps psi beta Psi 0 lam
  simp only [sub_zero, zero_add, hmean, sub_self] at h1
  linarith [show (0 : ℝ) ^ 2 = 0 by ring]

/-- Universal Kriging / Stochastic Kriging Gauss–Markov BLUP optimality: among all linear
predictors $\lambda^\top \overline{\mathcal{M}}$
that are uniformly unbiased ($\Psi^\top \lambda = \psi$), `skPred` achieves the minimum MSE
`skMSE`. -/
theorem skPred_blup_mse_le (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef)
    {Psi : Matrix (Fin k) (Fin s) ℝ} (hPsi : Function.Injective Psi.mulVec) (psi : Fin s → ℝ)
    {lam : Fin k → ℝ} (hunb : Psiᵀ *ᵥ lam = psi) (beta : Fin s → ℝ) :
    skMSE sigmaXSq Sigma_Z Sigma_eps Psi psi c ≤
      ∫ ω, ((psi ⬝ᵥ beta + Z_x ω) -
        (lam ⬝ᵥ fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω)) ^ 2 ∂P := by
  rw [skPred_blup_mse_eq hZx hZs heps hZx0 hZs0 heps0 huncorr hx_uncorr hsigmaX hc hSigmaZ
      hSigmaEps Psi psi hunb beta, skMSE_and_blup_expansion sigmaXSq hSigma hPsi psi c hunb]
  have hnn : 0 ≤ (lam - (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ (c + Psi *ᵥ
      ((Psiᵀ * (skTotalCov Sigma_Z Sigma_eps)⁻¹ * Psi)⁻¹ *ᵥ
        skDiscrepancy Sigma_Z Sigma_eps Psi psi c))) ⬝ᵥ
      (skTotalCov Sigma_Z Sigma_eps *ᵥ (lam - (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ (c + Psi *ᵥ
        ((Psiᵀ * (skTotalCov Sigma_Z Sigma_eps)⁻¹ * Psi)⁻¹ *ᵥ
          skDiscrepancy Sigma_Z Sigma_eps Psi psi c)))) := by
    simpa only [star_trivial] using hSigma.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- Unique Universal SK Gauss–Markov BLUP optimality (`iff`): equality with `skMSE` holds iff
$\lambda$ equals the Universal SK weights
$(\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon)^{-1}(c + \Psi (\Psi^\top
(\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon)^{-1} \Psi)^{-1} \zeta)$. -/
theorem skPred_blup_mse_eq_iff (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef)
    {Psi : Matrix (Fin k) (Fin s) ℝ} (hPsi : Function.Injective Psi.mulVec) (psi : Fin s → ℝ)
    {lam : Fin k → ℝ} (hunb : Psiᵀ *ᵥ lam = psi) (beta : Fin s → ℝ) :
    ∫ ω, ((psi ⬝ᵥ beta + Z_x ω) -
        (lam ⬝ᵥ fun i ↦ (Psi *ᵥ beta) i + Z_sites i ω + eps_bar i ω)) ^ 2 ∂P =
        skMSE sigmaXSq Sigma_Z Sigma_eps Psi psi c ↔
      lam = (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ (c + Psi *ᵥ
        ((Psiᵀ * (skTotalCov Sigma_Z Sigma_eps)⁻¹ * Psi)⁻¹ *ᵥ
          skDiscrepancy Sigma_Z Sigma_eps Psi psi c)) := by
  rw [skPred_blup_mse_eq hZx hZs heps hZx0 hZs0 heps0 huncorr hx_uncorr hsigmaX hc hSigmaZ
      hSigmaEps Psi psi hunb beta, skMSE_and_blup_expansion sigmaXSq hSigma hPsi psi c hunb]
  set Sigma := skTotalCov Sigma_Z Sigma_eps
  set lamStar := Sigma⁻¹ *ᵥ (c + Psi *ᵥ ((Psiᵀ * Sigma⁻¹ * Psi)⁻¹ *ᵥ
    skDiscrepancy Sigma_Z Sigma_eps Psi psi c))
  constructor
  · intro heq
    have hq0 : (lam - lamStar) ⬝ᵥ (Sigma *ᵥ (lam - lamStar)) = 0 := by linarith
    by_contra hne
    have hpos := hSigma.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos; linarith
  · intro hlam
    have hq0 : (lam - lamStar) ⬝ᵥ (Sigma *ᵥ (lam - lamStar)) = 0 := by simp [hlam]
    linarith

end ZeroMeanModel

end ProbabilisticBLPAndBLUP

end KnownTrendAndUniversalBLUP

/-! ### 2. Joint Multivariate Gaussian Law and Conditional Distribution -/

section GaussianConditional

variable {k : ℕ}

/-- Joint mean vector $(\mu_x, \mu_{\mathrm{sites}}) \in \mathbb{R}^{1 + k}$ for the multivariate
Gaussian stochastic Kriging vector $(\mathcal{M}(x), \overline{\mathcal{M}})$. -/
noncomputable def skJointMean (mu_x : ℝ) (mu_sites : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin k) := WithLp.toLp 2 (Sum.elim (fun _ ↦ mu_x) mu_sites)

lemma skJointMean_def (mu_x : ℝ) (mu_sites : Fin k → ℝ) :
    skJointMean mu_x mu_sites = WithLp.toLp 2 (Sum.elim (fun _ ↦ mu_x) mu_sites) := by
  delta skJointMean; rfl

/-- Joint $(1 + k) \times (1 + k)$ stochastic Kriging covariance matrix
$\begin{psmallmatrix} \sigma_x^2 & c^\top \\ c & \Sigma_{\mathcal{Z}} + \Sigma_\varepsilon
\end{psmallmatrix}$. -/
def skJointCov (sigmaXSq : ℝ) (c : Fin k → ℝ) (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin 1 ⊕ Fin k) (Fin 1 ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ sigmaXSq) (Matrix.of fun _ j ↦ c j)
    (Matrix.of fun i _ ↦ c i) (skTotalCov Sigma_Z Sigma_eps)

lemma skJointCov_def (sigmaXSq : ℝ) (c : Fin k → ℝ)
    (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ) :
    skJointCov sigmaXSq c Sigma_Z Sigma_eps =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ sigmaXSq) (Matrix.of fun _ j ↦ c j)
        (Matrix.of fun i _ ↦ c i) (skTotalCov Sigma_Z Sigma_eps) := by
  delta skJointCov; rfl

/-- Positive semidefiniteness of `skJointCov` from positive semidefiniteness of the extrinsic
$(1 + k) \times (1 + k)$ block matrix and $\Sigma_\varepsilon$. -/
theorem posSemidef_skJointCov {sigmaXSq : ℝ} {c : Fin k → ℝ}
    {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hZ : (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ sigmaXSq)
      (Matrix.of fun (_ : Fin 1) j ↦ c j) (Matrix.of fun i (_ : Fin 1) ↦ c i) Sigma_Z).PosSemidef)
    (heps : Sigma_eps.PosSemidef) : (skJointCov sigmaXSq c Sigma_Z Sigma_eps).PosSemidef := by
  have heq : skJointCov sigmaXSq c Sigma_Z Sigma_eps =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ sigmaXSq)
        (Matrix.of fun (_ : Fin 1) j ↦ c j) (Matrix.of fun i (_ : Fin 1) ↦ c i) Sigma_Z +
        Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin k) ℝ)
          (0 : Matrix (Fin k) (Fin 1) ℝ) Sigma_eps := by
    ext (i | i) (j | j) <;> simp [skJointCov_def, skTotalCov_def]
  have heps_blk : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (0 : Matrix (Fin 1) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin 1) ℝ) Sigma_eps).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero (by ext i j; simp) heps.isHermitian)
      fun x ↦ ?_
    have hmul : (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ)
        (0 : Matrix (Fin 1) (Fin k) ℝ) (0 : Matrix (Fin k) (Fin 1) ℝ) Sigma_eps) *ᵥ x =
        Sum.elim (0 : Fin 1 → ℝ) (Sigma_eps *ᵥ (x ∘ Sum.inr)) := by
      ext (i | i) <;> simp [Matrix.fromBlocks_mulVec]
    rw [hmul, star_trivial]
    simpa [dotProduct, Fintype.sum_sum_type] using heps.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  exact heq ▸ hZ.add heps_blk

/-- Positive definiteness of `skJointCov` from positive definiteness of
$\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon$ and strict positivity of the Schur complement
$\sigma_x^2 - c^\top (\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon)^{-1} c$. -/
theorem posDef_skJointCov {sigmaXSq : ℝ} {c : Fin k → ℝ}
    {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef)
    (hschur : 0 < knownTrendSkMSE sigmaXSq Sigma_Z Sigma_eps c) :
    (skJointCov sigmaXSq c Sigma_Z Sigma_eps).PosDef := by
  let S := skJointCov sigmaXSq c Sigma_Z Sigma_eps
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ sigmaXSq
  let B : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ j ↦ c j
  let D : Matrix (Fin k) (Fin k) ℝ := skTotalCov Sigma_Z Sigma_eps
  have hBconj : Bᴴ = Matrix.of fun i (_ : Fin 1) ↦ c i := by ext i j; simp [B]
  have hS_eq : S = Matrix.fromBlocks A B Bᴴ D := by rw [hBconj]; rfl
  have hHermA : A.IsHermitian := by rw [Matrix.isHermitian_iff_isSymm]; ext i j; rfl
  have hHerm : S.IsHermitian := hS_eq ▸ Matrix.IsHermitian.fromBlocks hHermA rfl hSigma.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun z hz ↦ ?_
  let _ : Invertible D := hSigma.isUnit.invertible
  let x : Fin 1 → ℝ := z ∘ Sum.inl
  let y : Fin k → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x y := by ext (i | i) <;> rfl
  have hS_goal : star z ⬝ᵥ (S *ᵥ z) =
      star (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks A B Bᴴ D *ᵥ Sum.elim x y) := by rw [← hz_eq, hS_eq]
  rw [hS_goal, star_trivial]
  have hentry : (A - B * D⁻¹ * Bᴴ) 0 0 = knownTrendSkMSE sigmaXSq Sigma_Z Sigma_eps c := by
    simp only [A, B, D, knownTrendSkMSE_def, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul,
      Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by ring
  have h0 : Sum.elim x y ⬝ᵥ (Matrix.fromBlocks A B Bᴴ D *ᵥ Sum.elim x y) =
      (((D⁻¹ * Bᴴ) *ᵥ x + y) ⬝ᵥ (D *ᵥ ((D⁻¹ * Bᴴ) *ᵥ x + y))) +
        x ⬝ᵥ ((A - B * D⁻¹ * Bᴴ) *ᵥ x) := by
    simpa only [star_trivial, ← Matrix.dotProduct_mulVec] using
      Matrix.schur_complement_eq₂₂ A B (D := D) x y hSigma.isHermitian
  have h1 : x ⬝ᵥ ((A - B * D⁻¹ * Bᴴ) *ᵥ x) =
      knownTrendSkMSE sigmaXSq Sigma_Z Sigma_eps c * x 0 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, hentry]; ring
  rw [h0, h1]
  by_cases hx0 : x 0 = 0
  · have hx_zero : x = 0 := by ext i; fin_cases i; exact hx0
    have hy_ne : y ≠ 0 := fun hy0 ↦ hz (by rw [hz_eq, hx_zero, hy0]; ext (i | i) <;> rfl)
    rw [hx0, sq, mul_zero, mul_zero, add_zero, hx_zero, Matrix.mulVec_zero, zero_add]
    simpa using hSigma.dotProduct_mulVec_pos hy_ne
  · have hy_nn : 0 ≤ ((D⁻¹ * Bᴴ) *ᵥ x + y) ⬝ᵥ (D *ᵥ ((D⁻¹ * Bᴴ) *ᵥ x + y)) := by
      simpa using hSigma.posSemidef.dotProduct_mulVec_nonneg ((D⁻¹ * Bᴴ) *ᵥ x + y)
    linarith [mul_pos hschur (sq_pos_of_ne_zero hx0)]

private lemma gaussianCondMean_skJointMean_apply (mu_x : ℝ) (mu_sites : Fin k → ℝ)
    (sigmaXSq : ℝ) (c : Fin k → ℝ) {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef) (x_obs : EuclideanSpace ℝ (Fin k)) :
    ((skJointMean mu_x mu_sites).gaussianCondMean
      (skJointCov sigmaXSq c Sigma_Z Sigma_eps) x_obs) 0 =
      mu_x + c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ (x_obs.ofLp - mu_sites)) := by
  have hsub22 : (skJointCov sigmaXSq c Sigma_Z Sigma_eps).submatrix Sum.inr Sum.inr =
      skTotalCov Sigma_Z Sigma_eps := by ext a b; rfl
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ (hsub22 ▸ hSigma) x_obs]
  have hm1 : ((EuclideanSpace.sumEquivProd (skJointMean mu_x mu_sites)).1).ofLp 0 = mu_x := rfl
  have hm2 : ((EuclideanSpace.sumEquivProd (skJointMean mu_x mu_sites)).2).ofLp = mu_sites := rfl
  have hsub12 : (skJointCov sigmaXSq c Sigma_Z Sigma_eps).submatrix Sum.inl Sum.inr =
      Matrix.of fun (_ : Fin 1) j ↦ c j := by ext a b; fin_cases a; rfl
  change ((EuclideanSpace.sumEquivProd (skJointMean mu_x mu_sites)).1).ofLp 0 +
      (((skJointCov sigmaXSq c Sigma_Z Sigma_eps).submatrix Sum.inl Sum.inr *
        ((skJointCov sigmaXSq c Sigma_Z Sigma_eps).submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
        (x_obs - (EuclideanSpace.sumEquivProd (skJointMean mu_x mu_sites)).2)).ofLp 0 = _
  rw [hm1, hsub12, hsub22]
  simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_sub, hm2, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _

/-- Joint Gaussian conditional distribution theorem: for
$(\mathcal{M}(x), \overline{\mathcal{M}}) \sim \mathcal{N}_{1 + k}\left((\psi^\top \beta,
\Psi \beta), \Sigma\right)$ with positive-definite observed covariance
$\Sigma_{\mathcal{Z}} + \Sigma_\varepsilon$, the regular conditional law of $\mathcal{M}(x)$
given $\overline{\mathcal{M}}$ coincides a.e. with the univariate Gaussian having mean
`knownTrendSkPred` and variance `knownTrendSkMSE`. -/
theorem condDistrib_sk_eq {s : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ (Fin 1 ⊕ Fin k)} {psi beta : Fin s → ℝ}
    {Psi : Matrix (Fin k) (Fin s) ℝ} {sigmaXSq : ℝ} {c : Fin k → ℝ}
    {Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ}
    (hX : HasLaw X
      (multivariateGaussian (skJointMean (psi ⬝ᵥ beta) (Psi *ᵥ beta))
        (skJointCov sigmaXSq c Sigma_Z Sigma_eps)) P)
    (hjoint : (skJointCov sigmaXSq c Sigma_Z Sigma_eps).PosSemidef)
    (hSigma : (skTotalCov Sigma_Z Sigma_eps).PosDef) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)]
      fun x_obs ↦
        multivariateGaussian
          (WithLp.toLp 2 fun _ : Fin 1 ↦
            knownTrendSkPred psi beta Sigma_Z Sigma_eps Psi c x_obs.ofLp)
          (Matrix.of fun _ _ : Fin 1 ↦ knownTrendSkMSE sigmaXSq Sigma_Z Sigma_eps c) := by
  filter_upwards [TauCeti.Probability.condDistrib_multivariateGaussian X
    (skJointMean (psi ⬝ᵥ beta) (Psi *ᵥ beta)) hX hjoint] with x_obs hx
  rw [hx]
  have hsub22 : (skJointCov sigmaXSq c Sigma_Z Sigma_eps).submatrix Sum.inr Sum.inr =
      skTotalCov Sigma_Z Sigma_eps := by ext a b; rfl
  have hmean : (skJointMean (psi ⬝ᵥ beta) (Psi *ᵥ beta)).gaussianCondMean
        (skJointCov sigmaXSq c Sigma_Z Sigma_eps) x_obs =
      WithLp.toLp 2 fun _ : Fin 1 ↦
        knownTrendSkPred psi beta Sigma_Z Sigma_eps Psi c x_obs.ofLp := by
    ext i; fin_cases i
    change ((skJointMean (psi ⬝ᵥ beta) (Psi *ᵥ beta)).gaussianCondMean
        (skJointCov sigmaXSq c Sigma_Z Sigma_eps) x_obs) 0 =
      knownTrendSkPred psi beta Sigma_Z Sigma_eps Psi c x_obs.ofLp
    rw [gaussianCondMean_skJointMean_apply _ _ _ _ hSigma x_obs, knownTrendSkPred_def]
  have hsub11 : (skJointCov sigmaXSq c Sigma_Z Sigma_eps).submatrix Sum.inl Sum.inl =
      Matrix.of fun (_ _ : Fin 1) ↦ sigmaXSq := by ext a b; fin_cases a; fin_cases b; rfl
  have hsub12 : (skJointCov sigmaXSq c Sigma_Z Sigma_eps).submatrix Sum.inl Sum.inr =
      Matrix.of fun (_ : Fin 1) j ↦ c j := by ext a b; fin_cases a; rfl
  have hsub21 : (skJointCov sigmaXSq c Sigma_Z Sigma_eps).submatrix Sum.inr Sum.inl =
      Matrix.of fun i (_ : Fin 1) ↦ c i := by ext a b; fin_cases b; rfl
  have hcov : (skJointCov sigmaXSq c Sigma_Z Sigma_eps).gaussianCondCov =
      Matrix.of fun _ _ : Fin 1 ↦ knownTrendSkMSE sigmaXSq Sigma_Z Sigma_eps c := by
    rw [Matrix.gaussianCondCov_of_posDef (hsub22 ▸ hSigma), hsub11, hsub12, hsub21, hsub22]
    ext i j; fin_cases i; fin_cases j
    simp only [knownTrendSkMSE_def, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ by ring
  rw [EuclideanSpace.gaussianCondKernel_apply, hmean, hcov]

end GaussianConditional

/-! ### 3. Source Discrepancy Counterexamples and Concrete `M = 2, k = 3` Witness -/

section ErrataAndWitnesses

/-- Literal discrepancy vector from `\label{larpce_mse_pred}` using an arbitrary trend vector `f`
in place of the LAR-PCE basis evaluation `psi`. -/
noncomputable def skLiteralDiscrepancy {k s : ℕ} (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (f : Fin s → ℝ) (c : Fin k → ℝ) : Fin s → ℝ :=
  f - Psiᵀ *ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c)

lemma skLiteralDiscrepancy_def {k s : ℕ} (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (f : Fin s → ℝ) (c : Fin k → ℝ) :
    skLiteralDiscrepancy Sigma_Z Sigma_eps Psi f c =
      f - Psiᵀ *ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c) := by
  delta skLiteralDiscrepancy; rfl

/-- Literal MSE formula from `\label{larpce_mse_pred}` using `skLiteralDiscrepancy` with `f`
instead of `psi`. -/
noncomputable def skLiteralMSE {k s : ℕ} (sigmaXSq : ℝ)
    (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (f : Fin s → ℝ) (c : Fin k → ℝ) : ℝ :=
  sigmaXSq - c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c) +
    skLiteralDiscrepancy Sigma_Z Sigma_eps Psi f c ⬝ᵥ
      ((Psiᵀ * (skTotalCov Sigma_Z Sigma_eps)⁻¹ * Psi)⁻¹ *ᵥ
        skLiteralDiscrepancy Sigma_Z Sigma_eps Psi f c)

lemma skLiteralMSE_def {k s : ℕ} (sigmaXSq : ℝ) (Sigma_Z Sigma_eps : Matrix (Fin k) (Fin k) ℝ)
    (Psi : Matrix (Fin k) (Fin s) ℝ) (f : Fin s → ℝ) (c : Fin k → ℝ) :
    skLiteralMSE sigmaXSq Sigma_Z Sigma_eps Psi f c =
      sigmaXSq - c ⬝ᵥ ((skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c) +
        skLiteralDiscrepancy Sigma_Z Sigma_eps Psi f c ⬝ᵥ
          ((Psiᵀ * (skTotalCov Sigma_Z Sigma_eps)⁻¹ * Psi)⁻¹ *ᵥ
            skLiteralDiscrepancy Sigma_Z Sigma_eps Psi f c) := by
  delta skLiteralMSE; rfl

/-- Genuine-carrier counterexample for the trend-vector mismatch in `\label{larpce_mse_pred}`:
on $M = 2, k = 3$ with `triPts`, `Psi = affineDesign triPts`,
`Sigma_Z = gaussianCorrelationMatrix triPts 1`, positive-definite diagonal intrinsic noise
`Sigma_eps = skDiagNoiseCov (fun _ ↦ 2) (fun _ ↦ 1)`, and genuine Gaussian cross-correlation
`c = gaussianCrossCorrVec triPts 1 (triPts 0)`, substituting `f = ![2, 0, 0]` in place of the
PCE basis vector `psi = Psi.row 0 = ![1, 0, 0]` gives `skLiteralMSE = 9 ≠ 2 = krigingVariance`
(`ProbabilityTheory.krigingVariance`). -/
theorem erratum_larpce_mse_pred_f_vs_psi_ne :
    let Sigma_Z := gaussianCorrelationMatrix triPts 1
    let Sigma_eps := skDiagNoiseCov (fun _ : Fin 3 ↦ (2 : ℝ)) (fun _ : Fin 3 ↦ 1)
    let Psi := affineDesign triPts
    let psi : Fin 3 → ℝ := Psi.row 0
    let f : Fin 3 → ℝ := ![2, 0, 0]
    let c : Fin 3 → ℝ := gaussianCrossCorrVec triPts 1 (triPts 0)
    (skTotalCov Sigma_Z Sigma_eps).PosDef ∧
      Function.Injective Psi.mulVec ∧
      skLiteralMSE 1 Sigma_Z Sigma_eps Psi f c ≠
        krigingVariance (skTotalCov Sigma_Z Sigma_eps) Psi 1 1 psi c := by
  intro Sigma_Z Sigma_eps Psi psi f c
  have hZ := posDef_gaussianCorrelationMatrix triPts_injective one_pos
  have heps := posDef_skDiagNoiseCov (V := fun _ : Fin 3 ↦ (2 : ℝ)) (n := fun _ ↦ 1)
    (fun _ ↦ two_pos) (fun _ ↦ one_pos)
  have hSigma := posDef_skTotalCov_of_posDef_left hZ heps.posSemidef
  have hPsi := injective_mulVec_affineDesign_triPts
  refine ⟨hSigma, hPsi, ?_⟩
  have hPsiT : Function.Injective Psiᵀ.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0; have h1 := congrFun huv 1; have h2 := congrFun huv 2
    simp only [Psi, affineDesign_def, triPts_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, PiLp.toLp_apply] at h0 h1 h2
    have hv1 : u 1 = v 1 := by linarith
    have hv2 : u 2 = v 2 := by linarith
    have hv0 : u 0 = v 0 := by linarith
    ext j; fin_cases j <;> assumption
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  have he₀_psi : Psiᵀ *ᵥ e₀ = psi := by
    ext j; fin_cases j <;>
      simp [Psi, psi, e₀, affineDesign_def, triPts_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  have he₀_f : Psiᵀ *ᵥ ((2 : ℝ) • e₀) = f := by
    rw [Matrix.mulVec_smul, he₀_psi]
    ext j; fin_cases j <;> simp [Psi, psi, f, affineDesign_def, triPts_def]
  have hmse_of_unb : ∀ (g lam : Fin 3 → ℝ), Psiᵀ *ᵥ lam = g →
      skMSE 1 Sigma_Z Sigma_eps Psi g c =
        1 + lam ⬝ᵥ (skTotalCov Sigma_Z Sigma_eps *ᵥ lam) - 2 * (lam ⬝ᵥ c) := by
    intro g lam hlam
    have hexp := skMSE_and_blup_expansion 1 hSigma hPsi g c hlam
    dsimp only at hexp
    have hstar := (skPred_eq_blupWeights_dotProduct hSigma hPsi 0 g c).1
    have hlam_eq : lam = (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ (c + Psi *ᵥ
        ((Psiᵀ * (skTotalCov Sigma_Z Sigma_eps)⁻¹ * Psi)⁻¹ *ᵥ
          skDiscrepancy Sigma_Z Sigma_eps Psi g c)) :=
      hPsiT (hlam.trans hstar.symm)
    rw [← hlam_eq, sub_self, Matrix.mulVec_zero, zero_dotProduct, add_zero] at hexp
    exact hexp.symm
  have hSig00 : skTotalCov Sigma_Z Sigma_eps 0 0 = 3 := by
    rw [skTotalCov_apply, show Sigma_Z 0 0 = 1 from gaussianCorrelationMatrix_diag triPts 1 0]
    simp [Sigma_eps]; norm_num
  have hc0 : c 0 = 1 := by simp [c, gaussianCrossCorrVec_apply]
  have he₀_quad : e₀ ⬝ᵥ (skTotalCov Sigma_Z Sigma_eps *ᵥ e₀) = 3 := by
    simp [e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_three, -skTotalCov_apply, hSig00]
  have he₀_c : e₀ ⬝ᵥ c = 1 := by simp [e₀, dotProduct, Fin.sum_univ_three, hc0]
  have h_true : krigingVariance (skTotalCov Sigma_Z Sigma_eps) Psi 1 1 psi c = 2 := by
    rw [← skMSE_eq_krigingVariance, hmse_of_unb psi e₀ he₀_psi, he₀_quad, he₀_c]; norm_num
  have h_lit : skLiteralMSE 1 Sigma_Z Sigma_eps Psi f c = 9 := by
    have hEq : skLiteralMSE 1 Sigma_Z Sigma_eps Psi f c = skMSE 1 Sigma_Z Sigma_eps Psi f c := by
      rw [skLiteralMSE_def, skLiteralDiscrepancy_def, skMSE_def, skDiscrepancy_def]
    rw [hEq, hmse_of_unb f ((2 : ℝ) • e₀) he₀_f, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, he₀_quad, he₀_c]
    norm_num
  rw [h_lit, h_true]; norm_num

private lemma triPts_norm_sq (i j : Fin 3) :
    ‖triPts i - triPts j‖ ^ 2 = !![(0 : ℝ), 1, 1; 1, 0, 2; 1, 2, 0] i j := by
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases i <;> fin_cases j <;>
    simp [triPts_def, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] <;> norm_num

/-- Genuine-carrier counterexample for the joint Gaussian mean vector mismatch:
on $M = 2, k = 3$ with `triPts`, `Psi = affineDesign triPts`,
`Sigma_Z = gaussianCorrelationMatrix triPts 1`, unit diagonal noise
`Sigma_eps = skDiagNoiseCov (fun _ ↦ 1) (fun _ ↦ 1)`, unit prior variance $\sigma_x^2 = 1$,
genuine Gaussian cross-correlation `c = gaussianCrossCorrVec triPts 1 (triPts 0)`, query basis
`psi = Psi.row 0`, and `beta = ![0, 1, 1]`, the joint covariance `S = skJointCov 1 c Sigma_Z
Sigma_eps` is strictly positive definite while broadcasting `psi ⬝ᵥ beta = 0` across the observed
coordinates gives conditional mean `0 ≠ -Real.exp (-1) / 2 = knownTrendSkPred`. -/
theorem erratum_jointMean_scalar_vs_design_ne :
    let Sigma_Z := gaussianCorrelationMatrix triPts 1
    let Sigma_eps := skDiagNoiseCov (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 3 ↦ 1)
    let Psi := affineDesign triPts
    let beta : Fin 3 → ℝ := ![0, 1, 1]
    let psi : Fin 3 → ℝ := Psi.row 0
    let c : Fin 3 → ℝ := gaussianCrossCorrVec triPts 1 (triPts 0)
    let S := skJointCov 1 c Sigma_Z Sigma_eps
    let m_literal := skJointMean (psi ⬝ᵥ beta) (fun _ : Fin 3 ↦ psi ⬝ᵥ beta)
    S.PosDef ∧
      (skTotalCov Sigma_Z Sigma_eps).PosDef ∧
      (m_literal.gaussianCondMean S 0) 0 ≠
        knownTrendSkPred psi beta Sigma_Z Sigma_eps Psi c 0 := by
  intro Sigma_Z Sigma_eps Psi beta psi c S m_literal
  have hZ := posDef_gaussianCorrelationMatrix triPts_injective one_pos
  have heps := posDef_skDiagNoiseCov (V := fun _ : Fin 3 ↦ (1 : ℝ)) (n := fun _ ↦ 1)
    (fun _ ↦ one_pos) (fun _ ↦ one_pos)
  have hSigma := posDef_skTotalCov_of_posDef_left hZ heps.posSemidef
  set a : ℝ := Real.exp (-1)
  have ha_sq : a ^ 2 = Real.exp (-2) := by rw [sq, ← Real.exp_add]; norm_num
  have hSig_eq : skTotalCov Sigma_Z Sigma_eps = !![2, a, a; a, 2, a ^ 2; a, a ^ 2, 2] := by
    ext i j
    dsimp only [Sigma_Z, Sigma_eps]
    rw [skTotalCov_apply, gaussianCorrelationMatrix_apply, gaussianCorrelation_def,
      triPts_norm_sq, skDiagNoiseCov_apply]
    fin_cases i <;> fin_cases j <;> simp [a, ha_sq] <;> norm_num
  have hc_eq : c = ![1, a, a] := by
    ext i
    dsimp only [c]
    rw [gaussianCrossCorrVec_apply, gaussianCorrelation_def, triPts_norm_sq]
    fin_cases i <;> simp [a]
  have hInvMul : (skTotalCov Sigma_Z Sigma_eps)⁻¹ * skTotalCov Sigma_Z Sigma_eps = 1 :=
    Matrix.nonsing_inv_mul _ hSigma.det_pos.ne'.isUnit
  let w : Fin 3 → ℝ := ![1 / 2 - a ^ 2 / 4, a / 4, a / 4]
  have hw_mul : skTotalCov Sigma_Z Sigma_eps *ᵥ w = c := by
    ext i; fin_cases i <;>
      simp [-skTotalCov_apply, hSig_eq, hc_eq, w, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring
  have hw : (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ c = w := by
    rw [← hw_mul, Matrix.mulVec_mulVec, hInvMul, Matrix.one_mulVec]
  have hschur : 0 < knownTrendSkMSE 1 Sigma_Z Sigma_eps c := by
    have hm : knownTrendSkMSE 1 Sigma_Z Sigma_eps c = 1 / 2 - a ^ 2 / 4 := by
      rw [knownTrendSkMSE_def, hw]
      simp [hc_eq, w, dotProduct, Fin.sum_univ_three]; ring
    have ha_pos : 0 < a := Real.exp_pos (-1)
    have ha_lt : a < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [hm]; nlinarith
  have hS_pd : S.PosDef := posDef_skJointCov hSigma hschur
  refine ⟨hS_pd, hSigma, ?_⟩
  have hpb : psi ⬝ᵥ beta = 0 := by
    simp [psi, Psi, beta, affineDesign_def, triPts_def, dotProduct, Fin.sum_univ_three]
  have h_lit : (m_literal.gaussianCondMean S 0) 0 = 0 := by
    rw [gaussianCondMean_skJointMean_apply _ _ _ _ hSigma 0, hpb]
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)).ofLp - (fun _ : Fin 3 ↦ (0 : ℝ)) = 0 := by ext i; simp
    rw [h0, Matrix.mulVec_zero, dotProduct_zero, add_zero]
  have hPsi_beta : Psi *ᵥ beta = ![0, 1, 1] := by
    ext i; fin_cases i <;>
      simp [Psi, beta, affineDesign_def, triPts_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
  let v : Fin 3 → ℝ := ![-a / 2, 1 / 2, 1 / 2]
  have hv_mul : skTotalCov Sigma_Z Sigma_eps *ᵥ v = Psi *ᵥ beta := by
    have hv_lhs : skTotalCov Sigma_Z Sigma_eps *ᵥ v = ![0, 1, 1] := by
      ext i; fin_cases i <;>
        simp [-skTotalCov_apply, hSig_eq, v, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring
    exact hv_lhs.trans hPsi_beta.symm
  have hv : (skTotalCov Sigma_Z Sigma_eps)⁻¹ *ᵥ (Psi *ᵥ beta) = v := by
    rw [← hv_mul, Matrix.mulVec_mulVec, hInvMul, Matrix.one_mulVec]
  have h_true : knownTrendSkPred psi beta Sigma_Z Sigma_eps Psi c 0 = -a / 2 := by
    rw [knownTrendSkPred_def, hpb, zero_add, zero_sub, Matrix.mulVec_neg, hv, dotProduct_neg]
    simp [hc_eq, v, dotProduct, Fin.sum_univ_three]; ring
  rw [h_lit, h_true]
  linarith [Real.exp_pos (-1)]

/-- Concrete $M = 2, k = 3$ joint multivariate Gaussian conditional witness:
on `triPts` with `Psi = affineDesign triPts`, `Sigma_Z = gaussianCorrelationMatrix triPts 1`,
`Sigma_eps = 1`, $x = (1/2, 1/2)^\top \in \mathbb{R}^2$, and $\sigma_x^2 = 2$, the joint
covariance `skJointCov` is positive definite, the identity map on `(EuclideanSpace ℝ (Fin 1 ⊕
Fin 3), multivariateGaussian ...)` has exact `HasLaw`, its regular conditional distribution agrees
a.e. with `(knownTrendSkPred, knownTrendSkMSE)`, and `0 < skMSE`. -/
theorem exists_sk_gaussian_conditional_witness :
    let pts := triPts
    let Psi := affineDesign pts
    let Sigma_Z := gaussianCorrelationMatrix pts 1
    let Sigma_eps : Matrix (Fin 3) (Fin 3) ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let psi : Fin 3 → ℝ := ![1, x 0, x 1]
    let c : Fin 3 → ℝ := gaussianCrossCorrVec pts 1 x
    let beta : Fin 3 → ℝ := ![1, 2, -1]
    let m := skJointMean (psi ⬝ᵥ beta) (Psi *ᵥ beta)
    let S := skJointCov 2 c Sigma_Z Sigma_eps
    let P := multivariateGaussian m S
    S.PosDef ∧
      (skTotalCov Sigma_Z Sigma_eps).PosDef ∧
      HasLaw (id : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 3))
        (multivariateGaussian m S) P ∧
      (condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd ω).1)
          (fun ω ↦ (EuclideanSpace.sumEquivProd ω).2) P =ᵐ[
        P.map (fun ω ↦ (EuclideanSpace.sumEquivProd ω).2)]
        fun x_obs ↦
          multivariateGaussian
            (WithLp.toLp 2 fun _ : Fin 1 ↦
              knownTrendSkPred psi beta Sigma_Z Sigma_eps Psi c x_obs.ofLp)
            (Matrix.of fun _ _ : Fin 1 ↦ knownTrendSkMSE 2 Sigma_Z Sigma_eps c)) ∧
      0 < skMSE 2 Sigma_Z Sigma_eps Psi psi c := by
  intro pts Psi Sigma_Z Sigma_eps x psi c beta m S P
  have hSigma := posDef_skTotalCov_of_posDef_left
    (posDef_gaussianCorrelationMatrix triPts_injective one_pos) Matrix.PosDef.one.posSemidef
  let pts4 : Fin 1 ⊕ Fin 3 → EuclideanSpace ℝ (Fin 2) := Sum.elim (fun _ ↦ x) pts
  have hZ_blk : (Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))
      (Matrix.of fun (_ : Fin 1) j ↦ c j) (Matrix.of fun i (_ : Fin 1) ↦ c i)
        Sigma_Z).PosSemidef := by
    have heq : Matrix.fromBlocks (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))
        (Matrix.of fun (_ : Fin 1) j ↦ c j) (Matrix.of fun i (_ : Fin 1) ↦ c i) Sigma_Z =
        (Matrix.of (gaussianCorrelation (M := 2) 1)).submatrix pts4 pts4 := by
      ext (i | i) (j | j)
      · simp [pts4]
      · simp [pts4, c, gaussianCrossCorrVec_apply]
      · simp [pts4, c, gaussianCrossCorrVec_apply, gaussianCorrelation_symm]
      · simp [pts4, Sigma_Z, gaussianCorrelationMatrix_apply]
    exact heq ▸ (isStrictlyPosDef_gaussianCorrelation (M := 2) one_pos).posSemidef.submatrix pts4
  have hS1_swap : (Matrix.fromBlocks (skTotalCov Sigma_Z Sigma_eps)
      (Matrix.of fun i (_ : Fin 1) ↦ c i) (Matrix.of fun (_ : Fin 1) j ↦ c j)
      (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ))).PosSemidef := by
    convert (posSemidef_skJointCov hZ_blk Matrix.PosDef.one.posSemidef).submatrix
      (Equiv.sumComm (Fin 3) (Fin 1)) using 1
    ext (i | i) (j | j) <;> rfl
  have hschur1 := schurComplement_nonneg_of_fromBlocks_posSemidef hSigma hS1_swap
  have hS_pd : S.PosDef := posDef_skJointCov hSigma (by rw [knownTrendSkMSE_def]; linarith)
  have hlaw : HasLaw (id : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 3))
      (multivariateGaussian m S) P := HasLaw.id
  have hmse1 := skMSE_nonneg hSigma injective_mulVec_affineDesign_triPts hS1_swap psi
  exact ⟨hS_pd, hSigma, hlaw, condDistrib_sk_eq (s := 3) hlaw hS_pd.posSemidef hSigma,
    by rw [skMSE_def] at hmse1 ⊢; linarith⟩

end ErrataAndWitnesses

end Papers.arxiv_2402_10936

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teddy Meissner, Karl Glasner, "Simultaneous
   model discovery and state estimation under high data corruption", arXiv:2406.06707,
   https://arxiv.org/abs/2406.06707, DOI: https://doi.org/10.1137/24m1681008. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hybrid Regression Formulation and Profile Likelihood

Lean 4 formalization of the hybrid regression objective, Gaussian data likelihood, approximate
profile log-likelihood, and penalized sparse hybrid objective from Section 2 (*Problem formulation*)
of Teddy Meissner and Karl Glasner, *Simultaneous model discovery and state estimation under high
data corruption* (`arXiv:2406.06707`, `Manuscript.tex`).

## Main declarations

* `Papers.arxiv_2406_06707.obsRestrict`, `Papers.arxiv_2406_06707.obsRestrictCLM`: coordinate
  restriction $u|_D$ and its continuous linear map, with `norm_obsRestrict_sq`,
  `norm_obsRestrict_le`, `norm_sub_obsRestrict_sq`, and `norm_sub_obsRestrict_univ`.
* `Papers.arxiv_2406_06707.gaussianDataLikelihood`: Gaussian conditional data likelihood, with
  `gaussianDataLikelihood_pos`, `gaussianDataLikelihood_le_iff`, and
  `isMaxOn_gaussianDataLikelihood_iff`.
* `Papers.arxiv_2406_06707.hybridLoss`, `Papers.arxiv_2406_06707.profileHybridObj`,
  `Papers.arxiv_2406_06707.approxLogLikelihood`: unpenalized hybrid loss
  $\mathcal{L}_\lambda(\theta, u)$, profile objective $F(\theta)$, and approximate profile
  log-likelihood, with `isMinOn_prod_univ_hybridLoss_iff_isMaxOn_approxLogLikelihood`.
* `Papers.arxiv_2406_06707.sparseHybridLoss`: penalized sparse hybrid loss
  $\mathcal{L}_{\lambda, R}(\theta, u)$, with `sparseHybridLoss_nonneg`,
  `sparseHybridLoss_mono_penalty`, and `iInf_sparseHybridLoss_u`.

## Source correspondence

*  (lines 333–342): `obsRestrict`, `obsRestrictCLM`, `norm_obsRestrict_sq`,
  `norm_obsRestrict_le`, `norm_sub_obsRestrict_sq`, `norm_sub_obsRestrict_univ`.
*  (lines 345–352): `gaussianDataLikelihood`, `gaussianDataLikelihood_pos`,
  `gaussianDataLikelihood_le_iff`, `isMaxOn_gaussianDataLikelihood_iff`.
* ,  (lines 356–370): `approxLogLikelihood`,
  `approxLogLikelihood_le_iff`, `hybridLoss`, `profileHybridObj`,
  `profileHybridObj_eq_of_isMinOn_univ`, `isMinOn_univ_hybridLoss_iff_eq_profileHybridObj`,
  `isMinOn_prod_univ_hybridLoss_iff_isMaxOn_approxLogLikelihood`.
*  (lines 398–403): `sparseHybridLoss`, `sparseHybridLoss_zero_penalty`,
  `sparseHybridLoss_nonneg`, `sparseHybridLoss_mono_penalty`, `iInf_sparseHybridLoss_u`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06707

open Set

noncomputable section

/-! ### 1. Observation restriction -/

section ObsRestrict

variable {ι : Type*}

/-- Observation restriction $u|_D$ of $u \in \mathbb{R}^\iota$ to observed coordinates $D$. -/
def obsRestrict (D : Finset ι) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ D :=
  WithLp.toLp 2 (fun i : D ↦ u.ofLp i.1)

theorem obsRestrict_def (D : Finset ι) (u : EuclideanSpace ℝ ι) :
    obsRestrict D u = WithLp.toLp 2 (fun i : D ↦ u.ofLp i.1) := by rfl

@[simp, grind =]
theorem obsRestrict_apply (D : Finset ι) (u : EuclideanSpace ℝ ι) (i : D) :
    obsRestrict D u i = u i.1 := by rfl

@[simp] theorem obsRestrict_zero (D : Finset ι) :
    obsRestrict D (0 : EuclideanSpace ℝ ι) = 0 := by ext; rfl

@[simp] theorem obsRestrict_add (D : Finset ι) (u v : EuclideanSpace ℝ ι) :
    obsRestrict D (u + v) = obsRestrict D u + obsRestrict D v := by ext; rfl

@[simp] theorem obsRestrict_sub (D : Finset ι) (u v : EuclideanSpace ℝ ι) :
    obsRestrict D (u - v) = obsRestrict D u - obsRestrict D v := by ext; rfl

@[simp] theorem obsRestrict_neg (D : Finset ι) (u : EuclideanSpace ℝ ι) :
    obsRestrict D (-u) = -obsRestrict D u := by ext; rfl

@[simp] theorem obsRestrict_smul (D : Finset ι) (c : ℝ) (u : EuclideanSpace ℝ ι) :
    obsRestrict D (c • u) = c • obsRestrict D u := by ext; rfl

/-- Continuous linear map bundling coordinate observation restriction $u \mapsto u|_D$. -/
def obsRestrictCLM (D : Finset ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ D where
  toFun := obsRestrict D
  map_add' := obsRestrict_add D
  map_smul' := obsRestrict_smul D
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : D ↦ PiLp.continuous_apply 2 _ i.1)

theorem obsRestrictCLM_def (D : Finset ι) :
    (obsRestrictCLM D : EuclideanSpace ℝ ι → EuclideanSpace ℝ D) = obsRestrict D := by rfl

@[simp, grind =]
theorem obsRestrictCLM_apply (D : Finset ι) (u : EuclideanSpace ℝ ι) :
    obsRestrictCLM D u = obsRestrict D u := by rfl

/-- Squared Euclidean norm of $u|_D$ as the sum of coordinate squares over $D$. -/
theorem norm_obsRestrict_sq (D : Finset ι) (u : EuclideanSpace ℝ ι) :
    ‖obsRestrict D u‖ ^ 2 = ∑ i ∈ D, (u i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [obsRestrict_apply, Finset.univ_eq_attach]
  exact Finset.sum_attach D fun i ↦ (u i) ^ 2

/-- Coordinate sum-of-squares expansion of the data-misfit term $\|\hat{u} - u|_D\|_2^2$. -/
theorem norm_sub_obsRestrict_sq (D : Finset ι) (uhat : EuclideanSpace ℝ D)
    (u : EuclideanSpace ℝ ι) :
    ‖uhat - obsRestrict D u‖ ^ 2 = ∑ i : D, (uhat i - u i.1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp only [PiLp.sub_apply, obsRestrict_apply]

end ObsRestrict

section ObsRestrictFintype

variable {ι : Type*} [Fintype ι]

/-- Coordinate restriction is norm-nonexpansive: $\|u|_D\|_2 \le \|u\|_2$. -/
theorem norm_obsRestrict_le (D : Finset ι) (u : EuclideanSpace ℝ ι) :
    ‖obsRestrict D u‖ ≤ ‖u‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_obsRestrict_sq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (u i)

private lemma norm_obsRestrict_univ (u : EuclideanSpace ℝ ι) :
    ‖obsRestrict Finset.univ u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_obsRestrict_sq, EuclideanSpace.real_norm_sq_eq]

/-- Full-observation restriction is an isometry on differences. -/
theorem norm_sub_obsRestrict_univ (uhat u : EuclideanSpace ℝ ι) :
    ‖obsRestrict Finset.univ uhat - obsRestrict Finset.univ u‖ = ‖uhat - u‖ := by
  rw [← obsRestrict_sub, norm_obsRestrict_univ]

end ObsRestrictFintype

/-! ### 2. Gaussian data likelihood and nonlinear least squares -/

section GaussianLikelihood

variable {ι P : Type*}

/-- Conditional Gaussian data likelihood
$L(\theta) = (\sigma\sqrt{2\pi})^{-|D|} \exp(-\|\hat{u} - u^*(\theta)|_D\|_2^2 / (2\sigma^2))$. -/
def gaussianDataLikelihood (σ : ℝ) (D : Finset ι) (uhat : EuclideanSpace ℝ D)
    (uStar : P → EuclideanSpace ℝ ι) (θ : P) : ℝ :=
  (σ * Real.sqrt (2 * Real.pi)) ^ (-(D.card : ℤ)) *
    Real.exp (-‖uhat - obsRestrict D (uStar θ)‖ ^ 2 / (2 * σ ^ 2))

theorem gaussianDataLikelihood_def (σ : ℝ) (D : Finset ι) (uhat : EuclideanSpace ℝ D)
    (uStar : P → EuclideanSpace ℝ ι) (θ : P) :
    gaussianDataLikelihood σ D uhat uStar θ =
      (σ * Real.sqrt (2 * Real.pi)) ^ (-(D.card : ℤ)) *
        Real.exp (-‖uhat - obsRestrict D (uStar θ)‖ ^ 2 / (2 * σ ^ 2)) := by rfl

private lemma zpow_sigma_sqrt_two_pi_pos {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    0 < (σ * Real.sqrt (2 * Real.pi)) ^ (-(n : ℤ)) :=
  zpow_pos (mul_pos hσ (Real.sqrt_pos_of_pos (mul_pos zero_lt_two Real.pi_pos))) _

/-- For $\sigma > 0$, the Gaussian data likelihood is strictly positive at every $\theta$. -/
theorem gaussianDataLikelihood_pos {σ : ℝ} (hσ : 0 < σ) (D : Finset ι)
    (uhat : EuclideanSpace ℝ D) (uStar : P → EuclideanSpace ℝ ι) (θ : P) :
    0 < gaussianDataLikelihood σ D uhat uStar θ :=
  mul_pos (zpow_sigma_sqrt_two_pi_pos hσ D.card) (Real.exp_pos _)

/-- Order-reversing characterization of the Gaussian data likelihood via squared data misfit. -/
theorem gaussianDataLikelihood_le_iff {σ : ℝ} (hσ : 0 < σ) (D : Finset ι)
    (uhat : EuclideanSpace ℝ D) (uStar : P → EuclideanSpace ℝ ι) (θ₁ θ₂ : P) :
    gaussianDataLikelihood σ D uhat uStar θ₂ ≤ gaussianDataLikelihood σ D uhat uStar θ₁ ↔
      ‖uhat - obsRestrict D (uStar θ₁)‖ ^ 2 ≤ ‖uhat - obsRestrict D (uStar θ₂)‖ ^ 2 := by
  have hc := zpow_sigma_sqrt_two_pi_pos hσ D.card
  have h2σ : 0 < 2 * σ ^ 2 := mul_pos zero_lt_two (sq_pos_of_pos hσ)
  rw [gaussianDataLikelihood_def, gaussianDataLikelihood_def, mul_le_mul_iff_right₀ hc,
    Real.exp_le_exp, div_le_div_iff_of_pos_right h2σ, neg_le_neg_iff]

/-- Maximizing the Gaussian data likelihood over $S \subseteq P$ is equivalent to minimizing the
nonlinear least-squares misfit $\|\hat{u} - u^*(\theta)|_D\|_2^2$ over $S$. -/
theorem isMaxOn_gaussianDataLikelihood_iff {σ : ℝ} (hσ : 0 < σ) (D : Finset ι)
    (uhat : EuclideanSpace ℝ D) (uStar : P → EuclideanSpace ℝ ι) (S : Set P) (θ₀ : P) :
    IsMaxOn (gaussianDataLikelihood σ D uhat uStar) S θ₀ ↔
      IsMinOn (fun θ ↦ ‖uhat - obsRestrict D (uStar θ)‖ ^ 2) S θ₀ :=
  forall₂_congr fun θ _ ↦ gaussianDataLikelihood_le_iff hσ D uhat uStar θ₀ θ

end GaussianLikelihood

/-! ### 3. Unpenalized hybrid loss, profile objective, and approximate log-likelihood -/

section ApproxLogLikelihood

/-- Approximate profile log-likelihood $L(\theta) = -\frac{\hat{n}}{2} \ln F(\theta)$. -/
def approxLogLikelihood (nHat : ℕ) (F : ℝ) : ℝ := -((nHat : ℝ) / 2) * Real.log F

theorem approxLogLikelihood_def (nHat : ℕ) (F : ℝ) :
    approxLogLikelihood nHat F = -((nHat : ℝ) / 2) * Real.log F := by rfl

/-- Guarded order-reversing equivalence for `approxLogLikelihood` when $\hat{n}, F_1, F_2 > 0$. -/
theorem approxLogLikelihood_le_iff {nHat : ℕ} (hn : 0 < nHat) {F₁ F₂ : ℝ}
    (hF₁ : 0 < F₁) (hF₂ : 0 < F₂) :
    approxLogLikelihood nHat F₂ ≤ approxLogLikelihood nHat F₁ ↔ F₁ ≤ F₂ := by
  have hc : 0 < (nHat : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hn) zero_lt_two
  rw [approxLogLikelihood_def, approxLogLikelihood_def, neg_mul, neg_mul, neg_le_neg_iff,
    mul_le_mul_iff_right₀ hc, Real.log_le_log_iff hF₁ hF₂]

end ApproxLogLikelihood

section HybridLoss

variable {ι κ P : Type*} [Fintype κ]
  (N : EuclideanSpace ℝ ι → P → EuclideanSpace ℝ κ) (D : Finset ι) (uhat : EuclideanSpace ℝ D)

/-- Unpenalized hybrid regression loss
$\mathcal{L}_\lambda(\theta, u) = \|N(u; \theta)\|_2^2 + \lambda \|\hat{u} - u|_D\|_2^2$. -/
def hybridLoss (lam : ℝ) (θ : P) (u : EuclideanSpace ℝ ι) : ℝ :=
  ‖N u θ‖ ^ 2 + lam * ‖uhat - obsRestrict D u‖ ^ 2

theorem hybridLoss_def (lam : ℝ) (θ : P) (u : EuclideanSpace ℝ ι) :
    hybridLoss N D uhat lam θ u = ‖N u θ‖ ^ 2 + lam * ‖uhat - obsRestrict D u‖ ^ 2 := by rfl

@[simp]
theorem hybridLoss_zero_lam (θ : P) (u : EuclideanSpace ℝ ι) :
    hybridLoss N D uhat 0 θ u = ‖N u θ‖ ^ 2 := by
  simp only [hybridLoss_def, zero_mul, add_zero]

/-- At observed state $u$ matching $\hat{u}$ on $D$, the data-misfit term vanishes. -/
theorem hybridLoss_of_obsRestrict_eq (lam : ℝ) (θ : P) {u : EuclideanSpace ℝ ι}
    (hu : obsRestrict D u = uhat) :
    hybridLoss N D uhat lam θ u = ‖N u θ‖ ^ 2 := by
  simp only [hybridLoss_def, hu, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero]

/-- For $\lambda \ge 0$, the hybrid loss is everywhere nonnegative. -/
theorem hybridLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (θ : P) (u : EuclideanSpace ℝ ι) :
    0 ≤ hybridLoss N D uhat lam θ u :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- For $\lambda \ge 0$, $\|N(u; \theta)\|_2^2 \le \mathcal{L}_\lambda(\theta, u)$. -/
theorem norm_residual_sq_le_hybridLoss {lam : ℝ} (hlam : 0 ≤ lam) (θ : P)
    (u : EuclideanSpace ℝ ι) :
    ‖N u θ‖ ^ 2 ≤ hybridLoss N D uhat lam θ u :=
  le_add_of_nonneg_right (mul_nonneg hlam (sq_nonneg _))

/-- Weighted misfit bound $\lambda \|\hat{u} - u|_D\|_2^2 \le \mathcal{L}_\lambda(\theta, u)$. -/
theorem lam_mul_misfit_sq_le_hybridLoss (lam : ℝ) (θ : P) (u : EuclideanSpace ℝ ι) :
    lam * ‖uhat - obsRestrict D u‖ ^ 2 ≤ hybridLoss N D uhat lam θ u :=
  le_add_of_nonneg_left (sq_nonneg _)

/-- For $\lambda \ge 0$, the range of $\mathcal{L}_\lambda(\theta, \cdot)$ is bounded below. -/
theorem bddBelow_range_hybridLoss {lam : ℝ} (hlam : 0 ≤ lam) (θ : P) :
    BddBelow (range (hybridLoss N D uhat lam θ)) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact hybridLoss_nonneg N D uhat hlam θ u⟩

/-- Monotonicity of $\mathcal{L}_\lambda(\theta, u)$ with respect to $\lambda$. -/
theorem hybridLoss_mono_lam {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) (θ : P) (u : EuclideanSpace ℝ ι) :
    hybridLoss N D uhat lam₁ θ u ≤ hybridLoss N D uhat lam₂ θ u :=
  add_le_add_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) _

/-- Profile hybrid objective $F(\theta) = \inf_u \mathcal{L}_\lambda(\theta, u)$. -/
def profileHybridObj (lam : ℝ) (θ : P) : ℝ :=
  ⨅ u : EuclideanSpace ℝ ι, hybridLoss N D uhat lam θ u

theorem profileHybridObj_def (lam : ℝ) (θ : P) :
    profileHybridObj N D uhat lam θ =
      ⨅ u : EuclideanSpace ℝ ι, hybridLoss N D uhat lam θ u := by rfl

/-- For $\lambda \ge 0$, the profile objective $F(\theta)$ is nonnegative. -/
theorem profileHybridObj_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (θ : P) :
    0 ≤ profileHybridObj N D uhat lam θ :=
  Real.iInf_nonneg fun u ↦ hybridLoss_nonneg N D uhat hlam θ u

/-- For $\lambda \ge 0$, $F(\theta) \le \mathcal{L}_\lambda(\theta, u)$ for every state $u$. -/
theorem profileHybridObj_le {lam : ℝ} (hlam : 0 ≤ lam) (θ : P) (u : EuclideanSpace ℝ ι) :
    profileHybridObj N D uhat lam θ ≤ hybridLoss N D uhat lam θ u :=
  ciInf_le (bddBelow_range_hybridLoss N D uhat hlam θ) u

/-- Lower-bound characterization of $F(\theta)$ for $\lambda \ge 0$. -/
theorem le_profileHybridObj_iff {lam : ℝ} (hlam : 0 ≤ lam) (θ : P) (c : ℝ) :
    c ≤ profileHybridObj N D uhat lam θ ↔ ∀ u, c ≤ hybridLoss N D uhat lam θ u :=
  le_ciInf_iff (bddBelow_range_hybridLoss N D uhat hlam θ)

/-- Monotonicity of $F(\theta)$ in $\lambda \ge 0$. -/
theorem profileHybridObj_mono_lam {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (h : lam₁ ≤ lam₂) (θ : P) :
    profileHybridObj N D uhat lam₁ θ ≤ profileHybridObj N D uhat lam₂ θ :=
  le_ciInf fun u ↦ (profileHybridObj_le N D uhat hlam₁ θ u).trans
    (hybridLoss_mono_lam N D uhat h θ u)

/-- Any global state minimizer $u_0$ of $\mathcal{L}_\lambda(\theta, \cdot)$ attains $F(\theta)$. -/
theorem profileHybridObj_eq_of_isMinOn_univ (lam : ℝ) (θ : P) {u₀ : EuclideanSpace ℝ ι}
    (hu₀ : IsMinOn (hybridLoss N D uhat lam θ) univ u₀) :
    profileHybridObj N D uhat lam θ = hybridLoss N D uhat lam θ u₀ := by
  rw [isMinOn_iff] at hu₀
  have hbdd : BddBelow (range (hybridLoss N D uhat lam θ)) :=
    ⟨hybridLoss N D uhat lam θ u₀, by rintro _ ⟨u, rfl⟩; exact hu₀ u (mem_univ u)⟩
  exact le_antisymm (ciInf_le hbdd u₀) (le_ciInf fun u ↦ hu₀ u (mem_univ u))

/-- A state $u_0$ globally minimizes $\mathcal{L}_\lambda(\theta, \cdot)$ if and only if it attains
$F(\theta)$. -/
theorem isMinOn_univ_hybridLoss_iff_eq_profileHybridObj {lam : ℝ} (hlam : 0 ≤ lam) (θ : P)
    (u₀ : EuclideanSpace ℝ ι) :
    IsMinOn (hybridLoss N D uhat lam θ) univ u₀ ↔
      hybridLoss N D uhat lam θ u₀ = profileHybridObj N D uhat lam θ := by
  refine ⟨fun h ↦ (profileHybridObj_eq_of_isMinOn_univ N D uhat lam θ h).symm, fun h ↦ ?_⟩
  rw [isMinOn_iff]; exact fun u _ ↦ h.le.trans (profileHybridObj_le N D uhat hlam θ u)

private lemma isMaxOn_approxLogLikelihood_profileHybridObj_iff (lam : ℝ) (hD : 0 < D.card)
    {S : Set P} (hpos : ∀ θ ∈ S, 0 < profileHybridObj N D uhat lam θ) {θ₀ : P} (hθ₀ : θ₀ ∈ S) :
    IsMaxOn (fun θ ↦ approxLogLikelihood D.card (profileHybridObj N D uhat lam θ)) S θ₀ ↔
      IsMinOn (profileHybridObj N D uhat lam) S θ₀ :=
  forall₂_congr fun θ hθ ↦ approxLogLikelihood_le_iff hD (hpos θ₀ hθ₀) (hpos θ hθ)

/-- Joint minimization of $\mathcal{L}_\lambda(\theta, u)$ over $S \times \mathbb{R}^\iota$ at
$(\theta_0, u_0)$ with $\theta_0 \in S$ is equivalent to maximizing the approximate profile
log-likelihood over $S$ at $\theta_0$ and globally minimizing $\mathcal{L}_\lambda(\theta_0, \cdot)$
at $u_0$. -/
theorem isMinOn_prod_univ_hybridLoss_iff_isMaxOn_approxLogLikelihood {lam : ℝ} (hlam : 0 ≤ lam)
    (hD : 0 < D.card) {S : Set P} (hpos : ∀ θ ∈ S, 0 < profileHybridObj N D uhat lam θ)
    {θ₀ : P} (hθ₀ : θ₀ ∈ S) (u₀ : EuclideanSpace ℝ ι) :
    IsMinOn (fun p : P × EuclideanSpace ℝ ι ↦ hybridLoss N D uhat lam p.1 p.2)
      (S ×ˢ univ) (θ₀, u₀) ↔
      IsMaxOn (fun θ ↦ approxLogLikelihood D.card (profileHybridObj N D uhat lam θ)) S θ₀ ∧
        IsMinOn (hybridLoss N D uhat lam θ₀) univ u₀ := by
  rw [isMaxOn_approxLogLikelihood_profileHybridObj_iff N D uhat lam hD hpos hθ₀]
  constructor
  · intro hjoint
    rw [isMinOn_iff] at hjoint
    have hu₀ : IsMinOn (hybridLoss N D uhat lam θ₀) univ u₀ := by
      rw [isMinOn_iff]; exact fun u _ ↦ hjoint (θ₀, u) ⟨hθ₀, mem_univ u⟩
    refine ⟨?_, hu₀⟩
    rw [isMinOn_iff]; intro θ hθ
    rw [profileHybridObj_eq_of_isMinOn_univ N D uhat lam θ₀ hu₀]
    exact le_ciInf fun u ↦ hjoint (θ, u) ⟨hθ, mem_univ u⟩
  · rintro ⟨hθmin, hu₀⟩
    have hF₀ := (profileHybridObj_eq_of_isMinOn_univ N D uhat lam θ₀ hu₀).symm
    rw [isMinOn_iff] at hθmin ⊢
    rintro ⟨θ, u⟩ ⟨hθ, _⟩
    exact hF₀.le.trans ((hθmin θ hθ).trans (profileHybridObj_le N D uhat hlam θ u))

end HybridLoss

/-- Continuity of the squared data-misfit functional $v \mapsto \|\hat{u} - v|_D\|_2^2$. -/
theorem continuous_misfitSq {ι : Type*} (D : Finset ι) (uhat : EuclideanSpace ℝ D) :
    Continuous fun v : EuclideanSpace ℝ ι ↦ ‖uhat - obsRestrict D v‖ ^ 2 :=
  (((continuous_const.sub (obsRestrictCLM D).continuous).norm).pow 2)

/-! ### 4. Penalized sparse hybrid loss -/

section SparseHybridLoss

variable {ι κ P : Type*} [Fintype κ]
  (N : EuclideanSpace ℝ ι → P → EuclideanSpace ℝ κ) (D : Finset ι) (uhat : EuclideanSpace ℝ D)

/-- Penalized sparse hybrid regression loss
$\mathcal{L}_{\lambda, R}(\theta, u) = \mathcal{L}_\lambda(\theta, u) + R(\theta)$. -/
def sparseHybridLoss (lam : ℝ) (R : P → ℝ) (θ : P) (u : EuclideanSpace ℝ ι) : ℝ :=
  hybridLoss N D uhat lam θ u + R θ

theorem sparseHybridLoss_def (lam : ℝ) (R : P → ℝ) (θ : P) (u : EuclideanSpace ℝ ι) :
    sparseHybridLoss N D uhat lam R θ u = hybridLoss N D uhat lam θ u + R θ := by rfl

@[simp]
theorem sparseHybridLoss_zero_penalty (lam : ℝ) (θ : P) (u : EuclideanSpace ℝ ι) :
    sparseHybridLoss N D uhat lam 0 θ u = hybridLoss N D uhat lam θ u := by
  simp only [sparseHybridLoss_def, Pi.zero_apply, add_zero]

/-- Nonnegativity of $\mathcal{L}_{\lambda, R}(\theta, u)$ when $\lambda, R(\theta) \ge 0$. -/
theorem sparseHybridLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {R : P → ℝ} {θ : P} (hR : 0 ≤ R θ)
    (u : EuclideanSpace ℝ ι) :
    0 ≤ sparseHybridLoss N D uhat lam R θ u :=
  add_nonneg (hybridLoss_nonneg N D uhat hlam θ u) hR

/-- Pointwise monotonicity of $\mathcal{L}_{\lambda, R}(\theta, u)$ with respect to $R$. -/
theorem sparseHybridLoss_mono_penalty (lam : ℝ) {R₁ R₂ : P → ℝ} {θ : P} (hR : R₁ θ ≤ R₂ θ)
    (u : EuclideanSpace ℝ ι) :
    sparseHybridLoss N D uhat lam R₁ θ u ≤ sparseHybridLoss N D uhat lam R₂ θ u :=
  add_le_add_right hR _

/-- Profiling $\mathcal{L}_{\lambda, R}(\theta, u)$ over $u$ shifts $F(\theta)$ by $R(\theta)$. -/
theorem iInf_sparseHybridLoss_u {lam : ℝ} (hlam : 0 ≤ lam) (R : P → ℝ) (θ : P) :
    (⨅ u : EuclideanSpace ℝ ι, sparseHybridLoss N D uhat lam R θ u) =
      profileHybridObj N D uhat lam θ + R θ := by
  have hbdd_add : BddBelow (range fun u ↦ hybridLoss N D uhat lam θ u + R θ) :=
    ⟨R θ, by rintro _ ⟨u, rfl⟩; exact le_add_of_nonneg_left (hybridLoss_nonneg N D uhat hlam θ u)⟩
  refine le_antisymm ?_
    (le_ciInf fun u ↦ add_le_add_left (profileHybridObj_le N D uhat hlam θ u) (R θ))
  rw [← sub_le_iff_le_add, profileHybridObj_def]
  exact le_ciInf fun u ↦ sub_le_iff_le_add.mpr (ciInf_le hbdd_add u)

end SparseHybridLoss

end

end Papers.arxiv_2406_06707

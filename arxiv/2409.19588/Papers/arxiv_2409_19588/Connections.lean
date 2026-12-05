module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Xu, Bo Jiang, Ya-Feng Liu, Anthony
   Man-Cho So, "A Riemannian Alternating Descent Ascent Algorithmic Framework for
   Nonconvex-Linear Minimax Problems on Riemannian Manifolds", arXiv:2409.19588,
   https://arxiv.org/abs/2409.19588, DOI: https://doi.org/10.1287/moor.2025.1055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19588.ValueFunction

import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Section 5: Connections with RALM, Riemannian Smoothing, and RADMM / Riemannian sGS-ADMM

This module formalizes the algorithmic connections in Section 5 of Xu, Jiang, Liu, and So
(`arXiv:2409.19588`, `RADA-arxiv-2026-version.tex`, *Mathematics of Operations Research*, 2026)
under standard Lean axioms.

## Main declarations

* `proximalMap_moreauEnvelope`: closed-form proximal operator of a Moreau envelope.
* `MinimaxProblem.augLag`, `MinimaxProblem.ralmSubprob`, `MinimaxProblem.ralmYUpdate`,
  `MinimaxProblem.augLag_minimizer_eq_ralmSubprob`, `MinimaxProblem.PhiK_zero_eq_ralmSubprob_sub`,
  `MinimaxProblem.rgrad_PhiK_zero_eq_rgrad_ralmSubprob`,
  `MinimaxProblem.yUpdate_zero_eq_ralmYUpdate`, `MinimaxProblem.PhiK_beta_zero_eq_smoothing`,
  `MinimaxProblem.primal_residual_vec_eq`,
  `MinimaxProblem.primalResidualInf_eq_norm_sub_proxHConj`: RALM reduction ($\lambda = 0$,
  $\beta = \sigma^{-1}$), Riemannian smoothing reduction ($\beta = 0$), and exact $\ell_\infty$
  primal residual identity.
* `MinimaxProblem.smoothAugLag`, `MinimaxProblem.admmPStar`,
  `MinimaxProblem.isMinOn_smoothAugLag_admmPStar`, `MinimaxProblem.sub_admmPStar_eq`,
  `MinimaxProblem.proposition_relation_ADMM_y`, `MinimaxProblem.hasGradientAt_smoothAugLag_fst`,
  `MinimaxProblem.hasGradientAt_smoothAugLag_fst_eq_PhiK`,
  `MinimaxProblem.rgrad_smoothAugLag_fst_eq_rgrad_PhiK`,
  `MinimaxProblem.proposition_relation_ADMM_x`: smoothed augmented Lagrangian, unique $p$-block
  minimizer, and primal/dual equivalence with Riemannian sGS-ADMM.

## Source correspondence

All references below refer to the compiled source `RADA-arxiv-2026-version.tex`:

* **Section 5.1**: Moreau subproblem `(68)`, dual update `(69)`, ALM reformulation `(70)`, RALM
  subproblem `(71)`–`(72)`, RALM dual update `(74)`, smoothing reduction `(75)`, and $\ell_\infty$
  primal residual $\delta_{k+1} = \|\mathcal{A}(x_{k+1}) - p_{k+1}\|_\infty$ (lines 1193–1200).
* **Section 5.2**: Smoothed composite problem `(76)`, RADMM `(77a)`–`(77c)`, **Algorithm 4**
  (`\label{Algorithm multiBB2}`, eqs. `(78)`–`(79)`), proximal map of a Moreau envelope
  (Li et al. [2023, Lemma 1]), and **Proposition 3** (`\label{relation ADMM}`, eq. `(80)`).

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_19588

/-! ### Proximal Operator of a Moreau Envelope (Li et al. [2023], Lemma 1) -/

section ProximalMoreauEnvelope

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private lemma moreauEnvelope_coe_properties {g : E₂ → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E₂ × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {lam : ℝ} (hlam : 0 < lam) :
    TauCeti.IsProper (fun p ↦ (TauCeti.moreauEnvelope g lam.toNNReal p : EReal)) ∧
      Convex ℝ {p : E₂ × ℝ | (TauCeti.moreauEnvelope g lam.toNNReal p.1 : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun p ↦ (TauCeti.moreauEnvelope g lam.toNNReal p : EReal)) := by
  have hlam_nn : 0 < lam.toNNReal := Real.toNNReal_pos.mpr hlam
  refine ⟨TauCeti.isProper_coe _, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    have hcvx := (TauCeti.convexOn_moreauEnvelope hg hconv hlsc hlam_nn).2
      (mem_univ p₁.1) (mem_univ p₂.1) ha hb hab
    simp only [smul_eq_mul] at hcvx
    exact hcvx.trans (add_le_add (mul_le_mul_of_nonneg_left hp₁ ha)
      (mul_le_mul_of_nonneg_left hp₂ hb))
  · exact (continuous_coe_real_ereal.comp
      (TauCeti.differentiable_moreauEnvelope hg hconv hlsc hlam_nn).continuous).lowerSemicontinuous

/-- Proximal operator of a Moreau envelope: for a proper closed convex function
$g : \mathcal{E}_2 \to (-\infty, +\infty]$ and $\lambda, \beta > 0$,
$$\mathrm{prox}_{\beta M_{\lambda g}}(z)
  = \frac{\beta}{\lambda + \beta}\,\mathrm{prox}_{(\lambda + \beta) g}(z)
    + \frac{\lambda}{\lambda + \beta}\,z.$$ -/
theorem proximalMap_moreauEnvelope {g : E₂ → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E₂ × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) (z : E₂) :
    TauCeti.proximalMap (fun p ↦ (TauCeti.moreauEnvelope g lam.toNNReal p : EReal))
      beta.toNNReal z =
      (beta / (lam + beta)) • TauCeti.proximalMap g (lam + beta).toNNReal z +
        (lam / (lam + beta)) • z := by
  have hlam_nn : 0 < lam.toNNReal := Real.toNNReal_pos.mpr hlam
  have hbeta_nn : 0 < beta.toNNReal := Real.toNNReal_pos.mpr hbeta
  have hsum : 0 < lam + beta := add_pos hlam hbeta
  have hsum_nn : 0 < (lam + beta).toNNReal := Real.toNNReal_pos.mpr hsum
  have hsum_ne : lam + beta ≠ 0 := hsum.ne'
  set u : E₂ := TauCeti.proximalMap g (lam + beta).toNNReal z
  set pStar : E₂ := (beta / (lam + beta)) • u + (lam / (lam + beta)) • z
  have hp_sub_u : pStar - u = (lam / (lam + beta)) • (z - u) := by
    have hcoeff : beta / (lam + beta) - 1 = -(lam / (lam + beta)) := by field_simp; ring
    simp only [pStar]
    calc (beta / (lam + beta)) • u + (lam / (lam + beta)) • z - u
        = (lam / (lam + beta)) • z + (beta / (lam + beta) - 1) • u := by module
      _ = (lam / (lam + beta)) • (z - u) := by rw [hcoeff]; module
  have hz_sub_p : z - pStar = (beta / (lam + beta)) • (z - u) := by
    have hcoeff : 1 - lam / (lam + beta) = beta / (lam + beta) := by field_simp; ring
    simp only [pStar]
    calc z - ((beta / (lam + beta)) • u + (lam / (lam + beta)) • z)
        = (1 - lam / (lam + beta)) • z - (beta / (lam + beta)) • u := by module
      _ = (beta / (lam + beta)) • (z - u) := by rw [hcoeff]; module
  have hstep_lam :
      (lam.toNNReal : ℝ)⁻¹ • (pStar - u) = ((lam + beta).toNNReal : ℝ)⁻¹ • (z - u) := by
    rw [Real.coe_toNNReal lam hlam.le, Real.coe_toNNReal (lam + beta) hsum.le, hp_sub_u, smul_smul]
    congr 1; have hlam_ne : lam ≠ 0 := hlam.ne'; field_simp
  have hstep_beta :
      (beta.toNNReal : ℝ)⁻¹ • (z - pStar) = (lam.toNNReal : ℝ)⁻¹ • (pStar - u) := by
    rw [hstep_lam, Real.coe_toNNReal beta hbeta.le, Real.coe_toNNReal (lam + beta) hsum.le,
      hz_sub_p, smul_smul]
    congr 1; have hbeta_ne : beta ≠ 0 := hbeta.ne'; field_simp
  have hu_sub : (lam.toNNReal : ℝ)⁻¹ • (pStar - u) ∈ TauCeti.subdifferential (innerₗ E₂) g u := by
    rw [hstep_lam]
    exact TauCeti.smul_sub_proximalMap_mem_subdifferential hg hconv hlsc hsum_nn z
  have hu_prox : u = TauCeti.proximalMap g lam.toNNReal pStar :=
    (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg hconv hlsc hlam_nn).2
      ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg hconv hlam_nn).2 hu_sub)
  obtain ⟨hM_prop, hM_conv, hM_lsc⟩ := moreauEnvelope_coe_properties hg hconv hlsc hlam
  have hp_sub : (beta.toNNReal : ℝ)⁻¹ • (z - pStar) ∈
      TauCeti.subdifferential (innerₗ E₂)
        (fun p ↦ (TauCeti.moreauEnvelope g lam.toNNReal p : EReal)) pStar := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro q
    have hsand := TauCeti.moreauEnvelope_sub_sandwich hg hconv hlsc hlam_nn pStar (q - pStar)
    have h0 := hsand.1.trans hsand.2.1
    rw [add_sub_cancel, ← hu_prox] at h0
    rw [innerₗ_apply_apply, real_inner_comm, hstep_beta]
    linarith
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      hM_prop hM_conv hM_lsc hbeta_nn).2
    ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      hM_prop hM_conv hbeta_nn).2 hp_sub)).symm

end ProximalMoreauEnvelope

namespace MinimaxProblem

section GeneralSpace

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  (P : MinimaxProblem E₁ E₂)

omit [FiniteDimensional ℝ E₂] in
private lemma augLag_quad_completion {σ : ℝ} (hσ : 0 < σ) (a q y : E₂) :
    ⟪y, a - q⟫_ℝ + (σ / 2) * ‖a - q‖ ^ 2 =
      ‖(a + σ⁻¹ • y) - q‖ ^ 2 / (2 * σ⁻¹) - (2 * σ)⁻¹ * ‖y‖ ^ 2 := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hsplit : (a + σ⁻¹ • y) - q = (a - q) + σ⁻¹ • y := by abel
  rw [hsplit, norm_add_sq_real, real_inner_smul_right, real_inner_comm (a - q) y,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le), mul_pow]
  field_simp; ring

/-! ### Section 5.1: Connection between RADA and RALM -/

/-- The augmented Lagrangian $\mathcal{L}_\sigma(x, q; y) := f(x) + h^*(q) +
\langle y, \mathcal{A}(x) - q \rangle + \frac{\sigma}{2}\|\mathcal{A}(x) - q\|^2$. -/
def augLag (σ : ℝ) (x : E₁) (q y : E₂) : ℝ :=
  P.f x + (P.hConj q).toReal + ⟪y, P.A x - q⟫_ℝ + (σ / 2) * ‖P.A x - q‖ ^ 2

/-- Definitional unfolding of `augLag`. -/
theorem augLag_def (σ : ℝ) (x : E₁) (q y : E₂) :
    P.augLag σ x q y =
      P.f x + (P.hConj q).toReal + ⟪y, P.A x - q⟫_ℝ + (σ / 2) * ‖P.A x - q‖ ^ 2 := rfl

/-- The reduced RALM primal subproblem objective
$\mathcal{L}_k(x) := f(x) + M_{h^*/\sigma}(\mathcal{A}(x) + \sigma^{-1} y_k)$. -/
def ralmSubprob (σ : ℝ) (yk : E₂) (x : E₁) : ℝ :=
  P.f x + P.moreauHConj σ⁻¹ (P.A x + σ⁻¹ • yk)

/-- Definitional unfolding of `ralmSubprob`. -/
theorem ralmSubprob_def (σ : ℝ) (yk : E₂) (x : E₁) :
    P.ralmSubprob σ yk x = P.f x + P.moreauHConj σ⁻¹ (P.A x + σ⁻¹ • yk) := rfl

/-- The RALM dual multiplier update
$y_k + \sigma(\mathcal{A}(x) - \mathrm{prox}_{h^*/\sigma}(\mathcal{A}(x) + \sigma^{-1} y_k))$. -/
def ralmYUpdate (σ : ℝ) (yk : E₂) (x : E₁) : E₂ :=
  yk + σ • (P.A x - P.proxHConj σ⁻¹ (P.A x + σ⁻¹ • yk))

/-- Definitional unfolding of `ralmYUpdate`. -/
theorem ralmYUpdate_def (σ : ℝ) (yk : E₂) (x : E₁) :
    P.ralmYUpdate σ yk x = yk + σ • (P.A x - P.proxHConj σ⁻¹ (P.A x + σ⁻¹ • yk)) := rfl

/-- Eliminating $q$ from $\mathcal{L}_\sigma(x, q; y_k)$: for $\sigma > 0$,
$q^* = \mathrm{prox}_{h^*/\sigma}(\mathcal{A}(x) + \sigma^{-1} y_k)$ globally minimizes
$q \mapsto \mathcal{L}_\sigma(x, q; y_k)$ with minimum value
$\mathcal{L}_k(x) - \frac{1}{2\sigma}\|y_k\|^2$. -/
theorem augLag_minimizer_eq_ralmSubprob {σ : ℝ} (hσ : 0 < σ) (x : E₁) (yk : E₂) :
    IsMinOn (fun q ↦ P.augLag σ x q yk) Set.univ (P.proxHConj σ⁻¹ (P.A x + σ⁻¹ • yk)) ∧
      P.augLag σ x (P.proxHConj σ⁻¹ (P.A x + σ⁻¹ • yk)) yk =
        P.ralmSubprob σ yk x - (2 * σ)⁻¹ * ‖yk‖ ^ 2 := by
  have hτ : 0 < σ⁻¹ := inv_pos.mpr hσ
  have hτ_nn : 0 < (σ⁻¹).toNNReal := Real.toNNReal_pos.mpr hτ
  set w : E₂ := P.A x + σ⁻¹ • yk
  have hattain := TauCeti.moreauEnvelope_eq_toReal_add_div
    P.isProper_hConj P.convex_hConj P.lsc_hConj hτ_nn w
  rw [Real.coe_toNNReal σ⁻¹ hτ.le] at hattain
  have hval : P.augLag σ x (P.proxHConj σ⁻¹ w) yk =
      P.ralmSubprob σ yk x - (2 * σ)⁻¹ * ‖yk‖ ^ 2 := by
    have hq := augLag_quad_completion (E₂ := E₂) hσ (P.A x) (P.proxHConj σ⁻¹ w) yk
    rw [augLag_def, ralmSubprob_def, moreauHConj_def, proxHConj_def]
    simp only [proxHConj_def, w] at hq hattain ⊢; linarith
  refine ⟨isMinOn_univ_iff.mpr fun q ↦ ?_, hval⟩
  have hle := TauCeti.moreauEnvelope_le_toReal_add_div
    P.isProper_hConj P.convex_hConj P.lsc_hConj hτ_nn w (P.hConj_ne_top q)
  rw [Real.coe_toNNReal σ⁻¹ hτ.le] at hle
  have hq := augLag_quad_completion (E₂ := E₂) hσ (P.A x) q yk
  rw [hval, ralmSubprob_def, moreauHConj_def, augLag_def]
  simp only [w] at hq hle ⊢; linarith

/-- When $\sigma > 0$, $\lambda = 0$, and $\beta = \sigma^{-1}$, $\Phi_k$ coincides with the RALM
subproblem $\mathcal{L}_k$ up to the $x$-independent constant $-\frac{1}{2\sigma}\|y_k\|^2$. -/
theorem PhiK_zero_eq_ralmSubprob_sub {σ : ℝ} (hσ : 0 < σ) (yk : E₂) (x : E₁) :
    P.PhiK 0 σ⁻¹ yk x = P.ralmSubprob σ yk x - (2 * σ)⁻¹ * ‖yk‖ ^ 2 := by
  rw [P.PhiK_eq_moreauHConj (by positivity : 0 < 0 + σ⁻¹) yk x, zero_add, ralmSubprob_def]
  have hcoef : σ⁻¹ / 2 = (2 * σ)⁻¹ := by have hσ_ne : σ ≠ 0 := hσ.ne'; field_simp
  rw [hcoef]

/-- When $\sigma > 0$, $\lambda = 0$, and $\beta = \sigma^{-1}$, the Riemannian gradients of
$\Phi_k$ and $\mathcal{L}_k$ coincide identically. -/
theorem rgrad_PhiK_zero_eq_rgrad_ralmSubprob {σ : ℝ} (hσ : 0 < σ) (yk : E₂) (x : E₁) :
    Optimization.embeddedRGrad P.M (P.PhiK 0 σ⁻¹ yk) x =
      Optimization.embeddedRGrad P.M (P.ralmSubprob σ yk) x := by
  have hfun : P.PhiK 0 σ⁻¹ yk = fun x' ↦ P.ralmSubprob σ yk x' + -((2 * σ)⁻¹ * ‖yk‖ ^ 2) :=
    funext fun x' ↦ by rw [P.PhiK_zero_eq_ralmSubprob_sub hσ yk x', sub_eq_add_neg]
  rw [hfun, Optimization.embeddedRGrad_add_const]

/-- When $\sigma > 0$, $\lambda = 0$, and $\beta = \sigma^{-1}$, the RADA dual update reduces
identically to the RALM dual update. -/
theorem yUpdate_zero_eq_ralmYUpdate {σ : ℝ} (hσ : 0 < σ) (yk : E₂) (x : E₁) :
    P.yUpdate 0 σ⁻¹ yk x = P.ralmYUpdate σ yk x := by
  rw [P.yUpdate_eq_sub_proxHConj (by positivity : 0 < 0 + σ⁻¹) yk x, zero_add, inv_inv,
    ralmYUpdate_def, add_sub_assoc, smul_add, smul_inv_smul₀ hσ.ne']

/-- When $\beta = 0$ and $\lambda > 0$, $\Phi_k$ reduces to the Riemannian smoothing objective
$f(x) + M_{\lambda h^*}(\mathcal{A}(x))$. -/
theorem PhiK_beta_zero_eq_smoothing {lam : ℝ} (hlam : 0 < lam) (yk : E₂) (x : E₁) :
    P.PhiK lam 0 yk x = P.f x + P.moreauHConj lam (P.A x) := by
  rw [P.PhiK_eq_moreauHConj (by linarith : 0 < lam + 0) yk x]
  simp only [add_zero, zero_smul, zero_div, zero_mul, sub_zero]

/-- For `0 < lam + beta`, vector identity expressing $(\lambda + \beta) y_{k+1} - \beta y_k$ as
the primal residual $\mathcal{A}(x) - \mathrm{prox}_{(\lambda + \beta) h^*}(\mathcal{A}(x) +
\beta y_k)$. -/
theorem primal_residual_vec_eq {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) (x : E₁) :
    (lam + beta) • P.yUpdate lam beta yk x - beta • yk =
      P.A x - P.proxHConj (lam + beta) (P.A x + beta • yk) := by
  rw [P.yUpdate_eq_sub_proxHConj hpos yk x, smul_inv_smul₀ hpos.ne']; abel

/-! ### Section 5.2: Connection between RADA-RGD and RADMM / Riemannian sGS-ADMM -/

/-- The smoothed augmented Lagrangian
$\tilde{\mathcal{L}}_\sigma(x, p; y) := f(x) + M_{\lambda h^*}(p) +
\langle y, \mathcal{A}(x) - p \rangle + \frac{\sigma}{2}\|\mathcal{A}(x) - p\|^2$. -/
def smoothAugLag (lam σ : ℝ) (x : E₁) (p y : E₂) : ℝ :=
  P.f x + P.moreauHConj lam p + ⟪y, P.A x - p⟫_ℝ + (σ / 2) * ‖P.A x - p‖ ^ 2

/-- Definitional unfolding of `smoothAugLag`. -/
theorem smoothAugLag_def (lam σ : ℝ) (x : E₁) (p y : E₂) :
    P.smoothAugLag lam σ x p y =
      P.f x + P.moreauHConj lam p + ⟪y, P.A x - p⟫_ℝ + (σ / 2) * ‖P.A x - p‖ ^ 2 := rfl

/-- Closed-form minimizer $p(x) := \arg\min_{p \in \mathcal{E}_2}
\tilde{\mathcal{L}}_{1/\beta}(x, p; y_k)$ of the smoothed augmented Lagrangian:
$$p(x) = \frac{\beta}{\lambda + \beta}\,\mathrm{prox}_{(\lambda + \beta) h^*}
  (\mathcal{A}(x) + \beta y_k) + \frac{\lambda}{\lambda + \beta}(\mathcal{A}(x) + \beta y_k).$$ -/
def admmPStar (lam beta : ℝ) (yk : E₂) (x : E₁) : E₂ :=
  (beta / (lam + beta)) • P.proxHConj (lam + beta) (P.A x + beta • yk) +
    (lam / (lam + beta)) • (P.A x + beta • yk)

/-- Definitional unfolding of `admmPStar`. -/
theorem admmPStar_def (lam beta : ℝ) (yk : E₂) (x : E₁) :
    P.admmPStar lam beta yk x =
      (beta / (lam + beta)) • P.proxHConj (lam + beta) (P.A x + beta • yk) +
        (lam / (lam + beta)) • (P.A x + beta • yk) := rfl

/-- For $\lambda > 0$ and $\beta > 0$, `P.admmPStar lam beta yk x` is the unique global minimizer
of $p \mapsto \tilde{\mathcal{L}}_{1/\beta}(x, p; y_k)$ on $\mathcal{E}_2$. -/
theorem isMinOn_smoothAugLag_admmPStar {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (yk : E₂) (x : E₁) :
    IsMinOn (fun p ↦ P.smoothAugLag lam beta⁻¹ x p yk) Set.univ (P.admmPStar lam beta yk x) ∧
      ∀ p : E₂, IsMinOn (fun q ↦ P.smoothAugLag lam beta⁻¹ x q yk) Set.univ p →
        p = P.admmPStar lam beta yk x := by
  have hbeta_inv : 0 < beta⁻¹ := inv_pos.mpr hbeta
  have hbeta_nn : 0 < beta.toNNReal := Real.toNNReal_pos.mpr hbeta
  set z : E₂ := P.A x + beta • yk
  set M_ereal : E₂ → EReal := fun p ↦ (TauCeti.moreauEnvelope P.hConj lam.toNNReal p : EReal)
  obtain ⟨hM_prop, hM_conv, hM_lsc⟩ :=
    moreauEnvelope_coe_properties P.isProper_hConj P.convex_hConj P.lsc_hConj hlam
  have hprox_eq : TauCeti.proximalMap M_ereal beta.toNNReal z = P.admmPStar lam beta yk x := by
    rw [admmPStar_def, proxHConj_def]
    exact proximalMap_moreauEnvelope P.isProper_hConj P.convex_hConj P.lsc_hConj hlam hbeta z
  have hobj : ∀ p : E₂, P.smoothAugLag lam beta⁻¹ x p yk =
      P.f x + (TauCeti.moreauEnvelope P.hConj lam.toNNReal p + ‖z - p‖ ^ 2 / (2 * beta)) -
        (2 * beta⁻¹)⁻¹ * ‖yk‖ ^ 2 := fun p ↦ by
    have hq := augLag_quad_completion (E₂ := E₂) hbeta_inv (P.A x) p yk
    rw [inv_inv] at hq
    rw [smoothAugLag_def, moreauHConj_def]
    simp only [z] at hq ⊢; linarith
  have hstrong : ∀ p : E₂,
      P.smoothAugLag lam beta⁻¹ x (P.admmPStar lam beta yk x) yk +
        ‖p - P.admmPStar lam beta yk x‖ ^ 2 / (2 * beta) ≤
      P.smoothAugLag lam beta⁻¹ x p yk := fun p ↦ by
    have h1 := TauCeti.moreauEnvelope_add_div_le_toReal_add_div hM_prop hM_conv hM_lsc hbeta_nn z
      (EReal.coe_ne_top (TauCeti.moreauEnvelope P.hConj lam.toNNReal p))
    have h2 := TauCeti.moreauEnvelope_eq_toReal_add_div hM_prop hM_conv hM_lsc hbeta_nn z
    rw [Real.coe_toNNReal beta hbeta.le, hprox_eq] at h1 h2
    simp only [EReal.toReal_coe] at h1 h2
    rw [hobj (P.admmPStar lam beta yk x), hobj p]; linarith
  refine ⟨isMinOn_univ_iff.mpr fun p ↦ ?_, fun p hp ↦ ?_⟩
  · have hnn : 0 ≤ ‖p - P.admmPStar lam beta yk x‖ ^ 2 / (2 * beta) := by positivity
    linarith [hstrong p]
  · have hle := (isMinOn_univ_iff.mp hp) (P.admmPStar lam beta yk x)
    have hdiv_le : ‖p - P.admmPStar lam beta yk x‖ ^ 2 / (2 * beta) ≤ 0 := by linarith [hstrong p]
    have hsq_le : ‖p - P.admmPStar lam beta yk x‖ ^ 2 ≤ 0 :=
      (div_le_iff₀ (by positivity : 0 < 2 * beta)).mp hdiv_le |>.trans_eq (zero_mul _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [norm_nonneg (p - P.admmPStar lam beta yk x),
        sq_nonneg ‖p - P.admmPStar lam beta yk x‖]))

/-- Residual identity for `admmPStar`: for $\lambda > 0$ and $\beta > 0$,
$$\mathcal{A}(x) - p(x) = \frac{\beta}{\lambda + \beta}\left(\mathcal{A}(x) - \lambda y_k
  - \mathrm{prox}_{(\lambda + \beta) h^*}(\mathcal{A}(x) + \beta y_k)\right).$$ -/
theorem sub_admmPStar_eq {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta) (yk : E₂) (x : E₁) :
    P.A x - P.admmPStar lam beta yk x =
      (beta / (lam + beta)) •
        (P.A x - lam • yk - P.proxHConj (lam + beta) (P.A x + beta • yk)) := by
  have hsum_ne : lam + beta ≠ 0 := (add_pos hlam hbeta).ne'
  have h1 : 1 - lam / (lam + beta) = beta / (lam + beta) := by field_simp; ring
  have h2 : (lam / (lam + beta)) * beta = (beta / (lam + beta)) * lam := by field_simp
  rw [admmPStar_def]
  set q : E₂ := P.proxHConj (lam + beta) (P.A x + beta • yk)
  calc P.A x - ((beta / (lam + beta)) • q + (lam / (lam + beta)) • (P.A x + beta • yk))
      = (1 - lam / (lam + beta)) • P.A x - ((lam / (lam + beta)) * beta) • yk -
          (beta / (lam + beta)) • q := by module
    _ = (beta / (lam + beta)) • P.A x - ((beta / (lam + beta)) * lam) • yk -
          (beta / (lam + beta)) • q := by rw [h1, h2]
    _ = (beta / (lam + beta)) • (P.A x - lam • yk - q) := by module

/-- Dual update equivalence between Riemannian sGS-ADMM and RADA-RGD: for $\lambda > 0$ and
$\beta > 0$, $y_k + \beta^{-1}(\mathcal{A}(x) - p(x))$ coincides identically with
`P.yUpdate lam beta yk x`. -/
theorem proposition_relation_ADMM_y {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (yk : E₂) (x : E₁) :
    yk + beta⁻¹ • (P.A x - P.admmPStar lam beta yk x) = P.yUpdate lam beta yk x := by
  have hsum : 0 < lam + beta := add_pos hlam hbeta
  have hsum_ne : lam + beta ≠ 0 := hsum.ne'
  have hbeta_ne : beta ≠ 0 := hbeta.ne'
  have h1 : beta⁻¹ * (beta / (lam + beta)) = (lam + beta)⁻¹ := by field_simp
  have h2 : 1 - (lam + beta)⁻¹ * lam = (lam + beta)⁻¹ * beta := by field_simp; ring
  rw [P.sub_admmPStar_eq hlam hbeta yk x, smul_smul, h1, P.yUpdate_eq_sub_proxHConj hsum yk x]
  set q : E₂ := P.proxHConj (lam + beta) (P.A x + beta • yk)
  calc yk + (lam + beta)⁻¹ • (P.A x - lam • yk - q)
      = (1 - (lam + beta)⁻¹ * lam) • yk + (lam + beta)⁻¹ • P.A x - (lam + beta)⁻¹ • q := by module
    _ = ((lam + beta)⁻¹ * beta) • yk + (lam + beta)⁻¹ • P.A x - (lam + beta)⁻¹ • q := by rw [h2]
    _ = (lam + beta)⁻¹ • (beta • yk + P.A x - q) := by module

/-- Partial Euclidean gradient of the smoothed augmented Lagrangian with respect to $x$:
$\nabla_x \tilde{\mathcal{L}}_\sigma(x, p; y) =
\nabla f(x) + \nabla\mathcal{A}(x)^\top(y + \sigma(\mathcal{A}(x) - p))$. -/
theorem hasGradientAt_smoothAugLag_fst (lam σ : ℝ) (p y : E₂) (x : E₁) :
    HasGradientAt (fun x' ↦ P.smoothAugLag lam σ x' p y)
      (P.gradXF x (y + σ • (P.A x - p))) x := by
  have hf : HasFDerivAt P.f (InnerProductSpace.toDual ℝ E₁ (gradient P.f x)) x :=
    (P.contDiff_f.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
  have hA : HasFDerivAt P.A (fderiv ℝ P.A x) x :=
    (P.contDiff_A.differentiable one_ne_zero x).hasFDerivAt
  have hadj : ∀ v : E₂, (innerSL ℝ v).comp (fderiv ℝ P.A x) =
      InnerProductSpace.toDual ℝ E₁ ((fderiv ℝ P.A x).adjoint v) := fun v ↦ by
    ext w
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  have hlin : HasFDerivAt (fun x' ↦ ⟪y, P.A x' - p⟫_ℝ)
      (InnerProductSpace.toDual ℝ E₁ ((fderiv ℝ P.A x).adjoint y)) x := by
    rw [← hadj y]
    exact (innerSL ℝ y).hasFDerivAt.comp x (hA.sub_const p)
  have hquad : HasFDerivAt (fun x' ↦ (σ / 2) * ‖P.A x' - p‖ ^ 2)
      (InnerProductSpace.toDual ℝ E₁ ((fderiv ℝ P.A x).adjoint (σ • (P.A x - p)))) x := by
    have hcomp := ((TauCeti.hasFDerivAt_norm_sq_sub p (P.A x)).comp x hA).const_mul (σ / 2)
    have hderiv : (σ / 2) • ((2 • innerSL ℝ (P.A x - p)).comp (fderiv ℝ P.A x)) =
        InnerProductSpace.toDual ℝ E₁ ((fderiv ℝ P.A x).adjoint (σ • (P.A x - p))) := by
      rw [← hadj (σ • (P.A x - p))]
      ext w
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rwa [hderiv] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt, gradXF_def, map_add, map_add, map_add]
  simpa only [smoothAugLag_def, add_assoc] using
    ((hf.add_const (P.moreauHConj lam p)).fun_add hlin).fun_add hquad

/-- Euclidean gradient equivalence between the smoothed augmented Lagrangian and $\Phi_k$: for
$\lambda > 0$ and $\beta > 0$, at $p = p(x)$ we have
$\nabla_x \tilde{\mathcal{L}}_{1/\beta}(x, p(x); y_k) = \nabla \Phi_k(x)$. -/
theorem hasGradientAt_smoothAugLag_fst_eq_PhiK {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (yk : E₂) (x : E₁) :
    HasGradientAt
      (fun x' ↦ P.smoothAugLag lam beta⁻¹ x' (P.admmPStar lam beta yk x) yk)
      (gradient (P.PhiK lam beta yk) x) x := by
  have hgrad := P.hasGradientAt_smoothAugLag_fst lam beta⁻¹ (P.admmPStar lam beta yk x) yk x
  rwa [P.proposition_relation_ADMM_y hlam hbeta yk x,
    ← P.gradient_PhiK (add_pos hlam hbeta) yk x] at hgrad

/-- Riemannian gradient equivalence between the smoothed augmented Lagrangian and $\Phi_k$: for
$\lambda > 0$ and $\beta > 0$, at $p = p(x)$ we have
$\mathrm{grad}_x \tilde{\mathcal{L}}_{1/\beta}(x, p(x); y_k) = \mathrm{grad}\,\Phi_k(x)$. -/
theorem rgrad_smoothAugLag_fst_eq_rgrad_PhiK {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (yk : E₂) (x : E₁) :
    Optimization.embeddedRGrad P.M
        (fun x' ↦ P.smoothAugLag lam beta⁻¹ x' (P.admmPStar lam beta yk x) yk) x =
      Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x := by
  rw [Optimization.embeddedRGrad_def, Optimization.embeddedRGrad_def,
    (P.hasGradientAt_smoothAugLag_fst_eq_PhiK hlam hbeta yk x).gradient]

/-- Primal retraction update equivalence between Riemannian sGS-ADMM and RADA-RGD: for
$\lambda > 0$, $\beta > 0$, any retraction `R`, and any stepsize `ζ`,
$\mathrm{R}_x(-\zeta\,\mathrm{grad}_x \tilde{\mathcal{L}}_{1/\beta}(x, p(x); y_k)) =
\mathrm{R}_x(-\zeta\,\mathrm{grad}\,\Phi_k(x))$. -/
theorem proposition_relation_ADMM_x {lam beta : ℝ} (hlam : 0 < lam) (hbeta : 0 < beta)
    (yk : E₂) (x : E₁) (ζ : ℝ) (R : E₁ → E₁ → E₁) :
    R x (-ζ • Optimization.embeddedRGrad P.M
        (fun x' ↦ P.smoothAugLag lam beta⁻¹ x' (P.admmPStar lam beta yk x) yk) x) =
      R x (-ζ • Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x) := by
  rw [P.rgrad_smoothAugLag_fst_eq_rgrad_PhiK hlam hbeta yk x]

end GeneralSpace

section EuclideanResidual

variable {E₁ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]

/-- Exact $\ell_\infty$ primal residual identity on `EuclideanSpace ℝ ι`: whenever
$0 < \lambda + \beta_k$ and $y_{k+1}$ follows the RADA dual update,
$\delta_{k+1} = \|(\lambda + \beta_k) y_{k+1} - \beta_k y_k\|_\infty
  = \|\mathcal{A}(x_{k+1}) - \mathrm{prox}_{(\lambda + \beta_k) h^*}
    (\mathcal{A}(x_{k+1}) + \beta_k y_k)\|_\infty$. -/
theorem primalResidualInf_eq_norm_sub_proxHConj {ι : Type*} [Fintype ι]
    (P : MinimaxProblem E₁ (EuclideanSpace ℝ ι)) {lam : ℝ} {beta : ℕ → ℝ}
    {x : ℕ → E₁} {y : ℕ → EuclideanSpace ℝ ι} {k : ℕ}
    (hpos : 0 < lam + beta k)
    (hy : y (k + 1) = P.yUpdate lam (beta k) (y k) (x (k + 1))) :
    primalResidualInf lam beta y k =
      ‖WithLp.toLp ⊤
        (P.A (x (k + 1)) -
          P.proxHConj (lam + beta k) (P.A (x (k + 1)) + beta k • y k) : ι → ℝ)‖ := by
  have hvec : (lam + beta k) • y (k + 1) - beta k • y k =
      P.A (x (k + 1)) - P.proxHConj (lam + beta k) (P.A (x (k + 1)) + beta k • y k) := by
    rw [hy]
    exact P.primal_residual_vec_eq hpos (y k) (x (k + 1))
  change ‖WithLp.toLp ⊤ ((lam + beta k) • y (k + 1) - beta k • y k : ι → ℝ)‖ = _
  simp only [← WithLp.ofLp_smul, ← WithLp.ofLp_sub, hvec]

end EuclideanResidual

end MinimaxProblem

end Papers.arxiv_2409_19588

end

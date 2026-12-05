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

public import Papers.arxiv_2409_19588.Defs

/-!
# Regularized Value Function $\Phi_k$: Moreau Identities, Smoothness, and Bounds

This module establishes the analytical properties of the regularized value function $\Phi_k$ from
Xu, Jiang, Liu, and So (`arXiv:2409.19588`, `RADA-arxiv-2026-version.tex`, *Mathematics of
Operations Research*, 2026) under standard Lean axioms.

## Main declarations

* `MinimaxProblem.quadratic_completion_identity`, `MinimaxProblem.Fk_eq_completed_square`,
  `MinimaxProblem.Fk_add_le_Fk_yUpdate`, `MinimaxProblem.Fk_le_Fk_yUpdate`,
  `MinimaxProblem.PhiK_eq_Fk_yUpdate`, `MinimaxProblem.Fk_le_PhiK`,
  `MinimaxProblem.eq_yUpdate_of_Fk_eq_PhiK`: quadratic completion and unique maximality of
  `yUpdate` in `Fk`.
* `MinimaxProblem.PhiK_eq_moreauH`, `MinimaxProblem.PhiK_eq_moreauHConj`: Moreau envelope
  representations of $\Phi_k$ in terms of $M_{h/(\lambda+\beta)}$ and $M_{(\lambda+\beta)h^*}$.
* `MinimaxProblem.yUpdate_eq_sub_proxHConj`, `MinimaxProblem.yUpdate_mem_subdifferential_hConj`:
  Moreau decomposition and subgradient inclusion identities for the dual update.
* `MinimaxProblem.hasGradientAt_PhiK`, `MinimaxProblem.gradient_PhiK`, `MinimaxProblem.rgrad_PhiK`,
  `RADASequence.rgrad_phiK_eq_rgradXF_yHalf`, `RADASequence.rgradXF_succ_eq_rgrad_phiK`:
  Euclidean and Riemannian gradient identities for $\Phi_k$.
* `MinimaxProblem.PhiK_le_Phi`, `MinimaxProblem.Phi_sub_le_PhiK`,
  `MinimaxProblem.strong_maximality_proxH_step`: two-sided comparison bounds between $\Phi_k$ and
  $\Phi$, and strong maximality of the proximal ascent step.

## Source correspondence

All references below refer to the compiled source `RADA-arxiv-2026-version.tex`:

* **Section 3.1**: Value function $\Phi_k$ `(11)`, dual update `(14)`, Moreau envelope identities
  `(17)`, gradient formula $\nabla \Phi_k$ `(18)`, and the ARPGDA comparison
  relation $\mathrm{grad}_x F(x_k, y_k) = \mathrm{grad}\,\Phi_{k-1}(x_k)$ (line 535).
* **Section 3.2**: **Theorem 2**: proximal ascent step
  $y'_{k+1/2}$ `(28)` (`strong_maximality_proxH_step`), lower comparison bound
  $\Phi_k \ge \Phi - \tfrac{\lambda}{2} R^2 - 2\beta_k R^2$ `(31)` (`Phi_sub_le_PhiK`), and
  gradient relation $\mathrm{grad}\,\Phi_k(x_k) = \mathrm{grad}_x F(x_k, y_{k+1/2})$ `(34)`
  (`RADASequence.rgrad_phiK_eq_rgradXF_yHalf`); **Theorem 3** (`\label{Th2 complexity OS}`,
  eqs. `(35)`–`(38)`): dual subdifferential inclusion (`yUpdate_mem_subdifferential_hConj`).
* **Section 4.1**: Upper comparison bound $\Phi_k \le \Phi$ `(54)`.
* **Section 5.1**: Dual proximal relation (`yUpdate_eq_sub_proxHConj`) used in `(69)`.

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_19588

namespace MinimaxProblem

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  (P : MinimaxProblem E₁ E₂)

/-! ### Quadratic completion and exact maximality of `yUpdate` -/

omit [FiniteDimensional ℝ E₂] in
/-- Quadratic completion identity: for `0 < lam + beta`,
`⟪a, y⟫ - (lam / 2) * ‖y‖ ^ 2 - (beta / 2) * ‖y - yk‖ ^ 2 + (beta / 2) * ‖yk‖ ^ 2 =
  ‖a + beta • yk‖ ^ 2 / (2 * (lam + beta)) -
    ((lam + beta) / 2) * ‖y - (lam + beta)⁻¹ • (a + beta • yk)‖ ^ 2`. -/
theorem quadratic_completion_identity {lam beta : ℝ} (hpos : 0 < lam + beta)
    (a y yk : E₂) :
    ⟪a, y⟫_ℝ - (lam / 2) * ‖y‖ ^ 2 - (beta / 2) * ‖y - yk‖ ^ 2 + (beta / 2) * ‖yk‖ ^ 2 =
      ‖a + beta • yk‖ ^ 2 / (2 * (lam + beta)) -
        ((lam + beta) / 2) * ‖y - (lam + beta)⁻¹ • (a + beta • yk)‖ ^ 2 := by
  have hne : lam + beta ≠ 0 := hpos.ne'
  set z := (lam + beta)⁻¹ • (a + beta • yk)
  have hz : (lam + beta) • z = a + beta • yk := smul_inv_smul₀ hne _
  have h1 : ‖y - yk‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, yk⟫_ℝ + ‖yk‖ ^ 2 := norm_sub_sq_real y yk
  have h2 : ‖y - z‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real y z
  have h3 : (lam + beta) * ⟪y, z⟫_ℝ = ⟪a, y⟫_ℝ + beta * ⟪y, yk⟫_ℝ := by
    rw [← real_inner_smul_right, hz, inner_add_right, real_inner_smul_right, real_inner_comm y a]
  have h4 : (lam + beta) ^ 2 * ‖z‖ ^ 2 = ‖a + beta • yk‖ ^ 2 := by
    rw [← mul_pow, ← abs_of_pos hpos, ← Real.norm_eq_abs, ← norm_smul, hz]
  rw [h1, h2]
  have h5 : ((lam + beta) / 2) * (‖y‖ ^ 2 - 2 * ⟪y, z⟫_ℝ + ‖z‖ ^ 2) =
      ((lam + beta) / 2) * ‖y‖ ^ 2 - ((lam + beta) * ⟪y, z⟫_ℝ) +
        ((lam + beta) ^ 2 * ‖z‖ ^ 2) / (2 * (lam + beta)) := by
    field_simp
  rw [h5, h3, h4]
  ring

/-- Rewriting `P.Fk lam beta yk x y` in completed-square form around the proximal target
`z := (lam + beta)⁻¹ • (P.A x + beta • yk)`. -/
theorem Fk_eq_completed_square {lam beta : ℝ} (hpos : 0 < lam + beta)
    (yk : E₂) (x : E₁) (y : E₂) :
    P.Fk lam beta yk x y =
      P.f x + ‖P.A x + beta • yk‖ ^ 2 / (2 * (lam + beta)) - (beta / 2) * ‖yk‖ ^ 2 -
        ((P.h y).toReal +
          ‖(lam + beta)⁻¹ • (P.A x + beta • yk) - y‖ ^ 2 / (2 * (lam + beta)⁻¹)) := by
  have hq := quadratic_completion_identity (E₂ := E₂) hpos (P.A x) y yk
  have hrev : ‖(lam + beta)⁻¹ • (P.A x + beta • yk) - y‖ =
      ‖y - (lam + beta)⁻¹ • (P.A x + beta • yk)‖ := norm_sub_rev _ _
  have hdiv : ‖y - (lam + beta)⁻¹ • (P.A x + beta • yk)‖ ^ 2 / (2 * (lam + beta)⁻¹) =
      ((lam + beta) / 2) * ‖y - (lam + beta)⁻¹ • (P.A x + beta • yk)‖ ^ 2 := by
    have hne : lam + beta ≠ 0 := hpos.ne'
    field_simp
  rw [Fk_def, F_def, hrev, hdiv]
  linarith

/-- Strong quadratic maximality of `yUpdate` in `Fk`: for `0 < lam + beta` and any `y ∈ dom h`,
`Fk(x, y) + ((lam + beta)/2) * ‖y - yUpdate‖² ≤ Fk(x, yUpdate)`. -/
theorem Fk_add_le_Fk_yUpdate {lam beta : ℝ} (hpos : 0 < lam + beta)
    (yk : E₂) (x : E₁) {y : E₂} (hy : y ∈ P.domH) :
    P.Fk lam beta yk x y + ((lam + beta) / 2) * ‖y - P.yUpdate lam beta yk x‖ ^ 2 ≤
      P.Fk lam beta yk x (P.yUpdate lam beta yk x) := by
  set τ : ℝ := (lam + beta)⁻¹
  have hτ : 0 < τ := inv_pos.mpr hpos
  have hτ_nn : 0 < τ.toNNReal := Real.toNNReal_pos.mpr hτ
  set z : E₂ := τ • (P.A x + beta • yk)
  have hstrong := TauCeti.moreauEnvelope_add_div_le_toReal_add_div P.proper_h P.convex_h P.lsc_h
    hτ_nn z hy
  have hattain := TauCeti.moreauEnvelope_eq_toReal_add_div P.proper_h P.convex_h P.lsc_h hτ_nn z
  rw [Real.coe_toNNReal τ hτ.le] at hstrong hattain
  have hdiv : ‖y - TauCeti.proximalMap P.h τ.toNNReal z‖ ^ 2 / (2 * τ) =
      ((lam + beta) / 2) * ‖y - P.yUpdate lam beta yk x‖ ^ 2 := by
    simp only [yUpdate_def, proxH_def, τ, z]
    have hne : lam + beta ≠ 0 := hpos.ne'
    field_simp
  rw [P.Fk_eq_completed_square hpos yk x y,
    P.Fk_eq_completed_square hpos yk x (P.yUpdate lam beta yk x)]
  change _ ≤ P.f x + ‖P.A x + beta • yk‖ ^ 2 / (2 * (lam + beta)) - (beta / 2) * ‖yk‖ ^ 2 -
    ((P.h (TauCeti.proximalMap P.h τ.toNNReal z)).toReal +
      ‖z - TauCeti.proximalMap P.h τ.toNNReal z‖ ^ 2 / (2 * τ))
  linarith

/-- Optimality inequality: `P.Fk lam beta yk x y ≤ P.Fk lam beta yk x (P.yUpdate lam beta yk x)`
for all `y ∈ P.domH` whenever `0 < lam + beta`. -/
theorem Fk_le_Fk_yUpdate {lam beta : ℝ} (hpos : 0 < lam + beta)
    (yk : E₂) (x : E₁) {y : E₂} (hy : y ∈ P.domH) :
    P.Fk lam beta yk x y ≤ P.Fk lam beta yk x (P.yUpdate lam beta yk x) := by
  have h := P.Fk_add_le_Fk_yUpdate hpos yk x hy
  have hnn : 0 ≤ ((lam + beta) / 2) * ‖y - P.yUpdate lam beta yk x‖ ^ 2 := by positivity
  linarith

/-- Exact attainment of the value function $\Phi_k$:
`P.PhiK lam beta yk x = P.Fk lam beta yk x (P.yUpdate lam beta yk x)`. -/
theorem PhiK_eq_Fk_yUpdate {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) (x : E₁) :
    P.PhiK lam beta yk x = P.Fk lam beta yk x (P.yUpdate lam beta yk x) := by
  rw [PhiK_def]
  have hbdd : BddAbove ((fun y ↦ P.Fk lam beta yk x y) '' P.domH) :=
    ⟨P.Fk lam beta yk x (P.yUpdate lam beta yk x),
      by rintro _ ⟨y, hy, rfl⟩; exact P.Fk_le_Fk_yUpdate hpos yk x hy⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (P.domH_nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact P.Fk_le_Fk_yUpdate hpos yk x hy
  · exact le_csSup hbdd (mem_image_of_mem _ (P.yUpdate_mem_domH hpos yk x))

/-- Every `y ∈ P.domH` satisfies `P.Fk lam beta yk x y ≤ P.PhiK lam beta yk x`. -/
theorem Fk_le_PhiK {lam beta : ℝ} (hpos : 0 < lam + beta)
    (yk : E₂) (x : E₁) {y : E₂} (hy : y ∈ P.domH) :
    P.Fk lam beta yk x y ≤ P.PhiK lam beta yk x := by
  rw [P.PhiK_eq_Fk_yUpdate hpos yk x]
  exact P.Fk_le_Fk_yUpdate hpos yk x hy

/-- Uniqueness of the maximizer of `Fk`: any `y ∈ P.domH` attaining `PhiK` equals `yUpdate`. -/
theorem eq_yUpdate_of_Fk_eq_PhiK {lam beta : ℝ} (hpos : 0 < lam + beta)
    {yk : E₂} {x : E₁} {y : E₂} (hy : y ∈ P.domH)
    (hmax : P.Fk lam beta yk x y = P.PhiK lam beta yk x) :
    y = P.yUpdate lam beta yk x := by
  have h := P.Fk_add_le_Fk_yUpdate hpos yk x hy
  rw [← P.PhiK_eq_Fk_yUpdate hpos yk x, hmax] at h
  have h0 : ‖y - P.yUpdate lam beta yk x‖ ^ 2 ≤ 0 := by
    have hhalf : 0 < (lam + beta) / 2 := half_pos hpos
    nlinarith
  have hnorm : ‖y - P.yUpdate lam beta yk x‖ = 0 := by
    nlinarith [norm_nonneg (y - P.yUpdate lam beta yk x), sq_nonneg ‖y - P.yUpdate lam beta yk x‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-! ### Moreau Envelope Identities for $\Phi_k$ (Eq. `(17)`) -/

/-- First Moreau envelope representation of $\Phi_k$: for `0 < lam + beta`,
$$\Phi_k(x) = f(x) + \frac{1}{2(\lambda+\beta)}\|\mathcal{A}(x)+\beta y_k\|^2
  - M_{h/(\lambda+\beta)}\!\left(\frac{\mathcal{A}(x)+\beta y_k}{\lambda+\beta}\right)
  - \frac{\beta}{2}\|y_k\|^2.$$ -/
theorem PhiK_eq_moreauH {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) (x : E₁) :
    P.PhiK lam beta yk x =
      P.f x + ‖P.A x + beta • yk‖ ^ 2 / (2 * (lam + beta)) -
        P.moreauH (lam + beta)⁻¹ ((lam + beta)⁻¹ • (P.A x + beta • yk)) -
        (beta / 2) * ‖yk‖ ^ 2 := by
  set τ : ℝ := (lam + beta)⁻¹
  have hτ : 0 < τ := inv_pos.mpr hpos
  have hattain := TauCeti.moreauEnvelope_eq_toReal_add_div P.proper_h P.convex_h P.lsc_h
    (Real.toNNReal_pos.mpr hτ) (τ • (P.A x + beta • yk))
  rw [Real.coe_toNNReal τ hτ.le] at hattain
  rw [P.PhiK_eq_Fk_yUpdate hpos yk x, P.Fk_eq_completed_square hpos yk x (P.yUpdate lam beta yk x)]
  simp only [yUpdate_def, proxH_def, moreauH_def, τ] at hattain ⊢
  linarith

/-- Second Moreau envelope representation of $\Phi_k$ via $h^*$: for `0 < lam + beta`,
$$\Phi_k(x) = f(x) + M_{(\lambda+\beta) h^*}(\mathcal{A}(x) + \beta y_k)
  - \frac{\beta}{2}\|y_k\|^2.$$ -/
theorem PhiK_eq_moreauHConj {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) (x : E₁) :
    P.PhiK lam beta yk x =
      P.f x + P.moreauHConj (lam + beta) (P.A x + beta • yk) - (beta / 2) * ‖yk‖ ^ 2 := by
  have hdec := moreau_envelope_decomposition_real P.isProper_hConj P.convex_hConj P.lsc_hConj
    hpos (P.A x + beta • yk)
  rw [P.hConj_biconjugate] at hdec
  rw [P.PhiK_eq_moreauH hpos yk x]
  simp only [moreauH_def, moreauHConj_def] at hdec ⊢
  linarith

/-! ### Gradient of $\Phi_k$ (Eq. `(18)`) and Dual Proximal Identities -/

/-- Moreau decomposition identity for `yUpdate`: for `0 < lam + beta`,
`yUpdate lam beta yk x = (lam + beta)⁻¹ • (beta • yk + A(x) - prox_{(lam+beta)h*}(A(x)+beta•yk))`.
-/
theorem yUpdate_eq_sub_proxHConj {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) (x : E₁) :
    P.yUpdate lam beta yk x =
      (lam + beta)⁻¹ •
        (beta • yk + P.A x - P.proxHConj (lam + beta) (P.A x + beta • yk)) := by
  have hdec := moreau_decomposition_real P.isProper_hConj P.convex_hConj P.lsc_hConj
    hpos (P.A x + beta • yk)
  rw [P.hConj_biconjugate] at hdec
  have hsub : (lam + beta) • P.yUpdate lam beta yk x =
      beta • yk + P.A x - P.proxHConj (lam + beta) (P.A x + beta • yk) := by
    simp only [yUpdate_def, proxH_def, proxHConj_def]
    calc (lam + beta) • TauCeti.proximalMap P.h (lam + beta)⁻¹.toNNReal
          ((lam + beta)⁻¹ • (P.A x + beta • yk))
        = (P.A x + beta • yk) - TauCeti.proximalMap P.hConj (lam + beta).toNNReal
            (P.A x + beta • yk) := eq_sub_of_add_eq' hdec.symm
      _ = beta • yk + P.A x - TauCeti.proximalMap P.hConj (lam + beta).toNNReal
            (P.A x + beta • yk) := by rw [add_comm (P.A x) (beta • yk)]
  rw [← hsub, inv_smul_smul₀ hpos.ne']

/-- Subgradient inclusion for the dual update: for `0 < lam + beta`,
`yUpdate lam beta yk x ∈ ∂h*(prox_{(lam + beta) h*}(A(x) + beta • yk))`. -/
theorem yUpdate_mem_subdifferential_hConj {lam beta : ℝ} (hpos : 0 < lam + beta)
    (yk : E₂) (x : E₁) :
    P.yUpdate lam beta yk x ∈
      TauCeti.subdifferential (innerₗ E₂) P.hConj
        (P.proxHConj (lam + beta) (P.A x + beta • yk)) := by
  have hthm := (theorem_gradient_of_moreau P.isProper_hConj P.convex_hConj P.lsc_hConj hpos).1
    (P.A x + beta • yk)
  have hsub := hthm.2.2
  rw [P.hConj_biconjugate] at hsub
  simpa only [yUpdate_def, proxH_def, proxHConj_def] using hsub

/-- Fréchet gradient of $\Phi_k$: for `0 < lam + beta`,
$$\nabla \Phi_k(x) = \nabla f(x) + \nabla \mathcal{A}(x)^\top
  \mathrm{prox}_{h/(\lambda+\beta)}\!\left(\frac{\mathcal{A}(x)+\beta y_k}{\lambda+\beta}
  \right).$$ -/
theorem hasGradientAt_PhiK {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) (x : E₁) :
    HasGradientAt (P.PhiK lam beta yk) (P.gradXF x (P.yUpdate lam beta yk x)) x := by
  have hfun : P.PhiK lam beta yk =
      fun x' ↦ P.f x' + P.moreauHConj (lam + beta) (P.A x' + beta • yk) -
        (beta / 2) * ‖yk‖ ^ 2 :=
    funext fun x' ↦ P.PhiK_eq_moreauHConj hpos yk x'
  rw [hfun]
  have hf : HasFDerivAt P.f (InnerProductSpace.toDual ℝ E₁ (gradient P.f x)) x :=
    (P.contDiff_f.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
  have hA : HasFDerivAt (fun x' ↦ P.A x' + beta • yk) (fderiv ℝ P.A x) x :=
    ((P.contDiff_A.differentiable one_ne_zero x).hasFDerivAt).add_const (beta • yk)
  have hthm := (theorem_gradient_of_moreau P.isProper_hConj P.convex_hConj P.lsc_hConj hpos).1
    (P.A x + beta • yk)
  have hM_grad : HasGradientAt (P.moreauHConj (lam + beta)) (P.yUpdate lam beta yk x)
      (P.A x + beta • yk) := by
    have hgrad := hthm.1
    have heq := hthm.2.1
    rw [P.hConj_biconjugate] at heq
    rw [heq] at hgrad
    exact hgrad
  have hcomp : HasFDerivAt (fun x' ↦ P.moreauHConj (lam + beta) (P.A x' + beta • yk))
      ((InnerProductSpace.toDual ℝ E₂ (P.yUpdate lam beta yk x)).comp (fderiv ℝ P.A x)) x :=
    hM_grad.hasFDerivAt.comp x hA
  have hadj : (InnerProductSpace.toDual ℝ E₂ (P.yUpdate lam beta yk x)).comp (fderiv ℝ P.A x) =
      InnerProductSpace.toDual ℝ E₁ ((fderiv ℝ P.A x).adjoint (P.yUpdate lam beta yk x)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]
  rw [hadj] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt, gradXF_def, map_add]
  exact (hf.fun_add hcomp).sub_const ((beta / 2) * ‖yk‖ ^ 2)

/-- Explicit Euclidean gradient formula for $\Phi_k$: for `0 < lam + beta`,
`gradient (P.PhiK lam beta yk) x = P.gradXF x (P.yUpdate lam beta yk x)`. -/
theorem gradient_PhiK {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) (x : E₁) :
    gradient (P.PhiK lam beta yk) x = P.gradXF x (P.yUpdate lam beta yk x) :=
  (P.hasGradientAt_PhiK hpos yk x).gradient

/-- Explicit Riemannian gradient formula for $\Phi_k$: for `0 < lam + beta`,
`grad Φ_k(x) = grad_x F(x, yUpdate(x))`. -/
theorem rgrad_PhiK {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) (x : E₁) :
    Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x =
      P.rgradXF x (P.yUpdate lam beta yk x) := by
  rw [Optimization.embeddedRGrad_def, P.gradient_PhiK hpos yk x, rgradXF_def,
    Optimization.embeddedRGrad_def, P.gradient_F_fst]

/-! ### Two-Sided Comparison Bounds Between $\Phi_k$ and $\Phi$ -/

/-- Upper comparison bound between $\Phi_k$ and $\Phi$: for `0 ≤ lam` and `0 ≤ beta`,
$\Phi_k(x) \le \Phi(x)$. -/
theorem PhiK_le_Phi {lam beta : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta) (yk : E₂) (x : E₁) :
    P.PhiK lam beta yk x ≤ P.Phi x := by
  rw [PhiK_def, Phi_def]
  have hbdd : BddAbove ((fun y ↦ P.F x y) '' P.domH) := by
    refine ⟨P.f x + (P.hConj (P.A x)).toReal, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E₂) P.h y (P.A x)
    rw [innerₗ_apply_apply, real_inner_comm, ← P.coe_toReal_h hy, ← EReal.coe_sub,
      ← hConj_def, ← P.coe_toReal_hConj (P.A x), EReal.coe_le_coe_iff] at hfy
    dsimp only; rw [F_def]; linarith
  refine csSup_le (P.domH_nonempty.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hle : P.Fk lam beta yk x y ≤ P.F x y := by
    rw [Fk_def]
    have h1 : 0 ≤ (lam / 2) * ‖y‖ ^ 2 := by positivity
    have h2 : 0 ≤ (beta / 2) * ‖y - yk‖ ^ 2 := by positivity
    linarith
  exact hle.trans (le_csSup hbdd (mem_image_of_mem _ hy))

/-- Lower comparison bound between $\Phi$ and $\Phi_k$: for `0 < lam + beta`, `0 ≤ lam`,
`0 ≤ beta`, and `yk ∈ dom h`,
$\Phi(x) - \frac{\lambda}{2} R^2 - 2 \beta R^2 \le \Phi_k(x)$. -/
theorem Phi_sub_le_PhiK {lam beta : ℝ} (hpos : 0 < lam + beta) (hlam : 0 ≤ lam)
    (hbeta : 0 ≤ beta) {yk : E₂} (hyk : yk ∈ P.domH) (x : E₁) :
    P.Phi x - (lam / 2) * P.domRadius ^ 2 - 2 * beta * P.domRadius ^ 2 ≤
      P.PhiK lam beta yk x := by
  rw [Phi_def]
  have hgoal : sSup ((fun y ↦ P.F x y) '' P.domH) ≤
      P.PhiK lam beta yk x + (lam / 2) * P.domRadius ^ 2 + 2 * beta * P.domRadius ^ 2 := by
    refine csSup_le (P.domH_nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hFk_le := P.Fk_le_PhiK hpos yk x hy
    have h1 : ‖y‖ ^ 2 ≤ P.domRadius ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg y) (P.norm_le_domRadius hy) 2
    have h2 : ‖y - yk‖ ^ 2 ≤ (2 * P.domRadius) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (P.norm_sub_le_two_mul_domRadius hy hyk) 2
    have h3 : (lam / 2) * ‖y‖ ^ 2 ≤ (lam / 2) * P.domRadius ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (beta / 2) * ‖y - yk‖ ^ 2 ≤ 2 * beta * P.domRadius ^ 2 := by
      calc (beta / 2) * ‖y - yk‖ ^ 2 ≤ (beta / 2) * (2 * P.domRadius) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * beta * P.domRadius ^ 2 := by ring
    dsimp only
    rw [Fk_def] at hFk_le
    linarith
  linarith

/-! ### Strong Maximality of the Proximal Ascent Step (Theorem 2, Eq. `(28)`) -/

/-- Strong maximality for the proximal ascent step
$y' = \mathrm{prox}_{\gamma h}(y_0 + \gamma \mathcal{A}(x))$: for $\gamma > 0$ and
$y_0 \in \mathrm{dom}\,h$,
$$\frac{1}{2\gamma}\|y_0 - y'\|^2 \le F(x, y') - \frac{1}{2\gamma}\|y' - y_0\|^2 - F(x, y_0).$$ -/
theorem strong_maximality_proxH_step {γ : ℝ} (hγ : 0 < γ) (x : E₁) {y₀ : E₂} (hy₀ : y₀ ∈ P.domH) :
    (2 * γ)⁻¹ * ‖y₀ - P.proxH γ (y₀ + γ • P.A x)‖ ^ 2 ≤
      P.F x (P.proxH γ (y₀ + γ • P.A x)) -
        (2 * γ)⁻¹ * ‖P.proxH γ (y₀ + γ • P.A x) - y₀‖ ^ 2 - P.F x y₀ := by
  set z : E₂ := y₀ + γ • P.A x
  set y' : E₂ := P.proxH γ z
  have hγ_nn : 0 < γ.toNNReal := Real.toNNReal_pos.mpr hγ
  have hstrong := TauCeti.moreauEnvelope_add_div_le_toReal_add_div P.proper_h P.convex_h P.lsc_h
    hγ_nn z hy₀
  have hattain := TauCeti.moreauEnvelope_eq_toReal_add_div P.proper_h P.convex_h P.lsc_h hγ_nn z
  rw [Real.coe_toNNReal γ hγ.le] at hstrong hattain
  have h1 : ‖z - y'‖ ^ 2 = ‖y' - y₀‖ ^ 2 - 2 * γ * ⟪P.A x, y' - y₀⟫_ℝ + γ ^ 2 * ‖P.A x‖ ^ 2 := by
    have hsplit : z - y' = γ • P.A x - (y' - y₀) := by simp only [z]; abel
    rw [hsplit, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
      real_inner_smul_left]
    ring
  have h2 : ‖z - y₀‖ ^ 2 = γ ^ 2 * ‖P.A x‖ ^ 2 := by
    have hsplit : z - y₀ = γ • P.A x := by simp only [z]; abel
    rw [hsplit, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow]
  have hdiv : ‖z - y'‖ ^ 2 / (2 * γ) - ‖z - y₀‖ ^ 2 / (2 * γ) =
      (2 * γ)⁻¹ * ‖y' - y₀‖ ^ 2 - ⟪P.A x, y' - y₀⟫_ℝ := by
    rw [h1, h2]
    have hne : γ ≠ 0 := hγ.ne'
    field_simp
    ring
  have hrev : ‖y₀ - y'‖ ^ 2 / (2 * γ) = (2 * γ)⁻¹ * ‖y₀ - y'‖ ^ 2 := by ring
  have hinner : ⟪P.A x, y' - y₀⟫_ℝ = ⟪P.A x, y'⟫_ℝ - ⟪P.A x, y₀⟫_ℝ := inner_sub_right _ _ _
  simp only [F_def]
  change (2 * γ)⁻¹ * ‖y₀ - y'‖ ^ 2 ≤
    P.f x + ⟪P.A x, y'⟫_ℝ - (P.h y').toReal - (2 * γ)⁻¹ * ‖y' - y₀‖ ^ 2 -
      (P.f x + ⟪P.A x, y₀⟫_ℝ - (P.h y₀).toReal)
  change TauCeti.moreauEnvelope P.h γ.toNNReal z =
    (P.h y').toReal + ‖z - y'‖ ^ 2 / (2 * γ) at hattain
  change TauCeti.moreauEnvelope P.h γ.toNNReal z + ‖y₀ - y'‖ ^ 2 / (2 * γ) ≤
    (P.h y₀).toReal + ‖z - y₀‖ ^ 2 / (2 * γ) at hstrong
  linarith

end MinimaxProblem

/-! ### Gradient Identities Along a `RADASequence` -/

namespace RADASequence

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {P : MinimaxProblem E₁ E₂} (S : RADASequence P)

/-- Along any RADA sequence, for every $k \ge 1$,
$\mathrm{grad}\,\Phi_k(x_k) = \mathrm{grad}_x F(x_k, y_{k+1/2})$. -/
theorem rgrad_phiK_eq_rgradXF_yHalf {k : ℕ} (hk : 1 ≤ k) :
    Optimization.embeddedRGrad P.M (S.phiK k) (S.x k) = P.rgradXF (S.x k) (S.yHalf k) :=
  P.rgrad_PhiK (S.lam_add_beta_pos hk) (S.y k) (S.x k)

/-- Along any RADA sequence, for every $k \ge 1$,
$\mathrm{grad}_x F(x_{k+1}, y_{k+1}) = \mathrm{grad}\,\Phi_k(x_{k+1})$ (equivalently,
$\mathrm{grad}_x F(x_k, y_k) = \mathrm{grad}\,\Phi_{k-1}(x_k)$ for all $k \ge 2$). -/
theorem rgradXF_succ_eq_rgrad_phiK {k : ℕ} (hk : 1 ≤ k) :
    P.rgradXF (S.x (k + 1)) (S.y (k + 1)) =
      Optimization.embeddedRGrad P.M (S.phiK k) (S.x (k + 1)) := by
  rw [S.y_step k hk]
  exact (P.rgrad_PhiK (S.lam_add_beta_pos hk) (S.y k) (S.x (k + 1))).symm

end RADASequence

end Papers.arxiv_2409_19588

end

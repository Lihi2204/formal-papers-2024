module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. M. Farrell, D. Eaton, P. Chitnelawong,
   K. Bencheikh, B. P. van Zyl, "Preserving the Hermiticity of the One-Body Density Matrix for a
   Non-Interacting Fermi Gas", arXiv:2402.02206v3, https://arxiv.org/abs/2402.02206, DOI:
   https://doi.org/10.1088/1751-8121/ad74be. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2402_02206.SymmetricCoordinates

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Potential Taylor Expansions, Local Fermi Wavenumber, and Kohn--Sham Functionals

This module formalizes the second-order center-of-mass potential Taylor expansion, the gradient,
Laplacian, and directional-Hessian shift approximations, the local Fermi wavenumber calculus, and
the Hohenberg--Kohn--Sham energy functional and effective potential (including disproofs and
repairs of two typographical discrepancies) for `arXiv:2402.02206v3` under standard Lean axioms.

## Main declarations

* `potentialQuadApprox`, `isLittleO_leftEndpoint_sub_potentialQuadApprox`,
  `isBigO_leftEndpoint_sub_potentialQuadApprox`, `leftEndpoint_eq_potentialQuadApprox_of_quadratic`:
  second-order center-of-mass Taylor polynomial of $V(\mathbf{R} + \frac{1}{2}\mathbf{s})$.
* `isLittleO_gradient_leftEndpoint_sub`, `gradient_leftEndpoint_eq_of_quadratic`,
  `laplacian_leftEndpoint_eq_of_quadratic`, `tendsto_laplacian_leftEndpoint`,
  `isBigO_laplacian_leftEndpoint_sub`, `isBigO_norm_sq_gradient_leftEndpoint_sub`,
  `not_forall_directionalHessian_leftEndpoint_eq`, `not_forall_gradient_leftEndpoint_center_eq`,
  `directionalHessian_leftEndpoint_eq_of_quadratic`,
  `exists_directionalHessian_leftEndpoint_sub_bound`: gradient, Laplacian, and directional-Hessian
  shift approximations and counterexamples to exact shift invariance.
* `fermiWavenumberSq`, `fermiWavenumber`, `sq_fermiWavenumber`, `fermiWavenumber_pos`,
  `gradient_fermiWavenumberSq`, `laplacian_fermiWavenumberSq`,
  `directionalHessian_fermiWavenumberSq`: local Fermi wavenumber and its differential identities.
* `dftEnergyFunctional`, `ksEffectivePotential`, `ksEffectivePotential_eq_add_self_iff`,
  `not_ksPotential_self_add_of_vext_ne_zero`, `hasDerivAt_dftInteractionExternal`,
  `hasDerivAt_dftEnergyFunctional_ksEffectivePotential`: Kohn--Sham energy functional and
  variational derivative.

## Source correspondence

* `\label{DFTenergy}` (`section_Introduction.tex:6`): `dftEnergyFunctional`,
  `hasDerivAt_dftInteractionExternal`, `hasDerivAt_dftEnergyFunctional_ksEffectivePotential`.
* `\label{vExt}` (`section_Introduction.tex:10`): `ksEffectivePotential`,
  `ksEffectivePotential_eq_add_self_iff`, `not_ksPotential_self_add_of_vext_ne_zero`.
* `\label{Vseries}` (`section_KODM.tex:66`): `potentialQuadApprox`,
  `isLittleO_leftEndpoint_sub_potentialQuadApprox`,
  `isBigO_leftEndpoint_sub_potentialQuadApprox`,
  `leftEndpoint_eq_potentialQuadApprox_of_quadratic`.
* `\label{gradr1}`, `\label{gradr3}` (`section_AppendixA.tex:94-96`):
  `isLittleO_gradient_leftEndpoint_sub`, `gradient_leftEndpoint_eq_of_quadratic`,
  `laplacian_leftEndpoint_eq_of_quadratic`, `isBigO_laplacian_leftEndpoint_sub`,
  `not_forall_directionalHessian_leftEndpoint_eq`, `not_forall_gradient_leftEndpoint_center_eq`,
  `directionalHessian_leftEndpoint_eq_of_quadratic`,
  `exists_directionalHessian_leftEndpoint_sub_bound`.

## Formalization Notes

* Statement discrepancy on `\label{vExt}` (`section_Introduction.tex:10`): the printed equation
  $v_{\mathrm{eff}}(\mathbf{r}) = \delta E_{\mathrm{int}} / \delta\rho +
  v_{\mathrm{eff}}(\mathbf{r})$ repeats $v_{\mathrm{eff}}(\mathbf{r})$ on the right-hand side
  instead of $v_{\mathrm{ext}}(\mathbf{r})$. Refuted for $v_{\mathrm{ext}}(\mathbf{r}) \neq 0$
  in `not_ksPotential_self_add_of_vext_ne_zero` and repaired via `ksEffectivePotential`.
* Statement discrepancy on `\label{gradr3}` (`section_AppendixA.tex:96, 120-132`): equation
  `\label{gradr3}` writes exact equality (`=`) rather than second-order approximation (`\approx`)
  between the unit-relative directional Hessian at $\mathbf{r} = \mathbf{R} + \mathbf{s}/2$ and
  at $\mathbf{R}$. Refuted on smooth cubic and quadratic potentials on $\mathbb{R}^1$ in
  `not_forall_directionalHessian_leftEndpoint_eq` and `not_forall_gradient_leftEndpoint_center_eq`,
  proved exact for quadratic potentials in `directionalHessian_leftEndpoint_eq_of_quadratic`, and
  bounded at $O(\|\mathbf{s}\|)$ for $C^3$ potentials in
  `exists_directionalHessian_leftEndpoint_sub_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_02206

open Asymptotics ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 4. Second-Order Potential Taylor Expansion and Appendix A Approximations -/

section PotentialTaylor

/-- Second-order Taylor approximation
$V(\mathbf{R}) + \frac{1}{2}\langle \nabla V(\mathbf{R}), \mathbf{s} \rangle +
\frac{1}{8} D^2 V(\mathbf{R})(\mathbf{s}, \mathbf{s})$ of $V(\mathbf{R} + \frac{1}{2}\mathbf{s})$
about the center of mass $\mathbf{R}$. -/
def potentialQuadApprox {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) : ℝ :=
  V R + (1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s

/-- Function-level unfolding of `potentialQuadApprox`. -/
theorem potentialQuadApprox_def {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    potentialQuadApprox V =
      fun R s ↦ V R + (1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s := by
  rfl

@[simp, grind =]
theorem potentialQuadApprox_apply {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (R s : EuclideanSpace ℝ (Fin d)) :
    potentialQuadApprox V R s =
      V R + (1 / 2 : ℝ) * ⟪∇ V R, s⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s := by
  rfl

private lemma hasFDerivAt_bilin_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (x : E) :
    HasFDerivAt (fun y ↦ B y y) (B x + B.flip x) x := by
  refine (B.hasFDerivAt.clm_apply (hasFDerivAt_id x)).congr_fderiv ?_
  ext v; simp

private lemma isBigO_pow_succ_nhds_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {g' : E → E →L[ℝ] F} {n : ℕ}
    (hg_diff : ∀ᶠ x in 𝓝 (0 : E), HasFDerivAt g (g' x) x)
    (hg' : g' =O[𝓝 (0 : E)] fun x ↦ ‖x‖ ^ n) :
    (fun x ↦ g x - g 0) =O[𝓝 (0 : E)] fun x ↦ ‖x‖ ^ (n + 1) := by
  obtain ⟨C, hC, hbw⟩ := hg'.exists_nonneg
  have hbound := hbw.bound
  rw [Metric.eventually_nhds_iff_ball] at hg_diff hbound
  obtain ⟨r₁, hr₁, hdiff_ball⟩ := hg_diff
  obtain ⟨r₂, hr₂, hbound_ball⟩ := hbound
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  rw [isBigO_iff]
  refine ⟨C, Metric.eventually_nhds_iff_ball.mpr ⟨r, hr, fun x hx ↦ ?_⟩⟩
  have hseg_sub : segment ℝ (0 : E) x ⊆ Metric.ball 0 r :=
    (convex_ball (0 : E) r).segment_subset (Metric.mem_ball_self hr) hx
  have hnorm_seg : ∀ y ∈ segment ℝ (0 : E) x, ‖g' y‖ ≤ C * ‖x‖ ^ n := fun y hy ↦ by
    have hy_ball : y ∈ Metric.ball (0 : E) r := hseg_sub hy
    have hy_le : ‖y‖ ≤ ‖x‖ := by simpa using norm_sub_le_of_mem_segment hy
    have hCy : ‖g' y‖ ≤ C * ‖y‖ ^ n := by
      simpa [Real.norm_eq_abs] using
        hbound_ball y (Metric.ball_subset_ball (min_le_right _ _) hy_ball)
    exact hCy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy_le n) hC)
  have hmvt := (convex_segment (0 : E) x).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g) (f' := g')
    (fun y hy ↦
      (hdiff_ball y (Metric.ball_subset_ball (min_le_left _ _) (hseg_sub hy))).hasFDerivWithinAt)
    hnorm_seg (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  simpa [Real.norm_eq_abs, pow_succ, mul_assoc] using hmvt

private lemma tendsto_leftEndpoint_zero {d : ℕ} (R : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun s ↦ leftEndpoint R s) (𝓝 0) (𝓝 R) := by
  have hcont : Continuous (fun s ↦ leftEndpoint R s) := by
    simp_rw [leftEndpoint_def]
    exact continuous_const.add (continuous_id.const_smul (1 / 2 : ℝ))
  simpa using hcont.tendsto 0

private lemma hasFDerivAt_leftEndpoint_sub_potentialQuadApprox_eventually {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V R) :
    ∀ᶠ s in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (fun s' ↦ V (leftEndpoint R s') - potentialQuadApprox V R s')
        ((1 / 2 : ℝ) • (fderiv ℝ V (leftEndpoint R s) - fderiv ℝ V R -
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ V) R s)) s := by
  let E := EuclideanSpace ℝ (Fin d)
  let H₀ : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ V) R
  have hsymm : ∀ u v, H₀ u v = H₀ v u := hV.isSymmSndFDerivAt (by simp)
  have hV_ev : ∀ᶠ y in 𝓝 R, DifferentiableAt ℝ V y :=
    (hV.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  filter_upwards [(tendsto_leftEndpoint_zero R).eventually hV_ev] with s hs
  have h1 : HasFDerivAt (fun s' ↦ V (leftEndpoint R s'))
      ((1 / 2 : ℝ) • fderiv ℝ V (leftEndpoint R s)) s := by
    refine (hs.hasFDerivAt.comp s (hasFDerivAt_leftEndpoint_rel R s)).congr_fderiv ?_
    ext v; simp
  have h2 : HasFDerivAt (fun s' ↦ (1 / 2 : ℝ) * ⟪∇ V R, s'⟫_ℝ)
      ((1 / 2 : ℝ) • fderiv ℝ V R) s := by
    have hlin : (fun s' : E ↦ (1 / 2 : ℝ) * ⟪∇ V R, s'⟫_ℝ) =
        ((1 / 2 : ℝ) • fderiv ℝ V R : E →L[ℝ] ℝ) := by
      funext s'; simp [inner_gradient_left]
    rw [hlin]; exact ((1 / 2 : ℝ) • fderiv ℝ V R : E →L[ℝ] ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun s' ↦ (1 / 8 : ℝ) * directionalHessian V R s')
      ((1 / 4 : ℝ) • H₀ s) s := by
    have hquad : (fun s' : E ↦ (1 / 8 : ℝ) * directionalHessian V R s') =
        fun s' ↦ (1 / 8 : ℝ) * H₀ s' s' := by
      funext s'
      simp [H₀, directionalHessian_apply, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
        iteratedFDeriv_two_apply]
    rw [hquad]
    refine ((hasFDerivAt_bilin_diag H₀ s).const_mul (1 / 8 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, flip_apply, smul_eq_mul, hsymm v s]
    ring
  have hquadApprox : HasFDerivAt (fun s' ↦ potentialQuadApprox V R s')
      ((1 / 2 : ℝ) • fderiv ℝ V R + (1 / 4 : ℝ) • H₀ s) s := by
    have hsum : (fun s' ↦ potentialQuadApprox V R s') =
        fun s' ↦ V R + ((1 / 2 : ℝ) * ⟪∇ V R, s'⟫_ℝ + (1 / 8 : ℝ) * directionalHessian V R s') := by
      funext s'; simp [potentialQuadApprox_apply, add_assoc]
    rw [hsum]
    exact (h2.add h3).const_add (V R)
  refine (h1.sub hquadApprox).congr_fderiv ?_
  ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring

/-- Peano second-order Taylor theorem: for a potential $V$ of class $C^2$ at
$\mathbf{R}$, $V(\mathbf{R} + \frac{1}{2}\mathbf{s}) - \mathrm{potentialQuadApprox}\ V\ \mathbf{R}\
\mathbf{s} = o(\|\mathbf{s}\|^2)$ as $\mathbf{s} \to 0$. -/
theorem isLittleO_leftEndpoint_sub_potentialQuadApprox {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V R) :
    (fun s ↦ V (leftEndpoint R s) - potentialQuadApprox V R s) =o[𝓝 0] (fun s ↦ ‖s‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ := fun s ↦ V (leftEndpoint R s) - potentialQuadApprox V R s
  let g' : E → E →L[ℝ] ℝ := fun s ↦ (1 / 2 : ℝ) • (fderiv ℝ V (leftEndpoint R s) - fderiv ℝ V R -
    (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ V) R s)
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hasFDerivAt_leftEndpoint_sub_potentialQuadApprox_eventually hV)
  have hDV : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) R) R :=
    ((hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have ho_h : (fun h : E ↦ fderiv ℝ V (R + h) - fderiv ℝ V R - fderiv ℝ (fderiv ℝ V) R h) =o[𝓝 0]
      fun h ↦ h :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp hDV
  have h_tendsto : Tendsto (fun s : E ↦ (1 / 2 : ℝ) • s) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun s : E ↦ (1 / 2 : ℝ) • s) := continuous_id.const_smul (1 / 2 : ℝ)
    simpa using hc.tendsto 0
  have ho_s : (fun s : E ↦ fderiv ℝ V (leftEndpoint R s) - fderiv ℝ V R -
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ V) R s) =o[𝓝 0] fun s ↦ (1 / 2 : ℝ) • s := by
    refine (ho_h.comp_tendsto h_tendsto).congr' (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp [Function.comp_apply, leftEndpoint_def]
  have hg'_o : g' =o[𝓝 0] fun s : E ↦ ‖s‖ ^ 1 := by
    have h1 : g' =o[𝓝 0] fun s : E ↦ s :=
      (ho_s.const_smul_left (1 / 2 : ℝ)).trans_isBigO
        ((isBigO_refl (fun s : E ↦ s) (𝓝 0)).const_smul_left (1 / 2 : ℝ))
    simpa [pow_one] using h1.norm_right
  have hnhds : 𝓝[Metric.ball (0 : E) δ] 0 = 𝓝 0 :=
    nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hδ)
  have hwithin := (convex_ball (0 : E) δ).isLittleO_pow_succ (Metric.mem_ball_self hδ)
    (f := g) (f' := g') (n := 1)
    (fun s hs ↦ (hball s hs).hasFDerivWithinAt)
    (by rw [hnhds]; simpa using hg'_o)
  rw [hnhds] at hwithin
  simpa [g, hg0] using hwithin

/-- Quantitative third-order Taylor remainder: for a potential $V$ of class
$C^3$ at $\mathbf{R}$, $V(\mathbf{R} + \frac{1}{2}\mathbf{s}) -
\mathrm{potentialQuadApprox}\ V\ \mathbf{R}\ \mathbf{s} = O(\|\mathbf{s}\|^3)$ as
$\mathbf{s} \to 0$. -/
theorem isBigO_leftEndpoint_sub_potentialQuadApprox {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 3 V R) :
    (fun s ↦ V (leftEndpoint R s) - potentialQuadApprox V R s) =O[𝓝 0] (fun s ↦ ‖s‖ ^ 3) := by
  have hV2 : ContDiffAt ℝ 2 V R := hV.of_le (by norm_num)
  let g₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun s ↦ fderiv ℝ V (leftEndpoint R s) - fderiv ℝ V R - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ V) R s
  let g₁' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • fun s ↦ fderiv ℝ (fderiv ℝ V) (leftEndpoint R s) - fderiv ℝ (fderiv ℝ V) R
  have hDV_ev : ∀ᶠ y in 𝓝 R, DifferentiableAt ℝ (fderiv ℝ V) y :=
    ((hV.fderiv_right (m := 2) (by norm_num)).eventually (by simp)).mono
      fun _ hy ↦ hy.differentiableAt two_ne_zero
  have hg₁_diff : ∀ᶠ s in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), HasFDerivAt g₁ (g₁' s) s := by
    filter_upwards [(tendsto_leftEndpoint_zero R).eventually hDV_ev] with s hs
    have ha : HasFDerivAt (fun s' ↦ fderiv ℝ V (leftEndpoint R s'))
        ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ V) (leftEndpoint R s)) s := by
      refine (hs.hasFDerivAt.comp s (hasFDerivAt_leftEndpoint_rel R s)).congr_fderiv ?_
      ext u v; simp
    have hb : HasFDerivAt (fun s' ↦ (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ V) R s')
        ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ V) R) s :=
      ((1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ V) R).hasFDerivAt
    refine ((ha.sub_const (fderiv ℝ V R)).sub hb).congr_fderiv ?_
    ext u v; simp only [g₁', Pi.smul_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  have hD2V_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ V)) R :=
    ((hV.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hg₁'_bigO : g₁' =O[𝓝 0] fun s ↦ ‖s‖ ^ 1 := by
    have hcomp : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fderiv ℝ V) (leftEndpoint R s)) 0 := by
      have h0 : leftEndpoint R 0 = R := leftEndpoint_zero_right R
      exact (h0 ▸ hD2V_diff).comp 0 (hasFDerivAt_leftEndpoint_rel R 0).differentiableAt
    have hsub := hcomp.hasFDerivAt.isBigO_sub
    simp only [leftEndpoint_zero_right, sub_zero] at hsub
    simpa only [pow_one] using (hsub.const_smul_left (1 / 2 : ℝ)).norm_right
  have hg₁_bigO : g₁ =O[𝓝 0] fun s ↦ ‖s‖ ^ 2 := by
    have hg₁0 : g₁ 0 = 0 := by simp [g₁]
    simpa [hg₁0] using isBigO_pow_succ_nhds_zero hg₁_diff hg₁'_bigO
  have hg_bigO := isBigO_pow_succ_nhds_zero
    (hasFDerivAt_leftEndpoint_sub_potentialQuadApprox_eventually hV2)
    (hg₁_bigO.const_smul_left (1 / 2 : ℝ))
  simpa using hg_bigO

private lemma hasFDerivAt_quadratic {d : ℕ} (c : ℝ) (b : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ c + ⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y)
      (toDual ℝ (EuclideanSpace ℝ (Fin d)) b + (1 / 2 : ℝ) • (B x + B.flip x)) x := by
  have hlin : HasFDerivAt (fun y ↦ ⟪b, y⟫_ℝ) (toDual ℝ (EuclideanSpace ℝ (Fin d)) b) x :=
    (toDual ℝ (EuclideanSpace ℝ (Fin d)) b).hasFDerivAt
  have hquad : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * B y y)
      ((1 / 2 : ℝ) • (B x + B.flip x)) x :=
    (hasFDerivAt_bilin_diag B x).const_mul (1 / 2 : ℝ)
  have heq : (fun y ↦ c + ⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y) =
      fun y ↦ c + (⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y) := by funext y; ring
  rw [heq]
  exact (hlin.add hquad).const_add c

private lemma fderiv_fderiv_quadratic {d : ℕ} (c : ℝ) (b : EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ fun y ↦ c + ⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y) x =
      (1 / 2 : ℝ) • (B + B.flip) := by
  have h1 : fderiv ℝ (fun y ↦ c + ⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y) =
      fun y ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) b + ((1 / 2 : ℝ) • (B + B.flip)) y := by
    funext y; rw [(hasFDerivAt_quadratic c b B y).fderiv]; rfl
  rw [h1]
  exact (((1 / 2 : ℝ) • (B + B.flip)).hasFDerivAt.const_add
    (toDual ℝ (EuclideanSpace ℝ (Fin d)) b)).fderiv

/-- For any quadratic potential $V(\mathbf{x}) = c + \langle \mathbf{b}, \mathbf{x} \rangle +
\frac{1}{2} B(\mathbf{x}, \mathbf{x})$, the second-order Taylor approximation
`potentialQuadApprox V R s` equals $V(\mathbf{R} + \frac{1}{2}\mathbf{s})$ identically for all
$\mathbf{R}$ and $\mathbf{s}$. -/
theorem leftEndpoint_eq_potentialQuadApprox_of_quadratic {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {b : EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hV : ∀ x, V x = c + ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * B x x)
    (R s : EuclideanSpace ℝ (Fin d)) :
    V (leftEndpoint R s) = potentialQuadApprox V R s := by
  have hfun : V = fun y ↦ c + ⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y := funext hV
  subst hfun
  rw [potentialQuadApprox_apply, inner_gradient_left, (hasFDerivAt_quadratic c b B R).fderiv,
    directionalHessian_apply, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    iteratedFDeriv_two_apply, fderiv_fderiv_quadratic c b B R, leftEndpoint_def]
  simp only [add_apply, smul_apply, flip_apply, toDual_apply_apply, inner_add_right,
    real_inner_smul_right, map_add, map_smul, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- First-order gradient Taylor expansion: for $V$ of class $C^2$ at
$\mathbf{R}$, $\nabla V(\mathbf{R} + \frac{1}{2}\mathbf{s}) -
(\nabla V(\mathbf{R}) + \frac{1}{2}\nabla_{\mathbf{R}}\langle \nabla V(\mathbf{R}),
\mathbf{s}\rangle) = o(\|\mathbf{s}\|)$ as $\mathbf{s} \to 0$. -/
theorem isLittleO_gradient_leftEndpoint_sub {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V R) :
    (fun s ↦ ∇ V (leftEndpoint R s) -
        (∇ V R + (1 / 2 : ℝ) • ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R)) =o[𝓝 0]
      fun s ↦ ‖s‖ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hgrad_diff : DifferentiableAt ℝ (∇ V) R :=
    (hV.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ V R := hV.isSymmSndFDerivAt (by simp)
  have hdir_eq : ∀ s : E, ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R = fderiv ℝ (∇ V) R s := fun s ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, fderiv_inner_apply ℝ hgrad_diff (differentiableAt_const s),
      fderiv_const_apply, zero_apply, inner_zero_right, zero_add,
      inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo hV,
      inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo hV,
      bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
      iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact hsymm.eq w s
  simp_rw [hdir_eq]
  have ho_h := hasFDerivAt_iff_isLittleO_nhds_zero.mp hgrad_diff.hasFDerivAt
  have h_tendsto : Tendsto (fun s : E ↦ (1 / 2 : ℝ) • s) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun s : E ↦ (1 / 2 : ℝ) • s) := continuous_id.const_smul (1 / 2 : ℝ)
    simpa using hc.tendsto 0
  have ho_s : (fun s : E ↦ ∇ V (leftEndpoint R s) -
      (∇ V R + (1 / 2 : ℝ) • fderiv ℝ (∇ V) R s)) =o[𝓝 0] fun s : E ↦ (1 / 2 : ℝ) • s := by
    refine (ho_h.comp_tendsto h_tendsto).congr' (Eventually.of_forall fun s ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    simp [Function.comp_apply, leftEndpoint_def, sub_add_eq_sub_sub]
  exact (ho_s.trans_isBigO
    ((isBigO_refl (fun s : E ↦ s) (𝓝 0)).const_smul_left (1 / 2 : ℝ))).norm_right

/-- First-order Lipschitz gradient shift bound: for $V$ of class $C^2$ at $\mathbf{R}$,
$\nabla V(\mathbf{R} + \frac{1}{2}\mathbf{s}) - \nabla V(\mathbf{R}) = O(\|\mathbf{s}\|)$ as
$\mathbf{s} \to 0$. -/
theorem isBigO_gradient_leftEndpoint_sub_self {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V R) :
    (fun s ↦ ∇ V (leftEndpoint R s) - ∇ V R) =O[𝓝 0] (fun s ↦ ‖s‖) := by
  have hgrad_diff : DifferentiableAt ℝ (∇ V) R :=
    (hV.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : DifferentiableAt ℝ (fun s ↦ ∇ V (leftEndpoint R s)) 0 := by
    have h0 : leftEndpoint R 0 = R := leftEndpoint_zero_right R
    exact (h0 ▸ hgrad_diff).comp 0 (hasFDerivAt_leftEndpoint_rel R 0).differentiableAt
  simpa [leftEndpoint_zero_right, sub_zero] using hcomp.hasFDerivAt.isBigO_sub.norm_right

/-- Second-order gradient Taylor remainder: for $V$ of class $C^3$ at $\mathbf{R}$,
$\nabla V(\mathbf{R} + \frac{1}{2}\mathbf{s}) -
(\nabla V(\mathbf{R}) + \frac{1}{2}\nabla_{\mathbf{R}}\langle \nabla V(\mathbf{R}),
\mathbf{s}\rangle) = O(\|\mathbf{s}\|^2)$ as $\mathbf{s} \to 0$. -/
theorem isBigO_gradient_leftEndpoint_sub {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 3 V R) :
    (fun s ↦ ∇ V (leftEndpoint R s) -
        (∇ V R + (1 / 2 : ℝ) • ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R)) =O[𝓝 0]
      fun s ↦ ‖s‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hV2 : ContDiffAt ℝ 2 V R := hV.of_le (by norm_num)
  have hgrad_cd : ContDiffAt ℝ 2 (∇ V) R := hV.gradient_right (m := 2) (by norm_num)
  have hgrad_diff : DifferentiableAt ℝ (∇ V) R := hgrad_cd.differentiableAt two_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ V R := hV2.isSymmSndFDerivAt (by simp)
  have hdir_eq : ∀ s : E, ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R = fderiv ℝ (∇ V) R s := fun s ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, fderiv_inner_apply ℝ hgrad_diff (differentiableAt_const s),
      fderiv_const_apply, zero_apply, inner_zero_right, zero_add,
      inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo hV2,
      inner_fderiv_gradient_eq_bilinearIteratedFDerivTwo hV2,
      bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
      iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    exact hsymm.eq w s
  simp_rw [hdir_eq]
  have hgrad_ev : ∀ᶠ y in 𝓝 R, DifferentiableAt ℝ (∇ V) y :=
    (hgrad_cd.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero
  let g' : E → E →L[ℝ] E :=
    (1 / 2 : ℝ) • fun s ↦ fderiv ℝ (∇ V) (leftEndpoint R s) - fderiv ℝ (∇ V) R
  have hdiff_ev : ∀ᶠ s in 𝓝 (0 : E),
      HasFDerivAt (fun s' ↦ ∇ V (leftEndpoint R s') -
          (∇ V R + (1 / 2 : ℝ) • fderiv ℝ (∇ V) R s')) (g' s) s := by
    filter_upwards [(tendsto_leftEndpoint_zero R).eventually hgrad_ev] with s hs
    have ha : HasFDerivAt (fun s' ↦ ∇ V (leftEndpoint R s'))
        ((1 / 2 : ℝ) • fderiv ℝ (∇ V) (leftEndpoint R s)) s := by
      refine (hs.hasFDerivAt.comp s (hasFDerivAt_leftEndpoint_rel R s)).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp; rfl
    have hb : HasFDerivAt (fun s' ↦ (1 / 2 : ℝ) • fderiv ℝ (∇ V) R s')
        ((1 / 2 : ℝ) • fderiv ℝ (∇ V) R) s := ((1 / 2 : ℝ) • fderiv ℝ (∇ V) R).hasFDerivAt
    refine (ha.sub (hb.const_add (∇ V R))).congr_fderiv ?_
    ext v; simp only [g', Pi.smul_apply, sub_apply, smul_apply, smul_sub]
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ (∇ V)) R :=
    (hgrad_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hfderiv_bigO : g' =O[𝓝 0] fun s ↦ ‖s‖ ^ 1 := by
    have hcomp : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (∇ V) (leftEndpoint R s)) 0 := by
      have h0 : leftEndpoint R 0 = R := leftEndpoint_zero_right R
      exact (h0 ▸ hfderiv_diff).comp 0 (hasFDerivAt_leftEndpoint_rel R 0).differentiableAt
    have hsub := hcomp.hasFDerivAt.isBigO_sub
    simp only [leftEndpoint_zero_right, sub_zero] at hsub
    simpa only [pow_one] using (hsub.const_smul_left (1 / 2 : ℝ)).norm_right
  simpa using isBigO_pow_succ_nhds_zero hdiff_ev hfderiv_bigO

/-- Exactness of the gradient shift identity for every quadratic potential
$V(\mathbf{x}) = c + \langle \mathbf{b}, \mathbf{x} \rangle +
\frac{1}{2} B(\mathbf{x}, \mathbf{x})$. -/
theorem gradient_leftEndpoint_eq_of_quadratic {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {b : EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hV : ∀ x, V x = c + ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * B x x)
    (R s : EuclideanSpace ℝ (Fin d)) :
    ∇ V (leftEndpoint R s) = ∇ V R + (1 / 2 : ℝ) • ∇ (fun R' ↦ ⟪∇ V R', s⟫_ℝ) R := by
  have hfun : V = fun y ↦ c + ⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y := funext hV
  subst hfun
  have hinner_eq : (fun R' ↦ ⟪∇ (fun y ↦ c + ⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y) R', s⟫_ℝ) =
      fun R' ↦ ⟪b, s⟫_ℝ + (1 / 2 : ℝ) * (B R' s + B s R') := by
    funext R'
    rw [inner_gradient_left, (hasFDerivAt_quadratic c b B R').fderiv]
    simp; ring
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left, (hasFDerivAt_quadratic c b B (leftEndpoint R s)).fderiv,
    inner_add_left, inner_gradient_left, (hasFDerivAt_quadratic c b B R).fderiv,
    real_inner_smul_left, inner_gradient_left, hinner_eq]
  have hd : HasFDerivAt (fun R' ↦ ⟪b, s⟫_ℝ + (1 / 2 : ℝ) * (B R' s + B s R'))
      ((1 / 2 : ℝ) • (B.flip s + B s)) R :=
    ((((B.flip s).hasFDerivAt).add ((B s).hasFDerivAt)).const_mul (1 / 2 : ℝ)).const_add ⟪b, s⟫_ℝ
  rw [hd.fderiv, leftEndpoint_def]
  simp only [add_apply, smul_apply, flip_apply, toDual_apply_apply, map_add, map_smul, smul_eq_mul]
  ring

/-- For any quadratic potential $V(\mathbf{x}) = c + \langle \mathbf{b}, \mathbf{x} \rangle +
\frac{1}{2} B(\mathbf{x}, \mathbf{x})$, the Laplacian is constant, so
$\Delta V(\mathbf{R} + \frac{1}{2}\mathbf{s}) = \Delta V(\mathbf{R})$ holds identically. -/
theorem laplacian_leftEndpoint_eq_of_quadratic {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {b : EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hV : ∀ x, V x = c + ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * B x x)
    (R s : EuclideanSpace ℝ (Fin d)) :
    Δ V (leftEndpoint R s) = Δ V R := by
  have hfun : V = fun y ↦ c + ⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y := funext hV
  subst hfun
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
    fderiv_fderiv_quadratic c b B (leftEndpoint R s), fderiv_fderiv_quadratic c b B R]

/-- Continuity of the shifted Laplacian: for $V$ of class $C^2$ at $\mathbf{R}$,
$\Delta V(\mathbf{R} + \frac{1}{2}\mathbf{s}) \to \Delta V(\mathbf{R})$ as $\mathbf{s} \to 0$. -/
theorem tendsto_laplacian_leftEndpoint {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V R) :
    Tendsto (fun s ↦ Δ V (leftEndpoint R s)) (𝓝 0) (𝓝 (Δ V R)) := by
  have hD2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ V)) R :=
    ((hV.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuousAt
  have hΔ_cont : ContinuousAt (Δ V) R := by
    have heq : Δ V = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ V) :=
      funext (TauCeti.laplacian_eq_traceL V)
    rw [heq]; exact TauCeti.traceL.continuous.continuousAt.comp hD2_cont
  exact hΔ_cont.tendsto.comp (tendsto_leftEndpoint_zero R)

/-- First-order Lipschitz error bound for the shifted Laplacian: when $V$ is of class $C^3$ at
$\mathbf{R}$, $\Delta V(\mathbf{R} + \frac{1}{2}\mathbf{s}) - \Delta V(\mathbf{R}) =
O(\|\mathbf{s}\|)$ as $\mathbf{s} \to 0$. -/
theorem isBigO_laplacian_leftEndpoint_sub {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 3 V R) :
    (fun s ↦ Δ V (leftEndpoint R s) - Δ V R) =O[𝓝 0] (fun s ↦ ‖s‖) := by
  have hD2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ V)) R :=
    ((hV.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hΔ_diff : DifferentiableAt ℝ (Δ V) R := by
    have heq : Δ V = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ V) :=
      funext (TauCeti.laplacian_eq_traceL V)
    rw [heq]; exact TauCeti.traceL.differentiableAt.comp R hD2_diff
  have hcomp : DifferentiableAt ℝ (fun s ↦ Δ V (leftEndpoint R s)) 0 := by
    have h0 : leftEndpoint R 0 = R := leftEndpoint_zero_right R
    exact (h0 ▸ hΔ_diff).comp 0 (hasFDerivAt_leftEndpoint_rel R 0).differentiableAt
  simpa [leftEndpoint_zero_right, sub_zero] using hcomp.hasFDerivAt.isBigO_sub.norm_right

/-- For $V$ of class $C^2$ at $\mathbf{R}$, shifting the evaluation point of $\|\nabla V\|^2$ from
$\mathbf{R}$ to $\mathbf{R} + \frac{1}{2}\mathbf{s}$ incurs an $O(\|\mathbf{s}\|)$ error as
$\mathbf{s} \to 0$. -/
theorem isBigO_norm_sq_gradient_leftEndpoint_sub {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V R) :
    (fun s ↦ ‖∇ V (leftEndpoint R s)‖ ^ 2 - ‖∇ V R‖ ^ 2) =O[𝓝 0] (fun s ↦ ‖s‖) := by
  have hgrad_diff : DifferentiableAt ℝ (∇ V) R :=
    (hV.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsq_diff : DifferentiableAt ℝ (fun x ↦ ‖∇ V x‖ ^ 2) R := hgrad_diff.norm_sq ℝ
  have hcomp : DifferentiableAt ℝ (fun s ↦ ‖∇ V (leftEndpoint R s)‖ ^ 2) 0 := by
    have h0 : leftEndpoint R 0 = R := leftEndpoint_zero_right R
    exact (h0 ▸ hsq_diff).comp 0 (hasFDerivAt_leftEndpoint_rel R 0).differentiableAt
  simpa [leftEndpoint_zero_right, sub_zero] using hcomp.hasFDerivAt.isBigO_sub.norm_right

/-- **Refutation of exact shift invariance of the unit-relative directional Hessian**: it is false
that
every smooth potential $V : \mathbb{R}^1 \to \mathbb{R}$ satisfies exact equality of the
unit-relative directional Hessian at `leftEndpoint R s` and at `R` for all $\mathbf{s} \neq 0$,
refuted by $V(x) = x_0^3$ at $R = 0$, $s = 2 e_0$. -/
theorem not_forall_directionalHessian_leftEndpoint_eq :
    ¬ ∀ (V : EuclideanSpace ℝ (Fin 1) → ℝ), ContDiff ℝ ∞ V →
      ∀ R s : EuclideanSpace ℝ (Fin 1), s ≠ 0 →
        directionalHessian V (leftEndpoint R s) (‖s‖⁻¹ • s) =
          directionalHessian V R (‖s‖⁻¹ • s) := by
  intro hall
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (p x) ^ 3
  let s : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  have hV_smooth : ContDiff ℝ ∞ V := p.contDiff.pow 3
  have hs_ne : s ≠ 0 := by
    intro hs0; have h0 : s 0 = 0 := by rw [hs0]; simp
    norm_num [s] at h0
  have h1 : fderiv ℝ V = fun x ↦ ((3 : ℝ) * (p x) ^ 2) • p := by
    funext x
    refine (p.hasFDerivAt.pow 3).fderiv.trans ?_
    ext v; simp [smul_eq_mul, mul_comm]
  have h2 : ∀ x : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fderiv ℝ V) x = (((6 : ℝ) * p x) • p).smulRight p := fun x ↦ by
    rw [h1]
    have hcoef : HasFDerivAt (fun y ↦ (3 : ℝ) * (p y) ^ 2) (((6 : ℝ) * p x) • p) x := by
      refine ((p.hasFDerivAt.pow 2).const_mul 3).congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    exact (hcoef.smul_const p).fderiv
  have heq := hall V hV_smooth 0 s hs_ne
  rw [directionalHessian_apply, directionalHessian_apply,
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, h2, h2] at heq
  have hp0 : p 0 = 0 := map_zero p
  have hpL : p (leftEndpoint 0 s) = 1 := by
    change (leftEndpoint (0 : EuclideanSpace ℝ (Fin 1)) s) 0 = 1; simp [s]
  have hps_ne : p (‖s‖⁻¹ • s) ≠ 0 := by
    rw [map_smul, smul_eq_mul]
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    have hps : p s = 2 := by change s 0 = 2; simp [s]
    rw [hps]; positivity
  simp only [smulRight_apply, smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, hp0, hpL, mul_zero, zero_mul, mul_one] at heq
  exact mul_ne_zero (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hps_ne) hps_ne heq

/-- **Refutation of center-of-mass gradient shift invariance**: it is false that
every smooth potential $V : \mathbb{R}^1 \to \mathbb{R}$ satisfies
$\nabla_{\mathbf{R}'} V(\mathbf{R}' + \frac{1}{2}\mathbf{s})\big|_{\mathbf{R}'=\mathbf{R}} =
\nabla V(\mathbf{R})$ for all $\mathbf{s} \neq 0$. -/
theorem not_forall_gradient_leftEndpoint_center_eq :
    ¬ ∀ (V : EuclideanSpace ℝ (Fin 1) → ℝ), ContDiff ℝ ∞ V →
      ∀ R s : EuclideanSpace ℝ (Fin 1), s ≠ 0 →
        ∇ (fun R' ↦ V (leftEndpoint R' s)) R = ∇ V R := by
  intro hall
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (p x) ^ 2
  let s : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hV_smooth : ContDiff ℝ ∞ V := p.contDiff.pow 2
  have hs_ne : s ≠ 0 := by
    intro hs0; have h0 : s 0 = 0 := by rw [hs0]; simp
    norm_num [s] at h0
  have heq := congrArg (fun w ↦ ⟪w, e⟫_ℝ) (hall V hV_smooth 0 s hs_ne)
  rw [gradient_leftEndpoint_center (hV_smooth.contDiffAt.differentiableAt (by simp)),
    inner_gradient_left, inner_gradient_left, (p.hasFDerivAt.pow 2).fderiv,
    (p.hasFDerivAt.pow 2).fderiv] at heq
  have hp0 : p 0 = 0 := map_zero p
  have hpL : p (leftEndpoint 0 s) = 1 := by
    change (leftEndpoint (0 : EuclideanSpace ℝ (Fin 1)) s) 0 = 1; simp [s]
  have hpe : p e = 1 := by change e 0 = 1; simp [e]
  simp [hp0, hpL, hpe] at heq

/-- **Quadratic-exact directional Hessian**: for every quadratic potential
$V(\mathbf{x}) = c + \langle \mathbf{b}, \mathbf{x} \rangle +
\frac{1}{2} B(\mathbf{x}, \mathbf{x})$,
`directionalHessian V (leftEndpoint R s) u = directionalHessian V R u` holds identically for all
$\mathbf{R}$, $\mathbf{s}$, and $\mathbf{u}$. -/
theorem directionalHessian_leftEndpoint_eq_of_quadratic {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} {b : EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hV : ∀ x, V x = c + ⟪b, x⟫_ℝ + (1 / 2 : ℝ) * B x x)
    (R s u : EuclideanSpace ℝ (Fin d)) :
    directionalHessian V (leftEndpoint R s) u = directionalHessian V R u := by
  have hfun : V = fun y ↦ c + ⟪b, y⟫_ℝ + (1 / 2 : ℝ) * B y y := funext hV
  subst hfun
  rw [directionalHessian_apply, directionalHessian_apply,
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
    fderiv_fderiv_quadratic c b B (leftEndpoint R s), fderiv_fderiv_quadratic c b B R]

/-- **Quantitative $C^3$ directional-Hessian shift bound**: for any potential $V$ of
class $C^3$ at $\mathbf{R}$, the shift error
`directionalHessian V (leftEndpoint R s) u - directionalHessian V R u` is bounded by
$C \|\mathbf{s}\|$ uniformly over all directions $\|\mathbf{u}\| \le 1$ near $\mathbf{s} = 0$. -/
theorem exists_directionalHessian_leftEndpoint_sub_bound {d : ℕ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {R : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 3 V R) :
    ∃ C ≥ 0, ∀ᶠ s in 𝓝 0, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      |directionalHessian V (leftEndpoint R s) u - directionalHessian V R u| ≤ C * ‖s‖ := by
  have hD2_diff : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ V)) R :=
    ((hV.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  have hcomp : DifferentiableAt ℝ (fun s ↦ fderiv ℝ (fderiv ℝ V) (leftEndpoint R s)) 0 := by
    have h0 : leftEndpoint R 0 = R := leftEndpoint_zero_right R
    exact (h0 ▸ hD2_diff).comp 0 (hasFDerivAt_leftEndpoint_rel R 0).differentiableAt
  have hbigO :=
    ((hcomp.hasFDerivAt.isBigO_sub).congr'
      (Eventually.of_forall fun s ↦ by rw [leftEndpoint_zero_right])
      (Eventually.of_forall fun s ↦ sub_zero s)).norm_right
  obtain ⟨C, hC, hbw⟩ := hbigO.exists_nonneg
  refine ⟨C, hC, hbw.bound.mono fun s hs u hu ↦ ?_⟩
  simp only [Real.norm_eq_abs, abs_norm] at hs
  rw [directionalHessian_apply, directionalHessian_apply,
    bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  let D := fderiv ℝ (fderiv ℝ V) (leftEndpoint R s) - fderiv ℝ (fderiv ℝ V) R
  have hsub : fderiv ℝ (fderiv ℝ V) (leftEndpoint R s) u u - fderiv ℝ (fderiv ℝ V) R u u = D u u :=
    rfl
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖D u u‖ ≤ ‖D‖ * ‖u‖ * ‖u‖ := D.le_opNorm₂ u u
    _ ≤ ‖D‖ * 1 * 1 := by gcongr
    _ = ‖D‖ := by ring
    _ ≤ C * ‖s‖ := hs

end PotentialTaylor

/-! ### 5. Local Fermi Wavenumber and Kohn--Sham Energy Functional -/

section FermiWavenumberAndDFT

/-- Squared local Fermi wavenumber $k_F(\mathbf{x})^2 = \frac{2m}{\hbar^2}(\mu - V(\mathbf{x}))$. -/
def fermiWavenumberSq {d : ℕ} (m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (2 * m / ħ ^ 2) * (μ - V x)

/-- Function-level unfolding of `fermiWavenumberSq`. -/
theorem fermiWavenumberSq_def {d : ℕ} (m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    fermiWavenumberSq m ħ μ V = fun x ↦ (2 * m / ħ ^ 2) * (μ - V x) := by rfl

@[simp, grind =] theorem fermiWavenumberSq_apply {d : ℕ} (m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fermiWavenumberSq m ħ μ V x = (2 * m / ħ ^ 2) * (μ - V x) := by rfl

/-- Local Fermi wavenumber $k_F(\mathbf{x}) = \sqrt{\frac{2m}{\hbar^2}(\mu - V(\mathbf{x}))}$. -/
def fermiWavenumber {d : ℕ} (m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.sqrt (fermiWavenumberSq m ħ μ V x)

/-- Function-level unfolding of `fermiWavenumber`. -/
theorem fermiWavenumber_def {d : ℕ} (m ħ μ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    fermiWavenumber m ħ μ V = fun x ↦ Real.sqrt (fermiWavenumberSq m ħ μ V x) := by rfl

@[simp, grind =] theorem fermiWavenumber_apply {d : ℕ} (m ħ μ : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fermiWavenumber m ħ μ V x = Real.sqrt (fermiWavenumberSq m ħ μ V x) := by rfl

/-- In the classically allowed region ($m \ge 0$, $V(\mathbf{x}) \le \mu$), squaring
`fermiWavenumber` recovers `fermiWavenumberSq`. -/
theorem sq_fermiWavenumber {d : ℕ} {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hm : 0 ≤ m) (hV : V x ≤ μ) :
    (fermiWavenumber m ħ μ V x) ^ 2 = fermiWavenumberSq m ħ μ V x := by
  rw [fermiWavenumber_apply, Real.sq_sqrt, fermiWavenumberSq_apply]
  exact mul_nonneg (div_nonneg (mul_nonneg zero_le_two hm) (sq_nonneg ħ)) (sub_nonneg.mpr hV)

/-- Strictly inside the classically allowed region ($m > 0$, $\hbar > 0$, $V(\mathbf{x}) < \mu$),
`fermiWavenumber` is strictly positive. -/
theorem fermiWavenumber_pos {d : ℕ} {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hħ : 0 < ħ) (hV : V x < μ) :
    0 < fermiWavenumber m ħ μ V x := by
  rw [fermiWavenumber_apply, fermiWavenumberSq_apply]
  have hsub : 0 < μ - V x := sub_pos.mpr hV
  exact Real.sqrt_pos.mpr (by positivity)

/-- Gradient of the squared local Fermi wavenumber:
$\nabla(k_F^2)(\mathbf{x}) = -\frac{2m}{\hbar^2} \nabla V(\mathbf{x})$. -/
theorem gradient_fermiWavenumberSq {d : ℕ} {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : DifferentiableAt ℝ V x) :
    ∇ (fermiWavenumberSq m ħ μ V) x = -(2 * m / ħ ^ 2) • ∇ V x := by
  have hfun : fermiWavenumberSq m ħ μ V = (2 * m / ħ ^ 2) • ((fun _ ↦ μ) - V) := by
    funext y; simp [fermiWavenumberSq_apply]
  rw [hfun, TauCeti.gradient_const_smul, TauCeti.gradient_sub (differentiableAt_const μ) hV]
  simp

/-- Laplacian of the squared local Fermi wavenumber:
$\Delta(k_F^2)(\mathbf{x}) = -\frac{2m}{\hbar^2} \Delta V(\mathbf{x})$. -/
theorem laplacian_fermiWavenumberSq {d : ℕ} {m ħ μ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hV : ContDiffAt ℝ 2 V x) :
    Δ (fermiWavenumberSq m ħ μ V) x = -(2 * m / ħ ^ 2) * Δ V x := by
  have hfun : fermiWavenumberSq m ħ μ V = (2 * m / ħ ^ 2) • ((fun _ ↦ μ) - V) := by
    funext y; simp [fermiWavenumberSq_apply]
  rw [hfun, InnerProductSpace.laplacian_smul (f := (fun _ ↦ μ) - V) (2 * m / ħ ^ 2)
      (contDiffAt_const.sub hV),
    ContDiffAt.laplacian_sub contDiffAt_const hV]
  simp

/-- Directional Hessian of the squared local Fermi wavenumber:
$D^2(k_F^2)(\mathbf{x})(\mathbf{u}, \mathbf{u}) =
-\frac{2m}{\hbar^2} D^2 V(\mathbf{x})(\mathbf{u}, \mathbf{u})$. -/
theorem directionalHessian_fermiWavenumberSq {d : ℕ} {m ħ μ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hV : ContDiffAt ℝ 2 V x) (u : EuclideanSpace ℝ (Fin d)) :
    directionalHessian (fermiWavenumberSq m ħ μ V) x u =
      -(2 * m / ħ ^ 2) * directionalHessian V x u := by
  have hfun : fermiWavenumberSq m ħ μ V = (2 * m / ħ ^ 2) • ((fun _ ↦ μ) - V) := by
    funext y; simp [fermiWavenumberSq_apply]
  rw [hfun, directionalHessian_const_smul (f := (fun _ ↦ μ) - V) _ (contDiffAt_const.sub hV),
    directionalHessian_sub contDiffAt_const hV, directionalHessian_const]
  ring

/-- Hohenberg--Kohn--Sham total-energy density functional
$E[\rho] = T_s[\rho] + E_{\mathrm{int}}[\rho] +
\int \rho(\mathbf{r}) v_{\mathrm{ext}}(\mathbf{r})\,d^d r$. -/
def dftEnergyFunctional {d : ℕ} (Ts Eint : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (vext ρ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Ts ρ + Eint ρ + ∫ r, ρ r * vext r

/-- Function-level unfolding of `dftEnergyFunctional`. -/
theorem dftEnergyFunctional_def {d : ℕ} (Ts Eint : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (vext ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dftEnergyFunctional Ts Eint vext ρ = Ts ρ + Eint ρ + ∫ r, ρ r * vext r := by rfl

@[simp, grind =] theorem dftEnergyFunctional_apply {d : ℕ}
    (Ts Eint : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ) (vext ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dftEnergyFunctional Ts Eint vext ρ = Ts ρ + Eint ρ + ∫ r, ρ r * vext r := by rfl

/-- Kohn--Sham effective potential $v_{\mathrm{eff}}(\mathbf{r}) =
\frac{\delta E_{\mathrm{int}}[\rho]}{\delta\rho(\mathbf{r})} + v_{\mathrm{ext}}(\mathbf{r})$. -/
def ksEffectivePotential {d : ℕ} (δEint vext : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ := δEint r + vext r

/-- Function-level unfolding of `ksEffectivePotential`. -/
theorem ksEffectivePotential_def {d : ℕ} (δEint vext : EuclideanSpace ℝ (Fin d) → ℝ) :
    ksEffectivePotential δEint vext = fun r ↦ δEint r + vext r := by rfl

@[simp, grind =] theorem ksEffectivePotential_apply {d : ℕ}
    (δEint vext : EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    ksEffectivePotential δEint vext r = δEint r + vext r := by rfl

/-- The printed equation $v_{\mathrm{eff}}(\mathbf{r}) = \delta E_{\mathrm{int}}(\mathbf{r}) +
v_{\mathrm{eff}}(\mathbf{r})$ holds at $\mathbf{r}$ if and only if the interaction
functional derivative $\delta E_{\mathrm{int}}(\mathbf{r})$ vanishes, completely cancelling
$v_{\mathrm{ext}}(\mathbf{r})$. -/
theorem ksEffectivePotential_eq_add_self_iff {d : ℕ}
    (δEint vext : EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    ksEffectivePotential δEint vext r = δEint r + ksEffectivePotential δEint vext r ↔
      δEint r = 0 := by
  simp only [ksEffectivePotential_apply]
  constructor <;> intro h <;> linarith

/-- **Refutation of the self-referential effective-potential relation**: for any external
potential with $v_{\mathrm{ext}}(\mathbf{r}) \neq 0$, the printed self-referential relation
$v_{\mathrm{eff}}(\mathbf{r}) = \delta E_{\mathrm{int}}(\mathbf{r}) +
v_{\mathrm{eff}}(\mathbf{r})$ fails to hold across Kohn--Sham effective potentials
`veff = ksEffectivePotential δEint vext`. -/
theorem not_ksPotential_self_add_of_vext_ne_zero {d : ℕ}
    {vext : EuclideanSpace ℝ (Fin d) → ℝ} {r : EuclideanSpace ℝ (Fin d)}
    (hvext : vext r ≠ 0) :
    ¬ ∀ δEint : EuclideanSpace ℝ (Fin d) → ℝ,
      ksEffectivePotential δEint vext r = δEint r + ksEffectivePotential δEint vext r := by
  intro hall
  exact hvext ((ksEffectivePotential_eq_add_self_iff vext vext r).mp (hall vext))

/-- **Kohn--Sham interaction-plus-external variational derivative**: the
directional derivative of the combined interaction-plus-external energy
$t \mapsto E_{\mathrm{int}}[\rho + t\eta] + \int (\rho(\mathbf{r}) + t\eta(\mathbf{r}))
v_{\mathrm{ext}}(\mathbf{r})\,d^d r$ at $t = 0$ equals $dE + \int \eta(\mathbf{r})
v_{\mathrm{ext}}(\mathbf{r})\,d^d r$. -/
theorem hasDerivAt_dftInteractionExternal {d : ℕ}
    {Eint : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {ρ η vext : EuclideanSpace ℝ (Fin d) → ℝ} {dE : ℝ}
    (hE : HasDerivAt (fun t : ℝ ↦ Eint (ρ + t • η)) dE 0)
    (hρ : Integrable (fun r ↦ ρ r * vext r))
    (hη : Integrable (fun r ↦ η r * vext r)) :
    HasDerivAt (fun t : ℝ ↦ Eint (ρ + t • η) + ∫ r, (ρ r + t * η r) * vext r)
      (dE + ∫ r, η r * vext r) 0 := by
  have hint_eq : (fun t : ℝ ↦ ∫ r, (ρ r + t * η r) * vext r) =
      fun t ↦ (∫ r, ρ r * vext r) + t * ∫ r, η r * vext r := by
    funext t
    have hsplit : (fun r ↦ (ρ r + t * η r) * vext r) =
        fun r ↦ ρ r * vext r + t * (η r * vext r) := by funext r; ring
    rw [hsplit, integral_add hρ (hη.const_mul t), integral_const_mul]
  have hint_deriv : HasDerivAt (fun t : ℝ ↦ ∫ r, (ρ r + t * η r) * vext r)
      (∫ r, η r * vext r) 0 := by
    rw [hint_eq]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∫ r, η r * vext r)).const_add
      (∫ r, ρ r * vext r)
  exact hE.add hint_deriv

/-- Directional derivative of the full Kohn--Sham functional `dftEnergyFunctional` along a density
perturbation $\rho + t\eta$ in terms of `ksEffectivePotential δEint vext`. -/
theorem hasDerivAt_dftEnergyFunctional_ksEffectivePotential {d : ℕ}
    {Ts Eint : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {ρ η δEint vext : EuclideanSpace ℝ (Fin d) → ℝ} {dTs : ℝ}
    (hTs : HasDerivAt (fun t : ℝ ↦ Ts (ρ + t • η)) dTs 0)
    (hE : HasDerivAt (fun t : ℝ ↦ Eint (ρ + t • η)) (∫ r, η r * δEint r) 0)
    (hρ : Integrable (fun r ↦ ρ r * vext r))
    (hη_int : Integrable (fun r ↦ η r * δEint r))
    (hη_ext : Integrable (fun r ↦ η r * vext r)) :
    HasDerivAt (fun t : ℝ ↦ dftEnergyFunctional Ts Eint vext (ρ + t • η))
      (dTs + ∫ r, η r * ksEffectivePotential δEint vext r) 0 := by
  have hcomb := hasDerivAt_dftInteractionExternal hE hρ hη_ext
  have hsum : (∫ r, η r * δEint r) + (∫ r, η r * vext r) =
      ∫ r, η r * ksEffectivePotential δEint vext r := by
    rw [← integral_add hη_int hη_ext]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only [ksEffectivePotential_apply]; ring
  have hfun : (fun t : ℝ ↦ dftEnergyFunctional Ts Eint vext (ρ + t • η)) =
      fun t ↦ Ts (ρ + t • η) + (Eint (ρ + t • η) + ∫ r, (ρ r + t * η r) * vext r) := by
    funext t; simp [dftEnergyFunctional_apply, add_assoc]
  rw [hfun, ← hsum]
  exact hTs.add hcomb

end FermiWavenumberAndDFT

end Papers.arxiv_2402_02206

end

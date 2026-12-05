module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shu-Yu Hsu, "A note on the radially symmetry in
the moving plane method", arXiv:2409.10834 (v1), https://arxiv.org/abs/2409.10834. Original paper
copyright (c) 2024 Shu-Yu Hsu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2409_10834/README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2409_10834.BoundedDomain
public import Papers.arxiv_2409_10834.WholeSpace

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Serrin Overdetermined Problem, Chen–Li Planar Liouville Application, and Concrete Witnesses

Under standard Lean axioms, this module formalizes the two remarks in Section 1 of
`arXiv:2409.10834v1` and provides concrete intended-domain witnesses satisfying every PDE,
regularity, integrability, moving-plane monotonicity, and symmetry hypothesis jointly:

1. **Remark 1.4 (`Papers.arxiv_2409_10834.serrin_overdetermined_radial`)**: given a bounded
   connected $C^2$ domain $\Omega \subset \mathbb{R}^n$ ($n \ge 2$) and $u \in
   C^2(\overline{\Omega})$ solving $\Delta u = -1$ in $\Omega$ with $u = 0$ on $\partial\Omega$,
   together with the moving-plane symmetry and strict cap-monotonicity hypotheses deduced in
   Serrin's symmetry theorem, $\Omega = B(x_0, R)$ for some $x_0 \in \Omega$ and $R > 0$, $u$
   equals the explicit Serrin torsion profile $u(x) = (R^2 - \|x - x_0\|^2)/(2n)$ on
   $\overline{\Omega}$, and its outward boundary normal derivative along $\partial\Omega$ equals
   $-R/n$.
2. **Remark 1.5 (`Papers.arxiv_2409_10834.chen_li_liouville_radial`)**: any $C^2(\mathbb{R}^2)$
   solution of $\Delta u + e^u = 0$ with $e^u \in L^1(\mathbb{R}^2)$ satisfying the strict
   moving-plane monotonicity and reflection symmetry hypotheses of Chen–Li is radially symmetric
   about some $x_0 \in \mathbb{R}^2$ with $\Delta u(x_0) = -e^{u(x_0)}$ and
   $0 < \int_{\mathbb{R}^2} e^{u(x)}\,dx$.
3. **Concrete intended-domain witnesses**:
   * `Papers.arxiv_2409_10834.serrinTorsionProfile_satisfies_hypotheses`: the Serrin torsion
     profile on $B(x_0, R)$ ($n \ge 2$, $R > 0$) satisfies every hypothesis of
     `serrin_overdetermined_radial` (with constant outward normal derivative $-R/n$ along
     $\partial B(x_0, R)$) and `radially_symmetric_bounded_domain_of_const_frontier`.
   * `Papers.arxiv_2409_10834.chenLiBubble_satisfies_hypotheses`: the 2D Chen–Li Liouville
     bubble $u(x) = \log(8 / (1 + \|x - x_0\|^2)^2)$ solves $\Delta u + e^u = 0$, satisfies
     `Integrable (fun x ↦ Real.exp (u x)) volume`, and satisfies all hypotheses of
     `chen_li_liouville_radial` and `radially_symmetric_univ`.
   * `Papers.arxiv_2409_10834.aubinTalentiBubble3D_satisfies_hypotheses`: the 3D Aubin–Talenti
     bubble $u(x) = (1 + \|x - x_0\|^2 / 3)^{-1/2}$ solves $\Delta u + u^5 = 0$ with $u > 0$ on
     $\mathbb{R}^3$ and satisfies all hypotheses of `radially_symmetric_univ_of_semilinear_pde`.

## Main declarations

* `Papers.arxiv_2409_10834.serrin_overdetermined_radial`: Remark 1.4 overdetermined
  torsion-profile theorem.
* `Papers.arxiv_2409_10834.chen_li_liouville_radial`: Remark 1.5 planar Liouville radial symmetry
  theorem.
* `Papers.arxiv_2409_10834.serrinTorsionProfile_satisfies_hypotheses`: $n$-dimensional ($n \ge 2$)
  Serrin torsion witness on $B(x_0, R)$.
* `Papers.arxiv_2409_10834.chenLiBubble_satisfies_hypotheses`: 2D Chen–Li Liouville bubble
  witness.
* `Papers.arxiv_2409_10834.aubinTalentiBubble3D_satisfies_hypotheses`: 3D Aubin–Talenti critical
  Lane–Emden bubble witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.10834v1`), Section 1:
* Remark 1.4 (`main.tex:176–178`), Eq. (1.2), Eq. (1.3), and Eq. (1.4) (`main.tex:107–122`) —
  `Papers.arxiv_2409_10834.serrin_overdetermined_radial`.
* Remark 1.5 (`main.tex:182–184`) and Eq. (1.1) (`main.tex:101–106`) —
  `Papers.arxiv_2409_10834.chen_li_liouville_radial`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10834

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff RealInnerProductSpace Topology

section Helpers

private lemma hasFDerivAt_norm_sq_sub {n : ℕ} (x₀ x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2)
      (2 • innerSL ℝ (x - x₀)) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hcomp := (hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x hsub
  refine hcomp.congr_fderiv ?_
  ext v
  simp

private lemma gradient_norm_sq_sub {n : ℕ} (x₀ x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) x = (2 : ℝ) • (x - x₀) := by
  apply (toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, (hasFDerivAt_norm_sq_sub x₀ x).fderiv]
  ext v
  simp [two_smul]

private lemma laplacian_norm_sq_sub {n : ℕ} (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) x = 2 * (n : ℝ) := by
  have hshift := congrFun
    (TauCeti.laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (-x₀)) x
  simp only [← sub_eq_add_neg] at hshift
  change Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) x = 2 * (n : ℝ)
  rw [hshift, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]

private lemma fderiv_radial_comp_norm_sq {n : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (x₀ x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y - x₀‖ ^ 2)) x v =
      2 * deriv ρ (‖x - x₀‖ ^ 2) * ⟪x - x₀, v⟫ := by
  have hρd : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y - x₀‖ ^ 2))
      (deriv ρ (‖x - x₀‖ ^ 2) • (2 • innerSL ℝ (x - x₀))) x :=
    (hρd (‖x - x₀‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_norm_sq_sub x₀ x)
  rw [hcomp.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

private lemma laplacian_radial_comp_norm_sq {n : ℕ} {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y - x₀‖ ^ 2)) x =
      4 * ‖x - x₀‖ ^ 2 * deriv (deriv ρ) (‖x - x₀‖ ^ 2) +
        2 * (n : ℝ) * deriv ρ (‖x - x₀‖ ^ 2) := by
  have hshift := congrFun
    (TauCeti.laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin n) ↦ ρ (‖z‖ ^ 2)) (-x₀)) x
  simp only [← sub_eq_add_neg] at hshift
  change Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ (‖y - x₀‖ ^ 2)) x = _
  rw [hshift, hρ.laplacian_comp_norm_sq, finrank_euclideanSpace_fin]

private lemma isPlaneSymmetricFunOn_radial_univ {n : ℕ} (φ : ℝ → ℝ)
    {x₀ ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    IsPlaneSymmetricFunOn ν ⟪x₀, ν⟫ univ
      (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (‖x - x₀‖ ^ 2)) := by
  rw [isPlaneSymmetricFunOn_iff]
  intro x _
  have hnorm : ‖movingPlaneReflect ν ⟪x₀, ν⟫ x - x₀‖ = ‖x - x₀‖ :=
    norm_movingPlaneReflect_sub_of_mem_movingPlane hν
      (mem_movingPlane_iff.mpr rfl) x
  rw [hnorm]

private lemma isPlaneSymmetricFunOn_radial_ball {n : ℕ} (φ : ℝ → ℝ) {R : ℝ}
    {x₀ ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    IsPlaneSymmetricFunOn ν ⟪x₀, ν⟫ (ball x₀ R)
      (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (‖x - x₀‖ ^ 2)) := by
  rw [isPlaneSymmetricFunOn_iff]
  intro x _
  have hnorm : ‖movingPlaneReflect ν ⟪x₀, ν⟫ x - x₀‖ = ‖x - x₀‖ :=
    norm_movingPlaneReflect_sub_of_mem_movingPlane hν
      (mem_movingPlane_iff.mpr rfl) x
  rw [hnorm]

private lemma isPlaneSymmetricSet_ball {n : ℕ} {R : ℝ} {x₀ ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) :
    IsPlaneSymmetricSet ν ⟪x₀, ν⟫ (ball x₀ R) := by
  rw [isPlaneSymmetricSet_iff]
  intro x
  have hnorm : ‖movingPlaneReflect ν ⟪x₀, ν⟫ x - x₀‖ = ‖x - x₀‖ :=
    norm_movingPlaneReflect_sub_of_mem_movingPlane hν
      (mem_movingPlane_iff.mpr rfl) x
  simp only [mem_ball, dist_eq_norm, hnorm]

end Helpers

section Applications

variable {n : ℕ}

/-- Remark 1.4 (Eq. (1.2), Eq. (1.3), Eq. (1.4)): if
$\Omega \subseteq \mathbb{R}^n$ ($n \ge 2$) is a bounded connected $C^2$ domain and $u \in
C^2(\overline{\Omega})$ solves $\Delta u = -1$ in $\Omega$ with $u = 0$ on $\partial\Omega$ and
satisfies the moving-plane symmetry and strict cap-monotonicity hypotheses, then $\Omega =
B(x_0, R)$ for some $x_0 \in \Omega$ and $R > 0$, $u$ agrees on $\overline{\Omega}$ with the
explicit torsion profile $(R^2 - \|x - x_0\|^2)/(2n)$, and the outward boundary normal derivative of
$u$ equals $-R/n$ everywhere on $\partial\Omega$. -/
theorem serrin_overdetermined_radial {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    (hconn : IsConnected Ω)
    (hu : ContDiffOn ℝ 2 u (closure Ω))
    (hpde : ∀ x ∈ Ω, Δ u x = -1)
    (hbdry : ∀ x ∈ frontier Ω, u x = 0)
    (hmp : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ l : ℝ,
      IsPlaneSymmetricSet ν l Ω ∧
      (∀ x ∈ movingCap ν l Ω, 0 < fderiv ℝ u x ν) ∧
      (∀ x ∈ reflectedCap ν l Ω, fderiv ℝ u x ν < 0) ∧
      IsPlaneSymmetricFunOn ν l Ω u) :
    ∃ x₀ ∈ Ω, ∃ R > 0,
      Ω = ball x₀ R ∧
      (∀ x ∈ closure Ω, u x = (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (n : ℝ))) ∧
      IsBoundaryOutwardNormal Ω (fun x ↦ R⁻¹ • (x - x₀)) ∧
      (∀ x ∈ frontier Ω, fderivWithin ℝ u (closure Ω) x (R⁻¹ • (x - x₀)) = -R / (n : ℝ)) ∧
      (∀ x ∈ frontier Ω, DifferentiableAt ℝ u x →
        fderiv ℝ u x (R⁻¹ • (x - x₀)) = -R / (n : ℝ)) := by
  have hn : 2 ≤ n := hΩ.two_le_dim
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have h0 : (0 : ℕ) < n := by omega
    refine ⟨⟨0, EuclideanSpace.single ⟨0, h0⟩ 1, ?_⟩⟩
    intro h
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z ⟨0, h0⟩) h
    simp at h1
  obtain ⟨x₀, hx₀, ⟨R, hR, hball⟩, _⟩ :=
    radially_symmetric_bounded_domain_of_const_frontier hΩ hconn hu ⟨0, hbdry⟩ hmp
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (n : ℝ))
  let ρ : ℝ → ℝ := fun r ↦ (R ^ 2 - r) / (2 * (n : ℝ))
  have hρ_cd : ContDiff ℝ 2 ρ := (contDiff_const.sub contDiff_id).div_const (2 * (n : ℝ))
  have hv_eq_ρ : v = fun y ↦ ρ (‖y - x₀‖ ^ 2) := rfl
  have hv_cd : ContDiff ℝ 2 v :=
    hρ_cd.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hρ_deriv : ∀ r : ℝ, deriv ρ r = -1 / (2 * (n : ℝ)) := fun r ↦ by
    have hd : HasDerivAt ρ (-1 / (2 * (n : ℝ))) r := by
      simpa using ((hasDerivAt_const r (R ^ 2)).sub (hasDerivAt_id r)).div_const (2 * (n : ℝ))
    exact hd.deriv
  have hρ_deriv2 : ∀ r : ℝ, deriv (deriv ρ) r = 0 := fun r ↦ by
    have heq : deriv ρ = fun _ ↦ -1 / (2 * (n : ℝ)) := funext hρ_deriv
    rw [heq, deriv_const]
  have hlap_v : ∀ x : EuclideanSpace ℝ (Fin n), Δ v x = -1 := fun x ↦ by
    rw [hv_eq_ρ, laplacian_radial_comp_norm_sq hρ_cd x₀ x, hρ_deriv, hρ_deriv2]
    field_simp [hn_pos.ne']
    ring
  have hv_fr : ∀ x ∈ frontier Ω, v x = 0 := fun x hx ↦ by
    rw [hball, frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
    simp [v, hx]
  have hu_in : ContDiffOn ℝ 2 u Ω := hu.mono subset_closure
  have hu_eq_v : EqOn u v (closure Ω) :=
    TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier hΩ.isOpen hΩ.isBounded hu_in
      hv_cd.contDiffOn hu.continuousOn hv_cd.continuous.continuousOn
      (fun x hx ↦ by rw [hpde x hx, hlap_v x]) (fun x hx ↦ by rw [hbdry x hx, hv_fr x hx])
  have huniq_cl : ∀ x ∈ frontier Ω, UniqueDiffWithinAt ℝ (closure Ω) x := by
    intro x hx
    have hcl : x ∈ closure Ω := frontier_subset_closure hx
    rw [hball] at hcl ⊢
    refine uniqueDiffWithinAt_closure.mpr
      (uniqueDiffWithinAt_convex (convex_ball x₀ R) ⟨x₀, ?_⟩ hcl)
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self hR
  have hfd_within : ∀ x ∈ frontier Ω, fderivWithin ℝ u (closure Ω) x = fderiv ℝ v x := by
    intro x hx
    have hcl : x ∈ closure Ω := frontier_subset_closure hx
    have hu_eq_nhd : u =ᶠ[𝓝[closure Ω] x] v :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin hu_eq_v
    have hvd : HasFDerivWithinAt v (fderiv ℝ v x) (closure Ω) x :=
      (hv_cd.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt
    have hud : HasFDerivWithinAt u (fderiv ℝ v x) (closure Ω) x :=
      hvd.congr_of_eventuallyEq hu_eq_nhd (hu_eq_v hcl)
    exact hud.fderivWithin (huniq_cl x hx)
  have hv_normal : ∀ x ∈ frontier Ω, fderiv ℝ v x (R⁻¹ • (x - x₀)) = -R / (n : ℝ) := by
    intro x hx
    rw [hball, frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
    rw [hv_eq_ρ, fderiv_radial_comp_norm_sq (hρ_cd.of_le one_le_two), hρ_deriv,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    field_simp [hn_pos.ne', hR.ne']
  refine ⟨x₀, hx₀, R, hR, hball, fun x hx ↦ hu_eq_v hx, ?_, fun x hx ↦ ?_, fun x hx hdiff ↦ ?_⟩
  · rw [hball]
    exact isBoundaryOutwardNormal_ball hR x₀
  · rw [hfd_within x hx, hv_normal x hx]
  · have hfd_amb : fderivWithin ℝ u (closure Ω) x = fderiv ℝ u x :=
      hdiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (huniq_cl x hx)
    rw [← hfd_amb, hfd_within x hx, hv_normal x hx]

/-- Remark 1.5 (Eq. (1.1)): if $u \in C^2(\mathbb{R}^2)$ solves
$\Delta u + e^u = 0$ with $e^u \in L^1(\mathbb{R}^2)$ and satisfies the strict moving-plane
monotonicity and reflection symmetry hypotheses of Chen–Li, then $u$ is radially symmetric about
some point $x_0 \in \mathbb{R}^2$, with $\Delta u(x_0) = -e^{u(x_0)}$ and
$0 < \int_{\mathbb{R}^2} e^{u(x)}\,dx$. -/
theorem chen_li_liouville_radial {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x : EuclideanSpace ℝ (Fin 2), Δ u x + Real.exp (u x) = 0)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (u x)) volume)
    (hmp : ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ∃ l : ℝ,
      (∀ x ∈ movingCap ν l univ, 0 < fderiv ℝ u x ν) ∧
      (∀ x ∈ reflectedCap ν l univ, fderiv ℝ u x ν < 0) ∧
      IsPlaneSymmetricFunOn ν l univ u) :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2),
      IsRadiallySymmetric x₀ u ∧
      Δ u x₀ = -Real.exp (u x₀) ∧
      0 < ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (u x) := by
  obtain ⟨x₀, hrad⟩ := radially_symmetric_univ hu hmp
  have hlap0 : Δ u x₀ = -Real.exp (u x₀) := by linarith [hpde x₀]
  have hint_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (u x) := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos (u x)).le) hint]
    have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (u x)) = univ := by
      ext x
      simp [(Real.exp_pos (u x)).ne']
    rw [hsupp]
    exact isOpen_univ.measure_pos volume univ_nonempty
  exact ⟨x₀, hrad, hlap0, hint_pos⟩

/-- Concrete intended-domain witness for Remark 1.4 (`serrin_overdetermined_radial`) and
`radially_symmetric_bounded_domain_of_const_frontier`: for every $n \ge 2$, $x_0 \in \mathbb{R}^n$,
and $R > 0$, the ball $\Omega = B(x_0, R)$ and Serrin torsion profile
$u(x) = (R^2 - \|x - x_0\|^2)/(2n)$ satisfy every PDE, regularity, boundary, convexity, and
moving-plane hypothesis jointly, with constant outward normal derivative $-R/n$ along
$\partial B(x_0, R)$. -/
theorem serrinTorsionProfile_satisfies_hypotheses (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ R
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (R ^ 2 - ‖x - x₀‖ ^ 2) / (2 * (n : ℝ))
    IsBoundedCkHolderDomain 2 0 Ω ∧
      IsConnected Ω ∧
      Convex ℝ Ω ∧
      ContDiffOn ℝ 2 u (closure Ω) ∧
      (∀ x ∈ Ω, Δ u x = -1) ∧
      (∀ x ∈ frontier Ω, u x = 0) ∧
      (∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        IsPlaneSymmetricSet ν ⟪x₀, ν⟫ Ω ∧
        (∀ x ∈ movingCap ν ⟪x₀, ν⟫ Ω, 0 < fderiv ℝ u x ν) ∧
        (∀ x ∈ reflectedCap ν ⟪x₀, ν⟫ Ω, fderiv ℝ u x ν < 0) ∧
        IsPlaneSymmetricFunOn ν ⟪x₀, ν⟫ Ω u) ∧
      (∀ x ∈ frontier Ω, fderiv ℝ u x (R⁻¹ • (x - x₀)) = -R / (n : ℝ)) := by
  intro Ω u
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let ρ : ℝ → ℝ := fun r ↦ (R ^ 2 - r) / (2 * (n : ℝ))
  have hρ_cd : ContDiff ℝ 2 ρ := (contDiff_const.sub contDiff_id).div_const (2 * (n : ℝ))
  have hu_eq : u = fun y ↦ ρ (‖y - x₀‖ ^ 2) := rfl
  have hu_cd : ContDiff ℝ 2 u :=
    hρ_cd.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hρ_deriv : ∀ r : ℝ, deriv ρ r = -1 / (2 * (n : ℝ)) := fun r ↦ by
    have hd : HasDerivAt ρ (-1 / (2 * (n : ℝ))) r := by
      simpa using ((hasDerivAt_const r (R ^ 2)).sub (hasDerivAt_id r)).div_const (2 * (n : ℝ))
    exact hd.deriv
  have hρ_deriv2 : ∀ r : ℝ, deriv (deriv ρ) r = 0 := fun r ↦ by
    have heq : deriv ρ = fun _ ↦ -1 / (2 * (n : ℝ)) := funext hρ_deriv
    rw [heq, deriv_const]
  refine ⟨isBoundedCkHolderDomain_ball hn (by omega) le_rfl zero_le_one hR x₀,
    ⟨nonempty_ball.mpr hR, (convex_ball x₀ R).isPreconnected⟩,
    convex_ball x₀ R,
    hu_cd.contDiffOn,
    fun x _ ↦ ?_,
    fun x hx ↦ ?_,
    fun ν hν ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [hu_eq, laplacian_radial_comp_norm_sq hρ_cd x₀ x, hρ_deriv, hρ_deriv2]
    field_simp [hn_pos.ne']
    ring
  · rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
    simp [u, hx]
  · have hν1 : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
    have hsymΩ : IsPlaneSymmetricSet ν ⟪x₀, ν⟫ Ω := isPlaneSymmetricSet_ball hν1
    have hfac : 2 * (-1 / (2 * (n : ℝ))) < 0 := by
      have hden : 0 < 2 * (n : ℝ) := by positivity
      have hdiv : -1 / (2 * (n : ℝ)) < 0 := div_neg_iff.mpr (Or.inr ⟨by norm_num, hden⟩)
      linarith
    refine ⟨hsymΩ, fun x hx ↦ ?_, fun x hx ↦ ?_, isPlaneSymmetricFunOn_radial_ball ρ hν1⟩
    · have hlt := (mem_movingCap_iff.mp hx).2
      rw [hu_eq, fderiv_radial_comp_norm_sq (hρ_cd.of_le one_le_two), hρ_deriv, inner_sub_left]
      exact mul_pos_of_neg_of_neg hfac (sub_neg.mpr hlt)
    · have hgt := ((mem_reflectedCap_iff_inner_gt hν1 hsymΩ).mp hx).2
      rw [hu_eq, fderiv_radial_comp_norm_sq (hρ_cd.of_le one_le_two), hρ_deriv, inner_sub_left]
      exact mul_neg_of_neg_of_pos hfac (sub_pos.mpr hgt)
  · rw [frontier_ball x₀ hR.ne', mem_sphere, dist_eq_norm] at hx
    rw [hu_eq, fderiv_radial_comp_norm_sq (hρ_cd.of_le one_le_two), hρ_deriv,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    field_simp [hn_pos.ne', hR.ne']

/-- Concrete intended-domain witness for Remark 1.5 (`chen_li_liouville_radial`) and
`radially_symmetric_univ`: for every $x_0 \in \mathbb{R}^2$, the 2D Chen–Li Liouville bubble
$u(x) = \log(8 / (1 + \|x - x_0\|^2)^2)$ is $C^2(\mathbb{R}^2)$, satisfies $\Delta u + e^u = 0$
everywhere, has integrable $e^u \in L^1(\mathbb{R}^2)$, and satisfies all strict moving-plane
monotonicity and reflection symmetry hypotheses with $\lambda_\nu = \langle x_0, \nu \rangle$. -/
theorem chenLiBubble_satisfies_hypotheses (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ Real.log (8 / (1 + ‖x - x₀‖ ^ 2) ^ 2)
    ContDiff ℝ 2 u ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), Δ u x + Real.exp (u x) = 0) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (u x)) volume ∧
      ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∀ x ∈ movingCap ν ⟪x₀, ν⟫ univ, 0 < fderiv ℝ u x ν) ∧
        (∀ x ∈ reflectedCap ν ⟪x₀, ν⟫ univ, fderiv ℝ u x ν < 0) ∧
        IsPlaneSymmetricFunOn ν ⟪x₀, ν⟫ univ u := by
  intro u
  let σ : ℝ → ℝ := fun t ↦ Real.log 8 - 2 * Real.log (1 + t)
  have hpos_r : ∀ r : ℝ, 0 ≤ r → 0 < 8 / (1 + r) ^ 2 := fun r hr ↦ by positivity
  have hq_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hu_comp : u = σ ∘ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) := by
    ext y
    dsimp only [u, σ, Function.comp_apply]
    rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have hσ_cdAt : ∀ t : ℝ, -1 < t → ContDiffAt ℝ 2 σ t := fun t ht ↦
    contDiffAt_const.sub (contDiffAt_const.mul
      ((contDiffAt_const.add contDiffAt_id).log (by dsimp only [id_eq]; linarith)))
  have hu_cd : ContDiff ℝ 2 u := by
    rw [hu_comp]
    exact contDiff_iff_contDiffAt.mpr fun x ↦
      (hσ_cdAt (‖x - x₀‖ ^ 2) (by linarith [sq_nonneg ‖x - x₀‖])).comp x hq_cd.contDiffAt
  have hσ_d1 : ∀ t : ℝ, -1 < t → HasDerivAt σ (-2 / (1 + t)) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 := (hasDerivAt_const t (Real.log 8)).sub ((h1.log (by linarith)).const_mul 2)
    refine h2.congr_deriv ?_
    ring
  have hσ_deriv2 : ∀ t : ℝ, -1 < t → deriv (deriv σ) t = 2 / (1 + t) ^ 2 := fun t ht ↦ by
    have hev : deriv σ =ᶠ[𝓝 t] fun s : ℝ ↦ -2 / (1 + s) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hσ_d1 s hs).deriv
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    refine ((hasDerivAt_const t (-2 : ℝ)).div h1 (by linarith)).deriv.trans ?_
    ring
  refine ⟨hu_cd, fun x ↦ ?_, ?_, fun ν hν ↦ ?_⟩
  · let t := ‖x - x₀‖ ^ 2
    have ht : -1 < t := by linarith [sq_nonneg ‖x - x₀‖]
    have hgrad_sq : ‖gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) x‖ ^ 2 =
        4 * t := by
      rw [gradient_norm_sq_sub, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      dsimp only [t]
      ring
    have hlap_q : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) x = 4 := by
      rw [laplacian_norm_sq_sub]
      norm_num
    rw [hu_comp,
      ContDiffAt.laplacian_comp (F := σ) (q := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2)
        (hσ_cdAt _ ht) (hq_cd.contDiffAt (x := x)),
      (hσ_d1 t ht).deriv, hσ_deriv2 t ht, hgrad_sq, hlap_q]
    have hexp : Real.exp ((σ ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - x₀‖ ^ 2) x) =
        8 / (1 + t) ^ 2 := by
      rw [← hu_comp]
      exact Real.exp_log (hpos_r t (sq_nonneg _))
    rw [hexp]
    have hden_ne : (1 + t) ≠ 0 := by linarith
    field_simp [hden_ne]
    ring
  · have hexp_fn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (u x)) =
        fun x ↦ 8 * ((1 : ℝ) + ‖x - x₀‖ ^ 2) ^ (-(4 : ℝ) / 2) := by
      ext x
      dsimp only [u]
      rw [Real.exp_log (hpos_r _ (sq_nonneg _)),
        show (-(4 : ℝ) / 2) = (-2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_two, div_eq_mul_inv]
    rw [hexp_fn]
    have hint0 : Integrable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(4 : ℝ) / 2)) volume :=
      integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; norm_num)
    exact (hint0.comp_sub_right x₀).const_mul 8
  · have hν1 : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
    have hfderiv_u : ∀ x : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ u x ν = -4 * ⟪x - x₀, ν⟫ / (1 + ‖x - x₀‖ ^ 2) := by
      intro x
      rw [hu_comp, ((hσ_d1 _ (by linarith [sq_nonneg ‖x - x₀‖])).comp_hasFDerivAt x
        (hasFDerivAt_norm_sq_sub x₀ x)).fderiv]
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · have hlt := (mem_movingCap_iff.mp hx).2
      rw [hfderiv_u, inner_sub_left]
      exact div_pos (by linarith) (by positivity)
    · have hgt : ⟪x₀, ν⟫ < ⟪x, ν⟫ := (mem_reflectedCap_univ_iff hν1).mp hx
      rw [hfderiv_u, inner_sub_left]
      exact div_neg_iff.mpr (Or.inr ⟨by linarith, by positivity⟩)
    · rw [hu_comp]
      exact isPlaneSymmetricFunOn_radial_univ σ hν1

/-- Concrete intended-domain witness for `radially_symmetric_univ_of_semilinear_pde`: for every
$x_0 \in \mathbb{R}^3$, the 3D Aubin–Talenti critical Lane–Emden bubble
$u(x) = (1 + \|x - x_0\|^2 / 3)^{-1/2}$ is $C^2(\mathbb{R}^3)$, strictly positive, solves
$\Delta u + u^5 = 0$ on $\mathbb{R}^3$, and satisfies all moving-plane monotonicity and reflection
symmetry hypotheses with $\lambda_\nu = \langle x_0, \nu \rangle$. -/
theorem aubinTalentiBubble3D_satisfies_hypotheses (x₀ : EuclideanSpace ℝ (Fin 3)) :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun x ↦ (1 + ‖x - x₀‖ ^ 2 / 3) ^ (-(1 / 2 : ℝ))
    ContDiff ℝ 2 u ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), 0 < u x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3), Δ u x + u x ^ 5 = 0) ∧
      ∀ ν ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (∀ x ∈ movingCap ν ⟪x₀, ν⟫ univ, 0 ≤ fderiv ℝ u x ν) ∧
        (∀ x ∈ reflectedCap ν ⟪x₀, ν⟫ univ, fderiv ℝ u x ν ≤ 0) ∧
        IsPlaneSymmetricFunOn ν ⟪x₀, ν⟫ univ u := by
  intro u
  let σ : ℝ → ℝ := fun t ↦ (1 + t / 3) ^ (-(1 / 2 : ℝ))
  have hbase_pos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < 1 + ‖x - x₀‖ ^ 2 / 3 := fun x ↦ by
    positivity
  have hq_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hu_comp : u = σ ∘ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x₀‖ ^ 2) := rfl
  have hσ_cdAt : ∀ t : ℝ, -3 < t → ContDiffAt ℝ 2 σ t := fun t ht ↦ by
    have h1 : ContDiffAt ℝ 2 (fun s : ℝ ↦ 1 + s / 3) t :=
      contDiffAt_const.add (contDiffAt_id.div_const 3)
    exact (Real.contDiffAt_rpow_const (Or.inl (by linarith : 1 + t / 3 ≠ 0))).comp t h1
  have hu_cd : ContDiff ℝ 2 u := by
    rw [hu_comp]
    exact contDiff_iff_contDiffAt.mpr fun x ↦
      (hσ_cdAt (‖x - x₀‖ ^ 2) (by linarith [sq_nonneg ‖x - x₀‖])).comp x hq_cd.contDiffAt
  have hσ_d1 : ∀ t : ℝ, -3 < t → HasDerivAt σ (-(1 / 6 : ℝ) * (1 + t / 3) ^ (-(3 / 2 : ℝ))) t :=
    fun t ht ↦ by
      have hb : 0 < 1 + t / 3 := by linarith
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s / 3) (1 / 3 : ℝ) t := by
        simpa using ((hasDerivAt_id t).div_const (3 : ℝ)).const_add 1
      have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hb.ne')
      refine h2.congr_deriv ?_
      have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hexp]
      ring
  have hσ_deriv2 : ∀ t : ℝ, -3 < t →
      deriv (deriv σ) t = (1 / 12 : ℝ) * (1 + t / 3) ^ (-(5 / 2 : ℝ)) := fun t ht ↦ by
    have hev : deriv σ =ᶠ[𝓝 t] fun s : ℝ ↦ -(1 / 6 : ℝ) * (1 + s / 3) ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hσ_d1 s hs).deriv
    rw [hev.deriv_eq]
    have hb : 0 < 1 + t / 3 := by linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s / 3) (1 / 3 : ℝ) t := by
      simpa using ((hasDerivAt_id t).div_const (3 : ℝ)).const_add 1
    have h2 := (h1.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hb.ne')).const_mul (-(1 / 6 : ℝ))
    refine h2.deriv.trans ?_
    have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  refine ⟨hu_cd, fun x ↦ Real.rpow_pos_of_pos (hbase_pos x) _, fun x ↦ ?_, fun ν hν ↦ ?_⟩
  · let t := ‖x - x₀‖ ^ 2
    have ht : -3 < t := by linarith [sq_nonneg ‖x - x₀‖]
    have hgrad_sq : ‖gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x₀‖ ^ 2) x‖ ^ 2 =
        4 * t := by
      rw [gradient_norm_sq_sub, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      dsimp only [t]
      ring
    have hlap_q : Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x₀‖ ^ 2) x = 6 := by
      rw [laplacian_norm_sq_sub]
      norm_num
    rw [hu_comp,
      ContDiffAt.laplacian_comp (F := σ) (q := fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x₀‖ ^ 2)
        (hσ_cdAt _ ht) (hq_cd.contDiffAt (x := x)),
      (hσ_d1 t ht).deriv, hσ_deriv2 t ht, hgrad_sq, hlap_q]
    let s := 1 + t / 3
    have hs_pos : 0 < s := by dsimp only [s, t]; positivity
    have hs_decomp : s ^ (-(3 / 2 : ℝ)) = s * s ^ (-(5 / 2 : ℝ)) := by
      calc s ^ (-(3 / 2 : ℝ)) = s ^ ((1 : ℝ) + (-(5 / 2 : ℝ))) := by norm_num
        _ = s ^ (1 : ℝ) * s ^ (-(5 / 2 : ℝ)) := Real.rpow_add hs_pos _ _
        _ = s * s ^ (-(5 / 2 : ℝ)) := by rw [Real.rpow_one]
    have hu5 : (σ ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - x₀‖ ^ 2) x ^ 5 =
        s ^ (-(5 / 2 : ℝ)) := by
      change (s ^ (-(1 / 2 : ℝ))) ^ (5 : ℕ) = s ^ (-(5 / 2 : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs_pos.le]
      norm_num
    rw [hu5, hs_decomp]
    have ht_eq : t = 3 * (s - 1) := by dsimp only [s]; ring
    rw [ht_eq]
    ring
  · have hν1 : ‖ν‖ = 1 := mem_sphere_zero_iff_norm.mp hν
    have hfderiv_u : ∀ x : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ u x ν =
          -(1 / 3 : ℝ) * (1 + ‖x - x₀‖ ^ 2 / 3) ^ (-(3 / 2 : ℝ)) * ⟪x - x₀, ν⟫ := by
      intro x
      rw [hu_comp, ((hσ_d1 _ (by linarith [sq_nonneg ‖x - x₀‖])).comp_hasFDerivAt x
        (hasFDerivAt_norm_sq_sub x₀ x)).fderiv]
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, isPlaneSymmetricFunOn_radial_univ σ hν1⟩
    · have hlt := (mem_movingCap_iff.mp hx).2
      rw [hfderiv_u, inner_sub_left]
      have hpow_pos : 0 < (1 + ‖x - x₀‖ ^ 2 / 3) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (hbase_pos x) _
      have hneg : ⟪x, ν⟫ - ⟪x₀, ν⟫ < 0 := sub_neg.mpr hlt
      have hfac : -(1 / 3 : ℝ) * (1 + ‖x - x₀‖ ^ 2 / 3) ^ (-(3 / 2 : ℝ)) < 0 := by nlinarith
      exact (mul_pos_of_neg_of_neg hfac hneg).le
    · have hgt : ⟪x₀, ν⟫ < ⟪x, ν⟫ := (mem_reflectedCap_univ_iff hν1).mp hx
      rw [hfderiv_u, inner_sub_left]
      have hpow_pos : 0 < (1 + ‖x - x₀‖ ^ 2 / 3) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_pos_of_pos (hbase_pos x) _
      have hpos : 0 < ⟪x, ν⟫ - ⟪x₀, ν⟫ := sub_pos.mpr hgt
      have hfac : -(1 / 3 : ℝ) * (1 + ‖x - x₀‖ ^ 2 / 3) ^ (-(3 / 2 : ℝ)) < 0 := by nlinarith
      exact (mul_neg_of_neg_of_pos hfac hpos).le

end Applications

end Papers.arxiv_2409_10834

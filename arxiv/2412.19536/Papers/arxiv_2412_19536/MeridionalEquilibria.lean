module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Bryukhov, "Potential Vector Fields
   in $\mathbb R^3$ and $\alpha$-Meridional Mappings of the Second Kind $(\alpha \in \mathbb R)$",
   arXiv:2412.19536v2, https://arxiv.org/abs/2412.19536. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19536.MeridionalMappings

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Contractible

/-!
# Structure of Equilibria of Meridional Gradient Systems

This module formalizes Theorem 6 (*On the structure of the sets of equilibria of gradient systems*,
`Bryukhov-arXiv-15Sep26-3D.tex:1406-1432`), Remark 12 (`Bryukhov-arXiv-15Sep26-3D.tex:1444-1451`),
and the $\alpha = 0$ harmonic meridional stagnation-point claim
(`Bryukhov-arXiv-15Sep26-3D.tex:1568-1570`) in Section 4 of Dmitry Bryukhov, *"Potential Vector
Fields in $\mathbb{R}^3$ and $\alpha$-Meridional Mappings of the Second Kind
$(\alpha \in \mathbb{R})$"* (`arXiv:2412.19536v2`), together with sharp characterizations and
non-vacuity witnesses, under standard Lean axioms.

## Main declarations

* `radialGradComp`, `radialDeriv0GradComp`, `radialDerivRhoGradComp`,
  `meridional_gradient_hessian_eq_meridionalJacobianMatrix`,
  `isAlphaMeridionalSecondKind_jacobian_eq_meridionalJacobianMatrix`: radial velocity component
  $V_\rho$ and its derivatives $(\partial_{x_0} V_\rho, \partial_\rho V_\rho)$ for a meridional
  $C^2$ potential $h$, identification of $\mathbf{H}(h)$ with `meridionalJacobianMatrix`, and
  Remark 12 general Jacobian identification for arbitrary `IsAlphaMeridionalSecondKind α V Λ`.
* `meridional_gradient_equilibrium_isDegenerate`: unconditional degeneracy of every equilibrium
  point of a gradient system with an $\alpha$-axial-hyperbolic harmonic meridional potential on
  $\Lambda \subset \{x \mid x_1 \ne 0 \land x_2 \ne 0\}$.
* `meridional_gradient_equilibrium_instability_eq_one_iff`,
  `isAxialHyperbolicHarmonicPotential_meridional_instability_eq_one_iff`,
  `isAlphaMeridionalSecondKind_zero_eigenvalues_and_instability_iff`,
  `isHarmonicMeridionalSecondKind_zero_eigenvalues_and_instability_iff`: sharp characterizations
  showing that Kozlov's degree of instability `instabilityDegree` equals $1$ if and only if
  $(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2 \ne 0$ (and otherwise equals $0$).
* `exists_meridional_equilibrium_instability_zero`,
  `not_theorem6_meridional_instability_always_one`,
  `not_theorem6_nonconstant_meridional_instability_always_one`,
  `exists_harmonic_meridional_equilibrium_instability_zero`,
  `not_harmonic_meridional_instability_always_one`,
  `exists_meridional_equilibrium_instability_one`, `nonvacuity_meridional_mappings_witness`:
  explicit non-constant polynomial counterexamples for $\alpha > 0$ and $\alpha = 0$ with vanishing
  instability degree, universal-negation disproofs of Theorem 6 and the $\alpha = 0$ harmonic
  instability claim under all standing hypotheses (including non-constancy), positive witness with
  `instabilityDegree = 1`, and non-vacuity witnesses for $C^1$ 3D $\alpha$-meridional and
  harmonic meridional mappings and reduced-quaternion functions.

## Source correspondence

* Section 4 (`sec4`, lines 1394–1432): Theorem 6 (*On the structure of the sets of equilibria of
  gradient systems*, `Bryukhov-arXiv-15Sep26-3D.tex:1406-1432`) and eqn `degenerate-alpha`
  (lines 1414–1420).
* Definition 24 and Remark 12 (lines 1434–1451): general Jacobian identification and zero-locus
  eigenvalue/instability-degree characterization for $\alpha$-meridional mappings of the second
  kind.
* Definition 25 and $\alpha = 0$ stagnation-point claim (lines 1455–1463, 1568–1570): non-vacuity
  witnesses and $\alpha = 0$ harmonic polynomial counterexample with `instabilityDegree = 0`.
* Definition 1 and Definition 24 (lines 299–303, 1434–1442): non-vacuity witnesses for
  reduced-quaternion $\alpha$-meridional functions.

## Formalization notes

* Theorem 6 (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1406–1432) states that at every equilibrium
  $\vec x^{**}$ of a gradient system with a meridional $\alpha$-axial-hyperbolic harmonic potential
  $h$ in $\Lambda$ $(x_1 \ne 0, x_2 \ne 0)$, Kozlov's degree of instability (`instabilityDegree`)
  equals $1$ for any $\alpha$. Unconditional degeneracy ($\lambda_0 = 0$) holds without extra
  hypotheses (`meridional_gradient_equilibrium_isDegenerate`), whereas the remaining eigenvalues
  $\lambda_{1,2} = \pm \sqrt{(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2}$ both vanish
  whenever $\partial_{x_0} V_\rho = \partial_\rho V_\rho = 0$ at $\vec x^{**}$. In that
  higher-order case, `instabilityDegree` equals $0 \ne 1$, even for non-constant smooth potentials
  (`exists_meridional_equilibrium_instability_zero`, universal disproofs
  `not_theorem6_meridional_instability_always_one` and
  `not_theorem6_nonconstant_meridional_instability_always_one`). The sharp condition
  $(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2 \ne 0$ is proved in
  `meridional_gradient_equilibrium_instability_eq_one_iff` and
  `isAxialHyperbolicHarmonicPotential_meridional_instability_eq_one_iff`.
* Similarly, the $\alpha = 0$ harmonic meridional stagnation-point claim
  (`Bryukhov-arXiv-15Sep26-3D.tex` lines 1568–1570) asserts via Theorem 6 that every equilibrium
  $\vec x^{**}$ of a gradient system with harmonic velocity potential $h$
  (`IsHarmonicMeridionalSecondKind (gradient h) Λ`) has degree of instability $1$. At higher-order
  stagnation points where $\partial_{x_0} V_\rho = \partial_\rho V_\rho = 0$, all eigenvalues vanish
  (`instabilityDegree = 0`), as demonstrated by the non-constant axisymmetric harmonic polynomial
  `exists_harmonic_meridional_equilibrium_instability_zero` and refuted universally in
  `not_harmonic_meridional_instability_always_one`.
-/

public section
noncomputable section

open Matrix Polynomial Set
open scoped Topology

namespace Papers.arxiv_2412_19536

private def coordCLM {n : ℕ} (i : Fin n) : SpaceN n →L[ℝ] ℝ := EuclideanSpace.proj i

private def coord3CLM (i : Fin 3) : Vec3 →L[ℝ] ℝ := coordCLM i

private theorem partialDeriv_component_differentiableAt {n : ℕ} {f : SpaceN n → ℝ} {x : SpaceN n}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) : DifferentiableAt ℝ (partialDeriv i f) x :=
  (((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (EuclideanSpace.single i 1)))

/-! ### 1. Meridional Hessian Identification and Equilibrium Degeneracy -/

/-- Radial velocity component $(x_1 \partial_1 h + x_2 \partial_2 h) / \rho$ of a potential $h$. -/
def radialGradComp (h : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x) / cylRho x

/-- Unfolding lemma for `radialGradComp`. -/
theorem radialGradComp_def (h : Vec3 → ℝ) (x : Vec3) :
    radialGradComp h x = (x 1 * partialDeriv 1 h x + x 2 * partialDeriv 2 h x) / cylRho x := by
  rfl

/-- Axial-radial derivative $(x_1 \partial_0 \partial_1 h + x_2 \partial_0 \partial_2 h) / \rho$ of
a potential $h$. -/
def radialDeriv0GradComp (h : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (x 1 * partialDeriv 0 (partialDeriv 1 h) x + x 2 * partialDeriv 0 (partialDeriv 2 h) x) /
    cylRho x

/-- Unfolding lemma for `radialDeriv0GradComp`. -/
theorem radialDeriv0GradComp_def (h : Vec3 → ℝ) (x : Vec3) :
    radialDeriv0GradComp h x =
      (x 1 * partialDeriv 0 (partialDeriv 1 h) x + x 2 * partialDeriv 0 (partialDeriv 2 h) x) /
        cylRho x := by
  rfl

/-- Second radial derivative $(x_1^2 \partial_1^2 h + 2 x_1 x_2 \partial_1 \partial_2 h +
x_2^2 \partial_2^2 h) / \rho^2$ of $h$. -/
def radialDerivRhoGradComp (h : Vec3 → ℝ) (x : Vec3) : ℝ :=
  (x 1 ^ 2 * partialDeriv 1 (partialDeriv 1 h) x +
      2 * x 1 * x 2 * partialDeriv 1 (partialDeriv 2 h) x +
      x 2 ^ 2 * partialDeriv 2 (partialDeriv 2 h) x) /
    cylRho x ^ 2

/-- Unfolding lemma for `radialDerivRhoGradComp`. -/
theorem radialDerivRhoGradComp_def (h : Vec3 → ℝ) (x : Vec3) :
    radialDerivRhoGradComp h x =
      (x 1 ^ 2 * partialDeriv 1 (partialDeriv 1 h) x +
          2 * x 1 * x 2 * partialDeriv 1 (partialDeriv 2 h) x +
          x 2 ^ 2 * partialDeriv 2 (partialDeriv 2 h) x) /
        cylRho x ^ 2 := by
  rfl

/-- For any $C^2$ potential $h$ satisfying `IsAxialHyperbolicPotentialOn α h Λ` and
`IsMeridionalPotentialOn h Λ` on open $\Lambda \subset \{x \mid x_1 \ne 0 \land x_2 \ne 0\}$, the
Hessian matrix `hessianMatrix h x` (`= jacobianMatrix (gradient h) x`) equals
`meridionalJacobianMatrix`. -/
theorem meridional_gradient_hessian_eq_meridionalJacobianMatrix {α : ℝ} {h : Vec3 → ℝ}
    {Λ : Set Vec3} (hΛ : IsOpen Λ) (h_nz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0)
    (hh : ContDiffOn ℝ 2 h Λ) (hpde : IsAxialHyperbolicPotentialOn α h Λ)
    (hmer : IsMeridionalPotentialOn h Λ) {x : Vec3} (hx : x ∈ Λ) :
    hessianMatrix h x =
      meridionalJacobianMatrix α (x 1) (x 2) (radialGradComp h x)
        (radialDeriv0GradComp h x) (radialDerivRhoGradComp h x) := by
  have hx1_ne : x 1 ≠ 0 := (h_nz x hx).1
  have hx2_ne : x 2 ≠ 0 := (h_nz x hx).2
  have hρ_pos : 0 < cylRho x := (cylRho_pos_iff x).mpr (Or.inl hx1_ne)
  have hρ_ne : cylRho x ≠ 0 := hρ_pos.ne'
  have hρ_sq : cylRho x ^ 2 = x 1 ^ 2 + x 2 ^ 2 := cylRho_sq x
  have hcx : ContDiffAt ℝ 2 h x := hh.contDiffAt (hΛ.mem_nhds hx)
  have hd1 : DifferentiableAt ℝ (partialDeriv 1 h) x :=
    partialDeriv_component_differentiableAt hcx 1
  have hd2 : DifferentiableAt ℝ (partialDeriv 2 h) x :=
    partialDeriv_component_differentiableAt hcx 2
  have hsymm01 : partialDeriv 0 (partialDeriv 1 h) x = partialDeriv 1 (partialDeriv 0 h) x :=
    partialDeriv_comm hcx 0 1
  have hsymm02 : partialDeriv 0 (partialDeriv 2 h) x = partialDeriv 2 (partialDeriv 0 h) x :=
    partialDeriv_comm hcx 0 2
  have hsymm12 : partialDeriv 1 (partialDeriv 2 h) x = partialDeriv 2 (partialDeriv 1 h) x :=
    partialDeriv_comm hcx 1 2
  have hmer_x : x 2 * partialDeriv 1 h x - x 1 * partialDeriv 2 h x = 0 := hmer x hx
  have hmer_ev : (fun y : Vec3 ↦ y 2 * partialDeriv 1 h y - y 1 * partialDeriv 2 h y) =ᶠ[𝓝 x]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hΛ.mem_nhds hx] with y hy using hmer y hy
  have hmer_diff : ∀ i : Fin 3,
      partialDeriv i (fun y : Vec3 ↦ y 2 * partialDeriv 1 h y - y 1 * partialDeriv 2 h y) x =
        0 := fun i ↦ by
    rw [partialDeriv_congr_nhds i hmer_ev, partialDeriv_const]
  have hd2_1 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 2) x := (coord3CLM 2).differentiableAt
  have hd1_1 : DifferentiableAt ℝ (fun y : Vec3 ↦ y 1) x := (coord3CLM 1).differentiableAt
  have hmer_rw : ∀ i : Fin 3,
      partialDeriv i (fun y : Vec3 ↦ y 2 * partialDeriv 1 h y - y 1 * partialDeriv 2 h y) x =
        (partialDeriv i (fun y : Vec3 ↦ y 2) x * partialDeriv 1 h x +
          x 2 * partialDeriv i (partialDeriv 1 h) x) -
        (partialDeriv i (fun y : Vec3 ↦ y 1) x * partialDeriv 2 h x +
          x 1 * partialDeriv i (partialDeriv 2 h) x) := fun i ↦ by
    have hs := partialDeriv_sub i (hd2_1.mul hd1) (hd1_1.mul hd2)
    have hm1 := partialDeriv_mul i hd2_1 hd1
    have hm2 := partialDeriv_mul i hd1_1 hd2
    exact hs.trans (congrArg₂ (· - ·) hm1 hm2)
  have hmer0 := hmer_rw 0 |>.symm.trans (hmer_diff 0)
  rw [partialDeriv_coord_ne (by decide : (2 : Fin 3) ≠ 0),
    partialDeriv_coord_ne (by decide : (1 : Fin 3) ≠ 0)] at hmer0
  simp only [zero_mul, zero_add] at hmer0
  have hmer1 := hmer_rw 1 |>.symm.trans (hmer_diff 1)
  rw [partialDeriv_coord_ne (by decide : (2 : Fin 3) ≠ 1), partialDeriv_coord_same] at hmer1
  simp only [zero_mul, zero_add, one_mul] at hmer1
  have hmer2 := hmer_rw 2 |>.symm.trans (hmer_diff 2)
  rw [partialDeriv_coord_same, partialDeriv_coord_ne (by decide : (1 : Fin 3) ≠ 2)] at hmer2
  simp only [one_mul, zero_mul, zero_add] at hmer2
  let vr := radialGradComp h x
  let d₀vr := radialDeriv0GradComp h x
  let d₁vr := radialDerivRhoGradComp h x
  let ρ := cylRho x
  have hcoord_of_radial : ∀ (a b R : ℝ),
      R = (x 1 * a + x 2 * b) / ρ → x 2 * a - x 1 * b = 0 →
      a = R * (x 1 / ρ) ∧ b = R * (x 2 / ρ) := fun a b R hR hzero ↦ by
    have hsum : ρ * R = x 1 * a + x 2 * b := by rw [hR, mul_div_cancel₀ _ hρ_ne]
    refine ⟨mul_left_cancel₀ (pow_ne_zero 2 hρ_ne) ?_,
      mul_left_cancel₀ (pow_ne_zero 2 hρ_ne) ?_⟩
    · have h1 : x 1 * (ρ * R) = ρ ^ 2 * a := by rw [hsum, hρ_sq]; linear_combination -x 2 * hzero
      rw [← h1]; dsimp only [ρ]; field_simp [hρ_ne]
    · have h2 : x 2 * (ρ * R) = ρ ^ 2 * b := by rw [hsum, hρ_sq]; linear_combination x 1 * hzero
      rw [← h2]; dsimp only [ρ]; field_simp [hρ_ne]
  obtain ⟨hv1_raw, hv2_raw⟩ :=
    hcoord_of_radial (partialDeriv 1 h x) (partialDeriv 2 h x) vr rfl hmer_x
  have hv1 : partialDeriv 1 h x = (x 1 / ρ) * vr := by rw [hv1_raw, mul_comm]
  have hv2 : partialDeriv 2 h x = (x 2 / ρ) * vr := by rw [hv2_raw, mul_comm]
  obtain ⟨h01, h02⟩ := hcoord_of_radial (partialDeriv 0 (partialDeriv 1 h) x)
    (partialDeriv 0 (partialDeriv 2 h) x) d₀vr rfl hmer0
  have h11_rel : x 2 * partialDeriv 1 (partialDeriv 1 h) x -
      x 1 * partialDeriv 1 (partialDeriv 2 h) x = (x 2 / ρ) * vr := by rw [← hv2]; linarith
  have h22_rel : x 1 * partialDeriv 2 (partialDeriv 2 h) x -
      x 2 * partialDeriv 1 (partialDeriv 2 h) x = (x 1 / ρ) * vr := by
    rw [← hv1, hsymm12]; linarith
  have hρ_ne' : ρ ≠ 0 := hρ_ne
  have hρ_sq' : ρ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := hρ_sq
  have h12 : partialDeriv 1 (partialDeriv 2 h) x = (d₁vr - vr / ρ) * (x 1 * x 2 / ρ ^ 2) := by
    have h11_eq : partialDeriv 1 (partialDeriv 1 h) x =
        (x 1 * partialDeriv 1 (partialDeriv 2 h) x + (x 2 / ρ) * vr) / x 2 := by
      rw [eq_div_iff hx2_ne]; linarith
    have h22_eq : partialDeriv 2 (partialDeriv 2 h) x =
        (x 2 * partialDeriv 1 (partialDeriv 2 h) x + (x 1 / ρ) * vr) / x 1 := by
      rw [eq_div_iff hx1_ne]; linarith
    have hd1v : x 1 ^ 2 * partialDeriv 1 (partialDeriv 1 h) x +
        2 * x 1 * x 2 * partialDeriv 1 (partialDeriv 2 h) x +
        x 2 ^ 2 * partialDeriv 2 (partialDeriv 2 h) x = ρ ^ 2 * d₁vr := by
      dsimp only [d₁vr, radialDerivRhoGradComp, ρ]; field_simp [hρ_ne]
    rw [h11_eq, h22_eq] at hd1v
    have hmul := congr_arg (fun t ↦ x 1 * x 2 * t) hd1v
    have hsimp : x 1 * x 2 * (x 1 ^ 2 * ((x 1 * partialDeriv 1 (partialDeriv 2 h) x +
          x 2 / ρ * vr) / x 2) + 2 * x 1 * x 2 * partialDeriv 1 (partialDeriv 2 h) x +
          x 2 ^ 2 * ((x 2 * partialDeriv 1 (partialDeriv 2 h) x + x 1 / ρ * vr) / x 1)) =
        (x 1 ^ 2 + x 2 ^ 2) ^ 2 * partialDeriv 1 (partialDeriv 2 h) x +
          (x 1 ^ 2 + x 2 ^ 2) * (x 1 * x 2) * (vr / ρ) := by
      field_simp [hx1_ne, hx2_ne]; ring
    rw [hsimp, ← hρ_sq'] at hmul
    have hres : ρ ^ 4 * partialDeriv 1 (partialDeriv 2 h) x =
        ρ ^ 4 * ((d₁vr - vr / ρ) * (x 1 * x 2 / ρ ^ 2)) := by
      have hr : ρ ^ 4 * ((d₁vr - vr / ρ) * (x 1 * x 2 / ρ ^ 2)) =
          x 1 * x 2 * (ρ ^ 2 * d₁vr) - ρ ^ 2 * (x 1 * x 2) * (vr / ρ) := by
        field_simp [hρ_ne']
      rw [hr]; linarith [hmul]
    exact mul_left_cancel₀ (pow_ne_zero 4 hρ_ne') hres
  have hdiag_hess : ∀ (a b D : ℝ), b ≠ 0 → a * b = x 1 * x 2 →
      b * D - a * partialDeriv 1 (partialDeriv 2 h) x = (b / ρ) * vr →
      a ^ 2 + b ^ 2 = ρ ^ 2 →
      D = d₁vr * (a ^ 2 / ρ ^ 2) + (vr / ρ) * (b ^ 2 / ρ ^ 2) := fun a b D hb hxy hrel hab ↦ by
    have heq : b * ρ ^ 3 * D =
        b * ρ ^ 3 * (d₁vr * (a ^ 2 / ρ ^ 2) + (vr / ρ) * (b ^ 2 / ρ ^ 2)) := by
      have hl : b * ρ ^ 3 * D =
          ρ ^ 3 * (a * partialDeriv 1 (partialDeriv 2 h) x + (b / ρ) * vr) := by
        linear_combination ρ ^ 3 * hrel
      rw [hl, h12, hxy.symm]
      have hl2 : ρ ^ 3 * (a * ((d₁vr - vr / ρ) * (a * b / ρ ^ 2)) + b / ρ * vr) =
          b * ρ * (d₁vr * a ^ 2 + vr / ρ * (ρ ^ 2 - a ^ 2)) := by field_simp [hρ_ne']; ring
      have hr2 : b * ρ ^ 3 * (d₁vr * (a ^ 2 / ρ ^ 2) + vr / ρ * (b ^ 2 / ρ ^ 2)) =
          b * ρ * (d₁vr * a ^ 2 + vr / ρ * b ^ 2) := by field_simp [hρ_ne']
      rw [hl2, hr2, hab.symm]; ring
    exact mul_left_cancel₀ (mul_ne_zero hb (pow_ne_zero 3 hρ_ne')) heq
  have h11 : partialDeriv 1 (partialDeriv 1 h) x =
      d₁vr * (x 1 ^ 2 / ρ ^ 2) + (vr / ρ) * (x 2 ^ 2 / ρ ^ 2) :=
    hdiag_hess (x 1) (x 2) _ hx2_ne rfl h11_rel hρ_sq'.symm
  have h22 : partialDeriv 2 (partialDeriv 2 h) x =
      d₁vr * (x 2 ^ 2 / ρ ^ 2) + (vr / ρ) * (x 1 ^ 2 / ρ ^ 2) :=
    hdiag_hess (x 2) (x 1) _ hx1_ne (mul_comm _ _) h22_rel (by rw [add_comm]; exact hρ_sq'.symm)
  have hpde_x := hpde x hx
  rw [laplacian_vec3_eq_add_second_partialDeriv hcx, ← hρ_sq, hv1, hv2] at hpde_x
  change ρ ^ 2 * (partialDeriv 0 (partialDeriv 0 h) x + partialDeriv 1 (partialDeriv 1 h) x +
      partialDeriv 2 (partialDeriv 2 h) x) -
    α * (x 1 * (x 1 / ρ * vr) + x 2 * (x 2 / ρ * vr)) = 0 at hpde_x
  have h00 : partialDeriv 0 (partialDeriv 0 h) x = -d₁vr + (vr / ρ) * (α - 1) := by
    rw [h11, h22] at hpde_x
    have h12_sum : ρ ^ 2 * (d₁vr * (x 1 ^ 2 / ρ ^ 2) + vr / ρ * (x 2 ^ 2 / ρ ^ 2) +
        (d₁vr * (x 2 ^ 2 / ρ ^ 2) + vr / ρ * (x 1 ^ 2 / ρ ^ 2))) = ρ ^ 2 * d₁vr + ρ * vr := by
      field_simp [hρ_ne']; linear_combination (d₁vr * ρ + vr) * hρ_sq'.symm
    have hlin : x 1 * (x 1 / ρ * vr) + x 2 * (x 2 / ρ * vr) = ρ * vr := by
      have hmul' : ρ * (x 1 * (x 1 / ρ * vr) + x 2 * (x 2 / ρ * vr)) = ρ * (ρ * vr) := by
        field_simp [hρ_ne']; linear_combination vr * hρ_sq'.symm
      exact mul_left_cancel₀ hρ_ne' hmul'
    rw [hlin] at hpde_x
    have hmul : ρ ^ 2 * partialDeriv 0 (partialDeriv 0 h) x =
        ρ ^ 2 * (-d₁vr + (vr / ρ) * (α - 1)) := by
      have hr : ρ ^ 2 * (-d₁vr + (vr / ρ) * (α - 1)) =
          α * (ρ * vr) - (ρ ^ 2 * d₁vr + ρ * vr) := by
        field_simp [hρ_ne']; ring
      rw [hr]
      linear_combination hpde_x - h12_sum
    exact mul_left_cancel₀ (pow_ne_zero 2 hρ_ne') hmul
  ext l m; fin_cases l <;> fin_cases m <;>
    simp only [hessianMatrix_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    first | exact h00 | exact h11 | exact h22 | exact h01 | exact h02 | exact h12 |
      (rw [← hsymm01]; exact h01) | (rw [← hsymm02]; exact h02) | (rw [← hsymm12]; exact h12)

private theorem meridional_grad_eq_congr {V : Vec3 → Vec3} {h : Vec3 → ℝ} {Λ : Set Vec3}
    (hΛ : IsOpen Λ) (hgrad : ∀ y ∈ Λ, gradient h y = V y) {x : Vec3} (hxΛ : x ∈ Λ) :
    jacobianMatrix V x = hessianMatrix h x ∧
      radialGradComp h x = (x 1 * V x 1 + x 2 * V x 2) / cylRho x ∧
      radialDeriv0GradComp h x =
        (x 1 * partialDeriv 0 (fun y ↦ V y 1) x +
          x 2 * partialDeriv 0 (fun y ↦ V y 2) x) / cylRho x ∧
      radialDerivRhoGradComp h x =
        (x 1 ^ 2 * partialDeriv 1 (fun y ↦ V y 1) x +
            2 * x 1 * x 2 * partialDeriv 1 (fun y ↦ V y 2) x +
            x 2 ^ 2 * partialDeriv 2 (fun y ↦ V y 2) x) / cylRho x ^ 2 := by
  have hcomp_ev : ∀ l : Fin 3, (fun y ↦ V y l) =ᶠ[𝓝 x] partialDeriv l h := fun l ↦ by
    filter_upwards [hΛ.mem_nhds hxΛ] with y hy
    rw [← gradient_apply_eq_partialDeriv, hgrad y hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext l m
    rw [jacobianMatrix_apply, hessianMatrix_apply]
    exact partialDeriv_congr_nhds m (hcomp_ev l)
  · simp only [radialGradComp, ← gradient_apply_eq_partialDeriv, hgrad x hxΛ]
  · simp only [radialDeriv0GradComp,
      ← partialDeriv_congr_nhds 0 (hcomp_ev 1), ← partialDeriv_congr_nhds 0 (hcomp_ev 2)]
  · simp only [radialDerivRhoGradComp,
      ← partialDeriv_congr_nhds 1 (hcomp_ev 1), ← partialDeriv_congr_nhds 1 (hcomp_ev 2),
      ← partialDeriv_congr_nhds 2 (hcomp_ev 2)]

/-- Remark 12 (`Bryukhov-arXiv-15Sep26-3D.tex:1444-1451`): for any $\alpha$-meridional mapping of
the second kind $\vec V : \Lambda \to \mathbb{R}^3$ (`IsAlphaMeridionalSecondKind α V Λ`), its
Jacobian matrix $\mathbf{J}(\vec V)(x)$ at every $x \in \Lambda$ coincides with
`meridionalJacobianMatrix` evaluated at the radial component $V_\rho = (x_1 V_1 + x_2 V_2) / \rho$
and its derivatives $(\partial_{x_0} V_\rho, \partial_\rho V_\rho)$. -/
theorem isAlphaMeridionalSecondKind_jacobian_eq_meridionalJacobianMatrix {α : ℝ}
    {V : Vec3 → Vec3} {Λ : Set Vec3} (hV : IsAlphaMeridionalSecondKind α V Λ)
    {x : Vec3} (hx : x ∈ Λ) :
    let vr : ℝ := (x 1 * V x 1 + x 2 * V x 2) / cylRho x
    let d₀vr : ℝ :=
      (x 1 * partialDeriv 0 (fun y ↦ V y 1) x + x 2 * partialDeriv 0 (fun y ↦ V y 2) x) /
        cylRho x
    let d₁vr : ℝ :=
      (x 1 ^ 2 * partialDeriv 1 (fun y ↦ V y 1) x +
          2 * x 1 * x 2 * partialDeriv 1 (fun y ↦ V y 2) x +
          x 2 ^ 2 * partialDeriv 2 (fun y ↦ V y 2) x) /
        cylRho x ^ 2
    jacobianMatrix V x = meridionalJacobianMatrix α (x 1) (x 2) vr d₀vr d₁vr := by
  intro vr d₀vr d₁vr
  obtain ⟨h, hh, hgrad, hpde, hmer⟩ := exists_potential_of_isAlphaMeridionalSecondKind hV
  obtain ⟨_, hΛ, _, hnz, _, _, _⟩ := hV
  obtain ⟨hjac, hvr, hd₀vr, hd₁vr⟩ := meridional_grad_eq_congr hΛ hgrad hx
  rw [hjac, meridional_gradient_hessian_eq_meridionalJacobianMatrix hΛ hnz hh hpde hmer hx,
    hvr, hd₀vr, hd₁vr]

/-- Equilibrium degeneracy (Theorem 6, `Bryukhov-arXiv-15Sep26-3D.tex:1406-1432`, unconditional):
every equilibrium point of a gradient system with an $\alpha$-axial-hyperbolic harmonic velocity
potential $h$ satisfying $x_2 \partial_1 h = x_1 \partial_2 h$ on
$\Lambda \subset \{x \mid x_1 \ne 0 \land x_2 \ne 0\}$ is degenerate
($\det \mathbf{J}(\nabla h)(x) = 0$). -/
theorem meridional_gradient_equilibrium_isDegenerate {α : ℝ} {h : Vec3 → ℝ} {Λ : Set Vec3}
    (h_nz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) (hh : IsAxialHyperbolicHarmonicPotential α h Λ)
    (hmer : IsMeridionalPotentialOn h Λ) {x : Vec3} (hx : x ∈ equilibriaSetOn (gradient h) Λ) :
    IsDegenerateEquilibriumOn (gradient h) Λ x := by
  obtain ⟨_, hΛ, _, hρ, hcd, hpde⟩ := hh
  have hxΛ : x ∈ Λ := hx.1
  have hgrad0 : gradient h x = 0 := hx.2
  have hvr0 : radialGradComp h x = 0 := by
    have hp1 : partialDeriv 1 h x = 0 := by rw [← gradient_apply_eq_partialDeriv, hgrad0]; simp
    have hp2 : partialDeriv 2 h x = 0 := by rw [← gradient_apply_eq_partialDeriv, hgrad0]; simp
    simp [radialGradComp, hp1, hp2]
  have hhess := meridional_gradient_hessian_eq_meridionalJacobianMatrix hΛ h_nz hcd hpde hmer hxΛ
  have hρ_sq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by
    rw [← cylRho_sq]; exact sq_pos_of_pos (hρ x hxΛ)
  have hdet0 : (jacobianMatrix (gradient h) x).det = 0 := by
    change (hessianMatrix h x).det = 0
    rw [hhess]
    exact (meridionalJacobianMatrix_det_eq_zero_iff (α := α) (x₁ := x 1) (x₂ := x 2)
      (vr := radialGradComp h x) (d₀vr := radialDeriv0GradComp h x)
      (d₁vr := radialDerivRhoGradComp h x) hρ_sq_pos).mpr (Or.inl hvr0)
  have hgrad_cd : ContDiffAt ℝ 1 (gradient h) x :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.contDiffAt.comp x
      ((hcd.contDiffAt (hΛ.mem_nhds hxΛ)).fderiv_right (le_refl (1 + 1 : WithTop ℕ∞)))
  have hgrad_diff : DifferentiableAt ℝ (gradient h) x := hgrad_cd.differentiableAt one_ne_zero
  exact ⟨⟨hxΛ, hgrad0⟩, hgrad_diff, hdet0⟩

/-! ### 2. Sharp Instability-Degree Characterization -/

private theorem meridional_equilibrium_eigenvalues_and_counts {α : ℝ} {h : Vec3 → ℝ}
    {Λ : Set Vec3} (hΛ : IsOpen Λ) (h_nz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0)
    (hh : ContDiffOn ℝ 2 h Λ) (hpde : IsAxialHyperbolicPotentialOn α h Λ)
    (hmer : IsMeridionalPotentialOn h Λ) {x : Vec3} (hx : x ∈ equilibriaSetOn (gradient h) Λ) :
    let d₀vr := radialDeriv0GradComp h x
    let d₁vr := radialDerivRhoGradComp h x
    let r := Real.sqrt (d₀vr ^ 2 + d₁vr ^ 2)
    (jacobianMatrix (gradient h) x).charpoly.roots = {0, r, -r} ∧
      ((jacobianMatrix (gradient h) x).map (algebraMap ℝ ℂ)).charpoly.roots =
        {(0 : ℂ), (r : ℂ), (-r : ℂ)} ∧
      (d₀vr ^ 2 + d₁vr ^ 2 = 0 → instabilityDegree (gradient h) x = 0) ∧
      (d₀vr ^ 2 + d₁vr ^ 2 ≠ 0 → instabilityDegree (gradient h) x = 1) := by
  intro d₀vr d₁vr r
  have hxΛ : x ∈ Λ := hx.1
  have hgrad0 : gradient h x = 0 := hx.2
  have hvr0 : radialGradComp h x = 0 := by
    have hp1 : partialDeriv 1 h x = 0 := by rw [← gradient_apply_eq_partialDeriv, hgrad0]; simp
    have hp2 : partialDeriv 2 h x = 0 := by rw [← gradient_apply_eq_partialDeriv, hgrad0]; simp
    simp [radialGradComp, hp1, hp2]
  have hρ_sq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by
    have hx1 : x 1 ≠ 0 := (h_nz x hxΛ).1
    positivity
  have hhess := meridional_gradient_hessian_eq_meridionalJacobianMatrix hΛ h_nz hh hpde hmer hxΛ
  have hroots_raw := meridionalJacobianMatrix_charpoly_roots (α := α) (x₁ := x 1) (x₂ := x 2)
    (vr := 0) (d₀vr := d₀vr) (d₁vr := d₁vr) hρ_sq_pos
  have hl0 : meridionalEig0 (x 1) (x 2) 0 = 0 :=
    (zero_div (Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) :
      (0 : ℝ) / Real.sqrt (x 1 ^ 2 + x 2 ^ 2) = 0)
  have hdisc : meridionalDiscriminant α (x 1) (x 2) 0 d₀vr d₁vr = d₀vr ^ 2 + d₁vr ^ 2 := by
    change (α - 1) ^ 2 / 4 * (0 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) ^ 2 -
      (α - 1) * (0 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) * d₁vr + d₀vr ^ 2 + d₁vr ^ 2 =
      d₀vr ^ 2 + d₁vr ^ 2
    ring
  have hl1 : meridionalEig1 α (x 1) (x 2) 0 d₀vr d₁vr = r := by
    change (α - 1) / 2 * (0 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) +
      Real.sqrt (meridionalDiscriminant α (x 1) (x 2) 0 d₀vr d₁vr) = r
    rw [hdisc]; ring
  have hl2 : meridionalEig2 α (x 1) (x 2) 0 d₀vr d₁vr = -r := by
    change (α - 1) / 2 * (0 / Real.sqrt (x 1 ^ 2 + x 2 ^ 2)) -
      Real.sqrt (meridionalDiscriminant α (x 1) (x 2) 0 d₀vr d₁vr) = -r
    rw [hdisc]; ring
  have hcp : (jacobianMatrix (gradient h) x).charpoly =
      (X - C (0 : ℝ)) * (X - C r) * (X - C (-r)) := by
    change (hessianMatrix h x).charpoly = _
    rw [hhess, hvr0, hroots_raw.1, hl0, hl1, hl2]
  have hreal_roots : (jacobianMatrix (gradient h) x).charpoly.roots = {0, r, -r} := by
    change (hessianMatrix h x).charpoly.roots = _
    rw [hhess, hvr0, hroots_raw.2.1, hl0, hl1, hl2]
  have hcmap : ((jacobianMatrix (gradient h) x).map (algebraMap ℝ ℂ)).charpoly =
      (X - C (0 : ℂ)) * (X - C (r : ℂ)) * (X - C (-r : ℂ)) := by
    rw [Matrix.charpoly_map, hcp]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap, Complex.ofReal_zero, Complex.ofReal_neg]
  have hc_roots : ((jacobianMatrix (gradient h) x).map (algebraMap ℝ ℂ)).charpoly.roots =
      {(0 : ℂ), (r : ℂ), (-r : ℂ)} := by
    rw [hcmap, roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero (0 : ℂ))
        (X_sub_C_ne_zero (r : ℂ))) (X_sub_C_ne_zero (-r : ℂ))),
      roots_mul (mul_ne_zero (X_sub_C_ne_zero (0 : ℂ)) (X_sub_C_ne_zero (r : ℂ))),
      roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    rfl
  refine ⟨hreal_roots, hc_roots, fun h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hr0 : r = 0 := by simp [r, h0]
    simp only [instabilityDegree_def, hreal_roots, hr0, neg_zero]
    rw [show ({(0 : ℝ), (0 : ℝ), (0 : ℝ)} : Multiset ℝ) =
        (0 : ℝ) ::ₘ (0 : ℝ) ::ₘ (0 : ℝ) ::ₘ 0 from rfl]
    simp only [Multiset.countP_cons, Multiset.countP_zero]; norm_num
  · have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hne.symm)
    simp only [instabilityDegree_def, hreal_roots]
    rw [show ({(0 : ℝ), r, -r} : Multiset ℝ) = (0 : ℝ) ::ₘ r ::ₘ (-r) ::ₘ 0 from rfl]
    simp only [Multiset.countP_cons, Multiset.countP_zero]
    simp [hr_pos, hr_pos.le]

/-- Sharp repaired characterization (`Bryukhov-arXiv-15Sep26-3D.tex:1406-1432`, Theorem 6): at any
equilibrium $x$ of a meridional $\alpha$-axial-hyperbolic potential $h$ on open
$\Lambda \subset \{x \mid x_1 \ne 0 \land x_2 \ne 0\}$, `instabilityDegree` equals $1$ iff
$(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2 \ne 0$ (and otherwise equals $0$). -/
theorem meridional_gradient_equilibrium_instability_eq_one_iff {α : ℝ} {h : Vec3 → ℝ}
    {Λ : Set Vec3} (hΛ : IsOpen Λ) (h_nz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0)
    (hh : ContDiffOn ℝ 2 h Λ) (hpde : IsAxialHyperbolicPotentialOn α h Λ)
    (hmer : IsMeridionalPotentialOn h Λ) {x : Vec3} (hx : x ∈ equilibriaSetOn (gradient h) Λ) :
    instabilityDegree (gradient h) x = 1 ↔
      radialDeriv0GradComp h x ^ 2 + radialDerivRhoGradComp h x ^ 2 ≠ 0 := by
  obtain ⟨_, _, hz, hnz⟩ :=
    meridional_equilibrium_eigenvalues_and_counts hΛ h_nz hh hpde hmer hx
  refine ⟨fun hdeg h0 ↦ ?_, hnz⟩
  have hzero := hz h0
  omega

/-- Specialization of `meridional_gradient_equilibrium_instability_eq_one_iff` for an
$\alpha$-axial-hyperbolic harmonic potential (`IsAxialHyperbolicHarmonicPotential α h Λ` and
`IsMeridionalPotentialOn h Λ` on $\Lambda \subset \{x \mid x_1 \ne 0 \land x_2 \ne 0\}$). -/
theorem isAxialHyperbolicHarmonicPotential_meridional_instability_eq_one_iff
    {α : ℝ} {h : Vec3 → ℝ} {Λ : Set Vec3} (h_nz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0)
    (hh : IsAxialHyperbolicHarmonicPotential α h Λ) (hmer : IsMeridionalPotentialOn h Λ)
    {x : Vec3} (hx : x ∈ equilibriaSetOn (gradient h) Λ) :
    instabilityDegree (gradient h) x = 1 ↔
      radialDeriv0GradComp h x ^ 2 + radialDerivRhoGradComp h x ^ 2 ≠ 0 :=
  meridional_gradient_equilibrium_instability_eq_one_iff hh.2.1 h_nz hh.2.2.2.2.1
    hh.2.2.2.2.2 hmer hx

private theorem meridional_zero_eigenvalues_and_instability_of_potential {α : ℝ}
    {V : Vec3 → Vec3} {h : Vec3 → ℝ} {Λ : Set Vec3} (hΛ : IsOpen Λ)
    (h_nz : ∀ x ∈ Λ, x 1 ≠ 0 ∧ x 2 ≠ 0) (hh : ContDiffOn ℝ 2 h Λ)
    (hgrad : ∀ y ∈ Λ, gradient h y = V y) (hpde : IsAxialHyperbolicPotentialOn α h Λ)
    (hmer : IsMeridionalPotentialOn h Λ) {x : Vec3} (hx : x ∈ equilibriaSetOn V Λ)
    {d₀vr d₁vr : ℝ}
    (hd₀ : d₀vr =
      (x 1 * partialDeriv 0 (fun y ↦ V y 1) x +
        x 2 * partialDeriv 0 (fun y ↦ V y 2) x) / cylRho x)
    (hd₁ : d₁vr =
      (x 1 ^ 2 * partialDeriv 1 (fun y ↦ V y 1) x +
          2 * x 1 * x 2 * partialDeriv 1 (fun y ↦ V y 2) x +
          x 2 ^ 2 * partialDeriv 2 (fun y ↦ V y 2) x) / cylRho x ^ 2) :
    IsDegenerateEquilibriumOn V Λ x ∧
      (jacobianMatrix V x).charpoly.roots =
        {0, Real.sqrt (d₀vr ^ 2 + d₁vr ^ 2), -Real.sqrt (d₀vr ^ 2 + d₁vr ^ 2)} ∧
      ((jacobianMatrix V x).map (algebraMap ℝ ℂ)).charpoly.roots =
        {(0 : ℂ), (Real.sqrt (d₀vr ^ 2 + d₁vr ^ 2) : ℂ),
          (-Real.sqrt (d₀vr ^ 2 + d₁vr ^ 2) : ℂ)} ∧
      (instabilityDegree V x = 1 ↔ d₀vr ^ 2 + d₁vr ^ 2 ≠ 0) := by
  have hxΛ : x ∈ Λ := hx.1
  obtain ⟨hjac_hess, hvr, hd₀vr, hd₁vr⟩ := meridional_grad_eq_congr hΛ hgrad hxΛ
  have hjac : jacobianMatrix V x = jacobianMatrix (gradient h) x := hjac_hess
  have hx_grad : x ∈ equilibriaSetOn (gradient h) Λ := ⟨hxΛ, (hgrad x hxΛ).trans hx.2⟩
  have hvr0 : radialGradComp h x = 0 := by rw [hvr]; simp [hx.2]
  have hρ_sq_pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by
    have hx1 : x 1 ≠ 0 := (h_nz x hxΛ).1
    positivity
  have hdet0 : (jacobianMatrix V x).det = 0 := by
    rw [hjac_hess, meridional_gradient_hessian_eq_meridionalJacobianMatrix hΛ h_nz hh hpde hmer hxΛ,
      hvr0]
    exact (meridionalJacobianMatrix_det_eq_zero_iff (α := α) (x₁ := x 1) (x₂ := x 2)
      (vr := 0) (d₀vr := radialDeriv0GradComp h x)
      (d₁vr := radialDerivRhoGradComp h x) hρ_sq_pos).mpr (Or.inl rfl)
  have hgrad_cd : ContDiffAt ℝ 1 (gradient h) x :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.contDiffAt.comp x
      ((hh.contDiffAt (hΛ.mem_nhds hxΛ)).fderiv_right (le_refl (1 + 1 : WithTop ℕ∞)))
  have hV_diff : DifferentiableAt ℝ V x :=
    (hgrad_cd.differentiableAt one_ne_zero).congr_of_eventuallyEq
      (Filter.Eventually.mono (hΛ.mem_nhds hxΛ) fun y hy ↦ (hgrad y hy).symm)
  obtain ⟨hrr, hcr, hz, hnz_eig⟩ :=
    meridional_equilibrium_eigenvalues_and_counts hΛ h_nz hh hpde hmer hx_grad
  have hinst_eq : instabilityDegree V x = instabilityDegree (gradient h) x := by
    simp only [instabilityDegree_def, hjac]
  refine ⟨⟨hx, hV_diff, hdet0⟩, ?_, ?_, ?_⟩
  · rw [hjac, hrr, hd₀vr, hd₁vr, hd₀, hd₁]
  · rw [hjac, hcr, hd₀vr, hd₁vr, hd₀, hd₁]
  · rw [hinst_eq, hd₀, hd₁, ← hd₀vr, ← hd₁vr]
    refine ⟨fun hdeg h0 ↦ ?_, hnz_eig⟩
    have hzero := hz h0
    omega

/-- Remark 12 zero-locus spectrum and instability characterization
(`Bryukhov-arXiv-15Sep26-3D.tex:1444-1451`): at any zero $x$ of an $\alpha$-meridional mapping of
the second kind $\vec V$ on $\Lambda$, $x$ is a degenerate equilibrium with characteristic roots
$\{0, r, -r\}$ where $r = \sqrt{(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2}$, and
`instabilityDegree` equals $1$ iff $(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2 \ne 0$.
-/
theorem isAlphaMeridionalSecondKind_zero_eigenvalues_and_instability_iff {α : ℝ} {V : Vec3 → Vec3}
    {Λ : Set Vec3} (hV : IsAlphaMeridionalSecondKind α V Λ) {x : Vec3}
    (hx : x ∈ equilibriaSetOn V Λ) :
    let d₀vr : ℝ :=
      (x 1 * partialDeriv 0 (fun y ↦ V y 1) x + x 2 * partialDeriv 0 (fun y ↦ V y 2) x) /
        cylRho x
    let d₁vr : ℝ :=
      (x 1 ^ 2 * partialDeriv 1 (fun y ↦ V y 1) x +
          2 * x 1 * x 2 * partialDeriv 1 (fun y ↦ V y 2) x +
          x 2 ^ 2 * partialDeriv 2 (fun y ↦ V y 2) x) /
        cylRho x ^ 2
    let r := Real.sqrt (d₀vr ^ 2 + d₁vr ^ 2)
    IsDegenerateEquilibriumOn V Λ x ∧
      (jacobianMatrix V x).charpoly.roots = {0, r, -r} ∧
      ((jacobianMatrix V x).map (algebraMap ℝ ℂ)).charpoly.roots =
        {(0 : ℂ), (r : ℂ), (-r : ℂ)} ∧
      (instabilityDegree V x = 1 ↔ d₀vr ^ 2 + d₁vr ^ 2 ≠ 0) := by
  obtain ⟨h, hh, hgrad, hpde, hmer⟩ := exists_potential_of_isAlphaMeridionalSecondKind hV
  obtain ⟨_, hΛ, _, hnz, _, _, _⟩ := hV
  exact meridional_zero_eigenvalues_and_instability_of_potential hΛ hnz hh hgrad hpde hmer hx
    rfl rfl

/-- Zero-locus degeneracy, spectrum, and instability characterization for $\alpha = 0$ harmonic
meridional mappings of the second kind (`Bryukhov-arXiv-15Sep26-3D.tex:1455-1463,1568-1570`): at
any equilibrium $x$ of `IsHarmonicMeridionalSecondKind V Λ`, $x$ is degenerate with characteristic
roots $\{0, r, -r\}$ where $r = \sqrt{(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2}$, and
`instabilityDegree` equals $1$ iff $(\partial_{x_0} V_\rho)^2 + (\partial_\rho V_\rho)^2 \ne 0$.
-/
theorem isHarmonicMeridionalSecondKind_zero_eigenvalues_and_instability_iff {V : Vec3 → Vec3}
    {Λ : Set Vec3} (hV : IsHarmonicMeridionalSecondKind V Λ) {x : Vec3}
    (hx : x ∈ equilibriaSetOn V Λ) :
    let d₀vr : ℝ :=
      (x 1 * partialDeriv 0 (fun y ↦ V y 1) x + x 2 * partialDeriv 0 (fun y ↦ V y 2) x) / cylRho x
    let d₁vr : ℝ :=
      (x 1 ^ 2 * partialDeriv 1 (fun y ↦ V y 1) x +
          2 * x 1 * x 2 * partialDeriv 1 (fun y ↦ V y 2) x +
          x 2 ^ 2 * partialDeriv 2 (fun y ↦ V y 2) x) / cylRho x ^ 2
    let r := Real.sqrt (d₀vr ^ 2 + d₁vr ^ 2)
    IsDegenerateEquilibriumOn V Λ x ∧
      (jacobianMatrix V x).charpoly.roots = {0, r, -r} ∧
      ((jacobianMatrix V x).map (algebraMap ℝ ℂ)).charpoly.roots =
        {(0 : ℂ), (r : ℂ), (-r : ℂ)} ∧
      (instabilityDegree V x = 1 ↔ d₀vr ^ 2 + d₁vr ^ 2 ≠ 0) := by
  obtain ⟨h, hh, hgrad, hlap, hmer, _⟩ :=
    exists_harmonic_potential_of_isHarmonicMeridionalSecondKind hV
  obtain ⟨hΛ, _, hnz, _, _, _⟩ := hV
  have hpde : IsAxialHyperbolicPotentialOn 0 h Λ := fun y hy ↦ by rw [hlap y hy]; ring
  exact meridional_zero_eigenvalues_and_instability_of_potential hΛ hnz hh hgrad hpde hmer hx
    rfl rfl

/-! ### 3. Counterexample, Positive Witness, and Meridional Mapping Non-Vacuity Witnesses -/

private def openPosQuad3 : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}

private theorem openPosQuad3_props :
    IsOpen openPosQuad3 ∧ IsSimplyConnected openPosQuad3 ∧
      (∀ x ∈ openPosQuad3, x 1 ≠ 0 ∧ x 2 ≠ 0) ∧
      (∀ x ∈ openPosQuad3, 0 < cylRho x) := by
  have hopen : IsOpen openPosQuad3 :=
    (isOpen_lt continuous_const (coord3CLM 1).continuous).inter
      (isOpen_lt continuous_const (coord3CLM 2).continuous)
  have hconv : Convex ℝ openPosQuad3 := fun x hx y hy a b ha hb hab ↦ by
    have hpos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := fun hu hv ↦ by
      rcases ha.eq_or_lt with rfl | _ <;> nlinarith
    exact ⟨hpos hx.1 hy.1, hpos hx.2 hy.2⟩
  have hne : openPosQuad3.Nonempty := ⟨vec3 0 1 1, by simp [openPosQuad3]⟩
  have hsc : IsSimplyConnected openPosQuad3 := by
    let : ContractibleSpace openPosQuad3 := hconv.contractibleSpace hne
    exact SimplyConnectedSpace.ofContractible openPosQuad3
  exact ⟨hopen, hsc, fun x hx ↦ ⟨hx.1.ne', hx.2.ne'⟩,
    fun x hx ↦ (cylRho_pos_iff x).mpr (Or.inl hx.1.ne')⟩

private def radHarmPoly2 (x₀ s : ℝ) : ℝ :=
  16 * x₀ ^ 4 * s + 24 * x₀ ^ 2 * s * (2 - s) + 2 * s ^ 3 - 12 * s ^ 2 + 24 * s

private def counterexamplePot (x : Vec3) : ℝ :=
  radHarmPoly2 (x 0) (x 1 ^ 2 + x 2 ^ 2)

private theorem deriv_poly6_at_zero (a1 a2 a3 a4 a5 a6 : ℝ) {f : ℝ → ℝ}
    (hf : ∀ t, f t = f 0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3 + a4 * t ^ 4 + a5 * t ^ 5 +
      a6 * t ^ 6) : deriv f 0 = a1 := by
  have hk : ∀ (k : ℕ) (c : ℝ), 2 ≤ k → HasDerivAt (fun t : ℝ ↦ c * t ^ k) 0 0 := by
    intro k c hk2; simpa [Nat.sub_ne_zero_of_lt hk2] using (hasDerivAt_pow k (0 : ℝ)).const_mul c
  have hall := ((((((hasDerivAt_const 0 (f 0)).add ((hasDerivAt_id' (0 : ℝ)).const_mul a1)).add
    (hk 2 a2 (by decide))).add (hk 3 a3 (by decide))).add (hk 4 a4 (by decide))).add
    (hk 5 a5 (by decide))).add (hk 6 a6 (by decide))
  have hall' : HasDerivAt f (0 + a1 * 1 + 0 + 0 + 0 + 0 + 0) 0 :=
    hall.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ hf t)
  rw [hall'.deriv]; ring

private theorem line_deriv_eq_partialDeriv {f : Vec3 → ℝ} {i : Fin 3} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) :
    partialDeriv i f x = deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0 := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa only [one_smul] using
        (hasDerivAt_id' (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    exact hsm.const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  simpa only [Function.comp_def, partialDeriv_def] using (hfx.comp_hasDerivAt 0 hpath).deriv.symm

private theorem counterexamplePot_contDiff : ContDiff ℝ 3 counterexamplePot := by
  have c0 : ContDiff ℝ 3 (fun y : Vec3 ↦ coord3CLM 0 y) := (coord3CLM 0).contDiff
  have cs : ContDiff ℝ 3 (fun y : Vec3 ↦ coord3CLM 1 y ^ 2 + coord3CLM 2 y ^ 2) :=
    ((coord3CLM 1).contDiff.pow 2).add ((coord3CLM 2).contDiff.pow 2)
  exact (((((contDiff_const.mul (c0.pow 4)).mul cs).add
    (((contDiff_const.mul (c0.pow 2)).mul cs).mul (contDiff_const.sub cs))).add
    (contDiff_const.mul (cs.pow 3))).sub
    (contDiff_const.mul (cs.pow 2))).add (contDiff_const.mul cs)

private theorem counterexamplePot_partials :
    (∀ x, partialDeriv 0 counterexamplePot x =
      64 * x 0 ^ 3 * (x 1 ^ 2 + x 2 ^ 2) + 48 * x 0 * (x 1 ^ 2 + x 2 ^ 2) *
        (2 - (x 1 ^ 2 + x 2 ^ 2))) ∧
    (∀ x, partialDeriv 1 counterexamplePot x =
      2 * x 1 * (16 * x 0 ^ 4 + 48 * x 0 ^ 2 - 48 * x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2) +
        6 * (x 1 ^ 2 + x 2 ^ 2) ^ 2 - 24 * (x 1 ^ 2 + x 2 ^ 2) + 24)) ∧
    (∀ x, partialDeriv 2 counterexamplePot x =
      2 * x 2 * (16 * x 0 ^ 4 + 48 * x 0 ^ 2 - 48 * x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2) +
        6 * (x 1 ^ 2 + x 2 ^ 2) ^ 2 - 24 * (x 1 ^ 2 + x 2 ^ 2) + 24)) := by
  have hdiff : ∀ x, DifferentiableAt ℝ counterexamplePot x := fun x ↦
    counterexamplePot_contDiff.differentiable (by decide : (3 : WithTop ℕ∞) ≠ 0) x
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [line_deriv_eq_partialDeriv (hdiff x)]
    exact deriv_poly6_at_zero _ (96 * x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2) +
        24 * (x 1 ^ 2 + x 2 ^ 2) * (2 - (x 1 ^ 2 + x 2 ^ 2)))
      (64 * x 0 * (x 1 ^ 2 + x 2 ^ 2)) (16 * (x 1 ^ 2 + x 2 ^ 2)) 0 0 fun t ↦ by
      simp [counterexamplePot, radHarmPoly2]; ring
  · rw [line_deriv_eq_partialDeriv (hdiff x)]
    exact deriv_poly6_at_zero _
      (16 * x 0 ^ 4 + 48 * x 0 ^ 2 - 48 * x 0 ^ 2 * (3 * x 1 ^ 2 + x 2 ^ 2) +
        6 * (5 * x 1 ^ 4 + 6 * x 1 ^ 2 * x 2 ^ 2 + x 2 ^ 4) - 24 * (3 * x 1 ^ 2 + x 2 ^ 2) + 24)
      (4 * x 1 * (-24 * x 0 ^ 2 + 10 * x 1 ^ 2 + 6 * x 2 ^ 2 - 12))
      (-24 * x 0 ^ 2 + 30 * x 1 ^ 2 + 6 * x 2 ^ 2 - 12) (12 * x 1) 2 fun t ↦ by
      simp [counterexamplePot, radHarmPoly2]; ring
  · rw [line_deriv_eq_partialDeriv (hdiff x)]
    exact deriv_poly6_at_zero _
      (16 * x 0 ^ 4 + 48 * x 0 ^ 2 - 48 * x 0 ^ 2 * (x 1 ^ 2 + 3 * x 2 ^ 2) +
        6 * (x 1 ^ 4 + 6 * x 1 ^ 2 * x 2 ^ 2 + 5 * x 2 ^ 4) - 24 * (x 1 ^ 2 + 3 * x 2 ^ 2) + 24)
      (4 * x 2 * (-24 * x 0 ^ 2 + 6 * x 1 ^ 2 + 10 * x 2 ^ 2 - 12))
      (-24 * x 0 ^ 2 + 6 * x 1 ^ 2 + 30 * x 2 ^ 2 - 12) (12 * x 2) 2 fun t ↦ by
      simp [counterexamplePot, radHarmPoly2]; ring

/-- Counterexample showing non-constant potentials can have zero instability degree: there exist
$\alpha > 0$, a simply connected open domain $\Lambda \subset \{x \mid x_1 \ne 0 \land x_2 \ne 0\}$,
a non-constant $\alpha$-axial-hyperbolic harmonic potential $h$ satisfying
$x_2 \partial_1 h = x_1 \partial_2 h$, and an equilibrium $x^{**} \in \Lambda$ where
`instabilityDegree` equals $0 \ne 1$. -/
theorem exists_meridional_equilibrium_instability_zero :
    ∃ (α : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3) (x : Vec3),
      (∀ y ∈ Λ, y 1 ≠ 0 ∧ y 2 ≠ 0) ∧
      IsAxialHyperbolicHarmonicPotential α h Λ ∧
      IsMeridionalPotentialOn h Λ ∧
      (∃ y₁ ∈ Λ, ∃ y₂ ∈ Λ, h y₁ ≠ h y₂) ∧
      x ∈ equilibriaSetOn (gradient h) Λ ∧
      instabilityDegree (gradient h) x = 0 := by
  obtain ⟨hopen, hsc, hnz, hρ⟩ := openPosQuad3_props
  obtain ⟨hp0, hp1, hp2⟩ := counterexamplePot_partials
  have hcd2 : ContDiffOn ℝ 2 counterexamplePot openPosQuad3 :=
    (counterexamplePot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn
  have hd_diff : ∀ i : Fin 3, ∀ y : Vec3, DifferentiableAt ℝ (partialDeriv i counterexamplePot) y :=
    fun i y ↦ partialDeriv_component_differentiableAt
      ((counterexamplePot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt) i
  have h00 : ∀ y : Vec3, partialDeriv 0 (partialDeriv 0 counterexamplePot) y =
      192 * y 0 ^ 2 * (y 1 ^ 2 + y 2 ^ 2) + 48 * (y 1 ^ 2 + y 2 ^ 2) *
        (2 - (y 1 ^ 2 + y 2 ^ 2)) := fun y ↦ by
    rw [line_deriv_eq_partialDeriv (hd_diff 0 y)]; simp_rw [hp0]
    exact deriv_poly6_at_zero _ (192 * y 0 * (y 1 ^ 2 + y 2 ^ 2)) (64 * (y 1 ^ 2 + y 2 ^ 2))
      0 0 0 fun t ↦ by simp; ring
  have h11 : ∀ y : Vec3, partialDeriv 1 (partialDeriv 1 counterexamplePot) y =
      2 * (16 * y 0 ^ 4 + 48 * y 0 ^ 2 - 48 * y 0 ^ 2 * (y 1 ^ 2 + y 2 ^ 2) +
        6 * (y 1 ^ 2 + y 2 ^ 2) ^ 2 - 24 * (y 1 ^ 2 + y 2 ^ 2) + 24) +
      4 * y 1 ^ 2 * (-48 * y 0 ^ 2 + 12 * (y 1 ^ 2 + y 2 ^ 2) - 24) := fun y ↦ by
    rw [line_deriv_eq_partialDeriv (hd_diff 1 y)]; simp_rw [hp1]
    exact deriv_poly6_at_zero _ (12 * y 1 * (-24 * y 0 ^ 2 + 10 * y 1 ^ 2 + 6 * y 2 ^ 2 - 12))
      (2 * (-48 * y 0 ^ 2 + 60 * y 1 ^ 2 + 12 * y 2 ^ 2 - 24)) (60 * y 1) 12 0 fun t ↦ by
      simp; ring
  have h22 : ∀ y : Vec3, partialDeriv 2 (partialDeriv 2 counterexamplePot) y =
      2 * (16 * y 0 ^ 4 + 48 * y 0 ^ 2 - 48 * y 0 ^ 2 * (y 1 ^ 2 + y 2 ^ 2) +
        6 * (y 1 ^ 2 + y 2 ^ 2) ^ 2 - 24 * (y 1 ^ 2 + y 2 ^ 2) + 24) +
      4 * y 2 ^ 2 * (-48 * y 0 ^ 2 + 12 * (y 1 ^ 2 + y 2 ^ 2) - 24) := fun y ↦ by
    rw [line_deriv_eq_partialDeriv (hd_diff 2 y)]; simp_rw [hp2]
    exact deriv_poly6_at_zero _ (12 * y 2 * (-24 * y 0 ^ 2 + 6 * y 1 ^ 2 + 10 * y 2 ^ 2 - 12))
      (2 * (-48 * y 0 ^ 2 + 12 * y 1 ^ 2 + 60 * y 2 ^ 2 - 24)) (60 * y 2) 12 0 fun t ↦ by
      simp; ring
  have hpde : IsAxialHyperbolicPotentialOn 2 counterexamplePot openPosQuad3 := fun y _ ↦ by
    have hcy : ContDiffAt ℝ 2 counterexamplePot y :=
      (counterexamplePot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
    rw [laplacian_vec3_eq_add_second_partialDeriv hcy, h00 y, h11 y, h22 y, hp1 y, hp2 y]; ring
  have hmer : IsMeridionalPotentialOn counterexamplePot openPosQuad3 := fun y _ ↦ by
    rw [hp1 y, hp2 y]; ring
  let xstar : Vec3 := vec3 0 1 1
  have hx_mem : xstar ∈ openPosQuad3 := by simp [openPosQuad3, xstar]
  have hx_grad : gradient counterexamplePot xstar = 0 := by
    apply ext_vec3 <;> rw [gradient_apply_eq_partialDeriv]
    · rw [hp0]; simp [xstar]
    · rw [hp1]; simp [xstar]; norm_num
    · rw [hp2]; simp [xstar]; norm_num
  have h01_x : partialDeriv 0 (partialDeriv 1 counterexamplePot) xstar = 0 := by
    rw [line_deriv_eq_partialDeriv (hd_diff 1 xstar)]; simp_rw [hp1]
    exact deriv_poly6_at_zero 0 (-96) 0 32 0 0 fun t ↦ by simp [xstar]; ring
  have h02_x : partialDeriv 0 (partialDeriv 2 counterexamplePot) xstar = 0 := by
    rw [line_deriv_eq_partialDeriv (hd_diff 2 xstar)]; simp_rw [hp2]
    exact deriv_poly6_at_zero 0 (-96) 0 32 0 0 fun t ↦ by simp [xstar]; ring
  have h12_x : partialDeriv 1 (partialDeriv 2 counterexamplePot) xstar = 0 := by
    rw [line_deriv_eq_partialDeriv (hd_diff 2 xstar)]; simp_rw [hp2]
    exact deriv_poly6_at_zero 0 48 48 12 0 0 fun t ↦ by simp [xstar]; ring
  have hd0vr : radialDeriv0GradComp counterexamplePot xstar = 0 := by
    simp [radialDeriv0GradComp, h01_x, h02_x]
  have hd1vr : radialDerivRhoGradComp counterexamplePot xstar = 0 := by
    have h11_x : partialDeriv 1 (partialDeriv 1 counterexamplePot) xstar = 0 := by
      rw [h11]; norm_num [xstar]
    have h22_x : partialDeriv 2 (partialDeriv 2 counterexamplePot) xstar = 0 := by
      rw [h22]; norm_num [xstar]
    simp [radialDerivRhoGradComp, h11_x, h12_x, h22_x]
  obtain ⟨_, _, hz, _⟩ := meridional_equilibrium_eigenvalues_and_counts hopen hnz hcd2 hpde hmer
    ⟨hx_mem, hx_grad⟩
  have hdeg := hz (by simp [hd0vr, hd1vr])
  refine ⟨2, counterexamplePot, openPosQuad3, xstar, hnz,
    ⟨by norm_num, hopen, hsc, hρ, hcd2, hpde⟩, hmer,
    ⟨xstar, hx_mem, vec3 1 1 1, by simp [openPosQuad3], by
      simp [xstar, counterexamplePot, radHarmPoly2]; norm_num⟩,
    ⟨hx_mem, hx_grad⟩, hdeg⟩

/-- Explicit universal-negation disproof of Theorem 6 (`Bryukhov-arXiv-15Sep26-3D.tex:1406-1432`):
under all standing and local hypotheses (`x₁ ≠ 0`, `x₂ ≠ 0`, `α > 0`, simply connected open
domain `Λ`, `C²` potential `h` solving the `α`-axial-hyperbolic PDE and `x₂ ∂₁ h = x₁ ∂₂ h`, and
nonempty equilibrium set), not every equilibrium in `Λ` has `instabilityDegree = 1` (proved under
standard Lean axioms only). -/
theorem not_theorem6_meridional_instability_always_one :
    ¬ ∀ (α : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3),
      (∀ y ∈ Λ, y 1 ≠ 0 ∧ y 2 ≠ 0) →
      IsAxialHyperbolicHarmonicPotential α h Λ →
      IsMeridionalPotentialOn h Λ →
      (equilibriaSetOn (gradient h) Λ).Nonempty →
      ∀ x ∈ equilibriaSetOn (gradient h) Λ,
        instabilityDegree (gradient h) x = 1 := by
  intro H
  obtain ⟨α, h, Λ, x, hnz, hh, hmer, _, hx, hdeg⟩ :=
    exists_meridional_equilibrium_instability_zero
  have h1 := H α h Λ hnz hh hmer ⟨x, hx⟩ x hx
  omega

/-- Explicit universal-negation disproof of Theorem 6 (`Bryukhov-arXiv-15Sep26-3D.tex:1406-1432`)
even with an explicit non-constancy hypothesis `(∃ y₁ ∈ Λ, ∃ y₂ ∈ Λ, h y₁ ≠ h y₂)` (proved under
standard Lean axioms only). -/
theorem not_theorem6_nonconstant_meridional_instability_always_one :
    ¬ ∀ (α : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3),
      (∀ y ∈ Λ, y 1 ≠ 0 ∧ y 2 ≠ 0) →
      IsAxialHyperbolicHarmonicPotential α h Λ →
      IsMeridionalPotentialOn h Λ →
      (∃ y₁ ∈ Λ, ∃ y₂ ∈ Λ, h y₁ ≠ h y₂) →
      (equilibriaSetOn (gradient h) Λ).Nonempty →
      ∀ x ∈ equilibriaSetOn (gradient h) Λ,
        instabilityDegree (gradient h) x = 1 := by
  intro H
  obtain ⟨α, h, Λ, x, hnz, hh, hmer, hnc, hx, hdeg⟩ :=
    exists_meridional_equilibrium_instability_zero
  have h1 := H α h Λ hnz hh hmer hnc ⟨x, hx⟩ x hx
  omega

private def witnessPot (x : Vec3) : ℝ :=
  4 * x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2) - (x 1 ^ 2 + x 2 ^ 2) ^ 2 + 4 * (x 1 ^ 2 + x 2 ^ 2)

private theorem witnessPot_contDiff : ContDiff ℝ 3 witnessPot := by
  have c0 : ContDiff ℝ 3 (fun y : Vec3 ↦ coord3CLM 0 y) := (coord3CLM 0).contDiff
  have c1 : ContDiff ℝ 3 (fun y : Vec3 ↦ coord3CLM 1 y) := (coord3CLM 1).contDiff
  have c2 : ContDiff ℝ 3 (fun y : Vec3 ↦ coord3CLM 2 y) := (coord3CLM 2).contDiff
  have cs : ContDiff ℝ 3 (fun y : Vec3 ↦ coord3CLM 1 y ^ 2 + coord3CLM 2 y ^ 2) :=
    (c1.pow 2).add (c2.pow 2)
  exact (((contDiff_const.mul (c0.pow 2)).mul cs).sub (cs.pow 2)).add (contDiff_const.mul cs)

private theorem witnessPot_props :
    (∀ y : Vec3, partialDeriv 0 witnessPot y = 8 * y 0 * (y 1 ^ 2 + y 2 ^ 2)) ∧
      (∀ y : Vec3, partialDeriv 1 witnessPot y =
        4 * y 1 * (2 * y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2) + 2)) ∧
      (∀ y : Vec3, partialDeriv 2 witnessPot y =
        4 * y 2 * (2 * y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2) + 2)) ∧
      (∀ y : Vec3, partialDeriv 1 (partialDeriv 1 witnessPot) y =
        4 * (2 * y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2) + 2) - 8 * y 1 ^ 2) ∧
      (∀ y : Vec3, partialDeriv 2 (partialDeriv 2 witnessPot) y =
        4 * (2 * y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2) + 2) - 8 * y 2 ^ 2) ∧
      (∀ y : Vec3, partialDeriv 1 (partialDeriv 2 witnessPot) y = -8 * y 1 * y 2) ∧
      IsAxialHyperbolicPotentialOn 2 witnessPot openPosQuad3 ∧
      IsMeridionalPotentialOn witnessPot openPosQuad3 := by
  have hdiff : ∀ y, DifferentiableAt ℝ witnessPot y := fun y ↦
    witnessPot_contDiff.differentiable (by decide : (3 : WithTop ℕ∞) ≠ 0) y
  have hp0 : ∀ y : Vec3, partialDeriv 0 witnessPot y = 8 * y 0 * (y 1 ^ 2 + y 2 ^ 2) := fun y ↦ by
    rw [line_deriv_eq_partialDeriv (hdiff y)]
    exact deriv_poly6_at_zero _ (4 * (y 1 ^ 2 + y 2 ^ 2)) 0 0 0 0 fun t ↦ by
      simp [witnessPot]; ring
  have hp1 : ∀ y : Vec3, partialDeriv 1 witnessPot y =
      4 * y 1 * (2 * y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2) + 2) := fun y ↦ by
    rw [line_deriv_eq_partialDeriv (hdiff y)]
    exact deriv_poly6_at_zero _ (4 * y 0 ^ 2 - 2 * (3 * y 1 ^ 2 + y 2 ^ 2) + 4) (-4 * y 1)
      (-1) 0 0 fun t ↦ by simp [witnessPot]; ring
  have hp2 : ∀ y : Vec3, partialDeriv 2 witnessPot y =
      4 * y 2 * (2 * y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2) + 2) := fun y ↦ by
    rw [line_deriv_eq_partialDeriv (hdiff y)]
    exact deriv_poly6_at_zero _ (4 * y 0 ^ 2 - 2 * (y 1 ^ 2 + 3 * y 2 ^ 2) + 4) (-4 * y 2)
      (-1) 0 0 fun t ↦ by simp [witnessPot]; ring
  have hd_diff : ∀ i : Fin 3, ∀ y : Vec3, DifferentiableAt ℝ (partialDeriv i witnessPot) y :=
    fun i y ↦ partialDeriv_component_differentiableAt
      ((witnessPot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt) i
  have h00 : ∀ y : Vec3, partialDeriv 0 (partialDeriv 0 witnessPot) y =
      8 * (y 1 ^ 2 + y 2 ^ 2) := fun y ↦ by
    rw [line_deriv_eq_partialDeriv (hd_diff 0 y)]; simp_rw [hp0]
    exact deriv_poly6_at_zero _ 0 0 0 0 0 fun t ↦ by simp; ring
  have h11 : ∀ y : Vec3, partialDeriv 1 (partialDeriv 1 witnessPot) y =
      4 * (2 * y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2) + 2) - 8 * y 1 ^ 2 := fun y ↦ by
    rw [line_deriv_eq_partialDeriv (hd_diff 1 y)]; simp_rw [hp1]
    exact deriv_poly6_at_zero _ (-12 * y 1) (-4) 0 0 0 fun t ↦ by simp; ring
  have h22 : ∀ y : Vec3, partialDeriv 2 (partialDeriv 2 witnessPot) y =
      4 * (2 * y 0 ^ 2 - (y 1 ^ 2 + y 2 ^ 2) + 2) - 8 * y 2 ^ 2 := fun y ↦ by
    rw [line_deriv_eq_partialDeriv (hd_diff 2 y)]; simp_rw [hp2]
    exact deriv_poly6_at_zero _ (-12 * y 2) (-4) 0 0 0 fun t ↦ by simp; ring
  have h12_x : ∀ y : Vec3, partialDeriv 1 (partialDeriv 2 witnessPot) y = -8 * y 1 * y 2 :=
    fun y ↦ by
      rw [line_deriv_eq_partialDeriv (hd_diff 2 y)]; simp_rw [hp2]
      exact deriv_poly6_at_zero _ (-4 * y 2) 0 0 0 0 fun t ↦ by simp; ring
  have hpde : IsAxialHyperbolicPotentialOn 2 witnessPot openPosQuad3 := fun y _ ↦ by
    have hcy : ContDiffAt ℝ 2 witnessPot y :=
      (witnessPot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
    rw [laplacian_vec3_eq_add_second_partialDeriv hcy, h00 y, h11 y, h22 y, hp1 y, hp2 y]; ring
  have hmer : IsMeridionalPotentialOn witnessPot openPosQuad3 := fun y _ ↦ by
    rw [hp1 y, hp2 y]; ring
  exact ⟨hp0, hp1, hp2, h11, h22, h12_x, hpde, hmer⟩

/-- Non-vacuity positive witness for the sharp equilibrium characterization: there exist
$\alpha > 0$, a simply connected open domain $\Lambda \subset \{x \mid x_1 \ne 0 \land x_2 \ne 0\}$,
a meridional $\alpha$-axial-hyperbolic harmonic potential $h$, and an equilibrium
$x^{**} \in \Lambda$ where `instabilityDegree` equals $1$. -/
theorem exists_meridional_equilibrium_instability_one :
    ∃ (α : ℝ) (h : Vec3 → ℝ) (Λ : Set Vec3) (x : Vec3),
      (∀ y ∈ Λ, y 1 ≠ 0 ∧ y 2 ≠ 0) ∧
      IsAxialHyperbolicHarmonicPotential α h Λ ∧
      IsMeridionalPotentialOn h Λ ∧
      x ∈ equilibriaSetOn (gradient h) Λ ∧
      instabilityDegree (gradient h) x = 1 := by
  obtain ⟨hopen, hsc, hnz, hρ⟩ := openPosQuad3_props
  obtain ⟨hp0, hp1, hp2, h11, h22, h12_x, hpde, hmer⟩ := witnessPot_props
  have hcd2 : ContDiffOn ℝ 2 witnessPot openPosQuad3 :=
    (witnessPot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn
  let xstar : Vec3 := vec3 0 1 1
  have hx_mem : xstar ∈ openPosQuad3 := by simp [openPosQuad3, xstar]
  have hx_grad : gradient witnessPot xstar = 0 := by
    apply ext_vec3 <;> rw [gradient_apply_eq_partialDeriv]
    · rw [hp0]; simp [xstar]
    · rw [hp1]; simp [xstar]; norm_num
    · rw [hp2]; simp [xstar]; norm_num
  have hd1vr_ne : radialDerivRhoGradComp witnessPot xstar ≠ 0 := by
    have hρ_sq : cylRho xstar ^ 2 = 2 := by rw [cylRho_sq]; simp [xstar]; norm_num
    rw [radialDerivRhoGradComp, h11, h22, h12_x, hρ_sq]; simp [xstar]; norm_num
  have hsum_ne : radialDeriv0GradComp witnessPot xstar ^ 2 +
      radialDerivRhoGradComp witnessPot xstar ^ 2 ≠ 0 := by positivity
  have hdeg :=
    (meridional_gradient_equilibrium_instability_eq_one_iff hopen hnz hcd2 hpde hmer
      ⟨hx_mem, hx_grad⟩).mpr hsum_ne
  exact ⟨2, witnessPot, openPosQuad3, xstar, hnz, ⟨by norm_num, hopen, hsc, hρ, hcd2, hpde⟩,
    hmer, ⟨hx_mem, hx_grad⟩, hdeg⟩

/-- Non-vacuity witness for $C^1$ 3D $\alpha$-meridional and harmonic meridional mappings/functions
of the first and second kinds on the simply connected open quadrant $\{x \mid x_1 > 0 \land
x_2 > 0\}$: both the $\alpha = 2$ potential gradient `gradient witnessPot` and the harmonic
gradient $\nabla (2 x_0^2 - x_1^2 - x_2^2)$ are nontrivial at $(1, 1, 1)$ and satisfy the
respective first-kind, second-kind, and reduced-quaternion definitions. -/
theorem nonvacuity_meridional_mappings_witness :
    let Λ : Set Vec3 := {x : Vec3 | 0 < x 1 ∧ 0 < x 2}
    let V := gradient fun x : Vec3 ↦
      4 * x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2) - (x 1 ^ 2 + x 2 ^ 2) ^ 2 + 4 * (x 1 ^ 2 + x 2 ^ 2)
    let V₀ := gradient fun x : Vec3 ↦ 2 * x 0 ^ 2 - (x 1 ^ 2 + x 2 ^ 2)
    V (vec3 1 1 1) ≠ 0 ∧ V₀ (vec3 1 1 1) ≠ 0 ∧
      IsAlphaMeridionalSecondKind 2 V Λ ∧ IsAlphaMeridionalFirstKind 2 (conjField3 V) Λ ∧
      IsAlphaMeridionalFuncSecondKind 2 (fun x ↦ reducedQuat (V x)) Λ ∧
      IsAlphaMeridionalFuncFirstKind 2 (fun x ↦ reducedQuat (conjField3 V x)) Λ ∧
      IsHarmonicMeridionalSecondKind V₀ Λ ∧ IsHarmonicMeridionalFirstKind (conjField3 V₀) Λ := by
  intro Λ V V₀
  obtain ⟨hopen, hsc, hnz, hρ⟩ := openPosQuad3_props
  obtain ⟨hp0, _, _, _, _, _, hpde, hmer⟩ := witnessPot_props
  have hcd2 : ContDiffOn ℝ 2 witnessPot openPosQuad3 :=
    (witnessPot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn
  have hV_cd : ContDiffOn ℝ 1 V Λ := fun x _ ↦
    ((witnessPot_contDiff.contDiffAt (x := x)).gradient_right
      (by decide : (1 : WithTop ℕ∞) + 1 ≤ 3)).contDiffWithinAt
  have hV_ne : V (vec3 1 1 1) ≠ 0 := fun h0 ↦ by
    have h : partialDeriv 0 witnessPot (vec3 1 1 1) = 0 := by
      rw [← gradient_apply_eq_partialDeriv]; exact congr_arg (· 0) h0
    rw [hp0] at h; norm_num at h
  have hcyl : IsCylLayeredPotentialFieldOn 2 V Λ := fun x hx ↦ by
    have hcx := hcd2.contDiffAt (hopen.mem_nhds hx)
    have hne : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by rw [← cylRho_sq]; exact pow_ne_zero 2 (hρ x hx).ne'
    have hmul : (x 1 ^ 2 + x 2 ^ 2) * (div3 V x -
        2 * (x 1 / cylRho x ^ 2 * V x 1 + x 2 / cylRho x ^ 2 * V x 2)) = 0 := by
      have hV_eq : V = gradient witnessPot := rfl
      rw [hV_eq, div3_gradient_eq_laplacian hcx, gradient_apply_eq_partialDeriv,
        gradient_apply_eq_partialDeriv, cylRho_sq]
      field_simp [hne]; linarith [hpde x hx]
    exact ⟨(mul_eq_zero.mp hmul).resolve_left hne, curl3_gradient_eq_zero hcx⟩
  have hA2 : IsAlphaMeridionalSecondKind 2 V Λ :=
    (isAlphaMeridionalSecondKind_iff_isCylLayeredPotentialFieldOn 2 V Λ).mpr
      ⟨by norm_num, hopen, hsc, hnz, hV_cd, hcyl, fun x hx ↦ by
        change x 2 * gradient witnessPot x 1 = x 1 * gradient witnessPot x 2
        rw [gradient_apply_eq_partialDeriv, gradient_apply_eq_partialDeriv]
        exact sub_eq_zero.mp (hmer x hx)⟩
  have hA1 := (isAlphaMeridionalSecondKind_iff_firstKind_conjField3 2 V Λ).mp hA2
  let h₀ : Vec3 → ℝ := fun x ↦ 2 * x 0 ^ 2 - (x 1 ^ 2 + x 2 ^ 2)
  have h₀_cd : ContDiff ℝ 3 h₀ :=
    (contDiff_const.mul ((coord3CLM 0).contDiff.pow 2)).sub
      (((coord3CLM 1).contDiff.pow 2).add ((coord3CLM 2).contDiff.pow 2))
  have h₀_d : ∀ y, DifferentiableAt ℝ h₀ y :=
    h₀_cd.differentiable (by decide : (3 : WithTop ℕ∞) ≠ 0)
  have q0 : partialDeriv 0 h₀ = fun y ↦ 4 * y 0 := funext fun y ↦ by
    rw [line_deriv_eq_partialDeriv (h₀_d y)]
    exact deriv_poly6_at_zero (4 * y 0) 2 0 0 0 0 fun t ↦ by simp [h₀]; ring
  have q1 : partialDeriv 1 h₀ = fun y ↦ -2 * y 1 := funext fun y ↦ by
    rw [line_deriv_eq_partialDeriv (h₀_d y)]
    exact deriv_poly6_at_zero (-2 * y 1) (-1) 0 0 0 0 fun t ↦ by simp [h₀]; ring
  have q2 : partialDeriv 2 h₀ = fun y ↦ -2 * y 2 := funext fun y ↦ by
    rw [line_deriv_eq_partialDeriv (h₀_d y)]
    exact deriv_poly6_at_zero (-2 * y 2) (-1) 0 0 0 0 fun t ↦ by simp [h₀]; ring
  have hV₀_ne : V₀ (vec3 1 1 1) ≠ 0 := fun h0 ↦ by
    have h : partialDeriv 0 h₀ (vec3 1 1 1) = 0 := by
      rw [← gradient_apply_eq_partialDeriv]; exact congr_arg (· 0) h0
    rw [congrFun q0 _] at h; norm_num at h
  have hH2 : IsHarmonicMeridionalSecondKind V₀ Λ :=
    isHarmonicMeridionalSecondKind_of_harmonic_potential hopen hsc hnz
      (h₀_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn
      (fun y _ ↦ by
        have hd_c : ∀ i : Fin 3, DifferentiableAt ℝ (fun z : Vec3 ↦ z i) y :=
          fun i ↦ (coord3CLM i).differentiableAt
        rw [laplacian_vec3_eq_add_second_partialDeriv
          ((h₀_cd.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt),
          q0, q1, q2, partialDeriv_const_mul 0 4 (hd_c 0), partialDeriv_coord_same,
          partialDeriv_const_mul 1 (-2) (hd_c 1), partialDeriv_coord_same,
          partialDeriv_const_mul 2 (-2) (hd_c 2), partialDeriv_coord_same]
        ring)
      (fun y _ ↦ by rw [congrFun q1 y, congrFun q2 y]; ring)
  exact ⟨hV_ne, hV₀_ne, hA2, hA1,
    ⟨fun _ _ ↦ reducedQuat_imK _, by simpa only [vec3OfQuat_reducedQuat] using hA2⟩,
    ⟨fun _ _ ↦ reducedQuat_imK _, by simpa only [vec3OfQuat_reducedQuat] using hA1⟩,
    hH2, (isHarmonicMeridionalSecondKind_iff_firstKind_conjField3 V₀ Λ).mp hH2⟩

/-! ### 4. Harmonic ($\alpha = 0$) Meridional Polynomial Counterexample -/

private def harmPoly2 (u s : ℝ) : ℝ :=
  15 * (2 * u ^ 2 - s) + 5 * (8 * u ^ 4 - 24 * u ^ 2 * s + 3 * s ^ 2) +
    (16 * u ^ 6 - 120 * u ^ 4 * s + 90 * u ^ 2 * s ^ 2 - 5 * s ^ 3)

private def harmPoly2Du (u s : ℝ) : ℝ :=
  60 * u + 160 * u ^ 3 - 240 * u * s + 96 * u ^ 5 - 480 * u ^ 3 * s + 180 * u * s ^ 2

private def harmPoly2Ds (u s : ℝ) : ℝ :=
  -15 - 120 * u ^ 2 + 30 * s - 120 * u ^ 4 + 180 * u ^ 2 * s - 15 * s ^ 2

private def harmPoly2Duu (u s : ℝ) : ℝ :=
  60 + 480 * u ^ 2 - 240 * s + 480 * u ^ 4 - 1440 * u ^ 2 * s + 180 * s ^ 2

private def harmPoly2Dus (u s : ℝ) : ℝ :=
  -240 * u - 480 * u ^ 3 + 360 * u * s

private def harmPoly2Dss (u s : ℝ) : ℝ :=
  30 + 180 * u ^ 2 - 30 * s

private def harmCounterPot (x : Vec3) : ℝ :=
  harmPoly2 (x 0) (x 1 ^ 2 + x 2 ^ 2)

private theorem hasDerivAt_pow_zero {u : ℝ → ℝ} {u' : ℝ} (k : ℕ) (hu : HasDerivAt u u' 0) :
    HasDerivAt (fun t ↦ u t ^ k) (k * u 0 ^ (k - 1) * u') 0 :=
  hu.pow k

private theorem hasDerivAt_shift_sq_left (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a + t) ^ 2 + b ^ 2) (2 * a) 0 :=
  ((((hasDerivAt_id' (0 : ℝ)).const_add a).pow 2).add
    (hasDerivAt_const 0 (b ^ 2))).congr_deriv (by norm_num)

private theorem hasDerivAt_shift_sq_right (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a ^ 2 + (b + t) ^ 2) (2 * b) 0 :=
  ((hasDerivAt_const 0 (a ^ 2)).add
    (((hasDerivAt_id' (0 : ℝ)).const_add b).pow 2)).congr_deriv (by norm_num)

private theorem hasDerivAt_harmPoly2 {u s : ℝ → ℝ} {u' s' : ℝ}
    (hu : HasDerivAt u u' 0) (hs : HasDerivAt s s' 0) :
    HasDerivAt (fun t ↦ harmPoly2 (u t) (s t))
      (harmPoly2Du (u 0) (s 0) * u' + harmPoly2Ds (u 0) (s 0) * s') 0 := by
  have u2 := hasDerivAt_pow_zero 2 hu
  have u4 := hasDerivAt_pow_zero 4 hu
  have u6 := hasDerivAt_pow_zero 6 hu
  have s2 := hasDerivAt_pow_zero 2 hs
  have s3 := hasDerivAt_pow_zero 3 hs
  have h1 := ((u2.const_mul 2).sub hs).const_mul 15
  have h2 := (((u4.const_mul 8).sub ((u2.mul hs).const_mul 24)).add (s2.const_mul 3)).const_mul 5
  have h3 := (((u6.const_mul 16).sub ((u4.mul hs).const_mul 120)).add
    ((u2.mul s2).const_mul 90)).sub (s3.const_mul 5)
  have h' : HasDerivAt (fun t ↦ harmPoly2 (u t) (s t)) _ 0 :=
    ((h1.add h2).add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp [harmPoly2]; ring)
  exact h'.congr_deriv (by dsimp only [harmPoly2Du, harmPoly2Ds]; norm_num; ring)

private theorem hasDerivAt_harmPoly2Du {u s : ℝ → ℝ} {u' s' : ℝ}
    (hu : HasDerivAt u u' 0) (hs : HasDerivAt s s' 0) :
    HasDerivAt (fun t ↦ harmPoly2Du (u t) (s t))
      (harmPoly2Duu (u 0) (s 0) * u' + harmPoly2Dus (u 0) (s 0) * s') 0 := by
  have u3 := hasDerivAt_pow_zero 3 hu
  have u5 := hasDerivAt_pow_zero 5 hu
  have s2 := hasDerivAt_pow_zero 2 hs
  have h := (((((hu.const_mul 60).add (u3.const_mul 160)).sub ((hu.mul hs).const_mul 240)).add
    (u5.const_mul 96)).sub ((u3.mul hs).const_mul 480)).add ((hu.mul s2).const_mul 180)
  have h' : HasDerivAt (fun t ↦ harmPoly2Du (u t) (s t)) _ 0 :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp [harmPoly2Du]; ring)
  exact h'.congr_deriv (by dsimp only [harmPoly2Duu, harmPoly2Dus]; norm_num; ring)

private theorem hasDerivAt_harmPoly2Ds {u s : ℝ → ℝ} {u' s' : ℝ}
    (hu : HasDerivAt u u' 0) (hs : HasDerivAt s s' 0) :
    HasDerivAt (fun t ↦ harmPoly2Ds (u t) (s t))
      (harmPoly2Dus (u 0) (s 0) * u' + harmPoly2Dss (u 0) (s 0) * s') 0 := by
  have u2 := hasDerivAt_pow_zero 2 hu
  have u4 := hasDerivAt_pow_zero 4 hu
  have s2 := hasDerivAt_pow_zero 2 hs
  have h := ((((((hasDerivAt_const 0 (-15 : ℝ)).sub (u2.const_mul 120)).add
    (hs.const_mul 30)).sub (u4.const_mul 120)).add ((u2.mul hs).const_mul 180)).sub
    (s2.const_mul 15))
  have h' : HasDerivAt (fun t ↦ harmPoly2Ds (u t) (s t)) _ 0 :=
    h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp [harmPoly2Ds]; ring)
  exact h'.congr_deriv (by dsimp only [harmPoly2Dus, harmPoly2Dss]; norm_num; ring)

private theorem harmCounterPot_contDiff : ContDiff ℝ 3 harmCounterPot := by
  have c0 : ContDiff ℝ 3 (fun y : Vec3 ↦ coord3CLM 0 y) := (coord3CLM 0).contDiff
  have cs : ContDiff ℝ 3 (fun y : Vec3 ↦ coord3CLM 1 y ^ 2 + coord3CLM 2 y ^ 2) :=
    ((coord3CLM 1).contDiff.pow 2).add ((coord3CLM 2).contDiff.pow 2)
  exact ((contDiff_const.mul ((contDiff_const.mul (c0.pow 2)).sub cs)).add
    (contDiff_const.mul (((contDiff_const.mul (c0.pow 4)).sub
      ((contDiff_const.mul (c0.pow 2)).mul cs)).add
      (contDiff_const.mul (cs.pow 2))))).add
    ((((contDiff_const.mul (c0.pow 6)).sub
      ((contDiff_const.mul (c0.pow 4)).mul cs)).add
      ((contDiff_const.mul (c0.pow 2)).mul (cs.pow 2))).sub
      (contDiff_const.mul (cs.pow 3)))

private theorem harmPoly2Ds_comp_contDiff :
    ContDiff ℝ 2 (fun y : Vec3 ↦ harmPoly2Ds (y 0) (y 1 ^ 2 + y 2 ^ 2)) := by
  have c0 : ContDiff ℝ 2 (fun y : Vec3 ↦ coord3CLM 0 y) := (coord3CLM 0).contDiff
  have cs : ContDiff ℝ 2 (fun y : Vec3 ↦ coord3CLM 1 y ^ 2 + coord3CLM 2 y ^ 2) :=
    ((coord3CLM 1).contDiff.pow 2).add ((coord3CLM 2).contDiff.pow 2)
  exact (((((contDiff_const.sub (contDiff_const.mul (c0.pow 2))).add
    (contDiff_const.mul cs)).sub (contDiff_const.mul (c0.pow 4))).add
    ((contDiff_const.mul (c0.pow 2)).mul cs)).sub (contDiff_const.mul (cs.pow 2)))

private theorem partialDeriv_axis_symm {f : ℝ → ℝ → ℝ} {dfu dfs : ℝ} {y : Vec3}
    (hd : DifferentiableAt ℝ (fun z : Vec3 ↦ f (z 0) (z 1 ^ 2 + z 2 ^ 2)) y)
    (h0 : HasDerivAt (fun t : ℝ ↦ f (y 0 + t) (y 1 ^ 2 + y 2 ^ 2)) dfu 0)
    (h1 : HasDerivAt (fun t : ℝ ↦ f (y 0) ((y 1 + t) ^ 2 + y 2 ^ 2)) (dfs * (2 * y 1)) 0)
    (h2 : HasDerivAt (fun t : ℝ ↦ f (y 0) (y 1 ^ 2 + (y 2 + t) ^ 2)) (dfs * (2 * y 2)) 0) :
    partialDeriv 0 (fun z : Vec3 ↦ f (z 0) (z 1 ^ 2 + z 2 ^ 2)) y = dfu ∧
    partialDeriv 1 (fun z : Vec3 ↦ f (z 0) (z 1 ^ 2 + z 2 ^ 2)) y = 2 * y 1 * dfs ∧
    partialDeriv 2 (fun z : Vec3 ↦ f (z 0) (z 1 ^ 2 + z 2 ^ 2)) y = 2 * y 2 * dfs := by
  refine ⟨?_, ?_, ?_⟩
  · rw [line_deriv_eq_partialDeriv hd]
    exact (h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)).deriv
  · rw [line_deriv_eq_partialDeriv hd, mul_comm]
    exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)).deriv
  · rw [line_deriv_eq_partialDeriv hd, mul_comm]
    exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)).deriv

/-- Explicit $\alpha = 0$ harmonic meridional polynomial counterexample
(`Bryukhov-arXiv-15Sep26-3D.tex:1568-1570`): on the simply connected open quadrant
$\Lambda = \{x \mid x_1 > 0 \land x_2 > 0\}$, the non-constant axisymmetric harmonic polynomial
$h_0$ has `gradient h₀` as a harmonic meridional mapping of the second kind
(`IsHarmonicMeridionalSecondKind (gradient h₀) Λ`) with equilibrium
$x^* = (0, 3/5, 4/5) \in \Lambda$ where `instabilityDegree` equals $0 \ne 1$. -/
theorem exists_harmonic_meridional_equilibrium_instability_zero :
    ∃ (h : Vec3 → ℝ) (Λ : Set Vec3) (x : Vec3),
      (∀ y ∈ Λ, y 1 ≠ 0 ∧ y 2 ≠ 0) ∧
      ContDiffOn ℝ 2 h Λ ∧
      (∀ y ∈ Λ, (Laplacian.laplacian h) y = 0) ∧
      IsMeridionalPotentialOn h Λ ∧
      IsHarmonicMeridionalSecondKind (gradient h) Λ ∧
      (∃ y₁ ∈ Λ, ∃ y₂ ∈ Λ, h y₁ ≠ h y₂) ∧
      x ∈ equilibriaSetOn (gradient h) Λ ∧
      instabilityDegree (gradient h) x = 0 := by
  obtain ⟨hopen, hsc, hnz, _⟩ := openPosQuad3_props
  have hcd2 : ContDiffOn ℝ 2 harmCounterPot openPosQuad3 :=
    (harmCounterPot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffOn
  have hdiff : ∀ y, DifferentiableAt ℝ harmCounterPot y :=
    harmCounterPot_contDiff.differentiable (by decide : (3 : WithTop ℕ∞) ≠ 0)
  have hp : ∀ y : Vec3,
      partialDeriv 0 harmCounterPot y = harmPoly2Du (y 0) (y 1 ^ 2 + y 2 ^ 2) ∧
      partialDeriv 1 harmCounterPot y = 2 * y 1 * harmPoly2Ds (y 0) (y 1 ^ 2 + y 2 ^ 2) ∧
      partialDeriv 2 harmCounterPot y = 2 * y 2 * harmPoly2Ds (y 0) (y 1 ^ 2 + y 2 ^ 2) :=
        fun y ↦ by
    refine partialDeriv_axis_symm (hdiff y) ?_ ?_ ?_
    · simpa using hasDerivAt_harmPoly2 ((hasDerivAt_id' (0 : ℝ)).const_add (y 0))
        (hasDerivAt_const 0 (y 1 ^ 2 + y 2 ^ 2))
    · simpa using hasDerivAt_harmPoly2 (hasDerivAt_const 0 (y 0))
        (hasDerivAt_shift_sq_left (y 1) (y 2))
    · simpa using hasDerivAt_harmPoly2 (hasDerivAt_const 0 (y 0))
        (hasDerivAt_shift_sq_right (y 1) (y 2))
  have hp0 : ∀ y, partialDeriv 0 harmCounterPot y = harmPoly2Du (y 0) (y 1 ^ 2 + y 2 ^ 2) :=
    fun y ↦ (hp y).1
  have hp1 : ∀ y, partialDeriv 1 harmCounterPot y =
    2 * y 1 * harmPoly2Ds (y 0) (y 1 ^ 2 + y 2 ^ 2) :=
    fun y ↦ (hp y).2.1
  have hp2 : ∀ y, partialDeriv 2 harmCounterPot y =
    2 * y 2 * harmPoly2Ds (y 0) (y 1 ^ 2 + y 2 ^ 2) :=
    fun y ↦ (hp y).2.2
  have hu_diff : ∀ y, DifferentiableAt ℝ (fun z : Vec3 ↦ harmPoly2Du (z 0) (z 1 ^ 2 + z 2 ^ 2)) y :=
    fun y ↦ (partialDeriv_component_differentiableAt
      (harmCounterPot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
      0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ (hp0 z).symm)
  have hg_diff : ∀ y, DifferentiableAt ℝ (fun z : Vec3 ↦ harmPoly2Ds (z 0) (z 1 ^ 2 + z 2 ^ 2)) y :=
    harmPoly2Ds_comp_contDiff.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hg_p : ∀ y : Vec3,
      partialDeriv 0 (fun z : Vec3 ↦ harmPoly2Ds (z 0) (z 1 ^ 2 + z 2 ^ 2)) y =
        harmPoly2Dus (y 0) (y 1 ^ 2 + y 2 ^ 2) ∧
      partialDeriv 1 (fun z : Vec3 ↦ harmPoly2Ds (z 0) (z 1 ^ 2 + z 2 ^ 2)) y =
        2 * y 1 * harmPoly2Dss (y 0) (y 1 ^ 2 + y 2 ^ 2) ∧
      partialDeriv 2 (fun z : Vec3 ↦ harmPoly2Ds (z 0) (z 1 ^ 2 + z 2 ^ 2)) y =
        2 * y 2 * harmPoly2Dss (y 0) (y 1 ^ 2 + y 2 ^ 2) := fun y ↦ by
    refine partialDeriv_axis_symm (hg_diff y) ?_ ?_ ?_
    · simpa using hasDerivAt_harmPoly2Ds ((hasDerivAt_id' (0 : ℝ)).const_add (y 0))
        (hasDerivAt_const 0 (y 1 ^ 2 + y 2 ^ 2))
    · simpa using hasDerivAt_harmPoly2Ds (hasDerivAt_const 0 (y 0))
        (hasDerivAt_shift_sq_left (y 1) (y 2))
    · simpa using hasDerivAt_harmPoly2Ds (hasDerivAt_const 0 (y 0))
        (hasDerivAt_shift_sq_right (y 1) (y 2))
  have h00 : ∀ y : Vec3, partialDeriv 0 (partialDeriv 0 harmCounterPot) y =
      harmPoly2Duu (y 0) (y 1 ^ 2 + y 2 ^ 2) := fun y ↦ by
    rw [partialDeriv_congr_nhds 0 (Filter.Eventually.of_forall hp0),
      line_deriv_eq_partialDeriv (hu_diff y)]
    have h := hasDerivAt_harmPoly2Du ((hasDerivAt_id' (0 : ℝ)).const_add (y 0))
      (hasDerivAt_const 0 (y 1 ^ 2 + y 2 ^ 2))
    simpa using (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)).deriv
  have hc : ∀ (i : Fin 3) (y : Vec3), DifferentiableAt ℝ (fun z : Vec3 ↦ z i) y :=
    fun i y ↦ (coord3CLM i).differentiableAt
  have hd2_1 : ∀ y, DifferentiableAt ℝ (fun z : Vec3 ↦ 2 * z 1) y :=
    fun y ↦ (hc 1 y).const_mul 2
  have hd2_2 : ∀ y, DifferentiableAt ℝ (fun z : Vec3 ↦ 2 * z 2) y :=
    fun y ↦ (hc 2 y).const_mul 2
  have h11 : ∀ y : Vec3, partialDeriv 1 (partialDeriv 1 harmCounterPot) y =
      2 * harmPoly2Ds (y 0) (y 1 ^ 2 + y 2 ^ 2) +
        4 * y 1 ^ 2 * harmPoly2Dss (y 0) (y 1 ^ 2 + y 2 ^ 2) := fun y ↦ by
    rw [partialDeriv_congr_nhds 1 (Filter.Eventually.of_forall hp1),
      partialDeriv_mul 1 (hd2_1 y) (hg_diff y), partialDeriv_const_mul 1 2 (hc 1 y),
      partialDeriv_coord_same, (hg_p y).2.1]
    ring
  have h22 : ∀ y : Vec3, partialDeriv 2 (partialDeriv 2 harmCounterPot) y =
      2 * harmPoly2Ds (y 0) (y 1 ^ 2 + y 2 ^ 2) +
        4 * y 2 ^ 2 * harmPoly2Dss (y 0) (y 1 ^ 2 + y 2 ^ 2) := fun y ↦ by
    rw [partialDeriv_congr_nhds 2 (Filter.Eventually.of_forall hp2),
      partialDeriv_mul 2 (hd2_2 y) (hg_diff y), partialDeriv_const_mul 2 2 (hc 2 y),
      partialDeriv_coord_same, (hg_p y).2.2]
    ring
  have h01 : ∀ y : Vec3, partialDeriv 0 (partialDeriv 1 harmCounterPot) y =
      2 * y 1 * harmPoly2Dus (y 0) (y 1 ^ 2 + y 2 ^ 2) := fun y ↦ by
    rw [partialDeriv_congr_nhds 0 (Filter.Eventually.of_forall hp1),
      partialDeriv_mul 0 (hd2_1 y) (hg_diff y), partialDeriv_const_mul 0 2 (hc 1 y),
      partialDeriv_coord_ne (by decide : (1 : Fin 3) ≠ 0), (hg_p y).1]
    ring
  have h02 : ∀ y : Vec3, partialDeriv 0 (partialDeriv 2 harmCounterPot) y =
      2 * y 2 * harmPoly2Dus (y 0) (y 1 ^ 2 + y 2 ^ 2) := fun y ↦ by
    rw [partialDeriv_congr_nhds 0 (Filter.Eventually.of_forall hp2),
      partialDeriv_mul 0 (hd2_2 y) (hg_diff y), partialDeriv_const_mul 0 2 (hc 2 y),
      partialDeriv_coord_ne (by decide : (2 : Fin 3) ≠ 0), (hg_p y).1]
    ring
  have h12 : ∀ y : Vec3, partialDeriv 1 (partialDeriv 2 harmCounterPot) y =
      4 * y 1 * y 2 * harmPoly2Dss (y 0) (y 1 ^ 2 + y 2 ^ 2) := fun y ↦ by
    rw [partialDeriv_congr_nhds 1 (Filter.Eventually.of_forall hp2),
      partialDeriv_mul 1 (hd2_2 y) (hg_diff y), partialDeriv_const_mul 1 2 (hc 2 y),
      partialDeriv_coord_ne (by decide : (2 : Fin 3) ≠ 1), (hg_p y).2.1]
    ring
  have hlap : ∀ y ∈ openPosQuad3, (Laplacian.laplacian harmCounterPot) y = 0 := fun y _ ↦ by
    have hcy : ContDiffAt ℝ 2 harmCounterPot y :=
      (harmCounterPot_contDiff.of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt
    rw [laplacian_vec3_eq_add_second_partialDeriv hcy, h00 y, h11 y, h22 y]
    simp only [harmPoly2Duu, harmPoly2Ds, harmPoly2Dss]
    ring
  have hmer : IsMeridionalPotentialOn harmCounterPot openPosQuad3 := fun y _ ↦ by
    rw [hp1 y, hp2 y]
    ring
  have hH2 : IsHarmonicMeridionalSecondKind (gradient harmCounterPot) openPosQuad3 :=
    isHarmonicMeridionalSecondKind_of_harmonic_potential hopen hsc hnz hcd2 hlap hmer
  let xstar : Vec3 := vec3 0 (3 / 5) (4 / 5)
  have hx_mem : xstar ∈ openPosQuad3 := by simp [openPosQuad3, xstar]
  have hx_grad : gradient harmCounterPot xstar = 0 := by
    apply ext_vec3 <;> rw [gradient_apply_eq_partialDeriv]
    · rw [hp0]; simp [xstar, harmPoly2Du]
    · rw [hp1]; simp [xstar, harmPoly2Ds]; norm_num
    · rw [hp2]; simp [xstar, harmPoly2Ds]; norm_num
  have hd0vr : radialDeriv0GradComp harmCounterPot xstar = 0 := by
    rw [radialDeriv0GradComp, h01, h02]
    simp [xstar, harmPoly2Dus]
  have hd1vr : radialDerivRhoGradComp harmCounterPot xstar = 0 := by
    rw [radialDerivRhoGradComp, h11, h12, h22]
    simp [xstar, harmPoly2Ds, harmPoly2Dss]
    norm_num
  have hpde0 : IsAxialHyperbolicPotentialOn 0 harmCounterPot openPosQuad3 := fun y hy ↦ by
    rw [hlap y hy]
    ring
  obtain ⟨_, _, hz, _⟩ := meridional_equilibrium_eigenvalues_and_counts hopen hnz hcd2 hpde0 hmer
    ⟨hx_mem, hx_grad⟩
  have hdeg := hz (by simp [hd0vr, hd1vr])
  refine ⟨harmCounterPot, openPosQuad3, xstar, hnz, hcd2, hlap, hmer, hH2,
    ⟨xstar, hx_mem, vec3 0 1 1, by simp [openPosQuad3], by
      simp [xstar, harmCounterPot, harmPoly2]; norm_num⟩,
    ⟨hx_mem, hx_grad⟩, hdeg⟩

/-- Explicit universal-negation disproof of the $\alpha = 0$ harmonic meridional instability
degree claim (`Bryukhov-arXiv-15Sep26-3D.tex:1568-1570`): even for non-constant $C^2$ meridional
harmonic velocity potentials $h$ on simply connected open domains
$\Lambda \subset \{x \mid x_1 \ne 0 \land x_2 \ne 0\}$ whose gradient is a harmonic meridional
mapping of the second kind with nonempty equilibrium set, not every equilibrium in $\Lambda$ has
`instabilityDegree (gradient h) x = 1` (proved under standard Lean axioms only). -/
theorem not_harmonic_meridional_instability_always_one :
    ¬ ∀ (h : Vec3 → ℝ) (Λ : Set Vec3),
      (∀ y ∈ Λ, y 1 ≠ 0 ∧ y 2 ≠ 0) →
      ContDiffOn ℝ 2 h Λ →
      (∀ y ∈ Λ, (Laplacian.laplacian h) y = 0) →
      IsMeridionalPotentialOn h Λ →
      IsHarmonicMeridionalSecondKind (gradient h) Λ →
      (∃ y₁ ∈ Λ, ∃ y₂ ∈ Λ, h y₁ ≠ h y₂) →
      (equilibriaSetOn (gradient h) Λ).Nonempty →
      ∀ x ∈ equilibriaSetOn (gradient h) Λ,
        instabilityDegree (gradient h) x = 1 := by
  intro H
  obtain ⟨h, Λ, x, hnz, hcd2, hlap, hmer, hh, hnc, hx, hdeg⟩ :=
    exists_harmonic_meridional_equilibrium_instability_zero
  have h1 := H h Λ hnz hcd2 hlap hmer hh hnc ⟨x, hx⟩ x hx
  omega

end Papers.arxiv_2412_19536

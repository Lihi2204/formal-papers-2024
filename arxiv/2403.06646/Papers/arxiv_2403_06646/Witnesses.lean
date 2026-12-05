module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Alvise Sommariva,
   Marco Vianello, "Unisolvence of random Kansa collocation by Thin-Plate Splines for the
   Poisson equation", arXiv:2403.06646 (v1), https://arxiv.org/abs/2403.06646v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2403_06646.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Concrete Domain Witnesses, Nonsingular Configurations, and Proof-Step Discrepancies

This module constructs concrete intended-domain instances, nonsingular Kansa collocation
configurations, machine-checked counterexamples to proof-step claims, and non-constant $L^1_+$
probability density witnesses in Francesco Dell'Accio, Alvise Sommariva, and Marco Vianello,
*Unisolvence of random Kansa collocation by Thin-Plate Splines for the Poisson equation*
(`arXiv:2403.06646v1`):

1. **Concrete real-analytic planar domains**:
   - `unitDiskDomain`: the open unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ parametrized by
     $\gamma(t) = (\cos t, \sin t)$ on $[0, 2\pi]$.
   - `ellipseDomain`: the open ellipse $\Omega = \{(x, y) \in \mathbb{R}^2 : (x/2)^2 + y^2 < 1\}$
     parametrized by $\gamma(t) = (2\cos t, \sin t)$ on $[0, 2\pi]$.
2. **Concrete nonsingular Kansa collocation witness**:
   - `unitDiskDomain_two_point_nonsingular`: for every order $\nu \ge 1$, the two-point
     configuration with interior node $P_1 = (1/2, 0) \in \Omega$ and boundary node
     $Q_1 = \gamma(\pi) = (-1, 0)$ ($\pi \in (0, 2\pi)$) yields a nonsingular $2 \times 2$ Kansa
     collocation matrix with $\det(K_2) \neq 0$ and
     `IsUnit (kansaMatrix ν P (fun h ↦ unitDiskDomain.γ (t h)))`.
3. **Counterexamples on genuine carriers for source proof-step discrepancies**:
   - `erratum_kansaMatrix_one_interior_det_zero`, `erratum_kansaMatrix_one_boundary_det_zero`, and
     `unitDiskDomain_one_node_singular_witness`: for every $\nu \in \mathbb{N}$ ($\nu \ge 1$ for
     boundary nodes) and any single interior node $P_1$ or boundary node $\gamma(t_1)$ (witnessed
     on `unitDiskDomain` at $P_1 = 0 \in \Omega$ and $t_1 = \pi \in (0, 2\pi)$), the $1 \times 1$
     Kansa matrix $K_1$ has identically zero determinant, showing that the inductive step at
     $N = 2$ ($N \to N + 1$) cannot invoke the $N \ge 2$ inductive hypothesis to claim
     $\det(K_{N-1}) \neq 0$ almost surely.
   - `erratum_tpsKernel_unit_dist_zero`: for $P_1 = (0, 0) \in \Omega$ and
     $Q_1 = \gamma(0) = (1, 0) \in \partial\Omega$, we have $P_1 \neq Q_1$ yet
     $\|P_1 - Q_1\|_2 = 1$, so $\Phi_\nu(P_1, Q_1) = 0$ and $\det(K_2(\{P_1\}, \{Q_1\})) = 0$,
     refuting the claim in the $n = m = 1$ base case that $P_1 \neq Q_1$ implies
     $\phi_1(Q_1) \neq 0$.
4. **Concrete non-constant $L^1_+$ probability density witnesses**:
   - `unitDiskTiltDensity`: $\sigma(x) = \mathrm{vol}(\Omega)^{-1}(1 + x_0 / 2)$, strictly
     positive and integrable with unit mass on `unitDiskDomain.Ω`, yet taking negative values
     outside $\Omega$ (e.g. at $(-4, 0)$).
   - `intervalTiltDensity`: $w(t) = (t + \pi) / (4\pi^2)$, strictly positive and integrable with
     unit mass on $(0, 2\pi)$, yet taking negative values outside $(0, 2\pi)$ (e.g. at $-4$).

## Main declarations

* `Papers.arxiv_2403_06646.unitDiskDomain`
* `Papers.arxiv_2403_06646.ellipseDomain`
* `Papers.arxiv_2403_06646.unitDiskDomain_two_point_nonsingular`
* `Papers.arxiv_2403_06646.exists_unitDiskDomain_two_point_nonsingular`
* `Papers.arxiv_2403_06646.erratum_kansaMatrix_one_interior_det_zero`
* `Papers.arxiv_2403_06646.erratum_kansaMatrix_one_boundary_det_zero`
* `Papers.arxiv_2403_06646.erratum_tpsKernel_unit_dist_zero`
* `Papers.arxiv_2403_06646.unitDiskDomain_one_node_singular_witness`
* `Papers.arxiv_2403_06646.unitDiskTiltDensity`
* `Papers.arxiv_2403_06646.intervalTiltDensity`

## Source correspondence

`main.tex` (`arXiv:2403.06646v1`, Section 2):
* Problem setup (`\eqref{poisson_eq}`): `unitDiskDomain`, `ellipseDomain`.
* Kansa collocation matrix (`\eqref{Kansa-system}`): `unitDiskDomain_two_point_nonsingular`,
  `exists_unitDiskDomain_two_point_nonsingular`.
* Inductive step at $N = 2$ ($N \to N + 1$): `erratum_kansaMatrix_one_interior_det_zero`,
  `erratum_kansaMatrix_one_boundary_det_zero`, `unitDiskDomain_one_node_singular_witness`.
* Base case $N = 2$ ($n = 1, m = 1$): `erratum_tpsKernel_unit_dist_zero`.
* Probability densities $\sigma \in L^1_+(\Omega)$ and $w \in L^1_+(a, b)$ (Theorem 2):
  `unitDiskTiltDensity`, `intervalTiltDensity`.

## Formalization Notes

See `Papers/arxiv_2403_06646/README.md` (`## Formalization Notes`) for details on the two
proof-step discrepancies in `main.tex` witnessed in this module:

1. **Inductive step at $N = 2$ ($N \to N + 1$)**: When $N = 2$, removing one node reduces
   $K_N$ to a $1 \times 1$ Kansa matrix $K_1(\{P_1\}, \emptyset)$ or $K_1(\emptyset, \{Q_1\})$,
   whose sole diagonal entry vanishes identically (`erratum_kansaMatrix_one_interior_det_zero`,
   `erratum_kansaMatrix_one_boundary_det_zero`, `unitDiskDomain_one_node_singular_witness`), so
   $\det(K_{N-1}) \neq 0$ does not hold a.s. at $N = 2$ (unlike $N \ge 3$).
2. **Base case $N = 2$ ($n = 1, m = 1$)**: In the factorization
   $\det(K_2) = -\phi_1(Q_1)\Delta\psi_1(P_1)$, the assertion that $\phi_1(Q_1) \neq 0$ whenever
   $P_1 \neq Q_1$ is false because $\phi_1(Q_1) = \|Q_1 - P_1\|_2^{2\nu}\log\|Q_1 - P_1\|_2$ also
   vanishes on the unit circle $\|P_1 - Q_1\|_2 = 1$ (`erratum_tpsKernel_unit_dist_zero`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2403_06646

/-! ### 1. Planar Coordinate and Trigonometric Helpers -/

private noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
private lemma vec2_zero_coord (x y : ℝ) : vec2 x y 0 = x := by
  simp [vec2]

@[simp]
private lemma vec2_one_coord (x y : ℝ) : vec2 x y 1 = y := by
  simp [vec2]

private lemma vec2_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  fin_cases i <;> simp [h0, h1]

private lemma vec2_eq_smul_add_smul (x y : ℝ) :
    vec2 x y = x • vec2 1 0 + y • vec2 0 1 := by
  apply vec2_ext <;> simp

private lemma norm_sq_eq_coord_sq (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_vec2_eq_of_sq_add_sq {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 = r ^ 2) :
    ‖vec2 x y‖ = r := by
  have hsq : ‖vec2 x y‖ ^ 2 = r ^ 2 := by
    rw [norm_sq_eq_coord_sq]
    simpa using h
  nlinarith [norm_nonneg (vec2 x y)]

private lemma analyticAt_vec2_trig (a b t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ ↦ vec2 (a * Real.cos s) (b * Real.sin s)) t := by
  have hfun : (fun s : ℝ ↦ vec2 (a * Real.cos s) (b * Real.sin s)) =
      fun s : ℝ ↦ (a * Real.cos s) • vec2 1 0 + (b * Real.sin s) • vec2 0 1 := by
    funext s
    exact vec2_eq_smul_add_smul _ _
  rw [hfun]
  exact ((analyticAt_const.mul Real.analyticAt_cos).smul analyticAt_const).add
    ((analyticAt_const.mul Real.analyticAt_sin).smul analyticAt_const)

private lemma deriv_vec2_trig (a b t : ℝ) :
    deriv (fun s : ℝ ↦ vec2 (a * Real.cos s) (b * Real.sin s)) t =
      vec2 (-a * Real.sin t) (b * Real.cos t) := by
  have hfun : (fun s : ℝ ↦ vec2 (a * Real.cos s) (b * Real.sin s)) =
      (fun s : ℝ ↦ (a * Real.cos s) • vec2 1 0) +
        (fun s : ℝ ↦ (b * Real.sin s) • vec2 0 1) := by
    funext s
    exact vec2_eq_smul_add_smul _ _
  have hd1 : HasDerivAt (fun s : ℝ ↦ (a * Real.cos s) • vec2 1 0)
      ((-a * Real.sin t) • vec2 1 0) t := by
    simpa [mul_neg] using ((Real.hasDerivAt_cos t).const_mul a).smul_const (vec2 1 0)
  have hd2 : HasDerivAt (fun s : ℝ ↦ (b * Real.sin s) • vec2 0 1)
      ((b * Real.cos t) • vec2 0 1) t :=
    ((Real.hasDerivAt_sin t).const_mul b).smul_const (vec2 0 1)
  rw [hfun, (hd1.add hd2).deriv, ← vec2_eq_smul_add_smul]

private lemma exists_mem_Icc_cos_sin_eq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos t = x ∧ Real.sin t = y := by
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  let θ : ℝ := Real.arccos x
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg x
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi x
  have hcos : Real.cos θ = x := Real.cos_arccos hx1 hx2
  have hsin_abs : Real.sin θ = |y| := by
    rw [Real.sin_arccos]
    have h1 : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [h1, Real.sqrt_sq_eq_abs]
  rcases le_total 0 y with hy | hy
  · refine ⟨θ, ⟨hθ0, hθpi.trans (by linarith [Real.pi_pos])⟩, hcos, ?_⟩
    rw [hsin_abs, abs_of_nonneg hy]
  · refine ⟨2 * Real.pi - θ, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_, ?_⟩
    · rw [Real.cos_two_pi_sub, hcos]
    · rw [Real.sin_two_pi_sub, hsin_abs, abs_of_nonpos hy, neg_neg]

/-! ### 2. Concrete Real-Analytic Planar Domains -/

/-- The open unit disk $\Omega = B(0, 1) \subset \mathbb{R}^2$ with boundary parametrized by
$\gamma(t) = (\cos t, \sin t)$ for $t \in [0, 2\pi]$. -/
noncomputable def unitDiskDomain : AnalyticBoundaryDomain where
  Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  isOpen_Ω := Metric.isOpen_ball
  isConnected_Ω :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isConnected
      (Metric.nonempty_ball.mpr zero_lt_one)
  isBounded_Ω := Metric.isBounded_ball
  a := 0
  b := 2 * Real.pi
  a_lt_b := Real.two_pi_pos
  γ := fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t]
  analyticOnNhd_γ := fun t _ ↦ by
    simpa [vec2] using analyticAt_vec2_trig 1 1 t
  closed_γ := by
    apply vec2_ext <;> simp [Real.cos_two_pi, Real.sin_two_pi]
  regular_γ := fun t _ hderiv ↦ by
    have hd : deriv (fun s : ℝ ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos s, Real.sin s]) t =
        vec2 (-Real.sin t) (Real.cos t) := by
      simpa [vec2] using deriv_vec2_trig 1 1 t
    rw [hd] at hderiv
    have hnorm : ‖vec2 (-Real.sin t) (Real.cos t)‖ = 1 :=
      norm_vec2_eq_of_sq_add_sq zero_le_one (by nlinarith [Real.sin_sq_add_cos_sq t])
    rw [hderiv, norm_zero] at hnorm
    exact zero_ne_one hnorm
  frontier_Ω_eq := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    ext p
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_image]
    constructor
    · intro hp
      have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
        rw [← norm_sq_eq_coord_sq, hp, one_pow]
      obtain ⟨t, ht, hcos, hsin⟩ := exists_mem_Icc_cos_sin_eq hsq
      refine ⟨t, ht, ?_⟩
      apply vec2_ext <;> simp [hcos, hsin]
    · rintro ⟨t, _, rfl⟩
      exact norm_vec2_eq_of_sq_add_sq zero_le_one (by nlinarith [Real.cos_sq_add_sin_sq t])

private noncomputable def ellipseHomeomorph :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := vec2 (2 * p 0) (p 1)
  invFun q := vec2 (q 0 / 2) (q 1)
  left_inv p := by
    apply vec2_ext <;> simp
  right_inv q := by
    apply vec2_ext <;> simp [mul_div_cancel₀]
  continuous_toFun := by
    have hfun : (fun p : EuclideanSpace ℝ (Fin 2) ↦ vec2 (2 * p 0) (p 1)) =
        fun p ↦ (2 * p 0) • vec2 1 0 + (p 1) • vec2 0 1 := by
      funext p
      exact vec2_eq_smul_add_smul _ _
    rw [hfun]
    exact ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).smul continuous_const).add
      ((PiLp.continuous_apply 2 _ 1).smul continuous_const)
  continuous_invFun := by
    have hfun : (fun q : EuclideanSpace ℝ (Fin 2) ↦ vec2 (q 0 / 2) (q 1)) =
        fun q ↦ (q 0 / 2) • vec2 1 0 + (q 1) • vec2 0 1 := by
      funext q
      exact vec2_eq_smul_add_smul _ _
    rw [hfun]
    exact (((PiLp.continuous_apply 2 _ 0).div_const 2).smul continuous_const).add
      ((PiLp.continuous_apply 2 _ 1).smul continuous_const)

private lemma ellipse_set_eq_image_ball :
    {p : EuclideanSpace ℝ (Fin 2) | (p 0 / 2) ^ 2 + (p 1) ^ 2 < 1} =
      ellipseHomeomorph '' unitDiskDomain.Ω := by
  ext q
  rw [ellipseHomeomorph.image_eq_preimage_symm]
  simp only [Set.mem_preimage, unitDiskDomain, Metric.mem_ball, dist_zero_right,
    Set.mem_ofPred_eq]
  change (q 0 / 2) ^ 2 + (q 1) ^ 2 < 1 ↔ ‖vec2 (q 0 / 2) (q 1)‖ < 1
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_coord_sq]
  simp only [vec2_zero_coord, vec2_one_coord]
  simpa using (Real.sqrt_lt' one_pos).symm

/-- The open ellipse $\Omega = \{p \in \mathbb{R}^2 : (p_0 / 2)^2 + p_1^2 < 1\}$ with boundary
parametrized by $\gamma(t) = (2\cos t, \sin t)$ for $t \in [0, 2\pi]$. -/
noncomputable def ellipseDomain : AnalyticBoundaryDomain where
  Ω := {p : EuclideanSpace ℝ (Fin 2) | (p 0 / 2) ^ 2 + (p 1) ^ 2 < 1}
  isOpen_Ω := by
    rw [ellipse_set_eq_image_ball]
    exact ellipseHomeomorph.isOpen_image.mpr unitDiskDomain.isOpen_Ω
  isConnected_Ω := by
    rw [ellipse_set_eq_image_ball]
    exact unitDiskDomain.isConnected_Ω.image ellipseHomeomorph
      ellipseHomeomorph.continuous.continuousOn
  isBounded_Ω := by
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 3)).subset ?_
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Metric.mem_ball, dist_zero_right]
    have h0 : p 0 ^ 2 < 4 := by nlinarith [sq_nonneg (p 1)]
    have h1 : p 1 ^ 2 < 1 := by nlinarith [sq_nonneg (p 0 / 2)]
    rw [← Real.sqrt_sq (norm_nonneg p), norm_sq_eq_coord_sq]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
  a := 0
  b := 2 * Real.pi
  a_lt_b := Real.two_pi_pos
  γ := fun t : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * Real.cos t, Real.sin t]
  analyticOnNhd_γ := fun t _ ↦ by
    simpa [vec2] using analyticAt_vec2_trig 2 1 t
  closed_γ := by
    apply vec2_ext <;> simp [Real.cos_two_pi, Real.sin_two_pi]
  regular_γ := fun t _ hderiv ↦ by
    have hd : deriv (fun s : ℝ ↦
        (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2 * Real.cos s, Real.sin s]) t =
        vec2 (-2 * Real.sin t) (Real.cos t) := by
      simpa [vec2] using deriv_vec2_trig 2 1 t
    rw [hd] at hderiv
    have hsq : ‖vec2 (-2 * Real.sin t) (Real.cos t)‖ ^ 2 =
        4 * Real.sin t ^ 2 + Real.cos t ^ 2 := by
      rw [norm_sq_eq_coord_sq]
      simp [vec2]
      ring
    rw [hderiv, norm_zero, zero_pow two_ne_zero] at hsq
    nlinarith [sq_nonneg (Real.sin t), Real.sin_sq_add_cos_sq t]
  frontier_Ω_eq := by
    rw [ellipse_set_eq_image_ball, ← ellipseHomeomorph.image_frontier,
      unitDiskDomain.frontier_Ω_eq, ← Set.image_comp]
    congr 1

/-! ### 3. Concrete Nonsingular Two-Point Witness on `unitDiskDomain` -/

/-- For every TPS order $\nu \ge 1$, taking the single interior point $P_1 = (1/2, 0) \in \Omega$
and single boundary point $Q_1 = \gamma(\pi) = (-1, 0)$ ($\pi \in (0, 2\pi)$) on `unitDiskDomain`
yields $\|P_1 - Q_1\|_2 = 3/2 > 1$ and a nonsingular $2 \times 2$ Kansa collocation matrix. -/
theorem unitDiskDomain_two_point_nonsingular {ν : ℕ} (hν : 1 ≤ ν) :
    let P : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0]
    let t : Fin 1 → ℝ := fun _ ↦ Real.pi
    (∀ i, P i ∈ unitDiskDomain.Ω) ∧
    (∀ h, t h ∈ Set.Ioo unitDiskDomain.a unitDiskDomain.b) ∧
    (kansaMatrix ν P (fun h ↦ unitDiskDomain.γ (t h))).det ≠ 0 ∧
    IsUnit (kansaMatrix ν P (fun h ↦ unitDiskDomain.γ (t h))) := by
  intro P t
  have hP0 : P 0 ∈ unitDiskDomain.Ω := by
    simp only [unitDiskDomain, Metric.mem_ball, dist_zero_right]
    change ‖vec2 (1 / 2) 0‖ < 1
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_eq_coord_sq]
    simp only [vec2_zero_coord, vec2_one_coord]
    exact Real.sqrt_lt' one_pos |>.mpr (by norm_num)
  have ht0 : t 0 ∈ Set.Ioo unitDiskDomain.a unitDiskDomain.b := by
    simp only [unitDiskDomain, Set.mem_Ioo, t]
    exact ⟨Real.pi_pos, lt_two_mul_self Real.pi_pos⟩
  have hdist : ‖P 0 - unitDiskDomain.γ (t 0)‖ = 3 / 2 := by
    have hdiff : P 0 - unitDiskDomain.γ (t 0) = vec2 (3 / 2) 0 := by
      apply vec2_ext <;> simp [P, t, unitDiskDomain, Real.cos_pi, Real.sin_pi]; norm_num
    rw [hdiff]
    exact norm_vec2_eq_of_sq_add_sq (by norm_num) (by norm_num)
  have hne : P 0 ≠ unitDiskDomain.γ (t 0) := by
    intro heq
    rw [heq, sub_self, norm_zero] at hdist
    norm_num at hdist
  let M := kansaMatrix ν P (fun h ↦ unitDiskDomain.γ (t h))
  have hM00 : M (Sum.inl 0) (Sum.inl 0) = 0 := tpsLaplacianKernel_self ν (P 0)
  have hM11 : M (Sum.inr 0) (Sum.inr 0) = 0 := tpsKernel_self hν (unitDiskDomain.γ (t 0))
  have hlog_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hM01 : M (Sum.inl 0) (Sum.inr 0) ≠ 0 := by
    change tpsLaplacianKernel ν (P 0) (unitDiskDomain.γ (t 0)) ≠ 0
    rw [tpsLaplacianKernel_of_ne ν hne, hdist]
    have hνpos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν
    have hterm : 0 < (ν : ℝ) * Real.log (3 / 2) + 1 := by positivity
    positivity
  have hM10 : M (Sum.inr 0) (Sum.inl 0) ≠ 0 := by
    change tpsKernel ν (unitDiskDomain.γ (t 0)) (P 0) ≠ 0
    rw [tpsKernel_symm, tpsKernel_apply, hdist]
    positivity
  have hdet : M.det ≠ 0 := by
    rw [← Matrix.det_reindex_self finSumFinEquiv M, Matrix.det_fin_two]
    have e0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
    have e1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, e0, e1, hM00, hM11, mul_zero,
      zero_sub, neg_ne_zero]
    exact mul_ne_zero hM01 hM10
  exact ⟨fun i ↦ Fin.fin_one_eq_zero i ▸ hP0, fun h ↦ Fin.fin_one_eq_zero h ▸ ht0,
    hdet, (Matrix.isUnit_iff_isUnit_det M).mpr hdet.isUnit⟩

/-- Existential form of `unitDiskDomain_two_point_nonsingular` witnessing a nonsingular
interior-boundary pair on `unitDiskDomain` for every order $\nu \ge 1$. -/
theorem exists_unitDiskDomain_two_point_nonsingular {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ (P : Fin 1 → EuclideanSpace ℝ (Fin 2)) (t : Fin 1 → ℝ),
      (∀ i, P i ∈ unitDiskDomain.Ω) ∧
      (∀ h, t h ∈ Set.Ioo unitDiskDomain.a unitDiskDomain.b) ∧
      (kansaMatrix ν P (fun h ↦ unitDiskDomain.γ (t h))).det ≠ 0 ∧
      IsUnit (kansaMatrix ν P (fun h ↦ unitDiskDomain.γ (t h))) :=
  ⟨_, _, unitDiskDomain_two_point_nonsingular hν⟩

/-! ### 4. Proof-Step Discrepancy Counterexamples on Genuine Carriers -/

/-- **Proof-step discrepancy counterexample (inductive step at $N = 2$, single interior node)**:
for every $\nu \in \mathbb{N}$ and any interior node $P_1 \in \mathbb{R}^2$ (in particular
$P_1 \in \mathrm{unitDiskDomain}.\Omega$), the $1 \times 1$ Kansa matrix $K_1(\{P_1\}, \emptyset)$
has identically zero determinant. -/
theorem erratum_kansaMatrix_one_interior_det_zero (ν : ℕ) (P₁ : EuclideanSpace ℝ (Fin 2)) :
    (kansaMatrix ν ![P₁] ![]).det = 0 := by
  let u : Unique (Fin 1 ⊕ Fin 0) :=
    { default := Sum.inl 0
      uniq := fun x ↦ by
        rcases x with i | h
        · rw [Fin.fin_one_eq_zero i]
        · exact Fin.elim0 h }
  rw [@Matrix.det_unique _ _ _ u]
  exact tpsLaplacianKernel_self ν P₁

/-- **Proof-step discrepancy counterexample (inductive step at $N = 2$, single boundary node)**:
for every $\nu \ge 1$ and any boundary parameter $t_1 \in \mathbb{R}$, the $1 \times 1$ Kansa matrix
$K_1(\emptyset, \{\gamma(t_1)\})$ has identically zero determinant. -/
theorem erratum_kansaMatrix_one_boundary_det_zero
    {ν : ℕ} (hν : 1 ≤ ν) (t₁ : ℝ) :
    (kansaMatrix ν ![] ![unitDiskDomain.γ t₁]).det = 0 := by
  let u : Unique (Fin 0 ⊕ Fin 1) :=
    { default := Sum.inr 0
      uniq := fun x ↦ by
        rcases x with i | h
        · exact Fin.elim0 i
        · rw [Fin.fin_one_eq_zero h] }
  rw [@Matrix.det_unique _ _ _ u]
  exact tpsKernel_self hν (unitDiskDomain.γ t₁)

/-- **Proof-step discrepancy counterexample ($N = 2$, $n = m = 1$ unit-distance vanishing)**: on
`unitDiskDomain`, taking $P_1 = (0, 0) \in \Omega$ and $Q_1 = \gamma(0) = (1, 0) \in \partial\Omega$
gives $P_1 \neq Q_1$ yet $\|P_1 - Q_1\|_2 = 1$, so $\Phi_\nu(P_1, Q_1) = 0$ and
$\det(K_2(\{P_1\}, \{Q_1\})) = 0$ for every $\nu \in \mathbb{N}$. -/
theorem erratum_tpsKernel_unit_dist_zero (ν : ℕ) :
    let P₁ : EuclideanSpace ℝ (Fin 2) := 0
    let Q₁ : EuclideanSpace ℝ (Fin 2) := unitDiskDomain.γ 0
    P₁ ∈ unitDiskDomain.Ω ∧
    Q₁ ∈ frontier unitDiskDomain.Ω ∧
    P₁ ≠ Q₁ ∧
    ‖P₁ - Q₁‖ = 1 ∧
    tpsKernel ν P₁ Q₁ = 0 ∧
    (kansaMatrix ν ![P₁] ![Q₁]).det = 0 := by
  intro P₁ Q₁
  have hP₁ : P₁ ∈ unitDiskDomain.Ω := by
    simp [unitDiskDomain, P₁]
  have hQ₁ : Q₁ ∈ frontier unitDiskDomain.Ω := by
    rw [unitDiskDomain.frontier_Ω_eq]
    exact ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, rfl⟩
  have hdist : ‖P₁ - Q₁‖ = 1 := by
    have hdiff : P₁ - Q₁ = vec2 (-1) 0 := by
      apply vec2_ext <;> simp [P₁, Q₁, unitDiskDomain]
    rw [hdiff]
    exact norm_vec2_eq_of_sq_add_sq zero_le_one (by norm_num)
  have hne : P₁ ≠ Q₁ := by
    intro heq
    rw [heq, sub_self, norm_zero] at hdist
    exact zero_ne_one hdist
  have hker : tpsKernel ν P₁ Q₁ = 0 := by
    rw [tpsKernel_apply, hdist, Real.log_one, mul_zero]
  have hdet : (kansaMatrix ν ![P₁] ![Q₁]).det = 0 := by
    let M := kansaMatrix ν ![P₁] ![Q₁]
    rw [← Matrix.det_reindex_self finSumFinEquiv M, Matrix.det_fin_two]
    have e0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
    have e1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
    have hM00 : M (Sum.inl 0) (Sum.inl 0) = 0 := tpsLaplacianKernel_self ν P₁
    have hM10 : M (Sum.inr 0) (Sum.inl 0) = 0 := by
      change tpsKernel ν Q₁ P₁ = 0
      rw [tpsKernel_symm, hker]
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, e0, e1, hM00, hM10]
  exact ⟨hP₁, hQ₁, hne, hdist, hker, hdet⟩

/-- Intended-domain witness on `unitDiskDomain` for the $N = 2$ single-node singular
configurations: $P_1 = 0 \in \mathrm{unitDiskDomain}.\Omega$ and
$t_1 = \pi \in (0, 2\pi)$ both satisfy the domain and boundary parameter membership predicates
while yielding singular $1 \times 1$ Kansa matrices $K_1(\{P_1\}, \emptyset)$ and
$K_1(\emptyset, \{\gamma(t_1)\})$ for every order $\nu \ge 1$. -/
theorem unitDiskDomain_one_node_singular_witness {ν : ℕ} (hν : 1 ≤ ν) :
    let P₁ : EuclideanSpace ℝ (Fin 2) := 0
    let t₁ : ℝ := Real.pi
    P₁ ∈ unitDiskDomain.Ω ∧
    t₁ ∈ Set.Ioo unitDiskDomain.a unitDiskDomain.b ∧
    (kansaMatrix ν ![P₁] ![]).det = 0 ∧
    (kansaMatrix ν ![] ![unitDiskDomain.γ t₁]).det = 0 := by
  intro P₁ t₁
  refine ⟨?_, ?_, erratum_kansaMatrix_one_interior_det_zero ν P₁,
    erratum_kansaMatrix_one_boundary_det_zero hν t₁⟩
  · simp [unitDiskDomain, P₁]
  · simp only [unitDiskDomain, Set.mem_Ioo, t₁]
    exact ⟨Real.pi_pos, lt_two_mul_self Real.pi_pos⟩

/-! ### 5. Concrete Non-Constant $L^1_+$ Probability Density Witnesses -/

private lemma volume_real_unitDisk_pos :
    0 < MeasureTheory.volume.real unitDiskDomain.Ω :=
  ENNReal.toReal_pos unitDiskDomain.volume_Ω_pos.ne' unitDiskDomain.volume_Ω_lt_top.ne

private lemma continuous_unitDiskTiltDensity :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (MeasureTheory.volume.real unitDiskDomain.Ω)⁻¹ * (1 + x 0 / 2)) :=
  continuous_const.mul (continuous_const.add ((PiLp.continuous_apply 2 _ 0).div_const 2))

private lemma integral_coord_zero_unitDisk :
    ∫ x in unitDiskDomain.Ω, x 0 = 0 := by
  let f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearIsometryEquiv.neg ℝ
  have hpre : f ⁻¹' unitDiskDomain.Ω = unitDiskDomain.Ω := by
    ext x
    simp [f, unitDiskDomain]
  have hint := f.measurePreserving.setIntegral_preimage_emb f.toHomeomorph.measurableEmbedding
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) unitDiskDomain.Ω
  rw [hpre] at hint
  simp [f, MeasureTheory.integral_neg] at hint
  linarith

/-- Non-constant $L^1_+$ probability density on `unitDiskDomain.Ω` given by
$\sigma(x) = \mathrm{vol}(\Omega)^{-1}(1 + x_0 / 2)$, which is strictly positive on $\Omega$
and takes strictly negative values outside $\Omega$. -/
noncomputable def unitDiskTiltDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (MeasureTheory.volume.real unitDiskDomain.Ω)⁻¹ * (1 + x 0 / 2)

/-- Strict positivity of `unitDiskTiltDensity` at every point
$x \in \mathrm{unitDiskDomain}.\Omega$. -/
theorem unitDiskTiltDensity_pos_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitDiskDomain.Ω) : 0 < unitDiskTiltDensity x := by
  simp only [unitDiskDomain, Metric.mem_ball, dist_zero_right] at hx
  have hcoord : |x 0| < 1 := lt_of_le_of_lt (PiLp.norm_apply_le x 0) hx
  have hx0 : -1 < x 0 := (abs_lt.mp hcoord).1
  exact mul_pos (inv_pos.mpr volume_real_unitDisk_pos) (by linarith)

/-- Almost-everywhere nonnegativity of `unitDiskTiltDensity` with respect to the restricted 2D
Lebesgue measure on `unitDiskDomain.Ω`. -/
theorem unitDiskTiltDensity_ae_nonneg :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict unitDiskDomain.Ω), 0 ≤ unitDiskTiltDensity x :=
  ae_restrict_of_forall_mem unitDiskDomain.isOpen_Ω.measurableSet fun _ hx ↦
    (unitDiskTiltDensity_pos_of_mem hx).le

/-- Lebesgue integrability of `unitDiskTiltDensity` on `unitDiskDomain.Ω`. -/
theorem unitDiskTiltDensity_integrableOn :
    MeasureTheory.IntegrableOn unitDiskTiltDensity unitDiskDomain.Ω MeasureTheory.volume :=
  (continuous_unitDiskTiltDensity.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall

/-- Normalization $\int_{\Omega} \sigma(x)\,dx = 1$ of `unitDiskTiltDensity`. -/
theorem unitDiskTiltDensity_integral_eq_one :
    ∫ x in unitDiskDomain.Ω, unitDiskTiltDensity x = 1 := by
  have hint_const : MeasureTheory.IntegrableOn
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) unitDiskDomain.Ω MeasureTheory.volume :=
    integrableOn_const unitDiskDomain.volume_Ω_lt_top.ne
  have hint_coord : MeasureTheory.IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) unitDiskDomain.Ω MeasureTheory.volume :=
    ((PiLp.continuous_apply 2 _ 0).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hvol_ne : MeasureTheory.volume.real unitDiskDomain.Ω ≠ 0 := volume_real_unitDisk_pos.ne'
  simp only [unitDiskTiltDensity, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_add hint_const (hint_coord.div_const 2),
    MeasureTheory.integral_div, integral_coord_zero_unitDisk]
  simp [inv_mul_cancel₀ hvol_ne]

/-- Witness that `unitDiskTiltDensity` takes strictly negative values outside
`unitDiskDomain.Ω` (specifically at $(-4, 0)$). -/
theorem unitDiskTiltDensity_neg_witness :
    ∃ x : EuclideanSpace ℝ (Fin 2), unitDiskTiltDensity x < 0 := by
  refine ⟨vec2 (-4) 0, ?_⟩
  simp only [unitDiskTiltDensity, vec2_zero_coord]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr volume_real_unitDisk_pos) (by norm_num)

/-- Non-constant $L^1_+$ probability density on `(unitDiskDomain.a, unitDiskDomain.b)` given by
$w(t) = (t + \pi) / (4\pi^2)$, which is strictly positive on $(0, 2\pi)$ and takes strictly
negative values outside $(0, 2\pi)$. -/
noncomputable def intervalTiltDensity (t : ℝ) : ℝ :=
  (t + Real.pi) / (4 * Real.pi ^ 2)

/-- Strict positivity of `intervalTiltDensity` at every point $t \in (0, 2\pi)$. -/
theorem intervalTiltDensity_pos_of_mem {t : ℝ}
    (ht : t ∈ Set.Ioo unitDiskDomain.a unitDiskDomain.b) : 0 < intervalTiltDensity t := by
  simp only [unitDiskDomain, Set.mem_Ioo] at ht
  have hnum : 0 < t + Real.pi := by linarith [Real.pi_pos]
  have hden : 0 < 4 * Real.pi ^ 2 := by positivity
  exact div_pos hnum hden

/-- Almost-everywhere nonnegativity of `intervalTiltDensity` with respect to the restricted 1D
Lebesgue measure on `(unitDiskDomain.a, unitDiskDomain.b)`. -/
theorem intervalTiltDensity_ae_nonneg :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo unitDiskDomain.a unitDiskDomain.b)),
      0 ≤ intervalTiltDensity t :=
  ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht ↦
    (intervalTiltDensity_pos_of_mem ht).le

/-- Lebesgue integrability of `intervalTiltDensity` on `(unitDiskDomain.a, unitDiskDomain.b)`. -/
theorem intervalTiltDensity_integrableOn :
    MeasureTheory.IntegrableOn intervalTiltDensity
      (Set.Ioo unitDiskDomain.a unitDiskDomain.b) MeasureTheory.volume := by
  have hcont : Continuous intervalTiltDensity :=
    (continuous_id.add continuous_const).div_const _
  exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self

/-- Normalization $\int_0^{2\pi} w(t)\,dt = 1$ of `intervalTiltDensity`. -/
theorem intervalTiltDensity_integral_eq_one :
    ∫ t in Set.Ioo unitDiskDomain.a unitDiskDomain.b, intervalTiltDensity t = 1 := by
  simp only [unitDiskDomain]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [intervalTiltDensity, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id
    intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  have hden : 4 * Real.pi ^ 2 ≠ 0 := by positivity
  calc (((2 * Real.pi) ^ 2 - 0 ^ 2) / 2 + 2 * Real.pi * Real.pi) / (4 * Real.pi ^ 2)
      = (4 * Real.pi ^ 2) / (4 * Real.pi ^ 2) := by ring
    _ = 1 := div_self hden

/-- Witness that `intervalTiltDensity` takes strictly negative values outside $(0, 2\pi)$
(specifically at $t = -4$). -/
theorem intervalTiltDensity_neg_witness :
    ∃ t : ℝ, intervalTiltDensity t < 0 := by
  refine ⟨-4, ?_⟩
  simp only [intervalTiltDensity]
  have hnum : -4 + Real.pi < 0 := by linarith [Real.pi_lt_four]
  have hden : 0 < 4 * Real.pi ^ 2 := by positivity
  exact div_neg_of_neg_of_pos hnum hden

end Papers.arxiv_2403_06646

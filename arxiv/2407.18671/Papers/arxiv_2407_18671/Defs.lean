module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Garay, Hannah Mohr, Daniel
   Peterseim, Christoph Zimmer, "Hierarchical Super-Localized Orthogonal Decomposition Method",
   arXiv:2407.18671v1, https://arxiv.org/abs/2407.18671v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.SharpPoincare
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Elliptic Problem, Energy Form, and Galerkin Solution Operators

This module formalizes the continuous elliptic boundary value problem from Section 1 of
`arXiv:2407.18671`: the bounded open domain $\Omega \subset \mathbb{R}^{n+1}$, rough symmetric
uniformly elliptic diffusion coefficient $\mathbf{A}$, restriction to open subdomains
$\omega \subseteq \Omega$, energy bilinear form $a(\cdot, \cdot)$ and energy norm $\|\cdot\|_a$,
sharp Poincaré–Friedrichs energy bounds, continuous solution operator $\mathcal{A}^{-1}$, and
discrete Galerkin solution operator $\mathcal{A}_W^{-1}$ together with Céa's lemma in the energy
norm.

## Main declarations

* `EllipticCoefficient`: bounded open domain $\Omega \subset \mathbb{R}^{n+1}$ with a measurable,
  almost everywhere symmetric, uniformly elliptic diffusion matrix $\mathbf{A}$ satisfying
  $\alpha \|\eta\|_2^2 \le (\mathbf{A}(x)\eta)\cdot\eta \le \beta \|\eta\|_2^2$.
* `EllipticCoefficient.restrict`: restriction of an elliptic problem to an open subdomain
  $\omega \subseteq \Omega$.
* `EllipticCoefficient.energyForm`, `EllipticCoefficient.energyNorm`: the symmetric positive
  semidefinite energy bilinear form and induced energy norm.
* `EllipticCoefficient.norm_value_le_diam_div_pi_sqrt_alpha_mul_energyNorm` and
  `EllipticCoefficient.norm_w1p_le_one_add_diam_div_pi_sqrt_alpha_mul_energyNorm`: sharp
  $\pi^{-1}$-constant $L^2$ and $H^1$ bounds in terms of the energy norm on $H^1_0(\Omega)$.
* `EllipticCoefficient.galerkinSolOp`, `EllipticCoefficient.solOp`,
  `EllipticCoefficient.isWeakSolutionDirichlet_solOp`, `EllipticCoefficient.cea_energyNorm_le`,
  `EllipticCoefficient.energyNorm_galerkinSolOp_le`: Galerkin and continuous solution operators,
  Céa's best-approximation lemma, and energy stability bounds.

## Source correspondence

Formalizes Section 1 (`Continuous-Formulation`, `A-spectral-bound`, `Fine-problem-def`,
`Coarse-problem-def`) of `arXiv:2407.18671`.

## Formalization notes

None.
-/

public section

open scoped Real InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE

namespace Papers.arxiv_2407_18671

/-! ### Continuous elliptic problem and energy bilinear form -/

/-- A bounded open domain $\Omega \subset \mathbb{R}^{n+1}$ equipped with a measurable, almost
everywhere symmetric, uniformly elliptic diffusion coefficient $\mathbf{A}$ with spectral bounds
$0 < \alpha \le \beta$. -/
structure EllipticCoefficient (n : ℕ) where
  /-- The bounded open physical domain $\Omega \subset \mathbb{R}^{n+1}$. -/
  domain : Opens (EuclideanSpace ℝ (Fin (n + 1)))
  /-- Boundedness of $\Omega$. -/
  isBounded : Bornology.IsBounded (domain : Set (EuclideanSpace ℝ (Fin (n + 1))))
  /-- The rough matrix-valued diffusion coefficient $\mathbf{A}$. -/
  coeff : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ
  /-- Lower ellipticity constant $\alpha > 0$. -/
  alpha : ℝ
  /-- Upper ellipticity constant $\beta \ge \alpha$. -/
  beta : ℝ
  /-- Measurability of $\mathbf{A}$ on $\Omega$. -/
  measurable :
    AEStronglyMeasurable coeff (volume.restrict (domain : Set (EuclideanSpace ℝ (Fin (n + 1)))))
  /-- Symmetry of $\mathbf{A}(x)$ for almost every $x \in \Omega$. -/
  symm :
    ∀ᵐ x ∂volume.restrict (domain : Set (EuclideanSpace ℝ (Fin (n + 1)))), (coeff x).IsSymm
  /-- Uniform ellipticity $\alpha \|\eta\|_2^2 \le (\mathbf{A}(x)\eta)\cdot\eta \le
  \beta \|\eta\|_2^2$ on $\Omega$. -/
  elliptic :
    UniformlyEllipticOn (domain : Set (EuclideanSpace ℝ (Fin (n + 1)))) coeff alpha beta

namespace EllipticCoefficient

variable {n : ℕ} (E : EllipticCoefficient n)

/-- The underlying set of $\Omega \subset \mathbb{R}^{n+1}$. -/
abbrev domSet : Set (EuclideanSpace ℝ (Fin (n + 1))) := E.domain

/-- The lower ellipticity constant $\alpha$ is positive. -/
theorem alpha_pos : 0 < E.alpha := (uniformlyEllipticOn_iff.mp E.elliptic).1

/-- The lower ellipticity constant does not exceed the upper ellipticity constant. -/
theorem alpha_le_beta : E.alpha ≤ E.beta := (uniformlyEllipticOn_iff.mp E.elliptic).2.1

/-- The upper ellipticity constant $\beta$ is positive. -/
theorem beta_pos : 0 < E.beta := lt_of_lt_of_le E.alpha_pos E.alpha_le_beta

/-- A bounded open domain has finite Lebesgue volume. -/
theorem volume_ne_top : volume E.domSet ≠ ∞ :=
  E.isBounded.measure_lt_top.ne

/-- The restricted Lebesgue measure on $\Omega$ is finite. -/
theorem isFiniteMeasure : IsFiniteMeasure (volume.restrict E.domSet) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact E.isBounded.measure_lt_top⟩

/-- The diffusion energy integrand belongs to $L^\infty(\Omega)$. -/
theorem memLp_energyIntegrand :
    MemLp (fun x ↦ energyIntegrand (E.coeff x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) x)
        ((0 : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x)) ⊤
      (volume.restrict E.domSet) :=
  memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) E.beta_pos.le E.measurable
    aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ E.elliptic.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- The energy bilinear form $a(u, v) = \int_\Omega (\mathbf{A}\nabla u)\cdot\nabla v\,\mathrm{d}x$
on $H^1(\Omega)$. -/
noncomputable def energyForm (u v : W1p volume E.domain 2) : ℝ :=
  energyFormH1 E.coeff 0 0 u v

/-- Definition unfolding lemma for `EllipticCoefficient.energyForm`. -/
theorem energyForm_def (u v : W1p volume E.domain 2) :
    E.energyForm u v = energyFormH1 E.coeff 0 0 u v := by rfl

/-- The energy bilinear form is symmetric. -/
theorem energyForm_symm (u v : W1p volume E.domain 2) :
    E.energyForm u v = E.energyForm v u :=
  energyFormH1_comm_of_isSymm_ae E.symm u v

@[simp] theorem energyForm_zero_left (v : W1p volume E.domain 2) : E.energyForm 0 v = 0 :=
  energyFormH1_zero_left E.coeff 0 0 v

@[simp] theorem energyForm_zero_right (u : W1p volume E.domain 2) : E.energyForm u 0 = 0 :=
  energyFormH1_zero_right E.coeff 0 0 u

theorem energyForm_add_left (u₁ u₂ v : W1p volume E.domain 2) :
    E.energyForm (u₁ + u₂) v = E.energyForm u₁ v + E.energyForm u₂ v :=
  energyFormH1_add_left E.memLp_energyIntegrand u₁ v u₂

theorem energyForm_add_right (u v₁ v₂ : W1p volume E.domain 2) :
    E.energyForm u (v₁ + v₂) = E.energyForm u v₁ + E.energyForm u v₂ :=
  energyFormH1_add_right E.memLp_energyIntegrand u v₁ v₂

theorem energyForm_sub_left (u₁ u₂ v : W1p volume E.domain 2) :
    E.energyForm (u₁ - u₂) v = E.energyForm u₁ v - E.energyForm u₂ v :=
  energyFormH1_sub_left E.memLp_energyIntegrand u₁ v u₂

theorem energyForm_sub_right (u v₁ v₂ : W1p volume E.domain 2) :
    E.energyForm u (v₁ - v₂) = E.energyForm u v₁ - E.energyForm u v₂ := by
  rw [E.energyForm_symm, E.energyForm_sub_left, E.energyForm_symm v₁, E.energyForm_symm v₂]

@[simp] theorem energyForm_smul_left (c : ℝ) (u v : W1p volume E.domain 2) :
    E.energyForm (c • u) v = c * E.energyForm u v :=
  energyFormH1_smul_left E.coeff 0 0 c u v

@[simp] theorem energyForm_smul_right (c : ℝ) (u v : W1p volume E.domain 2) :
    E.energyForm u (c • v) = c * E.energyForm u v :=
  energyFormH1_smul_right E.coeff 0 0 c u v

@[simp] theorem energyForm_neg_left (u v : W1p volume E.domain 2) :
    E.energyForm (-u) v = -E.energyForm u v :=
  energyFormH1_neg_left E.coeff 0 0 u v

@[simp] theorem energyForm_neg_right (u v : W1p volume E.domain 2) :
    E.energyForm u (-v) = -E.energyForm u v := by
  rw [E.energyForm_symm, E.energyForm_neg_left, E.energyForm_symm]

theorem energyForm_sum_left {ι : Type*} (s : Finset ι) (u : ι → W1p volume E.domain 2)
    (v : W1p volume E.domain 2) :
    E.energyForm (∑ i ∈ s, u i) v = ∑ i ∈ s, E.energyForm (u i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, E.energyForm_add_left, ih, Finset.sum_insert ha]

theorem energyForm_sum_right {ι : Type*} (s : Finset ι) (u : W1p volume E.domain 2)
    (v : ι → W1p volume E.domain 2) :
    E.energyForm u (∑ i ∈ s, v i) = ∑ i ∈ s, E.energyForm u (v i) := by
  rw [E.energyForm_symm, E.energyForm_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ E.energyForm_symm _ _

/-- Lower ellipticity bound $\alpha \|\nabla u\|_{L^2(\Omega)}^2 \le a(u, u)$. -/
theorem alpha_mul_norm_gradient_sq_le_energyForm (u : W1p volume E.domain 2) :
    E.alpha * ‖W1p.gradient u‖ ^ 2 ≤ E.energyForm u u :=
  E.elliptic.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0)
    E.measurable aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)
    (fun _ _ ↦ le_rfl) u

/-- Upper ellipticity bound $a(u, u) \le \beta \|\nabla u\|_{L^2(\Omega)}^2$. -/
theorem energyForm_self_le_beta_mul_norm_gradient_sq (u : W1p volume E.domain 2) :
    E.energyForm u u ≤ E.beta * ‖W1p.gradient u‖ ^ 2 := by
  rw [energyForm_def, energyFormH1_zero_zero_eq_setIntegral,
    ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, ← integral_const_mul]
  have hint_lhs : Integrable
      (fun x ↦ matrixBilinearForm (E.coeff x) (W1p.gradient u x) (W1p.gradient u x))
      (volume.restrict E.domSet) := by
    have h0 := integrable_energyIntegrand_jetField E.memLp_energyIntegrand u u
    simpa [jetField_apply] using h0
  have hint_rhs : Integrable (fun x ↦ E.beta * ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict E.domSet) := by
    have h0 := (integrable_norm_jetField_snd_sq u).const_mul E.beta
    simpa [jetField_apply] using h0
  refine integral_mono_ae hint_lhs hint_rhs ?_
  filter_upwards [ae_restrict_mem E.domain.isOpen.measurableSet] with x hx
  have h := E.elliptic.toQuadraticForm'_le hx (W1p.gradient u x)
  simpa [Matrix.toQuadraticForm'_apply, matrixBilinearForm_apply] using h

/-- The energy form is positive semidefinite on $H^1(\Omega)$. -/
theorem energyForm_self_nonneg (u : W1p volume E.domain 2) : 0 ≤ E.energyForm u u :=
  le_trans (mul_nonneg E.alpha_pos.le (sq_nonneg _))
    (E.alpha_mul_norm_gradient_sq_le_energyForm u)

/-- The energy seminorm $\|u\|_a = \sqrt{a(u, u)}$ on $H^1(\Omega)$. -/
noncomputable def energyNorm (u : W1p volume E.domain 2) : ℝ :=
  Real.sqrt (E.energyForm u u)

/-- Definition unfolding lemma for `EllipticCoefficient.energyNorm`. -/
theorem energyNorm_def (u : W1p volume E.domain 2) :
    E.energyNorm u = Real.sqrt (E.energyForm u u) := by rfl

theorem energyNorm_nonneg (u : W1p volume E.domain 2) : 0 ≤ E.energyNorm u :=
  Real.sqrt_nonneg _

@[simp] theorem energyNorm_sq (u : W1p volume E.domain 2) :
    E.energyNorm u ^ 2 = E.energyForm u u :=
  Real.sq_sqrt (E.energyForm_self_nonneg u)

@[simp] theorem energyNorm_zero : E.energyNorm 0 = 0 := by
  simp [energyNorm]

@[simp] theorem energyNorm_neg (u : W1p volume E.domain 2) :
    E.energyNorm (-u) = E.energyNorm u := by
  simp [energyNorm]

theorem energyNorm_smul (c : ℝ) (u : W1p volume E.domain 2) :
    E.energyNorm (c • u) = |c| * E.energyNorm u := by
  rw [energyNorm_def, energyNorm_def, energyForm_smul_left, energyForm_smul_right, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Cauchy–Schwarz inequality $|a(u, v)| \le \|u\|_a \|v\|_a$. -/
theorem abs_energyForm_le_energyNorm_mul (u v : W1p volume E.domain 2) :
    |E.energyForm u v| ≤ E.energyNorm u * E.energyNorm v := by
  have hquad : ∀ t : ℝ, 0 ≤ E.energyForm u u * t ^ 2 + 2 * E.energyForm u v * t +
      E.energyForm v v := by
    intro t
    have h := E.energyForm_self_nonneg (t • u + v)
    rw [E.energyForm_add_left, E.energyForm_add_right, E.energyForm_add_right,
      E.energyForm_smul_left, E.energyForm_smul_right, E.energyForm_smul_left,
      E.energyForm_smul_right, E.energyForm_symm v u] at h
    linarith
  have hdisc : (E.energyForm u v) ^ 2 ≤ E.energyForm u u * E.energyForm v v := by
    by_cases hu : E.energyForm u u = 0
    · by_contra hgt
      push Not at hgt
      have hne : E.energyForm u v ≠ 0 := by
        intro hz; rw [hz, hu] at hgt; norm_num at hgt
      have h1 := hquad (-(E.energyForm v v + 1) / (2 * E.energyForm u v))
      rw [hu] at h1
      have h2 : 2 * E.energyForm u v * (-(E.energyForm v v + 1) / (2 * E.energyForm u v)) =
          -(E.energyForm v v + 1) := by field_simp [hne]
      linarith
    · have hpos : 0 < E.energyForm u u :=
        lt_of_le_of_ne (E.energyForm_self_nonneg u) (Ne.symm hu)
      have h1 := hquad (-E.energyForm u v / E.energyForm u u)
      have h2 : E.energyForm u u * (-E.energyForm u v / E.energyForm u u) ^ 2 +
          2 * E.energyForm u v * (-E.energyForm u v / E.energyForm u u) + E.energyForm v v =
          (E.energyForm u u * E.energyForm v v - (E.energyForm u v) ^ 2) / E.energyForm u u := by
        field_simp [hpos.ne']; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
  have hsq : |E.energyForm u v| ^ 2 ≤ (E.energyNorm u * E.energyNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, E.energyNorm_sq, E.energyNorm_sq]
    exact hdisc
  nlinarith [abs_nonneg (E.energyForm u v), mul_nonneg (E.energyNorm_nonneg u)
    (E.energyNorm_nonneg v)]

/-- Triangle inequality for the energy norm. -/
theorem energyNorm_add_le (u v : W1p volume E.domain 2) :
    E.energyNorm (u + v) ≤ E.energyNorm u + E.energyNorm v := by
  have hsq : E.energyNorm (u + v) ^ 2 ≤ (E.energyNorm u + E.energyNorm v) ^ 2 := by
    rw [E.energyNorm_sq, E.energyForm_add_left, E.energyForm_add_right, E.energyForm_add_right,
      E.energyForm_symm v u, add_sq, E.energyNorm_sq, E.energyNorm_sq]
    have hcs := (abs_le.mp (E.abs_energyForm_le_energyNorm_mul u v)).2
    linarith
  nlinarith [E.energyNorm_nonneg (u + v), E.energyNorm_nonneg u, E.energyNorm_nonneg v]

theorem energyNorm_sum_le {ι : Type*} (s : Finset ι) (u : ι → W1p volume E.domain 2) :
    E.energyNorm (∑ i ∈ s, u i) ≤ ∑ i ∈ s, E.energyNorm (u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (E.energyNorm_add_le _ _).trans (add_le_add le_rfl ih)

theorem energyNorm_sub_comm (u v : W1p volume E.domain 2) :
    E.energyNorm (u - v) = E.energyNorm (v - u) := by
  rw [← neg_sub, E.energyNorm_neg]

theorem energyNorm_sub_le (u v w : W1p volume E.domain 2) :
    E.energyNorm (u - w) ≤ E.energyNorm (u - v) + E.energyNorm (v - w) := by
  simpa [sub_add_sub_cancel] using E.energyNorm_add_le (u - v) (v - w)

/-- Lower gradient bound $\sqrt{\alpha}\,\|\nabla u\|_{L^2(\Omega)} \le \|u\|_a$. -/
theorem sqrt_alpha_mul_norm_gradient_le_energyNorm (u : W1p volume E.domain 2) :
    Real.sqrt E.alpha * ‖W1p.gradient u‖ ≤ E.energyNorm u := by
  have hsq : (Real.sqrt E.alpha * ‖W1p.gradient u‖) ^ 2 ≤ E.energyNorm u ^ 2 := by
    rw [mul_pow, Real.sq_sqrt E.alpha_pos.le, E.energyNorm_sq]
    exact E.alpha_mul_norm_gradient_sq_le_energyForm u
  nlinarith [mul_nonneg (Real.sqrt_nonneg E.alpha) (norm_nonneg (W1p.gradient u)),
    E.energyNorm_nonneg u]

/-- Upper gradient bound $\|u\|_a \le \sqrt{\beta}\,\|\nabla u\|_{L^2(\Omega)}$. -/
theorem energyNorm_le_sqrt_beta_mul_norm_gradient (u : W1p volume E.domain 2) :
    E.energyNorm u ≤ Real.sqrt E.beta * ‖W1p.gradient u‖ := by
  have hsq : E.energyNorm u ^ 2 ≤ (Real.sqrt E.beta * ‖W1p.gradient u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt E.beta_pos.le, E.energyNorm_sq]
    exact E.energyForm_self_le_beta_mul_norm_gradient_sq u
  nlinarith [mul_nonneg (Real.sqrt_nonneg E.beta) (norm_nonneg (W1p.gradient u)),
    E.energyNorm_nonneg u]

/-- Sharp Poincaré–Friedrichs $L^2$-to-energy bound on $H^1_0(\Omega)$:
$\|u\|_{L^2(\Omega)} \le \frac{\mathrm{diam}(\Omega)}{\pi \sqrt{\alpha}} \|u\|_a$. -/
theorem norm_value_le_diam_div_pi_sqrt_alpha_mul_energyNorm (u : W1p0 volume E.domain 2) :
    ‖W1p.value (u : W1p volume E.domain 2)‖ ≤
      (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) *
        E.energyNorm (u : W1p volume E.domain 2) := by
  have hpf := Sobolev.norm_value_le_diam_div_pi_mul_norm_gradient E.isBounded u
  have hgr := E.sqrt_alpha_mul_norm_gradient_le_energyNorm (u : W1p volume E.domain 2)
  have hsq_pos : 0 < Real.sqrt E.alpha := Real.sqrt_pos.mpr E.alpha_pos
  have hgr' : ‖W1p.gradient (u : W1p volume E.domain 2)‖ ≤
      E.energyNorm (u : W1p volume E.domain 2) / Real.sqrt E.alpha :=
    (le_div_iff₀' hsq_pos).mpr hgr
  calc
    ‖W1p.value (u : W1p volume E.domain 2)‖
        ≤ (Metric.diam E.domSet / π) * ‖W1p.gradient (u : W1p volume E.domain 2)‖ := hpf
    _ ≤ (Metric.diam E.domSet / π) *
            (E.energyNorm (u : W1p volume E.domain 2) / Real.sqrt E.alpha) :=
          mul_le_mul_of_nonneg_left hgr' (div_nonneg Metric.diam_nonneg Real.pi_pos.le)
    _ = (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) *
            E.energyNorm (u : W1p volume E.domain 2) := by ring

/-- Sharp Poincaré–Friedrichs $H^1$-to-energy bound on $H^1_0(\Omega)$:
$\|u\|_{H^1(\Omega)} \le \frac{1 + \mathrm{diam}(\Omega)/\pi}{\sqrt{\alpha}} \|u\|_a$. -/
theorem norm_w1p_le_one_add_diam_div_pi_sqrt_alpha_mul_energyNorm (u : W1p0 volume E.domain 2) :
    ‖(u : W1p volume E.domain 2)‖ ≤
      ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) *
        E.energyNorm (u : W1p volume E.domain 2) := by
  have hpf := Sobolev.norm_w1p0_le_one_add_diam_div_pi_mul_norm_gradient E.isBounded u
  have hgr := E.sqrt_alpha_mul_norm_gradient_le_energyNorm (u : W1p volume E.domain 2)
  have hsq_pos : 0 < Real.sqrt E.alpha := Real.sqrt_pos.mpr E.alpha_pos
  have hgr' : ‖W1p.gradient (u : W1p volume E.domain 2)‖ ≤
      E.energyNorm (u : W1p volume E.domain 2) / Real.sqrt E.alpha :=
    (le_div_iff₀' hsq_pos).mpr hgr
  have hconst : 0 ≤ 1 + Metric.diam E.domSet / π :=
    add_nonneg zero_le_one (div_nonneg Metric.diam_nonneg Real.pi_pos.le)
  calc
    ‖(u : W1p volume E.domain 2)‖
        ≤ (1 + Metric.diam E.domSet / π) * ‖W1p.gradient (u : W1p volume E.domain 2)‖ := hpf
    _ ≤ (1 + Metric.diam E.domSet / π) *
            (E.energyNorm (u : W1p volume E.domain 2) / Real.sqrt E.alpha) :=
          mul_le_mul_of_nonneg_left hgr' hconst
    _ = ((1 + Metric.diam E.domSet / π) / Real.sqrt E.alpha) *
            E.energyNorm (u : W1p volume E.domain 2) := by ring

/-- On $H^1_0(\Omega)$, the energy norm vanishes if and only if $u = 0$. -/
theorem energyNorm_eq_zero_iff (u : W1p0 volume E.domain 2) :
    E.energyNorm (u : W1p volume E.domain 2) = 0 ↔ u = 0 := by
  constructor
  · intro h
    have hnorm := E.norm_w1p_le_one_add_diam_div_pi_sqrt_alpha_mul_energyNorm u
    rw [h, mul_zero] at hnorm
    exact Subtype.ext (norm_le_zero_iff.mp hnorm)
  · rintro rfl; simp

/-- Restriction of an elliptic problem on $\Omega$ to an open subdomain $\omega \subseteq \Omega$.
-/
@[expose] def restrict (ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hω : ω ≤ E.domain) :
    EllipticCoefficient n where
  domain := ω
  isBounded := E.isBounded.subset (SetLike.coe_subset_coe.mpr hω)
  coeff := E.coeff
  alpha := E.alpha
  beta := E.beta
  measurable :=
    E.measurable.mono_measure (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hω) le_rfl)
  symm := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hω) E.symm
  elliptic := E.elliptic.mono_set (SetLike.coe_subset_coe.mpr hω)

@[simp] theorem restrict_domain (ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hω : ω ≤ E.domain) :
    (E.restrict ω hω).domain = ω := rfl

@[simp] theorem restrict_coeff (ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hω : ω ≤ E.domain) :
    (E.restrict ω hω).coeff = E.coeff := rfl

@[simp] theorem restrict_alpha (ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hω : ω ≤ E.domain) :
    (E.restrict ω hω).alpha = E.alpha := rfl

@[simp] theorem restrict_beta (ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))) (hω : ω ≤ E.domain) :
    (E.restrict ω hω).beta = E.beta := rfl

/-! ### Galerkin and continuous solution operators via the energy Hilbert structure -/

/-- Private wrapper used to equip an opaque normed space `H` with an equivalent symmetric positive
definite bilinear form as an inner product, avoiding instance clashes with `H`'s original norm. -/
private structure FormWrap (H : Type*) where
  val : H

private theorem existsUnique_riesz_of_equiv_form_submodule
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (W : Submodule ℝ H) (hclosed : IsClosed (W : Set H))
    (B : H → H → ℝ)
    (hB_symm : ∀ u v, B u v = B v u)
    (hB_add : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hB_smul : ∀ c u v, B (c • u) v = c * B u v)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlower : ∀ u ∈ W, c₁ * ‖u‖ ^ 2 ≤ B u u)
    (hupper : ∀ u ∈ W, B u u ≤ c₂ * ‖u‖ ^ 2)
    (L : H → ℝ)
    (hL_add : ∀ u v, L (u + v) = L u + L v)
    (hL_smul : ∀ c u, L (c • u) = c * L u)
    {M : ℝ} (hM : 0 ≤ M) (hL_bound : ∀ u ∈ W, |L u| ≤ M * ‖u‖) :
    ∃! u : W, ∀ v ∈ W, B u.1 v = L v := by
  have _ : CompleteSpace W := hclosed.completeSpace_coe
  let e : FormWrap W ≃ W := ⟨FormWrap.val, FormWrap.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : AddCommGroup (FormWrap W) := e.addCommGroup
  let _ : Module ℝ (FormWrap W) :=
    { smul := fun c u ↦ ⟨c • u.val⟩
      one_smul := fun a ↦ congrArg FormWrap.mk (one_smul ℝ a.val)
      mul_smul := fun c d a ↦ congrArg FormWrap.mk (mul_smul c d a.val)
      smul_zero := fun c ↦ congrArg FormWrap.mk (smul_zero c)
      smul_add := fun c a b ↦ congrArg FormWrap.mk (smul_add c a.val b.val)
      add_smul := fun c d a ↦ congrArg FormWrap.mk (add_smul c d a.val)
      zero_smul := fun a ↦ congrArg FormWrap.mk (zero_smul ℝ a.val) }
  have hval_add : ∀ u v : FormWrap W, (u + v).val = u.val + v.val := fun _ _ ↦ rfl
  have hval_sub : ∀ u v : FormWrap W, (u - v).val = u.val - v.val := fun _ _ ↦ rfl
  have hval_smul : ∀ (c : ℝ) (u : FormWrap W), (c • u).val = c • u.val := fun _ _ ↦ rfl
  let core : InnerProductSpace.Core ℝ (FormWrap W) :=
    { inner := fun u v ↦ B u.val.1 v.val.1
      conj_inner_symm := fun u v ↦ by simpa using hB_symm v.val.1 u.val.1
      re_inner_nonneg := fun u ↦ by
        simpa using le_trans (mul_nonneg hc₁.le (sq_nonneg ‖u.val.1‖)) (hlower u.val.1 u.val.2)
      definite := fun u hu ↦ by
        have hle : c₁ * ‖u.val.1‖ ^ 2 ≤ 0 := hu ▸ hlower u.val.1 u.val.2
        have hsq : ‖u.val.1‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc₁
        have h0 : ‖u.val.1‖ = 0 := by nlinarith [norm_nonneg u.val.1]
        cases u with | mk w => exact congrArg FormWrap.mk (Subtype.ext (norm_eq_zero.mp h0))
      add_left := fun u v w ↦ by rw [hval_add]; exact hB_add u.val.1 v.val.1 w.val.1
      smul_left := fun u v c ↦ by
        simp only [hval_smul, conj_trivial]; exact hB_smul c u.val.1 v.val.1 }
  let _ : NormedAddCommGroup (FormWrap W) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (FormWrap W) := InnerProductSpace.ofCore core.toCore
  have hinner_eq : ∀ u v : FormWrap W, ⟪u, v⟫_ℝ = B u.val.1 v.val.1 := fun _ _ ↦ rfl
  have hnorm_sq : ∀ u : FormWrap W, ‖u‖ ^ 2 = B u.val.1 u.val.1 := fun u ↦ by
    rw [← real_inner_self_eq_norm_sq, hinner_eq]
  have hnorm_val_le : ∀ u : FormWrap W, ‖u.val‖ ≤ (1 / Real.sqrt c₁) * ‖u‖ := fun u ↦ by
    have hsq : ‖u.val‖ ^ 2 ≤ ((1 / Real.sqrt c₁) * ‖u‖) ^ 2 := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hc₁.le, hnorm_sq]
      have h1 := mul_le_mul_of_nonneg_left (hlower u.val.1 u.val.2) (inv_nonneg.mpr hc₁.le)
      have hc : c₁⁻¹ * (c₁ * ‖u.val.1‖ ^ 2) = ‖u.val.1‖ ^ 2 := by field_simp [hc₁.ne']
      simpa [div_eq_inv_mul, hc] using h1
    nlinarith [norm_nonneg u.val, mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg c₁))
      (norm_nonneg u)]
  have hnorm_le_val : ∀ u : FormWrap W, ‖u‖ ≤ Real.sqrt c₂ * ‖u.val‖ := fun u ↦ by
    have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt c₂ * ‖u.val‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₂.le, hnorm_sq]
      exact hupper u.val.1 u.val.2
    nlinarith [norm_nonneg u, mul_nonneg (Real.sqrt_nonneg c₂) (norm_nonneg u.val)]
  have _ : CompleteSpace (FormWrap W) := by
    refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
    have hinv_pos : 0 < 1 / Real.sqrt c₁ := div_pos zero_lt_one (Real.sqrt_pos.mpr hc₁)
    have hsW : CauchySeq (fun k ↦ (s k).val) := by
      rw [Metric.cauchySeq_iff] at hs ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hs (ε / (1 / Real.sqrt c₁)) (div_pos hε hinv_pos)
      refine ⟨N, fun k hk m hm ↦ ?_⟩
      have hdist := hN k hk m hm
      rw [dist_eq_norm] at hdist ⊢
      calc
        ‖(s k).val - (s m).val‖ = ‖(s k - s m).val‖ := by rw [hval_sub]
        _ ≤ (1 / Real.sqrt c₁) * ‖s k - s m‖ := hnorm_val_le (s k - s m)
        _ < (1 / Real.sqrt c₁) * (ε / (1 / Real.sqrt c₁)) :=
            mul_lt_mul_of_pos_left hdist hinv_pos
        _ = ε := mul_div_cancel₀ ε hinv_pos.ne'
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hsW
    refine ⟨⟨w⟩, ?_⟩
    rw [Metric.tendsto_atTop] at hw ⊢
    intro ε hε
    have hc₂_pos : 0 < Real.sqrt c₂ := Real.sqrt_pos.mpr hc₂
    obtain ⟨N, hN⟩ := hw (ε / Real.sqrt c₂) (div_pos hε hc₂_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdist := hN k hk
    rw [dist_eq_norm] at hdist ⊢
    calc
      ‖s k - ⟨w⟩‖ ≤ Real.sqrt c₂ * ‖(s k - ⟨w⟩).val‖ := hnorm_le_val (s k - ⟨w⟩)
      _ = Real.sqrt c₂ * ‖(s k).val - w‖ := by rw [hval_sub]
      _ < Real.sqrt c₂ * (ε / Real.sqrt c₂) := mul_lt_mul_of_pos_left hdist hc₂_pos
      _ = ε := mul_div_cancel₀ ε hc₂_pos.ne'
  let ℓ : StrongDual ℝ (FormWrap W) :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ L v.val.1
        map_add' := fun u v ↦ by rw [hval_add]; exact hL_add u.val.1 v.val.1
        map_smul' := fun c u ↦ by
          simp only [hval_smul, RingHom.id_apply, smul_eq_mul]; exact hL_smul c u.val.1 }
      (M * (1 / Real.sqrt c₁)) fun v ↦ by
        rw [Real.norm_eq_abs]
        calc
          |L v.val.1| ≤ M * ‖v.val.1‖ := hL_bound v.val.1 v.val.2
          _ ≤ M * ((1 / Real.sqrt c₁) * ‖v‖) := mul_le_mul_of_nonneg_left (hnorm_val_le v) hM
          _ = M * (1 / Real.sqrt c₁) * ‖v‖ := by ring
  let u₀ : FormWrap W := (InnerProductSpace.toDual ℝ (FormWrap W)).symm ℓ
  refine ⟨u₀.val, fun v hv ↦ ?_, fun u hu ↦ ?_⟩
  · have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := ℓ) (x := (⟨⟨v, hv⟩⟩ : FormWrap W))
    exact h
  · have hmem : u.1 - u₀.val.1 ∈ W := W.sub_mem u.2 u₀.val.2
    have hdiff : B (u.1 - u₀.val.1) (u.1 - u₀.val.1) = 0 := by
      have hsub_u : B u.1 (u.1 - u₀.val.1) = L (u.1 - u₀.val.1) := hu _ hmem
      have hsub_u₀ : B u₀.val.1 (u.1 - u₀.val.1) = L (u.1 - u₀.val.1) :=
        InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := ℓ)
          (x := (⟨⟨u.1 - u₀.val.1, hmem⟩⟩ : FormWrap W))
      have hneg : B (-u₀.val.1) (u.1 - u₀.val.1) = -B u₀.val.1 (u.1 - u₀.val.1) := by
        simpa using hB_smul (-1) u₀.val.1 (u.1 - u₀.val.1)
      calc
        B (u.1 - u₀.val.1) (u.1 - u₀.val.1) = B (u.1 + -u₀.val.1) (u.1 - u₀.val.1) := by
            rw [sub_eq_add_neg]
        _ = B u.1 (u.1 - u₀.val.1) + B (-u₀.val.1) (u.1 - u₀.val.1) :=
            hB_add u.1 (-u₀.val.1) (u.1 - u₀.val.1)
        _ = 0 := by rw [hneg, hsub_u, hsub_u₀]; ring
    have hle : c₁ * ‖u.1 - u₀.val.1‖ ^ 2 ≤ 0 := hdiff ▸ hlower _ hmem
    have hsq : ‖u.1 - u₀.val.1‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc₁
    have h0 : ‖u.1 - u₀.val.1‖ = 0 := by nlinarith [norm_nonneg (u.1 - u₀.val.1)]
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp h0))

private theorem existsUnique_galerkinSol
    (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2)
    (hclosed : IsClosed (W : Set (W1p volume E.domain 2)))
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    ∃! u : W, ∀ v ∈ W, E.energyForm u.1 v = ⟪f, W1p.value v⟫_ℝ := by
  let D : ℝ := 1 + Metric.diam E.domSet / π
  have hD_pos : 0 < D :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg Metric.diam_nonneg Real.pi_pos.le)
  have hc₁ : 0 < E.alpha / D ^ 2 := div_pos E.alpha_pos (sq_pos_of_pos hD_pos)
  exact existsUnique_riesz_of_equiv_form_submodule (H := W1p volume E.domain 2) W hclosed
    E.energyForm E.energyForm_symm E.energyForm_add_left E.energyForm_smul_left
    hc₁ E.beta_pos
    (fun u hu ↦ by
      have h1 : ‖u‖ ≤ (D / Real.sqrt E.alpha) * E.energyNorm u :=
        E.norm_w1p_le_one_add_diam_div_pi_sqrt_alpha_mul_energyNorm ⟨u, hW hu⟩
      have hsq := pow_le_pow_left₀ (norm_nonneg u) h1 2
      rw [mul_pow, div_pow, Real.sq_sqrt E.alpha_pos.le, E.energyNorm_sq] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq hc₁.le
      have hcancel : (E.alpha / D ^ 2) * (D ^ 2 / E.alpha) = 1 := by
        field_simp [hD_pos.ne', E.alpha_pos.ne']
      rw [← mul_assoc, hcancel, one_mul] at hmul
      exact hmul)
    (fun u _ ↦ (E.energyForm_self_le_beta_mul_norm_gradient_sq u).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (W1p.norm_gradient_le u) 2)
        E.beta_pos.le))
    (fun v ↦ ⟪f, W1p.value v⟫_ℝ)
    (fun u v ↦ by
      have hval : W1p.value (u + v) = W1p.value u + W1p.value v := by
        rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
      rw [hval, inner_add_right])
    (fun c u ↦ by
      have hval : W1p.value (c • u) = c • W1p.value u := by
        rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
      rw [hval, real_inner_smul_right])
    (norm_nonneg f)
    (fun u _ ↦ (abs_real_inner_le_norm f (W1p.value u)).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_value_le u) (norm_nonneg f)))

/-- The discrete Galerkin solution operator $\mathcal{A}_W^{-1} : L^2(\Omega) \to W$ on any closed
(in particular finite-dimensional) subspace $W \subseteq H^1_0(\Omega)$. -/
noncomputable def galerkinSolOp (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2) (hclosed : IsClosed (W : Set (W1p volume E.domain 2)))
    (f : Lp ℝ 2 (volume.restrict E.domSet)) : W :=
  (E.existsUnique_galerkinSol W hW hclosed f).choose

/-- Variational characterization of the Galerkin solution operator on $W$. -/
theorem energyForm_galerkinSolOp_eq (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2) (hclosed : IsClosed (W : Set (W1p volume E.domain 2)))
    (f : Lp ℝ 2 (volume.restrict E.domSet)) {v : W1p volume E.domain 2} (hv : v ∈ W) :
    E.energyForm (E.galerkinSolOp W hW hclosed f).1 v = ⟪f, W1p.value v⟫_ℝ :=
  (E.existsUnique_galerkinSol W hW hclosed f).choose_spec.1 v hv

/-- Uniqueness of the Galerkin solution on $W$. -/
theorem eq_galerkinSolOp (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2) (hclosed : IsClosed (W : Set (W1p volume E.domain 2)))
    {f : Lp ℝ 2 (volume.restrict E.domSet)} {u : W}
    (hu : ∀ v ∈ W, E.energyForm u.1 v = ⟪f, W1p.value v⟫_ℝ) :
    u = E.galerkinSolOp W hW hclosed f :=
  (E.existsUnique_galerkinSol W hW hclosed f).choose_spec.2 u hu

theorem galerkinSolOp_add (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2) (hclosed : IsClosed (W : Set (W1p volume E.domain 2)))
    (f g : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.galerkinSolOp W hW hclosed (f + g) =
      E.galerkinSolOp W hW hclosed f + E.galerkinSolOp W hW hclosed g := by
  symm
  refine E.eq_galerkinSolOp W hW hclosed fun v hv ↦ ?_
  change E.energyForm ((E.galerkinSolOp W hW hclosed f).1 + (E.galerkinSolOp W hW hclosed g).1) v
    = _
  rw [E.energyForm_add_left, E.energyForm_galerkinSolOp_eq W hW hclosed f hv,
    E.energyForm_galerkinSolOp_eq W hW hclosed g hv, inner_add_left]

theorem galerkinSolOp_smul (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2) (hclosed : IsClosed (W : Set (W1p volume E.domain 2)))
    (c : ℝ) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.galerkinSolOp W hW hclosed (c • f) = c • E.galerkinSolOp W hW hclosed f := by
  symm
  refine E.eq_galerkinSolOp W hW hclosed fun v hv ↦ ?_
  change E.energyForm (c • (E.galerkinSolOp W hW hclosed f).1) v = _
  rw [E.energyForm_smul_left, E.energyForm_galerkinSolOp_eq W hW hclosed f hv, real_inner_smul_left]

@[simp] theorem galerkinSolOp_zero (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2) (hclosed : IsClosed (W : Set (W1p volume E.domain 2))) :
    E.galerkinSolOp W hW hclosed 0 = 0 := by
  symm
  refine E.eq_galerkinSolOp W hW hclosed fun v _ ↦ ?_
  change E.energyForm 0 v = _
  rw [E.energyForm_zero_left, inner_zero_left]

theorem galerkinSolOp_sum {ι : Type*} (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2) (hclosed : IsClosed (W : Set (W1p volume E.domain 2)))
    (s : Finset ι) (f : ι → Lp ℝ 2 (volume.restrict E.domSet)) :
    E.galerkinSolOp W hW hclosed (∑ i ∈ s, f i) =
      ∑ i ∈ s, E.galerkinSolOp W hW hclosed (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      calc
        E.galerkinSolOp W hW hclosed (∑ i ∈ insert a s, f i)
            = E.galerkinSolOp W hW hclosed (f a + ∑ i ∈ s, f i) := by rw [Finset.sum_insert ha]
        _ = E.galerkinSolOp W hW hclosed (f a) + E.galerkinSolOp W hW hclosed (∑ i ∈ s, f i) :=
              E.galerkinSolOp_add W hW hclosed _ _
        _ = E.galerkinSolOp W hW hclosed (f a) + ∑ i ∈ s, E.galerkinSolOp W hW hclosed (f i) :=
              congrArg (E.galerkinSolOp W hW hclosed (f a) + ·) ih
        _ = ∑ i ∈ insert a s, E.galerkinSolOp W hW hclosed (f i) := (Finset.sum_insert ha).symm

/-- The continuous solution operator $\mathcal{A}^{-1} : L^2(\Omega) \to H^1_0(\Omega)$ of the
weak elliptic problem $a(\mathcal{A}^{-1} f, v) = (f, v)_{L^2(\Omega)}$. -/
noncomputable def solOp (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    W1p0 volume E.domain 2 :=
  E.galerkinSolOp (W1p0 volume E.domain 2) le_rfl (w1p0Submodule volume E.domain 2).isClosed f

/-- Variational characterization of the continuous solution operator $\mathcal{A}^{-1}$. -/
theorem energyForm_solOp_eq (f : Lp ℝ 2 (volume.restrict E.domSet))
    (v : W1p0 volume E.domain 2) :
    E.energyForm (E.solOp f : W1p volume E.domain 2) (v : W1p volume E.domain 2) =
      ⟪f, W1p.value (v : W1p volume E.domain 2)⟫_ℝ :=
  E.energyForm_galerkinSolOp_eq (W1p0 volume E.domain 2) le_rfl
    (w1p0Submodule volume E.domain 2).isClosed f v.2

/-- The continuous solution operator produces a canonical `TauCeti.PDE.IsWeakSolutionDirichlet`.
-/
theorem isWeakSolutionDirichlet_solOp (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    IsWeakSolutionDirichlet E.coeff 0 0 f (E.solOp f) := by
  rw [isWeakSolutionDirichlet_iff]
  intro v
  have h := E.energyForm_solOp_eq f v
  rw [E.energyForm_def, L2.inner_def] at h
  simpa [RCLike.inner_apply, mul_comm] using h

/-- Uniqueness of the continuous weak solution $\mathcal{A}^{-1} f$. -/
theorem eq_solOp {f : Lp ℝ 2 (volume.restrict E.domSet)} {u : W1p0 volume E.domain 2}
    (hu : ∀ v : W1p0 volume E.domain 2,
      E.energyForm (u : W1p volume E.domain 2) (v : W1p volume E.domain 2) =
        ⟪f, W1p.value (v : W1p volume E.domain 2)⟫_ℝ) :
    u = E.solOp f :=
  E.eq_galerkinSolOp (W1p0 volume E.domain 2) le_rfl
    (w1p0Submodule volume E.domain 2).isClosed fun v hv ↦ hu ⟨v, hv⟩

theorem solOp_add (f g : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.solOp (f + g) = E.solOp f + E.solOp g :=
  E.galerkinSolOp_add (W1p0 volume E.domain 2) le_rfl (w1p0Submodule volume E.domain 2).isClosed f g

theorem solOp_smul (c : ℝ) (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.solOp (c • f) = c • E.solOp f :=
  E.galerkinSolOp_smul (W1p0 volume E.domain 2) le_rfl
    (w1p0Submodule volume E.domain 2).isClosed c f

@[simp] theorem solOp_zero : E.solOp 0 = 0 :=
  E.galerkinSolOp_zero (W1p0 volume E.domain 2) le_rfl (w1p0Submodule volume E.domain 2).isClosed

/-- Expansion of the quadratic energy form on a sum:
$a(u + v, u + v) = a(u, u) + 2 a(u, v) + a(v, v)$. -/
theorem energyForm_add_self (u v : W1p volume E.domain 2) :
    E.energyForm (u + v) (u + v) =
      E.energyForm u u + 2 * E.energyForm u v + E.energyForm v v := by
  calc
    E.energyForm (u + v) (u + v)
        = E.energyForm u (u + v) + E.energyForm v (u + v) := E.energyForm_add_left u v (u + v)
    _ = (E.energyForm u u + E.energyForm u v) + (E.energyForm v u + E.energyForm v v) := by
          rw [E.energyForm_add_right u u v, E.energyForm_add_right v u v]
    _ = E.energyForm u u + 2 * E.energyForm u v + E.energyForm v v := by
          rw [E.energyForm_symm v u]; ring

private theorem energyNorm_sub_le_of_energyForm_orth
    (u uW w : W1p volume E.domain 2) (horth : E.energyForm (u - uW) (uW - w) = 0) :
    E.energyNorm (u - uW) ≤ E.energyNorm (u - w) := by
  have hsplit : (u - uW) + (uW - w) = u - w := sub_add_sub_cancel u uW w
  have hpyth : E.energyForm (u - w) (u - w) =
      E.energyForm (u - uW) (u - uW) + E.energyForm (uW - w) (uW - w) := by
    have h1 := E.energyForm_add_self (u - uW) (uW - w)
    have h2 : E.energyForm ((u - uW) + (uW - w)) ((u - uW) + (uW - w)) =
        E.energyForm (u - w) (u - w) := congrArg (fun x ↦ E.energyForm x x) hsplit
    linarith
  have hsq : E.energyNorm (u - uW) ^ 2 ≤ E.energyNorm (u - w) ^ 2 := by
    rw [E.energyNorm_sq, E.energyNorm_sq, hpyth]
    linarith [E.energyForm_self_nonneg (uW - w)]
  nlinarith [E.energyNorm_nonneg (u - uW), E.energyNorm_nonneg (u - w)]

/-- **Céa's lemma in the energy norm**: the Galerkin solution in $W$ minimizes the energy distance
to $\mathcal{A}^{-1} f$ over $W$. -/
theorem cea_energyNorm_le (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2) (hclosed : IsClosed (W : Set (W1p volume E.domain 2)))
    (f : Lp ℝ 2 (volume.restrict E.domSet)) {w : W1p volume E.domain 2} (hw : w ∈ W) :
    E.energyNorm ((E.solOp f : W1p volume E.domain 2) - (E.galerkinSolOp W hW hclosed f).1) ≤
      E.energyNorm ((E.solOp f : W1p volume E.domain 2) - w) := by
  refine E.energyNorm_sub_le_of_energyForm_orth _ _ _ ?_
  have hmem : (E.galerkinSolOp W hW hclosed f).1 - w ∈ W :=
    W.sub_mem (E.galerkinSolOp W hW hclosed f).2 hw
  have hu := E.energyForm_solOp_eq f ⟨(E.galerkinSolOp W hW hclosed f).1 - w, hW hmem⟩
  have huW := E.energyForm_galerkinSolOp_eq W hW hclosed f hmem
  rw [E.energyForm_sub_left, hu, huW, sub_self]

/-- Energy stability bound for any Galerkin solution:
$\|\mathcal{A}_W^{-1} f\|_a \le \frac{\mathrm{diam}(\Omega)}{\pi\sqrt{\alpha}} \|f\|_{L^2(\Omega)}$.
-/
theorem energyNorm_galerkinSolOp_le (W : Submodule ℝ (W1p volume E.domain 2))
    (hW : W ≤ W1p0 volume E.domain 2) (hclosed : IsClosed (W : Set (W1p volume E.domain 2)))
    (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.energyNorm (E.galerkinSolOp W hW hclosed f).1 ≤
      (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ := by
  let uW : W := E.galerkinSolOp W hW hclosed f
  have hsq : E.energyNorm uW.1 ^ 2 ≤
      ((Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖) * E.energyNorm uW.1 := by
    rw [E.energyNorm_sq]
    have heq := E.energyForm_galerkinSolOp_eq W hW hclosed f uW.2
    change E.energyForm uW.1 uW.1 ≤ _
    rw [heq]
    calc
      ⟪f, W1p.value uW.1⟫_ℝ
          ≤ ‖f‖ * ‖W1p.value uW.1‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * ((Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * E.energyNorm uW.1) :=
            mul_le_mul_of_nonneg_left
              (E.norm_value_le_diam_div_pi_sqrt_alpha_mul_energyNorm ⟨uW.1, hW uW.2⟩)
              (norm_nonneg f)
      _ = ((Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖) * E.energyNorm uW.1 := by ring
  by_cases h0 : E.energyNorm uW.1 = 0
  · rw [h0]
    exact mul_nonneg
      (div_nonneg Metric.diam_nonneg (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)))
      (norm_nonneg f)
  · have hpos : 0 < E.energyNorm uW.1 := lt_of_le_of_ne (E.energyNorm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Energy stability bound for the continuous solution operator $\mathcal{A}^{-1}$. -/
theorem energyNorm_solOp_le (f : Lp ℝ 2 (volume.restrict E.domSet)) :
    E.energyNorm (E.solOp f : W1p volume E.domain 2) ≤
      (Metric.diam E.domSet / (π * Real.sqrt E.alpha)) * ‖f‖ :=
  E.energyNorm_galerkinSolOp_le (W1p0 volume E.domain 2) le_rfl
    (w1p0Submodule volume E.domain 2).isClosed f

end EllipticCoefficient

end Papers.arxiv_2407_18671

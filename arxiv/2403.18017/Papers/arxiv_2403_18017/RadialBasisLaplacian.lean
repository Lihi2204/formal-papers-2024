module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Cavoretto, F. Dell'Accio, A. De Rossi,
   A. Sommariva, M. Vianello, "Nonsingularity of unsymmetric Kansa matrices: random collocation
   by MultiQuadrics and Inverse MultiQuadrics", arXiv:2403.18017 (v1),
   https://arxiv.org/abs/2403.18017. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Radial Basis Profiles, Exact Euclidean Laplacians, and Kansa Collocation Matrices

This module formalizes the analytic, differential, and matrix-algebraic foundations of unsymmetric
Kansa radial basis function collocation for the Dirichlet problem of the Poisson equation in
$\mathbb{R}^d$, following R. Cavoretto, F. Dell'Accio, A. De Rossi, A. Sommariva, and M. Vianello,
*Nonsingularity of unsymmetric Kansa matrices: random collocation by MultiQuadrics and Inverse
MultiQuadrics* (`arXiv:2403.18017v1`), under standard Lean axioms.

## Main declarations

* **Scaled radial profiles**: `mqProfile`, `imqProfile`, `powerQuadricProfile`, positivity and
  parity APIs, bridges to `RadialBasis.unnormalizedMultiquadric` and
  `RadialBasis.inverseMultiquadric`, and real analyticity on $\mathbb{R}$
  (`analyticAt_powerQuadricProfile`, `analyticOnNhd_powerQuadricProfile`, `analyticOnNhd_mqProfile`,
  `analyticOnNhd_imqProfile`).
* **Translated Euclidean radial basis functions**: `radialBasis`, `mqBasis`, `imqBasis`,
  `powerQuadricBasis`, center-argument symmetry, unit diagonal evaluation, and global real
  analyticity on `EuclideanSpace ℝ (Fin d)` (`analyticOnNhd_powerQuadricBasis`,
  `analyticOnNhd_mqBasis`, `analyticOnNhd_imqBasis`).
* **Exact $d$-dimensional Euclidean Laplacians and $d = 2$ specializations**:
  `laplacian_radialBasis`, `laplacian_powerQuadricBasis`, `laplacian_mqBasis`,
  `laplacian_imqBasis`, `laplacian_mqBasis_self`, `laplacian_imqBasis_self`, symmetry
  (`laplacian_radialBasis_symm`, `laplacian_powerQuadricBasis_symm`, `laplacian_mqBasis_symm`,
  `laplacian_imqBasis_symm`), global real analyticity (`analyticOnNhd_laplacian_powerQuadricBasis`,
  `analyticOnNhd_laplacian_mqBasis`, `analyticOnNhd_laplacian_imqBasis`), planar ($d = 2$)
  specializations, and three-dimensional counterexamples (`errata_laplacian_mqBasis_dim_three`,
  `errata_laplacian_imqBasis_dim_three`).
* **Dirichlet Poisson collocation and Kansa matrices**: `SolvesDirichletPoisson`, `kansaAnsatz`,
  `SolvesDiscreteDirichletPoisson`, `kansaMatrix`, `mqKansaMatrix`, `imqKansaMatrix`, the linear
  system equivalence `kansaMatrix_mulVec_eq_iff` and unique solvability
  `existsUnique_solvesDiscreteDirichletPoisson_of_isUnit`, the augmented Kansa matrix
  `augmentedKansaMatrix`, the `Fin.snoc` inductive identity
  `kansaMatrix_snoc_eq_augmentedKansaMatrix` (with MQ, IMQ, and power-quadric specializations),
  and global real analyticity of `fun P ↦ (augmentedKansaMatrix ... P).det`.

## Source correspondence

* Section 2, `\eqref{MQ}`--`\eqref{IMQ}` (lines 72--80): `mqProfile`, `imqProfile`,
  `powerQuadricProfile`, `analyticOnNhd_mqProfile`, `analyticOnNhd_imqProfile`.
* Section 2, `\eqref{poisson_eq}`--`\eqref{poisson_disc}` (lines 80--113):
  `SolvesDirichletPoisson`, `kansaAnsatz`, `SolvesDiscreteDirichletPoisson`.
* Section 2, `\eqref{lapl}`--`\eqref{LIMQ}` (lines 115--132): `radialBasis`, `mqBasis`, `imqBasis`,
  `powerQuadricBasis`, `laplacian_radialBasis`, `laplacian_powerQuadricBasis`,
  `laplacian_mqBasis`, `laplacian_imqBasis`, and planar specializations.
* Section 2, `\eqref{Kansa-system}` (lines 135--185): `kansaInteriorLaplacianBlock`,
  `kansaBoundaryLaplacianBlock`, `kansaInteriorEvalBlock`, `kansaBoundaryEvalBlock`, `kansaMatrix`,
  `mqKansaMatrix`, `imqKansaMatrix`, `kansaMatrix_mulVec_eq_iff`.
* Proof of Theorem 1 (lines 199--247): `det_kansaMatrix_zero`, `augmentedKansaMatrix`,
  `kansaMatrix_snoc_eq_augmentedKansaMatrix`, `analyticOnNhd_det_augmentedKansaMatrix_mqProfile`,
  `analyticOnNhd_det_augmentedKansaMatrix_imqProfile`.

## Formalization Notes

In `arXiv:2403.18017v1`, Section 2 formulates the Dirichlet Poisson problem on a bounded connected
open domain $\Omega \subset \mathbb{R}^d$ for arbitrary $d \ge 1$ (line 90), but lines 116--132 and
184 write the two-dimensional polar Laplacian $\partial^2 \phi / \partial r^2 + r^{-1} \partial \phi
/ \partial r$ in place of $\partial^2 \phi / \partial r^2 + (d - 1) r^{-1} \partial \phi / \partial
r$, leading to $d = 2$ coefficients in `\eqref{Lp}`--`\eqref{LIMQ}` and diagonal value $c = \pm 2
\varepsilon^2$ (with line 116 also writing $\Delta \phi_A(A) = 2\varepsilon^2$ without separating
the minus sign for IMQ). In general dimension $d$, `laplacian_mqBasis` and `laplacian_imqBasis`
give $\Delta \phi_A(A) = d \varepsilon^2$ for MQ and $-d \varepsilon^2$ for IMQ; see
`errata_laplacian_mqBasis_dim_three` and `errata_laplacian_imqBasis_dim_three` for explicit
counterexamples on the unit ball in $\mathbb{R}^3$.
-/

public section

namespace Papers.arxiv_2403_18017

open InnerProductSpace Laplacian
open scoped Gradient Matrix Topology

/-! ### Private analytic and differential helpers -/

private theorem analyticAt_rpow_const_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ : E} (hf : AnalyticAt ℝ f x₀) (hpos : 0 < f x₀) (s : ℝ) :
    AnalyticAt ℝ (fun x ↦ f x ^ s) x₀ := by
  have hlog : AnalyticAt ℝ (fun x ↦ Real.log (f x)) x₀ := (analyticAt_log hpos).comp hf
  have hexp : AnalyticAt ℝ (fun x ↦ Real.exp (Real.log (f x) * s)) x₀ :=
    (hlog.mul analyticAt_const).rexp'
  have heq : (fun x ↦ Real.exp (Real.log (f x) * s)) =ᶠ[𝓝 x₀] fun x ↦ f x ^ s :=
    (hf.continuousAt.eventually (lt_mem_nhds hpos)).mono fun x hx ↦ (Real.rpow_def_of_pos hx s).symm
  exact hexp.congr heq

private theorem analyticAt_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {x₀ : E}
    (hM : ∀ i j : ι, AnalyticAt ℝ (fun x ↦ M x i j) x₀) :
    AnalyticAt ℝ (fun x ↦ (M x).det) x₀ := by
  have hdet : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, M x (σ i) i :=
    funext fun x ↦ Matrix.det_apply' (M x)
  rw [hdet]
  exact Finset.univ.analyticAt_fun_sum fun σ _ ↦
    analyticAt_const.mul (Finset.univ.analyticAt_fun_prod fun i _ ↦ hM (σ i) i)

private theorem gradient_norm_sq_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [toDual_gradient, fderiv_norm_sq_apply]
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private theorem laplacian_comp_norm_sq_at {d : ℕ} {ρ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffAt ℝ 2 ρ (‖x‖ ^ 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv ρ) (‖x‖ ^ 2) + 2 * (d : ℝ) * deriv ρ (‖x‖ ^ 2) := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ‖y‖ ^ 2
  have hq : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt
  have hρq : ContDiffAt ℝ 2 ρ (q x) := hρ
  have hcomp := ContDiffAt.laplacian_comp (E := EuclideanSpace ℝ (Fin d)) (q := q) hρq hq
  change Δ (fun y ↦ ρ (q y)) x =
    deriv (deriv ρ) (q x) * ‖∇ q x‖ ^ 2 + deriv ρ (q x) * Δ q x at hcomp
  have hgrad : ‖∇ q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    change ‖∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x‖ ^ 2 = 4 * ‖x‖ ^ 2
    rw [gradient_norm_sq_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hΔq : Δ q x = 2 * (d : ℝ) := by
    change Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) x = 2 * (d : ℝ)
    rw [TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  rw [hcomp, hgrad, hΔq]
  ring

private theorem laplacian_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin d) → ℝ) (P : EuclideanSpace ℝ (Fin d))
    (hg : ∀ j ∈ s, ContDiffAt ℝ 2 (g j) P) :
    Δ (fun Q ↦ ∑ j ∈ s, g j Q) P = ∑ j ∈ s, Δ (g j) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a B haB ih =>
    have ha : ContDiffAt ℝ 2 (g a) P := hg a (Finset.mem_insert_self a B)
    have hB : ContDiffAt ℝ 2 (fun Q ↦ ∑ j ∈ B, g j Q) P :=
      ContDiffAt.sum fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hfun : (fun Q ↦ ∑ j ∈ insert a B, g j Q) = g a + fun Q ↦ ∑ j ∈ B, g j Q := by
      funext Q; simp [Finset.sum_insert haB]
    rw [hfun, ha.laplacian_add hB, Finset.sum_insert haB,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-! ### Scaled MQ, IMQ, and power-quadric radial profiles -/

/-- The scaled MultiQuadric (MQ) radial profile $\phi_\varepsilon(r) = \sqrt{1 + (\varepsilon r)^2}$
with shape parameter $\varepsilon \in \mathbb{R}$. -/
noncomputable def mqProfile (ε r : ℝ) : ℝ := Real.sqrt (1 + (ε * r) ^ 2)

theorem mqProfile_def (ε r : ℝ) : mqProfile ε r = Real.sqrt (1 + (ε * r) ^ 2) := by rfl

/-- The scaled Inverse MultiQuadric (IMQ) radial profile
$\phi_\varepsilon(r) = (1 + (\varepsilon r)^2)^{-1/2}$ with shape parameter
$\varepsilon \in \mathbb{R}$. -/
noncomputable def imqProfile (ε r : ℝ) : ℝ := (Real.sqrt (1 + (ε * r) ^ 2))⁻¹

theorem imqProfile_def (ε r : ℝ) : imqProfile ε r = (Real.sqrt (1 + (ε * r) ^ 2))⁻¹ := by rfl

/-- The general scaled power-quadric radial profile
$\phi_{s, \varepsilon}(r) = (1 + (\varepsilon r)^2)^s$ for exponent $s \in \mathbb{R}$ and shape
parameter $\varepsilon \in \mathbb{R}$. -/
noncomputable def powerQuadricProfile (s ε r : ℝ) : ℝ := (1 + (ε * r) ^ 2) ^ s

theorem powerQuadricProfile_def (s ε r : ℝ) :
    powerQuadricProfile s ε r = (1 + (ε * r) ^ 2) ^ s := by rfl

@[simp, grind =] theorem mqProfile_zero_right (ε : ℝ) : mqProfile ε 0 = 1 := by simp [mqProfile]
@[simp, grind =] theorem mqProfile_zero_left (r : ℝ) : mqProfile 0 r = 1 := by simp [mqProfile]
@[simp, grind =] theorem mqProfile_neg_right (ε r : ℝ) : mqProfile ε (-r) = mqProfile ε r := by
  simp [mqProfile]
@[simp, grind =] theorem mqProfile_neg_left (ε r : ℝ) : mqProfile (-ε) r = mqProfile ε r := by
  simp [mqProfile]

@[simp, grind =] theorem imqProfile_zero_right (ε : ℝ) : imqProfile ε 0 = 1 := by simp [imqProfile]
@[simp, grind =] theorem imqProfile_zero_left (r : ℝ) : imqProfile 0 r = 1 := by simp [imqProfile]
@[simp, grind =] theorem imqProfile_neg_right (ε r : ℝ) : imqProfile ε (-r) = imqProfile ε r := by
  simp [imqProfile]
@[simp, grind =] theorem imqProfile_neg_left (ε r : ℝ) : imqProfile (-ε) r = imqProfile ε r := by
  simp [imqProfile]

@[simp, grind =]
theorem powerQuadricProfile_zero_right (s ε : ℝ) : powerQuadricProfile s ε 0 = 1 := by
  simp [powerQuadricProfile]

@[simp, grind =]
theorem powerQuadricProfile_zero_left (s r : ℝ) : powerQuadricProfile s 0 r = 1 := by
  simp [powerQuadricProfile]

@[simp, grind =]
theorem powerQuadricProfile_zero_exponent (ε r : ℝ) : powerQuadricProfile 0 ε r = 1 := by
  simp [powerQuadricProfile]

@[simp, grind =]
theorem powerQuadricProfile_neg_right (s ε r : ℝ) :
    powerQuadricProfile s ε (-r) = powerQuadricProfile s ε r := by simp [powerQuadricProfile]

@[simp, grind =]
theorem powerQuadricProfile_neg_left (s ε r : ℝ) :
    powerQuadricProfile s (-ε) r = powerQuadricProfile s ε r := by simp [powerQuadricProfile]

/-- Strict positivity of `mqProfile` for all $\varepsilon, r \in \mathbb{R}$. -/
theorem mqProfile_pos (ε r : ℝ) : 0 < mqProfile ε r := Real.sqrt_pos.mpr (by positivity)

theorem mqProfile_ne_zero (ε r : ℝ) : mqProfile ε r ≠ 0 := (mqProfile_pos ε r).ne'

/-- Strict positivity of `imqProfile` for all $\varepsilon, r \in \mathbb{R}$. -/
theorem imqProfile_pos (ε r : ℝ) : 0 < imqProfile ε r := inv_pos.mpr (mqProfile_pos ε r)

theorem imqProfile_ne_zero (ε r : ℝ) : imqProfile ε r ≠ 0 := (imqProfile_pos ε r).ne'

/-- Strict positivity of `powerQuadricProfile` for all $s, \varepsilon, r \in \mathbb{R}$. -/
theorem powerQuadricProfile_pos (s ε r : ℝ) : 0 < powerQuadricProfile s ε r :=
  Real.rpow_pos_of_pos (by positivity) s

theorem powerQuadricProfile_ne_zero (s ε r : ℝ) : powerQuadricProfile s ε r ≠ 0 :=
  (powerQuadricProfile_pos s ε r).ne'

/-- Pointwise reciprocal relation between `imqProfile` and `mqProfile`. -/
theorem imqProfile_eq_inv_mqProfile (ε r : ℝ) : imqProfile ε r = (mqProfile ε r)⁻¹ := by rfl

@[simp, grind =]
theorem mqProfile_mul_imqProfile (ε r : ℝ) : mqProfile ε r * imqProfile ε r = 1 :=
  mul_inv_cancel₀ (mqProfile_ne_zero ε r)

/-- The scaled MQ profile is the $s = 1 / 2$ case of `powerQuadricProfile`. -/
theorem mqProfile_eq_powerQuadricProfile (ε r : ℝ) :
    mqProfile ε r = powerQuadricProfile (1 / 2) ε r := by
  rw [mqProfile, powerQuadricProfile, Real.sqrt_eq_rpow]

/-- The scaled IMQ profile is the $s = -1 / 2$ case of `powerQuadricProfile`. -/
theorem imqProfile_eq_powerQuadricProfile (ε r : ℝ) :
    imqProfile ε r = powerQuadricProfile (-1 / 2) ε r := by
  rw [imqProfile, powerQuadricProfile, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity), neg_div]

/-- Unit-shape bridge from `mqProfile` to `RadialBasis.unnormalizedMultiquadric`. -/
theorem mqProfile_eq_unnormalizedMultiquadric_one (ε r : ℝ) :
    mqProfile ε r = RadialBasis.unnormalizedMultiquadric 1 1 (ε * r) := by
  rw [RadialBasis.unnormalizedMultiquadric_one, one_pow, mqProfile]

/-- Unit-shape bridge from `imqProfile` to `RadialBasis.inverseMultiquadric`. -/
theorem imqProfile_eq_inverseMultiquadric_one (ε r : ℝ) :
    imqProfile ε r = RadialBasis.inverseMultiquadric 1 (ε * r) := by
  rw [RadialBasis.inverseMultiquadric_eq_inv_sqrt, one_pow, imqProfile]

/-- Scaling bridge for $\varepsilon > 0$:
$\phi_\varepsilon^{\mathrm{MQ}}(r) = \varepsilon\,\sqrt{(1/\varepsilon)^2 + r^2}$. -/
theorem mqProfile_eq_mul_unnormalizedMultiquadric {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    mqProfile ε r = ε * RadialBasis.unnormalizedMultiquadric 1 (1 / ε) r := by
  rw [RadialBasis.unnormalizedMultiquadric_one, mqProfile]
  have hsq : ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
  nth_rw 2 [hsq]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1; field_simp [hε.ne']

/-- Scaling bridge for $\varepsilon > 0$:
$\phi_\varepsilon^{\mathrm{IMQ}}(r) = \varepsilon^{-1}\,((1/\varepsilon)^2 + r^2)^{-1/2}$. -/
theorem imqProfile_eq_div_inverseMultiquadric {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    imqProfile ε r = (1 / ε) * RadialBasis.inverseMultiquadric (1 / ε) r := by
  rw [RadialBasis.inverseMultiquadric_eq_inv_sqrt, imqProfile]
  have hmq := mqProfile_eq_mul_unnormalizedMultiquadric hε r
  rw [RadialBasis.unnormalizedMultiquadric_one, mqProfile] at hmq
  rw [hmq, mul_inv]; ring

/-- Pointwise real analyticity of `powerQuadricProfile s ε` at every $r_0 \in \mathbb{R}$. -/
theorem analyticAt_powerQuadricProfile (s ε r₀ : ℝ) :
    AnalyticAt ℝ (powerQuadricProfile s ε) r₀ := by
  have hquad : AnalyticAt ℝ (fun r : ℝ ↦ 1 + (ε * r) ^ 2) r₀ :=
    analyticAt_const.add ((analyticAt_const.mul analyticAt_id).pow 2)
  exact analyticAt_rpow_const_of_pos hquad (by positivity) s

/-- Pointwise real analyticity of `mqProfile ε` at every $r_0 \in \mathbb{R}$. -/
theorem analyticAt_mqProfile (ε r₀ : ℝ) : AnalyticAt ℝ (mqProfile ε) r₀ := by
  rw [funext (mqProfile_eq_powerQuadricProfile ε)]
  exact analyticAt_powerQuadricProfile (1 / 2) ε r₀

/-- Pointwise real analyticity of `imqProfile ε` at every $r_0 \in \mathbb{R}$. -/
theorem analyticAt_imqProfile (ε r₀ : ℝ) : AnalyticAt ℝ (imqProfile ε) r₀ := by
  rw [funext (imqProfile_eq_powerQuadricProfile ε)]
  exact analyticAt_powerQuadricProfile (-1 / 2) ε r₀

/-- Global real analyticity of `powerQuadricProfile s ε` on $\mathbb{R}$. -/
theorem analyticOnNhd_powerQuadricProfile (s ε : ℝ) :
    AnalyticOnNhd ℝ (powerQuadricProfile s ε) Set.univ :=
  fun r₀ _ ↦ analyticAt_powerQuadricProfile s ε r₀

/-- Global real analyticity of `mqProfile ε` on $\mathbb{R}$. -/
theorem analyticOnNhd_mqProfile (ε : ℝ) : AnalyticOnNhd ℝ (mqProfile ε) Set.univ :=
  fun r₀ _ ↦ analyticAt_mqProfile ε r₀

/-- Global real analyticity of `imqProfile ε` on $\mathbb{R}$. -/
theorem analyticOnNhd_imqProfile (ε : ℝ) : AnalyticOnNhd ℝ (imqProfile ε) Set.univ :=
  fun r₀ _ ↦ analyticAt_imqProfile ε r₀

/-- Smoothness of `powerQuadricProfile s ε` at every regularity order. -/
theorem contDiff_powerQuadricProfile {n : WithTop ℕ∞} (s ε : ℝ) :
    ContDiff ℝ n (powerQuadricProfile s ε) := (analyticOnNhd_powerQuadricProfile s ε).contDiff

/-- Smoothness of `mqProfile ε` at every regularity order. -/
theorem contDiff_mqProfile {n : WithTop ℕ∞} (ε : ℝ) : ContDiff ℝ n (mqProfile ε) :=
  (analyticOnNhd_mqProfile ε).contDiff

/-- Smoothness of `imqProfile ε` at every regularity order. -/
theorem contDiff_imqProfile {n : WithTop ℕ∞} (ε : ℝ) : ContDiff ℝ n (imqProfile ε) :=
  (analyticOnNhd_imqProfile ε).contDiff

/-! ### Translated Euclidean radial basis functions and global analyticity -/

/-- The radial basis function $\phi_A(P) = \phi(\|P - A\|_2)$ centered at $A \in \mathbb{R}^d$
associated with a univariate profile $\phi : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def radialBasis {d : ℕ} (φ : ℝ → ℝ) (A P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  φ ‖P - A‖

theorem radialBasis_def {d : ℕ} (φ : ℝ → ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    radialBasis φ A P = φ ‖P - A‖ := by rfl

theorem radialBasis_apply {d : ℕ} (φ : ℝ → ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    radialBasis φ A P = φ ‖P - A‖ := by rfl

@[simp, grind =]
theorem radialBasis_self {d : ℕ} (φ : ℝ → ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    radialBasis φ A A = φ 0 := by simp [radialBasis]

/-- Symmetry of `radialBasis` in center and evaluation point: $\phi_A(B) = \phi_B(A)$. -/
theorem radialBasis_symm {d : ℕ} (φ : ℝ → ℝ) (A B : EuclideanSpace ℝ (Fin d)) :
    radialBasis φ A B = radialBasis φ B A := by rw [radialBasis, radialBasis, norm_sub_rev]

/-- The scaled MultiQuadric radial basis function
$\phi_A^{\mathrm{MQ}}(P) = \sqrt{1 + (\varepsilon \|P - A\|_2)^2}$ on $\mathbb{R}^d$. -/
noncomputable def mqBasis {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  radialBasis (mqProfile ε) A P

theorem mqBasis_def {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    mqBasis ε A P = radialBasis (mqProfile ε) A P := by rfl

theorem mqBasis_apply {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    mqBasis ε A P = Real.sqrt (1 + (ε * ‖P - A‖) ^ 2) := by rfl

/-- The scaled Inverse MultiQuadric radial basis function
$\phi_A^{\mathrm{IMQ}}(P) = (1 + (\varepsilon \|P - A\|_2)^2)^{-1/2}$ on $\mathbb{R}^d$. -/
noncomputable def imqBasis {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  radialBasis (imqProfile ε) A P

theorem imqBasis_def {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    imqBasis ε A P = radialBasis (imqProfile ε) A P := by rfl

theorem imqBasis_apply {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    imqBasis ε A P = (Real.sqrt (1 + (ε * ‖P - A‖) ^ 2))⁻¹ := by rfl

/-- The general scaled power-quadric radial basis function
$\phi_A^{(s)}(P) = (1 + (\varepsilon \|P - A\|_2)^2)^s$ on $\mathbb{R}^d$. -/
noncomputable def powerQuadricBasis {d : ℕ} (s ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  radialBasis (powerQuadricProfile s ε) A P

theorem powerQuadricBasis_def {d : ℕ} (s ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    powerQuadricBasis s ε A P = radialBasis (powerQuadricProfile s ε) A P := by rfl

theorem powerQuadricBasis_apply {d : ℕ} (s ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    powerQuadricBasis s ε A P = (1 + (ε * ‖P - A‖) ^ 2) ^ s := by rfl

@[simp, grind =] theorem mqBasis_self {d : ℕ} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    mqBasis ε A A = 1 := by simp [mqBasis]

@[simp, grind =] theorem imqBasis_self {d : ℕ} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    imqBasis ε A A = 1 := by simp [imqBasis]

@[simp, grind =] theorem powerQuadricBasis_self {d : ℕ} (s ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    powerQuadricBasis s ε A A = 1 := by simp [powerQuadricBasis]

/-- Symmetry of `mqBasis`: $\phi_A^{\mathrm{MQ}}(B) = \phi_B^{\mathrm{MQ}}(A)$. -/
theorem mqBasis_symm {d : ℕ} (ε : ℝ) (A B : EuclideanSpace ℝ (Fin d)) :
    mqBasis ε A B = mqBasis ε B A := radialBasis_symm (mqProfile ε) A B

/-- Symmetry of `imqBasis`: $\phi_A^{\mathrm{IMQ}}(B) = \phi_B^{\mathrm{IMQ}}(A)$. -/
theorem imqBasis_symm {d : ℕ} (ε : ℝ) (A B : EuclideanSpace ℝ (Fin d)) :
    imqBasis ε A B = imqBasis ε B A := radialBasis_symm (imqProfile ε) A B

/-- Symmetry of `powerQuadricBasis`: $\phi_A^{(s)}(B) = \phi_B^{(s)}(A)$. -/
theorem powerQuadricBasis_symm {d : ℕ} (s ε : ℝ) (A B : EuclideanSpace ℝ (Fin d)) :
    powerQuadricBasis s ε A B = powerQuadricBasis s ε B A :=
  radialBasis_symm (powerQuadricProfile s ε) A B

theorem mqBasis_pos {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) : 0 < mqBasis ε A P :=
  mqProfile_pos ε ‖P - A‖

theorem imqBasis_pos {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) : 0 < imqBasis ε A P :=
  imqProfile_pos ε ‖P - A‖

theorem powerQuadricBasis_pos {d : ℕ} (s ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    0 < powerQuadricBasis s ε A P := powerQuadricProfile_pos s ε ‖P - A‖

/-- `mqBasis` is the $s = 1 / 2$ specialization of `powerQuadricBasis`. -/
theorem mqBasis_eq_powerQuadricBasis {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    mqBasis ε A P = powerQuadricBasis (1 / 2) ε A P := mqProfile_eq_powerQuadricProfile ε ‖P - A‖

/-- `imqBasis` is the $s = -1 / 2$ specialization of `powerQuadricBasis`. -/
theorem imqBasis_eq_powerQuadricBasis {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    imqBasis ε A P = powerQuadricBasis (-1 / 2) ε A P :=
  imqProfile_eq_powerQuadricProfile ε ‖P - A‖

/-- Real analyticity of the squared Euclidean distance $P \mapsto \|P - A\|_2^2$ at every point
$P_0 \in \mathbb{R}^d$. -/
theorem analyticAt_norm_sub_sq {d : ℕ} (A P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (fun P : EuclideanSpace ℝ (Fin d) ↦ ‖P - A‖ ^ 2) P₀ := by
  have heq : (fun P : EuclideanSpace ℝ (Fin d) ↦ ‖P - A‖ ^ 2) =
      fun P : EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin d, (EuclideanSpace.proj j P - A j) ^ 2 := by
    funext P
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [heq]
  exact Finset.univ.analyticAt_fun_sum fun j _ ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) j).analyticAt P₀).sub analyticAt_const).pow 2

/-- Global real analyticity of $P \mapsto \|P - A\|_2^2$ on $\mathbb{R}^d$. -/
theorem analyticOnNhd_norm_sub_sq {d : ℕ} (A : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun P : EuclideanSpace ℝ (Fin d) ↦ ‖P - A‖ ^ 2) Set.univ :=
  fun P₀ _ ↦ analyticAt_norm_sub_sq A P₀

/-- Pointwise real analyticity of `powerQuadricBasis s ε A` on $\mathbb{R}^d$. -/
theorem analyticAt_powerQuadricBasis {d : ℕ} (s ε : ℝ) (A P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (powerQuadricBasis s ε A) P₀ := by
  have hfun : powerQuadricBasis s ε A =
      fun P : EuclideanSpace ℝ (Fin d) ↦ (1 + ε ^ 2 * ‖P - A‖ ^ 2) ^ s := by
    funext P; rw [powerQuadricBasis_apply, mul_pow]
  rw [hfun]
  have hquad : AnalyticAt ℝ (fun P : EuclideanSpace ℝ (Fin d) ↦ 1 + ε ^ 2 * ‖P - A‖ ^ 2) P₀ :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_norm_sub_sq A P₀))
  exact analyticAt_rpow_const_of_pos hquad (by positivity) s

/-- Pointwise real analyticity of `mqBasis ε A` on $\mathbb{R}^d$. -/
theorem analyticAt_mqBasis {d : ℕ} (ε : ℝ) (A P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (mqBasis ε A) P₀ := by
  rw [funext (mqBasis_eq_powerQuadricBasis ε A)]
  exact analyticAt_powerQuadricBasis (1 / 2) ε A P₀

/-- Pointwise real analyticity of `imqBasis ε A` on $\mathbb{R}^d$. -/
theorem analyticAt_imqBasis {d : ℕ} (ε : ℝ) (A P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (imqBasis ε A) P₀ := by
  rw [funext (imqBasis_eq_powerQuadricBasis ε A)]
  exact analyticAt_powerQuadricBasis (-1 / 2) ε A P₀

/-- Global real analyticity of `powerQuadricBasis s ε A` on $\mathbb{R}^d$. -/
theorem analyticOnNhd_powerQuadricBasis {d : ℕ} (s ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (powerQuadricBasis s ε A) Set.univ :=
  fun P₀ _ ↦ analyticAt_powerQuadricBasis s ε A P₀

/-- Global real analyticity of `mqBasis ε A` on $\mathbb{R}^d$. -/
theorem analyticOnNhd_mqBasis {d : ℕ} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (mqBasis ε A) Set.univ := fun P₀ _ ↦ analyticAt_mqBasis ε A P₀

/-- Global real analyticity of `imqBasis ε A` on $\mathbb{R}^d$. -/
theorem analyticOnNhd_imqBasis {d : ℕ} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (imqBasis ε A) Set.univ := fun P₀ _ ↦ analyticAt_imqBasis ε A P₀

/-- Smoothness (`ContDiff ℝ n`, including $n = \top$) of `powerQuadricBasis s ε A`. -/
theorem contDiff_powerQuadricBasis {d : ℕ} {n : WithTop ℕ∞} (s ε : ℝ)
    (A : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ n (powerQuadricBasis s ε A) :=
  (analyticOnNhd_powerQuadricBasis s ε A).contDiff

/-- Smoothness (`ContDiff ℝ n`, including $n = \top$) of `mqBasis ε A`. -/
theorem contDiff_mqBasis {d : ℕ} {n : WithTop ℕ∞} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (mqBasis ε A) := (analyticOnNhd_mqBasis ε A).contDiff

/-- Smoothness (`ContDiff ℝ n`, including $n = \top$) of `imqBasis ε A`. -/
theorem contDiff_imqBasis {d : ℕ} {n : WithTop ℕ∞} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (imqBasis ε A) := (analyticOnNhd_imqBasis ε A).contDiff

/-! ### Exact $d$-dimensional Euclidean Laplacians and $d = 3$ errata counterexamples -/

/-- Translation invariance of the diagonal Laplacian of a radial basis function:
$\Delta \phi_A(A) = \Delta \phi_0(0)$ for any profile $\phi : \mathbb{R} \to \mathbb{R}$. -/
theorem laplacian_radialBasis_self {d : ℕ} (φ : ℝ → ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    Δ (radialBasis φ A) A = Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0 := by
  have hshift : radialBasis φ A =
      fun P ↦ radialBasis φ (0 : EuclideanSpace ℝ (Fin d)) (P + -A) := by
    funext P; simp [radialBasis, sub_eq_add_neg]
  have hlap := congrFun (TauCeti.laplacian_comp_add_right
    (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) (-A)) A
  rw [hshift]; simpa using hlap

/-- Symmetry of the Laplacian of a radial basis function in center and evaluation point:
$\Delta \phi_A(B) = \Delta \phi_B(A)$ for any profile $\phi : \mathbb{R} \to \mathbb{R}$. -/
theorem laplacian_radialBasis_symm {d : ℕ} (φ : ℝ → ℝ) (A B : EuclideanSpace ℝ (Fin d)) :
    Δ (radialBasis φ A) B = Δ (radialBasis φ B) A := by
  let l : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := LinearIsometryEquiv.neg ℝ
  have hneg : radialBasis φ B = (radialBasis φ (-B)) ∘ l := by
    funext X
    change φ ‖X - B‖ = φ ‖-X - -B‖
    have hsub : -X - -B = B - X := by abel
    rw [hsub, norm_sub_rev]
  have h1 : Δ (radialBasis φ B) A = Δ (radialBasis φ (-B)) (-A) := by
    have hcomp := congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l
      (radialBasis φ (-B))) A
    rw [hneg]; simpa [l] using hcomp
  have htrans : radialBasis φ (-B) = fun Y ↦ radialBasis φ A (Y + (A + B)) := by
    funext Y; simp only [radialBasis]; congr 1; congr 1; abel
  have h2 : Δ (radialBasis φ (-B)) (-A) = Δ (radialBasis φ A) B := by
    have hcomp := congrFun (TauCeti.laplacian_comp_add_right (radialBasis φ A) (A + B)) (-A)
    rw [htrans]; simpa [add_assoc] using hcomp
  exact (h1.trans h2).symm

/-- **Polar/spherical radial Laplacian formula in $\mathbb{R}^d$**: away from the center $A$
($P \ne A$), if $\phi : \mathbb{R} \to \mathbb{R}$ is $C^2$ at $r = \|P - A\|_2$, then
$\Delta \phi_A(P) = \phi''(r) + \frac{d - 1}{r}\,\phi'(r)$. -/
theorem laplacian_radialBasis {d : ℕ} {φ : ℝ → ℝ} {A P : EuclideanSpace ℝ (Fin d)}
    (hPA : P ≠ A) (hφ : ContDiffAt ℝ 2 φ ‖P - A‖) :
    Δ (radialBasis φ A) P =
      deriv (deriv φ) ‖P - A‖ + (((d : ℝ) - 1) / ‖P - A‖) * deriv φ ‖P - A‖ := by
  set x : EuclideanSpace ℝ (Fin d) := P - A
  have hx : x ≠ 0 := sub_ne_zero.mpr hPA
  set r₀ : ℝ := ‖x‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hx
  set u₀ : ℝ := r₀ ^ 2
  have hu₀ : 0 < u₀ := sq_pos_of_pos hr₀
  let ρ : ℝ → ℝ := fun u ↦ φ (Real.sqrt u)
  have hshift : radialBasis φ A =
      fun Q : EuclideanSpace ℝ (Fin d) ↦ (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y‖ ^ 2))
        (Q + -A) := by
    funext Q; simp [radialBasis, ρ, Real.sqrt_sq (norm_nonneg _), sub_eq_add_neg]
  have hlap_shift : Δ (radialBasis φ A) P =
      Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y‖ ^ 2)) x := by
    have h := congrFun (TauCeti.laplacian_comp_add_right
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ρ (‖y‖ ^ 2)) (-A)) P
    rw [hshift]; simpa [x, sub_eq_add_neg] using h
  have hsqrt_u₀ : Real.sqrt u₀ = r₀ := Real.sqrt_sq hr₀.le
  have hρ_cd : ContDiffAt ℝ 2 ρ u₀ := by
    change ContDiffAt ℝ 2 (φ ∘ Real.sqrt) u₀
    refine ContDiffAt.comp u₀ ?_ (Real.contDiffAt_sqrt hu₀.ne')
    rwa [hsqrt_u₀]
  have hφ_diff_nhds : ∀ᶠ r in 𝓝 r₀, DifferentiableAt ℝ φ r :=
    (hφ.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
  have hφ_sqrt_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ φ (Real.sqrt u) := by
    rw [← hsqrt_u₀] at hφ_diff_nhds
    exact Real.continuous_sqrt.continuousAt.eventually hφ_diff_nhds
  have hρ_deriv_nhds : deriv ρ =ᶠ[𝓝 u₀] fun u ↦ deriv φ (Real.sqrt u) * (2 * Real.sqrt u)⁻¹ := by
    filter_upwards [hφ_sqrt_diff, lt_mem_nhds hu₀] with u hφu hu
    change deriv (φ ∘ Real.sqrt) u = deriv φ (Real.sqrt u) * (2 * Real.sqrt u)⁻¹
    simpa only [one_div] using ((hφu.hasDerivAt).comp u (Real.hasDerivAt_sqrt hu.ne')).deriv
  have hρ_deriv_at : deriv ρ u₀ = deriv φ r₀ * (2 * r₀)⁻¹ := by
    have h0 := hρ_deriv_nhds.self_of_nhds
    dsimp only at h0
    rw [h0, hsqrt_u₀]
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) (Real.sqrt u₀) := by
    rw [hsqrt_u₀]
    exact (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd1 : HasDerivAt (fun u ↦ deriv φ (Real.sqrt u))
      (deriv (deriv φ) (Real.sqrt u₀) * (1 / (2 * Real.sqrt u₀))) u₀ :=
    hφ'_diff.hasDerivAt.comp u₀ (Real.hasDerivAt_sqrt hu₀.ne')
  have hd2 : HasDerivAt (fun u ↦ (2 * Real.sqrt u)⁻¹)
      (-(2 * (1 / (2 * Real.sqrt u₀))) / (2 * Real.sqrt u₀) ^ 2) u₀ :=
    ((Real.hasDerivAt_sqrt hu₀.ne').const_mul 2).inv (by positivity)
  have hρ_deriv2_at : deriv (deriv ρ) u₀ =
      deriv (deriv φ) r₀ * (1 / (2 * r₀)) * (2 * r₀)⁻¹ +
        deriv φ r₀ * (-(2 * (1 / (2 * r₀))) / (2 * r₀) ^ 2) := by
    rw [hρ_deriv_nhds.deriv_eq]
    have hmul_deriv : deriv (fun u ↦ deriv φ (Real.sqrt u) * (2 * Real.sqrt u)⁻¹) u₀ =
        deriv (deriv φ) (Real.sqrt u₀) * (1 / (2 * Real.sqrt u₀)) * (2 * Real.sqrt u₀)⁻¹ +
          deriv φ (Real.sqrt u₀) *
            (-(2 * (1 / (2 * Real.sqrt u₀))) / (2 * Real.sqrt u₀) ^ 2) :=
      (hd1.mul hd2).deriv
    rw [hmul_deriv, hsqrt_u₀]
  rw [hlap_shift, laplacian_comp_norm_sq_at hρ_cd]
  change 4 * u₀ * deriv (deriv ρ) u₀ + 2 * (d : ℝ) * deriv ρ u₀ =
    deriv (deriv φ) r₀ + (((d : ℝ) - 1) / r₀) * deriv φ r₀
  rw [hρ_deriv2_at, hρ_deriv_at]
  have hu₀_def : u₀ = r₀ ^ 2 := rfl
  rw [hu₀_def]
  field_simp [hr₀.ne']; ring

/-- **Planar ($d = 2$) polar Laplacian formula**: away from $A$,
$\Delta \phi_A(P) = \phi''(\|P - A\|_2) + \|P - A\|_2^{-1}\,\phi'(\|P - A\|_2)$. -/
theorem laplacian_radialBasis_dim_two {φ : ℝ → ℝ} {A P : EuclideanSpace ℝ (Fin 2)}
    (hPA : P ≠ A) (hφ : ContDiffAt ℝ 2 φ ‖P - A‖) :
    Δ (radialBasis φ A) P =
      deriv (deriv φ) ‖P - A‖ + (1 / ‖P - A‖) * deriv φ ‖P - A‖ := by
  rw [laplacian_radialBasis hPA hφ]; norm_num

/-- **Exact $d$-dimensional Euclidean Laplacian of `powerQuadricBasis`**:
$$\Delta \phi_A^{(s)}(P) = 2\varepsilon^2 s\,(1 + (\varepsilon \|P - A\|_2)^2)^{s - 2}
\bigl(d + (d + 2s - 2)(\varepsilon \|P - A\|_2)^2\bigr).$$ -/
theorem laplacian_powerQuadricBasis {d : ℕ} (s ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    Δ (powerQuadricBasis s ε A) P =
      2 * ε ^ 2 * s * (1 + (ε * ‖P - A‖) ^ 2) ^ (s - 2) *
        ((d : ℝ) + ((d : ℝ) + 2 * s - 2) * (ε * ‖P - A‖) ^ 2) := by
  set x : EuclideanSpace ℝ (Fin d) := P - A
  set u₀ : ℝ := ‖x‖ ^ 2
  let F : ℝ → ℝ := fun u ↦ (1 + ε ^ 2 * u) ^ s
  have hshift : powerQuadricBasis s ε A =
      fun Q : EuclideanSpace ℝ (Fin d) ↦ (fun y : EuclideanSpace ℝ (Fin d) ↦ F (‖y‖ ^ 2))
        (Q + -A) := by
    funext Q; simp [powerQuadricBasis_apply, F, mul_pow, sub_eq_add_neg]
  have hlap_shift : Δ (powerQuadricBasis s ε A) P =
      Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ F (‖y‖ ^ 2)) x := by
    have h := congrFun (TauCeti.laplacian_comp_add_right
      (fun y : EuclideanSpace ℝ (Fin d) ↦ F (‖y‖ ^ 2)) (-A)) P
    rw [hshift]; simpa [x, sub_eq_add_neg] using h
  have hpos_u₀ : 0 < 1 + ε ^ 2 * u₀ := by positivity
  have hF_cd : ContDiffAt ℝ 2 F u₀ :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).rpow_const_of_ne hpos_u₀.ne'
  have hopen : ∀ᶠ u in 𝓝 u₀, 0 < 1 + ε ^ 2 * u :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
      (lt_mem_nhds hpos_u₀)
  have hlin : ∀ u : ℝ, HasDerivAt (fun t ↦ 1 + ε ^ 2 * t) (ε ^ 2) u := fun u ↦ by
    simpa using ((hasDerivAt_id u).const_mul (ε ^ 2)).const_add 1
  have hF_deriv_nhds : deriv F =ᶠ[𝓝 u₀] fun u ↦ ε ^ 2 * s * (1 + ε ^ 2 * u) ^ (s - 1) := by
    filter_upwards [hopen] with u hu
    exact ((hlin u).rpow_const (Or.inl hu.ne')).deriv
  have hF_deriv_at : deriv F u₀ = ε ^ 2 * s * (1 + ε ^ 2 * u₀) ^ (s - 1) :=
    hF_deriv_nhds.self_of_nhds
  have hF_deriv2_at : deriv (deriv F) u₀ =
      ε ^ 2 * s * (ε ^ 2 * (s - 1) * (1 + ε ^ 2 * u₀) ^ (s - 2)) := by
    rw [hF_deriv_nhds.deriv_eq]
    have hd : HasDerivAt (fun u ↦ (1 + ε ^ 2 * u) ^ (s - 1))
        (ε ^ 2 * (s - 1) * (1 + ε ^ 2 * u₀) ^ (s - 1 - 1)) u₀ :=
      (hlin u₀).rpow_const (Or.inl hpos_u₀.ne')
    rw [(hd.const_mul (ε ^ 2 * s)).deriv]; ring_nf
  have hrpow_split : (1 + ε ^ 2 * u₀) ^ (s - 1) =
      (1 + ε ^ 2 * u₀) ^ (s - 2) * (1 + ε ^ 2 * u₀) := by
    rw [show s - 1 = (s - 2) + 1 by ring, Real.rpow_add hpos_u₀, Real.rpow_one]
  rw [hlap_shift, laplacian_comp_norm_sq_at hF_cd]
  change 4 * u₀ * deriv (deriv F) u₀ + 2 * (d : ℝ) * deriv F u₀ =
    2 * ε ^ 2 * s * (1 + (ε * ‖x‖) ^ 2) ^ (s - 2) *
      ((d : ℝ) + ((d : ℝ) + 2 * s - 2) * (ε * ‖x‖) ^ 2)
  rw [hF_deriv2_at, hF_deriv_at, hrpow_split]
  have hw : (ε * ‖x‖) ^ 2 = ε ^ 2 * u₀ := by change (ε * ‖x‖) ^ 2 = ε ^ 2 * ‖x‖ ^ 2; ring
  rw [hw]; ring

/-- **Planar ($d = 2$) Laplacian of `powerQuadricBasis`**:
$$\Delta \phi_A^{(s)}(P) = 4\varepsilon^2 s\,(1 + (\varepsilon \|P - A\|_2)^2)^{s - 2}
\bigl(1 + s(\varepsilon \|P - A\|_2)^2\bigr).$$ -/
theorem laplacian_powerQuadricBasis_dim_two (s ε : ℝ) (A P : EuclideanSpace ℝ (Fin 2)) :
    Δ (powerQuadricBasis s ε A) P =
      4 * ε ^ 2 * s * (1 + (ε * ‖P - A‖) ^ 2) ^ (s - 2) * (1 + s * (ε * ‖P - A‖) ^ 2) := by
  rw [laplacian_powerQuadricBasis]; push_cast; ring

/-- **Exact $d$-dimensional Euclidean Laplacian of `mqBasis`**:
$$\Delta \phi_A^{\mathrm{MQ}}(P) =
\frac{\varepsilon^2\bigl(d + (d - 1)(\varepsilon \|P - A\|_2)^2\bigr)}
{(1 + (\varepsilon \|P - A\|_2)^2)^{3/2}}.$$ -/
theorem laplacian_mqBasis {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    Δ (mqBasis ε A) P =
      ε ^ 2 * ((d : ℝ) + ((d : ℝ) - 1) * (ε * ‖P - A‖) ^ 2) /
        (1 + (ε * ‖P - A‖) ^ 2) ^ (3 / 2 : ℝ) := by
  have hpos : 0 < 1 + (ε * ‖P - A‖) ^ 2 := by positivity
  rw [funext (mqBasis_eq_powerQuadricBasis ε A), laplacian_powerQuadricBasis,
    show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le, div_eq_mul_inv]
  ring

/-- **Planar ($d = 2$) Laplacian of `mqBasis`**:
$$\Delta \phi_A^{\mathrm{MQ}}(P) =
\varepsilon^2\,\frac{2 + (\varepsilon \|P - A\|_2)^2}{(1 + (\varepsilon \|P - A\|_2)^2)^{3/2}}.$$ -/
theorem laplacian_mqBasis_dim_two (ε : ℝ) (A P : EuclideanSpace ℝ (Fin 2)) :
    Δ (mqBasis ε A) P =
      ε ^ 2 * (2 + (ε * ‖P - A‖) ^ 2) / (1 + (ε * ‖P - A‖) ^ 2) ^ (3 / 2 : ℝ) := by
  rw [laplacian_mqBasis]; push_cast; ring

/-- **Exact $d$-dimensional Euclidean Laplacian of `imqBasis`**:
$$\Delta \phi_A^{\mathrm{IMQ}}(P) =
-\frac{\varepsilon^2\bigl(d + (d - 3)(\varepsilon \|P - A\|_2)^2\bigr)}
{(1 + (\varepsilon \|P - A\|_2)^2)^{5/2}}.$$ -/
theorem laplacian_imqBasis {d : ℕ} (ε : ℝ) (A P : EuclideanSpace ℝ (Fin d)) :
    Δ (imqBasis ε A) P =
      -ε ^ 2 * ((d : ℝ) + ((d : ℝ) - 3) * (ε * ‖P - A‖) ^ 2) /
        (1 + (ε * ‖P - A‖) ^ 2) ^ (5 / 2 : ℝ) := by
  have hpos : 0 < 1 + (ε * ‖P - A‖) ^ 2 := by positivity
  rw [funext (imqBasis_eq_powerQuadricBasis ε A), laplacian_powerQuadricBasis,
    show (-1 / 2 : ℝ) - 2 = -(5 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le, div_eq_mul_inv]
  ring

/-- **Planar ($d = 2$) Laplacian of `imqBasis`**:
$$\Delta \phi_A^{\mathrm{IMQ}}(P) =
-\varepsilon^2\,\frac{2 - (\varepsilon \|P - A\|_2)^2}{(1 + (\varepsilon \|P - A\|_2)^2)^{5/2}}.$$
-/
theorem laplacian_imqBasis_dim_two (ε : ℝ) (A P : EuclideanSpace ℝ (Fin 2)) :
    Δ (imqBasis ε A) P =
      -ε ^ 2 * (2 - (ε * ‖P - A‖) ^ 2) / (1 + (ε * ‖P - A‖) ^ 2) ^ (5 / 2 : ℝ) := by
  rw [laplacian_imqBasis]; push_cast; congr 2; ring

/-- Symmetry of the Laplacian of `powerQuadricBasis`:
$\Delta \phi_A^{(s)}(B) = \Delta \phi_B^{(s)}(A)$. -/
theorem laplacian_powerQuadricBasis_symm {d : ℕ} (s ε : ℝ) (A B : EuclideanSpace ℝ (Fin d)) :
    Δ (powerQuadricBasis s ε A) B = Δ (powerQuadricBasis s ε B) A :=
  laplacian_radialBasis_symm (powerQuadricProfile s ε) A B

/-- Symmetry of the Laplacian of `mqBasis`:
$\Delta \phi_A^{\mathrm{MQ}}(B) = \Delta \phi_B^{\mathrm{MQ}}(A)$. -/
theorem laplacian_mqBasis_symm {d : ℕ} (ε : ℝ) (A B : EuclideanSpace ℝ (Fin d)) :
    Δ (mqBasis ε A) B = Δ (mqBasis ε B) A :=
  laplacian_radialBasis_symm (mqProfile ε) A B

/-- Symmetry of the Laplacian of `imqBasis`:
$\Delta \phi_A^{\mathrm{IMQ}}(B) = \Delta \phi_B^{\mathrm{IMQ}}(A)$. -/
theorem laplacian_imqBasis_symm {d : ℕ} (ε : ℝ) (A B : EuclideanSpace ℝ (Fin d)) :
    Δ (imqBasis ε A) B = Δ (imqBasis ε B) A :=
  laplacian_radialBasis_symm (imqProfile ε) A B

/-- Diagonal Laplacian of `powerQuadricBasis`: $\Delta \phi_A^{(s)}(A) = 2 d s \varepsilon^2$. -/
@[simp, grind =]
theorem laplacian_powerQuadricBasis_self {d : ℕ} (s ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    Δ (powerQuadricBasis s ε A) A = 2 * (d : ℝ) * s * ε ^ 2 := by
  rw [laplacian_powerQuadricBasis]; simp; ring

/-- Diagonal Laplacian of `mqBasis` in $\mathbb{R}^d$:
$\Delta \phi_A^{\mathrm{MQ}}(A) = d\,\varepsilon^2$. -/
@[simp, grind =]
theorem laplacian_mqBasis_self {d : ℕ} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    Δ (mqBasis ε A) A = (d : ℝ) * ε ^ 2 := by rw [laplacian_mqBasis]; simp; ring

/-- Diagonal Laplacian of `imqBasis` in $\mathbb{R}^d$:
$\Delta \phi_A^{\mathrm{IMQ}}(A) = -d\,\varepsilon^2$. -/
@[simp, grind =]
theorem laplacian_imqBasis_self {d : ℕ} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    Δ (imqBasis ε A) A = -(d : ℝ) * ε ^ 2 := by rw [laplacian_imqBasis]; simp; ring

/-- Planar ($d = 2$) diagonal Laplacian of `mqBasis`:
$\Delta \phi_A^{\mathrm{MQ}}(A) = 2\varepsilon^2$. -/
theorem laplacian_mqBasis_self_dim_two (ε : ℝ) (A : EuclideanSpace ℝ (Fin 2)) :
    Δ (mqBasis ε A) A = 2 * ε ^ 2 := by rw [laplacian_mqBasis_self]; norm_num

/-- Planar ($d = 2$) diagonal Laplacian of `imqBasis`:
$\Delta \phi_A^{\mathrm{IMQ}}(A) = -2\varepsilon^2$. -/
theorem laplacian_imqBasis_self_dim_two (ε : ℝ) (A : EuclideanSpace ℝ (Fin 2)) :
    Δ (imqBasis ε A) A = -2 * ε ^ 2 := by rw [laplacian_imqBasis_self]; norm_num

/-- Pointwise real analyticity of $\Delta(\phi_A^{(s)})$ on $\mathbb{R}^d$. -/
theorem analyticAt_laplacian_powerQuadricBasis {d : ℕ} (s ε : ℝ)
    (A P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (Δ (powerQuadricBasis s ε A)) P₀ := by
  have hfun : Δ (powerQuadricBasis s ε A) =
      fun P : EuclideanSpace ℝ (Fin d) ↦
        (2 * ε ^ 2 * s) * (1 + ε ^ 2 * ‖P - A‖ ^ 2) ^ (s - 2) *
          ((d : ℝ) + ((d : ℝ) + 2 * s - 2) * (ε ^ 2 * ‖P - A‖ ^ 2)) := by
    funext P; rw [laplacian_powerQuadricBasis, mul_pow]
  rw [hfun]
  have hns : AnalyticAt ℝ (fun P : EuclideanSpace ℝ (Fin d) ↦ ‖P - A‖ ^ 2) P₀ :=
    analyticAt_norm_sub_sq A P₀
  have hquad : AnalyticAt ℝ (fun P : EuclideanSpace ℝ (Fin d) ↦ 1 + ε ^ 2 * ‖P - A‖ ^ 2) P₀ :=
    analyticAt_const.add (analyticAt_const.mul hns)
  have hrpow : AnalyticAt ℝ
      (fun P : EuclideanSpace ℝ (Fin d) ↦ (1 + ε ^ 2 * ‖P - A‖ ^ 2) ^ (s - 2)) P₀ :=
    analyticAt_rpow_const_of_pos hquad (by positivity) (s - 2)
  have hpoly : AnalyticAt ℝ (fun P : EuclideanSpace ℝ (Fin d) ↦
      (d : ℝ) + ((d : ℝ) + 2 * s - 2) * (ε ^ 2 * ‖P - A‖ ^ 2)) P₀ :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul hns))
  exact (analyticAt_const.mul hrpow).mul hpoly

/-- Pointwise real analyticity of $\Delta(\phi_A^{\mathrm{MQ}})$ on $\mathbb{R}^d$. -/
theorem analyticAt_laplacian_mqBasis {d : ℕ} (ε : ℝ) (A P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (Δ (mqBasis ε A)) P₀ := by
  rw [funext (mqBasis_eq_powerQuadricBasis ε A)]
  exact analyticAt_laplacian_powerQuadricBasis (1 / 2) ε A P₀

/-- Pointwise real analyticity of $\Delta(\phi_A^{\mathrm{IMQ}})$ on $\mathbb{R}^d$. -/
theorem analyticAt_laplacian_imqBasis {d : ℕ} (ε : ℝ) (A P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ (Δ (imqBasis ε A)) P₀ := by
  rw [funext (imqBasis_eq_powerQuadricBasis ε A)]
  exact analyticAt_laplacian_powerQuadricBasis (-1 / 2) ε A P₀

/-- Global real analyticity of $\Delta(\phi_A^{(s)})$ on $\mathbb{R}^d$. -/
theorem analyticOnNhd_laplacian_powerQuadricBasis {d : ℕ} (s ε : ℝ)
    (A : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (Δ (powerQuadricBasis s ε A)) Set.univ :=
  fun P₀ _ ↦ analyticAt_laplacian_powerQuadricBasis s ε A P₀

/-- Global real analyticity of $\Delta(\phi_A^{\mathrm{MQ}})$ on $\mathbb{R}^d$. -/
theorem analyticOnNhd_laplacian_mqBasis {d : ℕ} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (Δ (mqBasis ε A)) Set.univ := fun P₀ _ ↦ analyticAt_laplacian_mqBasis ε A P₀

/-- Global real analyticity of $\Delta(\phi_A^{\mathrm{IMQ}})$ on $\mathbb{R}^d$. -/
theorem analyticOnNhd_laplacian_imqBasis {d : ℕ} (ε : ℝ) (A : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (Δ (imqBasis ε A)) Set.univ := fun P₀ _ ↦ analyticAt_laplacian_imqBasis ε A P₀

/-- **Three-dimensional counterexample for the MQ diagonal Laplacian**: on the bounded connected
open unit ball $\Omega = B(0, 1) \subset \mathbb{R}^3$ with shape parameter $\varepsilon = 1 > 0$
and center $A = 0 \in \Omega$, $\Delta \phi_0^{\mathrm{MQ}}(0) = 3 \ne 2 \cdot 1^2$. -/
theorem errata_laplacian_mqBasis_dim_three :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ (0 : ℝ) < (1 : ℝ) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω ∧
      Δ (mqBasis 1 (0 : EuclideanSpace ℝ (Fin 3))) 0 = 3 ∧
      Δ (mqBasis 1 (0 : EuclideanSpace ℝ (Fin 3))) 0 ≠ 2 * (1 : ℝ) ^ 2 := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isConnected
      (Metric.nonempty_ball.mpr zero_lt_one),
    zero_lt_one, Metric.mem_ball_self zero_lt_one, ?_, ?_⟩ <;> simp

/-- **Three-dimensional counterexample for the IMQ diagonal Laplacian**: on the bounded connected
open unit ball $\Omega = B(0, 1) \subset \mathbb{R}^3$ with shape parameter $\varepsilon = 1 > 0$
and center $A = 0 \in \Omega$, $\Delta \phi_0^{\mathrm{IMQ}}(0) = -3$, which differs from both
$-2 \cdot 1^2$ and $2 \cdot 1^2$. -/
theorem errata_laplacian_imqBasis_dim_three :
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧ (0 : ℝ) < (1 : ℝ) ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ Ω ∧
      Δ (imqBasis 1 (0 : EuclideanSpace ℝ (Fin 3))) 0 = -3 ∧
      Δ (imqBasis 1 (0 : EuclideanSpace ℝ (Fin 3))) 0 ≠ -2 * (1 : ℝ) ^ 2 ∧
      Δ (imqBasis 1 (0 : EuclideanSpace ℝ (Fin 3))) 0 ≠ 2 * (1 : ℝ) ^ 2 := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).isConnected
      (Metric.nonempty_ball.mpr zero_lt_one),
    zero_lt_one, Metric.mem_ball_self zero_lt_one, by simp, by simp, ?_⟩
  simp
  norm_num

/-! ### Dirichlet Poisson problem, Kansa ansatz, and block collocation matrices -/

/-- A function $u : \mathbb{R}^d \to \mathbb{R}$ solves the continuous Dirichlet problem for the
Poisson equation on $\Omega \subset \mathbb{R}^d$ with interior source $f$ and boundary data $g$
if $\Delta u(P) = f(P)$ for all $P \in \Omega$ and $u(Q) = g(Q)$ for all $Q \in \partial \Omega$. -/
def SolvesDirichletPoisson {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ P ∈ Ω, Δ u P = f P) ∧ ∀ Q ∈ frontier Ω, u Q = g Q

theorem solvesDirichletPoisson_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f g u : EuclideanSpace ℝ (Fin d) → ℝ) :
    SolvesDirichletPoisson Ω f g u =
      ((∀ P ∈ Ω, Δ u P = f P) ∧ ∀ Q ∈ frontier Ω, u Q = g Q) := by rfl

@[simp, grind =]
theorem solvesDirichletPoisson_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f g u : EuclideanSpace ℝ (Fin d) → ℝ} :
    SolvesDirichletPoisson Ω f g u ↔
      (∀ P ∈ Ω, Δ u P = f P) ∧ ∀ Q ∈ frontier Ω, u Q = g Q := by rfl

/-- The unsymmetric Kansa radial basis function ansatz
$$u_N(P) = \sum_{j=1}^n c_j\,\phi(\|P - P_j\|_2) + \sum_{k=1}^m d_k\,\phi(\|P - Q_k\|_2)$$
built from $n$ interior centers `P_int` and $m$ boundary centers `Q_bdry`. -/
noncomputable def kansaAnsatz {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) (P : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, c j * radialBasis φ (P_int j) P + ∑ k, d_coeff k * radialBasis φ (Q_bdry k) P

theorem kansaAnsatz_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    kansaAnsatz φ P_int Q_bdry c d_coeff P =
      ∑ j, c j * radialBasis φ (P_int j) P + ∑ k, d_coeff k * radialBasis φ (Q_bdry k) P := by rfl

@[simp, grind =]
theorem kansaAnsatz_zero_coeffs {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) : kansaAnsatz φ P_int Q_bdry 0 0 P = 0 := by simp [kansaAnsatz]

/-- Coefficient vectors `(c, d_coeff)` solve the discrete unsymmetric Kansa collocation problem for
the Dirichlet Poisson equation if $\Delta u_N(P_i) = f(P_i)$ at all interior collocation points and
$u_N(Q_h) = g(Q_h)$ at all boundary collocation points. -/
def SolvesDiscreteDirichletPoisson {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) : Prop :=
  (∀ i : Fin n, Δ (kansaAnsatz φ P_int Q_bdry c d_coeff) (P_int i) = f (P_int i)) ∧
    ∀ h : Fin m, kansaAnsatz φ P_int Q_bdry c d_coeff (Q_bdry h) = g (Q_bdry h)

theorem solvesDiscreteDirichletPoisson_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) :
    SolvesDiscreteDirichletPoisson φ P_int Q_bdry f g c d_coeff =
      ((∀ i : Fin n, Δ (kansaAnsatz φ P_int Q_bdry c d_coeff) (P_int i) = f (P_int i)) ∧
        ∀ h : Fin m, kansaAnsatz φ P_int Q_bdry c d_coeff (Q_bdry h) = g (Q_bdry h)) := by rfl

@[simp, grind =]
theorem solvesDiscreteDirichletPoisson_iff {d n m : ℕ} {φ : ℝ → ℝ}
    {P_int : Fin n → EuclideanSpace ℝ (Fin d)} {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {c : Fin n → ℝ} {d_coeff : Fin m → ℝ} :
    SolvesDiscreteDirichletPoisson φ P_int Q_bdry f g c d_coeff ↔
      (∀ i : Fin n, Δ (kansaAnsatz φ P_int Q_bdry c d_coeff) (P_int i) = f (P_int i)) ∧
        ∀ h : Fin m, kansaAnsatz φ P_int Q_bdry c d_coeff (Q_bdry h) = g (Q_bdry h) := by rfl

/-- Restriction of a continuous Dirichlet Poisson solution in the Kansa ansatz space to interior
and boundary collocation nodes yields a discrete collocation solution. -/
theorem SolvesDirichletPoisson.solvesDiscreteDirichletPoisson {d n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : ℝ → ℝ}
    {P_int : Fin n → EuclideanSpace ℝ (Fin d)} {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} {c : Fin n → ℝ} {d_coeff : Fin m → ℝ}
    (hsol : SolvesDirichletPoisson Ω f g (kansaAnsatz φ P_int Q_bdry c d_coeff))
    (hP : ∀ i : Fin n, P_int i ∈ Ω) (hQ : ∀ h : Fin m, Q_bdry h ∈ frontier Ω) :
    SolvesDiscreteDirichletPoisson φ P_int Q_bdry f g c d_coeff :=
  ⟨fun i ↦ hsol.1 (P_int i) (hP i), fun h ↦ hsol.2 (Q_bdry h) (hQ h)⟩

/-- Top-left $n \times n$ interior Laplacian block $\Delta \Phi$ of the Kansa collocation matrix,
with $(i, j)$ entry $\Delta \phi_{P_j}(P_i)$. -/
noncomputable def kansaInteriorLaplacianBlock {d n : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Δ (radialBasis φ (P_int j)) (P_int i)

theorem kansaInteriorLaplacianBlock_def {d n : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) :
    kansaInteriorLaplacianBlock φ P_int =
      Matrix.of fun i j ↦ Δ (radialBasis φ (P_int j)) (P_int i) := by rfl

@[simp, grind =]
theorem kansaInteriorLaplacianBlock_apply {d n : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    kansaInteriorLaplacianBlock φ P_int i j = Δ (radialBasis φ (P_int j)) (P_int i) := by rfl

/-- Top-right $n \times m$ boundary-center Laplacian block $\Delta \Psi$ of the Kansa collocation
matrix, with $(i, k)$ entry $\Delta \phi_{Q_k}(P_i)$. -/
noncomputable def kansaBoundaryLaplacianBlock {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i k ↦ Δ (radialBasis φ (Q_bdry k)) (P_int i)

theorem kansaBoundaryLaplacianBlock_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    kansaBoundaryLaplacianBlock φ P_int Q_bdry =
      Matrix.of fun i k ↦ Δ (radialBasis φ (Q_bdry k)) (P_int i) := by rfl

@[simp, grind =]
theorem kansaBoundaryLaplacianBlock_apply {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (k : Fin m) :
    kansaBoundaryLaplacianBlock φ P_int Q_bdry i k =
      Δ (radialBasis φ (Q_bdry k)) (P_int i) := by rfl

/-- Bottom-left $m \times n$ interior-center boundary evaluation block $\Phi$ of the Kansa
collocation matrix, with $(h, j)$ entry $\phi_{P_j}(Q_h)$. -/
noncomputable def kansaInteriorEvalBlock {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d))
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun h j ↦ radialBasis φ (P_int j) (Q_bdry h)

theorem kansaInteriorEvalBlock_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    kansaInteriorEvalBlock φ P_int Q_bdry =
      Matrix.of fun h j ↦ radialBasis φ (P_int j) (Q_bdry h) := by rfl

@[simp, grind =]
theorem kansaInteriorEvalBlock_apply {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (h : Fin m) (j : Fin n) :
    kansaInteriorEvalBlock φ P_int Q_bdry h j = radialBasis φ (P_int j) (Q_bdry h) := by rfl

/-- Bottom-right $m \times m$ boundary interpolation block $\Psi$ of the Kansa collocation matrix,
with $(h, k)$ entry $\phi_{Q_k}(Q_h)$. -/
noncomputable def kansaBoundaryEvalBlock {d m : ℕ} (φ : ℝ → ℝ)
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun h k ↦ radialBasis φ (Q_bdry k) (Q_bdry h)

theorem kansaBoundaryEvalBlock_def {d m : ℕ} (φ : ℝ → ℝ)
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    kansaBoundaryEvalBlock φ Q_bdry =
      Matrix.of fun h k ↦ radialBasis φ (Q_bdry k) (Q_bdry h) := by rfl

@[simp, grind =]
theorem kansaBoundaryEvalBlock_apply {d m : ℕ} (φ : ℝ → ℝ)
    (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) (h k : Fin m) :
    kansaBoundaryEvalBlock φ Q_bdry h k = radialBasis φ (Q_bdry k) (Q_bdry h) := by rfl

/-- The unsymmetric Kansa block collocation matrix
$$K_{n,m}(\{P_i\}, \{Q_h\}) = \begin{pmatrix} \Delta \Phi & \Delta \Psi \\ \Phi & \Psi
\end{pmatrix}$$
indexed by `Fin n ⊕ Fin m`. -/
noncomputable def kansaMatrix {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (kansaInteriorLaplacianBlock φ P_int)
    (kansaBoundaryLaplacianBlock φ P_int Q_bdry)
    (kansaInteriorEvalBlock φ P_int Q_bdry) (kansaBoundaryEvalBlock φ Q_bdry)

theorem kansaMatrix_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    kansaMatrix φ P_int Q_bdry =
      Matrix.fromBlocks (kansaInteriorLaplacianBlock φ P_int)
        (kansaBoundaryLaplacianBlock φ P_int Q_bdry)
        (kansaInteriorEvalBlock φ P_int Q_bdry) (kansaBoundaryEvalBlock φ Q_bdry) := by rfl

@[simp, grind =]
theorem kansaMatrix_inl_inl {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) :
    kansaMatrix φ P_int Q_bdry (Sum.inl i) (Sum.inl j) =
      Δ (radialBasis φ (P_int j)) (P_int i) := by rfl

@[simp, grind =]
theorem kansaMatrix_inl_inr {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (k : Fin m) :
    kansaMatrix φ P_int Q_bdry (Sum.inl i) (Sum.inr k) =
      Δ (radialBasis φ (Q_bdry k)) (P_int i) := by rfl

@[simp, grind =]
theorem kansaMatrix_inr_inl {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (h : Fin m) (j : Fin n) :
    kansaMatrix φ P_int Q_bdry (Sum.inr h) (Sum.inl j) =
      radialBasis φ (P_int j) (Q_bdry h) := by rfl

@[simp, grind =]
theorem kansaMatrix_inr_inr {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (h k : Fin m) :
    kansaMatrix φ P_int Q_bdry (Sum.inr h) (Sum.inr k) =
      radialBasis φ (Q_bdry k) (Q_bdry h) := by rfl

/-- Base case $n = 0$: with zero interior points, the Kansa determinant equals the determinant of
the $m \times m$ boundary interpolation matrix `kansaBoundaryEvalBlock φ Q_bdry`. -/
@[simp, grind =]
theorem det_kansaMatrix_zero {d m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin 0 → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    (kansaMatrix φ P_int Q_bdry).det = (kansaBoundaryEvalBlock φ Q_bdry).det := by
  have hzero : kansaBoundaryLaplacianBlock φ P_int Q_bdry = 0 := Matrix.ext fun i ↦ Fin.elim0 i
  rw [kansaMatrix_def, hzero, Matrix.det_fromBlocks_zero₁₂, Matrix.det_isEmpty, one_mul]

/-- The MultiQuadric Kansa collocation matrix
$K_{n,m}^{\mathrm{MQ}}(\varepsilon; \{P_i\}, \{Q_h\})$. -/
noncomputable def mqKansaMatrix {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  kansaMatrix (mqProfile ε) P_int Q_bdry

theorem mqKansaMatrix_def {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    mqKansaMatrix ε P_int Q_bdry = kansaMatrix (mqProfile ε) P_int Q_bdry := by rfl

/-- The Inverse MultiQuadric Kansa collocation matrix
$K_{n,m}^{\mathrm{IMQ}}(\varepsilon; \{P_i\}, \{Q_h\})$. -/
noncomputable def imqKansaMatrix {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  kansaMatrix (imqProfile ε) P_int Q_bdry

theorem imqKansaMatrix_def {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    imqKansaMatrix ε P_int Q_bdry = kansaMatrix (imqProfile ε) P_int Q_bdry := by rfl

/-! ### Linear-system equivalence and unique solvability -/

/-- Linearity of the Laplacian across `kansaAnsatz` whenever all translated radial basis functions
$\phi_A$ are $C^2$ on $\mathbb{R}^d$. -/
theorem laplacian_kansaAnsatz {d n m : ℕ} {φ : ℝ → ℝ}
    (hφ : ∀ A : EuclideanSpace ℝ (Fin d), ContDiff ℝ 2 (radialBasis φ A))
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    Δ (kansaAnsatz φ P_int Q_bdry c d_coeff) P =
      ∑ j, c j * Δ (radialBasis φ (P_int j)) P +
        ∑ k, d_coeff k * Δ (radialBasis φ (Q_bdry k)) P := by
  have h1 : ContDiffAt ℝ 2 (fun Q ↦ ∑ j, c j * radialBasis φ (P_int j) Q) P :=
    ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hφ (P_int j)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun Q ↦ ∑ k, d_coeff k * radialBasis φ (Q_bdry k) Q) P :=
    ContDiffAt.sum fun k _ ↦ contDiffAt_const.mul (hφ (Q_bdry k)).contDiffAt
  have hsplit : kansaAnsatz φ P_int Q_bdry c d_coeff =
      (fun Q ↦ ∑ j, c j * radialBasis φ (P_int j) Q) +
        fun Q ↦ ∑ k, d_coeff k * radialBasis φ (Q_bdry k) Q := rfl
  rw [hsplit, h1.laplacian_add h2,
    laplacian_finset_sum Finset.univ _ P (fun j _ ↦ contDiffAt_const.mul (hφ (P_int j)).contDiffAt),
    laplacian_finset_sum Finset.univ _ P
      (fun k _ ↦ contDiffAt_const.mul (hφ (Q_bdry k)).contDiffAt)]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ by
      simpa [Pi.smul_def, smul_eq_mul] using laplacian_smul (c j) (hφ (P_int j)).contDiffAt
  · exact Finset.sum_congr rfl fun k _ ↦ by
      simpa [Pi.smul_def, smul_eq_mul] using laplacian_smul (d_coeff k) (hφ (Q_bdry k)).contDiffAt

/-- Unconditional Laplacian expansion of `kansaAnsatz` for MultiQuadrics. -/
theorem laplacian_kansaAnsatz_mqProfile {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    Δ (kansaAnsatz (mqProfile ε) P_int Q_bdry c d_coeff) P =
      ∑ j, c j * Δ (mqBasis ε (P_int j)) P + ∑ k, d_coeff k * Δ (mqBasis ε (Q_bdry k)) P :=
  laplacian_kansaAnsatz (contDiff_mqBasis ε) P_int Q_bdry c d_coeff P

/-- Unconditional Laplacian expansion of `kansaAnsatz` for Inverse MultiQuadrics. -/
theorem laplacian_kansaAnsatz_imqProfile {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) (P : EuclideanSpace ℝ (Fin d)) :
    Δ (kansaAnsatz (imqProfile ε) P_int Q_bdry c d_coeff) P =
      ∑ j, c j * Δ (imqBasis ε (P_int j)) P + ∑ k, d_coeff k * Δ (imqBasis ε (Q_bdry k)) P :=
  laplacian_kansaAnsatz (contDiff_imqBasis ε) P_int Q_bdry c d_coeff P

/-- **Block linear-system equivalence for Kansa collocation**: when every translated basis function
$\phi_A$ is $C^2$ on $\mathbb{R}^d$, the matrix equation
$K_{n,m} \begin{pmatrix} c \\ d \end{pmatrix} = \begin{pmatrix} f(P_i) \\ g(Q_h) \end{pmatrix}$ is
equivalent to `SolvesDiscreteDirichletPoisson`. -/
theorem kansaMatrix_mulVec_eq_iff {d n m : ℕ} {φ : ℝ → ℝ}
    (hφ : ∀ A : EuclideanSpace ℝ (Fin d), ContDiff ℝ 2 (radialBasis φ A))
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) :
    kansaMatrix φ P_int Q_bdry *ᵥ Sum.elim c d_coeff = Sum.elim (f ∘ P_int) (g ∘ Q_bdry) ↔
      SolvesDiscreteDirichletPoisson φ P_int Q_bdry f g c d_coeff := by
  rw [kansaMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Sum.elim_eq_iff, funext_iff, funext_iff, solvesDiscreteDirichletPoisson_iff]
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun h ↦ ?_)
  · simp [Matrix.mulVec, dotProduct, laplacian_kansaAnsatz hφ, mul_comm]
  · simp [Matrix.mulVec, dotProduct, kansaAnsatz_def, mul_comm]

/-- Linear-system equivalence for MultiQuadric Kansa collocation. -/
theorem mqKansaMatrix_mulVec_eq_iff {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) :
    mqKansaMatrix ε P_int Q_bdry *ᵥ Sum.elim c d_coeff = Sum.elim (f ∘ P_int) (g ∘ Q_bdry) ↔
      SolvesDiscreteDirichletPoisson (mqProfile ε) P_int Q_bdry f g c d_coeff :=
  kansaMatrix_mulVec_eq_iff (contDiff_mqBasis ε) P_int Q_bdry f g c d_coeff

/-- Linear-system equivalence for Inverse MultiQuadric Kansa collocation. -/
theorem imqKansaMatrix_mulVec_eq_iff {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (c : Fin n → ℝ) (d_coeff : Fin m → ℝ) :
    imqKansaMatrix ε P_int Q_bdry *ᵥ Sum.elim c d_coeff = Sum.elim (f ∘ P_int) (g ∘ Q_bdry) ↔
      SolvesDiscreteDirichletPoisson (imqProfile ε) P_int Q_bdry f g c d_coeff :=
  kansaMatrix_mulVec_eq_iff (contDiff_imqBasis ε) P_int Q_bdry f g c d_coeff

/-- **Unique solvability of discrete Kansa collocation** when `kansaMatrix φ P_int Q_bdry` is
invertible (`IsUnit`). -/
theorem existsUnique_solvesDiscreteDirichletPoisson_of_isUnit {d n m : ℕ} {φ : ℝ → ℝ}
    (hφ : ∀ A : EuclideanSpace ℝ (Fin d), ContDiff ℝ 2 (radialBasis φ A))
    {P_int : Fin n → EuclideanSpace ℝ (Fin d)} {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)}
    (hK : IsUnit (kansaMatrix φ P_int Q_bdry)) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
      SolvesDiscreteDirichletPoisson φ P_int Q_bdry f g cd.1 cd.2 := by
  obtain ⟨u, hu⟩ := hK
  let rhs : Fin n ⊕ Fin m → ℝ := Sum.elim (f ∘ P_int) (g ∘ Q_bdry)
  let w : Fin n ⊕ Fin m → ℝ := (↑u⁻¹ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *ᵥ rhs
  refine ⟨(w ∘ Sum.inl, w ∘ Sum.inr), ?_, ?_⟩
  · dsimp only
    rw [← kansaMatrix_mulVec_eq_iff hφ, Sum.elim_comp_inl_inr, ← hu, Matrix.mulVec_mulVec,
      Units.mul_inv, Matrix.one_mulVec]
  · rintro ⟨c', d'⟩ hcd'
    rw [← kansaMatrix_mulVec_eq_iff hφ, ← hu] at hcd'
    have hw_eq : Sum.elim c' d' = w := by
      calc Sum.elim c' d'
          = (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *ᵥ Sum.elim c' d' :=
              (Matrix.one_mulVec _).symm
        _ = (↑u⁻¹ * (u : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ)) *ᵥ Sum.elim c' d' := by
              rw [Units.inv_mul]
        _ = (↑u⁻¹ : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *ᵥ
              ((u : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ) *ᵥ Sum.elim c' d') :=
              (Matrix.mulVec_mulVec _ _ _).symm
        _ = w := by rw [hcd']
    ext i
    · exact congrFun hw_eq (Sum.inl i)
    · exact congrFun hw_eq (Sum.inr i)

/-- Unique solvability of discrete Kansa collocation when `(kansaMatrix φ P_int Q_bdry).det ≠ 0`.
-/
theorem existsUnique_solvesDiscreteDirichletPoisson_of_det_ne_zero {d n m : ℕ} {φ : ℝ → ℝ}
    (hφ : ∀ A : EuclideanSpace ℝ (Fin d), ContDiff ℝ 2 (radialBasis φ A))
    {P_int : Fin n → EuclideanSpace ℝ (Fin d)} {Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)}
    (hdet : (kansaMatrix φ P_int Q_bdry).det ≠ 0) (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
      SolvesDiscreteDirichletPoisson φ P_int Q_bdry f g cd.1 cd.2 :=
  existsUnique_solvesDiscreteDirichletPoisson_of_isUnit hφ
    ((Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit) f g

/-! ### Augmented Kansa matrix $\tilde{K}(P)$, `Fin.snoc` identity, and determinant analyticity -/

/-- Top-left $(n + 1) \times (n + 1)$ interior Laplacian block of the augmented Kansa matrix
$\tilde{K}(P)$, where row `Fin.last n` and column `Fin.last n` evaluate $\Delta \phi_{P_j}(P)$ and
diagonal entry `(Fin.last n, Fin.last n)` equals the center constant $\Delta \phi_0(0)$. -/
noncomputable def augmentedInteriorLaplacianBlock {d n : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r s ↦
    Fin.lastCases
      (Fin.lastCases (Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0)
        (fun j ↦ Δ (radialBasis φ (P_int j)) P) s)
      (fun i ↦ Fin.lastCases (Δ (radialBasis φ (P_int i)) P)
        (fun j ↦ Δ (radialBasis φ (P_int j)) (P_int i)) s) r

/-- Top-right $(n + 1) \times m$ boundary Laplacian block of $\tilde{K}(P)$, appending row
$k \mapsto \Delta \phi_{Q_k}(P)$ at `Fin.last n`. -/
noncomputable def augmentedBoundaryLaplacianBlock {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (n + 1)) (Fin m) ℝ :=
  Matrix.of fun r k ↦
    Fin.lastCases (Δ (radialBasis φ (Q_bdry k)) P)
      (fun i ↦ Δ (radialBasis φ (Q_bdry k)) (P_int i)) r

/-- Bottom-left $m \times (n + 1)$ evaluation block of $\tilde{K}(P)$, appending column
$h \mapsto \psi_h(P) = \phi_{Q_h}(P)$ at `Fin.last n`. -/
noncomputable def augmentedInteriorEvalBlock {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun h s ↦
    Fin.lastCases (radialBasis φ (Q_bdry h) P) (fun j ↦ radialBasis φ (P_int j) (Q_bdry h)) s

/-- The augmented Kansa matrix $\tilde{K}(P)$ of order $(n + 1 + m) \times (n + 1 + m)$ parametrized
by a variable interior point $P \in \mathbb{R}^d$. -/
noncomputable def augmentedKansaMatrix {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (n + 1) ⊕ Fin m) (Fin (n + 1) ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (augmentedInteriorLaplacianBlock φ P_int P)
    (augmentedBoundaryLaplacianBlock φ P_int Q_bdry P)
    (augmentedInteriorEvalBlock φ P_int Q_bdry P) (kansaBoundaryEvalBlock φ Q_bdry)

theorem augmentedKansaMatrix_def {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) :
    augmentedKansaMatrix φ P_int Q_bdry P =
      Matrix.fromBlocks (augmentedInteriorLaplacianBlock φ P_int P)
        (augmentedBoundaryLaplacianBlock φ P_int Q_bdry P)
        (augmentedInteriorEvalBlock φ P_int Q_bdry P) (kansaBoundaryEvalBlock φ Q_bdry) := by rfl

@[simp, grind =]
theorem augmentedKansaMatrix_inl_castSucc_inl_castSucc {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    augmentedKansaMatrix φ P_int Q_bdry P (Sum.inl i.castSucc) (Sum.inl j.castSucc) =
      Δ (radialBasis φ (P_int j)) (P_int i) := by
  simp [augmentedKansaMatrix, augmentedInteriorLaplacianBlock]

@[simp, grind =]
theorem augmentedKansaMatrix_inl_castSucc_inl_last {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    augmentedKansaMatrix φ P_int Q_bdry P (Sum.inl i.castSucc) (Sum.inl (Fin.last n)) =
      Δ (radialBasis φ (P_int i)) P := by
  simp [augmentedKansaMatrix, augmentedInteriorLaplacianBlock]

@[simp, grind =]
theorem augmentedKansaMatrix_inl_last_inl_castSucc {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    augmentedKansaMatrix φ P_int Q_bdry P (Sum.inl (Fin.last n)) (Sum.inl j.castSucc) =
      Δ (radialBasis φ (P_int j)) P := by
  simp [augmentedKansaMatrix, augmentedInteriorLaplacianBlock]

@[simp, grind =]
theorem augmentedKansaMatrix_inl_last_inl_last {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) :
    augmentedKansaMatrix φ P_int Q_bdry P (Sum.inl (Fin.last n)) (Sum.inl (Fin.last n)) =
      Δ (radialBasis φ (0 : EuclideanSpace ℝ (Fin d))) 0 := by
  simp [augmentedKansaMatrix, augmentedInteriorLaplacianBlock]

@[simp, grind =]
theorem augmentedKansaMatrix_inl_castSucc_inr {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) (i : Fin n) (k : Fin m) :
    augmentedKansaMatrix φ P_int Q_bdry P (Sum.inl i.castSucc) (Sum.inr k) =
      Δ (radialBasis φ (Q_bdry k)) (P_int i) := by
  simp [augmentedKansaMatrix, augmentedBoundaryLaplacianBlock]

@[simp, grind =]
theorem augmentedKansaMatrix_inl_last_inr {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    augmentedKansaMatrix φ P_int Q_bdry P (Sum.inl (Fin.last n)) (Sum.inr k) =
      Δ (radialBasis φ (Q_bdry k)) P := by
  simp [augmentedKansaMatrix, augmentedBoundaryLaplacianBlock]

@[simp, grind =]
theorem augmentedKansaMatrix_inr_inl_castSucc {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) (h : Fin m) (j : Fin n) :
    augmentedKansaMatrix φ P_int Q_bdry P (Sum.inr h) (Sum.inl j.castSucc) =
      radialBasis φ (P_int j) (Q_bdry h) := by
  simp [augmentedKansaMatrix, augmentedInteriorEvalBlock]

@[simp, grind =]
theorem augmentedKansaMatrix_inr_inl_last {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) (h : Fin m) :
    augmentedKansaMatrix φ P_int Q_bdry P (Sum.inr h) (Sum.inl (Fin.last n)) =
      radialBasis φ (Q_bdry h) P := by
  simp [augmentedKansaMatrix, augmentedInteriorEvalBlock]

@[simp, grind =]
theorem augmentedKansaMatrix_inr_inr {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) (h k : Fin m) :
    augmentedKansaMatrix φ P_int Q_bdry P (Sum.inr h) (Sum.inr k) =
      radialBasis φ (Q_bdry k) (Q_bdry h) := by rfl

/-- **Inductive augmentation identity $K_{n+1} = \tilde{K}(P_{n+1})$**: appending a new interior
collocation point $P$ via `Fin.snoc P_int P` yields `augmentedKansaMatrix φ P_int Q_bdry P` by
symmetry of `radialBasis` and of $\Delta \circ \mathrm{radialBasis}$ together with translation
invariance on the diagonal. -/
theorem kansaMatrix_snoc_eq_augmentedKansaMatrix {d n m : ℕ} (φ : ℝ → ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) :
    kansaMatrix φ (Fin.snoc P_int P) Q_bdry = augmentedKansaMatrix φ P_int Q_bdry P := by
  ext r c
  rcases r with i | h <;> rcases c with j | k
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp [laplacian_radialBasis_self]
    · simp
    · simp [laplacian_radialBasis_symm]
    · simp
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> simp
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp [radialBasis_symm]
    · simp
  · simp

/-- Inductive augmentation identity $K_{n+1} = \tilde{K}(P_{n+1})$ specialized to MultiQuadrics. -/
theorem kansaMatrix_snoc_mqProfile_eq_augmentedKansaMatrix {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) :
    kansaMatrix (mqProfile ε) (Fin.snoc P_int P) Q_bdry =
      augmentedKansaMatrix (mqProfile ε) P_int Q_bdry P :=
  kansaMatrix_snoc_eq_augmentedKansaMatrix (mqProfile ε) P_int Q_bdry P

/-- Inductive augmentation identity $K_{n+1} = \tilde{K}(P_{n+1})$ specialized to Inverse
MultiQuadrics. -/
theorem kansaMatrix_snoc_imqProfile_eq_augmentedKansaMatrix {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) :
    kansaMatrix (imqProfile ε) (Fin.snoc P_int P) Q_bdry =
      augmentedKansaMatrix (imqProfile ε) P_int Q_bdry P :=
  kansaMatrix_snoc_eq_augmentedKansaMatrix (imqProfile ε) P_int Q_bdry P

/-- Inductive augmentation identity $K_{n+1} = \tilde{K}(P_{n+1})$ specialized to
`powerQuadricProfile`. -/
theorem kansaMatrix_snoc_powerQuadricProfile_eq_augmentedKansaMatrix {d n m : ℕ} (s ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P : EuclideanSpace ℝ (Fin d)) :
    kansaMatrix (powerQuadricProfile s ε) (Fin.snoc P_int P) Q_bdry =
      augmentedKansaMatrix (powerQuadricProfile s ε) P_int Q_bdry P :=
  kansaMatrix_snoc_eq_augmentedKansaMatrix (powerQuadricProfile s ε) P_int Q_bdry P

/-- Pointwise real analyticity of every entry of `augmentedKansaMatrix (powerQuadricProfile s ε)`
as a function of $P \in \mathbb{R}^d$. -/
theorem analyticAt_augmentedKansaMatrix_entry_powerQuadricProfile {d n m : ℕ} (s ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (r c : Fin (n + 1) ⊕ Fin m) (P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ
      (fun P ↦ augmentedKansaMatrix (powerQuadricProfile s ε) P_int Q_bdry P r c) P₀ := by
  rcases r with i | h <;> rcases c with j | k
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [augmentedKansaMatrix_inl_last_inl_last]; exact analyticAt_const
    · simp only [augmentedKansaMatrix_inl_last_inl_castSucc]
      exact analyticAt_laplacian_powerQuadricBasis s ε (P_int j₀) P₀
    · simp only [augmentedKansaMatrix_inl_castSucc_inl_last]
      exact analyticAt_laplacian_powerQuadricBasis s ε (P_int i₀) P₀
    · simp only [augmentedKansaMatrix_inl_castSucc_inl_castSucc]; exact analyticAt_const
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · simp only [augmentedKansaMatrix_inl_last_inr]
      exact analyticAt_laplacian_powerQuadricBasis s ε (Q_bdry k) P₀
    · simp only [augmentedKansaMatrix_inl_castSucc_inr]; exact analyticAt_const
  · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
    · simp only [augmentedKansaMatrix_inr_inl_last]
      exact analyticAt_powerQuadricBasis s ε (Q_bdry h) P₀
    · simp only [augmentedKansaMatrix_inr_inl_castSucc]; exact analyticAt_const
  · simp only [augmentedKansaMatrix_inr_inr]; exact analyticAt_const

/-- Pointwise real analyticity of $\delta(P) = \det(\tilde{K}(P))$ for `powerQuadricProfile s ε` at
every $P_0 \in \mathbb{R}^d$. -/
theorem analyticAt_det_augmentedKansaMatrix_powerQuadricProfile {d n m : ℕ} (s ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d))
    (P₀ : EuclideanSpace ℝ (Fin d)) :
    AnalyticAt ℝ
      (fun P ↦ (augmentedKansaMatrix (powerQuadricProfile s ε) P_int Q_bdry P).det) P₀ :=
  analyticAt_matrix_det fun r c ↦
    analyticAt_augmentedKansaMatrix_entry_powerQuadricProfile s ε P_int Q_bdry r c P₀

/-- Global real analyticity of $\delta(P) = \det(\tilde{K}(P))$ for `powerQuadricProfile s ε` on
$\mathbb{R}^d$. -/
theorem analyticOnNhd_det_augmentedKansaMatrix_powerQuadricProfile {d n m : ℕ} (s ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ
      (fun P ↦ (augmentedKansaMatrix (powerQuadricProfile s ε) P_int Q_bdry P).det) Set.univ :=
  fun P₀ _ ↦ analyticAt_det_augmentedKansaMatrix_powerQuadricProfile s ε P_int Q_bdry P₀

/-- Global real analyticity of $\delta(P) = \det(\tilde{K}(P))$ for MultiQuadrics (`mqProfile ε`)
on $\mathbb{R}^d$. -/
theorem analyticOnNhd_det_augmentedKansaMatrix_mqProfile {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ
      (fun P ↦ (augmentedKansaMatrix (mqProfile ε) P_int Q_bdry P).det) Set.univ := by
  rw [funext (mqProfile_eq_powerQuadricProfile ε)]
  exact analyticOnNhd_det_augmentedKansaMatrix_powerQuadricProfile (1 / 2) ε P_int Q_bdry

/-- Global real analyticity of $\delta(P) = \det(\tilde{K}(P))$ for Inverse MultiQuadrics
(`imqProfile ε`) on $\mathbb{R}^d$. -/
theorem analyticOnNhd_det_augmentedKansaMatrix_imqProfile {d n m : ℕ} (ε : ℝ)
    (P_int : Fin n → EuclideanSpace ℝ (Fin d)) (Q_bdry : Fin m → EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ
      (fun P ↦ (augmentedKansaMatrix (imqProfile ε) P_int Q_bdry P).det) Set.univ := by
  rw [funext (imqProfile_eq_powerQuadricProfile ε)]
  exact analyticOnNhd_det_augmentedKansaMatrix_powerQuadricProfile (-1 / 2) ε P_int Q_bdry

end Papers.arxiv_2403_18017

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.QuasiperiodicCovariance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Non-Autonomous Quasiperiodic 2-Torus Example

First analytical quasiperiodic-torus example from Section 3.2 of Ahsan, Dankowicz, and Kuehn
(`arXiv:2404.13429v1`, lines 1018–1055 of `AhsanDankowiczKuehn.tex`) under standard Lean axioms:

- `1`-periodic drift `quasiEx1Drift`, quadratic noise `quasiEx1Noise`, quasiperiodic trajectory
  `quasiEx1Gamma` (`(1031–1034)`), exact spatial Fréchet derivative `quasiEx1Jacobian`, and exact
  variational propagator `quasiEx1FundMat` (`(1037)`) with inverse `quasiEx1FundMatInv`.
- Phase tangent propagation
  $\partial_\phi \gamma(\phi, t) = X(\phi, t)\partial_\phi \gamma(\phi, 0)$
  contrasted with non-autonomous failure
  $\partial_t \gamma(\phi, 1) \neq X(\phi, 1)\partial_t \gamma(\phi, 0)$ (line 1039).
- Normalized covector `quasiEx1Covector` (`(1041)`), radial projection family `quasiEx1Proj`
  (`(1045–1047)`), and exact stationary/quasiperiodic covariance `quasiEx1InitCov` (`(1052–1053)`,
  `\label{eq:quasiex1pred}`) and `quasiEx1Cov` satisfying variation-of-constants, the 1-period
  shift recurrence, and the convergent infinite-series formula (`quasiEx1InitCov_eq_tsum`).

## Main declarations

* `Papers.«arxiv-2404.13429».quasiEx1Drift`,
  `Papers.«arxiv-2404.13429».quasiEx1Gamma`,
  `Papers.«arxiv-2404.13429».quasiEx1FundMat`,
  `Papers.«arxiv-2404.13429».quasiEx1Covector`,
  `Papers.«arxiv-2404.13429».quasiEx1Proj`,
  `Papers.«arxiv-2404.13429».quasiEx1InitCov`,
  `Papers.«arxiv-2404.13429».quasiEx1Cov`,
  `Papers.«arxiv-2404.13429».quasiEx1InitCov_eq_tsum`.

## Source correspondence

- `arXiv:2404.13429v1`, Section 3.2 Example 1 (lines 1018–1055 of `AhsanDankowiczKuehn.tex`):
  `(1020)–(1047)`, `\label{eq:quasiex1pred}`.

## Formalization notes

None in Section 3.2 Example 1 (`arXiv:2404.13429v1`); all analytical formulas `(1031)`–`(1053)`
are verified exact as written.
-/

public section

open Filter Set MeasureTheory intervalIntegral
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2404_13429

section Helpers

/-- First standard basis vector `(1, 0)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def qpE2₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- Second standard basis vector `(0, 1)` of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def qpE2₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]

/-- First coordinate continuous linear projection on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def qpP2₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0

/-- Second coordinate continuous linear projection on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def qpP2₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1

private noncomputable def qpE₀₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
private noncomputable def qpE₀₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
private noncomputable def qpE₁₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
private noncomputable def qpE₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]

private noncomputable def matrixPiCLEQP (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun M i j ↦ M i j, invFun := Matrix.of, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private noncomputable def matrixEntryCLMQP (a b : ℕ) (i : Fin a) (j : Fin b) :
    Matrix (Fin a) (Fin b) ℝ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b ↦ ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a ↦ Fin b → ℝ) i)).comp
    (matrixPiCLEQP a b).toContinuousLinearMap

private theorem continuous_matrix_iff_qp {X : Type*} [TopologicalSpace X] {a b : ℕ}
    {M : X → Matrix (Fin a) (Fin b) ℝ} : Continuous M ↔ ∀ i j, Continuous (fun x ↦ M x i j) :=
  ⟨fun hM i j ↦ (matrixEntryCLMQP a b i j).continuous.comp hM,
    fun h ↦ (matrixPiCLEQP a b).symm.continuous.comp (continuous_pi fun i ↦ continuous_pi (h i))⟩

private theorem intervalIntegral_matrix_apply_qp {a b : ℕ} {φ : ℝ → Matrix (Fin a) (Fin b) ℝ}
    (hφ : Continuous φ) (u v : ℝ) (i : Fin a) (k : Fin b) :
    (∫ s in u..v, φ s) i k = ∫ s in u..v, φ s i k :=
  ((matrixEntryCLMQP a b i k).intervalIntegral_comp_comm (hφ.intervalIntegrable u v)).symm

private theorem hasDerivAt_cos_affine (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (a + b * s)) (-b * Real.sin (a + b * t)) t := by
  have hlin : HasDerivAt (fun s ↦ a + b * s) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  refine ((Real.hasDerivAt_cos (a + b * t)).comp t hlin).congr_deriv ?_
  ring

private theorem hasDerivAt_sin_affine (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (a + b * s)) (b * Real.cos (a + b * t)) t := by
  have hlin : HasDerivAt (fun s ↦ a + b * s) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  refine ((Real.hasDerivAt_sin (a + b * t)).comp t hlin).congr_deriv ?_
  ring

private theorem hasDerivAt_exp_affine (a b t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (a + b * s)) (b * Real.exp (a + b * t)) t := by
  have hlin : HasDerivAt (fun s ↦ a + b * s) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  refine ((Real.hasDerivAt_exp (a + b * t)).comp t hlin).congr_deriv ?_
  ring

private theorem hasDerivAt_matrix_of_entries_qp {M M' : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (h00 : HasDerivAt (fun s ↦ M s 0 0) (M' t 0 0) t)
    (h01 : HasDerivAt (fun s ↦ M s 0 1) (M' t 0 1) t)
    (h10 : HasDerivAt (fun s ↦ M s 1 0) (M' t 1 0) t)
    (h11 : HasDerivAt (fun s ↦ M s 1 1) (M' t 1 1) t) : HasDerivAt M (M' t) t := by
  have hM : M = fun s ↦ M s 0 0 • qpE₀₀ + M s 0 1 • qpE₀₁ + M s 1 0 • qpE₁₀ +
      M s 1 1 • qpE₁₁ := by
    ext s i j; fin_cases i <;> fin_cases j <;> simp [qpE₀₀, qpE₀₁, qpE₁₀, qpE₁₁]
  have hM' : M' t = M' t 0 0 • qpE₀₀ + M' t 0 1 • qpE₀₁ + M' t 1 0 • qpE₁₀ +
      M' t 1 1 • qpE₁₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [qpE₀₀, qpE₀₁, qpE₁₀, qpE₁₁]
  rw [hM, hM']
  exact (((h00.smul_const qpE₀₀).add (h01.smul_const qpE₀₁)).add (h10.smul_const qpE₁₀)).add
    (h11.smul_const qpE₁₁)

end Helpers

/-! ### Part 1: Example 1 — Non-Autonomous Stochastically Perturbed Quasiperiodic 2-Torus -/

section QuasiperiodicExample1

/-- Positive `1`-periodic denominator $b(t) = 1 + \omega^2 - \cos 2\pi t - \omega \sin 2\pi t$
from Section 3.2 Example 1 (line 1035). -/
noncomputable def quasiEx1Denom (ω t : ℝ) : ℝ :=
  1 + ω ^ 2 - Real.cos (2 * Real.pi * t) - ω * Real.sin (2 * Real.pi * t)

/-- Explicit definition of `quasiEx1Denom`. -/
theorem quasiEx1Denom_def (ω t : ℝ) :
    quasiEx1Denom ω t =
      1 + ω ^ 2 - Real.cos (2 * Real.pi * t) - ω * Real.sin (2 * Real.pi * t) := by rfl

/-- Unit periodicity $b(t + 1) = b(t)$ of `quasiEx1Denom`. -/
theorem quasiEx1Denom_periodic (ω : ℝ) : Function.Periodic (quasiEx1Denom ω) 1 := fun t ↦ by
  rw [quasiEx1Denom_def, quasiEx1Denom_def,
    show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Value $b(0) = \omega^2$. -/
@[simp] theorem quasiEx1Denom_zero (ω : ℝ) : quasiEx1Denom ω 0 = ω ^ 2 := by
  simp [quasiEx1Denom_def]

/-- Value $b(1) = \omega^2$. -/
@[simp] theorem quasiEx1Denom_one (ω : ℝ) : quasiEx1Denom ω 1 = ω ^ 2 := by
  simpa using quasiEx1Denom_periodic ω 0

/-- Integer-time value $b(k) = \omega^2$ for all $k \in \mathbb{N}$. -/
theorem quasiEx1Denom_natCast (ω : ℝ) (k : ℕ) : quasiEx1Denom ω k = ω ^ 2 := by
  simpa using (quasiEx1Denom_periodic ω).nat_mul_eq k

/-- Strict positivity $0 < b(t)$ for every $\omega \neq 0$ and $t \in \mathbb{R}$. -/
theorem quasiEx1Denom_pos {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) : 0 < quasiEx1Denom ω t := by
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  have h2 : 2 * quasiEx1Denom ω t =
      (1 - Real.cos (2 * Real.pi * t)) ^ 2 + (ω - Real.sin (2 * Real.pi * t)) ^ 2 + ω ^ 2 := by
    rw [quasiEx1Denom_def]; linear_combination -hcs
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  nlinarith [sq_nonneg (1 - Real.cos (2 * Real.pi * t)),
    sq_nonneg (ω - Real.sin (2 * Real.pi * t))]

/-- Time derivative $b'(t) = 2\pi(\sin 2\pi t - \omega \cos 2\pi t)$ of `quasiEx1Denom`. -/
theorem hasDerivAt_quasiEx1Denom (ω t : ℝ) :
    HasDerivAt (quasiEx1Denom ω)
      (2 * Real.pi * (Real.sin (2 * Real.pi * t) - ω * Real.cos (2 * Real.pi * t))) t := by
  rw [show quasiEx1Denom ω = fun s ↦
      1 + ω ^ 2 - Real.cos (0 + 2 * Real.pi * s) - ω * Real.sin (0 + 2 * Real.pi * s) from
    funext fun s ↦ by simp [quasiEx1Denom_def]]
  have hc := hasDerivAt_cos_affine 0 (2 * Real.pi) t
  have hs := hasDerivAt_sin_affine 0 (2 * Real.pi) t
  refine (((hasDerivAt_const t (1 + ω ^ 2)).sub hc).sub (hs.const_mul ω)).congr_deriv ?_
  simp only [zero_add]; ring

/-- Non-autonomous `1`-periodic drift vector field `(1025)` of Section 3.2 Example 1:
$f(t, x) = (-\Omega x_2 + x_1(1 + \sqrt{x_1^2 + x_2^2}(\cos 2\pi t - 1)),\,
\Omega x_1 + x_2(1 + \sqrt{x_1^2 + x_2^2}(\cos 2\pi t - 1)))$. -/
noncomputable def quasiEx1Drift (Ω t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let r := Real.sqrt (qpP2₀ x ^ 2 + qpP2₁ x ^ 2)
  let g := 1 + r * (Real.cos (2 * Real.pi * t) - 1)
  (-Ω * qpP2₁ x + qpP2₀ x * g) • qpE2₀ + (Ω * qpP2₀ x + qpP2₁ x * g) • qpE2₁

/-- Explicit definition of `quasiEx1Drift`. -/
theorem quasiEx1Drift_def (Ω t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    quasiEx1Drift Ω t x =
      (-Ω * qpP2₁ x + qpP2₀ x * (1 + Real.sqrt (qpP2₀ x ^ 2 + qpP2₁ x ^ 2) *
        (Real.cos (2 * Real.pi * t) - 1))) • qpE2₀ +
      (Ω * qpP2₀ x + qpP2₁ x * (1 + Real.sqrt (qpP2₀ x ^ 2 + qpP2₁ x ^ 2) *
        (Real.cos (2 * Real.pi * t) - 1))) • qpE2₁ := by rfl

/-- Unit periodicity in $t$ of `quasiEx1Drift`. -/
theorem quasiEx1Drift_periodic (Ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (fun t ↦ quasiEx1Drift Ω t x) 1 := fun t ↦ by
  simp only [quasiEx1Drift_def, show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- Quadratic noise vector `(1027)` of Section 3.2 Example 1:
$F(x) = (x_1 x_2, x_2^2)^{\mathsf{T}}$. -/
noncomputable def quasiEx1Noise (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![qpP2₀ x * qpP2₁ x], ![qpP2₁ x * qpP2₁ x]]

/-- Explicit definition of `quasiEx1Noise`. -/
theorem quasiEx1Noise_def (x : EuclideanSpace ℝ (Fin 2)) :
    quasiEx1Noise x = Matrix.of ![![qpP2₀ x * qpP2₁ x], ![qpP2₁ x * qpP2₁ x]] := by rfl

/-- Exact quasiperiodic solution `(1031–1034)` of Section 3.2 Example 1 ($\rho = \Omega / \omega$):
$\gamma(\phi, t) = \frac{1 + \omega^2}{b(t)}
(\cos 2\pi(\phi + (\Omega/\omega)t),\, \sin 2\pi(\phi + (\Omega/\omega)t))^{\mathsf{T}}$. -/
noncomputable def quasiEx1Gamma (ω Ω φ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let r := (1 + ω ^ 2) / quasiEx1Denom ω t
  let θ := 2 * Real.pi * (φ + (Ω / ω) * t)
  (r * Real.cos θ) • qpE2₀ + (r * Real.sin θ) • qpE2₁

/-- Explicit definition of `quasiEx1Gamma`. -/
theorem quasiEx1Gamma_def (ω Ω φ t : ℝ) :
    quasiEx1Gamma ω Ω φ t =
      ((1 + ω ^ 2) / quasiEx1Denom ω t * Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))) • qpE2₀ +
      ((1 + ω ^ 2) / quasiEx1Denom ω t * Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))) • qpE2₁ := by
  rfl

/-- Unit periodicity in $\phi$ of `quasiEx1Gamma`. -/
theorem quasiEx1Gamma_periodic_phi (ω Ω t : ℝ) :
    Function.Periodic (fun φ ↦ quasiEx1Gamma ω Ω φ t) 1 := fun φ ↦ by
  simp only [quasiEx1Gamma_def,
    show 2 * Real.pi * (φ + 1 + (Ω / ω) * t) = 2 * Real.pi * (φ + (Ω / ω) * t) + 2 * Real.pi by
      ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Quasiperiodic shift identity $\gamma(\phi, t + 1) = \gamma(\phi + \Omega/\omega, t)$. -/
theorem quasiEx1Gamma_quasiperiodic (ω Ω φ t : ℝ) :
    quasiEx1Gamma ω Ω φ (t + 1) = quasiEx1Gamma ω Ω (φ + Ω / ω) t := by
  simp only [quasiEx1Gamma_def, quasiEx1Denom_periodic ω t,
    show φ + (Ω / ω) * (t + 1) = φ + Ω / ω + (Ω / ω) * t by ring]

private theorem norm_sq_quasiEx1Gamma (ω Ω φ t : ℝ) :
    qpP2₀ (quasiEx1Gamma ω Ω φ t) ^ 2 + qpP2₁ (quasiEx1Gamma ω Ω φ t) ^ 2 =
      ((1 + ω ^ 2) / quasiEx1Denom ω t) ^ 2 := by
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * (φ + (Ω / ω) * t))
  simp only [quasiEx1Gamma_def, qpE2₀, qpE2₁, qpP2₀, qpP2₁, PiLp.proj_apply,
    WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
  linear_combination ((1 + ω ^ 2) / quasiEx1Denom ω t) ^ 2 * hcs

private theorem sqrt_norm_sq_quasiEx1Gamma {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    Real.sqrt (qpP2₀ (quasiEx1Gamma ω Ω φ t) ^ 2 + qpP2₁ (quasiEx1Gamma ω Ω φ t) ^ 2) =
      (1 + ω ^ 2) / quasiEx1Denom ω t := by
  have hr : 0 < (1 + ω ^ 2) / quasiEx1Denom ω t :=
    div_pos (by positivity) (quasiEx1Denom_pos hω t)
  rw [norm_sq_quasiEx1Gamma, Real.sqrt_sq hr.le]

/-- Deterministic non-autonomous ODE `(1020–1034)`:
$\partial_t \gamma(\phi, t) = (2\pi / \omega)\, f(t, \gamma(\phi, t))$ for $\omega \neq 0$. -/
theorem hasDerivAt_quasiEx1Gamma_time {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    HasDerivAt (quasiEx1Gamma ω Ω φ)
      ((2 * Real.pi / ω) • quasiEx1Drift Ω t (quasiEx1Gamma ω Ω φ t)) t := by
  have hb_ne : quasiEx1Denom ω t ≠ 0 := (quasiEx1Denom_pos hω t).ne'
  have hr_deriv : HasDerivAt (fun s ↦ (1 + ω ^ 2) / quasiEx1Denom ω s)
      (-(1 + ω ^ 2) * (2 * Real.pi * (Real.sin (2 * Real.pi * t) - ω * Real.cos (2 * Real.pi * t)))
        / quasiEx1Denom ω t ^ 2) t := by
    refine (((hasDerivAt_quasiEx1Denom ω t).inv hb_ne).const_mul (1 + ω ^ 2)).congr_deriv ?_
    field_simp [hb_ne]
  have hc := hasDerivAt_cos_affine (2 * Real.pi * φ) (2 * Real.pi * (Ω / ω)) t
  have hs := hasDerivAt_sin_affine (2 * Real.pi * φ) (2 * Real.pi * (Ω / ω)) t
  refine ((((hr_deriv.mul hc).smul_const qpE2₀).add
    ((hr_deriv.mul hs).smul_const qpE2₁)).congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp only [Pi.add_apply, Pi.mul_apply, quasiEx1Gamma_def,
        show 2 * Real.pi * (φ + (Ω / ω) * s) =
          2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s by ring])).congr_deriv ?_
  rw [quasiEx1Drift_def, sqrt_norm_sq_quasiEx1Gamma hω Ω φ t]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, quasiEx1Gamma_def, quasiEx1Denom_def,
      qpE2₀, qpE2₁, qpP2₀, qpP2₁, PiLp.proj_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add] <;>
    · rw [show 2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * t =
        2 * Real.pi * (φ + (Ω / ω) * t) by ring]
      generalize Real.cos (2 * Real.pi * (φ + (Ω / ω) * t)) = ct
      generalize Real.sin (2 * Real.pi * (φ + (Ω / ω) * t)) = st
      have hb_ne' : 1 + ω ^ 2 - Real.cos (2 * Real.pi * t) - ω * Real.sin (2 * Real.pi * t) ≠ 0 :=
        hb_ne
      field_simp [hω, hb_ne']; ring

/-- Phase derivative $\partial_\phi \gamma(\phi, t) = 2\pi \frac{1 + \omega^2}{b(t)}
(-\sin 2\pi(\phi + (\Omega/\omega)t),\, \cos 2\pi(\phi + (\Omega/\omega)t))^{\mathsf{T}}$. -/
theorem hasDerivAt_quasiEx1Gamma_phi (ω Ω φ t : ℝ) :
    HasDerivAt (fun ψ ↦ quasiEx1Gamma ω Ω ψ t)
      ((2 * Real.pi * ((1 + ω ^ 2) / quasiEx1Denom ω t)) •
        ((-Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))) • qpE2₀ +
          Real.cos (2 * Real.pi * (φ + (Ω / ω) * t)) • qpE2₁)) φ := by
  have hc := hasDerivAt_cos_affine (2 * Real.pi * ((Ω / ω) * t)) (2 * Real.pi) φ
  have hs := hasDerivAt_sin_affine (2 * Real.pi * ((Ω / ω) * t)) (2 * Real.pi) φ
  rw [show (fun ψ ↦ quasiEx1Gamma ω Ω ψ t) = fun ψ ↦
      ((1 + ω ^ 2) / quasiEx1Denom ω t *
        Real.cos (2 * Real.pi * ((Ω / ω) * t) + 2 * Real.pi * ψ)) • qpE2₀ +
      ((1 + ω ^ 2) / quasiEx1Denom ω t *
        Real.sin (2 * Real.pi * ((Ω / ω) * t) + 2 * Real.pi * ψ)) • qpE2₁ from funext fun ψ ↦ by
    simp only [quasiEx1Gamma_def, show 2 * Real.pi * (ψ + (Ω / ω) * t) =
      2 * Real.pi * ((Ω / ω) * t) + 2 * Real.pi * ψ by ring]]
  refine (((hc.const_mul _).smul_const qpE2₀).add
    ((hs.const_mul _).smul_const qpE2₁)).congr_deriv ?_
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, qpE2₀, qpE2₁, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, show 2 * Real.pi * ((Ω / ω) * t) + 2 * Real.pi * φ =
        2 * Real.pi * (φ + (Ω / ω) * t) by ring] <;> ring

/-- Spatial Jacobian matrix $\mathrm{D}_x f(t, \gamma(\phi, t))$ along `quasiEx1Gamma`. -/
noncomputable def quasiEx1Jacobian (ω Ω φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := (1 + ω ^ 2) / quasiEx1Denom ω t
  let g := Real.cos (2 * Real.pi * t) - 1
  let ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
  let st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
  Matrix.of
    ![![1 + r * g * (1 + ct ^ 2), -Ω + r * g * ct * st],
      ![Ω + r * g * st * ct, 1 + r * g * (1 + st ^ 2)]]

/-- Explicit definition of `quasiEx1Jacobian`. -/
theorem quasiEx1Jacobian_def (ω Ω φ t : ℝ) :
    quasiEx1Jacobian ω Ω φ t =
      let r := (1 + ω ^ 2) / quasiEx1Denom ω t
      let g := Real.cos (2 * Real.pi * t) - 1
      let ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
      let st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
      Matrix.of
        ![![1 + r * g * (1 + ct ^ 2), -Ω + r * g * ct * st],
          ![Ω + r * g * st * ct, 1 + r * g * (1 + st ^ 2)]] := by rfl

/-- `quasiEx1Jacobian` is the exact spatial Fréchet derivative of `quasiEx1Drift Ω t` at
`quasiEx1Gamma ω Ω φ t`. -/
theorem hasFDerivAt_quasiEx1Drift_gamma {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    HasFDerivAt (quasiEx1Drift Ω t)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (quasiEx1Jacobian ω Ω φ t))
      (quasiEx1Gamma ω Ω φ t) := by
  set x₀ := quasiEx1Gamma ω Ω φ t
  set r := (1 + ω ^ 2) / quasiEx1Denom ω t
  set g := Real.cos (2 * Real.pi * t) - 1
  have hr_pos : 0 < r := div_pos (by positivity) (quasiEx1Denom_pos hω t)
  have hsq_eq : qpP2₀ x₀ ^ 2 + qpP2₁ x₀ ^ 2 = r ^ 2 := norm_sq_quasiEx1Gamma ω Ω φ t
  have hsq_ne : qpP2₀ x₀ ^ 2 + qpP2₁ x₀ ^ 2 ≠ 0 := by rw [hsq_eq]; exact pow_ne_zero 2 hr_pos.ne'
  have hsqrt_eq : Real.sqrt (qpP2₀ x₀ ^ 2 + qpP2₁ x₀ ^ 2) = r := by
    rw [hsq_eq, Real.sqrt_sq hr_pos.le]
  have hq : HasFDerivAt (fun x ↦ qpP2₀ x ^ 2 + qpP2₁ x ^ 2)
      ((2 * qpP2₀ x₀) • qpP2₀ + (2 * qpP2₁ x₀) • qpP2₁) x₀ := by
    have h0 : HasFDerivAt (fun x ↦ qpP2₀ x * qpP2₀ x)
        (qpP2₀ x₀ • qpP2₀ + qpP2₀ x₀ • qpP2₀) x₀ :=
      qpP2₀.hasFDerivAt.mul qpP2₀.hasFDerivAt
    have h1 : HasFDerivAt (fun x ↦ qpP2₁ x * qpP2₁ x)
        (qpP2₁ x₀ • qpP2₁ + qpP2₁ x₀ • qpP2₁) x₀ :=
      qpP2₁.hasFDerivAt.mul qpP2₁.hasFDerivAt
    refine (h0.add h1).congr_of_eventuallyEq (.of_forall fun x ↦ by simp [sq]) |>.congr_fderiv ?_
    ext h; simp; ring
  have hrad : HasFDerivAt (fun x ↦ Real.sqrt (qpP2₀ x ^ 2 + qpP2₁ x ^ 2))
      ((1 / (2 * r)) • ((2 * qpP2₀ x₀) • qpP2₀ + (2 * qpP2₁ x₀) • qpP2₁)) x₀ := by
    simpa [hsqrt_eq] using hq.sqrt hsq_ne
  have hg_fd : HasFDerivAt (fun x ↦ 1 + Real.sqrt (qpP2₀ x ^ 2 + qpP2₁ x ^ 2) * g)
      (g • ((1 / (2 * r)) • ((2 * qpP2₀ x₀) • qpP2₀ + (2 * qpP2₁ x₀) • qpP2₁))) x₀ := by
    have hm : HasFDerivAt (fun x ↦ Real.sqrt (qpP2₀ x ^ 2 + qpP2₁ x ^ 2) * g)
        (g • ((1 / (2 * r)) • ((2 * qpP2₀ x₀) • qpP2₀ + (2 * qpP2₁ x₀) • qpP2₁))) x₀ := by
      simpa [mul_comm] using hrad.const_mul g
    exact (hasFDerivAt_const (1 : ℝ) x₀).add hm |>.congr_fderiv (zero_add _)
  have hdf : HasFDerivAt (quasiEx1Drift Ω t)
      (((-Ω) • qpP2₁ + (qpP2₀ x₀ •
          (g • ((1 / (2 * r)) • ((2 * qpP2₀ x₀) • qpP2₀ + (2 * qpP2₁ x₀) • qpP2₁))) +
        (1 + Real.sqrt (qpP2₀ x₀ ^ 2 + qpP2₁ x₀ ^ 2) * g) • qpP2₀)).smulRight qpE2₀ +
      (Ω • qpP2₀ + (qpP2₁ x₀ •
          (g • ((1 / (2 * r)) • ((2 * qpP2₀ x₀) • qpP2₀ + (2 * qpP2₁ x₀) • qpP2₁))) +
        (1 + Real.sqrt (qpP2₀ x₀ ^ 2 + qpP2₁ x₀ ^ 2) * g) • qpP2₁)).smulRight qpE2₁) x₀ := by
    rw [show quasiEx1Drift Ω t = fun x ↦
        (-Ω * qpP2₁ x + qpP2₀ x * (1 + Real.sqrt (qpP2₀ x ^ 2 + qpP2₁ x ^ 2) * g)) • qpE2₀ +
        (Ω * qpP2₀ x + qpP2₁ x * (1 + Real.sqrt (qpP2₀ x ^ 2 + qpP2₁ x ^ 2) * g)) • qpE2₁ from
      funext (quasiEx1Drift_def Ω t)]
    exact (((((-Ω : ℝ) • qpP2₁).hasFDerivAt).add (qpP2₀.hasFDerivAt.mul hg_fd)).smul_const
      qpE2₀).add
      ((((Ω • qpP2₀).hasFDerivAt).add (qpP2₁.hasFDerivAt.mul hg_fd)).smul_const qpE2₁)
  refine hdf.congr_fderiv ?_
  ext h i
  rw [hsqrt_eq]
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, quasiEx1Jacobian_def, x₀, quasiEx1Gamma_def,
      qpE2₀, qpE2₁, qpP2₀, qpP2₁, PiLp.proj_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, zero_add] <;>
    · generalize Real.cos (2 * Real.pi * (φ + (Ω / ω) * t)) = ct
      generalize Real.sin (2 * Real.pi * (φ + (Ω / ω) * t)) = st
      field_simp [hr_pos.ne']; ring

/-- Exact variational matrix `(1037)` of Section 3.2 Example 1:
$X(\phi, t) = \frac{\omega^2}{b(t)^2}
\begin{pmatrix}
e^{-2\pi t/\omega}\omega^2 c_{\phi,0} c_{\phi,t} + b(t) s_{\phi,0} s_{\phi,t} &
e^{-2\pi t/\omega}\omega^2 s_{\phi,0} c_{\phi,t} - b(t) c_{\phi,0} s_{\phi,t} \\
e^{-2\pi t/\omega}\omega^2 c_{\phi,0} s_{\phi,t} - b(t) s_{\phi,0} c_{\phi,t} &
e^{-2\pi t/\omega}\omega^2 s_{\phi,0} s_{\phi,t} + b(t) c_{\phi,0} c_{\phi,t}
\end{pmatrix}$. -/
noncomputable def quasiEx1FundMat (ω Ω φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := quasiEx1Denom ω t
  let c0 := Real.cos (2 * Real.pi * φ)
  let s0 := Real.sin (2 * Real.pi * φ)
  let ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
  let st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
  let ew := Real.exp (-2 * Real.pi * t / ω)
  (ω ^ 2 / b ^ 2) • Matrix.of
    ![![ew * ω ^ 2 * c0 * ct + b * s0 * st, ew * ω ^ 2 * s0 * ct - b * c0 * st],
      ![ew * ω ^ 2 * c0 * st - b * s0 * ct, ew * ω ^ 2 * s0 * st + b * c0 * ct]]

/-- Explicit definition of `quasiEx1FundMat`. -/
theorem quasiEx1FundMat_def (ω Ω φ t : ℝ) :
    quasiEx1FundMat ω Ω φ t =
      let b := quasiEx1Denom ω t
      let c0 := Real.cos (2 * Real.pi * φ)
      let s0 := Real.sin (2 * Real.pi * φ)
      let ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
      let st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
      let ew := Real.exp (-2 * Real.pi * t / ω)
      (ω ^ 2 / b ^ 2) • Matrix.of
        ![![ew * ω ^ 2 * c0 * ct + b * s0 * st, ew * ω ^ 2 * s0 * ct - b * c0 * st],
          ![ew * ω ^ 2 * c0 * st - b * s0 * ct, ew * ω ^ 2 * s0 * st + b * c0 * ct]] := by rfl

/-- Exact inverse variational matrix $X^{-1}(\phi, t)$ for Section 3.2 Example 1. -/
noncomputable def quasiEx1FundMatInv (ω Ω φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := quasiEx1Denom ω t
  let c0 := Real.cos (2 * Real.pi * φ)
  let s0 := Real.sin (2 * Real.pi * φ)
  let ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
  let st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
  let ep := Real.exp (2 * Real.pi * t / ω)
  (b / ω ^ 4) • Matrix.of
    ![![ep * b * c0 * ct + ω ^ 2 * s0 * st, ep * b * c0 * st - ω ^ 2 * s0 * ct],
      ![ep * b * s0 * ct - ω ^ 2 * c0 * st, ep * b * s0 * st + ω ^ 2 * c0 * ct]]

/-- Explicit definition of `quasiEx1FundMatInv`. -/
theorem quasiEx1FundMatInv_def (ω Ω φ t : ℝ) :
    quasiEx1FundMatInv ω Ω φ t =
      let b := quasiEx1Denom ω t
      let c0 := Real.cos (2 * Real.pi * φ)
      let s0 := Real.sin (2 * Real.pi * φ)
      let ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
      let st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
      let ep := Real.exp (2 * Real.pi * t / ω)
      (b / ω ^ 4) • Matrix.of
        ![![ep * b * c0 * ct + ω ^ 2 * s0 * st, ep * b * c0 * st - ω ^ 2 * s0 * ct],
          ![ep * b * s0 * ct - ω ^ 2 * c0 * st, ep * b * s0 * st + ω ^ 2 * c0 * ct]] := by rfl

/-- Initial condition $X(\phi, 0) = I_2$ for $\omega \neq 0$. -/
theorem quasiEx1FundMat_zero {ω : ℝ} (hω : ω ≠ 0) (Ω φ : ℝ) :
    quasiEx1FundMat ω Ω φ 0 = 1 := by
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
  have hmat : Matrix.of
      ![![1 * ω ^ 2 * Real.cos (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ) +
          ω ^ 2 * Real.sin (2 * Real.pi * φ) * Real.sin (2 * Real.pi * φ),
          1 * ω ^ 2 * Real.sin (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ) -
          ω ^ 2 * Real.cos (2 * Real.pi * φ) * Real.sin (2 * Real.pi * φ)],
        ![1 * ω ^ 2 * Real.cos (2 * Real.pi * φ) * Real.sin (2 * Real.pi * φ) -
          ω ^ 2 * Real.sin (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ),
          1 * ω ^ 2 * Real.sin (2 * Real.pi * φ) * Real.sin (2 * Real.pi * φ) +
          ω ^ 2 * Real.cos (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ)]] =
      (ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
    · linear_combination ω ^ 2 * hcs
    · ring
    · ring
    · linear_combination ω ^ 2 * hcs
  rw [quasiEx1FundMat_def]
  simp only [quasiEx1Denom_zero, mul_zero, add_zero, zero_div, Real.exp_zero, hmat, smul_smul]
  have hsc : ω ^ 2 / (ω ^ 2) ^ 2 * ω ^ 2 = 1 := by field_simp [hω]
  rw [hsc, one_smul]

/-- Right-inverse identity $X(\phi, t) X^{-1}(\phi, t) = I_2$ for $\omega \neq 0$. -/
theorem quasiEx1FundMat_mul_inv {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    quasiEx1FundMat ω Ω φ t * quasiEx1FundMatInv ω Ω φ t = 1 := by
  have hb : quasiEx1Denom ω t ≠ 0 := (quasiEx1Denom_pos hω t).ne'
  have hexp : Real.exp (-2 * Real.pi * t / ω) * Real.exp (2 * Real.pi * t / ω) = 1 := by
    rw [← Real.exp_add, show -2 * Real.pi * t / ω + 2 * Real.pi * t / ω = 0 by ring, Real.exp_zero]
  have hcs0 := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
  have hcst := Real.cos_sq_add_sin_sq (2 * Real.pi * (φ + (Ω / ω) * t))
  rw [quasiEx1FundMat_def, quasiEx1FundMatInv_def]; dsimp only
  set b := quasiEx1Denom ω t; set c0 := Real.cos (2 * Real.pi * φ)
  set s0 := Real.sin (2 * Real.pi * φ); set ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
  set st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
  set ew := Real.exp (-2 * Real.pi * t / ω); set ep := Real.exp (2 * Real.pi * t / ω)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hAB : Matrix.of
      ![![ew * ω ^ 2 * c0 * ct + b * s0 * st, ew * ω ^ 2 * s0 * ct - b * c0 * st],
        ![ew * ω ^ 2 * c0 * st - b * s0 * ct, ew * ω ^ 2 * s0 * st + b * c0 * ct]] *
      Matrix.of
      ![![ep * b * c0 * ct + ω ^ 2 * s0 * st, ep * b * c0 * st - ω ^ 2 * s0 * ct],
        ![ep * b * s0 * ct - ω ^ 2 * c0 * st, ep * b * s0 * st + ω ^ 2 * c0 * ct]] =
      (ω ^ 2 * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Fin.sum_univ_two,
        smul_eq_mul, mul_one, mul_zero]
    · linear_combination (ω ^ 2 * b * ct ^ 2 * (c0 ^ 2 + s0 ^ 2)) * hexp +
        (ω ^ 2 * b * (ct ^ 2 + st ^ 2)) * hcs0 + (ω ^ 2 * b) * hcst
    · linear_combination (ω ^ 2 * b * ct * st * (c0 ^ 2 + s0 ^ 2)) * hexp
    · linear_combination (ω ^ 2 * b * ct * st * (c0 ^ 2 + s0 ^ 2)) * hexp
    · linear_combination (ω ^ 2 * b * st ^ 2 * (c0 ^ 2 + s0 ^ 2)) * hexp +
        (ω ^ 2 * b * (ct ^ 2 + st ^ 2)) * hcs0 + (ω ^ 2 * b) * hcst
  have hsc : ω ^ 2 / b ^ 2 * (b / ω ^ 4) * (ω ^ 2 * b) = 1 := by field_simp [hω, hb]
  rw [hAB, smul_smul, hsc, one_smul]

/-- Left-inverse identity $X^{-1}(\phi, t) X(\phi, t) = I_2$ for $\omega \neq 0$. -/
theorem quasiEx1FundMatInv_mul {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    quasiEx1FundMatInv ω Ω φ t * quasiEx1FundMat ω Ω φ t = 1 := by
  have hb : quasiEx1Denom ω t ≠ 0 := (quasiEx1Denom_pos hω t).ne'
  have hexp : Real.exp (2 * Real.pi * t / ω) * Real.exp (-2 * Real.pi * t / ω) = 1 := by
    rw [← Real.exp_add, show 2 * Real.pi * t / ω + -2 * Real.pi * t / ω = 0 by ring, Real.exp_zero]
  have hcs0 := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
  have hcst := Real.cos_sq_add_sin_sq (2 * Real.pi * (φ + (Ω / ω) * t))
  rw [quasiEx1FundMatInv_def, quasiEx1FundMat_def]; dsimp only
  set b := quasiEx1Denom ω t; set c0 := Real.cos (2 * Real.pi * φ)
  set s0 := Real.sin (2 * Real.pi * φ); set ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
  set st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
  set ep := Real.exp (2 * Real.pi * t / ω); set ew := Real.exp (-2 * Real.pi * t / ω)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hBA : Matrix.of
      ![![ep * b * c0 * ct + ω ^ 2 * s0 * st, ep * b * c0 * st - ω ^ 2 * s0 * ct],
        ![ep * b * s0 * ct - ω ^ 2 * c0 * st, ep * b * s0 * st + ω ^ 2 * c0 * ct]] *
      Matrix.of
      ![![ew * ω ^ 2 * c0 * ct + b * s0 * st, ew * ω ^ 2 * s0 * ct - b * c0 * st],
        ![ew * ω ^ 2 * c0 * st - b * s0 * ct, ew * ω ^ 2 * s0 * st + b * c0 * ct]] =
      (ω ^ 2 * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Fin.sum_univ_two,
        smul_eq_mul, mul_one, mul_zero]
    · linear_combination (ω ^ 2 * b * c0 ^ 2 * (ct ^ 2 + st ^ 2)) * hexp +
        (ω ^ 2 * b * (c0 ^ 2 + s0 ^ 2)) * hcst + (ω ^ 2 * b) * hcs0
    · linear_combination (ω ^ 2 * b * c0 * s0 * (ct ^ 2 + st ^ 2)) * hexp
    · linear_combination (ω ^ 2 * b * c0 * s0 * (ct ^ 2 + st ^ 2)) * hexp
    · linear_combination (ω ^ 2 * b * s0 ^ 2 * (ct ^ 2 + st ^ 2)) * hexp +
        (ω ^ 2 * b * (c0 ^ 2 + s0 ^ 2)) * hcst + (ω ^ 2 * b) * hcs0
  have hsc : b / ω ^ 4 * (ω ^ 2 / b ^ 2) * (ω ^ 2 * b) = 1 := by field_simp [hω, hb]
  rw [hBA, smul_smul, hsc, one_smul]

/-- Nonsingular inverse identification $(X(\phi, t))^{-1} = X^{-1}(\phi, t)$ for $\omega \neq 0$. -/
theorem quasiEx1FundMat_inv_eq {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    (quasiEx1FundMat ω Ω φ t)⁻¹ = quasiEx1FundMatInv ω Ω φ t :=
  Matrix.inv_eq_right_inv (quasiEx1FundMat_mul_inv hω Ω φ t)

/-- Variational differential equation $\partial_t X(\phi, t) = (2\pi / \omega)\,
\mathrm{D}_x f(t, \gamma(\phi, t)) X(\phi, t)$ for `quasiEx1FundMat` (`(1037)`). -/
theorem hasDerivAt_quasiEx1FundMat {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    HasDerivAt (quasiEx1FundMat ω Ω φ)
      ((2 * Real.pi / ω) • (quasiEx1Jacobian ω Ω φ t * quasiEx1FundMat ω Ω φ t)) t := by
  have hb_ne : quasiEx1Denom ω t ≠ 0 := (quasiEx1Denom_pos hω t).ne'
  have hcst := Real.cos_sq_add_sin_sq (2 * Real.pi * (φ + (Ω / ω) * t))
  set c0 := Real.cos (2 * Real.pi * φ) with hc0_def
  set s0 := Real.sin (2 * Real.pi * φ) with hs0_def
  have hb_d := hasDerivAt_quasiEx1Denom ω t
  have hα_d : HasDerivAt (fun s ↦ ω ^ 4 * Real.exp (0 + (-2 * Real.pi / ω) * s) /
      quasiEx1Denom ω s ^ 2)
      ((ω ^ 4 * ((-2 * Real.pi / ω) * Real.exp (0 + (-2 * Real.pi / ω) * t)) *
        quasiEx1Denom ω t ^ 2 -
        ω ^ 4 * Real.exp (0 + (-2 * Real.pi / ω) * t) *
          (2 * quasiEx1Denom ω t *
            (2 * Real.pi * (Real.sin (2 * Real.pi * t) - ω * Real.cos (2 * Real.pi * t))))) /
        (quasiEx1Denom ω t ^ 2) ^ 2) t := by
    have he := (hasDerivAt_exp_affine 0 (-2 * Real.pi / ω) t).const_mul (ω ^ 4)
    have hb2 : HasDerivAt (fun s ↦ quasiEx1Denom ω s ^ 2)
        (2 * quasiEx1Denom ω t *
          (2 * Real.pi * (Real.sin (2 * Real.pi * t) - ω * Real.cos (2 * Real.pi * t)))) t := by
      refine ((hb_d.mul hb_d).congr_of_eventuallyEq
        (.of_forall fun s ↦ by simp [sq])).congr_deriv ?_
      ring
    exact (he.div hb2 (pow_ne_zero 2 hb_ne)).congr_deriv (by ring)
  have hβ_d : HasDerivAt (fun s ↦ ω ^ 2 / quasiEx1Denom ω s)
      (-ω ^ 2 * (2 * Real.pi * (Real.sin (2 * Real.pi * t) - ω * Real.cos (2 * Real.pi * t))) /
        quasiEx1Denom ω t ^ 2) t := by
    refine ((hb_d.inv hb_ne).const_mul (ω ^ 2)).congr_deriv ?_
    field_simp [hb_ne]
  have hct_d := hasDerivAt_cos_affine (2 * Real.pi * φ) (2 * Real.pi * (Ω / ω)) t
  have hst_d := hasDerivAt_sin_affine (2 * Real.pi * φ) (2 * Real.pi * (Ω / ω)) t
  let X_alt (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of
    ![![(ω ^ 4 * Real.exp (0 + (-2 * Real.pi / ω) * s) / quasiEx1Denom ω s ^ 2) *
          (c0 * Real.cos (2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s)) +
        (ω ^ 2 / quasiEx1Denom ω s) *
          (s0 * Real.sin (2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s)),
        (ω ^ 4 * Real.exp (0 + (-2 * Real.pi / ω) * s) / quasiEx1Denom ω s ^ 2) *
          (s0 * Real.cos (2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s)) -
        (ω ^ 2 / quasiEx1Denom ω s) *
          (c0 * Real.sin (2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s))],
      ![(ω ^ 4 * Real.exp (0 + (-2 * Real.pi / ω) * s) / quasiEx1Denom ω s ^ 2) *
          (c0 * Real.sin (2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s)) -
        (ω ^ 2 / quasiEx1Denom ω s) *
          (s0 * Real.cos (2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s)),
        (ω ^ 4 * Real.exp (0 + (-2 * Real.pi / ω) * s) / quasiEx1Denom ω s ^ 2) *
          (s0 * Real.sin (2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s)) +
        (ω ^ 2 / quasiEx1Denom ω s) *
          (c0 * Real.cos (2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s))]]
  have hX_eq : ∀ s, quasiEx1FundMat ω Ω φ s = X_alt s := fun s ↦ by
    have hs_hb : quasiEx1Denom ω s ≠ 0 := (quasiEx1Denom_pos hω s).ne'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, quasiEx1FundMat_def, X_alt, c0, s0,
        Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        zero_add, show (-2 * Real.pi / ω) * s = -2 * Real.pi * s / ω by ring,
        show 2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * s =
          2 * Real.pi * (φ + (Ω / ω) * s) by ring] <;>
      · field_simp [hs_hb]
  set ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t)) with hct_def
  set st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t)) with hst_def
  have hct2 : ct ^ 2 = 1 - st ^ 2 := by linear_combination hcst
  have hct3 : ct ^ 3 = ct - ct * st ^ 2 := by linear_combination ct * hcst
  refine (hasDerivAt_matrix_of_entries_qp (M := X_alt)
    (M' := fun u ↦ (2 * Real.pi / ω) • (quasiEx1Jacobian ω Ω φ u * quasiEx1FundMat ω Ω φ u))
    ?_ ?_ ?_ ?_).congr_of_eventuallyEq (.of_forall hX_eq)
  · refine ((hα_d.mul (hct_d.const_mul c0)).add (hβ_d.mul (hst_d.const_mul s0))).congr_deriv ?_
    simp only [quasiEx1Jacobian_def, quasiEx1FundMat_def, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      zero_add, show (-2 * Real.pi / ω) * t = -2 * Real.pi * t / ω by ring,
      show 2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * t =
        2 * Real.pi * (φ + (Ω / ω) * t) by ring, ← hc0_def, ← hs0_def, ← hct_def, ← hst_def]
    generalize Real.exp (-2 * Real.pi * t / ω) = ew
    field_simp [hω, hb_ne]
    rw [quasiEx1Denom_def]; ring_nf; simp only [hct3]; ring
  · refine ((hα_d.mul (hct_d.const_mul s0)).sub (hβ_d.mul (hst_d.const_mul c0))).congr_deriv ?_
    simp only [quasiEx1Jacobian_def, quasiEx1FundMat_def, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      zero_add, show (-2 * Real.pi / ω) * t = -2 * Real.pi * t / ω by ring,
      show 2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * t =
        2 * Real.pi * (φ + (Ω / ω) * t) by ring, ← hc0_def, ← hs0_def, ← hct_def, ← hst_def]
    generalize Real.exp (-2 * Real.pi * t / ω) = ew
    field_simp [hω, hb_ne]
    rw [quasiEx1Denom_def]; ring_nf; simp only [hct3]; ring
  · refine ((hα_d.mul (hst_d.const_mul c0)).sub (hβ_d.mul (hct_d.const_mul s0))).congr_deriv ?_
    simp only [quasiEx1Jacobian_def, quasiEx1FundMat_def, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      zero_add, show (-2 * Real.pi / ω) * t = -2 * Real.pi * t / ω by ring,
      show 2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * t =
        2 * Real.pi * (φ + (Ω / ω) * t) by ring, ← hc0_def, ← hs0_def, ← hct_def, ← hst_def]
    generalize Real.exp (-2 * Real.pi * t / ω) = ew
    field_simp [hω, hb_ne]
    rw [quasiEx1Denom_def]; ring_nf; simp only [hct2]; ring
  · refine ((hα_d.mul (hst_d.const_mul s0)).add (hβ_d.mul (hct_d.const_mul c0))).congr_deriv ?_
    simp only [quasiEx1Jacobian_def, quasiEx1FundMat_def, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul,
      zero_add, show (-2 * Real.pi / ω) * t = -2 * Real.pi * t / ω by ring,
      show 2 * Real.pi * φ + 2 * Real.pi * (Ω / ω) * t =
        2 * Real.pi * (φ + (Ω / ω) * t) by ring, ← hc0_def, ← hs0_def, ← hct_def, ← hst_def]
    generalize Real.exp (-2 * Real.pi * t / ω) = ew
    field_simp [hω, hb_ne]
    rw [quasiEx1Denom_def]; ring_nf; simp only [hct2]; ring

/-- Phase tangent propagation (line 1039):
$\partial_\phi \gamma(\phi, t) = X(\phi, t)\, \partial_\phi \gamma(\phi, 0)$ for $\omega \neq 0$. -/
theorem quasiEx1_deriv_phi_eq_fundMat_mul {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    deriv (fun ψ ↦ quasiEx1Gamma ω Ω ψ t) φ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (quasiEx1FundMat ω Ω φ t)
        (deriv (fun ψ ↦ quasiEx1Gamma ω Ω ψ 0) φ) := by
  have hb : quasiEx1Denom ω t ≠ 0 := (quasiEx1Denom_pos hω t).ne'
  have hcs0 := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
  have hsc : ω ^ 2 / quasiEx1Denom ω t ^ 2 * (2 * Real.pi * ((1 + ω ^ 2) / ω ^ 2)) *
      quasiEx1Denom ω t = 2 * Real.pi * ((1 + ω ^ 2) / quasiEx1Denom ω t) := by
    field_simp [hω, hb]
  rw [(hasDerivAt_quasiEx1Gamma_phi ω Ω φ t).deriv, (hasDerivAt_quasiEx1Gamma_phi ω Ω φ 0).deriv]
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, quasiEx1FundMat_def, quasiEx1Denom_zero,
      mul_zero, add_zero, zero_add, qpE2₀, qpE2₁, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
  · linear_combination Real.sin (2 * Real.pi * (φ + (Ω / ω) * t)) * hsc +
      (ω ^ 2 / quasiEx1Denom ω t ^ 2 * (2 * Real.pi * ((1 + ω ^ 2) / ω ^ 2)) *
        quasiEx1Denom ω t * Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))) * hcs0
  · linear_combination -Real.cos (2 * Real.pi * (φ + (Ω / ω) * t)) * hsc -
      (ω ^ 2 / quasiEx1Denom ω t ^ 2 * (2 * Real.pi * ((1 + ω ^ 2) / ω ^ 2)) *
        quasiEx1Denom ω t * Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))) * hcs0

/-- Non-autonomous failure of time-tangent propagation (line 1039): for every $\omega > 0$,
$\partial_t \gamma(\phi, 1) \neq X(\phi, 1)\, \partial_t \gamma(\phi, 0)$. -/
theorem quasiEx1_deriv_time_ne_fundMat_mul {ω : ℝ} (hω : 0 < ω) (Ω φ : ℝ) :
    deriv (quasiEx1Gamma ω Ω φ) 1 ≠
      Matrix.toEuclideanCLM (𝕜 := ℝ) (quasiEx1FundMat ω Ω φ 1)
        (deriv (quasiEx1Gamma ω Ω φ) 0) := by
  intro heq
  rw [(hasDerivAt_quasiEx1Gamma_time hω.ne' Ω φ 1).deriv,
    (hasDerivAt_quasiEx1Gamma_time hω.ne' Ω φ 0).deriv] at heq
  have hcs0 := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
  have hcst := Real.cos_sq_add_sin_sq (2 * Real.pi * (φ + Ω / ω))
  set c0 := Real.cos (2 * Real.pi * φ)
  set s0 := Real.sin (2 * Real.pi * φ)
  set c1 := Real.cos (2 * Real.pi * (φ + Ω / ω))
  set s1 := Real.sin (2 * Real.pi * (φ + Ω / ω))
  set ew := Real.exp (-2 * Real.pi / ω)
  have hd0 : quasiEx1Drift Ω 0 (quasiEx1Gamma ω Ω φ 0) =
      (((1 + ω ^ 2) / ω ^ 2) * (-Ω * s0 + c0)) • qpE2₀ +
        (((1 + ω ^ 2) / ω ^ 2) * (Ω * c0 + s0)) • qpE2₁ := by
    rw [quasiEx1Drift_def]
    ext i; fin_cases i <;>
      (simp [quasiEx1Gamma_def, qpE2₀, qpE2₁, qpP2₀, qpP2₁, c0, s0]; ring)
  have hd1 : quasiEx1Drift Ω 1 (quasiEx1Gamma ω Ω φ 1) =
      (((1 + ω ^ 2) / ω ^ 2) * (-Ω * s1 + c1)) • qpE2₀ +
        (((1 + ω ^ 2) / ω ^ 2) * (Ω * c1 + s1)) • qpE2₁ := by
    rw [quasiEx1Drift_def]
    ext i; fin_cases i <;>
      (simp [quasiEx1Gamma_def, qpE2₀, qpE2₁, qpP2₀, qpP2₁, Real.cos_two_pi, c1, s1]; ring)
  rw [hd0, hd1] at heq
  have hX1 : quasiEx1FundMat ω Ω φ 1 = (1 / ω ^ 2) • Matrix.of
      ![![ew * ω ^ 2 * c0 * c1 + ω ^ 2 * s0 * s1, ew * ω ^ 2 * s0 * c1 - ω ^ 2 * c0 * s1],
        ![ew * ω ^ 2 * c0 * s1 - ω ^ 2 * s0 * c1, ew * ω ^ 2 * s0 * s1 + ω ^ 2 * c0 * c1]] := by
    rw [quasiEx1FundMat_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [quasiEx1Denom_one, mul_one, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
        c0, s0, c1, s1, ew] <;>
      · field_simp [hω.ne']
  rw [hX1] at heq
  have h0_raw := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
  have h1_raw := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
  simp only [qpE2₀, qpE2₁, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add] at h0_raw h1_raw
  have hsc_w2 : (1 / ω ^ 2) * ω ^ 2 = 1 := by field_simp [hω.ne']
  set fac := (2 * Real.pi / ω) * ((1 + ω ^ 2) / ω ^ 2)
  have hfac_ne : fac * (1 - ew) ≠ 0 := by
    have hexp : ew < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hω)
    exact mul_ne_zero (by positivity) (by linarith)
  have hc1_zero : c1 = 0 := by
    have hmul : (fac * (1 - ew)) * c1 = 0 := by
      linear_combination h0_raw + (fac * (ew * c1 - Ω * s1)) * hsc_w2 +
        ((1 / ω ^ 2) * ω ^ 2 * fac * (ew * c1 - Ω * s1)) * hcs0
    exact (mul_eq_zero.mp hmul).resolve_left hfac_ne
  have hs1_zero : s1 = 0 := by
    have hmul : (fac * (1 - ew)) * s1 = 0 := by
      linear_combination h1_raw + (fac * (ew * s1 + Ω * c1)) * hsc_w2 +
        ((1 / ω ^ 2) * ω ^ 2 * fac * (ew * s1 + Ω * c1)) * hcs0
    exact (mul_eq_zero.mp hmul).resolve_left hfac_ne
  rw [hc1_zero, hs1_zero] at hcst
  norm_num at hcst

/-- Normalized phase covector `(1041)` of Section 3.2 Example 1:
$w_\phi(\phi) = \frac{\omega^2}{2\pi(1 + \omega^2)}
(-\sin 2\pi\phi,\, \cos 2\pi\phi)^{\mathsf{T}}$. -/
noncomputable def quasiEx1Covector (ω φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (ω ^ 2 / (2 * Real.pi * (1 + ω ^ 2))) •
    ((-Real.sin (2 * Real.pi * φ)) • qpE2₀ + Real.cos (2 * Real.pi * φ) • qpE2₁)

/-- Explicit definition of `quasiEx1Covector`. -/
theorem quasiEx1Covector_def (ω φ : ℝ) :
    quasiEx1Covector ω φ =
      (ω ^ 2 / (2 * Real.pi * (1 + ω ^ 2))) •
        ((-Real.sin (2 * Real.pi * φ)) • qpE2₀ + Real.cos (2 * Real.pi * φ) • qpE2₁) := by rfl

/-- Adjoint shift identity (line 1039–1040):
$(X^{-1}(\phi, 1))^{\mathsf{T}} w_\phi(\phi) = w_\phi(\phi + \Omega/\omega)$ for $\omega \neq 0$. -/
theorem quasiEx1Covector_shift_eq {ω : ℝ} (hω : ω ≠ 0) (Ω φ : ℝ) :
    (quasiEx1FundMatInv ω Ω φ 1)ᵀ *ᵥ (quasiEx1Covector ω φ).ofLp =
      (quasiEx1Covector ω (φ + Ω / ω)).ofLp := by
  have hcs0 := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
  have hsc_cov : (ω ^ 2 / ω ^ 4) * ω ^ 2 = 1 := by field_simp [hω]
  set k := ω ^ 2 / (2 * Real.pi * (1 + ω ^ 2))
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, quasiEx1FundMatInv_def, quasiEx1Denom_one,
      quasiEx1Covector_def, mul_one, qpE2₀, qpE2₁, WithLp.ofLp_add, WithLp.ofLp_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, zero_add]
  · linear_combination (-k * Real.sin (2 * Real.pi * (φ + Ω / ω))) * hsc_cov -
      ((ω ^ 2 / ω ^ 4) * ω ^ 2 * k * Real.sin (2 * Real.pi * (φ + Ω / ω))) * hcs0
  · linear_combination (k * Real.cos (2 * Real.pi * (φ + Ω / ω))) * hsc_cov +
      ((ω ^ 2 / ω ^ 4) * ω ^ 2 * k * Real.cos (2 * Real.pi * (φ + Ω / ω))) * hcs0

/-- Normalization identity (line 1040):
$\langle w_\phi(\phi), \partial_\phi \gamma(\phi, 0) \rangle = 1$ for $\omega \neq 0$. -/
theorem quasiEx1Covector_inner_deriv_phi {ω : ℝ} (hω : ω ≠ 0) (Ω φ : ℝ) :
    ⟪quasiEx1Covector ω φ, deriv (fun ψ ↦ quasiEx1Gamma ω Ω ψ 0) φ⟫ = 1 := by
  rw [(hasDerivAt_quasiEx1Gamma_phi ω Ω φ 0).deriv]
  have hcs0 := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have h1w : 1 + ω ^ 2 ≠ 0 := by positivity
  simp only [quasiEx1Covector_def, quasiEx1Denom_zero, mul_zero, add_zero, PiLp.inner_apply,
    Fin.sum_univ_two, qpE2₀, qpE2₁, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_add]
  have hsc : ω ^ 2 / (2 * Real.pi * (1 + ω ^ 2)) * (2 * Real.pi * ((1 + ω ^ 2) / ω ^ 2)) = 1 := by
    field_simp [hω, hpi, h1w]
  linear_combination hsc + (ω ^ 2 / (2 * Real.pi * (1 + ω ^ 2)) *
    (2 * Real.pi * ((1 + ω ^ 2) / ω ^ 2))) * hcs0

/-- Radial projection family `(1045)` of Section 3.2 Example 1:
$Q(\phi, t) = X(\phi, t)\bigl(I_2 - \partial_\phi \gamma(\phi, 0) w_\phi^{\mathsf{T}}(\phi)\bigr)
X^{-1}(\phi, t)$. -/
noncomputable def quasiEx1Proj (ω Ω φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  quasiEx1FundMat ω Ω φ t *
    (1 - Matrix.vecMulVec (deriv (fun ψ ↦ quasiEx1Gamma ω Ω ψ 0) φ).ofLp
      (quasiEx1Covector ω φ).ofLp) *
    quasiEx1FundMatInv ω Ω φ t

/-- Explicit definition of `quasiEx1Proj`. -/
theorem quasiEx1Proj_def (ω Ω φ t : ℝ) :
    quasiEx1Proj ω Ω φ t =
      quasiEx1FundMat ω Ω φ t *
        (1 - Matrix.vecMulVec (deriv (fun ψ ↦ quasiEx1Gamma ω Ω ψ 0) φ).ofLp
          (quasiEx1Covector ω φ).ofLp) *
        quasiEx1FundMatInv ω Ω φ t := by rfl

/-- Closed-form radial projection identity `(1045–1047)`:
$Q(\phi, t) = \begin{pmatrix} c_{\phi, t}^2 & s_{\phi, t} c_{\phi, t} \\
s_{\phi, t} c_{\phi, t} & s_{\phi, t}^2 \end{pmatrix}$ for $\omega \neq 0$. -/
theorem quasiEx1Proj_eq_radial {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    quasiEx1Proj ω Ω φ t =
      let ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
      let st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
      Matrix.of ![![ct ^ 2, st * ct], ![st * ct, st ^ 2]] := by
  have hb : quasiEx1Denom ω t ≠ 0 := (quasiEx1Denom_pos hω t).ne'
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have h1w : 1 + ω ^ 2 ≠ 0 := by positivity
  have hcs0 := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
  have hexp : Real.exp (-2 * Real.pi * t / ω) * Real.exp (2 * Real.pi * t / ω) = 1 := by
    rw [← Real.exp_add, show -2 * Real.pi * t / ω + 2 * Real.pi * t / ω = 0 by ring, Real.exp_zero]
  have hsc_w : (2 * Real.pi * ((1 + ω ^ 2) / ω ^ 2)) * (ω ^ 2 / (2 * Real.pi * (1 + ω ^ 2))) =
      1 := by field_simp [hω, hpi, h1w]
  have hP0 : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      Matrix.vecMulVec (deriv (fun ψ ↦ quasiEx1Gamma ω Ω ψ 0) φ).ofLp
        (quasiEx1Covector ω φ).ofLp =
      Matrix.of ![![Real.cos (2 * Real.pi * φ) ^ 2,
          Real.sin (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ)],
        ![Real.sin (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ),
          Real.sin (2 * Real.pi * φ) ^ 2]] := by
    rw [(hasDerivAt_quasiEx1Gamma_phi ω Ω φ 0).deriv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, quasiEx1Covector_def, quasiEx1Denom_zero,
        mul_zero, add_zero, zero_add, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
        ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.vecMulVec_apply, qpE2₀, qpE2₁,
        WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination -Real.sin (2 * Real.pi * φ) ^ 2 * hsc_w - hcs0
    · linear_combination (Real.sin (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ)) * hsc_w
    · linear_combination (Real.sin (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ)) * hsc_w
    · linear_combination -Real.cos (2 * Real.pi * φ) ^ 2 * hsc_w - hcs0
  rw [quasiEx1Proj_def, hP0, quasiEx1FundMat_def, quasiEx1FundMatInv_def]; dsimp only
  set b := quasiEx1Denom ω t; set c0 := Real.cos (2 * Real.pi * φ)
  set s0 := Real.sin (2 * Real.pi * φ); set ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
  set st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
  set ew := Real.exp (-2 * Real.pi * t / ω); set ep := Real.exp (2 * Real.pi * t / ω)
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hAPB : Matrix.of
      ![![ew * ω ^ 2 * c0 * ct + b * s0 * st, ew * ω ^ 2 * s0 * ct - b * c0 * st],
        ![ew * ω ^ 2 * c0 * st - b * s0 * ct, ew * ω ^ 2 * s0 * st + b * c0 * ct]] *
      Matrix.of ![![c0 ^ 2, s0 * c0], ![s0 * c0, s0 ^ 2]] *
      Matrix.of
      ![![ep * b * c0 * ct + ω ^ 2 * s0 * st, ep * b * c0 * st - ω ^ 2 * s0 * ct],
        ![ep * b * s0 * ct - ω ^ 2 * c0 * st, ep * b * s0 * st + ω ^ 2 * c0 * ct]] =
      (ω ^ 2 * b) • Matrix.of ![![ct ^ 2, st * ct], ![st * ct, st ^ 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul]
    · linear_combination (ω ^ 2 * b * ct ^ 2 * (c0 ^ 2 + s0 ^ 2) ^ 2) * hexp +
        (ω ^ 2 * b * ct ^ 2 * (c0 ^ 2 + s0 ^ 2 + 1)) * hcs0
    · linear_combination (ω ^ 2 * b * st * ct * (c0 ^ 2 + s0 ^ 2) ^ 2) * hexp +
        (ω ^ 2 * b * st * ct * (c0 ^ 2 + s0 ^ 2 + 1)) * hcs0
    · linear_combination (ω ^ 2 * b * st * ct * (c0 ^ 2 + s0 ^ 2) ^ 2) * hexp +
        (ω ^ 2 * b * st * ct * (c0 ^ 2 + s0 ^ 2 + 1)) * hcs0
    · linear_combination (ω ^ 2 * b * st ^ 2 * (c0 ^ 2 + s0 ^ 2) ^ 2) * hexp +
        (ω ^ 2 * b * st ^ 2 * (c0 ^ 2 + s0 ^ 2 + 1)) * hcs0
  have hsc : b / ω ^ 4 * (ω ^ 2 / b ^ 2) * (ω ^ 2 * b) = 1 := by field_simp [hω, hb]
  rw [hAPB, smul_smul, hsc, one_smul]

/-- Idempotence $Q(\phi, t)^2 = Q(\phi, t)$ for $\omega \neq 0$. -/
theorem quasiEx1Proj_mul_self {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    quasiEx1Proj ω Ω φ t * quasiEx1Proj ω Ω φ t = quasiEx1Proj ω Ω φ t := by
  rw [quasiEx1Proj_eq_radial hω]
  have hcst := Real.cos_sq_add_sin_sq (2 * Real.pi * (φ + (Ω / ω) * t))
  set ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
  set st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two]
  · linear_combination ct ^ 2 * hcst
  · linear_combination (st * ct) * hcst
  · linear_combination (st * ct) * hcst
  · linear_combination st ^ 2 * hcst

/-- Symmetry $Q(\phi, t)^{\mathsf{T}} = Q(\phi, t)$ for $\omega \neq 0$. -/
theorem quasiEx1Proj_transpose {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    (quasiEx1Proj ω Ω φ t)ᵀ = quasiEx1Proj ω Ω φ t := by
  rw [quasiEx1Proj_eq_radial hω]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Quasiperiodic shift $Q(\phi, t + 1) = Q(\phi + \Omega/\omega, t)$ for $\omega \neq 0$. -/
theorem quasiEx1Proj_quasiperiodic {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    quasiEx1Proj ω Ω φ (t + 1) = quasiEx1Proj ω Ω (φ + Ω / ω) t := by
  rw [quasiEx1Proj_eq_radial hω, quasiEx1Proj_eq_radial hω]
  simp only [show φ + (Ω / ω) * (t + 1) = φ + Ω / ω + (Ω / ω) * t by ring]

/-- Scalar radial eigenvalue `(1052–1053)` of $C(\phi, 0)$ in Section 3.2 Example 1:
$c(\phi) = \frac{(1 + \omega^2)^4 (1 + \Omega^2 - \cos 4\pi\phi - \Omega \sin 4\pi\phi)}{
4 \omega^8 (1 + \Omega^2)}$. -/
noncomputable def quasiEx1InitEig (ω Ω φ : ℝ) : ℝ :=
  (1 + ω ^ 2) ^ 4 * (1 + Ω ^ 2 - Real.cos (4 * Real.pi * φ) - Ω * Real.sin (4 * Real.pi * φ)) /
    (4 * ω ^ 8 * (1 + Ω ^ 2))

/-- Explicit definition of `quasiEx1InitEig`. -/
theorem quasiEx1InitEig_def (ω Ω φ : ℝ) :
    quasiEx1InitEig ω Ω φ =
      (1 + ω ^ 2) ^ 4 *
        (1 + Ω ^ 2 - Real.cos (4 * Real.pi * φ) - Ω * Real.sin (4 * Real.pi * φ)) /
      (4 * ω ^ 8 * (1 + Ω ^ 2)) := by rfl

/-- Strict positivity of `quasiEx1InitEig` whenever $\omega \neq 0$ and $\Omega \neq 0$ (in
particular when $\rho = \Omega/\omega$ is irrational). -/
theorem quasiEx1InitEig_pos {ω Ω : ℝ} (hω : ω ≠ 0) (hΩ : Ω ≠ 0) (φ : ℝ) :
    0 < quasiEx1InitEig ω Ω φ := by
  rw [quasiEx1InitEig_def]
  have hcs := Real.sin_sq_add_cos_sq (4 * Real.pi * φ)
  have hnum : 2 * (1 + Ω ^ 2 - Real.cos (4 * Real.pi * φ) - Ω * Real.sin (4 * Real.pi * φ)) =
      (1 - Real.cos (4 * Real.pi * φ)) ^ 2 + (Ω - Real.sin (4 * Real.pi * φ)) ^ 2 + Ω ^ 2 := by
    linear_combination -hcs
  have hΩ2 : 0 < Ω ^ 2 := sq_pos_of_ne_zero hΩ
  have h1 : 0 < 1 + Ω ^ 2 - Real.cos (4 * Real.pi * φ) - Ω * Real.sin (4 * Real.pi * φ) := by
    nlinarith [sq_nonneg (1 - Real.cos (4 * Real.pi * φ)),
      sq_nonneg (Ω - Real.sin (4 * Real.pi * φ))]
  have hω8 : 0 < ω ^ 8 := Even.pow_pos (by decide) hω
  exact div_pos (mul_pos (by positivity) h1) (by positivity)

/-- Exact stationary initial covariance `(1052–1053)` (`\label{eq:quasiex1pred}`) of Section 3.2
Example 1: $C(\phi, 0) = c(\phi) Q(\phi, 0)$. -/
noncomputable def quasiEx1InitCov (ω Ω φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  quasiEx1InitEig ω Ω φ • quasiEx1Proj ω Ω φ 0

/-- Explicit definition of `quasiEx1InitCov`. -/
theorem quasiEx1InitCov_def (ω Ω φ : ℝ) :
    quasiEx1InitCov ω Ω φ = quasiEx1InitEig ω Ω φ • quasiEx1Proj ω Ω φ 0 := by rfl

/-- Exact continuous-time quasiperiodic covariance family
$C(\phi, t) = \frac{\omega^8}{b(t)^4} c(\phi + (\Omega/\omega)t)\, Q(\phi, t)$ extending
`quasiEx1InitCov`. -/
noncomputable def quasiEx1Cov (ω Ω φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (ω ^ 8 / quasiEx1Denom ω t ^ 4 * quasiEx1InitEig ω Ω (φ + (Ω / ω) * t)) •
    quasiEx1Proj ω Ω φ t

/-- Explicit definition of `quasiEx1Cov`. -/
theorem quasiEx1Cov_def (ω Ω φ t : ℝ) :
    quasiEx1Cov ω Ω φ t =
      (ω ^ 8 / quasiEx1Denom ω t ^ 4 * quasiEx1InitEig ω Ω (φ + (Ω / ω) * t)) •
        quasiEx1Proj ω Ω φ t := by rfl

/-- Initial value $C(\phi, 0) = \mathrm{quasiEx1InitCov}(\omega, \Omega, \phi)$
for $\omega \neq 0$. -/
theorem quasiEx1Cov_zero {ω : ℝ} (hω : ω ≠ 0) (Ω φ : ℝ) :
    quasiEx1Cov ω Ω φ 0 = quasiEx1InitCov ω Ω φ := by
  rw [quasiEx1Cov_def, quasiEx1InitCov_def, quasiEx1Denom_zero]
  simp only [mul_zero, add_zero]
  congr 1
  field_simp [hω]

/-- Quasiperiodic shift $C(\phi, t + 1) = C(\phi + \Omega/\omega, t)$ for $\omega \neq 0$. -/
theorem quasiEx1Cov_quasiperiodic {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    quasiEx1Cov ω Ω φ (t + 1) = quasiEx1Cov ω Ω (φ + Ω / ω) t := by
  rw [quasiEx1Cov_def, quasiEx1Cov_def, quasiEx1Denom_periodic ω t,
    quasiEx1Proj_quasiperiodic hω Ω φ t,
    show φ + (Ω / ω) * (t + 1) = φ + Ω / ω + (Ω / ω) * t by ring]

/-- Back-propagated diffusion $G(\phi, s) = X^{-1}(\phi, s) F(\gamma(\phi, s))$ for Section 3.2
Example 1. -/
noncomputable def quasiEx1NoiseG (ω Ω φ s : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  quasiEx1FundMatInv ω Ω φ s * quasiEx1Noise (quasiEx1Gamma ω Ω φ s)

/-- Explicit definition of `quasiEx1NoiseG`. -/
theorem quasiEx1NoiseG_def (ω Ω φ s : ℝ) :
    quasiEx1NoiseG ω Ω φ s =
      quasiEx1FundMatInv ω Ω φ s * quasiEx1Noise (quasiEx1Gamma ω Ω φ s) := by rfl

/-- Closed-form radial cancellation identity for $G(\phi, s)$: the denominator $b(s)^2$ cancels
identically, leaving
$G(\phi, s) = \frac{(1 + \omega^2)^2}{\omega^4} e^{2\pi s/\omega} \sin 2\pi(\phi + (\Omega/\omega)s)
\, (\cos 2\pi\phi, \sin 2\pi\phi)^{\mathsf{T}}$. -/
theorem quasiEx1NoiseG_eq {ω : ℝ} (hω : ω ≠ 0) (Ω φ s : ℝ) :
    quasiEx1NoiseG ω Ω φ s =
      ((1 + ω ^ 2) ^ 2 / ω ^ 4 * Real.exp (2 * Real.pi * s / ω) *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s))) •
        Matrix.of ![![Real.cos (2 * Real.pi * φ)], ![Real.sin (2 * Real.pi * φ)]] := by
  have hb : quasiEx1Denom ω s ≠ 0 := (quasiEx1Denom_pos hω s).ne'
  have hcss := Real.cos_sq_add_sin_sq (2 * Real.pi * (φ + (Ω / ω) * s))
  have hsc_G : (quasiEx1Denom ω s / ω ^ 4) * quasiEx1Denom ω s *
      ((1 + ω ^ 2) / quasiEx1Denom ω s) ^ 2 = (1 + ω ^ 2) ^ 2 / ω ^ 4 := by
    field_simp [hω, hb]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, quasiEx1NoiseG_def, quasiEx1FundMatInv_def,
      quasiEx1Noise_def, quasiEx1Gamma_def, qpE2₀, qpE2₁, qpP2₀, qpP2₁, PiLp.proj_apply,
      WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.sum_univ_two, mul_zero, add_zero, zero_add]
  · linear_combination (Real.exp (2 * Real.pi * s / ω) *
      Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) * Real.cos (2 * Real.pi * φ)) * hsc_G +
      ((quasiEx1Denom ω s / ω ^ 4) * quasiEx1Denom ω s *
        ((1 + ω ^ 2) / quasiEx1Denom ω s) ^ 2 * Real.exp (2 * Real.pi * s / ω) *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) * Real.cos (2 * Real.pi * φ)) * hcss
  · linear_combination (Real.exp (2 * Real.pi * s / ω) *
      Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) * Real.sin (2 * Real.pi * φ)) * hsc_G +
      ((quasiEx1Denom ω s / ω ^ 4) * quasiEx1Denom ω s *
        ((1 + ω ^ 2) / quasiEx1Denom ω s) ^ 2 * Real.exp (2 * Real.pi * s / ω) *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) * Real.sin (2 * Real.pi * φ)) * hcss

private theorem hasDerivAt_exp_quasiEx1InitEig {ω : ℝ} (hω : ω ≠ 0) (Ω φ s : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (4 * Real.pi * u / ω) * quasiEx1InitEig ω Ω (φ + (Ω / ω) * u))
      ((2 * Real.pi / ω) * ((1 + ω ^ 2) ^ 4 / ω ^ 8) * Real.exp (4 * Real.pi * s / ω) *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2) s := by
  have he := hasDerivAt_exp_affine 0 (4 * Real.pi / ω) s
  have hc := hasDerivAt_cos_affine (4 * Real.pi * φ) (4 * Real.pi * (Ω / ω)) s
  have hs := hasDerivAt_sin_affine (4 * Real.pi * φ) (4 * Real.pi * (Ω / ω)) s
  have hnum : HasDerivAt (fun u ↦ 1 + Ω ^ 2 -
      Real.cos (4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * u) -
      Ω * Real.sin (4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * u))
      (4 * Real.pi * (Ω / ω) * Real.sin (4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * s) -
        Ω * (4 * Real.pi * (Ω / ω) *
          Real.cos (4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * s))) s := by
    refine (((hasDerivAt_const s (1 + Ω ^ 2)).sub hc).sub (hs.const_mul Ω)).congr_deriv ?_
    ring
  rw [show (fun u ↦ Real.exp (4 * Real.pi * u / ω) * quasiEx1InitEig ω Ω (φ + (Ω / ω) * u)) =
      fun u ↦ ((1 + ω ^ 2) ^ 4 / (4 * ω ^ 8 * (1 + Ω ^ 2))) *
        (Real.exp (0 + (4 * Real.pi / ω) * u) *
          (1 + Ω ^ 2 - Real.cos (4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * u) -
            Ω * Real.sin (4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * u))) from funext fun u ↦ by
    simp only [quasiEx1InitEig_def, zero_add,
      show (4 * Real.pi / ω) * u = 4 * Real.pi * u / ω by ring,
      show 4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * u =
        4 * Real.pi * (φ + (Ω / ω) * u) by ring]
    ring]
  refine ((he.mul hnum).const_mul ((1 + ω ^ 2) ^ 4 / (4 * ω ^ 8 * (1 + Ω ^ 2)))).congr_deriv ?_
  have hΩ1 : 1 + Ω ^ 2 ≠ 0 := by positivity
  have hcos4 : Real.cos (4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * s) =
      1 - 2 * Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2 := by
    rw [show 4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * s =
        2 * (2 * Real.pi * (φ + (Ω / ω) * s)) by ring, Real.cos_two_mul']
    linear_combination Real.cos_sq_add_sin_sq (2 * Real.pi * (φ + (Ω / ω) * s))
  simp only [zero_add, show (4 * Real.pi / ω) * s = 4 * Real.pi * s / ω by ring]
  rw [hcos4]
  generalize Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) = ss
  generalize Real.sin (4 * Real.pi * φ + 4 * Real.pi * (Ω / ω) * s) = ss4
  generalize Real.exp (4 * Real.pi * s / ω) = ep4
  field_simp [hω, hΩ1]; ring

/-- Variation-of-constants integral identity `(eq:Ctr_integraltorus)` for `quasiEx1Cov`:
$C(\phi, t) = X(\phi, t) C(\phi, 0) X(\phi, t)^{\mathsf{T}} +
\frac{2\pi}{\omega} Q(\phi, t) X(\phi, t)\left(\int_0^t G(\phi, s) G(\phi, s)^{\mathsf{T}}\,
\mathrm{d}s\right) X(\phi, t)^{\mathsf{T}} Q(\phi, t)^{\mathsf{T}}$. -/
theorem quasiEx1Cov_eq_integral {ω : ℝ} (hω : ω ≠ 0) (Ω φ t : ℝ) :
    quasiEx1Cov ω Ω φ t =
      quasiEx1FundMat ω Ω φ t * quasiEx1InitCov ω Ω φ * (quasiEx1FundMat ω Ω φ t)ᵀ +
        (2 * Real.pi / ω) • (quasiEx1Proj ω Ω φ t * quasiEx1FundMat ω Ω φ t *
          (∫ s in (0 : ℝ)..t, quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ) *
          (quasiEx1FundMat ω Ω φ t)ᵀ * (quasiEx1Proj ω Ω φ t)ᵀ) := by
  have hb : quasiEx1Denom ω t ≠ 0 := (quasiEx1Denom_pos hω t).ne'
  have hcs0 := Real.cos_sq_add_sin_sq (2 * Real.pi * φ)
  have hGG_eq : (fun s ↦ quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ) =
      fun s ↦ (((1 + ω ^ 2) ^ 4 / ω ^ 8) * Real.exp (4 * Real.pi * s / ω) *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2) • quasiEx1Proj ω Ω φ 0 := by
    ext s i j
    rw [quasiEx1NoiseG_eq hω Ω φ s, quasiEx1Proj_eq_radial hω Ω φ 0]
    have hexp2 : Real.exp (2 * Real.pi * s / ω) * Real.exp (2 * Real.pi * s / ω) =
        Real.exp (4 * Real.pi * s / ω) := by rw [← Real.exp_add]; congr 1; ring
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_zero, add_zero, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_one, smul_eq_mul]
    · linear_combination ((1 + ω ^ 2) ^ 4 / ω ^ 8 *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2 * Real.cos (2 * Real.pi * φ) ^ 2) * hexp2
    · linear_combination ((1 + ω ^ 2) ^ 4 / ω ^ 8 *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2 *
        (Real.sin (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ))) * hexp2
    · linear_combination ((1 + ω ^ 2) ^ 4 / ω ^ 8 *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2 *
        (Real.sin (2 * Real.pi * φ) * Real.cos (2 * Real.pi * φ))) * hexp2
    · linear_combination ((1 + ω ^ 2) ^ 4 / ω ^ 8 *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2 * Real.sin (2 * Real.pi * φ) ^ 2) * hexp2
  have hscalar_int : (2 * Real.pi / ω) * (∫ s in (0 : ℝ)..t,
      ((1 + ω ^ 2) ^ 4 / ω ^ 8) * Real.exp (4 * Real.pi * s / ω) *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2) =
      Real.exp (4 * Real.pi * t / ω) * quasiEx1InitEig ω Ω (φ + (Ω / ω) * t) -
        quasiEx1InitEig ω Ω φ := by
    rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_exp_quasiEx1InitEig hω Ω φ s)
      ((by fun_prop : Continuous fun s ↦ (2 * Real.pi / ω) * ((1 + ω ^ 2) ^ 4 / ω ^ 8) *
        Real.exp (4 * Real.pi * s / ω) *
        Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2).intervalIntegrable 0 t)
    simp only [mul_zero, zero_div, Real.exp_zero, one_mul, add_zero] at hftc
    exact (intervalIntegral.integral_congr fun s _ ↦ by ring).trans hftc
  have hGG_cont : Continuous (fun s ↦ quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ) := by
    rw [hGG_eq, continuous_matrix_iff_qp]
    intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop
  have hint_mat : (2 * Real.pi / ω) •
      (∫ s in (0 : ℝ)..t, quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ) =
      (Real.exp (4 * Real.pi * t / ω) * quasiEx1InitEig ω Ω (φ + (Ω / ω) * t) -
        quasiEx1InitEig ω Ω φ) • quasiEx1Proj ω Ω φ 0 := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, intervalIntegral_matrix_apply_qp hGG_cont 0 t i j,
      Matrix.smul_apply, smul_eq_mul]
    have heq_ij : (∫ s in (0 : ℝ)..t,
        (quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ) i j) =
        (∫ s in (0 : ℝ)..t, ((1 + ω ^ 2) ^ 4 / ω ^ 8) * Real.exp (4 * Real.pi * s / ω) *
          Real.sin (2 * Real.pi * (φ + (Ω / ω) * s)) ^ 2) * quasiEx1Proj ω Ω φ 0 i j := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hs_ij := congrFun (congrFun (congrFun hGG_eq s) i) j
      simpa [Matrix.smul_apply, smul_eq_mul] using hs_ij
    rw [heq_ij, ← mul_assoc, hscalar_int]
  have hXQ0 : quasiEx1FundMat ω Ω φ t * quasiEx1Proj ω Ω φ 0 * (quasiEx1FundMat ω Ω φ t)ᵀ =
      (ω ^ 8 / quasiEx1Denom ω t ^ 4 * Real.exp (-4 * Real.pi * t / ω)) •
        quasiEx1Proj ω Ω φ t := by
    have hexp2 : Real.exp (-2 * Real.pi * t / ω) ^ 2 = Real.exp (-4 * Real.pi * t / ω) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [quasiEx1Proj_eq_radial hω Ω φ 0, quasiEx1Proj_eq_radial hω Ω φ t, quasiEx1FundMat_def]
    dsimp only
    simp only [mul_zero, add_zero]
    set b := quasiEx1Denom ω t
    set c0 := Real.cos (2 * Real.pi * φ)
    set s0 := Real.sin (2 * Real.pi * φ)
    set ct := Real.cos (2 * Real.pi * (φ + (Ω / ω) * t))
    set st := Real.sin (2 * Real.pi * (φ + (Ω / ω) * t))
    set ew := Real.exp (-2 * Real.pi * t / ω)
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hAPAt : Matrix.of
        ![![ew * ω ^ 2 * c0 * ct + b * s0 * st, ew * ω ^ 2 * s0 * ct - b * c0 * st],
          ![ew * ω ^ 2 * c0 * st - b * s0 * ct, ew * ω ^ 2 * s0 * st + b * c0 * ct]] *
        Matrix.of ![![c0 ^ 2, s0 * c0], ![s0 * c0, s0 ^ 2]] *
        (Matrix.of
          ![![ew * ω ^ 2 * c0 * ct + b * s0 * st, ew * ω ^ 2 * s0 * ct - b * c0 * st],
            ![ew * ω ^ 2 * c0 * st - b * s0 * ct, ew * ω ^ 2 * s0 * st + b * c0 * ct]])ᵀ =
        (ew ^ 2 * ω ^ 4) • Matrix.of ![![ct ^ 2, st * ct], ![st * ct, st ^ 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.sum_univ_two, smul_eq_mul]
      · linear_combination (ew ^ 2 * ω ^ 4 * ct ^ 2 * (c0 ^ 2 + s0 ^ 2 + 1)) * hcs0
      · linear_combination (ew ^ 2 * ω ^ 4 * st * ct * (c0 ^ 2 + s0 ^ 2 + 1)) * hcs0
      · linear_combination (ew ^ 2 * ω ^ 4 * st * ct * (c0 ^ 2 + s0 ^ 2 + 1)) * hcs0
      · linear_combination (ew ^ 2 * ω ^ 4 * st ^ 2 * (c0 ^ 2 + s0 ^ 2 + 1)) * hcs0
    rw [hAPAt, smul_smul, hexp2]
    congr 1; ring
  have hQ_fix : quasiEx1Proj ω Ω φ t * quasiEx1Proj ω Ω φ t * (quasiEx1Proj ω Ω φ t)ᵀ =
      quasiEx1Proj ω Ω φ t := by
    rw [quasiEx1Proj_transpose hω, quasiEx1Proj_mul_self hω, quasiEx1Proj_mul_self hω]
  have hterm2 : (2 * Real.pi / ω) • (quasiEx1Proj ω Ω φ t * quasiEx1FundMat ω Ω φ t *
      (∫ s in (0 : ℝ)..t, quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ) *
      (quasiEx1FundMat ω Ω φ t)ᵀ * (quasiEx1Proj ω Ω φ t)ᵀ) =
      ((Real.exp (4 * Real.pi * t / ω) * quasiEx1InitEig ω Ω (φ + (Ω / ω) * t) -
          quasiEx1InitEig ω Ω φ) *
        (ω ^ 8 / quasiEx1Denom ω t ^ 4 * Real.exp (-4 * Real.pi * t / ω))) •
        quasiEx1Proj ω Ω φ t := by
    calc (2 * Real.pi / ω) • (quasiEx1Proj ω Ω φ t * quasiEx1FundMat ω Ω φ t *
            (∫ s in (0 : ℝ)..t, quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ) *
            (quasiEx1FundMat ω Ω φ t)ᵀ * (quasiEx1Proj ω Ω φ t)ᵀ)
        = quasiEx1Proj ω Ω φ t * (quasiEx1FundMat ω Ω φ t *
            ((2 * Real.pi / ω) •
              ∫ s in (0 : ℝ)..t, quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ) *
            (quasiEx1FundMat ω Ω φ t)ᵀ) * (quasiEx1Proj ω Ω φ t)ᵀ := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [hint_mat]
          simp only [Matrix.mul_smul, Matrix.smul_mul, hXQ0, smul_smul, hQ_fix]
  have hterm1 : quasiEx1FundMat ω Ω φ t * quasiEx1InitCov ω Ω φ * (quasiEx1FundMat ω Ω φ t)ᵀ =
      (quasiEx1InitEig ω Ω φ * (ω ^ 8 / quasiEx1Denom ω t ^ 4 *
        Real.exp (-4 * Real.pi * t / ω))) • quasiEx1Proj ω Ω φ t := by
    rw [quasiEx1InitCov_def]
    simp only [Matrix.mul_smul, Matrix.smul_mul, hXQ0, smul_smul]
  rw [hterm1, hterm2, ← add_smul, quasiEx1Cov_def]
  congr 1
  have hexp_pm : Real.exp (4 * Real.pi * t / ω) * Real.exp (-4 * Real.pi * t / ω) = 1 := by
    rw [← Real.exp_add, show 4 * Real.pi * t / ω + -4 * Real.pi * t / ω = 0 by ring, Real.exp_zero]
  linear_combination -(ω ^ 8 / quasiEx1Denom ω t ^ 4 *
    quasiEx1InitEig ω Ω (φ + (Ω / ω) * t)) * hexp_pm

/-- Single-period noise Gramian $\mathcal{I}(\phi) = \int_0^1 G(\phi, s) G(\phi, s)^{\mathsf{T}}\,
\mathrm{d}s$ for Section 3.2 Example 1. -/
noncomputable def quasiEx1PeriodNoiseGram (ω Ω φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∫ s in (0 : ℝ)..1, quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ

/-- Explicit definition of `quasiEx1PeriodNoiseGram`. -/
theorem quasiEx1PeriodNoiseGram_def (ω Ω φ : ℝ) :
    quasiEx1PeriodNoiseGram ω Ω φ =
      ∫ s in (0 : ℝ)..1, quasiEx1NoiseG ω Ω φ s * (quasiEx1NoiseG ω Ω φ s)ᵀ := by rfl

/-- Single-period discrete invariance `(977–978)` verified by `quasiEx1InitCov`:
$C(\phi + \Omega/\omega, 0) = X(\phi, 1) C(\phi, 0) X(\phi, 1)^{\mathsf{T}} +
\frac{2\pi}{\omega} Q(\phi + \Omega/\omega, 0) X(\phi, 1) \mathcal{I}(\phi) X(\phi, 1)^{\mathsf{T}}
Q(\phi + \Omega/\omega, 0)^{\mathsf{T}}$. -/
theorem quasiEx1InitCov_step_eq {ω : ℝ} (hω : ω ≠ 0) (Ω φ : ℝ) :
    quasiEx1InitCov ω Ω (φ + Ω / ω) =
      quasiEx1FundMat ω Ω φ 1 * quasiEx1InitCov ω Ω φ * (quasiEx1FundMat ω Ω φ 1)ᵀ +
        (2 * Real.pi / ω) • (quasiEx1Proj ω Ω (φ + Ω / ω) 0 * quasiEx1FundMat ω Ω φ 1 *
          quasiEx1PeriodNoiseGram ω Ω φ * (quasiEx1FundMat ω Ω φ 1)ᵀ *
          (quasiEx1Proj ω Ω (φ + Ω / ω) 0)ᵀ) := by
  have h1 := quasiEx1Cov_eq_integral hω Ω φ 1
  have hC1 : quasiEx1Cov ω Ω φ 1 = quasiEx1InitCov ω Ω (φ + Ω / ω) := by
    simpa using (quasiEx1Cov_quasiperiodic hω Ω φ 0).trans (quasiEx1Cov_zero hω Ω (φ + Ω / ω))
  have hQ1 : quasiEx1Proj ω Ω φ 1 = quasiEx1Proj ω Ω (φ + Ω / ω) 0 := by
    simpa using quasiEx1Proj_quasiperiodic hω Ω φ 0
  rw [hC1, hQ1, ← quasiEx1PeriodNoiseGram_def] at h1
  exact h1

/-- Exact infinite-series representation `(eq:C0explicittorus)` (with $B = 0$) for Section 3.2
Example 1 (`(1050–1053)`): for every $\omega > 0$, `quasiEx1InitCov` equals the convergent series
$\frac{2\pi}{\omega} \sum_{k=0}^{\infty} Q(\phi, 0) X(\phi - (k+1)\rho, k+1)
\mathcal{I}(\phi - (k+1)\rho) X^{\mathsf{T}}(\phi - (k+1)\rho, k+1) Q^{\mathsf{T}}(\phi, 0)$. -/
theorem quasiEx1InitCov_eq_tsum {ω : ℝ} (hω : 0 < ω) (Ω φ : ℝ) :
    quasiEx1InitCov ω Ω φ =
      (2 * Real.pi / ω) • ∑' k : ℕ,
        quasiEx1Proj ω Ω φ 0 *
          quasiEx1FundMat ω Ω (φ - ((k + 1 : ℕ) : ℝ) * (Ω / ω)) (k + 1 : ℕ) *
          quasiEx1PeriodNoiseGram ω Ω (φ - ((k + 1 : ℕ) : ℝ) * (Ω / ω)) *
          (quasiEx1FundMat ω Ω (φ - ((k + 1 : ℕ) : ℝ) * (Ω / ω)) (k + 1 : ℕ))ᵀ *
          (quasiEx1Proj ω Ω φ 0)ᵀ := by
  set ρ := Ω / ω
  let term (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
    quasiEx1Proj ω Ω φ 0 * quasiEx1FundMat ω Ω (φ - ((k + 1 : ℕ) : ℝ) * ρ) (k + 1 : ℕ) *
      quasiEx1PeriodNoiseGram ω Ω (φ - ((k + 1 : ℕ) : ℝ) * ρ) *
      (quasiEx1FundMat ω Ω (φ - ((k + 1 : ℕ) : ℝ) * ρ) (k + 1 : ℕ))ᵀ *
      (quasiEx1Proj ω Ω φ 0)ᵀ
  have hterm_eq (k : ℕ) : (2 * Real.pi / ω) • term k =
      (Real.exp (-4 * Real.pi * (k : ℝ) / ω) * quasiEx1InitEig ω Ω (φ - (k : ℝ) * ρ) -
        Real.exp (-4 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω) *
          quasiEx1InitEig ω Ω (φ - ((k + 1 : ℕ) : ℝ) * ρ)) • quasiEx1Proj ω Ω φ 0 := by
    set ψ := φ - ((k + 1 : ℕ) : ℝ) * ρ
    have hGG_eq : (fun s ↦ quasiEx1NoiseG ω Ω ψ s * (quasiEx1NoiseG ω Ω ψ s)ᵀ) =
        fun s ↦ (((1 + ω ^ 2) ^ 4 / ω ^ 8) * Real.exp (4 * Real.pi * s / ω) *
          Real.sin (2 * Real.pi * (ψ + ρ * s)) ^ 2) • quasiEx1Proj ω Ω ψ 0 := by
      ext s i j
      rw [quasiEx1NoiseG_eq hω.ne' Ω ψ s, quasiEx1Proj_eq_radial hω.ne' Ω ψ 0]
      have hexp2 : Real.exp (2 * Real.pi * s / ω) * Real.exp (2 * Real.pi * s / ω) =
          Real.exp (4 * Real.pi * s / ω) := by rw [← Real.exp_add]; congr 1; ring
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_zero, add_zero, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.sum_univ_one, smul_eq_mul, ρ]
      · linear_combination ((1 + ω ^ 2) ^ 4 / ω ^ 8 *
          Real.sin (2 * Real.pi * (ψ + (Ω / ω) * s)) ^ 2 * Real.cos (2 * Real.pi * ψ) ^ 2) * hexp2
      · linear_combination ((1 + ω ^ 2) ^ 4 / ω ^ 8 *
          Real.sin (2 * Real.pi * (ψ + (Ω / ω) * s)) ^ 2 *
          (Real.sin (2 * Real.pi * ψ) * Real.cos (2 * Real.pi * ψ))) * hexp2
      · linear_combination ((1 + ω ^ 2) ^ 4 / ω ^ 8 *
          Real.sin (2 * Real.pi * (ψ + (Ω / ω) * s)) ^ 2 *
          (Real.sin (2 * Real.pi * ψ) * Real.cos (2 * Real.pi * ψ))) * hexp2
      · linear_combination ((1 + ω ^ 2) ^ 4 / ω ^ 8 *
          Real.sin (2 * Real.pi * (ψ + (Ω / ω) * s)) ^ 2 * Real.sin (2 * Real.pi * ψ) ^ 2) * hexp2
    have hscalar_int : (2 * Real.pi / ω) * (∫ s in (0 : ℝ)..1,
        ((1 + ω ^ 2) ^ 4 / ω ^ 8) * Real.exp (4 * Real.pi * s / ω) *
          Real.sin (2 * Real.pi * (ψ + ρ * s)) ^ 2) =
        Real.exp (4 * Real.pi / ω) * quasiEx1InitEig ω Ω (ψ + ρ) -
          quasiEx1InitEig ω Ω ψ := by
      rw [← intervalIntegral.integral_const_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_exp_quasiEx1InitEig hω.ne' Ω ψ s)
        ((by fun_prop : Continuous fun s ↦ (2 * Real.pi / ω) * ((1 + ω ^ 2) ^ 4 / ω ^ 8) *
          Real.exp (4 * Real.pi * s / ω) *
          Real.sin (2 * Real.pi * (ψ + (Ω / ω) * s)) ^ 2).intervalIntegrable 0 1)
      simp only [mul_zero, zero_div, Real.exp_zero, one_mul, add_zero, mul_one] at hftc
      exact (intervalIntegral.integral_congr fun s _ ↦ by dsimp [ρ]; ring).trans hftc
    have hGG_cont : Continuous (fun s ↦ quasiEx1NoiseG ω Ω ψ s * (quasiEx1NoiseG ω Ω ψ s)ᵀ) := by
      rw [hGG_eq, continuous_matrix_iff_qp]
      intro i j; simp only [Matrix.smul_apply, smul_eq_mul]; fun_prop
    have hI_eq : (2 * Real.pi / ω) • quasiEx1PeriodNoiseGram ω Ω ψ =
        (Real.exp (4 * Real.pi / ω) * quasiEx1InitEig ω Ω (ψ + ρ) -
          quasiEx1InitEig ω Ω ψ) • quasiEx1Proj ω Ω ψ 0 := by
      ext i j
      rw [quasiEx1PeriodNoiseGram_def, Matrix.smul_apply, smul_eq_mul,
        intervalIntegral_matrix_apply_qp hGG_cont 0 1 i j, Matrix.smul_apply, smul_eq_mul]
      have heq_ij : (∫ s in (0 : ℝ)..1,
          (quasiEx1NoiseG ω Ω ψ s * (quasiEx1NoiseG ω Ω ψ s)ᵀ) i j) =
          (∫ s in (0 : ℝ)..1, ((1 + ω ^ 2) ^ 4 / ω ^ 8) * Real.exp (4 * Real.pi * s / ω) *
            Real.sin (2 * Real.pi * (ψ + ρ * s)) ^ 2) * quasiEx1Proj ω Ω ψ 0 i j := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hs_ij := congrFun (congrFun (congrFun hGG_eq s) i) j
        simpa [Matrix.smul_apply, smul_eq_mul] using hs_ij
      rw [heq_ij, ← mul_assoc, hscalar_int]
    have hXk_Q0 : quasiEx1FundMat ω Ω ψ (k + 1 : ℕ) * quasiEx1Proj ω Ω ψ 0 *
        (quasiEx1FundMat ω Ω ψ (k + 1 : ℕ))ᵀ =
        Real.exp (-4 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω) • quasiEx1Proj ω Ω φ 0 := by
      have hcsψ := Real.cos_sq_add_sin_sq (2 * Real.pi * ψ)
      have hexp2 : Real.exp (-2 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω) ^ 2 =
          Real.exp (-4 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hangle : ψ + (Ω / ω) * ((k + 1 : ℕ) : ℝ) = φ := by dsimp [ψ, ρ]; ring
      rw [quasiEx1Proj_eq_radial hω.ne' Ω ψ 0, quasiEx1Proj_eq_radial hω.ne' Ω φ 0,
        quasiEx1FundMat_def]; dsimp only
      simp only [mul_zero, add_zero, quasiEx1Denom_natCast, hangle]
      set cψ := Real.cos (2 * Real.pi * ψ); set sψ := Real.sin (2 * Real.pi * ψ)
      set cφ := Real.cos (2 * Real.pi * φ); set sφ := Real.sin (2 * Real.pi * φ)
      set ew := Real.exp (-2 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω)
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hAPAt : Matrix.of
          ![![ew * ω ^ 2 * cψ * cφ + ω ^ 2 * sψ * sφ, ew * ω ^ 2 * sψ * cφ - ω ^ 2 * cψ * sφ],
            ![ew * ω ^ 2 * cψ * sφ - ω ^ 2 * sψ * cφ, ew * ω ^ 2 * sψ * sφ + ω ^ 2 * cψ * cφ]] *
          Matrix.of ![![cψ ^ 2, sψ * cψ], ![sψ * cψ, sψ ^ 2]] *
          (Matrix.of
            ![![ew * ω ^ 2 * cψ * cφ + ω ^ 2 * sψ * sφ, ew * ω ^ 2 * sψ * cφ - ω ^ 2 * cψ * sφ],
              ![ew * ω ^ 2 * cψ * sφ - ω ^ 2 * sψ * cφ,
                ew * ω ^ 2 * sψ * sφ + ω ^ 2 * cψ * cφ]])ᵀ =
          (ew ^ 2 * ω ^ 4) • Matrix.of ![![cφ ^ 2, sφ * cφ], ![sφ * cφ, sφ ^ 2]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Fin.sum_univ_two, smul_eq_mul]
        · linear_combination (ew ^ 2 * ω ^ 4 * cφ ^ 2 * (cψ ^ 2 + sψ ^ 2 + 1)) * hcsψ
        · linear_combination (ew ^ 2 * ω ^ 4 * sφ * cφ * (cψ ^ 2 + sψ ^ 2 + 1)) * hcsψ
        · linear_combination (ew ^ 2 * ω ^ 4 * sφ * cφ * (cψ ^ 2 + sψ ^ 2 + 1)) * hcsψ
        · linear_combination (ew ^ 2 * ω ^ 4 * sφ ^ 2 * (cψ ^ 2 + sψ ^ 2 + 1)) * hcsψ
      rw [hAPAt, smul_smul, hexp2]
      have hsc_w8 : ω ^ 2 / (ω ^ 2) ^ 2 * (ω ^ 2 / (ω ^ 2) ^ 2) *
          (Real.exp (-4 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω) * ω ^ 4) =
          Real.exp (-4 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω) := by
        generalize Real.exp (-4 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω) = ek
        field_simp [hω.ne']
      rw [hsc_w8]
    have hQ_fix : quasiEx1Proj ω Ω φ 0 * quasiEx1Proj ω Ω φ 0 * (quasiEx1Proj ω Ω φ 0)ᵀ =
        quasiEx1Proj ω Ω φ 0 := by
      rw [quasiEx1Proj_transpose hω.ne', quasiEx1Proj_mul_self hω.ne', quasiEx1Proj_mul_self hω.ne']
    have hψρ : ψ + ρ = φ - (k : ℝ) * ρ := by dsimp [ψ]; push_cast; ring
    have hexp_k : Real.exp (4 * Real.pi / ω) * Real.exp (-4 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω) =
        Real.exp (-4 * Real.pi * (k : ℝ) / ω) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    calc (2 * Real.pi / ω) • term k
        = quasiEx1Proj ω Ω φ 0 * (quasiEx1FundMat ω Ω ψ (k + 1 : ℕ) *
            ((2 * Real.pi / ω) • quasiEx1PeriodNoiseGram ω Ω ψ) *
            (quasiEx1FundMat ω Ω ψ (k + 1 : ℕ))ᵀ) * (quasiEx1Proj ω Ω φ 0)ᵀ := by
          dsimp [term, ψ]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = ((Real.exp (4 * Real.pi / ω) * quasiEx1InitEig ω Ω (ψ + ρ) - quasiEx1InitEig ω Ω ψ) *
            Real.exp (-4 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω)) • quasiEx1Proj ω Ω φ 0 := by
          rw [hI_eq]
          simp only [Matrix.mul_smul, Matrix.smul_mul, hXk_Q0, smul_smul, hQ_fix]
      _ = _ := by
          rw [hψρ]
          congr 1
          linear_combination quasiEx1InitEig ω Ω (φ - (k : ℝ) * ρ) * hexp_k
  let a (k : ℕ) : ℝ :=
    Real.exp (-4 * Real.pi * (k : ℝ) / ω) * quasiEx1InitEig ω Ω (φ - (k : ℝ) * ρ)
  let M_eig : ℝ := (1 + ω ^ 2) ^ 4 * (2 + Ω ^ 2 + |Ω|) / (4 * ω ^ 8 * (1 + Ω ^ 2))
  have heig_bd : ∀ θ : ℝ, |quasiEx1InitEig ω Ω θ| ≤ M_eig := fun θ ↦ by
    rw [quasiEx1InitEig_def, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < (1 + ω ^ 2) ^ 4),
      abs_of_pos (by positivity : 0 < 4 * ω ^ 8 * (1 + Ω ^ 2))]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (by positivity)
    have hc_le : |Real.cos (4 * Real.pi * θ)| ≤ 1 := Real.abs_cos_le_one _
    have hs_le : |Ω * Real.sin (4 * Real.pi * θ)| ≤ |Ω| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg Ω)).trans_eq (mul_one _)
    have htri1 := abs_sub (1 + Ω ^ 2 - Real.cos (4 * Real.pi * θ))
      (Ω * Real.sin (4 * Real.pi * θ))
    have htri2 := abs_sub (1 + Ω ^ 2) (Real.cos (4 * Real.pi * θ))
    have h1_pos : |1 + Ω ^ 2| = 1 + Ω ^ 2 := abs_of_pos (by positivity)
    linarith
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ Real.exp (-4 * Real.pi / ω) ^ k * M_eig)
      (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        show -4 * Real.pi * (k : ℝ) / ω = (k : ℝ) * (-4 * Real.pi / ω) by ring,
        Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (heig_bd _) (pow_nonneg (Real.exp_pos _).le k)
    · have hpow : Tendsto (fun k : ℕ ↦ Real.exp (-4 * Real.pi / ω) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-4 * Real.pi / ω)).le
          (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hω))
      simpa [mul_comm] using hpow.const_mul M_eig
  have hsum_scalar : HasSum (fun k : ℕ ↦ a k - a (k + 1)) (quasiEx1InitEig ω Ω φ) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hpart : ∀ N : ℕ, (∑ k ∈ Finset.range N, (a k - a (k + 1))) = a 0 - a N := fun N ↦ by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; ring
      simp_rw [hpart]
      have ha0 : a 0 = quasiEx1InitEig ω Ω φ := by simp [a]
      rw [← ha0]
      simpa [sub_zero] using tendsto_const_nhds.sub ha_tendsto
    · let r_exp := Real.exp (-4 * Real.pi / ω)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (Real.exp_pos (-4 * Real.pi / ω)).le
          (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos])
            hω))).mul_left (2 * M_eig))
      rw [Real.norm_eq_abs]
      have hak : |a k| ≤ M_eig * r_exp ^ k := by
        dsimp [a, r_exp]
        rw [abs_mul, abs_of_pos (Real.exp_pos _),
          show -4 * Real.pi * (k : ℝ) / ω = (k : ℝ) * (-4 * Real.pi / ω) by ring,
          Real.exp_nat_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (heig_bd _) (pow_nonneg (Real.exp_pos _).le k)
      have hak1 : |a (k + 1)| ≤ M_eig * r_exp ^ k := by
        dsimp [a, r_exp]
        rw [abs_mul, abs_of_pos (Real.exp_pos _),
          show -4 * Real.pi * ((k + 1 : ℕ) : ℝ) / ω = ((k + 1 : ℕ) : ℝ) * (-4 * Real.pi / ω) by
            ring,
          Real.exp_nat_mul, pow_succ, mul_comm]
        have hr1 : r_exp ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hω.le)
        have hM0 : 0 ≤ M_eig := (abs_nonneg _).trans (heig_bd 0)
        calc |quasiEx1InitEig ω Ω (φ - ((k + 1 : ℕ) : ℝ) * ρ)| * (r_exp ^ k * r_exp)
            ≤ M_eig * (r_exp ^ k * 1) := mul_le_mul (heig_bd _)
                (mul_le_mul_of_nonneg_left hr1 (pow_nonneg (Real.exp_pos _).le k))
                (by positivity) hM0
          _ = M_eig * r_exp ^ k := by ring
      exact (abs_sub _ _).trans (by linarith)
  have hsum_tel : HasSum (fun k : ℕ ↦ (2 * Real.pi / ω) • term k) (quasiEx1InitCov ω Ω φ) := by
    simp_rw [hterm_eq, quasiEx1InitCov_def]
    exact hsum_scalar.smul_const (quasiEx1Proj ω Ω φ 0)
  have h2pi_ne : (2 * Real.pi / ω : ℝ) ≠ 0 := div_ne_zero (by positivity) hω.ne'
  have hsumm_term : Summable term :=
    (hsum_tel.summable.const_smul (2 * Real.pi / ω)⁻¹).congr fun k ↦ by
      rw [smul_smul, inv_mul_cancel₀ h2pi_ne, one_smul]
  rw [← hsumm_term.tsum_const_smul (2 * Real.pi / ω)]
  exact hsum_tel.tsum_eq.symm

end QuasiperiodicExample1

end Papers.arxiv_2404_13429

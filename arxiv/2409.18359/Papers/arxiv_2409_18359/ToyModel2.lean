module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Molinaro, Samuel Lanthaler, Bogdan
   Raonić, Tobias Rohner, Victor Armegioiu, Stephan Simonis, Dana Grund, Yannick Ramic, Zhong Yi
   Wan, Fei Sha, Siddhartha Mishra, Leonardo Zepeda-Núñez, "Generative AI for fast and accurate
   statistical computation of fluids", arXiv:2409.18359 (v1), https://arxiv.org/abs/2409.18359.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Toy Model 2: Spectral Toy Problem on the Unit Circle and Modified Bessel Formula

This module formalizes the first part of the second solvable toy model (SI §2.3 and §2.4.5) of
arXiv:2409.18359v1 in Lean with standard axioms (continued in
`Papers/arxiv_2409_18359/ToyModel2Bessel.lean`, `ToyModel2CircleMass.lean`, and
`ToyModel2Convergence.lean`). The model captures the tension between
high-wavenumber Fourier oscillations and energy-conserving physical constraints in
translation-equivariant fluid dynamics:

1. **Translation-equivariant Fourier projection & circle oscillatory model (SI §2.3.1–§2.3.2)**:
   For a translation-equivariant operator $\mathcal{S}(u(\cdot - h)) = \mathcal{S}(u)(\cdot - h)$,
   the $k$-th Fourier mode $\widehat{\mathcal{S}(u(\cdot - h))}(k) = e^{-2\pi i k h}
   \widehat{\mathcal{S}(u)}(k)$ traces a circle of radius $|\widehat{\mathcal{S}(u)}(k)|$ at
   frequency $k$. Reducing to a normalized single mode yields the oscillatory map
   $\mathcal{S}^{(k)}(h) = (\cos(2\pi k h), \sin(2\pi k h)) \in \mathbb{S}^1 \subset \mathbb{R}^2$
   for $h \in [0, 1]$, together with its empirical joint law $\mu^{(k)}$, perturbed conditional
   law $\nu^{(k)}(\cdot \mid h)$, perturbed joint law $\tilde{\mu}^{(k)}$, and weak limit law
   $\mu = \mathcal{U}(\mathbb{S}^1) \otimes \mathcal{U}([0, 1])$.
2. **Deterministic spectral collapse (`prop_toy2_det`)**:
   Both the perturbed $L^2$-optimal deterministic estimator
   $\tilde{\Psi}^{(k)}(h) = \frac{\sin(2\pi k \tilde{\epsilon})}{2\pi k \tilde{\epsilon}}
   \mathcal{S}^{(k)}(h)$ and any $L^\ast$-Lipschitz constrained deterministic minimizer
   $\Psi^{(k)}$ collapse to $0$ in $L^2([0, 1]; \mathbb{R}^2)$ as $k \to \infty$, losing 100% of
   the unit energy $\|\mathcal{S}^{(k)}(h)\|^2 = 1$ at high wavenumbers.
3. **Perturbed measure sandwich and denoiser convergence (`lem_sandwich2`, `lem_tm2`)**:
   Decomposing $[h - \tilde{\epsilon}, h + \tilde{\epsilon}]$ into
   $\lfloor 2\tilde{\epsilon} k \rfloor$ full periods of length $1/k$ proves the measure sandwich
   $(1 - C k^{-1}) \mathcal{U}(\mathbb{S}^1) \le \nu^{(k)}(\cdot \mid h) \le
   (1 + C k^{-1}) \mathcal{U}(\mathbb{S}^1)$ with $C = (2\tilde{\epsilon})^{-1}$, and shows that
   the perturbed optimal denoiser $\tilde{D}^{(k)}$ converges uniformly to $D_{\mathrm{opt}}$ at
   rate $\|\tilde{D}^{(k)} - D_{\mathrm{opt}}\| \le (\tilde{\epsilon} k)^{-1}$.
4. **Explicit Bessel denoiser formula (`lem_spectral_Dopt`)**:
   For $\mu = \mathcal{U}(\mathbb{S}^1) \otimes \mathcal{U}([0, 1])$, the optimal denoiser is
   independent of $h$ and given in closed form by the ratio of modified Bessel functions,
   $D_{\mathrm{opt}}(u; h, \sigma) = \frac{I_1(\|u\|/\sigma^2)}{I_0(\|u\|/\sigma^2)}
   \frac{u}{\|u\|}$.

## Source correspondence

* SI §2.3.1: `fourierProjCoeff`, `fourierProjVec`,
  `IsTranslationEquivariantOp`, `fourierProjCoeff_translationEquivariant`,
  `norm_fourierProjCoeff_translationEquivariant`, `norm_fourierProjCoeff_sub_le_l1`.
* SI §2.3.2: `circleOscillatoryS`, `toy2CircleMeasure`,
  `toy2EmpiricalJointLaw`, `toy2PerturbedCondLaw`, `toy2PerturbedJointLaw`, `toy2LimitJointLaw`,
  `integral_circleOscillatoryS_period_eq`, `integral_circleOscillatoryS_eq_toy2CircleMeasure`.
* SI Proposition 2.7: `toy2PerturbedDetOpt`,
  `toy2PerturbedDetOpt_eq_sinc`, `norm_toy2PerturbedDetOpt_le`, `prop_toy2_det`.
* SI Lemma 2.20: `lem_sandwich2_integral`, `lem_sandwich2`.
* SI Lemma 2.21: `toy2PerturbedOptDenoiser`, `toy2LimitOptDenoiser`,
  `lem_tm2_pointwise`, `lem_tm2`.
* SI Lemma 2.22(a): `besselRatioG`, `besselRatioGSigma`,
  `lem_spectral_Dopt`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped Real Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_18359

/-! ### 1. Planar Euclidean Carrier and Unit Circle Parametrization -/

/-- Two-dimensional Euclidean vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def toy2Vec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp, grind =]
theorem toy2Vec_ofLp_zero (x y : ℝ) : (toy2Vec x y).ofLp 0 = x := by rfl

@[simp, grind =]
theorem toy2Vec_ofLp_one (x y : ℝ) : (toy2Vec x y).ofLp 1 = y := by rfl

@[simp]
theorem toy2Vec_zero_zero : toy2Vec 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

theorem toy2Vec_add (x₁ y₁ x₂ y₂ : ℝ) :
    toy2Vec (x₁ + x₂) (y₁ + y₂) = toy2Vec x₁ y₁ + toy2Vec x₂ y₂ := by
  ext i; fin_cases i <;> rfl

theorem toy2Vec_sub (x₁ y₁ x₂ y₂ : ℝ) :
    toy2Vec (x₁ - x₂) (y₁ - y₂) = toy2Vec x₁ y₁ - toy2Vec x₂ y₂ := by
  ext i; fin_cases i <;> rfl

theorem toy2Vec_smul (c x y : ℝ) :
    toy2Vec (c * x) (c * y) = c • toy2Vec x y := by
  ext i; fin_cases i <;> rfl

theorem toy2Vec_eq_ofLp (u : EuclideanSpace ℝ (Fin 2)) :
    toy2Vec (u.ofLp 0) (u.ofLp 1) = u := by
  ext i; fin_cases i <;> rfl

theorem norm_toy2Vec_sq (x y : ℝ) : ‖toy2Vec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  simp [toy2Vec, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

private lemma norm_euclid2_sq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

theorem inner_toy2Vec (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪toy2Vec x₁ y₁, toy2Vec x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  simp [toy2Vec, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma inner_euclid2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem continuous_toy2Vec {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ toy2Vec (f x) (g x)) := by
  have heq : (fun x ↦ toy2Vec (f x) (g x)) =
      fun x ↦ f x • toy2Vec 1 0 + g x • toy2Vec 0 1 := by
    funext x; ext i; fin_cases i <;> simp [toy2Vec]
  rw [heq]
  exact (hf.smul continuous_const).add (hg.smul continuous_const)

theorem intervalIntegral_toy2Vec {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    ∫ t in a..b, toy2Vec (f t) (g t) =
      toy2Vec (∫ t in a..b, f t) (∫ t in a..b, g t) := by
  have heq : (fun t ↦ toy2Vec (f t) (g t)) =
      fun t ↦ f t • toy2Vec 1 0 + g t • toy2Vec 0 1 := by
    funext t; ext i; fin_cases i <;> simp [toy2Vec]
  rw [heq, intervalIntegral.integral_add (hf.smul_continuousOn continuousOn_const)
    (hg.smul_continuousOn continuousOn_const),
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
  ext i; fin_cases i <;> simp [toy2Vec]

/-- Angular parametrization `θ ↦ (cos θ, sin θ)` of the unit circle in
`EuclideanSpace ℝ (Fin 2)`. -/
def toy2CircleVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toy2Vec (Real.cos θ) (Real.sin θ)

theorem toy2CircleVec_def (θ : ℝ) :
    toy2CircleVec θ = toy2Vec (Real.cos θ) (Real.sin θ) := by rfl

@[simp]
theorem norm_toy2CircleVec (θ : ℝ) : ‖toy2CircleVec θ‖ = 1 := by
  have hsq : ‖toy2CircleVec θ‖ ^ 2 = 1 ^ 2 := by
    rw [toy2CircleVec, norm_toy2Vec_sq, Real.cos_sq_add_sin_sq, one_pow]
  nlinarith [norm_nonneg (toy2CircleVec θ)]

theorem toy2CircleVec_mem_sphere (θ : ℝ) :
    toy2CircleVec θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp

theorem toy2CircleVec_periodic : Function.Periodic toy2CircleVec (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i <;> simp [toy2CircleVec, toy2Vec, Real.cos_add_two_pi, Real.sin_add_two_pi]

@[fun_prop]
theorem continuous_toy2CircleVec : Continuous toy2CircleVec :=
  continuous_toy2Vec Real.continuous_cos Real.continuous_sin

/-! ### 2. SI §2.3.1: Translation-Equivariant Fourier Projection -/

/-- A 1D spatial operator `S : (ℝ → ℝ) → (ℝ → ℝ)` is translation-equivariant if shifting the input
by `h` shifts the output by `h`: `S(u(· - h))(x) = S(u)(x - h)`. -/
def IsTranslationEquivariantOp (S : (ℝ → ℝ) → (ℝ → ℝ)) : Prop :=
  ∀ (u : ℝ → ℝ) (h x : ℝ), S (fun y ↦ u (y - h)) x = S u (x - h)

/-- Canonical 1-periodic single-frequency base input `u₀(x) = cos(2π x)`. -/
def toy2BaseInput (x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * x)

/-- Complex `k`-th Fourier mode projection `\hat{v}(k) = ∫_0^1 v(x) e^{-2π i k x} dx`. -/
def fourierProjCoeff (k : ℤ) (v : ℝ → ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (v x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * x)

/-- Real planar `k`-th Fourier mode projection
`(∫_0^1 v(x) cos(2π k x) dx, ∫_0^1 v(x) sin(2π k x) dx)`. -/
def fourierProjVec (k : ℤ) (v : ℝ → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toy2Vec (∫ x in (0 : ℝ)..1, v x * Real.cos (2 * Real.pi * k * x))
    (∫ x in (0 : ℝ)..1, v x * Real.sin (2 * Real.pi * k * x))

/-- Shifting a 1-periodic function `w` by `h` multiplies its `k`-th Fourier mode by
`e^{-2π i k h}`. -/
theorem fourierProjCoeff_shift (k : ℤ) {w : ℝ → ℝ} (hper : Function.Periodic w 1) (h : ℝ) :
    fourierProjCoeff k (fun x ↦ w (x - h)) =
      Complex.exp (-2 * Real.pi * Complex.I * k * h) * fourierProjCoeff k w := by
  unfold fourierProjCoeff
  let F : ℝ → ℂ := fun y ↦ (w y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * y)
  have hF_per : Function.Periodic F 1 := fun y ↦ by
    dsimp only [F]
    rw [hper y]
    congr 1
    have hexp : -2 * (Real.pi : ℂ) * Complex.I * k * ((y + 1 : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * k * (y : ℂ) + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hsub := intervalIntegral.integral_comp_sub_right
    (fun y ↦ Complex.exp (-2 * Real.pi * Complex.I * k * h) * F y) h (a := (0 : ℝ)) (b := 1)
  have hcongr : (∫ x in (0 : ℝ)..1,
      (w (x - h) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * x)) =
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * k * h) * F (x - h) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp only [F]
    have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * k * x) =
        Complex.exp (-2 * Real.pi * Complex.I * k * h) *
          Complex.exp (-2 * Real.pi * Complex.I * k * ((x - h : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hcongr, hsub, intervalIntegral.integral_const_mul]
  congr 1
  have hshift := hF_per.intervalIntegral_add_eq (-h) 0
  rw [show (-h : ℝ) + 1 = 1 - h by ring, zero_add] at hshift
  simpa [F, zero_sub] using hshift

/-- **Translation-equivariant Fourier rotation identity**: for a translation-equivariant operator
`S` whose output `S u` is 1-periodic, the `k`-th Fourier mode along the shifted path
`h ↦ S(u(· - h))` satisfies `\widehat{S(u(· - h))}(k) = e^{-2π i k h} \widehat{S(u)}(k)`. -/
theorem fourierProjCoeff_translationEquivariant {S : (ℝ → ℝ) → (ℝ → ℝ)}
    (hS : IsTranslationEquivariantOp S) (u : ℝ → ℝ) (k : ℤ)
    (hper : Function.Periodic (S u) 1) (h : ℝ) :
    fourierProjCoeff k (S (fun y ↦ u (y - h))) =
      Complex.exp (-2 * Real.pi * Complex.I * k * h) * fourierProjCoeff k (S u) := by
  have heq : S (fun y ↦ u (y - h)) = fun x ↦ S u (x - h) := funext (hS u h)
  rw [heq]
  exact fourierProjCoeff_shift k hper h

/-- Under a translation-equivariant operator `S`, the `k`-th Fourier mode of `S(u(· - h))` moves
on a circle of constant radius `‖\widehat{S(u)}(k)‖` for all shifts `h`. -/
theorem norm_fourierProjCoeff_translationEquivariant {S : (ℝ → ℝ) → (ℝ → ℝ)}
    (hS : IsTranslationEquivariantOp S) (u : ℝ → ℝ) (k : ℤ)
    (hper : Function.Periodic (S u) 1) (h : ℝ) :
    ‖fourierProjCoeff k (S (fun y ↦ u (y - h)))‖ = ‖fourierProjCoeff k (S u)‖ := by
  rw [fourierProjCoeff_translationEquivariant hS u k hper h, norm_mul]
  have hnorm : ‖Complex.exp (-2 * Real.pi * Complex.I * k * h)‖ = 1 := by
    have hrw : (-2 * (Real.pi : ℂ) * Complex.I * k * h) =
        ((-2 * Real.pi * k * h : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrw, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, one_mul]

/-- The `k`-th Fourier projection error is bounded by the `L¹([0, 1])` discrepancy between an
approximator `Ψ` and the target profile `v`. -/
theorem norm_fourierProjCoeff_sub_le_l1 (k : ℤ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : Continuous v₁) (hv₂ : Continuous v₂) :
    ‖fourierProjCoeff k v₁ - fourierProjCoeff k v₂‖ ≤
      ∫ x in (0 : ℝ)..1, |v₁ x - v₂ x| := by
  unfold fourierProjCoeff
  have hint₁ : IntervalIntegrable
      (fun x : ℝ ↦ (v₁ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * x)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint₂ : IntervalIntegrable
      (fun x : ℝ ↦ (v₂ x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * k * x)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hint₁ hint₂]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    ((hv₁.sub hv₂).abs.intervalIntegrable _ _)
  filter_upwards with x _
  rw [← sub_mul, norm_mul]
  have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * k * x)‖ = 1 := by
    have hrw : (-2 * (Real.pi : ℂ) * Complex.I * k * x) =
        ((-2 * Real.pi * k * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrw, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-! ### 3. SI §2.3.2: Toy Model 2 Map and Probability Laws -/

/-- **Toy Model 2 oscillatory map**: for wavenumber `k : ℕ` and shift `h ∈ [0, 1]`,
`S^{(k)}(h) = (cos(2π k h), sin(2π k h)) ∈ S¹ ⊂ ℝ²`. -/
def circleOscillatoryS (k : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toy2CircleVec (2 * Real.pi * k * h)

theorem circleOscillatoryS_def (k : ℕ) (h : ℝ) :
    circleOscillatoryS k h =
      toy2Vec (Real.cos (2 * Real.pi * k * h)) (Real.sin (2 * Real.pi * k * h)) := by rfl

@[simp]
theorem norm_circleOscillatoryS (k : ℕ) (h : ℝ) : ‖circleOscillatoryS k h‖ = 1 :=
  norm_toy2CircleVec _

theorem circleOscillatoryS_mem_sphere (k : ℕ) (h : ℝ) :
    circleOscillatoryS k h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  toy2CircleVec_mem_sphere _

@[fun_prop]
theorem continuous_circleOscillatoryS (k : ℕ) : Continuous (circleOscillatoryS k) :=
  continuous_toy2CircleVec.comp (by fun_prop)

theorem circleOscillatoryS_periodic_one (k : ℕ) :
    Function.Periodic (circleOscillatoryS k) 1 := fun h ↦ by
  ext i
  have h1 : 2 * Real.pi * (k : ℝ) * (h + 1) = 2 * Real.pi * k * h + k * (2 * Real.pi) := by ring
  fin_cases i
  · simp [circleOscillatoryS_def, h1, Real.cos_add_nat_mul_two_pi]
  · simp [circleOscillatoryS_def, h1, Real.sin_add_nat_mul_two_pi]

theorem circleOscillatoryS_shift_nat_div {k : ℕ} (hk : 0 < k) (m : ℕ) (t : ℝ) :
    circleOscillatoryS k (((m : ℝ) + t) / k) = circleOscillatoryS 1 t := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have harg : 2 * Real.pi * (k : ℝ) * (((m : ℝ) + t) / k) =
      2 * Real.pi * (1 : ℕ) * t + m * (2 * Real.pi) := by
    push_cast; field_simp; ring
  ext i
  fin_cases i
  · simp [circleOscillatoryS_def, harg, Real.cos_add_nat_mul_two_pi]
  · simp [circleOscillatoryS_def, harg, Real.sin_add_nat_mul_two_pi]

/-- Uniform input probability measure `\bar{\mu} = \mathcal{U}([0, 1])` on `[0, 1]`. -/
def toy2InputMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem toy2InputMeasure_def :
    toy2InputMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

instance isProbabilityMeasure_toy2InputMeasure : IsProbabilityMeasure toy2InputMeasure where
  measure_univ := by simp [toy2InputMeasure, Real.volume_Icc]

/-- Uniform perturbation probability measure
`\mathcal{U}([-\tilde{\epsilon}, \tilde{\epsilon}])`. -/
def toy2PerturbMeasure (ε_tilde : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 * ε_tilde)⁻¹ • volume.restrict (Set.Icc (-ε_tilde) ε_tilde)

theorem isProbabilityMeasure_toy2PerturbMeasure {ε_tilde : ℝ} (hε : 0 < ε_tilde) :
    IsProbabilityMeasure (toy2PerturbMeasure ε_tilde) where
  measure_univ := by
    rw [toy2PerturbMeasure, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
      sub_neg_eq_add, two_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- Uniform probability measure `\mathcal{U}(\mathbb{S}^1)` on the unit circle in
`EuclideanSpace ℝ (Fin 2)`, defined as the pushforward of `\mathcal{U}([0, 1])` under
`t ↦ (cos(2π t), sin(2π t))`. -/
def toy2CircleMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  toy2InputMeasure.map (circleOscillatoryS 1)

theorem toy2CircleMeasure_def :
    toy2CircleMeasure = toy2InputMeasure.map (circleOscillatoryS 1) := by rfl

instance isProbabilityMeasure_toy2CircleMeasure : IsProbabilityMeasure toy2CircleMeasure := by
  rw [toy2CircleMeasure]; infer_instance

/-- Empirical joint law `\mu^{(k)}` of `(S^{(k)}(h), h)` under `h ~ \mathcal{U}([0, 1])`. -/
def toy2EmpiricalJointLaw (k : ℕ) : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  toy2InputMeasure.map (fun h ↦ (circleOscillatoryS k h, h))

theorem toy2EmpiricalJointLaw_def (k : ℕ) :
    toy2EmpiricalJointLaw k =
      toy2InputMeasure.map (fun h ↦ (circleOscillatoryS k h, h)) := by rfl

instance isProbabilityMeasure_toy2EmpiricalJointLaw (k : ℕ) :
    IsProbabilityMeasure (toy2EmpiricalJointLaw k) := by
  rw [toy2EmpiricalJointLaw]; infer_instance

/-- Perturbed conditional law `\nu^{(k)}(\cdot \mid h)` of `S^{(k)}(h + \delta h)` under
`\delta h ~ \mathcal{U}([-\tilde{\epsilon}, \tilde{\epsilon}])`. -/
def toy2PerturbedCondLaw (k : ℕ) (ε_tilde h : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (toy2PerturbMeasure ε_tilde).map (fun δh ↦ circleOscillatoryS k (h + δh))

theorem isProbabilityMeasure_toy2PerturbedCondLaw (k : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    (h : ℝ) : IsProbabilityMeasure (toy2PerturbedCondLaw k ε_tilde h) := by
  have := isProbabilityMeasure_toy2PerturbMeasure hε
  rw [toy2PerturbedCondLaw]; infer_instance

/-- Perturbed joint law `\tilde{\mu}^{(k)}` of `(S^{(k)}(h + \epsilon), h)` under
`(h, \epsilon) ~ \mathcal{U}([0, 1]) \otimes \mathcal{U}([-\tilde{\epsilon}, \tilde{\epsilon}])`. -/
def toy2PerturbedJointLaw (k : ℕ) (ε_tilde : ℝ) : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (toy2InputMeasure.prod (toy2PerturbMeasure ε_tilde)).map
    (fun p : ℝ × ℝ ↦ (circleOscillatoryS k (p.1 + p.2), p.1))

/-- Statistical weak limit joint law
`\mu = \mathcal{U}(\mathbb{S}^1) \otimes \mathcal{U}([0, 1])`. -/
def toy2LimitJointLaw : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  toy2CircleMeasure.prod toy2InputMeasure

theorem toy2LimitJointLaw_def :
    toy2LimitJointLaw = toy2CircleMeasure.prod toy2InputMeasure := by rfl

instance isProbabilityMeasure_toy2LimitJointLaw : IsProbabilityMeasure toy2LimitJointLaw :=
  Measure.prod.instIsProbabilityMeasure _ _

theorem integral_toy2InputMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ h, f h ∂toy2InputMeasure = ∫ h in (0 : ℝ)..1, f h := by
  rw [toy2InputMeasure, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

theorem integral_toy2CircleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) :
    ∫ u, f u ∂toy2CircleMeasure = ∫ t in (0 : ℝ)..1, f (circleOscillatoryS 1 t) := by
  rw [toy2CircleMeasure,
    integral_map (continuous_circleOscillatoryS 1).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_toy2InputMeasure]

/-- On each period `[m / k, (m + 1) / k]` (`k > 0`), the integral of `f (S^{(k)}(h))` is
`(1 / k) • ∫ u, f u ∂\mathcal{U}(\mathbb{S}^1)`. -/
theorem integral_circleOscillatoryS_period_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (hk : 0 < k) (m : ℕ)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) :
    ∫ h in ((m : ℝ) / k)..(((m + 1 : ℕ) : ℝ) / k), f (circleOscillatoryS k h) =
      (1 / (k : ℝ)) • ∫ u, f u ∂toy2CircleMeasure := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [integral_toy2CircleMeasure hf]
  have hcongr : (∫ h in ((m : ℝ) / k)..(((m + 1 : ℕ) : ℝ) / k), f (circleOscillatoryS k h)) =
      ∫ h in ((m : ℝ) / k)..(((m + 1 : ℕ) : ℝ) / k), f (circleOscillatoryS 1 ((k : ℝ) * h)) := by
    refine intervalIntegral.integral_congr fun h _ ↦ ?_
    simp [circleOscillatoryS, mul_assoc]
  rw [hcongr, intervalIntegral.integral_comp_mul_left (fun t ↦ f (circleOscillatoryS 1 t)) hk_ne,
    mul_div_cancel₀ _ hk_ne, mul_div_cancel₀ _ hk_ne, one_div]
  congr 1
  have hper : Function.Periodic (fun t ↦ f (circleOscillatoryS 1 t)) 1 :=
    fun t ↦ congrArg f (circleOscillatoryS_periodic_one 1 t)
  have hshift := hper.intervalIntegral_add_eq (m : ℝ) 0
  push_cast at hshift ⊢
  rwa [zero_add] at hshift

/-- Period invariance of the `k`-th circular oscillatory map: for any `k > 0` and any continuous
function `f : EuclideanSpace ℝ (Fin 2) → E`,
`∫ h in 0..1, f (S^{(k)}(h)) = ∫ u, f u ∂\mathcal{U}(\mathbb{S}^1)`. -/
theorem integral_circleOscillatoryS_eq_toy2CircleMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} (hk : 0 < k)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) :
    ∫ h in (0 : ℝ)..1, f (circleOscillatoryS k h) = ∫ u, f u ∂toy2CircleMeasure := by
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun h ↦ f (circleOscillatoryS k h)) volume a b :=
    fun a b ↦ (hf.comp (continuous_circleOscillatoryS k)).intervalIntegrable a b
  have hsum := (intervalIntegral.sum_integral_adjacent_intervals
    (a := fun m : ℕ ↦ (m : ℝ) / k) (n := k) (fun m _ ↦ hint _ _)).symm
  simp only [Nat.cast_zero, zero_div, div_self hk_ne] at hsum
  rw [hsum, Finset.sum_congr rfl (fun m _ ↦ integral_circleOscillatoryS_period_eq hk m hf),
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_one_div_cancel hk_ne, one_smul]

/-- Angular integral representation of `toy2CircleMeasure` over `[-π, π]`. -/
theorem integral_toy2CircleMeasure_eq_angular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) :
    ∫ u, f u ∂toy2CircleMeasure =
      (2 * Real.pi)⁻¹ • ∫ θ in -Real.pi..Real.pi, f (toy2CircleVec θ) := by
  rw [integral_toy2CircleMeasure hf]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_left (fun θ ↦ f (toy2CircleVec θ))
    hpi (a := (0 : ℝ)) (b := 1)
  have h1 : ∫ t in (0 : ℝ)..1, f (circleOscillatoryS 1 t) =
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), f (toy2CircleVec θ) := by
    simpa [circleOscillatoryS, mul_one, mul_zero] using hcomp
  rw [h1]
  congr 1
  have hper : Function.Periodic (fun θ ↦ f (toy2CircleVec θ)) (2 * Real.pi) :=
    fun θ ↦ congrArg f (toy2CircleVec_periodic θ)
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show (-Real.pi) + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  exact hshift.symm

/-! ### 4. SI Proposition 2.7 (`prop:toy2-det`): Deterministic Models Collapse to Zero -/

/-- Deterministic `L²([0, 1]; ℝ²)` loss functional
`\mathcal{J}_{\mathrm{det}}^{(k)}(\Psi) = ∫_0^1 ‖\Psi(h) - S^{(k)}(h)‖² dh`. -/
def toy2DetLoss (k : ℕ) (Ψ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ h in (0 : ℝ)..1, ‖Ψ h - circleOscillatoryS k h‖ ^ 2

theorem toy2DetLoss_def (k : ℕ) (Ψ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    toy2DetLoss k Ψ = ∫ h in (0 : ℝ)..1, ‖Ψ h - circleOscillatoryS k h‖ ^ 2 := by rfl

theorem toy2DetLoss_nonneg (k : ℕ) (Ψ : ℝ → EuclideanSpace ℝ (Fin 2)) : 0 ≤ toy2DetLoss k Ψ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _

/-- Unconstrained `L²`-optimal estimator `\Psi_{\mathrm{opt}}^{(k)}(h) = S^{(k)}(h)`. -/
def toy2UnconstrainedDetOpt (k : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin 2) := circleOscillatoryS k h

@[simp]
theorem toy2UnconstrainedDetOpt_apply (k : ℕ) (h : ℝ) :
    toy2UnconstrainedDetOpt k h = circleOscillatoryS k h := by rfl

@[simp]
theorem toy2DetLoss_unconstrainedDetOpt (k : ℕ) :
    toy2DetLoss k (toy2UnconstrainedDetOpt k) = 0 := by simp [toy2DetLoss, toy2UnconstrainedDetOpt]

/-- Perturbed `L²`-optimal deterministic estimator
`\tilde{\Psi}^{(k)}(h) = \mathbb{E}_{\delta h}[S^{(k)}(h + \delta h)]`. -/
def toy2PerturbedDetOpt (k : ℕ) (ε_tilde h : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (2 * ε_tilde)⁻¹ • ∫ δh in (-ε_tilde)..ε_tilde, circleOscillatoryS k (h + δh)

/-- Exact sinc formula for the perturbed deterministic estimator:
`\tilde{\Psi}^{(k)}(h) =
  \frac{\sin(2\pi k \tilde{\epsilon})}{2\pi k \tilde{\epsilon}} S^{(k)}(h)`. -/
theorem toy2PerturbedDetOpt_eq_sinc {k : ℕ} (hk : 0 < k) {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    (h : ℝ) :
    toy2PerturbedDetOpt k ε_tilde h =
      (Real.sin (2 * Real.pi * k * ε_tilde) / (2 * Real.pi * k * ε_tilde)) •
        circleOscillatoryS k h := by
  unfold toy2PerturbedDetOpt
  set ω : ℝ := 2 * Real.pi * k
  have hω_ne : ω ≠ 0 := by positivity
  have hε_ne : ε_tilde ≠ 0 := hε.ne'
  have hint_cos :
      IntervalIntegrable (fun δh : ℝ ↦ Real.cos (ω * (h + δh))) volume (-ε_tilde) ε_tilde :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_sin :
      IntervalIntegrable (fun δh : ℝ ↦ Real.sin (ω * (h + δh))) volume (-ε_tilde) ε_tilde :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hvec : (∫ δh in (-ε_tilde)..ε_tilde, circleOscillatoryS k (h + δh)) =
      toy2Vec (∫ δh in (-ε_tilde)..ε_tilde, Real.cos (ω * (h + δh)))
        (∫ δh in (-ε_tilde)..ε_tilde, Real.sin (ω * (h + δh))) := by
    simpa [circleOscillatoryS_def, ω, mul_assoc] using intervalIntegral_toy2Vec hint_cos hint_sin
  have hlin : ∀ x : ℝ, HasDerivAt (fun δh : ℝ ↦ ω * (h + δh)) ω x := fun x ↦ by
    simpa using ((hasDerivAt_id x).const_add h).const_mul ω
  have hcos_eval : (∫ δh in (-ε_tilde)..ε_tilde, Real.cos (ω * (h + δh))) =
      2 * Real.sin (ω * ε_tilde) / ω * Real.cos (ω * h) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
      convert ((hlin x).sin.div_const ω) using 1; field_simp) hint_cos, ← sub_div,
      show ω * (h + ε_tilde) = ω * h + ω * ε_tilde by ring,
      show ω * (h + -ε_tilde) = ω * h - ω * ε_tilde by ring, Real.sin_add, Real.sin_sub]
    ring
  have hsin_eval : (∫ δh in (-ε_tilde)..ε_tilde, Real.sin (ω * (h + δh))) =
      2 * Real.sin (ω * ε_tilde) / ω * Real.sin (ω * h) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
      convert ((hlin x).cos.neg.div_const ω) using 1; field_simp) hint_sin, ← sub_div,
      Pi.neg_apply, Pi.neg_apply,
      show ω * (h + ε_tilde) = ω * h + ω * ε_tilde by ring,
      show ω * (h + -ε_tilde) = ω * h - ω * ε_tilde by ring, Real.cos_add, Real.cos_sub]
    ring
  rw [hvec, hcos_eval, hsin_eval, toy2Vec_smul, smul_smul, ← circleOscillatoryS_def]
  congr 1; dsimp only [ω]; field_simp

/-- Pointwise Euclidean norm of `\tilde{\Psi}^{(k)}(h)` and explicit `1 / (2π k \tilde{\epsilon})`
decay bound. -/
theorem norm_toy2PerturbedDetOpt_le {k : ℕ} (hk : 0 < k) {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    (h : ℝ) :
    ‖toy2PerturbedDetOpt k ε_tilde h‖ ≤ 1 / (2 * Real.pi * k * ε_tilde) := by
  rw [toy2PerturbedDetOpt_eq_sinc hk hε h, norm_smul, norm_circleOscillatoryS, mul_one,
    Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * (k : ℝ) * ε_tilde)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)

/-- Period-wise integral cancellation: on each period `[m/k, (m+1)/k]`, `S^{(k)}` integrates
to `0`. -/
private theorem integral_circleOscillatoryS_period {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k), circleOscillatoryS k h = 0 := by
  set ω : ℝ := 2 * Real.pi * k
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hω_ne : ω ≠ 0 := by positivity
  have hint_cos : IntervalIntegrable (fun h : ℝ ↦ Real.cos (ω * h)) volume
      ((m : ℝ) / k) (((m : ℝ) + 1) / k) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_sin : IntervalIntegrable (fun h : ℝ ↦ Real.sin (ω * h)) volume
      ((m : ℝ) / k) (((m : ℝ) + 1) / k) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hvec : (∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k), circleOscillatoryS k h) =
      toy2Vec (∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k), Real.cos (ω * h))
        (∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k), Real.sin (ω * h)) := by
    simpa [circleOscillatoryS_def, ω, mul_assoc] using intervalIntegral_toy2Vec hint_cos hint_sin
  have harg : ω * (((m : ℝ) + 1) / k) = ω * ((m : ℝ) / k) + 2 * Real.pi := by
    dsimp only [ω]; field_simp
  have hlin : ∀ x : ℝ, HasDerivAt (fun h : ℝ ↦ ω * h) ω x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_mul ω
  have hcos : (∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k), Real.cos (ω * h)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
      convert (hlin x).sin.div_const ω using 1; field_simp) hint_cos, harg,
      Real.sin_add_two_pi, sub_self]
  have hsin : (∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k), Real.sin (ω * h)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
      convert (hlin x).cos.neg.div_const ω using 1; field_simp) hint_sin,
      Pi.neg_apply, Pi.neg_apply, harg, Real.cos_add_two_pi, sub_self]
  rw [hvec, hcos, hsin, toy2Vec_zero_zero]

/-- Oscillatory inner-product decay for `L*`-Lipschitz functions against `S^{(k)}`:
`|∫_0^1 ⟪Ψ(h), S^{(k)}(h)⟫ dh| ≤ L* / k`. -/
theorem abs_integral_inner_circleOscillatoryS_le {k : ℕ} (hk : 0 < k) {L_star : ℝ≥0}
    {Ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hΨ : LipschitzWith L_star Ψ) :
    |∫ h in (0 : ℝ)..1, ⟪Ψ h, circleOscillatoryS k h⟫| ≤ (L_star : ℝ) / k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun h ↦ ⟪Ψ h, circleOscillatoryS k h⟫) volume a b :=
    fun a b ↦ (hΨ.continuous.inner (continuous_circleOscillatoryS k)).intervalIntegrable a b
  have hsum := (intervalIntegral.sum_integral_adjacent_intervals
    (a := fun m : ℕ ↦ (m : ℝ) / k) (n := k) (fun m _ ↦ hint _ _)).symm
  simp only [Nat.cast_zero, zero_div, div_self hk_ne] at hsum
  rw [hsum]
  have hperiod : ∀ m ∈ Finset.range k,
      |∫ h in ((m : ℝ) / k)..(((m + 1 : ℕ) : ℝ) / k), ⟪Ψ h, circleOscillatoryS k h⟫| ≤
        (L_star : ℝ) / (k : ℝ) ^ 2 := by
    intro m _
    push_cast
    let L_m : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (Ψ ((m : ℝ) / k))
    have hzero : ∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k),
        ⟪Ψ ((m : ℝ) / k), circleOscillatoryS k h⟫ = 0 := by
      change ∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k), L_m (circleOscillatoryS k h) = 0
      rw [L_m.intervalIntegral_comp_comm ((continuous_circleOscillatoryS k).intervalIntegrable _ _),
        integral_circleOscillatoryS_period hk m, map_zero]
    have hsub : (∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k), ⟪Ψ h, circleOscillatoryS k h⟫) =
        ∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k),
          ⟪Ψ h - Ψ ((m : ℝ) / k), circleOscillatoryS k h⟫ := by
      rw [← sub_zero (∫ h in ((m : ℝ) / k)..(((m : ℝ) + 1) / k), ⟪Ψ h, circleOscillatoryS k h⟫),
        ← hzero, ← intervalIntegral.integral_sub (hint _ _)
          ((continuous_const.inner (continuous_circleOscillatoryS k)).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun h _ ↦ ?_
      rw [inner_sub_left]
    rw [hsub]
    have hle : ((m : ℝ) / k) ≤ ((m : ℝ) + 1) / k := by
      rw [div_le_div_iff_of_pos_right hk_pos]; linarith
    have hbound : ∀ h ∈ Set.Ioc ((m : ℝ) / k) (((m : ℝ) + 1) / k),
        ‖⟪Ψ h - Ψ ((m : ℝ) / k), circleOscillatoryS k h⟫‖ ≤ (L_star : ℝ) / k := by
      intro h hh
      rw [Real.norm_eq_abs]
      calc
        |⟪Ψ h - Ψ ((m : ℝ) / k), circleOscillatoryS k h⟫|
            ≤ ‖Ψ h - Ψ ((m : ℝ) / k)‖ * ‖circleOscillatoryS k h‖ := abs_real_inner_le_norm _ _
        _ = ‖Ψ h - Ψ ((m : ℝ) / k)‖ := by rw [norm_circleOscillatoryS, mul_one]
        _ ≤ (L_star : ℝ) * ‖h - (m : ℝ) / k‖ := by
            simpa [dist_eq_norm] using hΨ.dist_le_mul h ((m : ℝ) / k)
        _ ≤ (L_star : ℝ) * (1 / k) := by
            gcongr
            rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hh.1])]
            have : h - (m : ℝ) / k ≤ ((m : ℝ) + 1) / k - (m : ℝ) / k := by linarith [hh.2]
            refine this.trans_eq (by ring)
        _ = (L_star : ℝ) / k := by ring
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le hle
      (ae_of_all _ hbound)
      (intervalIntegrable_const : IntervalIntegrable _ volume _ _)
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul] at hint_norm
    refine hint_norm.trans_eq ?_
    field_simp
    ring
  calc
    |∑ m ∈ Finset.range k,
        ∫ h in ((m : ℝ) / k)..(((m + 1 : ℕ) : ℝ) / k), ⟪Ψ h, circleOscillatoryS k h⟫|
        ≤ ∑ m ∈ Finset.range k,
            |∫ h in ((m : ℝ) / k)..(((m + 1 : ℕ) : ℝ) / k), ⟪Ψ h, circleOscillatoryS k h⟫| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.range k, (L_star : ℝ) / (k : ℝ) ^ 2 := Finset.sum_le_sum hperiod
    _ = (L_star : ℝ) / k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- Predicate characterizing an `L*`-Lipschitz constrained minimizer of `toy2DetLoss k`. -/
def IsToy2ConstrainedDetMinimizer (k : ℕ) (L_star : ℝ≥0)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  LipschitzWith L_star Ψ ∧
    ∀ Φ : ℝ → EuclideanSpace ℝ (Fin 2), LipschitzWith L_star Φ → toy2DetLoss k Ψ ≤ toy2DetLoss k Φ

@[simp]
theorem isToy2ConstrainedDetMinimizer_iff (k : ℕ) (L_star : ℝ≥0)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsToy2ConstrainedDetMinimizer k L_star Ψ ↔
      LipschitzWith L_star Ψ ∧ ∀ Φ : ℝ → EuclideanSpace ℝ (Fin 2),
        LipschitzWith L_star Φ → toy2DetLoss k Ψ ≤ toy2DetLoss k Φ := by rfl

/-- Explicit `O(L* / k)` energy bound for any `L*`-Lipschitz constrained minimizer of
`\mathcal{J}_{\mathrm{det}}^{(k)}`. -/
theorem toy2_constrainedDetMinimizer_l2_le {k : ℕ} (hk : 0 < k) {L_star : ℝ≥0}
    {Ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hΨ : IsToy2ConstrainedDetMinimizer k L_star Ψ) :
    ∫ h in (0 : ℝ)..1, ‖Ψ h‖ ^ 2 ≤ 2 * (L_star : ℝ) / k := by
  have hcmp := hΨ.2 (fun _ ↦ 0) ((LipschitzWith.const 0).weaken (zero_le : 0 ≤ L_star))
  unfold toy2DetLoss at hcmp
  have h0 :
      (∫ h in (0 : ℝ)..1, ‖(0 : EuclideanSpace ℝ (Fin 2)) - circleOscillatoryS k h‖ ^ 2) = 1 := by
    simp [norm_circleOscillatoryS]
  rw [h0] at hcmp
  have hint_Ψ : IntervalIntegrable (fun h ↦ ‖Ψ h‖ ^ 2) volume 0 1 :=
    (hΨ.1.continuous.norm.pow 2).intervalIntegrable 0 1
  have hint_inner : IntervalIntegrable (fun h : ℝ ↦ 2 * ⟪Ψ h, circleOscillatoryS k h⟫) volume 0 1 :=
    ((continuous_const : Continuous fun _ : ℝ ↦ (2 : ℝ)).mul
      (hΨ.1.continuous.inner (continuous_circleOscillatoryS k))).intervalIntegrable 0 1
  have hexpand : (∫ h in (0 : ℝ)..1, ‖Ψ h - circleOscillatoryS k h‖ ^ 2) =
      (∫ h in (0 : ℝ)..1, ‖Ψ h‖ ^ 2) -
        2 * (∫ h in (0 : ℝ)..1, ⟪Ψ h, circleOscillatoryS k h⟫) + 1 := by
    have hpt : ∀ h : ℝ, ‖Ψ h - circleOscillatoryS k h‖ ^ 2 =
        (‖Ψ h‖ ^ 2 - 2 * ⟪Ψ h, circleOscillatoryS k h⟫) + 1 := fun h ↦ by
      rw [norm_sub_sq_real, norm_circleOscillatoryS, one_pow]
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hint_Ψ.sub hint_inner) intervalIntegrable_const,
      intervalIntegral.integral_sub hint_Ψ hint_inner, intervalIntegral.integral_const_mul]
    simp
  rw [hexpand] at hcmp
  have habs := abs_integral_inner_circleOscillatoryS_le hk hΨ.1
  rw [mul_div_assoc]
  linarith [le_abs_self (∫ h in (0 : ℝ)..1, ⟪Ψ h, circleOscillatoryS k h⟫)]

/-- **SI Proposition 2.7 (`prop:toy2-det`)**: For any fixed Lipschitz bound `L*` and perturbation
scale `\tilde{\epsilon} > 0`, both the constrained deterministic minimizers `Ψ^{(k)}` and the
perturbed deterministic minimizers `\tilde{\Psi}^{(k)}` collapse to `0` in `L²([0, 1]; ℝ²)` as
`k → ∞`, and their mutual `L²` distance converges to `0`. -/
theorem prop_toy2_det (L_star : ℝ≥0) {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    (Ψ : ℕ → ℝ → EuclideanSpace ℝ (Fin 2))
    (hΨ : ∀ k : ℕ, 0 < k → IsToy2ConstrainedDetMinimizer k L_star (Ψ k)) :
    Tendsto (fun k : ℕ ↦ ∫ h in (0 : ℝ)..1, ‖Ψ k h‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ∫ h in (0 : ℝ)..1, ‖toy2PerturbedDetOpt k ε_tilde h‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ ∫ h in (0 : ℝ)..1, ‖Ψ k h - toy2PerturbedDetOpt k ε_tilde h‖ ^ 2)
        atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ ↦ ∫ h in (0 : ℝ)..1, ‖Ψ k h‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun k _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun h _ ↦ sq_nonneg _⟩)
      (eventually_atTop.mpr ⟨1, fun k hk ↦ toy2_constrainedDetMinimizer_l2_le hk (hΨ k hk)⟩) ?_
    simpa using (tendsto_const_nhds (x := 2 * (L_star : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have hcont_pert : ∀ k : ℕ, 0 < k → Continuous (fun h ↦ toy2PerturbedDetOpt k ε_tilde h) := by
    intro k hk
    have heq : (fun h ↦ toy2PerturbedDetOpt k ε_tilde h) =
        fun h ↦ (Real.sin (2 * Real.pi * k * ε_tilde) / (2 * Real.pi * k * ε_tilde)) •
          circleOscillatoryS k h := funext (toy2PerturbedDetOpt_eq_sinc hk hε)
    rw [heq]
    exact (continuous_const : Continuous fun _ : ℝ ↦
      Real.sin (2 * Real.pi * k * ε_tilde) / (2 * Real.pi * k * ε_tilde)).smul
      (continuous_circleOscillatoryS k)
  have h2 : Tendsto (fun k : ℕ ↦ ∫ h in (0 : ℝ)..1, ‖toy2PerturbedDetOpt k ε_tilde h‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun k : ℕ ↦ (1 / (2 * Real.pi * (k : ℝ) * ε_tilde)) ^ 2)
      (eventually_atTop.mpr ⟨1, fun k _ ↦
        intervalIntegral.integral_nonneg zero_le_one fun h _ ↦ sq_nonneg _⟩)
      (eventually_atTop.mpr ⟨1, fun k (hk : 1 ≤ k) ↦ ?_⟩) ?_
    · refine (intervalIntegral.integral_mono_on zero_le_one
        (((hcont_pert k hk).norm.pow 2).intervalIntegrable 0 1)
        intervalIntegrable_const fun h _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_toy2PerturbedDetOpt_le hk hε h) 2).trans_eq ?_
      simp
    · have hinv : Tendsto (fun k : ℕ ↦ 1 / (2 * Real.pi * (k : ℝ) * ε_tilde)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun k : ℕ ↦ (2 * Real.pi * ε_tilde) * (k : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
        exact ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hlin).congr fun k ↦ by ring
      simpa using hinv.pow 2
  refine ⟨h1, h2, ?_⟩
  refine squeeze_zero'
    (g := fun k : ℕ ↦ 2 * (∫ h in (0 : ℝ)..1, ‖Ψ k h‖ ^ 2) +
      2 * (∫ h in (0 : ℝ)..1, ‖toy2PerturbedDetOpt k ε_tilde h‖ ^ 2))
    (eventually_atTop.mpr ⟨1, fun k _ ↦
      intervalIntegral.integral_nonneg zero_le_one fun h _ ↦ sq_nonneg _⟩)
    (eventually_atTop.mpr ⟨1, fun k (hk : 1 ≤ k) ↦ ?_⟩)
    (by simpa using (h1.const_mul 2).add (h2.const_mul 2))
  have hint1 : IntervalIntegrable (fun h ↦ ‖Ψ k h‖ ^ 2) volume 0 1 :=
    ((hΨ k hk).1.continuous.norm.pow 2).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun h ↦ ‖toy2PerturbedDetOpt k ε_tilde h‖ ^ 2) volume 0 1 :=
    (((hcont_pert k hk).norm.pow 2).intervalIntegrable 0 1)
  have hint_sub : IntervalIntegrable (fun h ↦ ‖Ψ k h - toy2PerturbedDetOpt k ε_tilde h‖ ^ 2)
      volume 0 1 :=
    ((((hΨ k hk).1.continuous.sub (hcont_pert k hk)).norm.pow 2).intervalIntegrable 0 1)
  calc
    (∫ h in (0 : ℝ)..1, ‖Ψ k h - toy2PerturbedDetOpt k ε_tilde h‖ ^ 2)
        ≤ ∫ h in (0 : ℝ)..1, (2 * ‖Ψ k h‖ ^ 2 + 2 * ‖toy2PerturbedDetOpt k ε_tilde h‖ ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one hint_sub
            ((hint1.const_mul 2).add (hint2.const_mul 2)) fun h _ ↦ ?_
          have htri := norm_sub_le (Ψ k h) (toy2PerturbedDetOpt k ε_tilde h)
          nlinarith [norm_nonneg (Ψ k h - toy2PerturbedDetOpt k ε_tilde h),
            sq_nonneg (‖Ψ k h‖ - ‖toy2PerturbedDetOpt k ε_tilde h‖)]
    _ = 2 * (∫ h in (0 : ℝ)..1, ‖Ψ k h‖ ^ 2) +
          2 * (∫ h in (0 : ℝ)..1, ‖toy2PerturbedDetOpt k ε_tilde h‖ ^ 2) := by
          rw [intervalIntegral.integral_add (hint1.const_mul 2) (hint2.const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-! ### 5. SI Lemma 2.20 (`lem:sandwich2`) & Lemma 2.21 (`lem:tm2`): Perturbed Measure Sandwich -/

theorem integral_toy2PerturbedCondLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Continuous f) :
    ∫ u, f u ∂(toy2PerturbedCondLaw k ε_tilde h) =
      (2 * ε_tilde)⁻¹ • ∫ δh in (-ε_tilde)..ε_tilde, f (circleOscillatoryS k (h + δh)) := by
  have hmeas : Measurable (fun δh : ℝ ↦ circleOscillatoryS k (h + δh)) :=
    ((continuous_circleOscillatoryS k).comp (continuous_const.add continuous_id)).measurable
  rw [toy2PerturbedCondLaw, integral_map hmeas.aemeasurable hf.aestronglyMeasurable,
    toy2PerturbMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

/-- Period-decomposition sandwich for any 1-periodic nonnegative integrable function `g : ℝ → ℝ`. -/
private theorem toy2_periodic_sandwich_intervalIntegral {k : ℕ} (hk : 0 < k) {ε_tilde : ℝ}
    (hε : 0 < ε_tilde) (h : ℝ) {g : ℝ → ℝ} (hg_per : Function.Periodic g 1)
    (hg_nonneg : ∀ t, 0 ≤ g t) (hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (hg_k_int : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ g ((k : ℝ) * x)) volume a b) :
    (1 - (1 / (2 * ε_tilde)) / k) * (∫ t in (0 : ℝ)..1, g t) ≤
        (2 * ε_tilde)⁻¹ * (∫ x in (h - ε_tilde)..(h + ε_tilde), g ((k : ℝ) * x)) ∧
      (2 * ε_tilde)⁻¹ * (∫ x in (h - ε_tilde)..(h + ε_tilde), g ((k : ℝ) * x)) ≤
        (1 + (1 / (2 * ε_tilde)) / k) * (∫ t in (0 : ℝ)..1, g t) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hperiod : ∀ (a : ℝ) (N : ℕ),
      ∫ x in a..(a + (N : ℝ) / k), g ((k : ℝ) * x) =
        ((N : ℝ) / k) * ∫ t in (0 : ℝ)..1, g t := by
    intro a N
    have hcomp := intervalIntegral.integral_comp_mul_left g hk_ne (a := a) (b := a + (N : ℝ) / k)
    rw [hcomp, smul_eq_mul]
    have hsum := (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun m : ℕ ↦ (k : ℝ) * a + (m : ℝ)) (n := N) (fun m _ ↦ hg_int _ _)).symm
    have hend : (k : ℝ) * (a + (N : ℝ) / k) = (k : ℝ) * a + (N : ℝ) := by field_simp
    simp only [Nat.cast_zero, add_zero, ← hend] at hsum
    rw [hsum]
    have hterm : ∀ m ∈ Finset.range N,
        (∫ t in ((k : ℝ) * a + (m : ℝ))..((k : ℝ) * a + ((m + 1 : ℕ) : ℝ)), g t) =
          ∫ t in (0 : ℝ)..1, g t := by
      intro m _
      have hrw : (k : ℝ) * a + ((m + 1 : ℕ) : ℝ) = ((k : ℝ) * a + (m : ℝ)) + 1 := by
        push_cast; ring
      rw [hrw]
      have hshift := hg_per.intervalIntegral_add_eq ((k : ℝ) * a + (m : ℝ)) 0
      rwa [zero_add] at hshift
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  set N : ℕ := ⌊2 * ε_tilde * (k : ℝ)⌋₊
  have hN_le : (N : ℝ) / k ≤ 2 * ε_tilde :=
    (div_le_iff₀ hk_pos).mpr (Nat.floor_le (by positivity))
  have hN_gt : 2 * ε_tilde < ((N + 1 : ℕ) : ℝ) / k := by
    rw [lt_div_iff₀ hk_pos]
    exact_mod_cast Nat.lt_floor_add_one (2 * ε_tilde * (k : ℝ))
  have hlow_int : (∫ x in (h - ε_tilde)..(h - ε_tilde + (N : ℝ) / k), g ((k : ℝ) * x)) ≤
      ∫ x in (h - ε_tilde)..(h + ε_tilde), g ((k : ℝ) * x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_k_int (h - ε_tilde) (h - ε_tilde + (N : ℝ) / k))
      (hg_k_int (h - ε_tilde + (N : ℝ) / k) (h + ε_tilde)), le_add_iff_nonneg_right]
    exact intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hg_nonneg _
  have hhigh_int : (∫ x in (h - ε_tilde)..(h + ε_tilde), g ((k : ℝ) * x)) ≤
      ∫ x in (h - ε_tilde)..(h - ε_tilde + ((N + 1 : ℕ) : ℝ) / k), g ((k : ℝ) * x) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_k_int (h - ε_tilde) (h + ε_tilde))
      (hg_k_int (h + ε_tilde) (h - ε_tilde + ((N + 1 : ℕ) : ℝ) / k)), le_add_iff_nonneg_right]
    exact intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hg_nonneg _
  rw [hperiod (h - ε_tilde) N] at hlow_int
  rw [hperiod (h - ε_tilde) (N + 1)] at hhigh_int
  have hI_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ hg_nonneg t
  have hcoeff_low : 1 - (1 / (2 * ε_tilde)) / k ≤ (2 * ε_tilde)⁻¹ * ((N : ℝ) / k) := by
    have h1 : 2 * ε_tilde * (k : ℝ) - 1 ≤ (N : ℝ) := by
      have := Nat.lt_floor_add_one (2 * ε_tilde * (k : ℝ)); linarith
    have h2 : (2 * ε_tilde * (k : ℝ) - 1) / (2 * ε_tilde * k) ≤ (N : ℝ) / (2 * ε_tilde * k) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : 1 - (1 / (2 * ε_tilde)) / (k : ℝ) =
        (2 * ε_tilde * (k : ℝ) - 1) / (2 * ε_tilde * k) := by field_simp
    have h4 : (N : ℝ) / (2 * ε_tilde * k) = (2 * ε_tilde)⁻¹ * ((N : ℝ) / k) := by field_simp
    linarith
  have hcoeff_high : (2 * ε_tilde)⁻¹ * (((N + 1 : ℕ) : ℝ) / k) ≤ 1 + (1 / (2 * ε_tilde)) / k := by
    push_cast
    have h1 : (N : ℝ) + 1 ≤ 2 * ε_tilde * (k : ℝ) + 1 := by
      linarith [Nat.floor_le (by positivity : 0 ≤ 2 * ε_tilde * (k : ℝ))]
    have h2 : ((N : ℝ) + 1) / (2 * ε_tilde * k) ≤
        (2 * ε_tilde * (k : ℝ) + 1) / (2 * ε_tilde * k) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : (2 * ε_tilde)⁻¹ * (((N : ℝ) + 1) / k) = ((N : ℝ) + 1) / (2 * ε_tilde * k) := by
      field_simp
    have h4 : (2 * ε_tilde * (k : ℝ) + 1) / (2 * ε_tilde * k) =
        1 + (1 / (2 * ε_tilde)) / (k : ℝ) := by field_simp
    linarith
  constructor
  · calc
      (1 - (1 / (2 * ε_tilde)) / k) * (∫ t in (0 : ℝ)..1, g t)
          ≤ ((2 * ε_tilde)⁻¹ * ((N : ℝ) / k)) * (∫ t in (0 : ℝ)..1, g t) :=
            mul_le_mul_of_nonneg_right hcoeff_low hI_nonneg
      _ = (2 * ε_tilde)⁻¹ * (((N : ℝ) / k) * (∫ t in (0 : ℝ)..1, g t)) := by ring
      _ ≤ (2 * ε_tilde)⁻¹ * ∫ x in (h - ε_tilde)..(h + ε_tilde), g ((k : ℝ) * x) :=
            mul_le_mul_of_nonneg_left hlow_int (by positivity)
  · calc
      (2 * ε_tilde)⁻¹ * ∫ x in (h - ε_tilde)..(h + ε_tilde), g ((k : ℝ) * x)
          ≤ (2 * ε_tilde)⁻¹ * ((((N + 1 : ℕ) : ℝ) / k) * (∫ t in (0 : ℝ)..1, g t)) :=
            mul_le_mul_of_nonneg_left hhigh_int (by positivity)
      _ = ((2 * ε_tilde)⁻¹ * (((N + 1 : ℕ) : ℝ) / k)) * (∫ t in (0 : ℝ)..1, g t) := by ring
      _ ≤ (1 + (1 / (2 * ε_tilde)) / k) * (∫ t in (0 : ℝ)..1, g t) :=
            mul_le_mul_of_nonneg_right hcoeff_high hI_nonneg

/-- **SI Lemma 2.20 (`lem:sandwich2`, expectation form)**: For any continuous nonnegative test
function `f : ℝ² → ℝ`, wavenumber `k ≥ 1`, perturbation scale `\tilde{\epsilon} > 0`, and shift
`h ∈ ℝ`, the perturbed conditional law `\nu^{(k)}(\cdot \mid h)` is sandwiched by the uniform
circle measure `\mathcal{U}(\mathbb{S}^1)` with constant `C = 1 / (2 \tilde{\epsilon})`. -/
theorem lem_sandwich2_integral {k : ℕ} (hk : 0 < k) {ε_tilde : ℝ} (hε : 0 < ε_tilde) (h : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) (hf_nonneg : ∀ u, 0 ≤ f u) :
    (1 - (1 / (2 * ε_tilde)) / k) * (∫ u, f u ∂toy2CircleMeasure) ≤
        (∫ u, f u ∂(toy2PerturbedCondLaw k ε_tilde h)) ∧
      (∫ u, f u ∂(toy2PerturbedCondLaw k ε_tilde h)) ≤
        (1 + (1 / (2 * ε_tilde)) / k) * (∫ u, f u ∂toy2CircleMeasure) := by
  rw [integral_toy2CircleMeasure hf, integral_toy2PerturbedCondLaw k hε h hf, smul_eq_mul]
  have hshift : (∫ δh in (-ε_tilde)..ε_tilde, f (circleOscillatoryS k (h + δh))) =
      ∫ x in (h - ε_tilde)..(h + ε_tilde), f (circleOscillatoryS 1 ((k : ℝ) * x)) := by
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun x ↦ f (circleOscillatoryS 1 ((k : ℝ) * x))) h (a := -ε_tilde) (b := ε_tilde)
    rw [show h + -ε_tilde = h - ε_tilde by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun δh _ ↦ ?_
    simp [circleOscillatoryS, mul_assoc]
  rw [hshift]
  exact toy2_periodic_sandwich_intervalIntegral hk hε h
    (fun t ↦ congrArg f (circleOscillatoryS_periodic_one 1 t))
    (fun t ↦ hf_nonneg _)
    (fun a b ↦ (hf.comp (continuous_circleOscillatoryS 1)).intervalIntegrable a b)
    (fun a b ↦ (hf.comp ((continuous_circleOscillatoryS 1).comp
      (continuous_const.mul continuous_id))).intervalIntegrable a b)

/-- Signed corollary of `lem_sandwich2_integral`: for any continuous `f : ℝ² → ℝ`,
`|∫ f d\nu^{(k)}(\cdot \mid h) - ∫ f d\mathcal{U}(\mathbb{S}^1)| ≤
 (2 \tilde{\epsilon} k)⁻¹ ∫ |f| d\mathcal{U}(\mathbb{S}^1)`. -/
theorem lem_sandwich2_abs_integral_sub_le {k : ℕ} (hk : 0 < k) {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    (h : ℝ) {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    |(∫ u, f u ∂(toy2PerturbedCondLaw k ε_tilde h)) - (∫ u, f u ∂toy2CircleMeasure)| ≤
      ((1 / (2 * ε_tilde)) / k) * ∫ u, |f u| ∂toy2CircleMeasure := by
  let f_pos : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ max (f u) 0
  let f_neg : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ max (-f u) 0
  have hf_pos_cont : Continuous f_pos := hf.max continuous_const
  have hf_neg_cont : Continuous f_neg := hf.neg.max continuous_const
  have hpos := lem_sandwich2_integral hk hε h hf_pos_cont (fun _ ↦ le_max_right _ _)
  have hneg := lem_sandwich2_integral hk hε h hf_neg_cont (fun _ ↦ le_max_right _ _)
  have hdecomp : ∀ u, f u = f_pos u - f_neg u := fun u ↦ by
    dsimp only [f_pos, f_neg]
    rcases le_total (f u) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
  have habs_decomp : ∀ u, |f u| = f_pos u + f_neg u := fun u ↦ by
    dsimp only [f_pos, f_neg]
    rcases le_total (f u) 0 with hle | hge
    · rw [abs_of_nonpos hle, max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_add]
    · rw [abs_of_nonneg hge, max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), add_zero]
  have hν_eq : ∫ u, f u ∂(toy2PerturbedCondLaw k ε_tilde h) =
      (∫ u, f_pos u ∂(toy2PerturbedCondLaw k ε_tilde h)) -
        (∫ u, f_neg u ∂(toy2PerturbedCondLaw k ε_tilde h)) := by
    rw [integral_toy2PerturbedCondLaw k hε h hf,
      integral_toy2PerturbedCondLaw k hε h hf_pos_cont,
      integral_toy2PerturbedCondLaw k hε h hf_neg_cont, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      ← mul_sub, ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun δh ↦
          f_pos (circleOscillatoryS k (h + δh))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun δh ↦
          f_neg (circleOscillatoryS k (h + δh))).intervalIntegrable _ _)]
    congr 1
    exact intervalIntegral.integral_congr fun δh _ ↦ hdecomp _
  have hμ_eq : ∫ u, f u ∂toy2CircleMeasure =
      (∫ u, f_pos u ∂toy2CircleMeasure) - (∫ u, f_neg u ∂toy2CircleMeasure) := by
    rw [integral_toy2CircleMeasure hf, integral_toy2CircleMeasure hf_pos_cont,
      integral_toy2CircleMeasure hf_neg_cont,
      ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t ↦ f_pos (circleOscillatoryS 1 t)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t ↦ f_neg (circleOscillatoryS 1 t)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ ↦ hdecomp _
  have hμ_abs : ∫ u, |f u| ∂toy2CircleMeasure =
      (∫ u, f_pos u ∂toy2CircleMeasure) + (∫ u, f_neg u ∂toy2CircleMeasure) := by
    rw [integral_toy2CircleMeasure hf.abs, integral_toy2CircleMeasure hf_pos_cont,
      integral_toy2CircleMeasure hf_neg_cont,
      ← intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t ↦ f_pos (circleOscillatoryS 1 t)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t ↦ f_neg (circleOscillatoryS 1 t)).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ ↦ habs_decomp _
  rw [hν_eq, hμ_eq, hμ_abs, abs_le]
  constructor <;> linarith [hpos.1, hpos.2, hneg.1, hneg.2]

/-- **SI Lemma 2.20 (`lem:sandwich2`, set measure form)**: On every measurable set `A ⊆ ℝ²`,
`(1 - C / k) \mathcal{U}(\mathbb{S}^1)(A) ≤ \nu^{(k)}(A \mid h) ≤
 (1 + C / k) \mathcal{U}(\mathbb{S}^1)(A)` with `C = 1 / (2 \tilde{\epsilon})`. -/
theorem lem_sandwich2 {k : ℕ} (hk : 0 < k) {ε_tilde : ℝ} (hε : 0 < ε_tilde) (h : ℝ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A) :
    (1 - (1 / (2 * ε_tilde)) / k) * (toy2CircleMeasure A).toReal ≤
        (toy2PerturbedCondLaw k ε_tilde h A).toReal ∧
      (toy2PerturbedCondLaw k ε_tilde h A).toReal ≤
        (1 + (1 / (2 * ε_tilde)) / k) * (toy2CircleMeasure A).toReal := by
  set g : ℝ → ℝ := (A.indicator fun _ ↦ (1 : ℝ)) ∘ circleOscillatoryS 1
  have hg_meas : Measurable g :=
    (measurable_const.indicator hA).comp (continuous_circleOscillatoryS 1).measurable
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hg_le_one : ∀ t, ‖g t‖ ≤ 1 := fun t ↦ by
    rw [Real.norm_of_nonneg (hg_nonneg t)]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
  have hμA : (toy2CircleMeasure A).toReal = ∫ t in (0 : ℝ)..1, g t := by
    rw [toy2CircleMeasure, Measure.map_apply (continuous_circleOscillatoryS 1).measurable hA,
      ← Measure.real_def,
      ← integral_indicator_one (hA.preimage (continuous_circleOscillatoryS 1).measurable),
      integral_toy2InputMeasure]
    rfl
  have hνA : (toy2PerturbedCondLaw k ε_tilde h A).toReal =
      (2 * ε_tilde)⁻¹ * ∫ x in (h - ε_tilde)..(h + ε_tilde), g ((k : ℝ) * x) := by
    have hmeas_shift : Measurable (fun δh : ℝ ↦ circleOscillatoryS k (h + δh)) :=
      ((continuous_circleOscillatoryS k).comp (continuous_const.add continuous_id)).measurable
    rw [toy2PerturbedCondLaw, Measure.map_apply hmeas_shift hA, ← Measure.real_def,
      ← integral_indicator_one (hA.preimage hmeas_shift),
      toy2PerturbMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -ε_tilde ≤ ε_tilde)]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_left
      (fun x : ℝ ↦ g ((k : ℝ) * x)) h (a := -ε_tilde) (b := ε_tilde)
    rw [show h + -ε_tilde = h - ε_tilde by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun δh _ ↦ ?_
    dsimp only [g, Function.comp_apply]
    have heq : circleOscillatoryS k (h + δh) = circleOscillatoryS 1 ((k : ℝ) * (h + δh)) := by
      simp [circleOscillatoryS, mul_assoc]
    by_cases hmem : circleOscillatoryS 1 ((k : ℝ) * (h + δh)) ∈ A <;>
      simp [Set.indicator, heq, hmem]
  rw [hμA, hνA]
  exact toy2_periodic_sandwich_intervalIntegral hk hε h
    (fun t ↦ congrArg (A.indicator fun _ ↦ (1 : ℝ)) (circleOscillatoryS_periodic_one 1 t))
    hg_nonneg
    (fun a b ↦ ⟨IntegrableOn.of_bound measure_Ioc_lt_top hg_meas.aestronglyMeasurable 1
      (ae_of_all _ hg_le_one),
      IntegrableOn.of_bound measure_Ioc_lt_top hg_meas.aestronglyMeasurable 1
      (ae_of_all _ hg_le_one)⟩)
    (fun a b ↦ ⟨IntegrableOn.of_bound measure_Ioc_lt_top
      (hg_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ hg_le_one _),
      IntegrableOn.of_bound measure_Ioc_lt_top
      (hg_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ hg_le_one _)⟩)

/-- Optimal unconstrained conditional denoiser `D_{\mathrm{opt}}(w; h, \sigma)` for the limit law
`\mu = \mathcal{U}(\mathbb{S}^1) \otimes \mathcal{U}([0, 1])`. -/
def toy2LimitOptDenoiser (w : EuclideanSpace ℝ (Fin 2)) (_h : ℝ) (σ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)⁻¹ •
    ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) • u ∂toy2CircleMeasure

theorem toy2LimitOptDenoiser_def (w : EuclideanSpace ℝ (Fin 2)) (h σ : ℝ) :
    toy2LimitOptDenoiser w h σ =
      (∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure)⁻¹ •
        ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) • u ∂toy2CircleMeasure := by rfl

/-- Optimal unconstrained conditional denoiser `\tilde{D}^{(k)}(w; h, \sigma)` for the perturbed
conditional law `\nu^{(k)}(\cdot \mid h)`. -/
def toy2PerturbedOptDenoiser (k : ℕ) (ε_tilde : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (h : ℝ)
    (σ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂(toy2PerturbedCondLaw k ε_tilde h))⁻¹ •
    ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) • u ∂(toy2PerturbedCondLaw k ε_tilde h)

theorem toy2PerturbedOptDenoiser_def (k : ℕ) (ε_tilde : ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (h σ : ℝ) :
    toy2PerturbedOptDenoiser k ε_tilde w h σ =
      (∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂(toy2PerturbedCondLaw k ε_tilde h))⁻¹ •
        ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) • u ∂(toy2PerturbedCondLaw k ε_tilde h) := by
  rfl

private lemma toy2_exp_lower_on_circle (w : EuclideanSpace ℝ (Fin 2)) (σ : ℝ) (k : ℕ) (t : ℝ) :
    Real.exp (-(‖w‖ + 1) ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (-‖w - circleOscillatoryS k t‖ ^ 2 / (2 * σ ^ 2)) := by
  by_cases hσ : σ = 0
  · simp [hσ]
  · refine Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right (by positivity)).mpr
      (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)))
    simpa [norm_circleOscillatoryS] using norm_sub_le w (circleOscillatoryS k t)

theorem toy2_posterior_denom_pos_circle (w : EuclideanSpace ℝ (Fin 2)) (σ : ℝ) :
    0 < ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))) := by fun_prop
  rw [integral_toy2CircleMeasure hcont]
  have hle := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const : IntervalIntegrable _ volume _ _)
    ((hcont.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1)
    fun t _ ↦ toy2_exp_lower_on_circle w σ 1 t
  rw [intervalIntegral.integral_const, sub_zero, one_smul] at hle
  exact (Real.exp_pos _).trans_le hle

private theorem toy2_posterior_denom_pos_perturbed (k : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    (w : EuclideanSpace ℝ (Fin 2)) (h σ : ℝ) :
    0 < ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂(toy2PerturbedCondLaw k ε_tilde h) := by
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))) := by fun_prop
  rw [integral_toy2PerturbedCondLaw k hε h hcont, smul_eq_mul]
  refine mul_pos (by positivity) ?_
  have hle := intervalIntegral.integral_mono_on (by linarith)
    (intervalIntegrable_const : IntervalIntegrable _ volume _ _)
    ((hcont.comp ((continuous_circleOscillatoryS k).comp
      (continuous_const.add continuous_id))).intervalIntegrable (-ε_tilde) ε_tilde)
    fun δh _ ↦ toy2_exp_lower_on_circle w σ k (h + δh)
  rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul] at hle
  exact (mul_pos (by positivity) (Real.exp_pos _)).trans_le hle

/-- By Corollary 2.10 (`cor:bounded`), since `\mathcal{U}(\mathbb{S}^1)` is supported on the unit
circle, `‖D_{\mathrm{opt}}(w; h, \sigma)‖ ≤ 1` for all `w, h, \sigma`. -/
theorem norm_toy2LimitOptDenoiser_le_one (w : EuclideanSpace ℝ (Fin 2)) (h σ : ℝ) :
    ‖toy2LimitOptDenoiser w h σ‖ ≤ 1 := by
  unfold toy2LimitOptDenoiser
  have hZ := toy2_posterior_denom_pos_circle w σ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ.le), inv_mul_le_iff₀ hZ, mul_one]
  have hcont_num : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) • u) := by fun_prop
  have hcont_den : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))) := by fun_prop
  rw [integral_toy2CircleMeasure hcont_num, integral_toy2CircleMeasure hcont_den]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
    ((hcont_den.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1)
  filter_upwards with t _
  rw [norm_smul, norm_circleOscillatoryS, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- By Corollary 2.10 (`cor:bounded`), since `\nu^{(k)}(\cdot \mid h)` is supported on the unit
circle, `‖\tilde{D}^{(k)}(w; h, \sigma)‖ ≤ 1` for all `w, h, \sigma`. -/
theorem norm_toy2PerturbedOptDenoiser_le_one (k : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    (w : EuclideanSpace ℝ (Fin 2)) (h σ : ℝ) :
    ‖toy2PerturbedOptDenoiser k ε_tilde w h σ‖ ≤ 1 := by
  unfold toy2PerturbedOptDenoiser
  have hZ := toy2_posterior_denom_pos_perturbed k hε w h σ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ.le), inv_mul_le_iff₀ hZ, mul_one]
  have hcont_num : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) • u) := by fun_prop
  have hcont_den : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))) := by fun_prop
  rw [integral_toy2PerturbedCondLaw k hε h hcont_num,
    integral_toy2PerturbedCondLaw k hε h hcont_den,
    norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
    ((hcont_den.comp ((continuous_circleOscillatoryS k).comp
      (continuous_const.add continuous_id))).intervalIntegrable (-ε_tilde) ε_tilde)
  filter_upwards with δh _
  rw [norm_smul, norm_circleOscillatoryS, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **SI Lemma 2.21 (`lem:tm2`, pointwise uniform bound)**: Combining Lemma 2.20 (`lem:sandwich2`)
with Lemma 2.16 (`lem:D-sandwich`), the perturbed optimal denoiser `\tilde{D}^{(k)}` and the
limiting optimal denoiser `D_{\mathrm{opt}}` satisfy
`‖\tilde{D}^{(k)}(w; h, \sigma) - D_{\mathrm{opt}}(w; h, \sigma)‖ ≤ 1 / (\tilde{\epsilon} k)`
uniformly for all `w ∈ ℝ²`, `h ∈ ℝ`, and `\sigma ∈ ℝ`. -/
theorem lem_tm2_pointwise {k : ℕ} (hk : 0 < k) {ε_tilde : ℝ} (hε : 0 < ε_tilde)
    (w : EuclideanSpace ℝ (Fin 2)) (h σ : ℝ) :
    ‖toy2PerturbedOptDenoiser k ε_tilde w h σ - toy2LimitOptDenoiser w h σ‖ ≤
      1 / (ε_tilde * k) := by
  set K : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))
  have hK_cont : Continuous K := by fun_prop
  have hK_nonneg : ∀ u, 0 ≤ K u := fun _ ↦ (Real.exp_pos _).le
  set Z_μ : ℝ := ∫ u, K u ∂toy2CircleMeasure
  set Z_ν : ℝ := ∫ u, K u ∂(toy2PerturbedCondLaw k ε_tilde h)
  set N_μ : EuclideanSpace ℝ (Fin 2) := ∫ u, K u • u ∂toy2CircleMeasure
  set N_ν : EuclideanSpace ℝ (Fin 2) := ∫ u, K u • u ∂(toy2PerturbedCondLaw k ε_tilde h)
  have hZ_μ_pos : 0 < Z_μ := toy2_posterior_denom_pos_circle w σ
  have hZ_ν_pos : 0 < Z_ν := toy2_posterior_denom_pos_perturbed k hε w h σ
  set ε : ℝ := (1 / (2 * ε_tilde)) / k
  have hZ_diff : |Z_ν - Z_μ| ≤ ε * Z_μ := by
    have h1 := lem_sandwich2_abs_integral_sub_le hk hε h hK_cont
    have h2 : (∫ u, |K u| ∂toy2CircleMeasure) = Z_μ :=
      integral_congr_ae (ae_of_all _ fun u ↦ abs_of_nonneg (hK_nonneg u))
    rwa [h2] at h1
  have hN_diff : ‖N_ν - N_μ‖ ≤ ε * Z_μ := by
    by_cases hN0 : N_ν - N_μ = 0
    · rw [hN0, norm_zero]; positivity
    · set e : EuclideanSpace ℝ (Fin 2) := ‖N_ν - N_μ‖⁻¹ • (N_ν - N_μ)
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN0)]
      have hinner_eq : ‖N_ν - N_μ‖ = ⟪e, N_ν - N_μ⟫ := by
        dsimp only [e]
        rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN0), one_mul]
      have hcont_num : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ K u • u) := by fun_prop
      have hcont_inner : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦ K u * ⟪e, u⟫) :=
        hK_cont.mul (continuous_const.inner continuous_id)
      let L_e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e
      have hinner_int : ⟪e, N_ν - N_μ⟫ =
          (∫ u, K u * ⟪e, u⟫ ∂(toy2PerturbedCondLaw k ε_tilde h)) -
            (∫ u, K u * ⟪e, u⟫ ∂toy2CircleMeasure) := by
        rw [inner_sub_right]
        congr 1
        · dsimp only [N_ν]
          rw [integral_toy2PerturbedCondLaw k hε h hcont_num,
            integral_toy2PerturbedCondLaw k hε h hcont_inner, real_inner_smul_right, smul_eq_mul]
          congr 1
          change L_e (∫ δh in (-ε_tilde)..ε_tilde, _) = _
          rw [← L_e.intervalIntegral_comp_comm ((by fun_prop : Continuous fun δh ↦
            K (circleOscillatoryS k (h + δh)) • circleOscillatoryS k (h + δh)).intervalIntegrable
            (-ε_tilde) ε_tilde)]
          exact intervalIntegral.integral_congr fun δh _ ↦ by
            change ⟪e, K _ • _⟫ = _; rw [real_inner_smul_right]
        · dsimp only [N_μ]
          rw [integral_toy2CircleMeasure hcont_num, integral_toy2CircleMeasure hcont_inner]
          change L_e (∫ t in (0 : ℝ)..1, _) = _
          rw [← L_e.intervalIntegral_comp_comm ((by fun_prop : Continuous fun t ↦
            K (circleOscillatoryS 1 t) • circleOscillatoryS 1 t).intervalIntegrable 0 1)]
          exact intervalIntegral.integral_congr fun t _ ↦ by
            change ⟪e, K _ • _⟫ = _; rw [real_inner_smul_right]
      have hbound_fe := lem_sandwich2_abs_integral_sub_le hk hε h hcont_inner
      have hint_le : (∫ u, |K u * ⟪e, u⟫| ∂toy2CircleMeasure) ≤ Z_μ := by
        dsimp only [Z_μ]
        rw [integral_toy2CircleMeasure hcont_inner.abs, integral_toy2CircleMeasure hK_cont]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hcont_inner.abs.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1)
          ((hK_cont.comp (continuous_circleOscillatoryS 1)).intervalIntegrable 0 1) fun t _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hK_nonneg _)]
        refine mul_le_of_le_one_right (hK_nonneg _)
          ((abs_real_inner_le_norm _ _).trans_eq
            (by rw [he_norm, norm_circleOscillatoryS, mul_one]))
      exact hinner_eq ▸ (le_abs_self _).trans ((hinner_int ▸ hbound_fe).trans
        (mul_le_mul_of_nonneg_left hint_le (by positivity)))
  have halg : toy2PerturbedOptDenoiser k ε_tilde w h σ - toy2LimitOptDenoiser w h σ =
      Z_μ⁻¹ • (N_ν - N_μ) + ((Z_μ - Z_ν) / Z_μ) • toy2PerturbedOptDenoiser k ε_tilde w h σ := by
    change Z_ν⁻¹ • N_ν - Z_μ⁻¹ • N_μ =
      Z_μ⁻¹ • (N_ν - N_μ) + ((Z_μ - Z_ν) / Z_μ) • (Z_ν⁻¹ • N_ν)
    have hZμ_ne : Z_μ ≠ 0 := hZ_μ_pos.ne'
    have hZν_ne : Z_ν ≠ 0 := hZ_ν_pos.ne'
    have hscalar : (Z_μ - Z_ν) / Z_μ * Z_ν⁻¹ = Z_ν⁻¹ - Z_μ⁻¹ := by field_simp
    rw [smul_sub, smul_smul, hscalar, sub_smul]
    abel
  calc
    ‖toy2PerturbedOptDenoiser k ε_tilde w h σ - toy2LimitOptDenoiser w h σ‖
        ≤ ‖Z_μ⁻¹ • (N_ν - N_μ)‖ +
          ‖((Z_μ - Z_ν) / Z_μ) • toy2PerturbedOptDenoiser k ε_tilde w h σ‖ := by
          rw [halg]; exact norm_add_le _ _
    _ ≤ Z_μ⁻¹ * (ε * Z_μ) + (|Z_ν - Z_μ| / Z_μ) * 1 := by
        gcongr
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZ_μ_pos.le)]
          exact mul_le_mul_of_nonneg_left hN_diff (inv_nonneg.mpr hZ_μ_pos.le)
        · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_sub_comm Z_μ Z_ν,
            abs_of_pos hZ_μ_pos]
          exact mul_le_mul_of_nonneg_left
            (norm_toy2PerturbedOptDenoiser_le_one k hε w h σ) (by positivity)
    _ ≤ ε + (ε * Z_μ) / Z_μ := by
        have h1 : Z_μ⁻¹ * (ε * Z_μ) = ε := by field_simp
        rw [h1, mul_one]; gcongr
    _ = 1 / (ε_tilde * k) := by
        dsimp only [ε]; field_simp; ring

/-- Joint continuity of the limiting optimal denoiser `(w, h) ↦ D_{\mathrm{opt}}(w; h, \sigma)`. -/
theorem continuous_toy2LimitOptDenoiser (σ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ toy2LimitOptDenoiser p.1 p.2 σ) := by
  unfold toy2LimitOptDenoiser
  have hden : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) := by
    rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) =
        fun w ↦ ∫ t in (0 : ℝ)..1, Real.exp (-‖w - circleOscillatoryS 1 t‖ ^ 2 / (2 * σ ^ 2)) from
      funext fun w ↦ integral_toy2CircleMeasure (by fun_prop)]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
        Real.exp (-‖w - circleOscillatoryS 1 t‖ ^ 2 / (2 * σ ^ 2))) (by fun_prop) 0 1
  have hnum : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦
      ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) • u ∂toy2CircleMeasure) := by
    rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦
        ∫ u, Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2)) • u ∂toy2CircleMeasure) =
        fun w ↦ ∫ t in (0 : ℝ)..1,
          Real.exp (-‖w - circleOscillatoryS 1 t‖ ^ 2 / (2 * σ ^ 2)) • circleOscillatoryS 1 t from
      funext fun w ↦ integral_toy2CircleMeasure (by fun_prop)]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
        Real.exp (-‖w - circleOscillatoryS 1 t‖ ^ 2 / (2 * σ ^ 2)) • circleOscillatoryS 1 t)
      (by fun_prop) 0 1
  exact ((hden.comp continuous_fst).inv₀ fun p ↦
    (toy2_posterior_denom_pos_circle p.1 σ).ne').smul (hnum.comp continuous_fst)

/-- Joint continuity of the perturbed optimal denoiser
`(w, h) ↦ \tilde{D}^{(k)}(w; h, \sigma)`. -/
theorem continuous_toy2PerturbedOptDenoiser (k : ℕ) {ε_tilde : ℝ} (hε : 0 < ε_tilde) (σ : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      toy2PerturbedOptDenoiser k ε_tilde p.1 p.2 σ) := by
  unfold toy2PerturbedOptDenoiser
  have hKu (w : EuclideanSpace ℝ (Fin 2)) :
      Continuous (fun u ↦ Real.exp (-‖w - u‖ ^ 2 / (2 * σ ^ 2))) :=
    Real.continuous_exp.comp ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const _)
  have hS : Continuous (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ ↦
      circleOscillatoryS k (q.1.2 + q.2)) :=
    (continuous_circleOscillatoryS k).comp ((continuous_snd.comp continuous_fst).add continuous_snd)
  have hK : Continuous (fun q : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ ↦
      Real.exp (-‖q.1.1 - circleOscillatoryS k (q.1.2 + q.2)‖ ^ 2 / (2 * σ ^ 2))) :=
    Real.continuous_exp.comp
      (((((continuous_fst.comp continuous_fst).sub hS).norm.pow 2).neg).div_const _)
  have hden : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ∫ u, Real.exp (-‖p.1 - u‖ ^ 2 / (2 * σ ^ 2)) ∂(toy2PerturbedCondLaw k ε_tilde p.2)) :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (p : EuclideanSpace ℝ (Fin 2) × ℝ) (δh : ℝ) ↦
        Real.exp (-‖p.1 - circleOscillatoryS k (p.2 + δh)‖ ^ 2 / (2 * σ ^ 2)))
      hK (-ε_tilde) ε_tilde).const_smul (2 * ε_tilde)⁻¹).congr
      fun p ↦ (integral_toy2PerturbedCondLaw k hε p.2 (hKu p.1)).symm
  have hnum : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ∫ u, Real.exp (-‖p.1 - u‖ ^ 2 / (2 * σ ^ 2)) • u ∂(toy2PerturbedCondLaw k ε_tilde p.2)) :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (p : EuclideanSpace ℝ (Fin 2) × ℝ) (δh : ℝ) ↦
        Real.exp (-‖p.1 - circleOscillatoryS k (p.2 + δh)‖ ^ 2 / (2 * σ ^ 2)) •
          circleOscillatoryS k (p.2 + δh))
      (hK.smul hS) (-ε_tilde) ε_tilde).const_smul (2 * ε_tilde)⁻¹).congr
      fun p ↦ (integral_toy2PerturbedCondLaw k hε p.2 ((hKu p.1).smul continuous_id)).symm
  exact (hden.inv₀ fun p ↦ (toy2_posterior_denom_pos_perturbed k hε p.1 p.2 σ).ne').smul hnum

/-- **SI Lemma 2.21 (`lem:tm2`, `L²` form)**: For any probability distribution `\rho` on noisy
states `(u, h, \eta)`, the expected squared error between `\tilde{D}^{(k)}` and `D_{\mathrm{opt}}`
is at most `(1 / (\tilde{\epsilon} k))²`. -/
theorem lem_tm2 {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {k : ℕ} (hk : 0 < k) {ε_tilde : ℝ} (hε : 0 < ε_tilde) (σ : ℝ)
    {w : Ω → EuclideanSpace ℝ (Fin 2)} {h : Ω → ℝ}
    (hw : AEMeasurable w ρ) (hh : AEMeasurable h ρ) :
    ∫ ω, ‖toy2PerturbedOptDenoiser k ε_tilde (w ω) (h ω) σ -
        toy2LimitOptDenoiser (w ω) (h ω) σ‖ ^ 2 ∂ρ ≤
      (1 / (ε_tilde * k)) ^ 2 := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ‖toy2PerturbedOptDenoiser k ε_tilde p.1 p.2 σ - toy2LimitOptDenoiser p.1 p.2 σ‖ ^ 2) :=
    ((continuous_toy2PerturbedOptDenoiser k hε σ).sub
      (continuous_toy2LimitOptDenoiser σ)).norm.pow 2
  have hbound : ∀ ω, ‖toy2PerturbedOptDenoiser k ε_tilde (w ω) (h ω) σ -
      toy2LimitOptDenoiser (w ω) (h ω) σ‖ ^ 2 ≤ (1 / (ε_tilde * (k : ℝ))) ^ 2 := fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _) (lem_tm2_pointwise hk hε (w ω) (h ω) σ) 2
  have hmeas : AEStronglyMeasurable (fun ω ↦
      ‖toy2PerturbedOptDenoiser k ε_tilde (w ω) (h ω) σ -
        toy2LimitOptDenoiser (w ω) (h ω) σ‖ ^ 2) ρ :=
    (hcont.measurable.comp_aemeasurable (hw.prodMk hh)).aestronglyMeasurable
  have hint : Integrable (fun ω ↦ ‖toy2PerturbedOptDenoiser k ε_tilde (w ω) (h ω) σ -
      toy2LimitOptDenoiser (w ω) (h ω) σ‖ ^ 2) ρ :=
    Integrable.of_bound hmeas ((1 / (ε_tilde * (k : ℝ))) ^ 2)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound ω)
  exact (integral_mono hint (integrable_const ((1 / (ε_tilde * (k : ℝ))) ^ 2)) hbound).trans_eq
    (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])

/-! ### 6. SI Lemma 2.22 (`lem:spectral-Dopt`): Explicit Bessel Formula -/

/-- Ratio of modified Bessel functions of the first kind `g(z) = I_1(z) / I_0(z)`. -/
def besselRatioG (z : ℝ) : ℝ :=
  Real.besselI 1 z / Real.besselI 0 z

theorem besselRatioG_def (z : ℝ) :
    besselRatioG z = Real.besselI 1 z / Real.besselI 0 z := by rfl

@[simp, grind =]
theorem besselRatioG_zero : besselRatioG 0 = 0 := by
  simp [besselRatioG]

/-- Noise-rescaled Bessel ratio
`g_\sigma(t) = g(t / \sigma^2) = I_1(t / \sigma^2) / I_0(t / \sigma^2)`. -/
def besselRatioGSigma (σ t : ℝ) : ℝ :=
  besselRatioG (t / σ ^ 2)

theorem besselRatioGSigma_def (σ t : ℝ) :
    besselRatioGSigma σ t = Real.besselI 1 (t / σ ^ 2) / Real.besselI 0 (t / σ ^ 2) := by rfl

@[simp, grind =]
theorem besselRatioGSigma_zero (σ : ℝ) : besselRatioGSigma σ 0 = 0 := by
  simp [besselRatioGSigma]

/-- The odd angular integral `∫_{-π}^π e^{κ cos θ} sin θ dθ` vanishes by symmetry `θ ↦ -θ`. -/
private theorem integral_exp_mul_cos_mul_sin (κ : ℝ) :
    ∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos θ) * Real.sin θ = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun θ : ℝ ↦ Real.exp (κ * Real.cos θ) * Real.sin θ)
  rw [neg_neg] at hcomp
  have hneg : (∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos (-θ)) * Real.sin (-θ)) =
      -∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos θ) * Real.sin θ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [Real.cos_neg, Real.sin_neg]
  linarith

/-- **SI Lemma 2.22(a) (`lem:spectral-Dopt`)**: For
`\mu = \mathcal{U}(\mathbb{S}^1) \otimes \mathcal{U}([0, 1])` and every `\sigma \ne 0`, `h \in ℝ`,
and `u \in ℝ²`, the optimal denoiser is given explicitly by
`D_{\mathrm{opt}}(u; h, \sigma) = g_\sigma(‖u‖) (‖u‖⁻¹ • u)`. -/
theorem lem_spectral_Dopt (u : EuclideanSpace ℝ (Fin 2)) (h : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    toy2LimitOptDenoiser u h σ = besselRatioGSigma σ ‖u‖ • (‖u‖⁻¹ • u) := by
  by_cases hu : u = 0
  · subst hu
    simp only [norm_zero, besselRatioGSigma_zero, inv_zero, zero_smul]
    unfold toy2LimitOptDenoiser
    have hcont_num : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-‖(0 : EuclideanSpace ℝ (Fin 2)) - v‖ ^ 2 / (2 * σ ^ 2)) • v) := by fun_prop
    rw [integral_toy2CircleMeasure_eq_angular hcont_num]
    have hcongr : (∫ θ in -Real.pi..Real.pi,
        Real.exp (-‖(0 : EuclideanSpace ℝ (Fin 2)) - toy2CircleVec θ‖ ^ 2 / (2 * σ ^ 2)) •
          toy2CircleVec θ) =
        Real.exp (-1 / (2 * σ ^ 2)) • ∫ θ in -Real.pi..Real.pi, toy2CircleVec θ := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp [norm_toy2CircleVec]
    have hvec : (∫ θ in -Real.pi..Real.pi, toy2CircleVec θ) =
        toy2Vec (∫ θ in -Real.pi..Real.pi, Real.cos θ)
          (∫ θ in -Real.pi..Real.pi, Real.sin θ) :=
      intervalIntegral_toy2Vec (Real.continuous_cos.intervalIntegrable _ _)
        (Real.continuous_sin.intervalIntegrable _ _)
    rw [hcongr, hvec]
    simp [integral_cos, integral_sin, Real.sin_pi]
  · unfold toy2LimitOptDenoiser
    have hr_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hr_ne : ‖u‖ ≠ 0 := hr_pos.ne'
    set r : ℝ := ‖u‖
    set z : ℂ := ⟨u.ofLp 0, u.ofLp 1⟩
    set φ : ℝ := Complex.arg z
    have hz_norm : ‖z‖ = r := by
      have hsq : ‖z‖ ^ 2 = r ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk, norm_euclid2_sq]; ring
      nlinarith [norm_nonneg z, hr_pos]
    have hu0 : u.ofLp 0 = r * Real.cos φ := by
      have := Complex.norm_mul_cos_arg z; simpa [z, hz_norm, φ] using this.symm
    have hu1 : u.ofLp 1 = r * Real.sin φ := by
      have := Complex.norm_mul_sin_arg z; simpa [z, hz_norm, φ] using this.symm
    have hexp_id : ∀ θ : ℝ,
        Real.exp (-‖u - toy2CircleVec θ‖ ^ 2 / (2 * σ ^ 2)) =
          Real.exp (-(r ^ 2 + 1) / (2 * σ ^ 2)) *
            Real.exp ((r / σ ^ 2) * Real.cos (θ - φ)) := fun θ ↦ by
      rw [← Real.exp_add]
      congr 1
      have hnorm : ‖u - toy2CircleVec θ‖ ^ 2 = r ^ 2 + 1 - 2 * r * Real.cos (θ - φ) := by
        rw [norm_euclid2_sq]
        change (u.ofLp 0 - Real.cos θ) ^ 2 + (u.ofLp 1 - Real.sin θ) ^ 2 = _
        have h1 : (r * Real.cos φ - Real.cos θ) ^ 2 + (r * Real.sin φ - Real.sin θ) ^ 2 =
            r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + (Real.cos θ ^ 2 + Real.sin θ ^ 2) -
              2 * r * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) := by ring
        rw [hu0, hu1, h1, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]
        ring
      rw [hnorm]; field_simp; ring
    set c₀ : ℝ := Real.exp (-(r ^ 2 + 1) / (2 * σ ^ 2))
    set κ : ℝ := r / σ ^ 2
    have hc₀_ne : c₀ ≠ 0 := (Real.exp_pos _).ne'
    have hcont_den : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-‖u - v‖ ^ 2 / (2 * σ ^ 2))) := by fun_prop
    have hcont_num : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-‖u - v‖ ^ 2 / (2 * σ ^ 2)) • v) := by fun_prop
    have hshift : ∀ f : ℝ → ℝ, Function.Periodic f (2 * Real.pi) →
        (∫ θ in -Real.pi..Real.pi, f (θ - φ)) = ∫ t in -Real.pi..Real.pi, f t := fun f hf ↦ by
      rw [intervalIntegral.integral_comp_sub_right f φ]
      simpa only [show -Real.pi - φ + 2 * Real.pi = Real.pi - φ by ring,
        show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        hf.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi)
    have hden_eval : (∫ v, Real.exp (-‖u - v‖ ^ 2 / (2 * σ ^ 2)) ∂toy2CircleMeasure) =
        c₀ * Real.besselI 0 κ := by
      rw [integral_toy2CircleMeasure_eq_angular hcont_den, smul_eq_mul]
      have hcongr : (∫ θ in -Real.pi..Real.pi,
          Real.exp (-‖u - toy2CircleVec θ‖ ^ 2 / (2 * σ ^ 2))) =
          c₀ * ∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos (θ - φ)) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ hexp_id θ
      have hb0 := Real.integral_exp_mul_cos_mul_cos κ 0
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hb0
      rw [hcongr, hshift (fun t ↦ Real.exp (κ * Real.cos t))
        (fun t ↦ by simp [Real.cos_add_two_pi]), hb0]
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp
    have hnum_eval : (∫ v, Real.exp (-‖u - v‖ ^ 2 / (2 * σ ^ 2)) • v ∂toy2CircleMeasure) =
        (c₀ * Real.besselI 1 κ) • (r⁻¹ • u) := by
      rw [integral_toy2CircleMeasure_eq_angular hcont_num]
      have hvec_split : (∫ θ in -Real.pi..Real.pi,
          Real.exp (-‖u - toy2CircleVec θ‖ ^ 2 / (2 * σ ^ 2)) • toy2CircleVec θ) =
          c₀ • toy2Vec
            (∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos (θ - φ)) * Real.cos θ)
            (∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos (θ - φ)) * Real.sin θ) := by
        have h1 : (∫ θ in -Real.pi..Real.pi,
            Real.exp (-‖u - toy2CircleVec θ‖ ^ 2 / (2 * σ ^ 2)) • toy2CircleVec θ) =
            c₀ • ∫ θ in -Real.pi..Real.pi,
              toy2Vec (Real.exp (κ * Real.cos (θ - φ)) * Real.cos θ)
                (Real.exp (κ * Real.cos (θ - φ)) * Real.sin θ) := by
          rw [← intervalIntegral.integral_smul]
          exact intervalIntegral.integral_congr fun θ _ ↦ by
            rw [hexp_id θ, ← smul_smul, toy2CircleVec, ← toy2Vec_smul]
        rw [h1, intervalIntegral_toy2Vec
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have hb1 := Real.integral_exp_mul_cos_mul_cos κ 1
      simp only [Nat.cast_one, one_mul] at hb1
      have hcos_shift : (∫ θ in -Real.pi..Real.pi,
          Real.exp (κ * Real.cos (θ - φ)) * Real.cos θ) =
          (2 * Real.pi * Real.besselI 1 κ) * Real.cos φ := by
        have h1 := hshift (fun t ↦ Real.exp (κ * Real.cos t) * Real.cos (t + φ)) fun t ↦ by
          simp [Real.cos_add_two_pi, show t + 2 * Real.pi + φ = (t + φ) + 2 * Real.pi by ring]
        simp only [sub_add_cancel] at h1
        rw [h1, show (fun t : ℝ ↦ Real.exp (κ * Real.cos t) * Real.cos (t + φ)) =
            fun t ↦ Real.cos φ * (Real.exp (κ * Real.cos t) * Real.cos t) -
              Real.sin φ * (Real.exp (κ * Real.cos t) * Real.sin t) from
          funext fun t ↦ by rw [Real.cos_add]; ring,
          intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_exp_mul_cos_mul_sin κ, hb1]
        ring
      have hsin_shift : (∫ θ in -Real.pi..Real.pi,
          Real.exp (κ * Real.cos (θ - φ)) * Real.sin θ) =
          (2 * Real.pi * Real.besselI 1 κ) * Real.sin φ := by
        have h1 := hshift (fun t ↦ Real.exp (κ * Real.cos t) * Real.sin (t + φ)) fun t ↦ by
          simp [Real.cos_add_two_pi, Real.sin_add_two_pi,
            show t + 2 * Real.pi + φ = (t + φ) + 2 * Real.pi by ring]
        simp only [sub_add_cancel] at h1
        rw [h1, show (fun t : ℝ ↦ Real.exp (κ * Real.cos t) * Real.sin (t + φ)) =
            fun t ↦ Real.sin φ * (Real.exp (κ * Real.cos t) * Real.cos t) +
              Real.cos φ * (Real.exp (κ * Real.cos t) * Real.sin t) from
          funext fun t ↦ by rw [Real.sin_add]; ring,
          intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_exp_mul_cos_mul_sin κ, hb1]
        ring
      have hu_dir : toy2Vec (Real.cos φ) (Real.sin φ) = r⁻¹ • u := by
        ext i; fin_cases i
        · simp [hu0, ← mul_assoc, inv_mul_cancel₀ hr_ne]
        · simp [hu1, ← mul_assoc, inv_mul_cancel₀ hr_ne]
      rw [hvec_split, hcos_shift, hsin_shift, toy2Vec_smul, hu_dir,
        smul_smul, smul_smul]
      congr 1
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hden_eval, hnum_eval, smul_smul]
    congr 1
    rw [besselRatioGSigma_def]
    have hI0_ne : Real.besselI 0 κ ≠ 0 := (Real.besselI_zero_left_pos κ).ne'
    dsimp only [κ, r]
    field_simp

end Papers.arxiv_2409_18359

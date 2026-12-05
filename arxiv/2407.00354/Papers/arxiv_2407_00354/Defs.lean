module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Measure API for Nonlocal Phenotype Selection (`arXiv:2407.00354`)

Canonical definitions, `L¹`-based solution predicate, Borel finite-measure carriers, Lyapunov
functions, and equational `@[simp]` / `_def` APIs for Shen Bian and Jiale Bu,
*On selection dynamics for a nonlocal phenotype-structured model*
(`main.tex`, `arXiv:2407.00354`).

All structures/definitions live in this module together with complete equational lemmas so
downstream modules (`WellPosedness`, `Asymptotics`, `Counterexamples`) never unfold definitions
across module boundaries.

## Main declarations

- **Model functions & Lyapunov expressions**:
  - `Papers.arxiv_2407_00354.fitness`, `Papers.arxiv_2407_00354.totalMass`: nonlocal trait fitness
    $b(x)/(1 + c_0 r) - d(x) r$ and total population mass $\int_{\mathbb{R}} u(t, x)\,dx$.
  - `Papers.arxiv_2407_00354.lyapunovP`, `Papers.arxiv_2407_00354.lyapunovQ`,
    `Papers.arxiv_2407_00354.lyapunovPhi`: Lyapunov auxiliary polynomials
    $P(r) = \frac{1}{3}r^2 + \frac{1}{2}r$, $Q(r) = r^2 + r$, and
    $\Phi(r) = r(Q(r) - P(r)) = \frac{2}{3}r^3 + \frac{1}{2}r^2$.
  - `Papers.arxiv_2407_00354.posQuadRoot`: unique nonnegative root of $r(1 + r) = c$ for $c \ge 0$.
- **Solution predicate & finite-measure carriers**:
  - `Papers.arxiv_2407_00354.IsSelectionSolution`: $C(\mathbb{R}_+; L^1(\mathbb{R}))$ nonlocal
    selection Cauchy-problem predicate with pointwise initial trace and $t > 0$ derivative.
  - `Papers.arxiv_2407_00354.densityMeasure`, `Papers.arxiv_2407_00354.densityFiniteMeasure`:
    Borel measure and `FiniteMeasure ℝ` with Lebesgue density $f \ge 0$.
  - `Papers.arxiv_2407_00354.scaledDiracFiniteMeasure`: Borel `FiniteMeasure ℝ` representing
    $c\,\delta_{x_0}$.
  - `Papers.arxiv_2407_00354.solFiniteMeasure`: time-indexed `FiniteMeasure ℝ` for a selection
    solution at $t \ge 0$ (and `0` for $t < 0$).

## Source correspondence

`main.tex` (Sections 1–2):
- `\label{selection11}`, `\label{GG}` (lines 128–135, 172–174): `Papers.arxiv_2407_00354.fitness`,
  `Papers.arxiv_2407_00354.totalMass`, `Papers.arxiv_2407_00354.IsSelectionSolution`.
- `\label{eq7}`, `\label{0519}` (lines 208–211, 241–247, 307–309):
  `Papers.arxiv_2407_00354.lyapunovP`, `Papers.arxiv_2407_00354.lyapunovQ`,
  `Papers.arxiv_2407_00354.lyapunovPhi`, `Papers.arxiv_2407_00354.posQuadRoot`.
- Support and weak convergence carriers `\label{05191}`, `\label{th2}` (lines 192–215, 326–349):
  `Papers.arxiv_2407_00354.densityMeasure`, `Papers.arxiv_2407_00354.densityFiniteMeasure`,
  `Papers.arxiv_2407_00354.scaledDiracFiniteMeasure`, `Papers.arxiv_2407_00354.solFiniteMeasure`,
  `Papers.arxiv_2407_00354.support_densityMeasure_eq_closure`.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_00354

/-! ### 1. Model Functions and Algebraic Estimates -/

section ModelFunctions

/-- Nonlocal phenotype fitness `b x / (1 + c₀ * r) - d x * r` for birth rate `b`, death rate `d`,
saturation parameter `c₀`, trait `x`, and total population mass `r`. -/
noncomputable def fitness (b d : ℝ → ℝ) (c₀ x r : ℝ) : ℝ :=
  b x / (1 + c₀ * r) - d x * r

/-- Defining equation for `NonlocalSelection.fitness`. -/
theorem fitness_def (b d : ℝ → ℝ) (c₀ x r : ℝ) :
    fitness b d c₀ x r = b x / (1 + c₀ * r) - d x * r := rfl

/-- Total population mass `∫ x, u t x` at time `t`. -/
noncomputable def totalMass (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, u t x

/-- Defining equation for `NonlocalSelection.totalMass`. -/
theorem totalMass_def (u : ℝ → ℝ → ℝ) (t : ℝ) :
    totalMass u t = ∫ x, u t x := rfl

/-- Total population mass is nonnegative whenever the density is nonnegative. -/
theorem totalMass_nonneg {u : ℝ → ℝ → ℝ} {t : ℝ} (hu : ∀ x, 0 ≤ u t x) :
    0 ≤ totalMass u t :=
  integral_nonneg hu

/-- Monotonicity (antitonicity) of `fitness b d c₀ x` in the total population `r ≥ 0`. -/
theorem fitness_antitone {b d : ℝ → ℝ} {c₀ x r₁ r₂ : ℝ}
    (hb : 0 ≤ b x) (hd : 0 ≤ d x) (hc₀ : 0 ≤ c₀) (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    fitness b d c₀ x r₂ ≤ fitness b d c₀ x r₁ := by
  rw [fitness_def, fitness_def]
  have hr₂ : 0 ≤ r₂ := hr₁.trans h
  have h1 : 0 < 1 + c₀ * r₁ := by nlinarith
  exact sub_le_sub (div_le_div_of_nonneg_left hb h1 (by nlinarith))
    (mul_le_mul_of_nonneg_left h hd)

/-- Upper bound `fitness b d c₀ x r ≤ b_M` for nonnegative `c₀, r, d x, b_M`. -/
theorem fitness_le_of_nonneg {b d : ℝ → ℝ} {c₀ x r b_M : ℝ}
    (hc₀ : 0 ≤ c₀) (hr : 0 ≤ r) (hd : 0 ≤ d x) (hbM : 0 ≤ b_M) (hb : b x ≤ b_M) :
    fitness b d c₀ x r ≤ b_M := by
  rw [fitness_def]
  have h1 : 1 ≤ 1 + c₀ * r := by nlinarith
  have h2 : 0 ≤ d x * r := mul_nonneg hd hr
  rcases le_total (b x) 0 with hbx | hbx
  · have hdiv : b x / (1 + c₀ * r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hbx (by linarith)
    linarith
  · have hdiv : b x / (1 + c₀ * r) ≤ b x := div_le_self hbx h1
    linarith

/-- Uniform norm bound on `fitness b d c₀ x r` from bounds on `b` and `d`. -/
theorem abs_fitness_le_of_bounds {b d : ℝ → ℝ} {c₀ x r b_M d_M : ℝ}
    (hc₀ : 0 ≤ c₀) (hr : 0 ≤ r) (hb : |b x| ≤ b_M) (hd : |d x| ≤ d_M) :
    |fitness b d c₀ x r| ≤ b_M + d_M * r := by
  rw [fitness_def]
  have hpos : 0 < 1 + c₀ * r := by nlinarith
  have h1 : 1 ≤ 1 + c₀ * r := by nlinarith
  have hdiv : |b x / (1 + c₀ * r)| ≤ b_M := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_self (abs_nonneg _) h1).trans hb
  have hmul : |d x * r| ≤ d_M * r := by
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right hd hr
  exact (abs_sub _ _).trans (add_le_add hdiv hmul)

/-- Uniform Lipschitz bound for `fitness b d c₀ x` on `[0, ∞)`. -/
theorem abs_fitness_sub_le {b d : ℝ → ℝ} {c₀ x r₁ r₂ b_M d_M : ℝ}
    (hc₀ : 0 ≤ c₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hb : |b x| ≤ b_M) (hd : |d x| ≤ d_M) :
    |fitness b d c₀ x r₁ - fitness b d c₀ x r₂| ≤ (c₀ * b_M + d_M) * |r₁ - r₂| := by
  rw [fitness_def, fitness_def]
  have h1 : 0 < 1 + c₀ * r₁ := by nlinarith
  have h2 : 0 < 1 + c₀ * r₂ := by nlinarith
  have hden : 0 < (1 + c₀ * r₁) * (1 + c₀ * r₂) := mul_pos h1 h2
  have hge1 : 1 ≤ (1 + c₀ * r₁) * (1 + c₀ * r₂) := by
    have p1 : 0 ≤ c₀ * r₁ := mul_nonneg hc₀ hr₁
    have p2 : 0 ≤ c₀ * r₂ := mul_nonneg hc₀ hr₂
    nlinarith [mul_nonneg p1 p2]
  have hsub : b x / (1 + c₀ * r₁) - d x * r₁ - (b x / (1 + c₀ * r₂) - d x * r₂) =
      b x * (c₀ * (r₂ - r₁)) / ((1 + c₀ * r₁) * (1 + c₀ * r₂)) - d x * (r₁ - r₂) := by
    field_simp
    ring
  rw [hsub]
  have hterm1 : |b x * (c₀ * (r₂ - r₁)) / ((1 + c₀ * r₁) * (1 + c₀ * r₂))| ≤
      c₀ * b_M * |r₁ - r₂| := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hden, abs_of_nonneg hc₀, abs_sub_comm]
    refine (div_le_self (mul_nonneg (abs_nonneg _) (mul_nonneg hc₀ (abs_nonneg _))) hge1).trans ?_
    have hmul : |b x| * (c₀ * |r₁ - r₂|) ≤ b_M * (c₀ * |r₁ - r₂|) :=
      mul_le_mul_of_nonneg_right hb (mul_nonneg hc₀ (abs_nonneg _))
    linarith
  have hterm2 : |d x * (r₁ - r₂)| ≤ d_M * |r₁ - r₂| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  calc |b x * (c₀ * (r₂ - r₁)) / ((1 + c₀ * r₁) * (1 + c₀ * r₂)) - d x * (r₁ - r₂)|
      ≤ |b x * (c₀ * (r₂ - r₁)) / ((1 + c₀ * r₁) * (1 + c₀ * r₂))| + |d x * (r₁ - r₂)| :=
        abs_sub _ _
    _ ≤ c₀ * b_M * |r₁ - r₂| + d_M * |r₁ - r₂| := add_le_add hterm1 hterm2
    _ = (c₀ * b_M + d_M) * |r₁ - r₂| := by ring

/-- Algebraic identity relating `(1 + r) * fitness b d 1 x r` to `b x / d x - (r ^ 2 + r)`. -/
theorem one_add_mul_fitness_unit {b d : ℝ → ℝ} {x r : ℝ} (hd : d x ≠ 0) (hr : 1 + r ≠ 0) :
    (1 + r) * fitness b d 1 x r = d x * (b x / d x - (r ^ 2 + r)) := by
  rw [fitness_def, one_mul]
  field_simp
  ring

end ModelFunctions

/-! ### 2. Lyapunov Polynomials and Positive Quadratic Root -/

section Lyapunov

/-- Lyapunov weight polynomial `P r = (1 / 3) * r ^ 2 + (1 / 2) * r`. -/
noncomputable def lyapunovP (r : ℝ) : ℝ :=
  (1 / 3 : ℝ) * r ^ 2 + (1 / 2 : ℝ) * r

/-- Defining equation for `NonlocalSelection.lyapunovP`. -/
theorem lyapunovP_def (r : ℝ) :
    lyapunovP r = (1 / 3 : ℝ) * r ^ 2 + (1 / 2 : ℝ) * r := rfl

/-- Derivative of `NonlocalSelection.lyapunovP`. -/
theorem hasDerivAt_lyapunovP (r : ℝ) :
    HasDerivAt lyapunovP ((2 / 3 : ℝ) * r + 1 / 2) r := by
  have heq : lyapunovP = fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * s := funext lyapunovP_def
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 2)
      ((1 / 3 : ℝ) * ((2 : ℕ) * r ^ (2 - 1))) r :=
    (hasDerivAt_pow 2 r).const_mul (1 / 3 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) ((1 / 2 : ℝ) * 1) r :=
    (hasDerivAt_id' r).const_mul (1 / 2 : ℝ)
  convert h1.add h2 using 1
  norm_num
  ring

/-- Target quotient polynomial `Q r = r ^ 2 + r`. -/
noncomputable def lyapunovQ (r : ℝ) : ℝ :=
  r ^ 2 + r

/-- Defining equation for `NonlocalSelection.lyapunovQ`. -/
theorem lyapunovQ_def (r : ℝ) : lyapunovQ r = r ^ 2 + r := rfl

/-- Derivative of `NonlocalSelection.lyapunovQ`. -/
theorem hasDerivAt_lyapunovQ (r : ℝ) :
    HasDerivAt lyapunovQ (2 * r + 1) r := by
  have heq : lyapunovQ = fun s : ℝ ↦ s ^ 2 + s := funext lyapunovQ_def
  rw [heq]
  have hadd := (hasDerivAt_pow 2 r).add (hasDerivAt_id' r)
  convert hadd using 1
  norm_num

/-- Differential relation `r * P'(r) + P(r) = Q(r)`. -/
theorem lyapunovP_identity (r : ℝ) :
    r * ((2 / 3 : ℝ) * r + 1 / 2) + lyapunovP r = lyapunovQ r := by
  rw [lyapunovP_def, lyapunovQ_def]
  ring

/-- Coercive mass-weighted difference `Φ r = r * (Q r - P r)`. -/
noncomputable def lyapunovPhi (r : ℝ) : ℝ :=
  r * (lyapunovQ r - lyapunovP r)

/-- Defining equation for `NonlocalSelection.lyapunovPhi`. -/
theorem lyapunovPhi_def (r : ℝ) :
    lyapunovPhi r = r * (lyapunovQ r - lyapunovP r) := rfl

/-- Expanded cubic form of `NonlocalSelection.lyapunovPhi`. -/
theorem lyapunovPhi_eq (r : ℝ) :
    lyapunovPhi r = (2 / 3 : ℝ) * r ^ 3 + (1 / 2 : ℝ) * r ^ 2 := by
  rw [lyapunovPhi_def, lyapunovQ_def, lyapunovP_def]
  ring

/-- Uniform coercivity of `lyapunovPhi` on `[r_m, ∞)` for `0 ≤ r_m`. -/
theorem mul_abs_sub_le_abs_lyapunovPhi_sub {r_m r₁ r₂ : ℝ}
    (hr_m : 0 ≤ r_m) (h₁ : r_m ≤ r₁) (h₂ : r_m ≤ r₂) :
    r_m * |r₁ - r₂| ≤ |lyapunovPhi r₁ - lyapunovPhi r₂| := by
  rw [lyapunovPhi_eq, lyapunovPhi_eq]
  have hfac : (2 / 3 : ℝ) * r₁ ^ 3 + 1 / 2 * r₁ ^ 2 - ((2 / 3 : ℝ) * r₂ ^ 3 + 1 / 2 * r₂ ^ 2) =
      (r₁ - r₂) * ((2 / 3 : ℝ) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + 1 / 2 * (r₁ + r₂)) := by ring
  rw [hfac, abs_mul]
  have hquad : 0 ≤ r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by nlinarith
  have hpos : r_m ≤ (2 / 3 : ℝ) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + 1 / 2 * (r₁ + r₂) := by linarith
  have habs : |(2 / 3 : ℝ) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + 1 / 2 * (r₁ + r₂)| =
      (2 / 3 : ℝ) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + 1 / 2 * (r₁ + r₂) :=
    abs_of_nonneg (hr_m.trans hpos)
  rw [habs, mul_comm r_m |r₁ - r₂|]
  exact mul_le_mul_of_nonneg_left hpos (abs_nonneg _)

/-- Unique nonnegative solution `(-1 + √(1 + 4c)) / 2` to `r * (1 + r) = c` for `c ≥ 0`. -/
noncomputable def posQuadRoot (c : ℝ) : ℝ :=
  (-1 + Real.sqrt (1 + 4 * c)) / 2

/-- Defining equation for `NonlocalSelection.posQuadRoot`. -/
theorem posQuadRoot_def (c : ℝ) :
    posQuadRoot c = (-1 + Real.sqrt (1 + 4 * c)) / 2 := rfl

/-- Positivity of `posQuadRoot c` for `0 < c`. -/
theorem posQuadRoot_pos {c : ℝ} (hc : 0 < c) : 0 < posQuadRoot c := by
  rw [posQuadRoot_def]
  have hsqrt : 1 < Real.sqrt (1 + 4 * c) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one (by linarith)
  linarith

/-- Nonnegativity of `posQuadRoot c` for `0 ≤ c`. -/
theorem posQuadRoot_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ posQuadRoot c := by
  rw [posQuadRoot_def]
  have hsqrt : 1 ≤ Real.sqrt (1 + 4 * c) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 4 * c)
  linarith

/-- `posQuadRoot c` solves `r * (1 + r) = c` for `0 ≤ c`. -/
theorem posQuadRoot_mul_one_add {c : ℝ} (hc : 0 ≤ c) :
    posQuadRoot c * (1 + posQuadRoot c) = c := by
  rw [posQuadRoot_def]
  have hsq : Real.sqrt (1 + 4 * c) ^ 2 = 1 + 4 * c := Real.sq_sqrt (by linarith)
  nlinarith

/-- Uniqueness of the nonnegative root of `r * (1 + r) = c`. -/
theorem eq_posQuadRoot_of_nonneg {r c : ℝ} (hr : 0 ≤ r) (heq : r * (1 + r) = c) :
    r = posQuadRoot c := by
  have hc : 0 ≤ c := by nlinarith
  have hpos : posQuadRoot c * (1 + posQuadRoot c) = c := posQuadRoot_mul_one_add hc
  have hdiff : (r - posQuadRoot c) * (r + posQuadRoot c + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hdiff with h | h
  · exact sub_eq_zero.mp h
  · linarith [posQuadRoot_nonneg hc]

end Lyapunov

/-! ### 3. Borel Measures, Dirac Limit, and Solution Predicate -/

section MeasuresAndSolutions

/-- Borel measure on `ℝ` with nonnegative Lebesgue density `f`. -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Defining equation for `NonlocalSelection.densityMeasure`. -/
theorem densityMeasure_def (f : ℝ → ℝ) :
    densityMeasure f = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := rfl

/-- `densityMeasure f` is finite whenever `f ≥ 0` is Lebesgue integrable. -/
theorem isFiniteMeasure_densityMeasure {f : ℝ → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) :
    IsFiniteMeasure (densityMeasure f) := by
  rw [densityMeasure_def]
  exact isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hf_int.aestronglyMeasurable
      (Eventually.of_forall hf_nn)).mpr hf_int)

/-- `FiniteMeasure ℝ` associated with a nonnegative integrable Lebesgue density `f`. -/
noncomputable def densityFiniteMeasure (f : ℝ → ℝ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) : FiniteMeasure ℝ :=
  ⟨densityMeasure f, isFiniteMeasure_densityMeasure hf_nn hf_int⟩

/-- Coercion to `Measure ℝ` for `NonlocalSelection.densityFiniteMeasure`. -/
@[simp]
theorem toMeasure_densityFiniteMeasure (f : ℝ → ℝ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) :
    (densityFiniteMeasure f hf_nn hf_int : Measure ℝ) = densityMeasure f := rfl

/-- Scaled Dirac finite Borel measure `c • δ_{x₀}` (`0` when `c ≤ 0`). -/
noncomputable def scaledDiracFiniteMeasure (c x₀ : ℝ) : FiniteMeasure ℝ :=
  let δ : FiniteMeasure ℝ := ⟨Measure.dirac x₀, inferInstance⟩
  Real.toNNReal c • δ

/-- Defining equation for `NonlocalSelection.scaledDiracFiniteMeasure`. -/
theorem scaledDiracFiniteMeasure_def (c x₀ : ℝ) :
    let δ : FiniteMeasure ℝ := ⟨Measure.dirac x₀, inferInstance⟩
    scaledDiracFiniteMeasure c x₀ = Real.toNNReal c • δ := rfl

/-- Integration against `densityFiniteMeasure f hf_nn hf_int` multiplies by `f`. -/
theorem integral_densityFiniteMeasure (f : ℝ → ℝ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (g : ℝ → ℝ) :
    ∫ x, g x ∂(densityFiniteMeasure f hf_nn hf_int : Measure ℝ) = ∫ x, f x * g x := by
  rw [toMeasure_densityFiniteMeasure, densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀
      hf_int.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [ENNReal.toReal_ofReal (hf_nn x)]

/-- Integration of a bounded continuous function against `densityFiniteMeasure`. -/
theorem integral_bcf_densityFiniteMeasure (f : ℝ → ℝ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) (φ : ℝ →ᵇ ℝ) :
    ∫ x, φ x ∂(densityFiniteMeasure f hf_nn hf_int : Measure ℝ) = ∫ x, φ x * f x := by
  rw [integral_densityFiniteMeasure]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

/-- Total mass of `densityFiniteMeasure f` equals `∫ x, f x`. -/
theorem coe_mass_densityFiniteMeasure (f : ℝ → ℝ) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) :
    ((densityFiniteMeasure f hf_nn hf_int).mass : ℝ) = ∫ x, f x := by
  have hm : ((densityFiniteMeasure f hf_nn hf_int).mass : ℝ) =
      ((densityFiniteMeasure f hf_nn hf_int : Measure ℝ).real univ) := rfl
  rw [hm, measureReal_def, toMeasure_densityFiniteMeasure, densityMeasure_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hf_int.aestronglyMeasurable]

/-- Integration against `scaledDiracFiniteMeasure c x₀` evaluates at `x₀` scaled by `c`. -/
@[simp]
theorem integral_scaledDiracFiniteMeasure {c : ℝ} (hc : 0 ≤ c) (x₀ : ℝ) (φ : ℝ →ᵇ ℝ) :
    ∫ x, φ x ∂(scaledDiracFiniteMeasure c x₀ : Measure ℝ) = c * φ x₀ := by
  let δ : FiniteMeasure ℝ := ⟨Measure.dirac x₀, inferInstance⟩
  have hdef : scaledDiracFiniteMeasure c x₀ = Real.toNNReal c • δ := rfl
  rw [hdef, FiniteMeasure.toMeasure_smul]
  have hto : (δ : Measure ℝ) = Measure.dirac x₀ := rfl
  rw [hto]
  change ∫ x, φ x ∂((Real.toNNReal c : ℝ≥0∞) • Measure.dirac x₀) = c * φ x₀
  rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal,
    Real.coe_toNNReal c hc, smul_eq_mul]

/-- The support of `densityMeasure f` is contained in `closure {x | 0 < f x}`. -/
theorem support_densityMeasure_subset_closure (f : ℝ → ℝ) :
    (densityMeasure f).support ⊆ closure {x | 0 < f x} := by
  refine Measure.support_subset_of_isClosed isClosed_closure ?_
  rw [mem_ae_iff, densityMeasure_def,
    withDensity_apply _ isClosed_closure.isOpen_compl.measurableSet]
  have hzero : ∀ x ∈ (closure {x | 0 < f x})ᶜ, ENNReal.ofReal (f x) = 0 := fun x hx ↦ by
    refine ENNReal.ofReal_eq_zero.mpr ?_
    by_contra hlt
    exact hx (subset_closure (not_le.mp hlt))
  calc ∫⁻ x in (closure {x | 0 < f x})ᶜ, ENNReal.ofReal (f x)
      = ∫⁻ x in (closure {x | 0 < f x})ᶜ, (0 : ℝ≥0∞) :=
        setLIntegral_congr_fun isClosed_closure.isOpen_compl.measurableSet hzero
    _ = 0 := lintegral_zero

/-- Every point of `closure s` belongs to `(densityMeasure f).support` when `s ⊆ {x | 0 < f x}`
is open and `f` is `AEMeasurable`. -/
theorem closure_subset_support_densityMeasure_of_isOpen {f : ℝ → ℝ} {s : Set ℝ}
    (hf_meas : AEMeasurable f volume) (hs : IsOpen s) (hf_pos : s ⊆ {x | 0 < f x}) :
    closure s ⊆ (densityMeasure f).support := by
  have hsub : s ⊆ (densityMeasure f).support := by
    intro y hy
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_nhds_iff.mp hU
    have hne : (V ∩ s).Nonempty := ⟨y, hyV, hy⟩
    have hopen : IsOpen (V ∩ s) := hV_open.inter hs
    have hvol : 0 < volume (V ∩ s) := hopen.measure_pos volume hne
    have hl : 0 < densityMeasure f (V ∩ s) := by
      rw [densityMeasure_def, withDensity_apply _ hopen.measurableSet]
      by_contra hle
      have h0 : ∫⁻ x in V ∩ s, ENNReal.ofReal (f x) = 0 :=
        le_antisymm (not_lt.mp hle) bot_le
      have hae : ∀ᵐ x ∂volume.restrict (V ∩ s), ENNReal.ofReal (f x) = 0 :=
        (lintegral_eq_zero_iff' hf_meas.restrict.ennreal_ofReal).mp h0
      have hne0 : (volume.restrict (V ∩ s)) ≠ 0 := by
        intro hz
        have hzv : (volume.restrict (V ∩ s)) univ = 0 := by rw [hz]; rfl
        rw [Measure.restrict_apply_univ] at hzv
        exact hvol.ne' hzv
      have : NeZero (volume.restrict (V ∩ s)) := ⟨hne0⟩
      obtain ⟨x, hx0, hxs⟩ := (hae.and (ae_restrict_mem hopen.measurableSet)).exists
      have hpos : 0 < f x := hf_pos hxs.2
      exact absurd hpos (not_lt.mpr (ENNReal.ofReal_eq_zero.mp hx0))
    exact hl.trans_le (measure_mono (inter_subset_left.trans hV_sub))
  exact closure_minimal hsub Measure.isClosed_support

/-- When `{x | 0 < f x}` is open and `f` is `AEMeasurable`, the topological support of
`densityMeasure f` equals `closure {x | 0 < f x}`. -/
theorem support_densityMeasure_eq_closure {f : ℝ → ℝ}
    (hf_meas : AEMeasurable f volume) (hs : IsOpen {x | 0 < f x}) :
    (densityMeasure f).support = closure {x | 0 < f x} :=
  Subset.antisymm (support_densityMeasure_subset_closure f)
    (closure_subset_support_densityMeasure_of_isOpen hf_meas hs Subset.rfl)

/-- If `f ≥ 0` is integrable and `x ∈ (densityMeasure f).support`, then every open neighborhood
`U` of `x` carries strictly positive `f`-mass. -/
theorem setIntegral_pos_of_mem_support_densityMeasure {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    {x : ℝ} (hx : x ∈ (densityMeasure f).support) {U : Set ℝ} (hU : IsOpen U) (hxU : x ∈ U) :
    0 < ∫ y in U, f y := by
  have hpos : 0 < densityMeasure f U := (Measure.mem_support_iff_forall x).mp hx U (hU.mem_nhds hxU)
  rw [densityMeasure_def, withDensity_apply _ hU.measurableSet] at hpos
  have hint_eq : ∫ y in U, f y = (∫⁻ y in U, ENNReal.ofReal (f y)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn)
      hf_int.aestronglyMeasurable.restrict
  have hne_top : ∫⁻ y in U, ENNReal.ofReal (f y) ≠ ∞ := by
    have hlt := (lintegral_ofReal_ne_top_iff_integrable hf_int.aestronglyMeasurable
      (Eventually.of_forall hf_nn)).mpr hf_int
    exact ne_of_lt (lt_of_le_of_lt (setLIntegral_le_lintegral U _) hlt.lt_top)
  rw [hint_eq]
  exact ENNReal.toReal_pos hpos.ne' hne_top

/-- Solution predicate for the nonlocal phenotype selection Cauchy problem:
`u ∈ C([0, ∞); L¹(ℝ))` nonnegative, `u 0 = u₀`, continuous at `t = 0` from the right in `ℝ`,
and solving `∂ₜ u(t, x) = fitness b d c₀ x (totalMass u t) * u(t, x)` for every `x : ℝ` and
`t > 0`. -/
def IsSelectionSolution (b d : ℝ → ℝ) (c₀ : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ x, 0 ≤ u t x) ∧
  (∀ t ≥ 0, Integrable (u t) volume) ∧
  (∀ h_int : ∀ t ≥ 0, Integrable (u t) volume,
    Continuous (fun t : Ici (0 : ℝ) ↦ (h_int t.1 t.2).toL1 (u t.1))) ∧
  (∀ x, u 0 x = u₀ x) ∧
  (∀ x, ContinuousWithinAt (fun t ↦ u t x) (Ici 0) 0) ∧
  (∀ x, ∀ t > 0, HasDerivAt (fun s ↦ u s x) (fitness b d c₀ x (totalMass u t) * u t x) t)

/-- Constructor for `NonlocalSelection.IsSelectionSolution`. -/
theorem IsSelectionSolution.mk {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h_nonneg : ∀ t ≥ 0, ∀ x, 0 ≤ u t x)
    (h_int : ∀ t ≥ 0, Integrable (u t) volume)
    (h_cont : Continuous (fun t : Ici (0 : ℝ) ↦ (h_int t.1 t.2).toL1 (u t.1)))
    (h_init : ∀ x, u 0 x = u₀ x)
    (h_cont0 : ∀ x, ContinuousWithinAt (fun t ↦ u t x) (Ici 0) 0)
    (h_deriv : ∀ x, ∀ t > 0,
      HasDerivAt (fun s ↦ u s x) (fitness b d c₀ x (totalMass u t) * u t x) t) :
    IsSelectionSolution b d c₀ u₀ u :=
  ⟨h_nonneg, h_int, fun _ ↦ h_cont, h_init, h_cont0, h_deriv⟩

/-- Pointwise nonnegativity of a selection solution for `t ≥ 0`. -/
theorem IsSelectionSolution.nonneg {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : 0 ≤ u t x :=
  hu.1 t ht x

/-- Spatial `L¹` integrability of a selection solution for `t ≥ 0`. -/
theorem IsSelectionSolution.integrable {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) {t : ℝ} (ht : 0 ≤ t) : Integrable (u t) volume :=
  hu.2.1 t ht

/-- Continuity of `t ↦ (hu.integrable ht).toL1 (u t)` on `[0, ∞)`. -/
theorem IsSelectionSolution.continuous_lp {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) :
    Continuous (fun t : Ici (0 : ℝ) ↦ (hu.integrable t.2).toL1 (u t.1)) :=
  hu.2.2.1 (fun _ ht ↦ hu.integrable ht)

/-- Pointwise initial condition `u 0 x = u₀ x` for a selection solution. -/
theorem IsSelectionSolution.initial {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) (x : ℝ) : u 0 x = u₀ x :=
  hu.2.2.2.1 x

/-- Right continuity at `t = 0` for each trait `x`. -/
theorem IsSelectionSolution.continuousWithinAt_zero {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d c₀ u₀ u) (x : ℝ) :
    ContinuousWithinAt (fun t ↦ u t x) (Ici 0) 0 :=
  hu.2.2.2.2.1 x

/-- Pointwise ODE relation for `t > 0`. -/
theorem IsSelectionSolution.hasDerivAt_pos {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ u s x) (fitness b d c₀ x (totalMass u t) * u t x) t :=
  hu.2.2.2.2.2 x t ht

/-- Initial trace `u₀` of a selection solution is nonnegative. -/
theorem IsSelectionSolution.nonneg_initial {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) (x : ℝ) : 0 ≤ u₀ x := by
  simpa only [hu.initial] using hu.nonneg le_rfl x

/-- Initial trace `u₀` of a selection solution is Lebesgue integrable. -/
theorem IsSelectionSolution.integrable_initial {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) : Integrable u₀ volume := by
  have heq : u₀ = u 0 := funext fun x ↦ (hu.initial x).symm
  rw [heq]
  exact hu.integrable le_rfl

/-- Total mass `t ↦ totalMass u t` is continuous on `[0, ∞)`. -/
theorem IsSelectionSolution.continuousOn_totalMass {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d c₀ u₀ u) :
    ContinuousOn (totalMass u) (Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Ici (0 : ℝ)).domRestrict (totalMass u) =
      fun t : Ici (0 : ℝ) ↦ ∫ a, ((hu.integrable t.2).toL1 (u t.1)) a := by
    ext t
    rw [domRestrict_apply, totalMass_def, L1.integral_of_fun_eq_integral (hu.integrable t.2)]
  rw [heq]
  exact continuous_integral.comp hu.continuous_lp

/-- Finite Borel measure at time `t` associated with a selection solution (`0` for `t < 0`). -/
noncomputable def solFiniteMeasure {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) (t : ℝ) : FiniteMeasure ℝ :=
  if ht : 0 ≤ t then densityFiniteMeasure (u t) (hu.nonneg ht) (hu.integrable ht) else 0

/-- Simplification of `solFiniteMeasure hu t` for `0 ≤ t`. -/
theorem solFiniteMeasure_of_nonneg {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    solFiniteMeasure hu t = densityFiniteMeasure (u t) (hu.nonneg ht) (hu.integrable ht) := by
  simp only [solFiniteMeasure, ht, ↓reduceDIte]

/-- Integration of a bounded continuous function against `solFiniteMeasure hu t` for `0 ≤ t`. -/
@[simp]
theorem integral_solFiniteMeasure_of_nonneg {b d : ℝ → ℝ} {c₀ : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsSelectionSolution b d c₀ u₀ u) {t : ℝ} (ht : 0 ≤ t) (φ : ℝ →ᵇ ℝ) :
    ∫ x, φ x ∂(solFiniteMeasure hu t : Measure ℝ) = ∫ x, φ x * u t x := by
  rw [solFiniteMeasure_of_nonneg hu ht, integral_bcf_densityFiniteMeasure]

end MeasuresAndSolutions

end Papers.arxiv_2407_00354

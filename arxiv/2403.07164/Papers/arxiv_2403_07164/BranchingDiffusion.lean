module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Garbaczewski, M. Zaba, "Killing versus
   branching: Unexplored facets of diffusive relaxation", arXiv:2403.07164 (v1),
   https://arxiv.org/abs/2403.07164v1, DOI: https://doi.org/10.1103/PhysRevE.110.014127. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Discrete-Time Branching-Killing Diffusion and Trajectory Counting

Formalization of Section III ("Diffusion with killing and branching: Direct path-wise analysis")
of P. Garbaczewski and M. Żaba, *Killing versus branching: Unexplored facets of diffusive
relaxation*, `arXiv:2403.07164v1` (DOI: `10.1103/PhysRevE.110.014127`).

## Main declarations

- **Killing and cloning transition rates** (`Papers.arxiv_2403_07164.killingProb`,
  `Papers.arxiv_2403_07164.cloningProb`,
  `Papers.arxiv_2403_07164.killingProb_mul_cloningProb_eq_zero`):
  mutually exclusive per-step probabilities $p(x) = \min(1, \delta t\,\mathcal{V}(x))$ for
  $\mathcal{V}(x) \ge 0$ and $q(x) = \min(1, -\delta t\,\mathcal{V}(x))$ for $\mathcal{V}(x) < 0$.
- **Branching-killing offspring law and unified mean**
  (`Papers.arxiv_2403_07164.branchingKillingOffspring`,
  `Papers.arxiv_2403_07164.isProbabilityMeasure_branchingKillingOffspring`,
  `Papers.arxiv_2403_07164.expectedOffspring_branchingKillingOffspring_eq`):
  offspring probability measure on $\mathbb{N}$ whose expected offspring count equals
  $1 - \delta t\,\mathcal{V}(x)$ uniformly across both killing and cloning regimes when
  $|\mathcal{V}(x)|\,\delta t \le 1$.
- **Discrete Feynman-Kac branching-killing semigroup**
  (`Papers.arxiv_2403_07164.gaussianWalkStep`,
  `Papers.arxiv_2403_07164.discreteFeynmanKacStep`,
  `Papers.arxiv_2403_07164.discreteFeynmanKacSemigroup`,
  `Papers.arxiv_2403_07164.discreteFeynmanKacStep_harmonic_origin`,
  `Papers.arxiv_2403_07164.discreteFeynmanKacStep_infiniteWell_origin`):
  one-step and $n$-step expected population operators combining Gaussian increments with
  branching-killing weights, recovering the short-time growth factors $1 + \delta t / 2$ and
  $1 + (\pi^2 / 8)\,\delta t$.
- **Coarse-grained spatial histogram conservation**
  (`Papers.arxiv_2403_07164.binWidth`, `Papers.arxiv_2403_07164.histogramBarHeight`,
  `Papers.arxiv_2403_07164.sum_histogramBarHeight_mul_width`):
  exact identity $\sum_{j} h(\Delta x_j)\,\Delta x_j = N(t) / N(0)$ for alive trajectory counts.

## Source correspondence

- `killingbranching.tex`:
  - Section II.C (`\eqref{30}`, `\eqref{31}`, lines 335–344) and Section III.A
    (lines 424–463): `killingProb`, `cloningProb`, `branchingKillingOffspring`,
    `expectedOffspring_branchingKillingOffspring_eq`, `discreteFeynmanKacStep`,
    `discreteFeynmanKacSemigroup`.
  - Section III.B (lines 467–490) and Section III.D (lines 586–592): `binWidth`,
    `histogramBarHeight`, `sum_histogramBarHeight_mul_width`,
    `nonCloningSubinterval_subset_Ioo`.

## Formalization Notes

- None in Section III.
-/

public section

namespace Papers.arxiv_2403_07164

open MeasureTheory ProbabilityTheory Set

/-- Per-step killing probability $p(x) = \min(1, \delta t\,\mathcal{V}(x))$ when
$\mathcal{V}(x) \ge 0$, and $0$ otherwise. -/
noncomputable def killingProb (V : ℝ → ℝ) (dt x : ℝ) : ℝ :=
  if 0 ≤ V x then min 1 (dt * V x) else 0

/-- Per-step cloning (binary branching) probability $q(x) = \min(1, -\delta t\,\mathcal{V}(x))$
when $\mathcal{V}(x) < 0$, and $0$ otherwise. -/
noncomputable def cloningProb (V : ℝ → ℝ) (dt x : ℝ) : ℝ :=
  if V x < 0 then min 1 (-dt * V x) else 0

lemma killingProb_def (V : ℝ → ℝ) (dt x : ℝ) :
    killingProb V dt x = if 0 ≤ V x then min 1 (dt * V x) else 0 := by
  rw [killingProb]

lemma cloningProb_def (V : ℝ → ℝ) (dt x : ℝ) :
    cloningProb V dt x = if V x < 0 then min 1 (-dt * V x) else 0 := by
  rw [cloningProb]

@[simp]
lemma killingProb_of_nonneg {V : ℝ → ℝ} {x : ℝ} (hV : 0 ≤ V x) (dt : ℝ) :
    killingProb V dt x = min 1 (dt * V x) := by
  simp [killingProb, hV]

@[simp]
lemma killingProb_of_neg {V : ℝ → ℝ} {x : ℝ} (hV : V x < 0) (dt : ℝ) :
    killingProb V dt x = 0 := by
  simp [killingProb, not_le.mpr hV]

@[simp]
lemma cloningProb_of_neg {V : ℝ → ℝ} {x : ℝ} (hV : V x < 0) (dt : ℝ) :
    cloningProb V dt x = min 1 (-dt * V x) := by
  simp [cloningProb, hV]

@[simp]
lemma cloningProb_of_nonneg {V : ℝ → ℝ} {x : ℝ} (hV : 0 ≤ V x) (dt : ℝ) :
    cloningProb V dt x = 0 := by
  simp [cloningProb, not_lt.mpr hV]

/-- Killing probability lies in $[0, 1]$ whenever $\delta t \ge 0$. -/
theorem killingProb_nonneg {V : ℝ → ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (x : ℝ) :
    0 ≤ killingProb V dt x := by
  by_cases hV : 0 ≤ V x
  · rw [killingProb_of_nonneg hV]
    exact le_min zero_le_one (mul_nonneg hdt hV)
  · rw [killingProb_of_neg (lt_of_not_ge hV)]

theorem killingProb_le_one (V : ℝ → ℝ) (dt x : ℝ) :
    killingProb V dt x ≤ 1 := by
  by_cases hV : 0 ≤ V x
  · rw [killingProb_of_nonneg hV]
    exact min_le_left 1 _
  · rw [killingProb_of_neg (lt_of_not_ge hV)]
    exact zero_le_one

/-- Cloning probability lies in $[0, 1]$ whenever $\delta t \ge 0$. -/
theorem cloningProb_nonneg {V : ℝ → ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (x : ℝ) :
    0 ≤ cloningProb V dt x := by
  by_cases hV : V x < 0
  · rw [cloningProb_of_neg hV]
    have hneg : 0 ≤ -dt * V x := by nlinarith
    exact le_min zero_le_one hneg
  · rw [cloningProb_of_nonneg (le_of_not_gt hV)]

theorem cloningProb_le_one (V : ℝ → ℝ) (dt x : ℝ) :
    cloningProb V dt x ≤ 1 := by
  by_cases hV : V x < 0
  · rw [cloningProb_of_neg hV]
    exact min_le_left 1 _
  · rw [cloningProb_of_nonneg (le_of_not_gt hV)]
    exact zero_le_one

/-- Killing and cloning events are mutually exclusive at every space-time point. -/
theorem killingProb_mul_cloningProb_eq_zero (V : ℝ → ℝ) (dt x : ℝ) :
    killingProb V dt x * cloningProb V dt x = 0 := by
  by_cases hV : 0 ≤ V x
  · simp [cloningProb_of_nonneg hV]
  · simp [killingProb_of_neg (lt_of_not_ge hV)]

private noncomputable def ternaryOffspringMeasure (p₀ p₁ p₂ : ℝ) : Measure ℕ :=
  ENNReal.ofReal p₀ • Measure.dirac 0 +
    ENNReal.ofReal p₁ • Measure.dirac 1 +
    ENNReal.ofReal p₂ • Measure.dirac 2

private lemma isProbabilityMeasure_ternaryOffspringMeasure
    {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) :
    IsProbabilityMeasure (ternaryOffspringMeasure p₀ p₁ p₂) where
  measure_univ := by
    simp only [ternaryOffspringMeasure, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp₀ hp₁, ← ENNReal.ofReal_add (add_nonneg hp₀ hp₁) hp₂,
      hsum, ENNReal.ofReal_one]

private lemma integrable_smul_dirac_natCast (p : ℝ) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (ENNReal.ofReal p • Measure.dirac m) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

private lemma integral_ternaryOffspringMeasure
    {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) :
    (∫ k : ℕ, (k : ℝ) ∂(ternaryOffspringMeasure p₀ p₁ p₂)) = p₁ + 2 * p₂ := by
  have hint₀ := integrable_smul_dirac_natCast p₀ 0
  have hint₁ := integrable_smul_dirac_natCast p₁ 1
  have hint₂ := integrable_smul_dirac_natCast p₂ 2
  simp only [ternaryOffspringMeasure]
  rw [integral_add_measure (hint₀.add_measure hint₁) hint₂,
    integral_add_measure hint₀ hint₁,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁, ENNReal.toReal_ofReal hp₂,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Offspring count probability measure on $\mathbb{N}$ for the discrete-time branching-killing
process on domain $D \subseteq \mathbb{R}$ with potential $V$ and time step $\delta t$:
- Outside $D$ (absorbing boundary): $0$ offspring with probability $1$.
- Inside $D$ with $V(x) \ge 0$: $0$ offspring with prob $p(x)$, $1$ with prob $1 - p(x)$.
- Inside $D$ with $V(x) < 0$: $1$ offspring with prob $1 - q(x)$, $2$ with prob $q(x)$. -/
noncomputable def branchingKillingOffspring (D : Set ℝ) (V : ℝ → ℝ) (dt x : ℝ) : Measure ℕ := by
  classical
  exact if x ∈ D then
    if 0 ≤ V x then
      let p := killingProb V dt x
      ternaryOffspringMeasure p (1 - p) 0
    else
      let q := cloningProb V dt x
      ternaryOffspringMeasure 0 (1 - q) q
  else
    Measure.dirac 0

lemma branchingKillingOffspring_of_notMem {D : Set ℝ} {x : ℝ} (hx : x ∉ D)
    (V : ℝ → ℝ) (dt : ℝ) :
    branchingKillingOffspring D V dt x = Measure.dirac 0 := by
  classical
  simp [branchingKillingOffspring, hx]

/-- For every $\delta t \ge 0$ and $x \in \mathbb{R}$, `branchingKillingOffspring D V dt x`
is a bona fide probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_branchingKillingOffspring
    (D : Set ℝ) (V : ℝ → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (x : ℝ) :
    IsProbabilityMeasure (branchingKillingOffspring D V dt x) := by
  classical
  simp only [branchingKillingOffspring]
  split_ifs with hx hV
  · refine isProbabilityMeasure_ternaryOffspringMeasure
      (killingProb_nonneg hdt x)
      (sub_nonneg.mpr (killingProb_le_one V dt x))
      le_rfl ?_
    ring
  · refine isProbabilityMeasure_ternaryOffspringMeasure
      le_rfl
      (sub_nonneg.mpr (cloningProb_le_one V dt x))
      (cloningProb_nonneg hdt x) ?_
    ring
  · infer_instance

/-- Expected offspring count $\mathbb{E}[K] = \int_{\mathbb{N}} k\,d\mu(k)$ of an offspring
measure $\mu$ on $\mathbb{N}$. -/
noncomputable def expectedOffspring (μ : Measure ℕ) : ℝ :=
  ∫ k : ℕ, (k : ℝ) ∂μ

lemma expectedOffspring_def (μ : Measure ℕ) :
    expectedOffspring μ = ∫ k : ℕ, (k : ℝ) ∂μ := by
  rw [expectedOffspring]

lemma expectedOffspring_nonneg (μ : Measure ℕ) : 0 ≤ expectedOffspring μ :=
  integral_nonneg fun k ↦ Nat.cast_nonneg k

/-- Outside the survival domain $D$, trajectories are killed with probability $1$
(zero expected offspring). -/
theorem expectedOffspring_branchingKillingOffspring_of_notMem
    {D : Set ℝ} {x : ℝ} (hx : x ∉ D) (V : ℝ → ℝ) (dt : ℝ) :
    expectedOffspring (branchingKillingOffspring D V dt x) = 0 := by
  rw [expectedOffspring_def, branchingKillingOffspring_of_notMem hx V dt, integral_dirac]
  simp

/-- Unified expected offspring multiplicity: for any $x \in D$ with $0 \le \delta t$ and
$\delta t \cdot |V(x)| \le 1$, the expected number of offspring at $x$ equals $1 - \delta t\,V(x)$
in both the killing ($V(x) \ge 0$) and cloning ($V(x) < 0$) regimes. -/
theorem expectedOffspring_branchingKillingOffspring_eq
    {D : Set ℝ} {x : ℝ} (hx : x ∈ D) {V : ℝ → ℝ} {dt : ℝ}
    (hdt : 0 ≤ dt) (hbound : dt * |V x| ≤ 1) :
    expectedOffspring (branchingKillingOffspring D V dt x) = 1 - dt * V x := by
  classical
  simp only [expectedOffspring_def, branchingKillingOffspring, hx, ↓reduceIte]
  split_ifs with hV
  · have hp_nonneg : 0 ≤ killingProb V dt x := killingProb_nonneg hdt x
    have hp_le : killingProb V dt x ≤ 1 := killingProb_le_one V dt x
    rw [integral_ternaryOffspringMeasure hp_nonneg (sub_nonneg.mpr hp_le) le_rfl]
    rw [killingProb_of_nonneg hV, abs_of_nonneg hV] at *
    rw [min_eq_right hbound]
    ring
  · have hVneg : V x < 0 := lt_of_not_ge hV
    have hq_nonneg : 0 ≤ cloningProb V dt x := cloningProb_nonneg hdt x
    have hq_le : cloningProb V dt x ≤ 1 := cloningProb_le_one V dt x
    rw [integral_ternaryOffspringMeasure le_rfl (sub_nonneg.mpr hq_le) hq_nonneg]
    rw [cloningProb_of_neg hVneg]
    have hneg_le : -dt * V x ≤ 1 := by
      rw [abs_of_neg hVneg] at hbound
      linarith
    rw [min_eq_right hneg_le]
    ring

/-- One-step Gaussian displacement expectation $f \mapsto \mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}
[f(x + \sqrt{\delta t}\,\xi)]$. -/
noncomputable def gaussianWalkStep (dt : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u, f (x + Real.sqrt dt * u) ∂(gaussianReal 0 1)

lemma gaussianWalkStep_def (dt : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    gaussianWalkStep dt f x = ∫ u, f (x + Real.sqrt dt * u) ∂(gaussianReal 0 1) := by
  rw [gaussianWalkStep]

@[simp]
lemma gaussianWalkStep_one (dt x : ℝ) :
    gaussianWalkStep dt (fun _ ↦ (1 : ℝ)) x = 1 := by
  simp [gaussianWalkStep]

lemma gaussianWalkStep_nonneg (dt : ℝ) {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ gaussianWalkStep dt f x :=
  integral_nonneg fun u ↦ hf (x + Real.sqrt dt * u)

/-- One-step discrete Feynman-Kac branching-killing expectation operator:
$(P_{\delta t} f)(x) = m_{\delta t}(x)\,\mathbb{E}_{\xi \sim \mathcal{N}(0, 1)}
[f(x + \sqrt{\delta t}\,\xi)]$. -/
noncomputable def discreteFeynmanKacStep
    (D : Set ℝ) (V : ℝ → ℝ) (dt : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  expectedOffspring (branchingKillingOffspring D V dt x) * gaussianWalkStep dt f x

lemma discreteFeynmanKacStep_def
    (D : Set ℝ) (V : ℝ → ℝ) (dt : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    discreteFeynmanKacStep D V dt f x =
      expectedOffspring (branchingKillingOffspring D V dt x) *
        gaussianWalkStep dt f x := by
  rw [discreteFeynmanKacStep]

/-- $n$-step discrete Feynman-Kac branching-killing expectation semigroup
$(P_{\delta t}^{[n]} f)(x)$, giving the expected sum of $f$ over all alive offspring at time
$n\,\delta t$ starting from $x$. -/
noncomputable def discreteFeynmanKacSemigroup
    (D : Set ℝ) (V : ℝ → ℝ) (dt : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (discreteFeynmanKacStep D V dt)^[n] f x

@[simp]
lemma discreteFeynmanKacSemigroup_zero (D : Set ℝ) (V : ℝ → ℝ) (dt : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    discreteFeynmanKacSemigroup D V dt 0 f x = f x := by
  rw [discreteFeynmanKacSemigroup, Function.iterate_zero, id_eq]

lemma discreteFeynmanKacSemigroup_succ (D : Set ℝ) (V : ℝ → ℝ) (dt : ℝ) (n : ℕ)
    (f : ℝ → ℝ) (x : ℝ) :
    discreteFeynmanKacSemigroup D V dt (n + 1) f x =
      discreteFeynmanKacStep D V dt (discreteFeynmanKacSemigroup D V dt n f) x := by
  rw [discreteFeynmanKacSemigroup, Function.iterate_succ_apply']
  rfl

/-- Chapman-Kolmogorov / semigroup property for the discrete branching-killing operator. -/
theorem discreteFeynmanKacSemigroup_add (D : Set ℝ) (V : ℝ → ℝ) (dt : ℝ) (m n : ℕ)
    (f : ℝ → ℝ) (x : ℝ) :
    discreteFeynmanKacSemigroup D V dt (m + n) f x =
      discreteFeynmanKacSemigroup D V dt m (discreteFeynmanKacSemigroup D V dt n f) x := by
  rw [discreteFeynmanKacSemigroup, Function.iterate_add_apply]
  rfl

/-- Positivity preservation of the $n$-step discrete Feynman-Kac branching-killing semigroup. -/
theorem discreteFeynmanKacSemigroup_nonneg (D : Set ℝ) (V : ℝ → ℝ) (dt : ℝ) (n : ℕ)
    {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ discreteFeynmanKacSemigroup D V dt n f x := by
  induction n generalizing f x with
  | zero => exact hf x
  | succ n ih =>
    rw [discreteFeynmanKacSemigroup_succ]
    exact mul_nonneg (expectedOffspring_nonneg _) (gaussianWalkStep_nonneg dt (ih hf) x)

/-- Short-time population growth factor at the origin for the shifted harmonic potential
$\mathcal{V}(x) = \frac{1}{2}(x^2 - 1)$: $(P_{\delta t}\mathbf{1})(0) = 1 + \delta t / 2$. -/
theorem discreteFeynmanKacStep_harmonic_origin {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt2 : dt ≤ 2) :
    discreteFeynmanKacStep univ (fun x ↦ (1 / 2 : ℝ) * (x ^ 2 - 1)) dt (fun _ ↦ 1) 0 =
      1 + dt / 2 := by
  rw [discreteFeynmanKacStep_def, gaussianWalkStep_one, mul_one]
  have hbound : dt * |(1 / 2 : ℝ) * ((0 : ℝ) ^ 2 - 1)| ≤ 1 := by
    norm_num
    linarith
  rw [expectedOffspring_branchingKillingOffspring_eq (mem_univ (0 : ℝ)) hdt0 hbound]
  ring

/-- Short-time population growth factor at the origin for the shifted infinite well potential
$\mathcal{V}(x) = -\pi^2 / 8$ on $(-1, 1)$:
$(P_{\delta t}\mathbf{1})(0) = 1 + (\pi^2/8)\,\delta t$. -/
theorem discreteFeynmanKacStep_infiniteWell_origin
    {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt_ub : dt * (Real.pi ^ 2 / 8) ≤ 1) :
    discreteFeynmanKacStep (Ioo (-1) 1) (fun _ ↦ -(Real.pi ^ 2 / 8)) dt (fun _ ↦ 1) 0 =
      1 + (Real.pi ^ 2 / 8) * dt := by
  rw [discreteFeynmanKacStep_def, gaussianWalkStep_one, mul_one]
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbound : dt * |-(Real.pi ^ 2 / 8)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact hdt_ub
  rw [expectedOffspring_branchingKillingOffspring_eq h0 hdt0 hbound]
  ring

/-- Spatial coarse-graining bin width $\Delta_t x = (x_{\max} - x_{\min}) / M$ for $M$ equal
subintervals. -/
noncomputable def binWidth (xMin xMax : ℝ) (M : ℕ) : ℝ :=
  (xMax - xMin) / (M : ℝ)

lemma binWidth_def (xMin xMax : ℝ) (M : ℕ) :
    binWidth xMin xMax M = (xMax - xMin) / (M : ℝ) := by
  rw [binWidth]

/-- Normalized histogram bar height $h(\Delta x) = n(\Delta x) / (\Delta x \cdot N(0))$ measuring
relative alive trajectory density per unit spatial length. -/
noncomputable def histogramBarHeight (nBin : ℕ) (dx : ℝ) (nInit : ℕ) : ℝ :=
  (nBin : ℝ) / (dx * (nInit : ℝ))

lemma histogramBarHeight_def (nBin : ℕ) (dx : ℝ) (nInit : ℕ) :
    histogramBarHeight nBin dx nInit = (nBin : ℝ) / (dx * (nInit : ℝ)) := by
  rw [histogramBarHeight]

/-- Exact trajectory mass conservation under spatial coarse-graining: summing
$h(\Delta x_j)\,\Delta x_j$ over all $M$ bins recovers the relative alive trajectory count
$N(t) / N(0)$. -/
theorem sum_histogramBarHeight_mul_width {M : ℕ} (nBin : Fin M → ℕ)
    {dx : ℝ} (hdx : dx ≠ 0) {nInit : ℕ} (hnInit : nInit ≠ 0) :
    (∑ j : Fin M, histogramBarHeight (nBin j) dx nInit * dx) =
      ((∑ j : Fin M, nBin j : ℕ) : ℝ) / (nInit : ℝ) := by
  have hnInit_real : (nInit : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnInit
  have hterm : ∀ j : Fin M,
      histogramBarHeight (nBin j) dx nInit * dx = (nBin j : ℝ) / (nInit : ℝ) := by
    intro j
    rw [histogramBarHeight_def]
    field_simp [hdx, hnInit_real]
  simp_rw [hterm, ← Finset.sum_div, Nat.cast_sum]

/-- The non-cloning reduced interval $[-1 + \varepsilon, 1 - \varepsilon]$ used in Section III.D
lies strictly inside the absorbing interval $(-1, 1)$ whenever $0 < \varepsilon$. -/
theorem nonCloningSubinterval_subset_Ioo {ε : ℝ} (hε0 : 0 < ε) :
    Icc (-1 + ε) (1 - ε) ⊆ Ioo (-1) 1 := by
  intro x hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

end Papers.arxiv_2403_07164

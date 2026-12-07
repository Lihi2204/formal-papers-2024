module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. O. Heymans, N. F. Svaiter, B. F.
   Svaiter, A. M. S. Macêdo, "Bounds in partition functions of the continuous random field Ising
   model", arXiv:2408.14184 (v1), https://arxiv.org/abs/2408.14184v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14184.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Distributional Zeta-Function and Gaussian Disorder Integration

This module formalizes the foundational analytical identities of G. O. Heymans, N. F. Svaiter,
B. F. Svaiter, and A. M. S. Macêdo, *"Bounds in partition functions of the continuous random
field Ising model"* (`arXiv:2408.14184v1`), proved under standard Lean axioms:

- **Discrete RFIM & Gaussian disorder moments**: positivity of `rfimPartitionFunction`, probability
  measure property of `gaussianDisorderMeasure`, vanishing mean $\mathbb{E}[h_i] = 0$, diagonal
  two-point correlation $\mathbb{E}[h_i h_j] = \sigma^2 \delta_{ij}$, and the linear moment
  generating functional $\mathbb{E}[\exp(\sum_i a_i h_i)] = \exp(\frac{\sigma^2}{2}\sum_i a_i^2)$.
- **Distributional zeta-function**: normalization $\Psi(0) = 1$, differentiation under the
  disorder expectation at $s = 0$ giving $\Psi'(0) = -F$ (repairing the missing minus sign in
  Eq. (10) of `arXiv:2408.14184v1`), the exponential-integral series expansion of the quenched free
  energy with Euler–Mascheroni constant $-\gamma$ and remainder $R(c) = -\mathbb{E}[E_1(cZ)]$, and
  the large-$c$ tail decay $R(c) \to 0$ as $c \to +\infty$.
- **Lattice functional integrals & $k$-field effective action**: integrability and strict
  positivity of `latticePartitionFunction` for positive semidefinite kinetic operators and
  $\lambda_0 > 0$, integrability of $\exp(-S_{\mathrm{eff},\Lambda}^{(k)})$, and exact Gaussian
  disorder integration $\mathbb{E}[Z_\Lambda(j, h)^k] = \int \exp(-S_{\mathrm{eff},\Lambda}^{(k)})$.

## Source correspondence

- `main.tex` (`arXiv:2408.14184v1`, lines 159–181 and 338–388):
  - Eq. (1) & unlabelled equations (`main.tex:159–180`): `rfimPartitionFunction_pos`,
    `gaussianDisorderMeasure_isProbability`, `integral_coord_gaussianDisorderMeasure`,
    `integral_mul_coords_gaussianDisorderMeasure`, `mgf_linear_gaussianDisorderMeasure`.
  - Eqs. (9)–(10) (`main.tex:340–350`): `distributionalZeta_zero`,
    `hasDerivAt_distributionalZeta_zero`, `deriv_distributionalZeta_zero`.
  - Eqs. (11)–(12) (`main.tex:355–364`): `quenchedFreeEnergy_eq_tsum_add_remainder`,
    `abs_zetaRemainder_le`, `tendsto_zetaRemainder_atTop`.
  - Eqs. (13)–(14) (`main.tex:377–387`): `integrable_exp_neg_latticeDisorderedAction`,
    `latticePartitionFunction_pos`, `integrable_exp_neg_latticeEffectiveAction`,
    `expectation_latticePartitionFunction_pow_eq`.
-/

namespace Papers.arxiv_2408_14184

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

public section

/-! ### Discrete RFIM Partition Function & Gaussian Disorder Moments -/

/-- Strict positivity $Z(\beta, h) > 0$ of the discrete random field Ising model partition
function on any finite vertex set. -/
theorem rfimPartitionFunction_pos {V : Type*} [Fintype V] [DecidableEq V] (β J : ℝ)
    (edges : Finset (V × V)) (h : V → ℝ) :
    0 < rfimPartitionFunction β J edges h := by
  rw [rfimPartitionFunction_apply]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private instance instIsProbSiteGaussian (σ : ℝ) :
    IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- The centered product Gaussian disorder measure `gaussianDisorderMeasure ι σ` is a
probability measure. -/
scoped instance instIsProbabilityMeasureGaussianDisorderMeasure (ι : Type*) [Fintype ι] (σ : ℝ) :
    IsProbabilityMeasure (gaussianDisorderMeasure ι σ) := by
  rw [gaussianDisorderMeasure_def]
  infer_instance

/-- Named theorem asserting that `gaussianDisorderMeasure ι σ` is a probability measure. -/
theorem gaussianDisorderMeasure_isProbability (ι : Type*) [Fintype ι] (σ : ℝ) :
    IsProbabilityMeasure (gaussianDisorderMeasure ι σ) :=
  instIsProbabilityMeasureGaussianDisorderMeasure ι σ

/-- Zero mean $\mathbb{E}[h_i] = 0$ of each disorder coordinate under
`gaussianDisorderMeasure ι σ`. -/
theorem integral_coord_gaussianDisorderMeasure {ι : Type*} [Fintype ι] (σ : ℝ) (i : ι) :
    ∫ h, h i ∂gaussianDisorderMeasure ι σ = 0 := by
  rw [gaussianDisorderMeasure_def, integral_eval]
  exact integral_id_gaussianReal (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩)

private lemma integral_sq_gaussianReal_zero (σ : ℝ) :
    ∫ x : ℝ, x * x ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ = σ ^ 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  have hsq : (fun ω : ℝ ↦ (ω - 0) ^ 2) = fun ω : ℝ ↦ ω * ω := by ext ω; ring
  rw [hsq] at hvar
  exact hvar

/-- Two-point correlation function $\mathbb{E}[h_i h_j] = \sigma^2 \delta_{ij}$ for i.i.d.
centered Gaussian disorder. -/
theorem integral_mul_coords_gaussianDisorderMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) (i j : ι) :
    ∫ h, h i * h j ∂gaussianDisorderMeasure ι σ = if i = j then σ ^ 2 else 0 := by
  rw [gaussianDisorderMeasure_def]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]
    have hcomp := integral_comp_eval
      (μ := fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (i := i)
      (f := fun x : ℝ ↦ x * x)
      (by fun_prop : Measurable fun x : ℝ ↦ x * x).aestronglyMeasurable
    rw [hcomp, integral_sq_gaussianReal_zero]
  · simp only [hij, ↓reduceIte]
    let f : ι → ℝ → ℝ := fun k x ↦ (if k = i then x else 1) * (if k = j then x else 1)
    have hprod : ∀ h : ι → ℝ, ∏ k : ι, f k (h k) = h i * h j := by
      intro h
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp
    simp_rw [← hprod]
    rw [integral_fintype_prod_eq_prod f
      (μ := fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [f, ↓reduceIte, hij, mul_one]
    exact integral_id_gaussianReal (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩)

/-- Moment generating functional $\mathbb{E}[\exp(\sum_i a_i h_i)] =
\exp(\frac{\sigma^2}{2}\sum_i a_i^2)$ of the centered product Gaussian disorder measure. -/
theorem mgf_linear_gaussianDisorderMeasure {ι : Type*} [Fintype ι] (σ : ℝ) (a : ι → ℝ) :
    ∫ h, Real.exp (∑ i : ι, a i * h i) ∂gaussianDisorderMeasure ι σ =
      Real.exp ((σ ^ 2 / 2) * ∑ i : ι, a i ^ 2) := by
  rw [gaussianDisorderMeasure_def]
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i x ↦ Real.exp (a i * x))
    (μ := fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)]
  have hterm : ∀ i : ι,
      (∫ x : ℝ, Real.exp (a i * x) ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
        Real.exp (σ ^ 2 * a i ^ 2 / 2) := by
    intro i
    have hmgf := congr_fun
      (mgf_fun_id_gaussianReal (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩)) (a i)
    dsimp [mgf] at hmgf
    rwa [zero_mul, zero_add] at hmgf
  simp_rw [hterm, ← Real.exp_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### Distributional Zeta-Function Derivative & Series Expansion -/

/-- Normalization $\Psi(0) = 1$ of the distributional zeta-function under a probability
measure. -/
theorem distributionalZeta_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) :
    distributionalZeta P Z 0 = 1 := by
  rw [distributionalZeta_apply]
  simp

/-- Derivative of the distributional zeta-function at $s = 0$: $\Psi'(0) = -F$, where
$F = \mathbb{E}[\ln Z]$ is the quenched free energy. -/
theorem hasDerivAt_distributionalZeta_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (_hZ : ∀ ω, 0 < Z ω)
    (hlog : Integrable (fun ω ↦ Real.log (Z ω)) P)
    {δ : ℝ} (hδ : 0 < δ) {g : Ω → ℝ} (hg_int : Integrable g P)
    (hg_dom : ∀ ω, |Real.log (Z ω)| * Real.exp (δ * |Real.log (Z ω)|) ≤ g ω) :
    HasDerivAt (distributionalZeta P Z) (-quenchedFreeEnergy P Z) 0 := by
  let F : ℝ → Ω → ℝ := fun s ω ↦ Real.exp (-s * Real.log (Z ω))
  let F' : ℝ → Ω → ℝ := fun s ω ↦ -Real.log (Z ω) * Real.exp (-s * Real.log (Z ω))
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ), AEStronglyMeasurable (F s) P :=
    Filter.Eventually.of_forall fun s ↦
      Real.continuous_exp.comp_aestronglyMeasurable (hlog.aestronglyMeasurable.const_mul (-s))
  have hF_int : Integrable (F 0) P := by
    have h0 : F 0 = fun _ ↦ (1 : ℝ) := by ext ω; simp [F]
    rw [h0]
    exact integrable_const (1 : ℝ)
  have hF'_meas : AEStronglyMeasurable (F' 0) P := by
    have h0 : F' 0 = fun ω ↦ -Real.log (Z ω) := by ext ω; simp [F']
    rw [h0]
    exact hlog.neg.aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂P, ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖F' s ω‖ ≤ g ω := by
    refine Filter.Eventually.of_forall fun ω s hs ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    rw [Real.norm_eq_abs, abs_mul, abs_neg, Real.abs_exp]
    have harg : -s * Real.log (Z ω) ≤ δ * |Real.log (Z ω)| := by
      calc -s * Real.log (Z ω)
        _ ≤ |-s * Real.log (Z ω)| := le_abs_self _
        _ = |s| * |Real.log (Z ω)| := by rw [abs_mul, abs_neg]
        _ ≤ δ * |Real.log (Z ω)| :=
          mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
    calc |Real.log (Z ω)| * Real.exp (-s * Real.log (Z ω))
      _ ≤ |Real.log (Z ω)| * Real.exp (δ * |Real.log (Z ω)|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (abs_nonneg _)
      _ ≤ g ω := hg_dom ω
  have h_diff : ∀ᵐ ω ∂P, ∀ s ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (F · ω) (F' s ω) s := by
    refine Filter.Eventually.of_forall fun ω s _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ -t * Real.log (Z ω)) (-Real.log (Z ω)) s := by
      simpa using ((hasDerivAt_id s).neg.mul_const (Real.log (Z ω)))
    have hcomp :
        HasDerivAt (Real.exp ∘ fun t : ℝ ↦ -t * Real.log (Z ω))
          (Real.exp (-s * Real.log (Z ω)) * (-Real.log (Z ω))) s :=
      (Real.hasDerivAt_exp (-s * Real.log (Z ω))).comp s hlin
    refine hcomp.congr_deriv ?_
    dsimp [F']
    ring
  obtain ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hδ) hF_meas hF_int hF'_meas h_bound hg_int h_diff
  have heq_fn : (fun s : ℝ ↦ ∫ ω, F s ω ∂P) = distributionalZeta P Z := by
    ext s
    rw [distributionalZeta_apply]
  have heq_val : ∫ ω, F' 0 ω ∂P = -quenchedFreeEnergy P Z := by
    rw [quenchedFreeEnergy_apply, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [F']
  rw [heq_fn, heq_val] at hderiv
  exact hderiv

/-- Explicit value $\Psi'(0) = -F$ of the derivative of the distributional zeta-function at
$s = 0$. -/
theorem deriv_distributionalZeta_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (hZ : ∀ ω, 0 < Z ω)
    (hlog : Integrable (fun ω ↦ Real.log (Z ω)) P)
    {δ : ℝ} (hδ : 0 < δ) {g : Ω → ℝ} (hg_int : Integrable g P)
    (hg_dom : ∀ ω, |Real.log (Z ω)| * Real.exp (δ * |Real.log (Z ω)|) ≤ g ω) :
    deriv (distributionalZeta P Z) 0 = -quenchedFreeEnergy P Z :=
  (hasDerivAt_distributionalZeta_zero P Z hZ hlog hδ hg_int hg_dom).deriv

private lemma norm_expIntegralTerm_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ‖(-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))‖ ≤
      x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg hx _), abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (pow_nonneg hx _) (by positivity)
    (le_mul_of_one_le_left (by positivity) hn1)

private lemma sum_range_pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ n ∈ Finset.range N, x ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp x := by
  calc ∑ n ∈ Finset.range N, x ^ (n + 1) / ((n + 1).factorial : ℝ)
    _ ≤ ∑ k ∈ Finset.range (N + 1), x ^ k / (k.factorial : ℝ) := by
      rw [Finset.sum_range_succ' (fun k ↦ x ^ k / (k.factorial : ℝ))]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, le_add_iff_nonneg_right]
      exact zero_le_one
    _ ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx (N + 1)

private lemma integrable_range_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ n : ℕ, Integrable (f n) P) (N : ℕ) :
    Integrable (fun ω ↦ ∑ n ∈ Finset.range N, f n ω) P := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf N)

private lemma integral_range_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ n : ℕ, Integrable (f n) P) (N : ℕ) :
    ∫ ω, (∑ n ∈ Finset.range N, f n ω) ∂P = ∑ n ∈ Finset.range N, ∫ ω, f n ω ∂P := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum P f hf N) (hf N), ih]

/-- Series representation of the quenched free energy $F = \mathbb{E}[\ln Z]$ in terms of
positive partition-function moments $\mathbb{E}[Z^{n+1}]$ and the remainder
$R(c) = -\mathbb{E}[E_1(cZ)]$:
$$F = \sum_{n=0}^{\infty} \frac{(-1)^n c^{n+1}}{(n+1)(n+1)!}\mathbb{E}[Z^{n+1}]
  - \ln c - \gamma + R(c).$$ -/
theorem quenchedFreeEnergy_eq_tsum_add_remainder {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) {Z : Ω → ℝ}
    (hZ_meas : Measurable Z) (hZ : ∀ ω, 0 < Z ω)
    (hlog : Integrable (fun ω ↦ Real.log (Z ω)) P)
    (hexp : Integrable (fun ω ↦ Real.exp (c * Z ω)) P) :
    quenchedFreeEnergy P Z =
      (∑' n : ℕ, (-1 : ℝ) ^ n * c ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) *
        ∫ ω, Z ω ^ (n + 1) ∂P) -
      Real.log c - Real.eulerMascheroniConstant + zetaRemainder P Z c := by
  let a : ℕ → Ω → ℝ := fun n ω ↦
    (-1 : ℝ) ^ n * (c * Z ω) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
  have ha_meas : ∀ n : ℕ, Measurable (a n) := fun n ↦ by fun_prop
  have ha_norm_le_exp : ∀ (n : ℕ) (ω : Ω), ‖a n ω‖ ≤ Real.exp (c * Z ω) := by
    intro n ω
    have hnn : 0 ≤ c * Z ω := mul_nonneg hc.le (hZ ω).le
    calc ‖a n ω‖
      _ ≤ (c * Z ω) ^ (n + 1) / ((n + 1).factorial : ℝ) := norm_expIntegralTerm_le hnn n
      _ ≤ ∑ k ∈ Finset.range (n + 2), (c * Z ω) ^ k / (k.factorial : ℝ) :=
        Finset.single_le_sum (f := fun k ↦ (c * Z ω) ^ k / (k.factorial : ℝ))
          (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
      _ ≤ Real.exp (c * Z ω) := Real.sum_le_exp_of_nonneg hnn (n + 2)
  have ha_int : ∀ n : ℕ, Integrable (a n) P := fun n ↦
    hexp.mono' (ha_meas n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ha_norm_le_exp n ω)
  have ha_sum_norm : Summable (fun n : ℕ ↦ ∫ ω, ‖a n ω‖ ∂P) := by
    refine summable_of_sum_range_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (c := ∫ ω, Real.exp (c * Z ω) ∂P) fun N ↦ ?_
    rw [← integral_range_sum P (fun n ω ↦ ‖a n ω‖) (fun n ↦ (ha_int n).norm) N]
    refine integral_mono (integrable_range_sum P (fun n ω ↦ ‖a n ω‖)
      (fun n ↦ (ha_int n).norm) N) hexp fun ω ↦ ?_
    have hnn : 0 ≤ c * Z ω := mul_nonneg hc.le (hZ ω).le
    calc ∑ n ∈ Finset.range N, ‖a n ω‖
      _ ≤ ∑ n ∈ Finset.range N, (c * Z ω) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        Finset.sum_le_sum fun n _ ↦ norm_expIntegralTerm_le hnn n
      _ ≤ Real.exp (c * Z ω) := sum_range_pow_div_factorial_le_exp hnn N
  have htsum_eq :
      (∑' n : ℕ, ∫ ω, a n ω ∂P) = ∫ ω, (∑' n : ℕ, a n ω) ∂P :=
    integral_tsum_of_summable_integral_norm ha_int ha_sum_norm
  have ha_summable_pt : ∀ ω : Ω, Summable (fun n : ℕ ↦ a n ω) := by
    intro ω
    have hnn : 0 ≤ c * Z ω := mul_nonneg hc.le (hZ ω).le
    exact Summable.of_norm_bounded
      (g := fun n ↦ (c * Z ω) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (summable_of_sum_range_le (fun _ ↦ by positivity)
        (sum_range_pow_div_factorial_le_exp hnn))
      (fun n ↦ norm_expIntegralTerm_le hnn n)
  have htsum_meas : Measurable (fun ω ↦ ∑' n : ℕ, a n ω) :=
    measurable_of_tendsto_metrizable (f := fun N ω ↦ ∑ n ∈ Finset.range N, a n ω)
      (fun N ↦ by fun_prop)
      (tendsto_pi_nhds.mpr fun ω ↦ (ha_summable_pt ω).hasSum.tendsto_sum_nat)
  have htsum_int : Integrable (fun ω ↦ ∑' n : ℕ, a n ω) P := by
    refine hexp.mono' htsum_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ c * Z ω := mul_nonneg hc.le (hZ ω).le
    have hsum_abs : Summable (fun n : ℕ ↦ ‖a n ω‖) := (ha_summable_pt ω).norm
    calc ‖∑' n : ℕ, a n ω‖
      _ ≤ ∑' n : ℕ, ‖a n ω‖ := norm_tsum_le_tsum_norm hsum_abs
      _ ≤ Real.exp (c * Z ω) :=
        Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun u ↦ by
          obtain ⟨N, hsub⟩ := Finset.exists_nat_subset_range u
          calc ∑ n ∈ u, ‖a n ω‖
            _ ≤ ∑ n ∈ Finset.range N, ‖a n ω‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
            _ ≤ ∑ n ∈ Finset.range N, (c * Z ω) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
              Finset.sum_le_sum fun n _ ↦ norm_expIntegralTerm_le hnn n
            _ ≤ Real.exp (c * Z ω) := sum_range_pow_div_factorial_le_exp hnn N
  have hpt : ∀ ω : Ω, Real.expIntegralE1 (c * Z ω) =
      -Real.eulerMascheroniConstant - Real.log c - Real.log (Z ω) + ∑' n : ℕ, a n ω := by
    intro ω
    rw [Real.expIntegralE1_eq_tsum (mul_pos hc (hZ ω)), Real.log_mul hc.ne' (hZ ω).ne']
    dsimp [a]
    ring
  have hE1_int : Integrable (fun ω ↦ Real.expIntegralE1 (c * Z ω)) P := by
    have hfn : (fun ω ↦ Real.expIntegralE1 (c * Z ω)) =
        fun ω ↦ -Real.eulerMascheroniConstant - Real.log c - Real.log (Z ω) + ∑' n : ℕ, a n ω :=
      funext hpt
    rw [hfn]
    exact (((integrable_const _).sub (integrable_const _)).sub hlog).add htsum_int
  have hlog_eq : (fun ω : Ω ↦ Real.log (Z ω)) =
      fun ω : Ω ↦ (∑' n : ℕ, a n ω) - Real.log c - Real.eulerMascheroniConstant -
        Real.expIntegralE1 (c * Z ω) := funext fun ω ↦ by linarith [hpt ω]
  rw [quenchedFreeEnergy_apply, zetaRemainder_apply]
  have hint_log : ∫ ω, Real.log (Z ω) ∂P =
      (∫ ω, (∑' n : ℕ, a n ω) ∂P) - Real.log c - Real.eulerMascheroniConstant -
        ∫ ω, Real.expIntegralE1 (c * Z ω) ∂P := by
    rw [hlog_eq,
      integral_sub
        (f := fun ω ↦ (∑' n : ℕ, a n ω) - Real.log c - Real.eulerMascheroniConstant)
        (g := fun ω ↦ Real.expIntegralE1 (c * Z ω))
        ((htsum_int.sub (integrable_const _)).sub (integrable_const _)) hE1_int,
      integral_sub
        (f := fun ω ↦ (∑' n : ℕ, a n ω) - Real.log c)
        (g := fun _ ↦ Real.eulerMascheroniConstant)
        (htsum_int.sub (integrable_const _)) (integrable_const _),
      integral_sub
        (f := fun ω ↦ ∑' n : ℕ, a n ω)
        (g := fun _ ↦ Real.log c)
        htsum_int (integrable_const _)]
    simp
  rw [hint_log, ← htsum_eq]
  have hterm : ∀ n : ℕ,
      ∫ ω, a n ω ∂P =
        (-1 : ℝ) ^ n * c ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) *
          ∫ ω, Z ω ^ (n + 1) ∂P := by
    intro n
    have ha_fac : ∀ ω : Ω, a n ω =
        ((-1 : ℝ) ^ n * c ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) *
          Z ω ^ (n + 1) := by
      intro ω
      dsimp [a]
      rw [mul_pow]
      ring
    simp_rw [ha_fac]
    exact integral_const_mul _ _
  simp_rw [hterm]
  ring

private lemma measurable_expIntegralSeries_series :
    Measurable (fun x : ℝ ↦
      ∑' n : ℕ, (-1 : ℝ) ^ n * x ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N x ↦ ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)))
    (fun N ↦ by fun_prop)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hsum : Summable (fun n : ℕ ↦
      (-1 : ℝ) ^ n * x ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))) := by
    refine Summable.of_norm_bounded
      (g := fun n ↦ |x| ^ (n + 1) / ((n + 1).factorial : ℝ))
      (summable_of_sum_range_le (fun _ ↦ by positivity)
        (sum_range_pow_div_factorial_le_exp (abs_nonneg x)))
      (fun n ↦ ?_)
    have hbound := norm_expIntegralTerm_le (abs_nonneg x) n
    simpa [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one] using hbound
  exact hsum.hasSum.tendsto_sum_nat

private lemma aestronglyMeasurable_expIntegralE1_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {c : ℝ} (hc : 0 < c) {Z : Ω → ℝ}
    (hZ_meas : AEStronglyMeasurable Z P) (hZ : ∀ᵐ ω ∂P, 0 < Z ω) :
    AEStronglyMeasurable (fun ω ↦ Real.expIntegralE1 (c * Z ω)) P := by
  let S : ℝ → ℝ := fun y ↦ -Real.eulerMascheroniConstant - Real.log y +
    ∑' n : ℕ, (-1 : ℝ) ^ n * y ^ (n + 1) / (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ))
  have hS_meas : Measurable S :=
    ((measurable_const.sub Real.measurable_log).add measurable_expIntegralSeries_series)
  have hae : (fun ω ↦ S (c * Z ω)) =ᵐ[P] fun ω ↦ Real.expIntegralE1 (c * Z ω) :=
    hZ.mono fun ω hω ↦ (Real.expIntegralE1_eq_tsum (mul_pos hc hω)).symm
  exact ((hS_meas.comp_aemeasurable
    (hZ_meas.const_mul c).aemeasurable).aestronglyMeasurable).congr hae

/-- Upper bound $|R(c)| \le \mathbb{E}[e^{-c Z} / (c Z)]$ on the distributional zeta-function
remainder for $c > 0$. -/
theorem abs_zetaRemainder_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {c : ℝ} (hc : 0 < c) {Z : Ω → ℝ}
    (hZ_meas : AEStronglyMeasurable Z P) (hZ : ∀ᵐ ω ∂P, 0 < Z ω)
    (hint : Integrable (fun ω ↦ Real.exp (-c * Z ω) / (c * Z ω)) P) :
    |zetaRemainder P Z c| ≤ ∫ ω, Real.exp (-c * Z ω) / (c * Z ω) ∂P := by
  rw [zetaRemainder_apply, abs_neg, ← Real.norm_eq_abs]
  have hE1_meas := aestronglyMeasurable_expIntegralE1_mul hc hZ_meas hZ
  have hE1_bound : ∀ᵐ ω ∂P, ‖Real.expIntegralE1 (c * Z ω)‖ ≤ Real.exp (-c * Z ω) / (c * Z ω) := by
    refine hZ.mono fun ω hω ↦ ?_
    have hcZ : 0 < c * Z ω := mul_pos hc hω
    rw [Real.norm_of_nonneg (Real.expIntegralE1_pos hcZ).le]
    simpa [neg_mul] using Real.expIntegralE1_le_exp_neg_div hcZ
  have hE1_int : Integrable (fun ω ↦ Real.expIntegralE1 (c * Z ω)) P :=
    hint.mono' hE1_meas hE1_bound
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae hE1_int.norm hint hE1_bound)

/-- Asymptotic vanishing $\lim_{c \to +\infty} R(c) = 0$ of the distributional zeta-function
remainder when $Z^{-1}$ is integrable. -/
theorem tendsto_zetaRemainder_atTop {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z P) (hZ : ∀ᵐ ω ∂P, 0 < Z ω)
    (hinv : Integrable (fun ω ↦ (Z ω)⁻¹) P) :
    Tendsto (zetaRemainder P Z) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun c : ℝ ↦ c⁻¹ * ∫ ω, (Z ω)⁻¹ ∂P) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (∫ ω, (Z ω)⁻¹ ∂P)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
  have hc : 0 < c := zero_lt_one.trans_le hc1
  rw [Real.norm_eq_abs]
  have hbound : ∀ᵐ ω ∂P, Real.exp (-c * Z ω) / (c * Z ω) ≤ c⁻¹ * (Z ω)⁻¹ := by
    refine hZ.mono fun ω hω ↦ ?_
    have hcZ : 0 < c * Z ω := mul_pos hc hω
    have hexp_le : Real.exp (-c * Z ω) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-c * Z ω) / (c * Z ω)
      _ ≤ 1 / (c * Z ω) := div_le_div_of_nonneg_right hexp_le hcZ.le
      _ = c⁻¹ * (Z ω)⁻¹ := by rw [one_div, mul_inv_rev, mul_comm]
  have hint_dom : Integrable (fun ω ↦ c⁻¹ * (Z ω)⁻¹) P := hinv.const_mul c⁻¹
  have hint_quot : Integrable (fun ω ↦ Real.exp (-c * Z ω) / (c * Z ω)) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (-c * Z ω) / (c * Z ω)) P := by
      simp_rw [div_eq_mul_inv]
      exact (Real.continuous_exp.comp_aestronglyMeasurable (hZ_meas.const_mul (-c))).mul
        (hZ_meas.const_mul c).inv₀
    refine hint_dom.mono' hmeas ?_
    filter_upwards [hZ, hbound] with ω hω hle
    rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (mul_pos hc hω).le)]
    exact hle
  calc |zetaRemainder P Z c|
    _ ≤ ∫ ω, Real.exp (-c * Z ω) / (c * Z ω) ∂P :=
      abs_zetaRemainder_le P hc hZ_meas hZ hint_quot
    _ ≤ ∫ ω, c⁻¹ * (Z ω)⁻¹ ∂P := integral_mono_ae hint_quot hint_dom hbound
    _ = c⁻¹ * ∫ ω, (Z ω)⁻¹ ∂P := integral_const_mul _ _

/-! ### Lattice Partition Function Positivity & Gaussian Disorder Integration -/

private lemma quartic_quad_linear_le {a q b t : ℝ} (ha : 0 < a) :
    -a * t ^ 4 + q * t ^ 2 + b * t ≤ -a * t ^ 2 + ((q + 2 * a) ^ 2 + b ^ 2) / (4 * a) := by
  have h1 : 0 ≤ (2 * a * t ^ 2 - (q + 2 * a)) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (2 * a * t - b) ^ 2 := sq_nonneg _
  have h4a : 0 < 4 * a := by positivity
  have hmain : -a * t ^ 4 + (q + a) * t ^ 2 + b * t ≤ ((q + 2 * a) ^ 2 + b ^ 2) / (4 * a) := by
    rw [le_div_iff₀ h4a]
    nlinarith
  linarith

private lemma continuous_latticeDisorderedAction {Λ : Type*} [Fintype Λ]
    (K : Matrix Λ Λ ℝ) (lam₀ : ℝ) (j h : Λ → ℝ) :
    Continuous (fun φ : Λ → ℝ ↦ -latticeDisorderedAction K lam₀ φ h + ∑ x : Λ, j x * φ x) := by
  simp_rw [latticeDisorderedAction_apply, latticePureAction_apply]
  fun_prop

private lemma continuous_latticeEffectiveAction {Λ : Type*} [Fintype Λ] (k : ℕ)
    (K : Matrix Λ Λ ℝ) (lam₀ σ : ℝ) (j : Λ → ℝ) :
    Continuous (fun Φ : Fin k → Λ → ℝ ↦ -latticeEffectiveAction k K lam₀ σ Φ j) := by
  simp_rw [latticeEffectiveAction_apply, latticePureAction_apply]
  fun_prop

private lemma integrable_prod_exp_neg_mul_sq {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a) :
    Integrable (fun φ : ι → ℝ ↦ ∏ x : ι, Real.exp (-a * φ x ^ 2)) := by
  rw [MeasureTheory.volume_pi]
  exact MeasureTheory.Integrable.fintype_prod fun _ : ι ↦ integrable_exp_neg_mul_sq ha

/-- Lebesgue integrability of the disordered Boltzmann weight
$\varphi \mapsto \exp(-S_\Lambda(\varphi, h) + \sum_{x \in \Lambda} j(x)\varphi(x))$ on
$\mathbb{R}^\Lambda$ whenever the kinetic matrix $K$ is positive semidefinite and
$\lambda_0 > 0$. -/
theorem integrable_exp_neg_latticeDisorderedAction {Λ : Type*} [Fintype Λ]
    (K : Matrix Λ Λ ℝ) (hK : ∀ φ : Λ → ℝ, 0 ≤ ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (j h : Λ → ℝ) :
    Integrable (fun φ : Λ → ℝ ↦
      Real.exp (-latticeDisorderedAction K lam₀ φ h + ∑ x : Λ, j x * φ x)) := by
  let a : ℝ := lam₀ / 24
  have ha : 0 < a := by dsimp [a]; positivity
  let C : ℝ := ∑ x : Λ, ((0 + 2 * a) ^ 2 + (j x - h x) ^ 2) / (4 * a)
  have hdom_int : Integrable (fun φ : Λ → ℝ ↦ Real.exp C * ∏ x : Λ, Real.exp (-a * φ x ^ 2)) :=
    (integrable_prod_exp_neg_mul_sq ha).const_mul (Real.exp C)
  refine hdom_int.mono'
    (Real.continuous_exp.comp (continuous_latticeDisorderedAction K lam₀ j h)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun φ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [latticeDisorderedAction_apply, latticePureAction_apply]
  have hK_nonneg : 0 ≤ (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y :=
    mul_nonneg (by positivity) (hK φ)
  have hsum : -(lam₀ / 24) * ∑ x : Λ, φ x ^ 4 - ∑ x : Λ, h x * φ x + ∑ x : Λ, j x * φ x =
      ∑ x : Λ, (-a * φ x ^ 4 + 0 * φ x ^ 2 + (j x - h x) * φ x) := by
    simp only [a, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hbound_sum :
      ∑ x : Λ, (-a * φ x ^ 4 + 0 * φ x ^ 2 + (j x - h x) * φ x) ≤
        C + ∑ x : Λ, -a * φ x ^ 2 := by
    dsimp [C]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    linarith [quartic_quad_linear_le (q := 0) (b := j x - h x) (t := φ x) ha]
  linarith

/-- Strict positivity $Z_\Lambda(j, h) > 0$ of the lattice-regularized generating functional
for positive semidefinite kinetic operator $K$ and $\lambda_0 > 0$. -/
theorem latticePartitionFunction_pos {Λ : Type*} [Fintype Λ]
    (K : Matrix Λ Λ ℝ) (hK : ∀ φ : Λ → ℝ, 0 ≤ ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (j h : Λ → ℝ) :
    0 < latticePartitionFunction K lam₀ j h := by
  rw [latticePartitionFunction_apply]
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 0)
    (Real.continuous_exp.comp (continuous_latticeDisorderedAction K lam₀ j h))
    (integrable_exp_neg_latticeDisorderedAction K hK hlam j h)
    (fun _ ↦ Real.exp_nonneg _) (Real.exp_pos _).ne'

/-- Lebesgue integrability of the $k$-field effective Boltzmann weight
$\Phi \mapsto \exp(-S_{\mathrm{eff},\Lambda}^{(k)}(\Phi, j))$ on $(\mathbb{R}^\Lambda)^k$
for positive semidefinite kinetic operator $K$ and $\lambda_0 > 0$. -/
theorem integrable_exp_neg_latticeEffectiveAction {Λ : Type*} [Fintype Λ] (k : ℕ)
    (K : Matrix Λ Λ ℝ) (hK : ∀ φ : Λ → ℝ, 0 ≤ ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    Integrable (fun Φ : Fin k → Λ → ℝ ↦ Real.exp (-latticeEffectiveAction k K lam₀ σ Φ j)) := by
  let a : ℝ := lam₀ / 24
  have ha : 0 < a := by dsimp [a]; positivity
  let q : ℝ := (σ ^ 2 / 2) * (k : ℝ)
  let C : ℝ := ∑ _ : Fin k, ∑ x : Λ, ((q + 2 * a) ^ 2 + j x ^ 2) / (4 * a)
  have hprod_int :
      Integrable (fun Φ : Fin k → Λ → ℝ ↦ ∏ i : Fin k, ∏ x : Λ, Real.exp (-a * Φ i x ^ 2)) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod fun _ : Fin k ↦ integrable_prod_exp_neg_mul_sq ha
  refine (hprod_int.const_mul (Real.exp C)).mono'
    (Real.continuous_exp.comp (continuous_latticeEffectiveAction k K lam₀ σ j)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun Φ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  simp_rw [← Real.exp_sum]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [latticeEffectiveAction_apply]
  simp_rw [latticePureAction_apply]
  have hK_sum : 0 ≤ ∑ i : Fin k, (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (hK (Φ i))
  have hcs : ∀ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, Φ i x ^ 2 := by
    intro x
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k))) (f := fun i ↦ Φ i x)
  have hquad : (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 ≤
      ∑ i : Fin k, ∑ x : Λ, q * Φ i x ^ 2 := by
    calc (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2
      _ ≤ (σ ^ 2 / 2) * ∑ x : Λ, (k : ℝ) * ∑ i : Fin k, Φ i x ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hcs x) (by positivity)
      _ = ∑ i : Fin k, ∑ x : Λ, q * Φ i x ^ 2 := by
        rw [Finset.sum_comm]
        simp only [q, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hcoord :
      -(∑ i : Fin k, (a * ∑ x : Λ, Φ i x ^ 4)) + (∑ i : Fin k, ∑ x : Λ, q * Φ i x ^ 2) +
        (∑ i : Fin k, ∑ x : Λ, Φ i x * j x) ≤
        C + ∑ i : Fin k, ∑ x : Λ, -a * Φ i x ^ 2 := by
    dsimp [C]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hpt := quartic_quad_linear_le (q := q) (b := j x) (t := Φ i x) ha
    linarith
  have hdecomp :
      -(∑ i : Fin k, ((1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y +
          (lam₀ / 24) * ∑ x : Λ, Φ i x ^ 4) -
        (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 -
        ∑ i : Fin k, ∑ x : Λ, Φ i x * j x) =
      -(∑ i : Fin k, (1 / 2 : ℝ) * ∑ x : Λ, ∑ y : Λ, Φ i x * K x y * Φ i y) -
        (∑ i : Fin k, a * ∑ x : Λ, Φ i x ^ 4) +
        (σ ^ 2 / 2) * ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 +
        ∑ i : Fin k, ∑ x : Λ, Φ i x * j x := by
    dsimp [a]
    rw [Finset.sum_add_distrib]
    ring
  linarith

/-- Exact Gaussian disorder integration identity (Eqs. (13)–(14), `main.tex:377–387`):
$$\mathbb{E}\!\left[Z_\Lambda(j, h)^k\right] =
  \int \prod_{i=1}^k d\varphi_i\,\exp\!\left(-S_{\mathrm{eff},\Lambda}^{(k)}(\Phi, j)\right).$$ -/
theorem expectation_latticePartitionFunction_pow_eq {Λ : Type*} [Fintype Λ] (k : ℕ)
    (K : Matrix Λ Λ ℝ) (hK : ∀ φ : Λ → ℝ, 0 ≤ ∑ x : Λ, ∑ y : Λ, φ x * K x y * φ y)
    {lam₀ : ℝ} (hlam : 0 < lam₀) (σ : ℝ) (j : Λ → ℝ) :
    ∫ h, latticePartitionFunction K lam₀ j h ^ k ∂gaussianDisorderMeasure Λ σ =
      ∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeEffectiveAction k K lam₀ σ Φ j) := by
  let μ : Measure (Λ → ℝ) := gaussianDisorderMeasure Λ σ
  let ν : Measure (Fin k → Λ → ℝ) := volume
  let A : (Fin k → Λ → ℝ) → ℝ := fun Φ ↦
    Real.exp (-(∑ i : Fin k, latticePureAction K lam₀ (Φ i)) +
      ∑ i : Fin k, ∑ x : Λ, Φ i x * j x)
  let G : (Λ → ℝ) → (Fin k → Λ → ℝ) → ℝ := fun h Φ ↦
    ∏ i : Fin k, Real.exp (-latticeDisorderedAction K lam₀ (Φ i) h + ∑ x : Λ, j x * Φ i x)
  have hG_fac : ∀ (h : Λ → ℝ) (Φ : Fin k → Λ → ℝ),
      G h Φ = A Φ * Real.exp (∑ x : Λ, (-∑ i : Fin k, Φ i x) * h x) := by
    intro h Φ
    dsimp [G, A]
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    have hcomm : ∑ i : Fin k, ∑ x : Λ, h x * Φ i x = ∑ x : Λ, (∑ i : Fin k, Φ i x) * h x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hjcomm : ∑ i : Fin k, ∑ x : Λ, j x * Φ i x = ∑ i : Fin k, ∑ x : Λ, Φ i x * j x :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    simp only [latticeDisorderedAction_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      neg_mul]
    linarith
  have hinner : ∀ Φ : Fin k → Λ → ℝ,
      ∫ h, G h Φ ∂μ = Real.exp (-latticeEffectiveAction k K lam₀ σ Φ j) := by
    intro Φ
    simp_rw [hG_fac]
    rw [integral_const_mul]
    have hmgf : ∫ h, Real.exp (∑ x : Λ, (-∑ i : Fin k, Φ i x) * h x) ∂μ =
        Real.exp ((σ ^ 2 / 2) * ∑ x : Λ, (-∑ i : Fin k, Φ i x) ^ 2) :=
      mgf_linear_gaussianDisorderMeasure σ (fun x : Λ ↦ -∑ i : Fin k, Φ i x)
    rw [hmgf]
    dsimp [A]
    rw [← Real.exp_add]
    congr 1
    have hsq : ∑ x : Λ, (-∑ i : Fin k, Φ i x) ^ 2 = ∑ x : Λ, (∑ i : Fin k, Φ i x) ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ neg_sq _
    simp only [hsq, latticeEffectiveAction_apply]
    ring
  have hG_int_h : ∀ Φ : Fin k → Λ → ℝ, Integrable (fun h ↦ G h Φ) μ := by
    intro Φ
    have hfn : (fun h ↦ G h Φ) =
        fun h ↦ A Φ * ∏ x : Λ, Real.exp ((-∑ i : Fin k, Φ i x) * h x) := by
      ext h
      rw [hG_fac, Real.exp_sum]
    rw [hfn]
    have hpi : Integrable (fun h : Λ → ℝ ↦ ∏ x : Λ, Real.exp ((-∑ i : Fin k, Φ i x) * h x)) μ := by
      dsimp [μ]
      rw [gaussianDisorderMeasure_def]
      exact MeasureTheory.Integrable.fintype_prod
        (f := fun (x : Λ) (t : ℝ) ↦ Real.exp ((-∑ i : Fin k, Φ i x) * t))
        (μ := fun _ : Λ ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
        fun x : Λ ↦ integrable_exp_mul_gaussianReal (-∑ i : Fin k, Φ i x)
    exact hpi.const_mul (A Φ)
  have hG_cont : Continuous (Function.uncurry G) := by
    change Continuous (fun p : (Λ → ℝ) × (Fin k → Λ → ℝ) ↦
      ∏ i : Fin k, Real.exp (-latticeDisorderedAction K lam₀ (p.2 i) p.1 + ∑ x : Λ, j x * p.2 i x))
    simp_rw [latticeDisorderedAction_apply, latticePureAction_apply]
    fun_prop
  have hG_norm_int : Integrable (fun Φ ↦ ∫ h, ‖G h Φ‖ ∂μ) ν := by
    have heq : (fun Φ ↦ ∫ h, ‖G h Φ‖ ∂μ) =
        fun Φ ↦ Real.exp (-latticeEffectiveAction k K lam₀ σ Φ j) := by
      ext Φ
      have hpos : ∀ h, ‖G h Φ‖ = G h Φ := fun h ↦
        Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
      simp_rw [hpos]
      exact hinner Φ
    rw [heq]
    exact integrable_exp_neg_latticeEffectiveAction k K hK hlam σ j
  have hG_prod_int : Integrable (Function.uncurry G) (μ.prod ν) :=
    (integrable_prod_iff' hG_cont.aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall hG_int_h, hG_norm_int⟩
  have hpow : ∀ h : Λ → ℝ, latticePartitionFunction K lam₀ j h ^ k = ∫ Φ, G h Φ ∂ν := by
    intro h
    rw [latticePartitionFunction_apply]
    simpa [G, ν] using
      (MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin k)
        (fun φ : Λ → ℝ ↦
          Real.exp (-latticeDisorderedAction K lam₀ φ h + ∑ x : Λ, j x * φ x))).symm
  calc ∫ h, latticePartitionFunction K lam₀ j h ^ k ∂gaussianDisorderMeasure Λ σ
    _ = ∫ h, (∫ Φ, G h Φ ∂ν) ∂μ := by
      simp_rw [hpow]
      rfl
    _ = ∫ Φ, (∫ h, G h Φ ∂μ) ∂ν := integral_integral_swap hG_prod_int
    _ = ∫ Φ : Fin k → Λ → ℝ, Real.exp (-latticeEffectiveAction k K lam₀ σ Φ j) := by
      simp_rw [hinner]
      rfl

end

end Papers.arxiv_2408_14184

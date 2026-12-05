module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lamperski, Siddharth Salapaka,
   "Function Gradient Approximation with Random Shallow ReLU Networks with Control
   Applications", arXiv:2410.05071 (v1), https://arxiv.org/abs/2410.05071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2410_05071/README.md. -/
public import Papers.arxiv_2410_05071.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Integral Representation and Frequency Moment Bounds (Lemma 1)
Formalizes the Fourier frequency moment bounds (Section II-A, lines 225–229 and 392, citing
Equation (6a) of Lamperski–Lekang 2024), Fourier inversion, uniform and Lipschitz bounds on $f$,
differentiability and integral representation of $\nabla f$, the one-dimensional Taylor–ReLU
identities on $[-R, R]$, and **Lemma 1** (`\label{lem:integral}`, Section II-C, lines 315–346) for
`arXiv:2410.05071v1`. -/
@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Real InnerProductSpace Function
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Gradient Topology Interval
namespace Papers.arxiv_2410_05071
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
/-! ### 1. One-Dimensional Radial Integral Bound -/
private lemma hasDerivAt_neg_inv {r : ℝ} (hr : r ∈ Ici (1 : ℝ)) : HasDerivAt (fun x : ℝ ↦ -x⁻¹) ((r
  ^ 2)⁻¹) r := by
  have hr0 : r ≠ 0 := by linarith [mem_Ici.mp hr]
  convert (hasDerivAt_inv hr0).neg using 1; ring
private lemma integrableOn_Ioi_one_inv_sq : IntegrableOn (fun r : ℝ ↦ (r ^ 2)⁻¹) (Ioi (1 : ℝ))
  volume := integrableOn_Ioi_deriv_of_nonneg' (fun _ hr ↦ hasDerivAt_neg_inv hr) (fun _ _ ↦ by
  positivity) (by simpa using tendsto_inv_atTop_zero.neg)
private lemma setIntegral_Ioi_one_inv_sq : ∫ r in Ioi (1 : ℝ), (r ^ 2)⁻¹ = 1 := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun _ hr ↦ hasDerivAt_neg_inv hr) (fun _ _ ↦ by
    positivity) (by simpa using tendsto_inv_atTop_zero.neg)]; norm_num
private lemma pow_div_one_add_pow_le_one {m k : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : r ^ m / (1
  + r ^ k) ≤ 1 := div_le_one_of_le₀ ((pow_le_one₀ hr0 hr1).trans (le_add_of_nonneg_right
  (pow_nonneg hr0 k))) (by positivity)
private lemma pow_div_one_add_pow_le_inv_sq {n k i : ℕ} (hn : 0 < n) (hk : n + 3 ≤ k) (hi : i ≤ 2)
  {r : ℝ} (hr : 1 ≤ r) : r ^ (n - 1 + i) / (1 + r ^ k) ≤ (r ^ 2)⁻¹ := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hpow : r ^ (n - 1 + i) * r ^ 2 ≤ 1 + r ^ k := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hr (by omega)).trans (le_add_of_nonneg_left zero_le_one)
  rwa [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
private lemma integrableOn_Ioc_pow_div_one_add_pow (n k i : ℕ) : IntegrableOn (fun r : ℝ ↦ r ^ (n -
  1 + i) / (1 + r ^ k)) (Ioc (0 : ℝ) 1) volume := by
  refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr0 : 0 ≤ r := hr.1.le
  rw [Real.norm_of_nonneg (by positivity)]; exact pow_div_one_add_pow_le_one hr0 hr.2
private lemma integrableOn_Ioi_one_pow_div_one_add_pow {n k i : ℕ} (hn : 0 < n) (hk : n + 3 ≤ k)
  (hi : i ≤ 2) : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1 + i) / (1 + r ^ k)) (Ioi (1 : ℝ)) volume :=
  by
  refine integrableOn_Ioi_one_inv_sq.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr1 : 1 ≤ r := (mem_Ioi.mp hr).le
  have hr0 : 0 ≤ r := zero_le_one.trans hr1
  rw [Real.norm_of_nonneg (by positivity)]; exact pow_div_one_add_pow_le_inv_sq hn hk hi hr1
/-- For $n \ge 1$, $k \ge n + 3$, and $i \le 2$, $r \mapsto \frac{r^{n-1+i}}{1 + r^k}$ is
  integrable on $(0, \infty)$. -/
theorem integrableOn_pow_div_one_add_pow {n k i : ℕ} (hn : 0 < n) (hk : n + 3 ≤ k) (hi : i ≤ 2) :
  IntegrableOn (fun r : ℝ ↦ r ^ (n - 1 + i) / (1 + r ^ k)) (Ioi (0 : ℝ)) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (integrableOn_Ioc_pow_div_one_add_pow n k i).union
    (integrableOn_Ioi_one_pow_div_one_add_pow hn hk hi)
/-- For $n \ge 1$, $k \ge n + 3$, and $i \le 2$, $\int_0^\infty \frac{r^{n-1+i}}{1 + r^k}\,dr \le
  2$. -/
theorem setIntegral_Ioi_pow_div_one_add_pow_le {n k i : ℕ} (hn : 0 < n) (hk : n + 3 ≤ k) (hi : i ≤
  2) : ∫ r in Ioi (0 : ℝ), r ^ (n - 1 + i) / (1 + r ^ k) ≤ 2 := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (integrableOn_Ioc_pow_div_one_add_pow n k i)
    (integrableOn_Ioi_one_pow_div_one_add_pow hn hk hi)]
  have h1 : ∫ r in Ioc (0 : ℝ) 1, r ^ (n - 1 + i) / (1 + r ^ k) ≤ 1 := by
    refine (setIntegral_mono_ae_restrict (integrableOn_Ioc_pow_div_one_add_pow n k i)
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp)) ?_).trans_eq (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact pow_div_one_add_pow_le_one hr.1.le hr.2
  have h2 : ∫ r in Ioi (1 : ℝ), r ^ (n - 1 + i) / (1 + r ^ k) ≤ 1 := by
    refine (setIntegral_mono_ae_restrict (integrableOn_Ioi_one_pow_div_one_add_pow hn hk hi)
      integrableOn_Ioi_one_inv_sq ?_).trans_eq setIntegral_Ioi_one_inv_sq
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact pow_div_one_add_pow_le_inv_sq hn hk hi (mem_Ioi.mp hr).le
  linarith
/-! ### 2. Polar Coordinate Radial-Spherical Frequency Moment Bounds -/
/-- Under Assumption 1, $\hat{f}$ is continuous on $\mathbb{R}^n$. -/
theorem continuous_fourierTransform {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) : Continuous (fourierTransform f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
  hf.2.2.2.1.ofReal
/-- Pointwise decay bound $|\hat{f}(\omega)| \le \frac{\rho}{1 + \|\omega\|_2^k}$. -/
theorem norm_fourierTransform_le_div {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (ω : EuclideanSpace ℝ (Fin n)) : ‖fourierTransform f ω‖ ≤ ρ
  / (1 + ‖ω‖ ^ k) := (le_div_iff₀ (by positivity)).mpr (hf.2.2.2.2 ω)
private abbrev rayMoment {n : ℕ} (f : E n → ℝ) (i : ℕ) (α : UnitSphere n) (r : ℝ) : ℝ := r ^ (n -
  1) * (‖fourierTransform f (r • (α : E n))‖ * (2 * Real.pi * r) ^ i)
private lemma rayMoment_le {n k i : ℕ} {f : E n → ℝ} {ρ : ℝ} (hf : SatisfiesSmoothnessAssumption f
  k ρ) (α : UnitSphere n) {r : ℝ} (hr : 0 ≤ r) : rayMoment f i α r ≤ (2 * Real.pi) ^ i * ρ * (r ^
  (n - 1 + i) / (1 + r ^ k)) := by
  have hnorm : ‖r • (α : E n)‖ = r := by
    rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_of_nonneg hr]
  have hft : ‖fourierTransform f (r • (α : E n))‖ ≤ ρ / (1 + r ^ k) := by
    simpa [hnorm] using norm_fourierTransform_le_div hf (r • (α : E n))
  unfold rayMoment
  calc r ^ (n - 1) * (‖fourierTransform f (r • (α : E n))‖ * (2 * Real.pi * r) ^ i)
    _ ≤ r ^ (n - 1) * ((ρ / (1 + r ^ k)) * (2 * Real.pi * r) ^ i) := by gcongr
    _ = (2 * Real.pi) ^ i * ρ * (r ^ (n - 1 + i) / (1 + r ^ k)) := by rw [mul_pow, pow_add]; ring
private lemma integrableOn_rayMoment {n k i : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (hi : i ≤ 2) (α : UnitSphere n) : IntegrableOn (rayMoment f
  i α) (Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (rayMoment f i α) := by have := continuous_fourierTransform hf; fun_prop
  refine ((integrableOn_pow_div_one_add_pow hn hf.1 hi).const_mul ((2 * Real.pi) ^ i * ρ)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 ≤ r := (mem_Ioi.mp hr).le
  rw [Real.norm_of_nonneg (by positivity)]; exact rayMoment_le hf α hr0
private lemma setIntegral_Ioi_rayMoment_le {n k i : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (hi : i ≤ 2) (α : UnitSphere n) : ∫ r in Ioi (0 : ℝ),
  rayMoment f i α r ≤ 2 * (2 * Real.pi) ^ i * ρ := by
  have hρ : 0 ≤ (2 * Real.pi) ^ i * ρ := by have := hf.2.1; positivity
  refine (setIntegral_mono_ae_restrict (integrableOn_rayMoment hn hf hi α)
    ((integrableOn_pow_div_one_add_pow hn hf.1 hi).const_mul ((2 * Real.pi) ^ i * ρ)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact rayMoment_le hf α (mem_Ioi.mp hr).le
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (setIntegral_Ioi_pow_div_one_add_pow_le hn hf.1 hi)
      hρ).trans_eq (by ring)
private lemma integrable_radial_moment_bound {n k i : ℕ} (hn : 0 < n) (hk : n + 3 ≤ k) (hi : i ≤ 2)
  (ρ : ℝ) : Integrable (fun ω : E n ↦ (2 * Real.pi) ^ i * ρ * (‖ω‖ ^ i / (1 + ‖ω‖ ^ k))) volume :=
  by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa
    [finrank_euclideanSpace_fin] using hn)
  rw [integrable_fun_norm_addHaar (μ := volume) (f := fun r : ℝ ↦ (2 * Real.pi) ^ i * ρ * (r ^ i /
    (1 + r ^ k)))]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  exact IntegrableOn.congr_fun ((integrableOn_pow_div_one_add_pow hn hk hi).const_mul ((2 *
    Real.pi) ^ i * ρ)) (fun r _ ↦ by rw [pow_add]; ring) measurableSet_Ioi
/-- **Frequency moment integrability** (Equation (6a) of Lamperski–Lekang 2024): under Assumption
  1, for every $i \le 2$, $\omega \mapsto |\hat{f}(\omega)|\,\|2\pi\omega\|_2^i$ is integrable on
  $\mathbb{R}^n$. -/
theorem integrable_norm_fourierTransform_mul_pow {n k i : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ
  (Fin n) → ℝ} {ρ : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (hi : i ≤ 2) : Integrable (fun ω
  : EuclideanSpace ℝ (Fin n) ↦ ‖fourierTransform f ω‖ * (2 * Real.pi * ‖ω‖) ^ i) volume := by
  have hcont : Continuous (fun ω : E n ↦ ‖fourierTransform f ω‖ * (2 * Real.pi * ‖ω‖) ^ i) := by
    have := continuous_fourierTransform hf; fun_prop
  refine (integrable_radial_moment_bound hn hf.1 hi ρ).mono' hcont.aestronglyMeasurable (ae_of_all
    _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_pow]
  exact (mul_le_mul_of_nonneg_right (norm_fourierTransform_le_div hf ω) (by positivity)).trans_eq
    (by ring)
/-- **Frequency moment bound** (Equation (6a) of Lamperski–Lekang 2024): under Assumption 1, for
  every $i \le 2$, $\int_{\mathbb{R}^n} |\hat{f}(\omega)|\,(2\pi\|\omega\|_2)^i\,d\omega \le 2
  (2\pi)^i \rho A_{n-1}$. -/
theorem integral_norm_fourierTransform_mul_pow_le {n k i : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ
  (Fin n) → ℝ} {ρ : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (hi : i ≤ 2) : ∫ ω :
  EuclideanSpace ℝ (Fin n), ‖fourierTransform f ω‖ * (2 * Real.pi * ‖ω‖) ^ i ≤ 2 * (2 * Real.pi) ^
  i * ρ * sphereArea n := by
  have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa
    [finrank_euclideanSpace_fin] using hn)
  have hint := integrable_norm_fourierTransform_mul_pow hn hf hi
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, ← sphereSurfaceMeasure_def]
  have hinner : ∀ α : UnitSphere n, (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (‖fourierTransform f (r • (α
    : E n))‖ * (2 * Real.pi * ‖r • (α : E n)‖) ^ i)) ≤ 2 * (2 * Real.pi) ^ i * ρ := fun α ↦ by
    refine (setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_).trans_le
      (setIntegral_Ioi_rayMoment_le hn hf hi α)
    simp [rayMoment, norm_smul, Real.norm_of_nonneg (mem_Ioi.mp hr).le]
  obtain ⟨hint_prod, _⟩ := TauCeti.integrable_and_integral_eq_integral_prod_toSphere _ hint
  have hint_sphere : Integrable (fun α : UnitSphere n ↦ ∫ r in Ioi (0 : ℝ), r ^ (n - 1) *
    (‖fourierTransform f (r • (α : E n))‖ * (2 * Real.pi * ‖r • (α : E n)‖) ^ i))
    (sphereSurfaceMeasure n) := by
    have h := hint_prod.integral_prod_left
    simp only [finrank_euclideanSpace_fin, ← sphereSurfaceMeasure_def] at h
    exact h.congr (ae_of_all _ fun α ↦ by
      simpa [smul_eq_mul] using TauCeti.integral_volumeIoiPow (n - 1) fun r : ℝ ↦ ‖fourierTransform
        f (r • (α : E n))‖ * (2 * Real.pi * ‖r • (α : E n)‖) ^ i)
  refine (integral_mono hint_sphere (integrable_const _) hinner).trans_eq ?_
  rw [integral_const, sphereSurfaceMeasure_real_univ, smul_eq_mul, mul_comm]
/-- Under Assumption 1, $\hat{f}$ is integrable on $\mathbb{R}^n$ ($i = 0$). -/
theorem integrable_fourierTransform {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ :
  ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) : Integrable (fourierTransform f) volume := by
  have h0 := integrable_norm_fourierTransform_mul_pow hn hf (i := 0) (by decide)
  simp only [pow_zero, mul_one] at h0
  exact (integrable_norm_iff (continuous_fourierTransform hf).aestronglyMeasurable).mp h0
/-- Under Assumption 1, $\|\hat{f}\|_{L_1} \le 2\rho A_{n-1}$ (Section II-C, line 392). -/
theorem integral_norm_fourierTransform_le {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {ρ : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) : ∫ ω : EuclideanSpace ℝ (Fin n),
  ‖fourierTransform f ω‖ ≤ 2 * ρ * sphereArea n := by
  simpa using integral_norm_fourierTransform_mul_pow_le hn hf (i := 0) (by decide)
/-! ### 3. Fourier Inversion, Uniform Bound, Differentiability, Gradient, and Lipschitz Bound -/
/-- **Fourier inversion** (`\label{eq:ift}`, Equation (1b)): under Assumption 1,
  $\mathcal{F}^{-1}(\hat{f})(x) = f(x)$ for all $x \in \mathbb{R}^n$. -/
theorem invFourierTransform_fourierTransform_eq {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin
  n) → ℝ} {ρ : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (x : EuclideanSpace ℝ (Fin n)) :
  invFourierTransform (fourierTransform f) x = (f x : ℂ) := congrFun
  ((Complex.continuous_ofReal.comp hf.2.2.1).fourierInv_fourier_eq hf.2.2.2.1.ofReal
  (integrable_fourierTransform hn hf)) x
private lemma integrable_exp_mul_fourierTransform {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ : ℝ} (hf
  : SatisfiesSmoothnessAssumption f k ρ) (x : E n) : Integrable (fun ω : E n ↦ Complex.exp (↑(2 *
  Real.pi * ⟪ω, x⟫) * Complex.I) * fourierTransform f ω) volume := by
  have hcont : Continuous (fun ω : E n ↦ Complex.exp (↑(2 * Real.pi * ⟪ω, x⟫) * Complex.I) *
    fourierTransform f ω) := by
    have := continuous_fourierTransform hf; fun_prop
  refine (integrable_fourierTransform hn hf).norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun
    ω ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
/-- **Real-part Fourier inversion formula** (Equation (1b)): $f(x) =
  \int_{\mathbb{R}^n} \mathrm{Re}(e^{j 2\pi \omega^\top x} \hat{f}(\omega))\,d\omega$. -/
theorem eq_integral_re_fourierTransform {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {ρ : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (x : EuclideanSpace ℝ (Fin n)) : f x = ∫ ω :
  EuclideanSpace ℝ (Fin n), (Complex.exp (↑(2 * Real.pi * ⟪ω, x⟫) * Complex.I) * fourierTransform f
  ω).re := by
  have hinv := congrArg Complex.re (invFourierTransform_fourierTransform_eq hn hf x)
  rw [Complex.ofReal_re, invFourierTransform_apply] at hinv; rw [← hinv]; simp only [smul_eq_mul]
  exact (Complex.reCLM.integral_comp_comm (integrable_exp_mul_fourierTransform hn hf x)).symm
/-- **Uniform magnitude bound on $f$** (Section II-C, line 392): $|f(x)| \le 2\rho A_{n-1}$. -/
theorem abs_le_two_mul_rho_mul_sphereArea {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {ρ : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (x : EuclideanSpace ℝ (Fin n)) : |f x| ≤ 2 * ρ
  * sphereArea n := by
  have hinv := congrArg norm (invFourierTransform_fourierTransform_eq hn hf x)
  rw [Complex.norm_real, Real.norm_eq_abs, invFourierTransform_apply] at hinv; rw [← hinv]
  refine (norm_integral_le_integral_norm _).trans ((integral_congr_ae (ae_of_all _ fun ω ↦
    ?_)).trans_le (integral_norm_fourierTransform_le hn hf))
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
private lemma hasDerivAt_re_cexp_mul (r : ℝ) (c : ℂ) (u : ℝ) : HasDerivAt (fun t : ℝ ↦ (Complex.exp
  (↑(2 * Real.pi * r * t) * Complex.I) * c).re) (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) *
  (Complex.I * ↑(2 * Real.pi * r) * c)).re u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * r * t) (2 * Real.pi * r) u := by
    simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * r)
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (↑(2 * Real.pi * r * t) * Complex.I) * c)
    (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * (Complex.I * ↑(2 * Real.pi * r) * c)) u :=
    by
    convert ((h1.ofReal_comp.mul_const Complex.I).cexp).mul_const c using 1; ring
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h2
private lemma norm_grad_fourier_integrand_le {n : ℕ} (f : E n → ℝ) (x ω : E n) : ‖((Complex.exp
  (↑(2 * Real.pi * ⟪ω, x⟫) * Complex.I) * (Complex.I * ↑(2 * Real.pi) * fourierTransform f ω)).re)
  • ω‖ ≤ ‖fourierTransform f ω‖ * (2 * Real.pi * ‖ω‖) ^ 1 := by
  rw [norm_smul, Real.norm_eq_abs, pow_one]
  refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg ω)).trans_eq ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
private lemma integrable_grad_fourier_integrand {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (x : E n) : Integrable (fun ω : E n ↦ ((Complex.exp (↑(2 *
  Real.pi * ⟪ω, x⟫) * Complex.I) * (Complex.I * ↑(2 * Real.pi) * fourierTransform f ω)).re) • ω)
  volume := by
  have hcont : Continuous (fun ω : E n ↦ ((Complex.exp (↑(2 * Real.pi * ⟪ω, x⟫) * Complex.I) *
    (Complex.I * ↑(2 * Real.pi) * fourierTransform f ω)).re) • ω) := by
    have := continuous_fourierTransform hf; fun_prop
  refine (integrable_norm_fourierTransform_mul_pow hn hf (i := 1) (by decide)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun ω ↦ norm_grad_fourier_integrand_le f x ω)
/-- Under Assumption 1, $f$ has a Fréchet gradient everywhere given by differentiating the inverse
  Fourier transform (1b) under the integral sign (Section II-A, line 221). -/
theorem hasGradientAt_of_smoothness {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ :
  ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (x₀ : EuclideanSpace ℝ (Fin n)) : HasGradientAt f
  (∫ ω : EuclideanSpace ℝ (Fin n), ((Complex.exp (↑(2 * Real.pi * ⟪ω, x₀⟫) * Complex.I) *
  (Complex.I * ↑(2 * Real.pi) * fourierTransform f ω)).re) • ω) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let F : E n → E n → ℝ := fun x ω ↦ (Complex.exp (↑(2 * Real.pi * ⟪ω, x⟫) * Complex.I) *
    fourierTransform f ω).re
  let gVec : E n → E n → E n := fun x ω ↦ ((Complex.exp (↑(2 * Real.pi * ⟪ω, x⟫) * Complex.I) *
    (Complex.I * ↑(2 * Real.pi) * fourierTransform f ω)).re) • ω
  let F' : E n → E n → (E n →L[ℝ] ℝ) := fun x ω ↦ toDual ℝ (E n) (gVec x ω)
  have hF_eq : (fun x ↦ ∫ ω, F x ω) = f := funext fun x ↦ (eq_integral_re_fourierTransform hn hf
    x).symm
  have hF'_int : toDual ℝ (E n) (∫ ω, gVec x₀ ω) = ∫ ω, F' x₀ ω := ((toDual ℝ (E
    n)).toContinuousLinearMap.integral_comp_comm (integrable_grad_fourier_integrand hn hf x₀)).symm
  suffices HasFDerivAt (fun x ↦ ∫ ω, F x ω) (∫ ω, F' x₀ ω) x₀ by rwa [hF_eq, ← hF'_int] at this
  have hft_cont := continuous_fourierTransform hf
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ) (bound := fun ω ↦
    ‖fourierTransform f ω‖ * (2 * Real.pi * ‖ω‖) ^ 1) univ_mem (Eventually.of_forall fun x ↦ (by
    fun_prop : Continuous (F x)).aestronglyMeasurable)
    (Complex.reCLM.integrable_comp (integrable_exp_mul_fourierTransform hn hf x₀))
    (by fun_prop : Continuous (F' x₀)).aestronglyMeasurable ?_
    (integrable_norm_fourierTransform_mul_pow hn hf (i := 1) (by decide)) ?_
  · refine ae_of_all _ fun ω x _ ↦ ?_
    rw [LinearIsometryEquiv.norm_map]; exact norm_grad_fourier_integrand_le f x ω
  · refine ae_of_all _ fun ω x _ ↦ ?_
    have h1d := hasDerivAt_re_cexp_mul 1 (fourierTransform f ω) ⟪ω, x⟫
    simp only [mul_one] at h1d
    have hcomp := h1d.comp_hasFDerivAt x (toDual ℝ (E n) ω).hasFDerivAt
    rwa [← map_smul] at hcomp
/-- Under Assumption 1, $f$ is differentiable everywhere on $\mathbb{R}^n$. -/
theorem differentiable_of_smoothness {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ :
  ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) : Differentiable ℝ f := fun x ↦
  (hasGradientAt_of_smoothness hn hf x).differentiableAt
/-- Explicit Fourier integral formula for $\nabla f(x)$ under Assumption 1 (line 221). -/
theorem grad_eq_integral_of_smoothness {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ
  : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (x : EuclideanSpace ℝ (Fin n)) : ∇ f x = ∫ ω :
  EuclideanSpace ℝ (Fin n), ((Complex.exp (↑(2 * Real.pi * ⟪ω, x⟫) * Complex.I) * (Complex.I * ↑(2
  * Real.pi) * fourierTransform f ω)).re) • ω := (hasGradientAt_of_smoothness hn hf x).gradient
/-- Under Assumption 1, the gradient $\nabla f$ is continuous on $\mathbb{R}^n$. -/
theorem continuous_grad_of_smoothness {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ
  : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) : Continuous (∇ f) := by
  rw [funext (grad_eq_integral_of_smoothness hn hf)]
  have := continuous_fourierTransform hf
  exact continuous_of_dominated (bound := fun ω ↦ ‖fourierTransform f ω‖ * (2 * Real.pi * ‖ω‖) ^ 1)
    (fun x ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun x ↦ ae_of_all _ fun ω ↦ norm_grad_fourier_integrand_le f x ω)
    (integrable_norm_fourierTransform_mul_pow hn hf (i := 1) (by decide))
    (ae_of_all _ fun ω ↦ by fun_prop)
/-- Under Assumption 1, $\|\nabla f(x)\|_2 \le 4\pi \rho A_{n-1}$ (Section II-A, line 231). -/
theorem norm_grad_le_of_smoothness {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ :
  ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (x : EuclideanSpace ℝ (Fin n)) : ‖∇ f x‖ ≤ 4 *
  Real.pi * ρ * sphereArea n := by
  rw [grad_eq_integral_of_smoothness hn hf x]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_grad_fourier_integrand hn hf x).norm (integrable_norm_fourierTransform_mul_pow hn
    hf (i := 1) (by decide))
      (fun ω ↦ norm_grad_fourier_integrand_le f x ω)).trans ?_)
  exact (integral_norm_fourierTransform_mul_pow_le hn hf (i := 1) (by decide)).trans_eq (by ring)
/-- Under Assumption 1, $f$ is $4\pi A_{n-1}\rho$-Lipschitz on $\mathbb{R}^n$ (lines 213, 422). -/
theorem abs_sub_le_of_smoothness {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
  (hf : SatisfiesSmoothnessAssumption f k ρ) (x y : EuclideanSpace ℝ (Fin n)) :
    |f x - f y| ≤ 4 * Real.pi * sphereArea n * ρ * ‖x - y‖ := by
  have hdiff := differentiable_of_smoothness hn hf
  have hbd : ∀ z ∈ (univ : Set (E n)), ‖fderiv ℝ f z‖ ≤ 4 * Real.pi * sphereArea n * ρ := fun z _ ↦
    by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
    linarith [norm_grad_le_of_smoothness hn hf z]
  simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff
    z) hbd (mem_univ y) (mem_univ x)
/-! ### 4. One-Dimensional Taylor–ReLU Identities on $[-R, R]$ -/
private lemma hasDerivAt_re_cexp_mul_first (r : ℝ) (c : ℂ) (u : ℝ) : HasDerivAt (fun t : ℝ ↦
  (Complex.exp (↑(2 * Real.pi * r * t) * Complex.I) * (Complex.I * ↑(2 * Real.pi * r) * c)).re)
  (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * (-(((2 * Real.pi * r) ^ 2 : ℝ) : ℂ) * c)).re
  u := by
  convert hasDerivAt_re_cexp_mul r (Complex.I * ↑(2 * Real.pi * r) * c) u using 3; push_cast
  rw [show Complex.I * (2 * ↑Real.pi * ↑r) * (Complex.I * (2 * ↑Real.pi * ↑r) * c) = (Complex.I *
    Complex.I) * ((2 * ↑Real.pi * ↑r) ^ 2 * c) by ring, Complex.I_mul_I]; ring
/-- **1D first-order Taylor–step identity** on $[-R, R]$: $\psi_1(z) = \psi_1(-R) + \int_{-R}^R
  \psi_2(t)\,\sigma'(z - t)\,dt$. -/
theorem taylor_reluStep_identity {R : ℝ} (r : ℝ) (c : ℂ) {z : ℝ} (hz : z ∈ Icc (-R) R) :
  (Complex.exp (↑(2 * Real.pi * r * z) * Complex.I) * (Complex.I * ↑(2 * Real.pi * r) * c)).re =
  (Complex.exp (↑(2 * Real.pi * r * (-R)) * Complex.I) * (Complex.I * ↑(2 * Real.pi * r) * c)).re +
  ∫ t in Icc (-R) R, (Complex.exp (↑(2 * Real.pi * r * t) * Complex.I) * (-(((2 * Real.pi * r) ^ 2
  : ℝ) : ℂ) * c)).re * reluStep (z - t) := by
  let ψ1 : ℝ → ℝ := fun u ↦ (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * (Complex.I * ↑(2 *
    Real.pi * r) * c)).re
  let ψ2 : ℝ → ℝ := fun u ↦ (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * (-(((2 * Real.pi *
    r) ^ 2 : ℝ) : ℂ) * c)).re
  have hψ2_cont : Continuous ψ2 := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← Ioc_union_Ioc_eq_Ioc hz.1 hz.2]
  have h_left : EqOn (fun t : ℝ ↦ ψ2 t * reluStep (z - t)) ψ2 (Ioc (-R) z) := fun t ht ↦ by
    dsimp only; rw [reluStep_of_nonneg (sub_nonneg.mpr ht.2), mul_one]
  have h_right : EqOn (fun t : ℝ ↦ ψ2 t * reluStep (z - t)) (fun _ ↦ 0) (Ioc z R) := fun t ht ↦ by
    dsimp only; rw [reluStep_of_neg (sub_neg.mpr ht.1), mul_zero]
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hψ2_cont.integrableOn_Ioc.congr_fun h_left.symm measurableSet_Ioc)
    (integrableOn_zero.congr_fun h_right.symm measurableSet_Ioc), setIntegral_congr_fun
    measurableSet_Ioc h_left, setIntegral_congr_fun measurableSet_Ioc h_right, integral_zero,
    add_zero, ← intervalIntegral.integral_of_le hz.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ψ1) (f' := ψ2) (fun t _ ↦
    hasDerivAt_re_cexp_mul_first r c t) (hψ2_cont.intervalIntegrable (-R) z)
  change ψ1 z = ψ1 (-R) + ∫ t in (-R)..z, ψ2 t; linarith
/-- **1D second-order Taylor–ReLU identity** on $[-R, R]$: $\psi(z) = \psi(-R) + \psi_1(-R)(z + R)
  + \int_{-R}^R \psi_2(t)\,\sigma(z - t)\,dt$. -/
theorem taylor_relu_identity {R : ℝ} (r : ℝ) (c : ℂ) {z : ℝ} (hz : z ∈ Icc (-R) R) : (Complex.exp
  (↑(2 * Real.pi * r * z) * Complex.I) * c).re = (Complex.exp (↑(2 * Real.pi * r * (-R)) *
  Complex.I) * c).re + (Complex.exp (↑(2 * Real.pi * r * (-R)) * Complex.I) * (Complex.I * ↑(2 *
  Real.pi * r) * c)).re * (z + R) + ∫ t in Icc (-R) R, (Complex.exp (↑(2 * Real.pi * r * t) *
  Complex.I) * (-(((2 * Real.pi * r) ^ 2 : ℝ) : ℂ) * c)).re * Real.relu (z - t) := by
  let ψ : ℝ → ℝ := fun u ↦ (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * c).re
  let ψ1 : ℝ → ℝ := fun u ↦ (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * (Complex.I * ↑(2 *
    Real.pi * r) * c)).re
  let ψ2 : ℝ → ℝ := fun u ↦ (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * (-(((2 * Real.pi *
    r) ^ 2 : ℝ) : ℂ) * c)).re
  have hcont : Continuous (fun t : ℝ ↦ ψ2 t * (z - t)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← Ioc_union_Ioc_eq_Ioc hz.1 hz.2]
  have h_left : EqOn (fun t : ℝ ↦ ψ2 t * Real.relu (z - t)) (fun t : ℝ ↦ ψ2 t * (z - t)) (Ioc (-R)
    z) := fun t ht ↦ by dsimp only; rw [Real.relu_of_nonneg (sub_nonneg.mpr ht.2)]
  have h_right : EqOn (fun t : ℝ ↦ ψ2 t * Real.relu (z - t)) (fun _ ↦ 0) (Ioc z R) := fun t ht ↦ by
    dsimp only; rw [Real.relu_of_nonpos (sub_nonpos.mpr ht.1.le), mul_zero]
  rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hcont.integrableOn_Ioc.congr_fun h_left.symm measurableSet_Ioc) (integrableOn_zero.congr_fun
    h_right.symm measurableSet_Ioc), setIntegral_congr_fun measurableSet_Ioc h_left,
    setIntegral_congr_fun measurableSet_Ioc h_right, integral_zero, add_zero, ←
    intervalIntegral.integral_of_le hz.1]
  let Φ : ℝ → ℝ := fun t ↦ ψ t + ψ1 t * (z - t)
  have hΦ_deriv : ∀ t ∈ uIcc (-R) z, HasDerivAt Φ (ψ2 t * (z - t)) t := fun t _ ↦ by
    have hd2 : HasDerivAt (fun u : ℝ ↦ z - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub z
    convert (hasDerivAt_re_cexp_mul r c t).add ((hasDerivAt_re_cexp_mul_first r c t).mul hd2) using
      1; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv (hcont.intervalIntegrable
    (-R) z)
  have hΦz : Φ z = ψ z := by simp [Φ]
  have hΦR : Φ (-R) = ψ (-R) + ψ1 (-R) * (z + R) := by simp [Φ, sub_neg_eq_add]
  change ψ z = ψ (-R) + ψ1 (-R) * (z + R) + ∫ t in (-R)..z, ψ2 t * (z - t); linarith
/-! ### 5. Explicit Construction of $(g, a, b)$ and Proof of Lemma 1 -/
/-- Explicit ridge kernel $g : \mathbb{S}^{n-1} \times \mathbb{R} \to \mathbb{R}$ for Lemma 1
  (`\label{lem:integral}`, from Lemma 1 of Lamperski–Lekang 2024). -/
def integralKernelG {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (p : SampleParam n) : ℝ := ∫ r in
  Ioi (0 : ℝ), r ^ (n - 1) * (Complex.exp (↑(2 * Real.pi * r * p.2) * Complex.I) * (-(((2 * Real.pi
  * r) ^ 2 : ℝ) : ℂ) * fourierTransform f (r • (p.1 : EuclideanSpace ℝ (Fin n))))).re
/-- Explicit linear term $a \in \mathbb{R}^n$ for Lemma 1. -/
def integralVecA {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) : EuclideanSpace ℝ (Fin n) := ∫
  α : UnitSphere n, (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (Complex.exp (↑(2 * Real.pi * r * (-R)) *
  Complex.I) * (Complex.I * ↑(2 * Real.pi * r) * fourierTransform f (r • (α : EuclideanSpace ℝ (Fin
  n))))).re) • (α : EuclideanSpace ℝ (Fin n)) ∂sphereSurfaceMeasure n
/-- Explicit bias scalar $b \in \mathbb{R}$ for Lemma 1. -/
def integralScalarB {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) : ℝ := ∫ α : UnitSphere n,
  (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * ((Complex.exp (↑(2 * Real.pi * r * (-R)) * Complex.I) *
  fourierTransform f (r • (α : EuclideanSpace ℝ (Fin n)))).re + R * (Complex.exp (↑(2 * Real.pi * r
  * (-R)) * Complex.I) * (Complex.I * ↑(2 * Real.pi * r) * fourierTransform f (r • (α :
  EuclideanSpace ℝ (Fin n))))).re)) ∂sphereSurfaceMeasure n
private abbrev rayTerm0 {n : ℕ} (f : E n → ℝ) (α : UnitSphere n) (r u : ℝ) : ℝ := r ^ (n - 1) *
  (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * fourierTransform f (r • (α : E n))).re
private abbrev rayTerm1 {n : ℕ} (f : E n → ℝ) (α : UnitSphere n) (r u : ℝ) : ℝ := r ^ (n - 1) *
  (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * (Complex.I * ↑(2 * Real.pi * r) *
  fourierTransform f (r • (α : E n)))).re
private abbrev rayTerm2 {n : ℕ} (f : E n → ℝ) (α : UnitSphere n) (r u : ℝ) : ℝ := r ^ (n - 1) *
  (Complex.exp (↑(2 * Real.pi * r * u) * Complex.I) * (-(((2 * Real.pi * r) ^ 2 : ℝ) : ℂ) *
  fourierTransform f (r • (α : E n)))).re
private lemma abs_rayTerm0_le {n : ℕ} (f : E n → ℝ) (α : UnitSphere n) {r : ℝ} (hr : 0 ≤ r) (u : ℝ)
  : |rayTerm0 f α r u| ≤ rayMoment f 0 α r := by
  rw [rayMoment, pow_zero, mul_one, rayTerm0, abs_mul, abs_of_nonneg (pow_nonneg hr _)]; gcongr
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I,
    one_mul])
private lemma abs_rayTerm1_le {n : ℕ} (f : E n → ℝ) (α : UnitSphere n) {r : ℝ} (hr : 0 ≤ r) (u : ℝ)
  : |rayTerm1 f α r u| ≤ rayMoment f 1 α r := by
  rw [rayMoment, pow_one, rayTerm1, abs_mul, abs_of_nonneg (pow_nonneg hr _)]; gcongr
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
private lemma abs_rayTerm2_le {n : ℕ} (f : E n → ℝ) (α : UnitSphere n) {r : ℝ} (hr : 0 ≤ r) (u : ℝ)
  : |rayTerm2 f α r u| ≤ rayMoment f 2 α r := by
  rw [rayMoment, rayTerm2, abs_mul, abs_of_nonneg (pow_nonneg hr _)]; gcongr
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]; ring
private lemma abs_rayTerm2_le_abs {n : ℕ} (f : E n → ℝ) (α : UnitSphere n) (r u : ℝ) :
    |rayTerm2 f α r u| ≤ |rayMoment f 2 α r| := by
  rw [rayMoment, rayTerm2, abs_mul, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg
    (sq_nonneg (2 * Real.pi * r))]; gcongr
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]; ring
private lemma integrableOn_and_abs_integral_le_of_le_rayMoment {n k i : ℕ} (hn : 0 < n) {f : E n →
  ℝ} {ρ : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (hi : i ≤ 2) (α : UnitSphere n) {φ : ℝ → ℝ}
  (hcont : Continuous φ) (hle : ∀ ⦃r : ℝ⦄, 0 ≤ r → |φ r| ≤ rayMoment f i α r) : IntegrableOn φ (Ioi
  (0 : ℝ)) volume ∧
      |∫ r in Ioi (0 : ℝ), φ r| ≤ 2 * (2 * Real.pi) ^ i * ρ := by
  have hint : IntegrableOn φ (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_rayMoment hn hf hi α).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    simpa [Real.norm_eq_abs] using hle (mem_Ioi.mp hr).le
  refine ⟨hint, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_ae_restrict hint.norm
    (integrableOn_rayMoment hn hf hi α) ?_).trans (setIntegral_Ioi_rayMoment_le hn hf hi α))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact hle (mem_Ioi.mp hr).le
private lemma integrableOn_rayTerm0 {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (α : UnitSphere n) (u : ℝ) : IntegrableOn (fun r : ℝ ↦
  rayTerm0 f α r u) (Ioi (0 : ℝ)) volume := have := continuous_fourierTransform hf
  (integrableOn_and_abs_integral_le_of_le_rayMoment hn hf (i := 0) (by decide) α
    (by fun_prop) fun _ hr ↦ abs_rayTerm0_le f α hr u).1
private lemma integrableOn_rayTerm1 {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (α : UnitSphere n) (u : ℝ) : IntegrableOn (fun r : ℝ ↦
  rayTerm1 f α r u) (Ioi (0 : ℝ)) volume := have := continuous_fourierTransform hf
  (integrableOn_and_abs_integral_le_of_le_rayMoment hn hf (i := 1) (by decide) α
    (by fun_prop) fun _ hr ↦ abs_rayTerm1_le f α hr u).1
private lemma abs_integral_rayTerm0_le {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (α : UnitSphere n) (u : ℝ) :
    |∫ r in Ioi (0 : ℝ), rayTerm0 f α r u| ≤ 2 * ρ := by
  have := continuous_fourierTransform hf
  exact ((integrableOn_and_abs_integral_le_of_le_rayMoment hn hf (i := 0) (by decide) α
    (by fun_prop) fun _ hr ↦ abs_rayTerm0_le f α hr u).2).trans_eq (by ring)
private lemma abs_integral_rayTerm1_le {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (α : UnitSphere n) (u : ℝ) :
    |∫ r in Ioi (0 : ℝ), rayTerm1 f α r u| ≤ 4 * Real.pi * ρ := by
  have := continuous_fourierTransform hf
  exact ((integrableOn_and_abs_integral_le_of_le_rayMoment hn hf (i := 1) (by decide) α
    (by fun_prop) fun _ hr ↦ abs_rayTerm1_le f α hr u).2).trans_eq (by ring)
/-- Under Assumption 1, `integralKernelG f` is measurable on
$\mathbb{S}^{n-1} \times \mathbb{R}$. -/
theorem measurable_integralKernelG {n k : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) : Measurable (integralKernelG f) := by
  have hcont : Continuous (uncurry fun (p : SampleParam n) (r : ℝ) ↦ rayTerm2 f p.1 r p.2) := by
    have := continuous_fourierTransform hf; fun_prop
  exact (hcont.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable
/-- Under Assumption 1, $|g(\alpha, t)| \le 8\pi^2 \rho$ (Lemma 1, line 332). -/
theorem abs_integralKernelG_le {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ : ℝ}
  (hf : SatisfiesSmoothnessAssumption f k ρ) (p : SampleParam n) : |integralKernelG f p| ≤ 8 *
  Real.pi ^ 2 * ρ := by
  have := continuous_fourierTransform hf
  exact ((integrableOn_and_abs_integral_le_of_le_rayMoment hn hf (i := 2) (by decide) p.1
    (by fun_prop) fun _ hr ↦ abs_rayTerm2_le f p.1 hr p.2).2).trans_eq (by ring)
private lemma measurable_integral_rayTerm0 {n k : ℕ} {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (u : ℝ) : Measurable (fun α : UnitSphere n ↦ ∫ r in Ioi (0 :
  ℝ), rayTerm0 f α r u) := by
  have hcont : Continuous (uncurry fun (α : UnitSphere n) (r : ℝ) ↦ rayTerm0 f α r u) := by
    have := continuous_fourierTransform hf; fun_prop
  exact (hcont.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable
private lemma measurable_integral_rayTerm1 {n k : ℕ} {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (u : ℝ) : Measurable (fun α : UnitSphere n ↦ ∫ r in Ioi (0 :
  ℝ), rayTerm1 f α r u) := by
  have hcont : Continuous (uncurry fun (α : UnitSphere n) (r : ℝ) ↦ rayTerm1 f α r u) := by
    have := continuous_fourierTransform hf; fun_prop
  exact (hcont.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable
private lemma integrable_sphere_rayTerm1_smul {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (u : ℝ) : Integrable (fun α : UnitSphere n ↦ (∫ r in Ioi (0
  : ℝ), rayTerm1 f α r u) • (α : E n)) (sphereSurfaceMeasure n) := by
  have hmeas := (measurable_integral_rayTerm1 hf u).smul measurable_subtype_coe
  refine (integrable_const (4 * Real.pi * ρ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun α ↦
    ?_)
  rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_eq_abs]
  exact abs_integral_rayTerm1_le hn hf α u
private lemma integralScalarB_eq {n : ℕ} (f : E n → ℝ) (R : ℝ) : integralScalarB f R = ∫ α :
  UnitSphere n, (∫ r in Ioi (0 : ℝ), (rayTerm0 f α r (-R) + R * rayTerm1 f α r (-R)))
  ∂sphereSurfaceMeasure n := by
  unfold integralScalarB
  refine integral_congr_ae (ae_of_all _ fun α ↦ setIntegral_congr_fun measurableSet_Ioi fun r _ ↦
    ?_)
  simp only [rayTerm0, rayTerm1]; ring
private lemma abs_rayScalarB_le {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ R : ℝ} (hR : 0 < R) (hf :
  SatisfiesSmoothnessAssumption f k ρ) (α : UnitSphere n) :
    |∫ r in Ioi (0 : ℝ), (rayTerm0 f α r (-R) + R * rayTerm1 f α r (-R))| ≤ 2 * ρ * (1 + 2 *
      Real.pi * R) := by
  rw [integral_add (integrableOn_rayTerm0 hn hf α (-R)) ((integrableOn_rayTerm1 hn hf α
    (-R)).const_mul R), integral_const_mul]
  have h0 := abs_integral_rayTerm0_le hn hf α (-R)
  have h1 := abs_integral_rayTerm1_le hn hf α (-R)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hR]; linarith [mul_le_mul_of_nonneg_left h1 hR.le]
private lemma integrable_sphere_scalarB {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ R : ℝ} (hR : 0 < R)
  (hf : SatisfiesSmoothnessAssumption f k ρ) : Integrable (fun α : UnitSphere n ↦ ∫ r in Ioi (0 :
  ℝ), (rayTerm0 f α r (-R) + R * rayTerm1 f α r (-R))) (sphereSurfaceMeasure n) := by
  have hsplit : ∀ α : UnitSphere n, (∫ r in Ioi (0 : ℝ), (rayTerm0 f α r (-R) + R * rayTerm1 f α r
    (-R))) = (∫ r in Ioi (0 : ℝ), rayTerm0 f α r (-R)) + R * (∫ r in Ioi (0 : ℝ), rayTerm1 f α r
    (-R)) := fun α ↦ by
    rw [integral_add (integrableOn_rayTerm0 hn hf α (-R)) ((integrableOn_rayTerm1 hn hf α
      (-R)).const_mul R), integral_const_mul]
  have hmeas : Measurable (fun α : UnitSphere n ↦ ∫ r in Ioi (0 : ℝ), (rayTerm0 f α r (-R) + R *
    rayTerm1 f α r (-R))) := by
    simp_rw [hsplit]
    exact (measurable_integral_rayTerm0 hf (-R)).add ((measurable_integral_rayTerm1 hf
      (-R)).const_mul R)
  refine (integrable_const (2 * ρ * (1 + 2 * Real.pi * R))).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun α ↦ by simpa [Real.norm_eq_abs] using abs_rayScalarB_le hn hR hf α)
/-- Under Assumption 1, $\|a\|_2 \le 4\pi \rho A_{n-1}$ (Lemma 1, line 333). -/
theorem norm_integralVecA_le {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ R : ℝ}
  (hf : SatisfiesSmoothnessAssumption f k ρ) : ‖integralVecA f R‖ ≤ 4 * Real.pi * ρ * sphereArea n
  := by
  unfold integralVecA
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (integrable_sphere_rayTerm1_smul
    hn hf (-R)).norm (integrable_const (4 * Real.pi * ρ)) fun α ↦ ?_).trans_eq ?_)
  · rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_eq_abs]
    exact abs_integral_rayTerm1_le hn hf α (-R)
  · rw [integral_const, sphereSurfaceMeasure_real_univ, smul_eq_mul, mul_comm]
/-- Under Assumption 1 and $R > 0$, $|b| \le 2\rho A_{n-1}(1 + 2\pi R)$ (Lemma 1, line 334). -/
theorem abs_integralScalarB_le {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ R : ℝ}
  (hR : 0 < R) (hf : SatisfiesSmoothnessAssumption f k ρ) :
    |integralScalarB f R| ≤ 2 * ρ * sphereArea n * (1 + 2 * Real.pi * R) := by
  rw [integralScalarB_eq, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (integrable_sphere_scalarB hn hR
    hf).norm (integrable_const _) (abs_rayScalarB_le hn hR hf)).trans_eq ?_)
  rw [integral_const, sphereSurfaceMeasure_real_univ, smul_eq_mul]; ring
private lemma ray_integral_swap {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ R : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (α : UnitSphere n) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
  (hψ_int : IntegrableOn ψ (Icc (-R) R) volume) : (∫ r in Ioi (0 : ℝ), ∫ t in Icc (-R) R, rayTerm2
  f α r t * ψ t) = ∫ t in Icc (-R) R, integralKernelG f (α, t) * ψ t := by
  let μr := volume.restrict (Ioi (0 : ℝ))
  let μt := volume.restrict (Icc (-R) R)
  have hmeas : Measurable (fun q : ℝ × ℝ ↦ rayTerm2 f α q.1 q.2 * ψ q.2) := by
    have h1 : Continuous (fun q : ℝ × ℝ ↦ rayTerm2 f α q.1 q.2) := by
      have := continuous_fourierTransform hf; fun_prop
    exact h1.measurable.mul (hψ_meas.comp measurable_snd)
  have hr_int : Integrable (fun r : ℝ ↦ |rayMoment f 2 α r|) μr := (integrableOn_rayMoment hn hf (i
    := 2) (by decide) α).norm
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦ rayTerm2 f α q.1 q.2 * ψ q.2) (μr.prod μt) := by
    refine (hr_int.mul_prod hψ_int.norm).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (ψ q.2)]
    exact mul_le_mul_of_nonneg_right (abs_rayTerm2_le_abs f α q.1 q.2) (norm_nonneg _)
  rw [integral_integral_swap hprod_int]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [integral_mul_const]; rfl
private lemma ray_f_eq_taylor_integral {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ R : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (α : UnitSphere n) {z : ℝ} (hz : z ∈ Icc (-R) R) : (∫ r in
  Ioi (0 : ℝ), rayTerm0 f α r z) = (∫ t in Icc (-R) R, integralKernelG f (α, t) * Real.relu (z -
  t)) + (∫ r in Ioi (0 : ℝ), rayTerm1 f α r (-R)) * z + (∫ r in Ioi (0 : ℝ), (rayTerm0 f α r (-R) +
  R * rayTerm1 f α r (-R))) := by
  have hpt : ∀ r : ℝ, rayTerm0 f α r z = (rayTerm0 f α r (-R) + R * rayTerm1 f α r (-R)) + rayTerm1
    f α r (-R) * z + ∫ t in Icc (-R) R, rayTerm2 f α r t * Real.relu (z - t) := fun r ↦ by
    have htr := taylor_relu_identity r (fourierTransform f (r • (α : E n))) hz
    unfold rayTerm0 rayTerm1; rw [htr, mul_add, mul_add, ← integral_const_mul]
    simp only [rayTerm2, mul_assoc]; ring
  have hint_b : IntegrableOn (fun r : ℝ ↦ rayTerm0 f α r (-R) + R * rayTerm1 f α r (-R)) (Ioi (0 :
    ℝ)) volume := (integrableOn_rayTerm0 hn hf α (-R)).add ((integrableOn_rayTerm1 hn hf α
    (-R)).const_mul R)
  have hint_a : IntegrableOn (fun r : ℝ ↦ rayTerm1 f α r (-R) * z) (Ioi (0 : ℝ)) volume :=
    (integrableOn_rayTerm1 hn hf α (-R)).mul_const z
  have hint_ba : IntegrableOn (fun r : ℝ ↦ (rayTerm0 f α r (-R) + R * rayTerm1 f α r (-R)) +
    rayTerm1 f α r (-R) * z) (Ioi (0 : ℝ)) volume := hint_b.add hint_a
  have hint_g : IntegrableOn (fun r : ℝ ↦ ∫ t in Icc (-R) R, rayTerm2 f α r t * Real.relu (z - t))
    (Ioi (0 : ℝ)) volume := ((integrableOn_rayTerm0 hn hf α z).sub hint_ba).congr_fun (fun r _ ↦ by
    simp only [Pi.sub_apply]; linarith [hpt r]) measurableSet_Ioi
  simp_rw [hpt]
  rw [integral_add hint_ba hint_g, integral_add hint_b hint_a, integral_mul_const,
    ray_integral_swap hn hf α (by fun_prop)
      (by fun_prop : Continuous fun t : ℝ ↦ Real.relu (z - t)).integrableOn_Icc]; ring
private lemma ray_grad_eq_taylor_integral {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ R : ℝ} (hf :
  SatisfiesSmoothnessAssumption f k ρ) (α : UnitSphere n) {z : ℝ} (hz : z ∈ Icc (-R) R) : (∫ r in
  Ioi (0 : ℝ), rayTerm1 f α r z) = (∫ t in Icc (-R) R, integralKernelG f (α, t) * reluStep (z - t))
  + (∫ r in Ioi (0 : ℝ), rayTerm1 f α r (-R)) := by
  have : Fact (volume (Icc (-R) R) < ⊤) := ⟨by simp⟩
  have hpt : ∀ r : ℝ, rayTerm1 f α r z = rayTerm1 f α r (-R) + ∫ t in Icc (-R) R, rayTerm2 f α r t
    * reluStep (z - t) := fun r ↦ by
    have htr := taylor_reluStep_identity r (fourierTransform f (r • (α : E n))) hz
    unfold rayTerm1; rw [htr, mul_add, ← integral_const_mul]
    simp only [rayTerm2, mul_assoc]
  have hint_a := integrableOn_rayTerm1 hn hf α (-R)
  have hint_g : IntegrableOn (fun r : ℝ ↦ ∫ t in Icc (-R) R, rayTerm2 f α r t * reluStep (z - t))
    (Ioi (0 : ℝ)) volume := ((integrableOn_rayTerm1 hn hf α z).sub hint_a).congr_fun (fun r _ ↦ by
    simp only [Pi.sub_apply]; linarith [hpt r]) measurableSet_Ioi
  have hstep_meas : Measurable fun t : ℝ ↦ reluStep (z - t) := measurable_reluStep.comp
    (measurable_const.sub measurable_id)
  have hstep_int : IntegrableOn (fun t : ℝ ↦ reluStep (z - t)) (Icc (-R) R) volume :=
    (integrable_const (1 : ℝ)).mono' hstep_meas.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using abs_reluStep_le_one (z - t))
  simp_rw [hpt]
  rw [integral_add hint_a hint_g, ray_integral_swap hn hf α hstep_meas hstep_int, add_comm]
private lemma integrable_sampleBaseMeasure_relu {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ R : ℝ} (hf
  : SatisfiesSmoothnessAssumption f k ρ) (x : E n) : Integrable (fun p : SampleParam n ↦
  integralKernelG f p * Real.relu (⟪(p.1 : E n), x⟫ - p.2)) (sampleBaseMeasure n R) := by
  have hmeas : Measurable (fun p : SampleParam n ↦ integralKernelG f p * Real.relu (⟪(p.1 : E n),
    x⟫ - p.2)) := (measurable_integralKernelG hf).mul (Real.continuous_relu.measurable.comp
    ((continuous_inner.comp (continuous_subtype_val.fst'.prodMk continuous_const)).sub
    continuous_snd).measurable)
  rw [sampleBaseMeasure_def]
  have hdom : Integrable (fun p : SampleParam n ↦ (8 * Real.pi ^ 2 * ρ) * (‖x‖ + |p.2|))
    ((sphereSurfaceMeasure n).prod (volume.restrict (Icc (-R) R))) := (integrable_const (8 *
    Real.pi ^ 2 * ρ)).mul_prod ((by fun_prop : Continuous fun t : ℝ ↦ ‖x‖ + |t|).integrableOn_Icc)
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.relu_nonneg _)]
  have hrelu : Real.relu (⟪(p.1 : E n), x⟫ - p.2) ≤ ‖x‖ + |p.2| := by
    rw [Real.relu_def]
    exact max_le (by positivity)
      (by linarith [(abs_le.mp (abs_inner_unitSphere_le p.1 x)).2, neg_abs_le p.2])
  exact mul_le_mul (abs_integralKernelG_le hn hf p) hrelu
    (Real.relu_nonneg _) (by have := hf.2.1; positivity)
private lemma integrable_sampleBaseMeasure_reluStep_smul {n k : ℕ} (hn : 0 < n) {f : E n → ℝ} {ρ R
  : ℝ} (hf : SatisfiesSmoothnessAssumption f k ρ) (x : E n) : Integrable (fun p : SampleParam n ↦
  (integralKernelG f p * reluStep (⟪(p.1 : E n), x⟫ - p.2)) • (p.1 : E n)) (sampleBaseMeasure n R)
  := by
  have hmeas : Measurable (fun p : SampleParam n ↦ (integralKernelG f p * reluStep (⟪(p.1 : E n),
    x⟫ - p.2)) • (p.1 : E n)) := ((measurable_integralKernelG hf).mul (measurable_reluStep.comp
    ((continuous_inner.comp (continuous_subtype_val.fst'.prodMk continuous_const)).sub
    continuous_snd).measurable)).smul (measurable_subtype_coe.comp measurable_fst)
  refine (integrable_const (8 * Real.pi ^ 2 * ρ)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with p
  rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (abs_integralKernelG_le hn hf p) (abs_reluStep_le_one _) (abs_nonneg _) (by
    have := hf.2.1; positivity)).trans_eq (mul_one _)
/-- **Explicit integral representation theorem**: for $n \ge 1$, $R > 0$, and $f$ satisfying
  Assumption 1 (`SatisfiesSmoothnessAssumption f k ρ`), the triple `(integralKernelG f,
  integralVecA f R, integralScalarB f R)` satisfies `IsIntegralRepresentation f R ρ`. -/
theorem isIntegralRepresentation_of_smoothness {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n)
  → ℝ} {ρ R : ℝ} (hR : 0 < R) (hf : SatisfiesSmoothnessAssumption f k ρ) : IsIntegralRepresentation
  f R ρ (integralKernelG f) (integralVecA f R) (integralScalarB f R) where
  measurable_g := measurable_integralKernelG hf
  norm_g_le := abs_integralKernelG_le hn hf
  norm_a_le := norm_integralVecA_le hn hf
  abs_b_le := abs_integralScalarB_le hn hR hf
  abs_f_le := fun x _ ↦ abs_le_two_mul_rho_mul_sphereArea hn hf x
  lipschitz_f := fun x _ y _ ↦ abs_sub_le_of_smoothness hn hf x y
  continuous_grad_f := continuous_grad_of_smoothness hn hf
  f_eq_integral := by
    intro x hx
    have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa
      [finrank_euclideanSpace_fin] using hn)
    have hxR : ‖x‖ ≤ R := mem_closedBallR_iff.mp hx
    have hint_re : Integrable (fun ω : E n ↦ (Complex.exp (↑(2 * Real.pi * ⟪ω, x⟫) * Complex.I) *
      fourierTransform f ω).re) volume := Complex.reCLM.integrable_comp
      (integrable_exp_mul_fourierTransform hn hf x)
    rw [eq_integral_re_fourierTransform hn hf x, TauCeti.integral_eq_integral_toSphere_integral_Ioi
      _ hint_re]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, ← sphereSurfaceMeasure_def]
    have hpolar (α : UnitSphere n) : (∫ r in Ioi (0 : ℝ), r ^ (n - 1) * (Complex.exp (↑(2 * Real.pi
      * ⟪r • (α : E n), x⟫) * Complex.I) * fourierTransform f (r • (α : E n))).re) = (∫ t in Icc
      (-R) R, integralKernelG f (α, t) * Real.relu (⟪(α : E n), x⟫ - t)) + toDual ℝ (E n) x ((∫ r
      in Ioi (0 : ℝ), rayTerm1 f α r (-R)) • (α : E n)) + (∫ r in Ioi (0 : ℝ), (rayTerm0 f α r (-R)
      + R * rayTerm1 f α r (-R))) := by
      have hz : ⟪(α : E n), x⟫ ∈ Icc (-R) R := abs_le.mp ((abs_inner_unitSphere_le α x).trans hxR)
      refine (?_ : _ = ∫ r in Ioi (0 : ℝ), rayTerm0 f α r ⟪(α : E n), x⟫).trans ?_
      · exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
          simp only [rayTerm0, real_inner_smul_left, mul_assoc]
      · rw [ray_f_eq_taylor_integral hn hf α hz, toDual_apply_apply, real_inner_smul_right,
        real_inner_comm x]
    simp_rw [hpolar]
    have hint_g_prod := integrable_sampleBaseMeasure_relu hn hf (R := R) x
    rw [sampleBaseMeasure_def] at hint_g_prod
    have hint_g_sphere : Integrable (fun α : UnitSphere n ↦ ∫ t in Icc (-R) R, integralKernelG f
      (α, t) * Real.relu (⟪(α : E n), x⟫ - t)) (sphereSurfaceMeasure n) :=
      hint_g_prod.integral_prod_left
    have hint_a_sphere : Integrable (fun α : UnitSphere n ↦ toDual ℝ (E n) x ((∫ r in Ioi (0 : ℝ),
      rayTerm1 f α r (-R)) • (α : E n))) (sphereSurfaceMeasure n) := (toDual ℝ (E n)
      x).integrable_comp (integrable_sphere_rayTerm1_smul hn hf (-R))
    have hint_ga_sphere : Integrable (fun α : UnitSphere n ↦ (∫ t in Icc (-R) R, integralKernelG f
      (α, t) * Real.relu (⟪(α : E n), x⟫ - t)) + toDual ℝ (E n) x ((∫ r in Ioi (0 : ℝ), rayTerm1 f
      α r (-R)) • (α : E n))) (sphereSurfaceMeasure n) := hint_g_sphere.add hint_a_sphere
    have hint_b_sphere := integrable_sphere_scalarB hn hR hf
    rw [integral_add hint_ga_sphere hint_b_sphere, integral_add hint_g_sphere hint_a_sphere, ←
      integralScalarB_eq]
    congr 1; congr 1
    · rw [sampleBaseMeasure_def, integral_prod _ hint_g_prod]
    · rw [(toDual ℝ (E n) x).integral_comp_comm (integrable_sphere_rayTerm1_smul hn hf (-R)),
      toDual_apply_apply, real_inner_comm x]; rfl
  grad_f_eq_integral := by
    intro x hx
    have : Nontrivial (E n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa
      [finrank_euclideanSpace_fin] using hn)
    have hxR : ‖x‖ ≤ R := mem_closedBallR_iff.mp hx
    rw [grad_eq_integral_of_smoothness hn hf x, TauCeti.integral_eq_integral_toSphere_integral_Ioi
      _ (integrable_grad_fourier_integrand hn hf x)]
    simp only [finrank_euclideanSpace_fin, ← sphereSurfaceMeasure_def]
    have hpolar (α : UnitSphere n) : (∫ r in Ioi (0 : ℝ), r ^ (n - 1) • (((Complex.exp (↑(2 *
      Real.pi * ⟪r • (α : E n), x⟫) * Complex.I) * (Complex.I * ↑(2 * Real.pi) * fourierTransform f
      (r • (α : E n)))).re) • (r • (α : E n)))) = (∫ t in Icc (-R) R, (integralKernelG f (α, t) *
      reluStep (⟪(α : E n), x⟫ - t)) • (α : E n)) + (∫ r in Ioi (0 : ℝ), rayTerm1 f α r (-R)) • (α
      : E n) := by
      have hz : ⟪(α : E n), x⟫ ∈ Icc (-R) R := abs_le.mp ((abs_inner_unitSphere_le α x).trans hxR)
      refine (?_ : _ = (∫ r in Ioi (0 : ℝ), rayTerm1 f α r ⟪(α : E n), x⟫) • (α : E n)).trans ?_
      · rw [← integral_smul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [smul_smul, smul_smul, real_inner_smul_left, ← mul_assoc (2 * Real.pi) r, mul_assoc (r ^
          (n - 1)), ← Complex.re_mul_ofReal]
        congr 1; simp only [rayTerm1]; congr 1; congr 1; push_cast; ring
      · rw [ray_grad_eq_taylor_integral hn hf α hz, add_smul, integral_smul_const]
    simp_rw [hpolar]
    have hint_g_prod := integrable_sampleBaseMeasure_reluStep_smul hn hf (R := R) x
    rw [sampleBaseMeasure_def] at hint_g_prod
    have hint_g_sphere : Integrable (fun α : UnitSphere n ↦ ∫ t in Icc (-R) R, (integralKernelG f
      (α, t) * reluStep (⟪(α : E n), x⟫ - t)) • (α : E n)) (sphereSurfaceMeasure n) :=
      hint_g_prod.integral_prod_left
    rw [integral_add hint_g_sphere (integrable_sphere_rayTerm1_smul hn hf (-R)),
      sampleBaseMeasure_def, integral_prod _ hint_g_prod]; rfl
/-- **Lemma 1** (`\label{lem:integral}`, Section II-C, lines 315–346): Let $f : \mathbb{R}^n \to
  \mathbb{R}$ satisfy Assumption 1 (`SatisfiesSmoothnessAssumption f k ρ`) with $n \ge 1$. For any
  $R > 0$, there exist $g : \mathbb{S}^{n-1} \times \mathbb{R} \to \mathbb{R}$, $a \in
  \mathbb{R}^n$, and $b \in \mathbb{R}$ satisfying `IsIntegralRepresentation f R ρ g a b`,
  Equations (3a)–(3b), and the bounds $\|g\|_{L_\infty} \le 8\pi^2\rho$, $\|a\|_2 \le 4\pi\rho
  A_{n-1}$, and $|b| \le 2\rho A_{n-1}(1 + 2\pi R)$. -/
theorem lemma_integral {n k : ℕ} (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {ρ R : ℝ} (hR : 0
  < R) (hf : SatisfiesSmoothnessAssumption f k ρ) : ∃ (g : SampleParam n → ℝ) (a : EuclideanSpace ℝ
  (Fin n)) (b : ℝ), IsIntegralRepresentation f R ρ g a b ∧ (∀ x ∈ closedBallR n R, f x = (∫ α :
  UnitSphere n, (∫ t in Icc (-R) R, g (α, t) * Real.relu (⟪(α : EuclideanSpace ℝ (Fin n)), x⟫ - t))
  ∂sphereSurfaceMeasure n) + ⟪a, x⟫ + b) ∧ (∀ x ∈ closedBallR n R, ∇ f x = (∫ α : UnitSphere n, (∫
  t in Icc (-R) R, (g (α, t) * reluStep (⟪(α : EuclideanSpace ℝ (Fin n)), x⟫ - t)) • (α :
  EuclideanSpace ℝ (Fin n))) ∂sphereSurfaceMeasure n) + a) ∧ (∀ p : SampleParam n, |g p| ≤ 8 *
  Real.pi ^ 2 * ρ) ∧ ‖a‖ ≤ 4 * Real.pi * ρ * sphereArea n ∧
      |b| ≤ 2 * ρ * sphereArea n * (1 + 2 * Real.pi * R) := by
  have hrep := isIntegralRepresentation_of_smoothness hn hR hf
  refine ⟨integralKernelG f, integralVecA f R, integralScalarB f R, hrep, ?_, ?_, hrep.norm_g_le,
    hrep.norm_a_le, hrep.abs_b_le⟩
  · intro x hx
    rw [hrep.f_eq_integral x hx, sampleBaseMeasure_def, integral_prod _
      (integrable_sampleBaseMeasure_relu hn hf x)]
  · intro x hx
    rw [hrep.grad_f_eq_integral x hx, sampleBaseMeasure_def, integral_prod _
      (integrable_sampleBaseMeasure_reluStep_smul hn hf x)]
end Papers.arxiv_2410_05071

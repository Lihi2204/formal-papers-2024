module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lamperski, Siddharth Salapaka,
   "Function Gradient Approximation with Random Shallow ReLU Networks with Control
   Applications", arXiv:2410.05071 (v1), https://arxiv.org/abs/2410.05071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Papers.arxiv_2410_05071.Defs
public import TauCeti.Analysis.Normed.Group.Cover
public import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Function Approximation by Importance-Sampled Shallow ReLU Networks (Lemma 2)

Formalizes Section II-B (lines 349–444) of `arXiv:2410.05071v1` (*Function Gradient Approximation
with Random Shallow ReLU Networks with Control Applications*), proving the high-probability
$L_\infty(\mathcal{B})$ function approximation bound for the importance-sampled shallow ReLU
network $\mathbf{f}_I$ (Lemma 2):
1. **Essential vs. pointwise supremum on $\mathcal{B}$** (`lInfNormOnBall_eq_csSup_of_continuousOn`,
   `lInfNormOnBall_importanceSamplingNet_sub_eq_csSup`): $\|h\|_{L_\infty(\mathcal{B})} =
   \sup_{x \in \mathcal{B}} |h(x)|$ for continuous $h$ on $\mathcal{B}$ ($R > 0$).
2. **Single-sample centered neuron discrepancy $\boldsymbol{\xi}_i(x)$** (`xiSingle`, `xiClamped`):
   a.s. support membership $(\alpha_i, t_i) \in \mathbb{S}^{n-1} \times [-R, R]$, zero expectation
   $\mathbb{E}[\boldsymbol{\xi}_i(x)] = 0$ (`integral_xiClamped_eq_zero`, line 387), uniform bound
   $|\boldsymbol{\xi}_i(x)| \le \beta$ (`abs_xiClamped_le_betaConst`, line 394), and $L$-Lipschitz
   continuity (`abs_xiClamped_sub_le_lipConst_mul`, line 422).
3. **Sub-Gaussian MGF, covering numbers, and Pisier bound** (`hasSubgaussianMGF_thetaClamped`,
   `exists_finset_isCover_closedBallR_card_le`, `integral_zClamped_le`): $\boldsymbol{\theta}(x) =
   \frac{1}{m}\sum_{i=1}^m \boldsymbol{\xi}_i(x)$ is $(\beta/\sqrt{m})$-sub-Gaussian (line 418),
   $\mathcal{B}$ has an $\epsilon$-cover of size $\le (1 + 2R/\epsilon)^n$ (line 420), and
   $\epsilon = \frac{1}{L\sqrt{m}}$ yields the expected supremum bound (line 438).
4. **Functional Hoeffding / McDiarmid tail inversion & Lemma 2** (`hasBoundedDifferences_zClamped`,
   `measureReal_zClamped_ge_integral_add_le`, `lemma_importance_of_rep`): bounded-differences
   concentration of $\boldsymbol{z} = \sup_{x \in \mathcal{B}} |\boldsymbol{\theta}(x)|$ proves
   Equation (5) (`\label{eq:funHoeffdingInvert}`, line 409) and **Lemma 2**.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Real Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_05071

/-! ### 1. Essential Supremum vs. Pointwise Supremum on $\mathcal{B}$ -/

theorem closedBallR_nonempty {n : ℕ} {R : ℝ} (hR : 0 ≤ R) : (closedBallR n R).Nonempty :=
  ⟨0, by simp [hR]⟩
theorem isCompact_closedBallR (n : ℕ) (R : ℝ) : IsCompact (closedBallR n R) :=
  isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R
theorem bddAbove_image_abs_closedBallR_of_continuousOn {n : ℕ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContinuousOn h (closedBallR n R)) :
    BddAbove ((fun x ↦ |h x|) '' closedBallR n R) :=
  ((isCompact_closedBallR n R).image_of_continuousOn (continuous_abs.comp_continuousOn hh)).bddAbove
/-- For any function $h : \mathbb{R}^n \to \mathbb{R}$ continuous on $\mathcal{B}$ ($R > 0$),
$\|h\|_{L_\infty(\mathcal{B})} = \sup_{x \in \mathcal{B}} |h(x)|$. -/
theorem lInfNormOnBall_eq_csSup_of_continuousOn {n : ℕ} {R : ℝ} (hR : 0 < R)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContinuousOn h (closedBallR n R)) :
    lInfNormOnBall R h = sSup ((fun x ↦ |h x|) '' closedBallR n R) := by
  set S : Set ℝ := (fun x ↦ |h x|) '' closedBallR n R
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBallR n R := by simp [hR.le]
  have hS_bdd : BddAbove S := bddAbove_image_abs_closedBallR_of_continuousOn hh
  have hS_nn : 0 ≤ sSup S := (abs_nonneg (h 0)).trans (le_csSup hS_bdd ⟨0, h0, rfl⟩)
  refine le_antisymm (lInfNormOnBall_le_of_forall hS_nn fun x hx ↦ le_csSup hS_bdd ⟨x, hx, rfl⟩)
    (csSup_le ⟨|h 0|, 0, h0, rfl⟩ ?_)
  rintro _ ⟨x₀, hx₀, rfl⟩; by_contra! hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (continuous_abs.comp_continuousOn hh)
    x₀ hx₀ ((|h x₀| - lInfNormOnBall R h) / 2) (half_pos (sub_pos.mpr hlt))
  set U := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∩ Metric.ball x₀ δ
  have hU_open : IsOpen U := isOpen_ball.inter isOpen_ball
  have hx₀_cl : x₀ ∈ closure (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    rwa [closure_ball (0 : EuclideanSpace ℝ (Fin n)) hR.ne']
  obtain ⟨y, hy_R, hy_δ⟩ := (Metric.mem_closure_iff.mp hx₀_cl) δ hδ_pos
  have hU_ne : U.Nonempty := ⟨y, hy_R, Metric.mem_ball'.mp hy_δ⟩
  have hU_sub : U ⊆ closedBallR n R := Set.inter_subset_left.trans Metric.ball_subset_closedBall
  have hae_bd : ∀ᵐ x ∂volume.restrict (closedBallR n R), ‖h x‖ ≤ sSup S := by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
    simpa [Real.norm_eq_abs] using le_csSup hS_bdd ⟨x, hx, rfl⟩
  have h_ne_top : (eLpNormEssSup h (volume.restrict (closedBallR n R))) ≠ ⊤ :=
    ne_of_lt (eLpNormEssSup_lt_top_of_ae_bound hae_bd)
  have hae_le : ∀ᵐ y ∂volume.restrict (closedBallR n R), |h y| ≤ lInfNormOnBall R h := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup h (volume.restrict (closedBallR n R))] with y hy
    rw [lInfNormOnBall_def, ← ENNReal.ofReal_le_ofReal_iff (ENNReal.toReal_nonneg),
      ENNReal.ofReal_toReal h_ne_top]; simpa [Real.eNorm_eq_ofReal_abs] using hy
  have hU_null : (volume.restrict (closedBallR n R)) U = 0 := by
    refine measure_mono_null (fun y hy ↦ not_le.mpr ?_) (ae_iff.mp hae_le)
    have hd := hδ y (hU_sub hy) hy.2; dsimp [Function.comp] at hd
    rw [Real.dist_eq, abs_lt] at hd; linarith
  rw [Measure.restrict_apply hU_open.measurableSet,
    Set.inter_eq_self_of_subset_left hU_sub] at hU_null
  exact (hU_open.measure_pos volume hU_ne).ne' hU_null
theorem continuous_importanceSamplingNet {n m : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (g P : SampleParam n → ℝ) (θ : Fin m → SampleParam n) :
    Continuous (importanceSamplingNet a b g P θ) := by
  rw [funext (importanceSamplingNet_def a b g P θ)]; fun_prop
theorem continuousOn_importanceSamplingNet_sub_of_rep {n m : ℕ} {f} {R ρ : ℝ} {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b) (θ : Fin m → SampleParam n) :
    ContinuousOn (fun x ↦ importanceSamplingNet a b g P θ x - f x) (closedBallR n R) := by
  refine (continuous_importanceSamplingNet a b g P θ).continuousOn.sub ?_
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  set Lf : ℝ := |4 * Real.pi * sphereArea n * ρ| + 1; have hLf_pos : 0 < Lf := by positivity
  refine ⟨ε / Lf, div_pos hε hLf_pos, fun y hy hxy ↦ ?_⟩
  rw [dist_eq_norm] at hxy; rw [Real.dist_eq]
  calc |f y - f x| ≤ 4 * Real.pi * sphereArea n * ρ * ‖y - x‖ := hrep.lipschitz_f y hy x hx
    _ ≤ Lf * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (norm_nonneg _)
    _ < Lf * (ε / Lf) := mul_lt_mul_of_pos_left hxy hLf_pos
    _ = ε := mul_div_cancel₀ ε hLf_pos.ne'
/-- When $(g, a, b)$ is an integral representation of $f$ on $\mathcal{B}$ ($R > 0$),
$\|\mathbf{f}_I - f\|_{L_\infty(\mathcal{B})} =
\sup_{x \in \mathcal{B}} |\mathbf{f}_I(x) - f(x)|$. -/
theorem lInfNormOnBall_importanceSamplingNet_sub_eq_csSup {n m : ℕ} {f} {R ρ : ℝ} (hR : 0 < R)
    {g P} {a b} (hrep : IsIntegralRepresentation f R ρ g a b) (θ : Fin m → SampleParam n) :
    lInfNormOnBall R (fun x ↦ importanceSamplingNet a b g P θ x - f x) =
      sSup ((fun x ↦ |importanceSamplingNet a b g P θ x - f x|) '' closedBallR n R) :=
  lInfNormOnBall_eq_csSup_of_continuousOn hR (continuousOn_importanceSamplingNet_sub_of_rep hrep θ)

/-! ### 2. Single-Sample Discrepancy $\boldsymbol{\xi}_i(x)$ and Support Membership -/

theorem ae_snd_mem_Icc_sampleBaseMeasure (n : ℕ) (R : ℝ) :
    ∀ᵐ p ∂sampleBaseMeasure n R, p.2 ∈ Set.Icc (-R) R := by
  rw [ae_iff]; have hset : {p : SampleParam n | ¬ p.2 ∈ Set.Icc (-R) R} =
      Set.univ ×ˢ (Set.Icc (-R) R)ᶜ := by ext ⟨α, t⟩; simp
  rw [hset, sampleBaseMeasure_def, Measure.prod_prod,
    Measure.restrict_apply isClosed_Icc.measurableSet.compl,
    Set.compl_inter_self, measure_empty, mul_zero]
theorem ae_snd_mem_Icc_sampleMeasure {n : ℕ} (R : ℝ) (P : SampleParam n → ℝ) :
    ∀ᵐ p ∂sampleMeasure R P, p.2 ∈ Set.Icc (-R) R :=
  withDensity_absolutelyContinuous (sampleBaseMeasure n R)
    (fun p ↦ ENNReal.ofReal (P p)) (ae_snd_mem_Icc_sampleBaseMeasure n R)
theorem ae_forall_snd_mem_Icc_pi_sampleMeasure {n m : ℕ} {R Pmin : ℝ} {P : SampleParam n → ℝ}
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) :
    ∀ᵐ θ ∂Measure.pi (fun _ : Fin m ↦ sampleMeasure R P),
      ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R := by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  exact Filter.eventually_all.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin m ↦ sampleMeasure R P) i).quasiMeasurePreserving.ae
      (ae_snd_mem_Icc_sampleMeasure R P)
/-- Single-sample centered neuron discrepancy $\boldsymbol{\xi}_i(x)$ (Section II-B, line 383). -/
def xiSingle {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (g P : SampleParam n → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (p : SampleParam n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (g p / P p) * Real.relu (⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2) + ⟪a, x⟫ + b - f x
lemma xiSingle_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (g P : SampleParam n → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (p : SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    xiSingle f g P a b p x =
      (g p / P p) * Real.relu (⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2) + ⟪a, x⟫ + b - f x :=
  rfl
/-- Support-clamped single-sample discrepancy agreeing with `xiSingle` on
$\mathbb{S}^{n-1} \times [-R, R]$ and vanishing off $[-R, R]$. -/
def xiClamped {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (g P : SampleParam n → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (p : SampleParam n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if p.2 ∈ Set.Icc (-R) R then xiSingle f g P a b p x else 0
lemma xiClamped_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (g P : SampleParam n → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (p : SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    xiClamped f R g P a b p x = if p.2 ∈ Set.Icc (-R) R then xiSingle f g P a b p x else 0 := rfl
@[simp] theorem xiClamped_of_mem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ)
    (g P : SampleParam n → ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) {p : SampleParam n}
    (hp : p.2 ∈ Set.Icc (-R) R) (x : EuclideanSpace ℝ (Fin n)) :
    xiClamped f R g P a b p x = xiSingle f g P a b p x := by simp [xiClamped_def, hp]
@[simp] theorem xiClamped_of_notMem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ)
    (g P : SampleParam n → ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) {p : SampleParam n}
    (hp : p.2 ∉ Set.Icc (-R) R) (x : EuclideanSpace ℝ (Fin n)) :
    xiClamped f R g P a b p x = 0 := by simp [xiClamped_def, hp]
theorem measurable_xiSingle_left {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {g P : SampleParam n → ℝ} (hg : Measurable g) (hP : Measurable P)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun p : SampleParam n ↦ xiSingle f g P a b p x) := by
  unfold xiSingle
  have hcont : Continuous (fun p : SampleParam n ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2) :=
    ((continuous_subtype_val.comp continuous_fst).inner continuous_const).sub continuous_snd
  exact ((((hg.div hP).mul (Real.continuous_relu.comp hcont).measurable).add_const ⟪a, x⟫).add_const
    b).sub_const (f x)
theorem measurable_xiClamped_left {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ)
    {g P : SampleParam n → ℝ} (hg : Measurable g) (hP : Measurable P)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun p : SampleParam n ↦ xiClamped f R g P a b p x) :=
  Measurable.ite (isClosed_Icc.measurableSet.preimage measurable_snd)
    (measurable_xiSingle_left f hg hP a b x) measurable_const

/-! ### 3. Zero Mean, Uniform Bound $\beta$, and Lipschitz Constant $L$ of $\boldsymbol{\xi}_i$ -/

private lemma nonneg_rho_of_rep_sample {n : ℕ} {f} {R ρ : ℝ} {g : SampleParam n → ℝ} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b) (p : SampleParam n) : 0 ≤ ρ := by
  have h1 : 0 ≤ 8 * Real.pi ^ 2 * ρ := (abs_nonneg (g p)).trans (hrep.norm_g_le p)
  have hpi : 0 < 8 * Real.pi ^ 2 := by positivity
  nlinarith
theorem abs_g_div_P_le_of_mem {n : ℕ} {f} {R ρ Pmin : ℝ} {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {p : SampleParam n}
    (hp : p.2 ∈ Set.Icc (-R) R) : |g p / P p| ≤ 8 * Real.pi ^ 2 * ρ / Pmin := by
  have hPmin : 0 < Pmin := hP.2.1; have hPp_ge : Pmin ≤ P p := hP.2.2.2.1 p hp
  rw [abs_div, abs_of_pos (hPmin.trans_le hPp_ge)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hPmin hPp_ge).trans
    (div_le_div_of_nonneg_right (hrep.norm_g_le p) hPmin.le)
theorem abs_relu_inner_sub_le_two_mul_R {n : ℕ} {R : ℝ} {p : SampleParam n}
    (hp : p.2 ∈ Set.Icc (-R) R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBallR n R) :
    |Real.relu (⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2)| ≤ 2 * R := by
  rw [abs_of_nonneg (Real.relu_nonneg _)]
  have hinner : |⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫| ≤ R :=
    (abs_inner_unitSphere_le p.1 x).trans (mem_closedBallR_iff.mp hx)
  exact (Real.relu_le_abs _).trans ((abs_sub _ _).trans
    ((add_le_add hinner (abs_le.mpr hp)).trans_eq (by ring)))
/-- Uniform magnitude bound $|\boldsymbol{\xi}_i(x)| \le \beta$ on $\mathcal{B}$ (line 394). -/
theorem abs_xiClamped_le_betaConst {n : ℕ} {f} {R ρ Pmin : ℝ} {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) (p : SampleParam n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBallR n R) :
    |xiClamped f R g P a b p x| ≤ betaConst n R ρ Pmin := by
  by_cases hp : p.2 ∈ Set.Icc (-R) R
  · rw [xiClamped_of_mem f R g P a b hp x, xiSingle_def, betaConst_def]
    set u := (g p / P p) * Real.relu (⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2)
    have h1 : |u| ≤ 16 * Real.pi ^ 2 * ρ * R / Pmin := by
      dsimp only [u]; rw [abs_mul]
      exact (mul_le_mul (abs_g_div_P_le_of_mem hrep hP hp)
        (abs_relu_inner_sub_le_two_mul_R hp hx) (abs_nonneg _)
        ((abs_nonneg _).trans (abs_g_div_P_le_of_mem hrep hP hp))).trans_eq (by ring)
    have h2 : |⟪a, x⟫| ≤ 4 * Real.pi * ρ * sphereArea n * R :=
      (abs_real_inner_le_norm a x).trans (mul_le_mul hrep.norm_a_le (mem_closedBallR_iff.mp hx)
        (norm_nonneg _) ((norm_nonneg a).trans hrep.norm_a_le))
    have htri : |u + ⟪a, x⟫ + b - f x| ≤ |u| + |⟪a, x⟫| + |b| + |f x| := by
      refine (abs_sub _ _).trans ?_; gcongr
      refine (abs_add_le _ _).trans ?_; gcongr; exact abs_add_le _ _
    linarith [hrep.abs_b_le, hrep.abs_f_le x hx]
  · rw [xiClamped_of_notMem f R g P a b hp x, abs_zero]
    exact betaConst_nonneg n hP.1 (nonneg_rho_of_rep_sample hrep p) hP.2.1
/-- Global $L$-Lipschitz bound $|\boldsymbol{\xi}_i(x) - \boldsymbol{\xi}_i(y)| \le L \|x - y\|_2$
for `xiClamped` across all $p$ and $x, y \in \mathcal{B}$ (Section II-B, line 422). -/
theorem abs_xiClamped_sub_le_lipConst_mul {n : ℕ} {f} {R ρ Pmin : ℝ} {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) (p : SampleParam n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBallR n R) (hy : y ∈ closedBallR n R) :
    |xiClamped f R g P a b p x - xiClamped f R g P a b p y| ≤ lipConst n ρ Pmin * ‖x - y‖ := by
  by_cases hp : p.2 ∈ Set.Icc (-R) R
  · rw [xiClamped_of_mem f R g P a b hp x, xiClamped_of_mem f R g P a b hp y]
    set Δσ := Real.relu (⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2) -
      Real.relu (⟪(p.1 : EuclideanSpace ℝ (Fin n)), y⟫ - p.2)
    have hsplit : xiSingle f g P a b p x - xiSingle f g P a b p y =
        (g p / P p) * Δσ + ⟪a, x - y⟫ - (f x - f y) := by
      dsimp only [Δσ]; simp only [xiSingle_def, inner_sub_right]; ring
    have hrelu : |Δσ| ≤ ‖x - y‖ := by
      dsimp only [Δσ]; refine (Real.abs_relu_sub_relu_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right, ← inner_sub_right]; exact abs_inner_unitSphere_le p.1 (x - y)
    have h1 : |(g p / P p) * Δσ| ≤ (8 * Real.pi ^ 2 * ρ / Pmin) * ‖x - y‖ := by
      rw [abs_mul]
      exact mul_le_mul (abs_g_div_P_le_of_mem hrep hP hp) hrelu (abs_nonneg _)
        ((abs_nonneg _).trans (abs_g_div_P_le_of_mem hrep hP hp))
    have h2 : |⟪a, x - y⟫| ≤ (4 * Real.pi * ρ * sphereArea n) * ‖x - y‖ :=
      (abs_real_inner_le_norm a (x - y)).trans
        (mul_le_mul_of_nonneg_right hrep.norm_a_le (norm_nonneg _))
    rw [hsplit, lipConst_def]; have htri : |(g p / P p) * Δσ + ⟪a, x - y⟫ - (f x - f y)| ≤
        |(g p / P p) * Δσ| + |⟪a, x - y⟫| + |f x - f y| := by
      refine (abs_sub _ _).trans ?_; gcongr; exact abs_add_le _ _
    linarith [hrep.lipschitz_f x hx y hy]
  · rw [xiClamped_of_notMem f R g P a b hp x, xiClamped_of_notMem f R g P a b hp y,
      sub_self, abs_zero]
    exact mul_nonneg (lipConst_nonneg n (nonneg_rho_of_rep_sample hrep p) hP.2.1) (norm_nonneg _)
/-- Zero-mean property $\mathbb{E}[\boldsymbol{\xi}_i(x)] = 0$ for all $x \in \mathcal{B}$ under
the importance sampling measure `sampleMeasure R P` (Section II-B, line 387). -/
theorem integral_xiClamped_eq_zero {n : ℕ} {f} {R ρ Pmin : ℝ} {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBallR n R) :
    ∫ p, xiClamped f R g P a b p x ∂sampleMeasure R P = 0 := by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  let φ : SampleParam n → ℝ := fun p ↦ if p.2 ∈ Set.Icc (-R) R then
      (g p / P p) * Real.relu (⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2) else 0
  set c : ℝ := ⟪a, x⟫ + b - f x
  have hφ_meas : Measurable φ := by
    have hcont : Continuous (fun p : SampleParam n ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2) :=
      ((continuous_subtype_val.comp continuous_fst).inner continuous_const).sub continuous_snd
    exact Measurable.ite (isClosed_Icc.measurableSet.preimage measurable_snd)
      ((hrep.measurable_g.div hP.2.2.1).mul (Real.continuous_relu.comp hcont).measurable)
      measurable_const
  have hφ_bd : ∀ p : SampleParam n, |φ p| ≤ |16 * Real.pi ^ 2 * ρ * R / Pmin| := fun p ↦ by
    dsimp only [φ]; split_ifs with hp
    · rw [abs_mul]
      have h1 := abs_g_div_P_le_of_mem hrep hP hp; have h2 := abs_relu_inner_sub_le_two_mul_R hp hx
      refine (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans ?_
      rw [show (8 * Real.pi ^ 2 * ρ / Pmin) * (2 * R) = 16 * Real.pi ^ 2 * ρ * R / Pmin by ring]
      exact le_abs_self _
    · rw [abs_zero]; exact abs_nonneg _
  have hφ_int : Integrable φ (sampleMeasure R P) :=
    (integrable_const |16 * Real.pi ^ 2 * ρ * R / Pmin|).mono' hφ_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ by simpa only [Real.norm_eq_abs] using hφ_bd p)
  have hae_split : (fun p ↦ xiClamped f R g P a b p x) =ᵐ[sampleMeasure R P] fun p ↦ φ p + c := by
    filter_upwards [ae_snd_mem_Icc_sampleMeasure R P] with p hp
    dsimp only [φ, c]; rw [xiClamped_of_mem f R g P a b hp x, xiSingle_def]; split_ifs; ring
  rw [integral_congr_ae hae_split, integral_add hφ_int (integrable_const c),
    integral_const, probReal_univ, smul_eq_mul, one_mul, sampleMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hP.2.2.1.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hae_base :
      (fun p : SampleParam n ↦ (ENNReal.ofReal (P p)).toReal • φ p) =ᵐ[sampleBaseMeasure n R]
        fun p ↦ g p * Real.relu (⟪(p.1 : EuclideanSpace ℝ (Fin n)), x⟫ - p.2) := by
    filter_upwards [ae_snd_mem_Icc_sampleBaseMeasure n R] with p hp
    have hPp_pos : 0 < P p := hP.2.1.trans_le (hP.2.2.2.1 p hp); dsimp only [φ]; split_ifs
    rw [ENNReal.toReal_ofReal hPp_pos.le, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hPp_pos.ne']
  rw [integral_congr_ae hae_base]; linarith [hrep.f_eq_integral x hx]

/-! ### 4. Empirical Discrepancy $\boldsymbol{\theta}(x)$, Sub-Gaussian MGF, and Metric-Net Bound -/

/-- Empirical average $\boldsymbol{\theta}(x) = \frac{1}{m}\sum_{i=1}^m \boldsymbol{\xi}_i(x)$
over $m$ samples (Section II-B, line 382). -/
def thetaClamped {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (g P : SampleParam n → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (θ : Fin m → SampleParam n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, xiClamped f R g P a b (θ i) x
lemma thetaClamped_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ)
    (g P : SampleParam n → ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (θ : Fin m → SampleParam n) (x : EuclideanSpace ℝ (Fin n)) :
    thetaClamped f R g P a b θ x = (m : ℝ)⁻¹ * ∑ i : Fin m, xiClamped f R g P a b (θ i) x := rfl
theorem thetaClamped_eq_importanceSamplingNet_sub_of_forall_mem {n m : ℕ} (hm : 0 < m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (g P : SampleParam n → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) {θ : Fin m → SampleParam n}
    (hθ : ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R) (x : EuclideanSpace ℝ (Fin n)) :
    thetaClamped f R g P a b θ x = importanceSamplingNet a b g P θ x - f x := by
  have hsum : ∀ i, xiClamped f R g P a b (θ i) x =
      (g (θ i) / P (θ i)) * Real.relu (⟪((θ i).1 : EuclideanSpace ℝ (Fin n)), x⟫ - (θ i).2) +
        (⟪a, x⟫ + b - f x) := fun i ↦ by
    rw [xiClamped_of_mem f R g P a b (hθ i) x, xiSingle_def]; ring
  simp only [thetaClamped_def, importanceSamplingNet_def, hsum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0), one_mul]
  ring
theorem abs_thetaClamped_le_betaConst {n m : ℕ} {f} {R ρ Pmin : ℝ} (hρ : 0 ≤ ρ) {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) (θ : Fin m → SampleParam n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBallR n R) :
    |thetaClamped f R g P a b θ x| ≤ betaConst n R ρ Pmin := by
  have hβ_nonneg : 0 ≤ betaConst n R ρ Pmin := betaConst_nonneg n hP.1 hρ hP.2.1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [thetaClamped_def] using hβ_nonneg
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [thetaClamped_def, abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hm_pos.le)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      abs_xiClamped_le_betaConst hrep hP (θ i) hx) (inv_nonneg.mpr hm_pos.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
theorem abs_thetaClamped_sub_le_lipConst_mul {n m : ℕ} {f} {R ρ Pmin : ℝ} (hρ : 0 ≤ ρ) {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) (θ : Fin m → SampleParam n)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBallR n R) (hy : y ∈ closedBallR n R) :
    |thetaClamped f R g P a b θ x - thetaClamped f R g P a b θ y| ≤
      lipConst n ρ Pmin * ‖x - y‖ := by
  have hL_nonneg : 0 ≤ lipConst n ρ Pmin := lipConst_nonneg n hρ hP.2.1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [thetaClamped_def] using mul_nonneg hL_nonneg (norm_nonneg _)
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [thetaClamped_def, thetaClamped_def, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_pos (inv_pos.mpr hm_pos)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (inv_nonneg.mpr hm_pos.le)).trans ?_
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      abs_xiClamped_sub_le_lipConst_mul hrep hP (θ i) hx hy) (inv_nonneg.mpr hm_pos.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
/-- For every $x \in \mathcal{B}$ and $m \ge 1$, $\boldsymbol{\theta}(x)$ is
$(\beta / \sqrt{m})$-sub-Gaussian under $P^{\otimes m}$ (Section II-B, line 418). -/
theorem hasSubgaussianMGF_thetaClamped {n m : ℕ} (hm : 0 < m) {f} {R ρ Pmin : ℝ} (hρ : 0 ≤ ρ)
    {g P} {a b} (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBallR n R) :
    HasSubgaussianMGF (fun θ : Fin m → SampleParam n ↦ thetaClamped f R g P a b θ x)
      ((betaConst n R ρ Pmin).toNNReal ^ 2 / (m : ℝ≥0))
      (Measure.pi fun _ : Fin m ↦ sampleMeasure R P) := by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  let μ_m := Measure.pi fun _ : Fin m ↦ sampleMeasure R P
  let ξ : SampleParam n → ℝ := fun p ↦ xiClamped f R g P a b p x; set β : ℝ := betaConst n R ρ Pmin
  have hβ_nonneg : 0 ≤ β := betaConst_nonneg n hP.1 hρ hP.2.1
  have hξ_meas : Measurable ξ := measurable_xiClamped_left f R hrep.measurable_g hP.2.2.1 a b x
  have hpar : ((‖β - -β‖₊ / 2) ^ 2 : ℝ≥0) = β.toNNReal ^ 2 := by
    ext; push_cast; rw [Real.norm_eq_abs, Real.coe_toNNReal β hβ_nonneg,
      show β - -β = 2 * β by ring, abs_of_nonneg (by linarith)]; ring
  have hindep : iIndepFun (fun (i : Fin m) (θ : Fin m → SampleParam n) ↦ ξ (θ i)) μ_m :=
    iIndepFun_pi fun _ ↦ hξ_meas.aemeasurable
  have hcoord : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (fun θ : Fin m → SampleParam n ↦ ξ (θ i)) (β.toNNReal ^ 2) μ_m := by
    intro i _; rw [← hpar]
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (hξ_meas.comp (measurable_pi_apply i)).aemeasurable
      (ae_of_all _ fun θ ↦ abs_le.mp (abs_xiClamped_le_betaConst hrep hP (θ i) hx)) ?_
    have hint : ∫ θ : Fin m → SampleParam n, ξ (θ i) ∂μ_m = ∫ p, ξ p ∂sampleMeasure R P := by
      conv_rhs => rw [← (measurePreserving_eval (fun _ : Fin m ↦ sampleMeasure R P) i).map_eq]
      exact (integral_map (measurable_pi_apply i).aemeasurable hξ_meas.aestronglyMeasurable).symm
    rw [hint]; exact integral_xiClamped_eq_zero hrep hP hx
  have hscaled := (HasSubgaussianMGF.sum_of_iIndepFun hindep hcoord).const_mul (m : ℝ)⁻¹
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hproxy : NNReal.mk ((m : ℝ)⁻¹ ^ 2) (sq_nonneg _) * (∑ _i : Fin m, β.toNNReal ^ 2) =
      β.toNNReal ^ 2 / (m : ℝ≥0) := by
    ext; simp only [NNReal.coe_mul, NNReal.coe_mk, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, NNReal.coe_natCast, NNReal.coe_div]; field_simp [hm_ne]
  exact hproxy ▸ hscaled
/-- Clamped uniform supremum discrepancy
$\boldsymbol{z} = \sup_{x \in \mathcal{B}} |\boldsymbol{\theta}(x)|$ (Section II-B, line 400). -/
def zClamped {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (g P : SampleParam n → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (θ : Fin m → SampleParam n) : ℝ :=
  sSup ((fun x ↦ |thetaClamped f R g P a b θ x|) '' closedBallR n R)
lemma zClamped_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ)
    (g P : SampleParam n → ℝ) (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (θ : Fin m → SampleParam n) :
    zClamped f R g P a b θ =
      sSup ((fun x ↦ |thetaClamped f R g P a b θ x|) '' closedBallR n R) := rfl
theorem bddAbove_image_abs_thetaClamped {n m : ℕ} {f} {R ρ Pmin : ℝ} (hρ : 0 ≤ ρ) {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) (θ : Fin m → SampleParam n) :
    BddAbove ((fun x ↦ |thetaClamped f R g P a b θ x|) '' closedBallR n R) := by
  refine ⟨betaConst n R ρ Pmin, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact abs_thetaClamped_le_betaConst hρ hrep hP θ hx
theorem zClamped_nonneg {n m : ℕ} {f} {R ρ Pmin : ℝ} (hρ : 0 ≤ ρ) {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) (θ : Fin m → SampleParam n) :
    0 ≤ zClamped f R g P a b θ := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBallR n R := by simp [hP.1.le]
  exact (abs_nonneg (thetaClamped f R g P a b θ 0)).trans
    (le_csSup (bddAbove_image_abs_thetaClamped hρ hrep hP θ) ⟨0, h0_mem, rfl⟩)
theorem zClamped_le_betaConst {n m : ℕ} {f} {R ρ Pmin : ℝ} (hρ : 0 ≤ ρ) {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) (θ : Fin m → SampleParam n) :
    zClamped f R g P a b θ ≤ betaConst n R ρ Pmin := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBallR n R := by simp [hP.1.le]
  refine csSup_le ⟨|thetaClamped f R g P a b θ 0|, 0, h0_mem, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; exact abs_thetaClamped_le_betaConst hρ hrep hP θ hx
theorem zClamped_eq_csSup_importanceSamplingNet_sub_of_forall_mem {n m : ℕ} (hm : 0 < m)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ) (g P : SampleParam n → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) {θ : Fin m → SampleParam n}
    (hθ : ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R) : zClamped f R g P a b θ =
      sSup ((fun x ↦ |importanceSamplingNet a b g P θ x - f x|) '' closedBallR n R) := by
  rw [zClamped_def]; congr 1; ext y
  simp [thetaClamped_eq_importanceSamplingNet_sub_of_forall_mem hm f R g P a b hθ]
theorem zClamped_eq_lInfNormOnBall_of_forall_mem {n m : ℕ} (hm : 0 < m) {f} {R ρ : ℝ}
    (hR : 0 < R) {g} (P : SampleParam n → ℝ) {a b} (hrep : IsIntegralRepresentation f R ρ g a b)
    {θ : Fin m → SampleParam n} (hθ : ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R) :
    zClamped f R g P a b θ =
      lInfNormOnBall R (fun x ↦ importanceSamplingNet a b g P θ x - f x) := by
  rw [zClamped_eq_csSup_importanceSamplingNet_sub_of_forall_mem hm f R g P a b hθ,
    lInfNormOnBall_importanceSamplingNet_sub_eq_csSup hR hrep θ]
theorem sup'_abs_thetaClamped_le_zClamped {n m : ℕ} {f} {R ρ Pmin : ℝ} (hρ : 0 ≤ ρ) {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin)
    {N : Finset (EuclideanSpace ℝ (Fin n))} (hN : N.Nonempty)
    (hNsub : (N : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBallR n R) (θ : Fin m → SampleParam n) :
    N.sup' hN (fun x ↦ |thetaClamped f R g P a b θ x|) ≤ zClamped f R g P a b θ :=
  Finset.sup'_le hN _ fun x hx ↦
    le_csSup (bddAbove_image_abs_thetaClamped hρ hrep hP θ) ⟨x, hNsub (Finset.mem_coe.mpr hx), rfl⟩
/-- $\epsilon$-net discretization bound $\boldsymbol{z} \le L\epsilon +
\max_{x_i \in \hat{\mathcal{C}}_\epsilon} |\boldsymbol{\theta}(x_i)|$ (Section II-B, line 428). -/
theorem zClamped_le_sup'_abs_thetaClamped_add_lipConst_mul {n m : ℕ} {f} {R ρ Pmin : ℝ}
    (hρ : 0 ≤ ρ) {g P} {a b} (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin)
    {N : Finset (EuclideanSpace ℝ (Fin n))} (hN : N.Nonempty)
    (hNsub : (N : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBallR n R)
    {ε : ℝ≥0} (hcover : Metric.IsCover ε (closedBallR n R) (N : Set (EuclideanSpace ℝ (Fin n))))
    (θ : Fin m → SampleParam n) : zClamped f R g P a b θ ≤
      N.sup' hN (fun x ↦ |thetaClamped f R g P a b θ x|) + lipConst n ρ Pmin * (ε : ℝ) := by
  set F := thetaClamped f R g P a b θ
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBallR n R := by simp [hP.1.le]
  refine csSup_le ⟨|F 0|, 0, h0_mem, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy_set, hxy⟩ := hcover.exists_norm_sub_le hx
  have hL_nonneg : 0 ≤ lipConst n ρ Pmin := lipConst_nonneg n hρ hP.2.1
  have hlip : |F x - F y| ≤ lipConst n ρ Pmin * (ε : ℝ) :=
    (abs_thetaClamped_sub_le_lipConst_mul hρ hrep hP θ hx (hNsub hy_set)).trans
      (mul_le_mul_of_nonneg_left hxy hL_nonneg)
  have hle_sup : |F y| ≤ N.sup' hN (fun u ↦ |F u|) :=
    Finset.le_sup' (fun u ↦ |F u|) (Finset.mem_coe.mp hy_set)
  have htri : |F x| ≤ |F y| + |F x - F y| := by
    simpa only [add_sub_cancel] using abs_add_le (F y) (F x - F y)
  linarith
/-- Volumetric $\epsilon$-covering bound on $\mathcal{B}$: for $R > 0$ and $\epsilon > 0$,
$\mathcal{B}$ admits a nonempty finite $\epsilon$-cover $N \subseteq \mathcal{B}$ with
$|N| \le (1 + 2R/\epsilon)^n$ (Section II-B, line 420). -/
theorem exists_finset_isCover_closedBallR_card_le (n : ℕ) {R : ℝ} (hR : 0 < R)
    {ε : ℝ≥0} (hε : ε ≠ 0) : ∃ N : Finset (EuclideanSpace ℝ (Fin n)), N.Nonempty ∧
      (N : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBallR n R ∧
      Metric.IsCover ε (closedBallR n R) (N : Set (EuclideanSpace ℝ (Fin n))) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / (ε : ℝ)) ^ n := by
  have hsub : closedBallR n R ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R.toNNReal : ℝ) := by
    rw [closedBallR_def, Real.coe_toNNReal R hR.le]
  obtain ⟨N, hNsub, hcover, hcard⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
      (E := EuclideanSpace ℝ (Fin n)) (x := 0) (r := R.toNNReal) (A := closedBallR n R) hε hsub
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBallR n R := by simp [hR.le]
  have hNne : N.Nonempty := Finset.coe_nonempty.mp (hcover.nonempty ⟨0, h0_mem⟩)
  rw [finrank_euclideanSpace_fin, Real.coe_toNNReal R hR.le] at hcard
  exact ⟨N, hNne, hNsub, hcover, hcard⟩
theorem measurable_thetaClamped_left {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (R : ℝ)
    {g P : SampleParam n → ℝ} (hg : Measurable g) (hP : Measurable P)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun θ : Fin m → SampleParam n ↦ thetaClamped f R g P a b θ x) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_xiClamped_left f R hg hP a b x).comp (measurable_pi_apply i)).const_mul _
private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω]
    {s : Finset ι} (hs : s.Nonempty) {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ F i ω)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hF a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have heq : (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ F i ω)) =
        fun ω ↦ F a ω ⊔ t.sup' hne (fun i ↦ F i ω) := funext fun _ ↦ Finset.sup'_cons hne _
    rw [heq]
    exact (hF a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi))
theorem measurable_zClamped {n m : ℕ} {f} {R ρ Pmin : ℝ} (hρ : 0 ≤ ρ) {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) :
    Measurable (zClamped f R g P a b : (Fin m → SampleParam n) → ℝ) := by
  have hε_ne : ∀ k : ℕ, (⟨1 / ((k : ℝ) + 1), by positivity⟩ : ℝ≥0) ≠ 0 := fun k ↦
    ne_of_gt (show (0 : ℝ≥0) < ⟨1 / ((k : ℝ) + 1), by positivity⟩ by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  choose N hNne hNsub hcover _ using fun k : ℕ ↦
    exists_finset_isCover_closedBallR_card_le n hP.1 (hε_ne k)
  let approx : ℕ → (Fin m → SampleParam n) → ℝ := fun k θ ↦
    (N k).sup' (hNne k) (fun x ↦ |thetaClamped f R g P a b θ x|)
  have hmeas_approx : ∀ k : ℕ, Measurable (approx k) := fun k ↦
    measurable_finset_sup' (hNne k) fun x _ ↦ continuous_abs.measurable.comp
      (measurable_thetaClamped_left f R hrep.measurable_g hP.2.2.1 a b x)
  refine measurable_of_tendsto_metrizable hmeas_approx (tendsto_pi_nhds.mpr fun θ ↦ ?_)
  rw [Metric.tendsto_atTop]; intro δ hδ; set L : ℝ := lipConst n ρ Pmin
  obtain ⟨K, hK⟩ := exists_nat_gt (L / δ); refine ⟨K, fun k hk ↦ ?_⟩
  have hle1 := sup'_abs_thetaClamped_le_zClamped hρ hrep hP (hNne k) (hNsub k) θ
  have hle2 := zClamped_le_sup'_abs_thetaClamped_add_lipConst_mul hρ hrep hP
    (hNne k) (hNsub k) (hcover k) θ
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hLk : L * (1 / ((k : ℝ) + 1)) < δ := by
    rw [mul_one_div, div_lt_iff₀ hk_pos]; have hK' : L < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
    have hKk : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; nlinarith
  rw [Real.dist_eq, abs_lt]; dsimp only [approx] at hle1 hle2 ⊢
  change zClamped f R g P a b θ ≤
    (N k).sup' (hNne k) (fun x ↦ |thetaClamped f R g P a b θ x|) + L * (1 / ((k : ℝ) + 1)) at hle2
  constructor <;> linarith
private lemma log_two_mul_pow_le_mul_log {n : ℕ} (hn : 0 < n) {A : ℝ} (hA : 1 ≤ A)
    {C : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ A ^ n) :
    Real.log (2 * C) ≤ (n : ℝ) * Real.log (2 * A) := by
  have h2_le_pow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n)
  have h2C_le : 2 * C ≤ (2 * A) ^ n := calc
    2 * C ≤ 2 * A ^ n := mul_le_mul_of_nonneg_left hC_le zero_le_two
    _ ≤ 2 ^ n * A ^ n := mul_le_mul_of_nonneg_right h2_le_pow (pow_nonneg (zero_le_one.trans hA) n)
    _ = (2 * A) ^ n := (mul_pow 2 A n).symm
  exact (Real.log_le_log (by positivity) h2C_le).trans_eq (Real.log_pow (2 * A) n)
/-- Expected supremum bound (Section II-B, line 438):
$\mathbb{E}[\boldsymbol{z}] \le \frac{1}{\sqrt{m}}\bigl(1 + \kappa_2
\sqrt{\log(2(1 + 2RL\sqrt{m}))}\bigr)$. -/
theorem integral_zClamped_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {f} {R ρ Pmin : ℝ} (hρ : 0 < ρ)
    {g P : SampleParam n → ℝ} {a b} (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) :
    ∫ θ, zClamped f R g P a b θ ∂Measure.pi (fun _ : Fin m ↦ sampleMeasure R P) ≤
      (1 / Real.sqrt (m : ℝ)) * (1 + kappa2Const n R ρ Pmin *
          Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ))))) := by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  let μ_m := Measure.pi fun _ : Fin m ↦ sampleMeasure R P
  set L : ℝ := lipConst n ρ Pmin; set β : ℝ := betaConst n R ρ Pmin
  have hR : 0 < R := hP.1; have hL_pos : 0 < L := lipConst_pos hn hρ hP.2.1
  have hβ_pos : 0 < β := betaConst_pos hn hR hρ hP.2.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set ε_real : ℝ := 1 / (L * Real.sqrt (m : ℝ)); have hε_pos : 0 < ε_real := by positivity
  let ε : ℝ≥0 := ⟨ε_real, hε_pos.le⟩
  have hε_ne : ε ≠ 0 := ne_of_gt (show (0 : ℝ≥0) < ε by exact_mod_cast hε_pos)
  obtain ⟨N, hNne, hNsub, hcover, hcard⟩ := exists_finset_isCover_closedBallR_card_le n hR hε_ne
  set A : ℝ := 1 + 2 * R * L * Real.sqrt (m : ℝ)
  have hA_ge_one : 1 ≤ A := by
    dsimp only [A]; linarith [show 0 < 2 * R * L * Real.sqrt (m : ℝ) by positivity]
  have hcard_A : (N.card : ℝ) ≤ A ^ n := by
    have hratio : 1 + 2 * R / (ε : ℝ) = A := by
      change 1 + 2 * R / (1 / (L * Real.sqrt (m : ℝ))) = 1 + 2 * R * L * Real.sqrt (m : ℝ)
      field_simp [hL_pos.ne', hsqrt_m_pos.ne']
    rwa [hratio] at hcard
  let c : ℝ≥0 := β.toNNReal ^ 2 / (m : ℝ≥0); have hX : ∀ x ∈ N,
      HasSubgaussianMGF (fun θ : Fin m → SampleParam n ↦ thetaClamped f R g P a b θ x) c μ_m :=
    fun x hx ↦ hasSubgaussianMGF_thetaClamped hm hρ.le hrep hP (hNsub (Finset.mem_coe.mpr hx))
  have hz_int : Integrable (zClamped f R g P a b) μ_m := by
    refine (integrable_const β).mono' (measurable_zClamped hρ.le hrep hP).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (zClamped_nonneg hρ.le hrep hP θ)]
    exact zClamped_le_betaConst hρ.le hrep hP θ
  have hsup_int : Integrable (fun θ ↦ N.sup' hNne (fun x ↦ |thetaClamped f R g P a b θ x|)) μ_m :=
    integrable_sup'_abs_of_hasSubgaussianMGF hNne hX
  have hLε : L * (ε : ℝ) = 1 / Real.sqrt (m : ℝ) := by
    change L * (1 / (L * Real.sqrt (m : ℝ))) = 1 / Real.sqrt (m : ℝ)
    field_simp [hL_pos.ne', hsqrt_m_pos.ne']
  have hint_le : ∫ θ, zClamped f R g P a b θ ∂μ_m ≤
      (∫ θ, N.sup' hNne (fun x ↦ |thetaClamped f R g P a b θ x|) ∂μ_m) +
        1 / Real.sqrt (m : ℝ) := by
    refine (integral_mono hz_int (hsup_int.add (integrable_const _))
      (zClamped_le_sup'_abs_thetaClamped_add_lipConst_mul hρ.le hrep hP hNne hNsub
        hcover)).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hsup_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, hLε]
  have hpisier := integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF hNne hX
  have hlog : Real.log (2 * (N.card : ℝ)) ≤ (n : ℝ) * Real.log (2 * A) :=
    log_two_mul_pow_le_mul_log hn hA_ge_one (by exact_mod_cast hNne.card_pos) hcard_A
  have hc_coe : (c : ℝ) = β ^ 2 / (m : ℝ) := by
    dsimp only [c]
    rw [NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal β hβ_pos.le, NNReal.coe_natCast]
  have hlog_nonneg : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  set K := (1 / Real.sqrt (m : ℝ)) * (kappa2Const n R ρ Pmin * Real.sqrt (Real.log (2 * A)))
  have hpisier_bound : Real.sqrt (2 * (c : ℝ) * Real.log (2 * (N.card : ℝ))) ≤ K := by
    have hrad_le : 2 * (c : ℝ) * Real.log (2 * (N.card : ℝ)) ≤ K ^ 2 := by
      calc 2 * (c : ℝ) * Real.log (2 * (N.card : ℝ))
        _ ≤ 2 * (β ^ 2 / (m : ℝ)) * ((n : ℝ) * Real.log (2 * A)) := by
          rw [hc_coe]; exact mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = K ^ 2 := by
          dsimp only [K, β]; rw [kappa2Const_def, mul_pow, mul_pow, mul_pow, div_pow, one_pow,
            Real.sq_sqrt hm_pos.le, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog_nonneg]; ring
    have hrhs_nonneg : 0 ≤ K := by dsimp only [K]; rw [kappa2Const_def]; positivity
    exact (Real.sqrt_le_sqrt hrad_le).trans_eq (Real.sqrt_sq hrhs_nonneg)
  linarith

/-! ### 5. Bounded Differences, Equation (5), and Lemma 2 -/

theorem hasBoundedDifferences_zClamped {n m : ℕ} {f} {R ρ Pmin : ℝ} (hρ : 0 ≤ ρ) {g P} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) :
    HasBoundedDifferences (zClamped f R g P a b : (Fin m → SampleParam n) → ℝ)
      (fun _ : Fin m ↦ 2 * betaConst n R ρ Pmin / (m : ℝ)) := by
  rw [hasBoundedDifferences_iff]; intro i θ θ' hθθ'
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Fin.elim0 i
  · set F := thetaClamped f R g P a b; set c := 2 * betaConst n R ρ Pmin / (m : ℝ)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBallR n R := by simp [hP.1.le]
    have hpt_diff : ∀ x ∈ closedBallR n R, |F θ x - F θ' x| ≤ c := by
      intro x hx; dsimp only [F]
      rw [thetaClamped_def, thetaClamped_def, ← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i]
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hm_pos), inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        exact (abs_sub _ _).trans ((add_le_add (abs_xiClamped_le_betaConst hrep hP (θ i) hx)
          (abs_xiClamped_le_betaConst hrep hP (θ' i) hx)).trans_eq (by ring))
      · intro j _ hji; rw [hθθ' j hji, sub_self]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdir : ∀ u v : Fin m → SampleParam n, (∀ x ∈ closedBallR n R, |F u x - F v x| ≤ c) →
        zClamped f R g P a b u ≤ zClamped f R g P a b v + c := by
      intro u v huv; refine csSup_le ⟨|F u 0|, 0, h0_mem, rfl⟩ ?_; rintro _ ⟨x, hx, rfl⟩
      have h1 : |F u x| ≤ |F v x| + |F u x - F v x| := by
        simpa only [add_sub_cancel] using abs_add_le (F v x) (F u x - F v x)
      have h2 : |F v x| ≤ zClamped f R g P a b v :=
        le_csSup (bddAbove_image_abs_thetaClamped hρ hrep hP v) ⟨x, hx, rfl⟩
      linarith [huv x hx]
    rw [abs_sub_le_iff]
    exact ⟨by linarith [hdir θ θ' hpt_diff],
      by linarith [hdir θ' θ fun x hx ↦ by rw [abs_sub_comm]; exact hpt_diff x hx]⟩
theorem measureReal_zClamped_sub_integral_ge_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f} {R ρ Pmin : ℝ} (hρ : 0 < ρ) {g P : SampleParam n → ℝ} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real {θ | t ≤ zClamped f R g P a b θ -
          ∫ θ', zClamped f R g P a b θ' ∂Measure.pi (fun _ : Fin m ↦ sampleMeasure R P)} ≤
      Real.exp (-(m : ℝ) * t ^ 2 / (16 * betaConst n R ρ Pmin ^ 2)) := by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2; set β : ℝ := betaConst n R ρ Pmin
  have hβ_pos : 0 < β := betaConst_pos hn hP.1 hρ hP.2.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbd := hasBoundedDifferences_zClamped (m := m) hρ.le hrep hP
  have htail := hbd.measureReal_sub_integral_ge_le
    (fun _ : Fin m ↦ sampleMeasure R P) (measurable_zClamped (m := m) hρ.le hrep hP) ht
  have hsum_sq : (∑ _i : Fin m, (2 * β / (m : ℝ)) ^ 2) = 4 * β ^ 2 / (m : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']; ring
  have hexp_eq : -2 * t ^ 2 / (∑ _i : Fin m, (2 * β / (m : ℝ)) ^ 2) =
      -((m : ℝ) * t ^ 2 / (2 * β ^ 2)) := by
    rw [hsum_sq]; field_simp [hm_pos.ne', hβ_pos.ne']; ring
  refine htail.trans ?_
  rw [hexp_eq, show -(m : ℝ) * t ^ 2 / (16 * β ^ 2) = -((m : ℝ) * t ^ 2 / (16 * β ^ 2)) by ring]
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
/-- **Equation (5)** (`\label{eq:funHoeffdingInvert}`, Section II-B, line 409):
for every $\delta \in (0, 1)$,
$\mathbb{P}\bigl(\boldsymbol{z} \ge \mathbb{E}[\boldsymbol{z}] +
\frac{4\beta\sqrt{\log(\delta^{-1})}}{\sqrt{m}}\bigr) \le \delta$. -/
theorem measureReal_zClamped_ge_integral_add_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f} {R ρ Pmin : ℝ} (hρ : 0 < ρ) {g P : SampleParam n → ℝ} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
        {θ | (∫ θ', zClamped f R g P a b θ' ∂Measure.pi (fun _ : Fin m ↦ sampleMeasure R P)) +
            4 * betaConst n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) / Real.sqrt (m : ℝ) ≤
          zClamped f R g P a b θ} ≤ δ := by
  let μ_m := Measure.pi fun _ : Fin m ↦ sampleMeasure R P; set β : ℝ := betaConst n R ρ Pmin
  have hβ_pos : 0 < β := betaConst_pos hn hP.1 hρ hP.2.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hδ_pos : 0 < δ := hδ.1
  have hlog_nonneg : 0 ≤ Real.log (δ⁻¹) := Real.log_nonneg (one_le_inv₀ hδ_pos |>.mpr hδ.2.le)
  set t : ℝ := 4 * β * Real.sqrt (Real.log (δ⁻¹)) / Real.sqrt (m : ℝ)
  have ht_nonneg : 0 ≤ t := by positivity
  have hset : {θ : Fin m → SampleParam n |
        (∫ θ', zClamped f R g P a b θ' ∂μ_m) + t ≤ zClamped f R g P a b θ} =
      {θ : Fin m → SampleParam n |
        t ≤ zClamped f R g P a b θ - ∫ θ', zClamped f R g P a b θ' ∂μ_m} := by
    ext θ; simp [le_sub_iff_add_le']
  rw [hset]
  refine (measureReal_zClamped_sub_integral_ge_le hn hm hρ hrep hP ht_nonneg).trans_eq ?_
  have hexp : -(m : ℝ) * t ^ 2 / (16 * β ^ 2) = Real.log δ := by
    dsimp only [t]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hlog_nonneg, Real.sq_sqrt hm_pos.le, Real.log_inv]
    field_simp [hm_pos.ne', hβ_pos.ne']; ring
  rw [hexp, Real.exp_log hδ_pos]
/-- Explicit upper bound from Lemma 2 (`\label{lem:importance}`, Section II-B, lines 364–367). -/
def lemma2ErrorBound (n m : ℕ) (R ρ Pmin δ : ℝ) : ℝ := (1 / Real.sqrt (m : ℝ)) *
    (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) + kappa2Const n R ρ Pmin *
        Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))))
lemma lemma2ErrorBound_def (n m : ℕ) (R ρ Pmin δ : ℝ) :
    lemma2ErrorBound n m R ρ Pmin δ = (1 / Real.sqrt (m : ℝ)) *
      (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) + kappa2Const n R ρ Pmin *
          Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ))))) := rfl
/-- **Lemma 2** (`\label{lem:importance}`, representation-parametric form, Section II-B,
lines 358–377): if $(g, a, b)$ is an integral representation of $f$ on $\mathcal{B}$ with parameter
$\rho > 0$ (`IsIntegralRepresentation f R ρ g a b`) and $P$ satisfies Assumption 2 with lower bound
$P_{\min} > 0$ (`SatisfiesPositiveDensityAssumption R P Pmin`), then for all $\delta \in (0, 1)$
and $m \ge 1$, with probability at least $1 - \delta$ over i.i.d. samples
$\theta = ((\alpha_1, t_1), \ldots, (\alpha_m, t_m)) \sim P^{\otimes m}$,
$\|\mathbf{f}_I - f\|_{L_\infty(\mathcal{B})} = \sup_{x \in \mathcal{B}} |\mathbf{f}_I(x) - f(x)|
\le \frac{1}{\sqrt{m}}\bigl(1 + \kappa_1 \sqrt{\log(\delta^{-1})} +
\kappa_2 \sqrt{\log(2(1 + 2RL\sqrt{m}))}\bigr)$. -/
theorem lemma_importance_of_rep {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f} {R ρ Pmin : ℝ} (hρ : 0 < ρ) {g P : SampleParam n → ℝ} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
      {θ | lInfNormOnBall R (fun x ↦ importanceSamplingNet a b g P θ x - f x) ≤
          (1 / Real.sqrt (m : ℝ)) * (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) +
              kappa2Const n R ρ Pmin *
                Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ))))) ∧
        sSup ((fun x ↦ |importanceSamplingNet a b g P θ x - f x|) '' closedBallR n R) ≤
          (1 / Real.sqrt (m : ℝ)) * (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) +
              kappa2Const n R ρ Pmin *
                Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))))} :=
  by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  let μ_m := Measure.pi fun _ : Fin m ↦ sampleMeasure R P
  set B : ℝ := lemma2ErrorBound n m R ρ Pmin δ
  set E_z : Set (Fin m → SampleParam n) := {θ | zClamped f R g P a b θ ≤ B}
  set E_supp : Set (Fin m → SampleParam n) := {θ | ∀ i : Fin m, (θ i).2 ∈ Set.Icc (-R) R}
  set E_goal : Set (Fin m → SampleParam n) :=
    {θ | lInfNormOnBall R (fun x ↦ importanceSamplingNet a b g P θ x - f x) ≤ B ∧
      sSup ((fun x ↦ |importanceSamplingNet a b g P θ x - f x|) '' closedBallR n R) ≤ B}
  have hEz := integral_zClamped_le (m := m) hn hm hρ hrep hP
  have hsum_le : (∫ θ', zClamped f R g P a b θ' ∂μ_m) +
      4 * betaConst n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) / Real.sqrt (m : ℝ) ≤ B := by
    dsimp only [B]; rw [lemma2ErrorBound_def, kappa1Const_def]
    have hrew : 4 * betaConst n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) / Real.sqrt (m : ℝ) =
        (1 / Real.sqrt (m : ℝ)) * (4 * betaConst n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹))) := by
      ring
    linarith
  have hsub_tail : {θ : Fin m → SampleParam n | B < zClamped f R g P a b θ} ⊆
      {θ : Fin m → SampleParam n | (∫ θ', zClamped f R g P a b θ' ∂μ_m) +
        4 * betaConst n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) / Real.sqrt (m : ℝ) ≤
          zClamped f R g P a b θ} := fun _ hθ ↦ hsum_le.trans (le_of_lt hθ)
  have htail : μ_m.real {θ | B < zClamped f R g P a b θ} ≤ δ :=
    (measureReal_mono hsub_tail (measure_ne_top μ_m _)).trans
      (measureReal_zClamped_ge_integral_add_le hn hm hρ hrep hP hδ)
  have hmeas_gt : MeasurableSet {θ : Fin m → SampleParam n | B < zClamped f R g P a b θ} :=
    measurableSet_Ioi.preimage (measurable_zClamped hρ.le hrep hP)
  have hcompl : E_z = {θ : Fin m → SampleParam n | B < zClamped f R g P a b θ}ᶜ := by
    ext θ; simp [E_z, not_lt]
  have hprob_z : 1 - δ ≤ μ_m.real E_z := by
    rw [hcompl, probReal_compl_eq_one_sub hmeas_gt]; linarith
  have hsupp_compl_null : μ_m E_suppᶜ = 0 := ae_iff.mp (ae_forall_snd_mem_Icc_pi_sampleMeasure hP)
  have hsub : E_z ⊆ E_goal ∪ E_suppᶜ := fun θ hθ_z ↦ by
    by_cases hθ_supp : θ ∈ E_supp
    · exact Or.inl ⟨zClamped_eq_lInfNormOnBall_of_forall_mem hm hP.1 P hrep hθ_supp ▸ hθ_z,
        zClamped_eq_csSup_importanceSamplingNet_sub_of_forall_mem hm f R g P a b hθ_supp ▸ hθ_z⟩
    · exact Or.inr hθ_supp
  refine hprob_z.trans ((measureReal_mono hsub (measure_ne_top μ_m _)).trans ?_)
  refine (measureReal_union_le E_goal E_suppᶜ).trans_eq ?_
  simp only [Measure.real, hsupp_compl_null, ENNReal.toReal_zero, add_zero]; rfl
/-- Direct $L_\infty(\mathcal{B})$ projection of **Lemma 2**. -/
theorem lemma_importance_lInfNormOnBall_of_rep {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {f} {R ρ Pmin : ℝ} (hρ : 0 < ρ) {g P : SampleParam n → ℝ} {a b}
    (hrep : IsIntegralRepresentation f R ρ g a b)
    (hP : SatisfiesPositiveDensityAssumption R P Pmin) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin m ↦ sampleMeasure R P).real
      {θ | lInfNormOnBall R (fun x ↦ importanceSamplingNet a b g P θ x - f x) ≤
        (1 / Real.sqrt (m : ℝ)) * (1 + kappa1Const n R ρ Pmin * Real.sqrt (Real.log (δ⁻¹)) +
            kappa2Const n R ρ Pmin *
              Real.sqrt (Real.log (2 * (1 + 2 * R * lipConst n ρ Pmin * Real.sqrt (m : ℝ)))))} := by
  have : IsProbabilityMeasure (sampleMeasure R P) := hP.2.2.2.2
  refine (lemma_importance_of_rep hn hm hρ hrep hP hδ).trans ?_
  exact measureReal_mono (fun _ hθ ↦ hθ.1) (measure_ne_top _ _)

end Papers.arxiv_2410_05071

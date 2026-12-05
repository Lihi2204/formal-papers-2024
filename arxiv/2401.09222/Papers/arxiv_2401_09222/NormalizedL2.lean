module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunchen Tsai, Shingyu Leung, "Local
   Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems", arXiv:2401.09222,
   https://arxiv.org/abs/2401.09222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09222.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Normalized $L^2$ and $\overline{l^2}$ Trajectory Metrics

Formalizes Section 3.6.1 (`content.tex:274-282`) of Tsai and Leung, *Local Trajectory Variation
Exponent (LTVE) for Visualizing Dynamical Systems* (`arXiv:2401.09222`):

- Continuous normalized $L^2$-norm and distance (`normalizedL2Norm`, `normalizedL2Dist`),
  proving the Minkowski triangle inequality (`normalizedL2Dist_triangle`), identity of
  indiscernibles (`normalizedL2Dist_eq_zero_iff_eqOn`), and `IsTrajectoryMetric` on continuous
  trajectories over $[t_0, t_0 + T]$.
- Discrete normalized $\overline{l^2}$-norm and distance (`normalizedDiscreteL2Norm`,
  `normalizedDiscreteL2Dist`), proving the isometric scaling relation
  $\|\Psi_\Delta\|_{\overline{l^2}} = k^{-1/2}\|\Psi_\Delta\|_{l^2}$ via
  `discreteTrajectoryLinearEquiv` and `IsTrajectoryMetric` on $k$-discrete trajectories.

## Main declarations

- `normalizedL2Norm`, `normalizedL2Dist`, `normalizedL2Dist_triangle`,
  `normalizedL2Dist_eq_zero_iff_eqOn`, `isTrajectoryMetric_normalizedL2Dist`.
- `normalizedDiscreteL2Norm`, `normalizedDiscreteL2Dist`,
  `normalizedDiscreteL2Norm_eq_norm_linearEquiv`, `isTrajectoryMetric_normalizedDiscreteL2Dist`.

## Source correspondence

- `content.tex`:
  Section 3.6.1 (`content.tex:274-282`, Normalized $L^2$-norm).
-/

public section

open Set MeasureTheory

namespace Papers.arxiv_2401_09222

section NormalizedL2

/-- Normalized $L^2$-norm $\|\Psi\|_{\overline{L}^2} = \sqrt{\frac{1}{|T|} \int_{t_0}^{t_0+T}
\|\Psi(t)\|^2\,dt}$ (`content.tex:277-278`). -/
@[expose] noncomputable def normalizedL2Norm {E : Type*} [NormedAddCommGroup E]
    (t₀ T : ℝ) (Ψ : ℝ → E) : ℝ :=
  Real.sqrt ((1 / |T|) * ∫ t in t₀..(t₀ + T), ‖Ψ t‖ ^ 2)

theorem normalizedL2Norm_def {E : Type*} [NormedAddCommGroup E] (t₀ T : ℝ) (Ψ : ℝ → E) :
    normalizedL2Norm t₀ T Ψ = Real.sqrt ((1 / |T|) * ∫ t in t₀..(t₀ + T), ‖Ψ t‖ ^ 2) := rfl

/-- Normalized $L^2$ trajectory distance $d_{\overline{L}^2}(\Psi_1, \Psi_2) =
\|\Psi_1 - \Psi_2\|_{\overline{L}^2}$. -/
@[expose] noncomputable def normalizedL2Dist {E : Type*} [NormedAddCommGroup E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) : ℝ :=
  normalizedL2Norm t₀ T (fun t ↦ Ψ₁ t - Ψ₂ t)

theorem normalizedL2Dist_def {E : Type*} [NormedAddCommGroup E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) :
    normalizedL2Dist t₀ T Ψ₁ Ψ₂ =
      Real.sqrt ((1 / |T|) * ∫ t in t₀..(t₀ + T), ‖Ψ₁ t - Ψ₂ t‖ ^ 2) := rfl

theorem normalizedL2Norm_nonneg {E : Type*} [NormedAddCommGroup E]
    (t₀ T : ℝ) (Ψ : ℝ → E) : 0 ≤ normalizedL2Norm t₀ T Ψ := Real.sqrt_nonneg _

theorem normalizedL2Dist_nonneg {E : Type*} [NormedAddCommGroup E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) : 0 ≤ normalizedL2Dist t₀ T Ψ₁ Ψ₂ := Real.sqrt_nonneg _

@[simp, grind =]
theorem normalizedL2Norm_zero {E : Type*} [NormedAddCommGroup E] (t₀ T : ℝ) :
    normalizedL2Norm t₀ T (0 : ℝ → E) = 0 := by simp [normalizedL2Norm_def]

@[simp, grind =]
theorem normalizedL2Dist_self {E : Type*} [NormedAddCommGroup E]
    (t₀ T : ℝ) (Ψ : ℝ → E) : normalizedL2Dist t₀ T Ψ Ψ = 0 := by simp [normalizedL2Dist_def]

theorem normalizedL2Dist_symm {E : Type*} [NormedAddCommGroup E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) :
    normalizedL2Dist t₀ T Ψ₁ Ψ₂ = normalizedL2Dist t₀ T Ψ₂ Ψ₁ := by
  simp only [normalizedL2Dist_def]
  congr 2
  exact intervalIntegral.integral_congr fun t _ ↦ by rw [norm_sub_rev]

private theorem intervalIntegral_sq_cauchy_schwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, f t * g t) ^ 2 ≤ (∫ t in a..b, f t ^ 2) * (∫ t in a..b, g t ^ 2) := by
  set A := ∫ t in a..b, f t ^ 2
  set B := ∫ t in a..b, f t * g t
  set C := ∫ t in a..b, g t ^ 2
  have hf2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun t ↦ f t * g t) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hquad : ∀ r : ℝ, 0 ≤ A + 2 * r * B + r ^ 2 * C := by
    intro r
    have hnonneg : 0 ≤ ∫ t in a..b, (f t + r * g t) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
    have hexp : (fun t ↦ (f t + r * g t) ^ 2) =
        fun t ↦ f t ^ 2 + (2 * r * (f t * g t) + r ^ 2 * g t ^ 2) := by ext t; ring
    rw [hexp,
      intervalIntegral.integral_add hf2 ((hfg.const_mul (2 * r)).add (hg2.const_mul (r ^ 2))),
      intervalIntegral.integral_add (hfg.const_mul (2 * r)) (hg2.const_mul (r ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
    linarith
  have hC_nonneg : 0 ≤ C := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hC_nonneg with hC0 | hCpos
  · by_cases hB : B = 0
    · simp [hB, ← hC0]
    · have h1 := hquad (-(A + 1) / (2 * B))
      rw [← hC0] at h1
      have hcalc : A + 2 * (-(A + 1) / (2 * B)) * B + (-(A + 1) / (2 * B)) ^ 2 * 0 = -1 := by
        field_simp [hB]; ring
      linarith
  · have h1 := hquad (-B / C)
    have hcalc : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hCpos.ne']; ring
    have hprod : 0 ≤ (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C := mul_nonneg h1 hCpos.le
    linarith

private theorem intervalIntegral_minkowski_le {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hh : ContinuousOn h (Icc a b)) (hnn : ∀ t ∈ Icc a b, 0 ≤ f t)
    (hle : ∀ t ∈ Icc a b, f t ≤ g t + h t) :
    Real.sqrt (∫ t in a..b, f t ^ 2) ≤
      Real.sqrt (∫ t in a..b, g t ^ 2) + Real.sqrt (∫ t in a..b, h t ^ 2) := by
  set A := ∫ t in a..b, g t ^ 2
  set B := ∫ t in a..b, g t * h t
  set C := ∫ t in a..b, h t ^ 2
  have hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hgh : IntervalIntegrable (fun t ↦ g t * h t) volume a b :=
    (hg.mul hh).intervalIntegrable_of_Icc hab
  have hh2 : IntervalIntegrable (fun t ↦ h t ^ 2) volume a b :=
    (hh.pow 2).intervalIntegrable_of_Icc hab
  have hf2 : IntervalIntegrable (fun t ↦ f t ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hsum_int :
      IntervalIntegrable (fun t ↦ g t ^ 2 + (2 * (g t * h t) + h t ^ 2)) volume a b :=
    hg2.add ((hgh.const_mul 2).add hh2)
  have hmono : ∫ t in a..b, f t ^ 2 ≤
      ∫ t in a..b, (g t ^ 2 + (2 * (g t * h t) + h t ^ 2)) := by
    refine intervalIntegral.integral_mono_on hab hf2 hsum_int fun t ht ↦ ?_
    have h1 : f t ^ 2 ≤ (g t + h t) ^ 2 := pow_le_pow_left₀ (hnn t ht) (hle t ht) 2
    linarith [show (g t + h t) ^ 2 = g t ^ 2 + (2 * (g t * h t) + h t ^ 2) by ring]
  rw [intervalIntegral.integral_add hg2 ((hgh.const_mul 2).add hh2),
    intervalIntegral.integral_add (hgh.const_mul 2) hh2,
    intervalIntegral.integral_const_mul] at hmono
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg hab fun t _ ↦ sq_nonneg _
  have hB : B ≤ Real.sqrt A * Real.sqrt C := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le (intervalIntegral_sq_cauchy_schwarz hab hg hh)
  have hbound : ∫ t in a..b, f t ^ 2 ≤ (Real.sqrt A + Real.sqrt C) ^ 2 := by
    calc ∫ t in a..b, f t ^ 2
      _ ≤ A + (2 * B + C) := hmono
      _ ≤ A + (2 * (Real.sqrt A * Real.sqrt C) + C) := by linarith
      _ = Real.sqrt A ^ 2 + 2 * (Real.sqrt A * Real.sqrt C) + Real.sqrt C ^ 2 := by
          rw [Real.sq_sqrt hA, Real.sq_sqrt hC]; ring
      _ = (Real.sqrt A + Real.sqrt C) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hbound).trans_eq (Real.sqrt_sq (by positivity))

/-- Triangle inequality for `normalizedL2Dist` on continuous trajectories over $[t_0, t_0 + T]$
when $0 < T$. -/
theorem normalizedL2Dist_triangle {E : Type*} [NormedAddCommGroup E]
    {t₀ T : ℝ} (hT : 0 < T) {Ψ₁ Ψ₂ Ψ₃ : ℝ → E}
    (h₁ : ContinuousOn Ψ₁ (Icc t₀ (t₀ + T)))
    (h₂ : ContinuousOn Ψ₂ (Icc t₀ (t₀ + T)))
    (h₃ : ContinuousOn Ψ₃ (Icc t₀ (t₀ + T))) :
    normalizedL2Dist t₀ T Ψ₁ Ψ₃ ≤
      normalizedL2Dist t₀ T Ψ₁ Ψ₂ + normalizedL2Dist t₀ T Ψ₂ Ψ₃ := by
  have hc : 0 ≤ 1 / |T| := by positivity
  simp only [normalizedL2Dist_def, Real.sqrt_mul hc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact intervalIntegral_minkowski_le (by linarith)
    (h₁.sub h₃).norm (h₁.sub h₂).norm (h₂.sub h₃).norm
    (fun _ _ ↦ norm_nonneg _)
    (fun t _ ↦ norm_sub_le_norm_sub_add_norm_sub (Ψ₁ t) (Ψ₂ t) (Ψ₃ t))

/-- Two continuous trajectories on $[t_0, t_0 + T]$ ($0 < T$) have zero normalized $L^2$ distance
if and only if they agree pointwise on $[t_0, t_0 + T]$. -/
theorem normalizedL2Dist_eq_zero_iff_eqOn {E : Type*} [NormedAddCommGroup E]
    {t₀ T : ℝ} (hT : 0 < T) {Ψ₁ Ψ₂ : ℝ → E}
    (h₁ : ContinuousOn Ψ₁ (Icc t₀ (t₀ + T)))
    (h₂ : ContinuousOn Ψ₂ (Icc t₀ (t₀ + T))) :
    normalizedL2Dist t₀ T Ψ₁ Ψ₂ = 0 ↔ EqOn Ψ₁ Ψ₂ (Icc t₀ (t₀ + T)) := by
  have hab : t₀ ≤ t₀ + T := by linarith
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · have hc : 0 < 1 / |T| := by positivity
    have hint_nn : 0 ≤ ∫ t in t₀..(t₀ + T), ‖Ψ₁ t - Ψ₂ t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [normalizedL2Dist_def, Real.sqrt_eq_zero (mul_nonneg hc.le hint_nn),
      mul_eq_zero, or_iff_right hc.ne'] at h0
    have hcont : ContinuousOn (fun t ↦ ‖Ψ₁ t - Ψ₂ t‖ ^ 2) (Icc t₀ (t₀ + T)) :=
      (h₁.sub h₂).norm.pow 2
    have hae : (fun t ↦ ‖Ψ₁ t - Ψ₂ t‖ ^ 2) =ᵐ[volume.restrict (Ioc t₀ (t₀ + T))] 0 := by
      have hae0 := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hcont.intervalIntegrable_of_Icc hab)).mp h0
      rwa [Ioc_eq_empty (not_lt.mpr hab), union_empty] at hae0
    have hae_oo : (fun t ↦ ‖Ψ₁ t - Ψ₂ t‖ ^ 2) =ᵐ[volume.restrict (Ioo t₀ (t₀ + T))] 0 :=
      hae.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Ioc_self le_rfl))
    have heq_oo : EqOn (fun t ↦ ‖Ψ₁ t - Ψ₂ t‖ ^ 2) 0 (Ioo t₀ (t₀ + T)) :=
      Measure.eqOn_open_of_ae_eq hae_oo isOpen_Ioo (hcont.mono Ioo_subset_Icc_self)
        continuousOn_const
    have hclosed : IsClosed {t ∈ Icc t₀ (t₀ + T) | ‖Ψ₁ t - Ψ₂ t‖ ^ 2 = 0} :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hcl : Icc t₀ (t₀ + T) ⊆ {t ∈ Icc t₀ (t₀ + T) | ‖Ψ₁ t - Ψ₂ t‖ ^ 2 = 0} := by
      conv_lhs => rw [← closure_Ioo (by linarith)]
      exact hclosed.closure_subset_iff.mpr fun t ht ↦ ⟨Ioo_subset_Icc_self ht, heq_oo ht⟩
    intro t ht
    have hsq0 : ‖Ψ₁ t - Ψ₂ t‖ ^ 2 = 0 := (hcl ht).2
    rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq0
  · simp only [normalizedL2Dist_def]
    have hint0 : ∫ t in t₀..(t₀ + T), ‖Ψ₁ t - Ψ₂ t‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le hab]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [heq (Ioc_subset_Icc_self ht), sub_self, norm_zero, sq, mul_zero]
    rw [hint0, mul_zero, Real.sqrt_zero]

/-- The normalized $L^2$ distance is a trajectory metric on continuous trajectories restricted to
$[t_0, t_0 + T]$ when $0 < T$. -/
theorem isTrajectoryMetric_normalizedL2Dist {E : Type*} [NormedAddCommGroup E]
    {t₀ T : ℝ} (hT : 0 < T) :
    IsTrajectoryMetric
      (fun Ψ₁ Ψ₂ : {Ψ : Icc t₀ (t₀ + T) → E // Continuous Ψ} ↦
        normalizedL2Dist t₀ T
          (Function.extend Subtype.val Ψ₁.1 0)
          (Function.extend Subtype.val Ψ₂.1 0)) := by
  have hext_cont : ∀ Ψ : {Ψ : Icc t₀ (t₀ + T) → E // Continuous Ψ},
      ContinuousOn (Function.extend Subtype.val Ψ.1 0) (Icc t₀ (t₀ + T)) := by
    intro Ψ
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestr : (Icc t₀ (t₀ + T)).domRestrict (Function.extend Subtype.val Ψ.1 0) = Ψ.1 := by
      ext ⟨t, ht⟩; exact Subtype.val_injective.extend_apply Ψ.1 0 ⟨t, ht⟩
    rw [hrestr]
    exact Ψ.2
  refine
    { eq_zero_iff := fun Ψ₁ Ψ₂ ↦ ?_
      symm := fun Ψ₁ Ψ₂ ↦ normalizedL2Dist_symm t₀ T _ _
      triangle := fun Ψ₁ Ψ₂ Ψ₃ ↦
        normalizedL2Dist_triangle hT (hext_cont Ψ₁) (hext_cont Ψ₂) (hext_cont Ψ₃) }
  rw [normalizedL2Dist_eq_zero_iff_eqOn hT (hext_cont Ψ₁) (hext_cont Ψ₂)]
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ fun _ _ ↦ rfl⟩
  ext ⟨t, ht⟩
  have h1 := heq ht
  rwa [Subtype.val_injective.extend_apply Ψ₁.1 0 ⟨t, ht⟩,
    Subtype.val_injective.extend_apply Ψ₂.1 0 ⟨t, ht⟩] at h1

/-- Normalized discrete $\overline{l^2}$-norm $\|\Psi_\Delta\|_{\overline{l^2}} =
\sqrt{\frac{1}{k} \sum_{j=0}^{k-1} \|\Psi_\Delta(j)\|^2}$ (`content.tex:279-280`). -/
@[expose] noncomputable def normalizedDiscreteL2Norm {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (Ψ : Fin k → E) : ℝ :=
  Real.sqrt ((1 / (k : ℝ)) * ∑ j : Fin k, ‖Ψ j‖ ^ 2)

theorem normalizedDiscreteL2Norm_def {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (Ψ : Fin k → E) :
    normalizedDiscreteL2Norm Ψ = Real.sqrt ((1 / (k : ℝ)) * ∑ j : Fin k, ‖Ψ j‖ ^ 2) := rfl

/-- Normalized discrete $\overline{l^2}$ trajectory distance. -/
@[expose] noncomputable def normalizedDiscreteL2Dist {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) : ℝ :=
  normalizedDiscreteL2Norm (fun j ↦ Ψ₁ j - Ψ₂ j)

theorem normalizedDiscreteL2Dist_def {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) :
    normalizedDiscreteL2Dist Ψ₁ Ψ₂ =
      Real.sqrt ((1 / (k : ℝ)) * ∑ j : Fin k, ‖Ψ₁ j - Ψ₂ j‖ ^ 2) := rfl

theorem normalizedDiscreteL2Norm_nonneg {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (Ψ : Fin k → E) : 0 ≤ normalizedDiscreteL2Norm Ψ := Real.sqrt_nonneg _

theorem normalizedDiscreteL2Dist_nonneg {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) : 0 ≤ normalizedDiscreteL2Dist Ψ₁ Ψ₂ := Real.sqrt_nonneg _

@[simp, grind =]
theorem normalizedDiscreteL2Dist_self {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (Ψ : Fin k → E) : normalizedDiscreteL2Dist Ψ Ψ = 0 := by
  simp [normalizedDiscreteL2Dist_def]

theorem normalizedDiscreteL2Dist_symm {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (Ψ₁ Ψ₂ : Fin k → E) :
    normalizedDiscreteL2Dist Ψ₁ Ψ₂ = normalizedDiscreteL2Dist Ψ₂ Ψ₁ := by
  simp only [normalizedDiscreteL2Dist_def]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]

/-- Relation $\|\Psi_\Delta\|_{\overline{l^2}} = \frac{1}{\sqrt{k}}\|\Psi_\Delta\|_{l^2}$ via
`discreteTrajectoryLinearEquiv` (`content.tex:280-281`). -/
theorem normalizedDiscreteL2Norm_eq_norm_linearEquiv (k n : ℕ)
    (Ψ : Fin k → EuclideanSpace ℝ (Fin n)) :
    normalizedDiscreteL2Norm Ψ = (1 / Real.sqrt k) * ‖discreteTrajectoryLinearEquiv k n Ψ‖ := by
  have hnorm_sq : ‖discreteTrajectoryLinearEquiv k n Ψ‖ ^ 2 = ∑ j : Fin k, ‖Ψ j‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [normalizedDiscreteL2Norm_def, ← hnorm_sq]
  have hsq : (1 / (k : ℝ)) * ‖discreteTrajectoryLinearEquiv k n Ψ‖ ^ 2 =
      ((1 / Real.sqrt k) * ‖discreteTrajectoryLinearEquiv k n Ψ‖) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- The normalized discrete $\overline{l^2}$ distance is a trajectory metric on $k$-discrete
trajectories when $1 \le k$. -/
theorem isTrajectoryMetric_normalizedDiscreteL2Dist {E : Type*} [NormedAddCommGroup E]
    {k : ℕ} (hk : 1 ≤ k) :
    IsTrajectoryMetric (normalizedDiscreteL2Dist (E := E) (k := k)) where
  eq_zero_iff Ψ₁ Ψ₂ := by
    refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ normalizedDiscreteL2Dist_self Ψ₁⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hc : 0 < 1 / (k : ℝ) := by positivity
    have hsum_nn : 0 ≤ ∑ j : Fin k, ‖Ψ₁ j - Ψ₂ j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [normalizedDiscreteL2Dist_def, Real.sqrt_eq_zero (mul_nonneg hc.le hsum_nn),
      mul_eq_zero, or_iff_right hc.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h0
    ext j
    have hj := h0 j (Finset.mem_univ j)
    rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hj
  symm := normalizedDiscreteL2Dist_symm
  triangle Ψ₁ Ψ₂ Ψ₃ := by
    have hc : 0 ≤ 1 / (k : ℝ) := by positivity
    simp only [normalizedDiscreteL2Dist_def, Real.sqrt_mul hc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    set A := ∑ j : Fin k, ‖Ψ₁ j - Ψ₂ j‖ ^ 2
    set B := ∑ j : Fin k, ‖Ψ₁ j - Ψ₂ j‖ * ‖Ψ₂ j - Ψ₃ j‖
    set C := ∑ j : Fin k, ‖Ψ₂ j - Ψ₃ j‖ ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hB : B ≤ Real.sqrt A * Real.sqrt C := by
      rw [← Real.sqrt_mul hA]
      exact Real.le_sqrt_of_sq_le
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖Ψ₁ j - Ψ₂ j‖) _)
    have hmono : ∑ j : Fin k, ‖Ψ₁ j - Ψ₃ j‖ ^ 2 ≤ (Real.sqrt A + Real.sqrt C) ^ 2 := by
      calc ∑ j : Fin k, ‖Ψ₁ j - Ψ₃ j‖ ^ 2
        _ ≤ ∑ j : Fin k, (‖Ψ₁ j - Ψ₂ j‖ + ‖Ψ₂ j - Ψ₃ j‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
              (norm_sub_le_norm_sub_add_norm_sub (Ψ₁ j) (Ψ₂ j) (Ψ₃ j)) 2
        _ = A + 2 * B + C := by
            simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, A, B, C]
        _ ≤ A + 2 * (Real.sqrt A * Real.sqrt C) + C := by linarith
        _ = (Real.sqrt A + Real.sqrt C) ^ 2 := by
            rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hC]; ring
    exact (Real.sqrt_le_sqrt hmono).trans_eq (Real.sqrt_sq (by positivity))

end NormalizedL2

end Papers.arxiv_2401_09222

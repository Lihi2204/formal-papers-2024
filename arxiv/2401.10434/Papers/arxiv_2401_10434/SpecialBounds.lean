module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10434.Kernel

import PaperLib.Analysis.SpecialFunctions.Polygamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum

/-!
# Special Bounds on $P_{\alpha,1}(x)$ and $g(\alpha)$

This module formalizes the monotonicity and comparison estimates for the radial kernel factor
$P_{\alpha,1}(x) = \int_0^1 (1 - t x)^\alpha\,dt$ and the Gamma ratio
$g(\alpha) = \Gamma(\alpha + 1) / \Gamma(\alpha / 2 + 1)^2$ from Section 2 of Boyong Long,
*"Some coefficient estimates on complex valued kernel $\alpha$-harmonic mappings"*
(`arXiv:2401.10434`):

- Boundary and $\alpha = 0$ values: $P_{\alpha,1}(1) = (\alpha + 1)^{-1}$ for $\alpha > -1$ and
  $P_{0,1}(x) = 1$.
- **Lemma 2.1 (repaired)**: monotonicity of $P_{\alpha,1}$ on $[0, 1]$, bounds
  $(\alpha + 1)^{-1} \le P_{\alpha,1}(x) \le 1$ for $\alpha \ge 0$ (strict on $(0, 1)$ when
  $\alpha > 0$) and $1 \le P_{\alpha,1}(x) < (\alpha + 1)^{-1}$ for $\alpha \in (-1, 0)$ (with
  $1 < P_{\alpha,1}(x)$ on $(0, 1)$), together with the counterexample witness
  `lemma2_1_zero_alpha_disproof` showing strict inequality fails at $\alpha = 0$.
- **Lemma 2.2 (repaired)**: `gAlpha` is strictly decreasing on $(-1, 0]$ and strictly increasing
  on $[0, \infty)$, so $1 < g(\alpha)$ for $\alpha \in (-1, 0)$ and $1 \le g(\alpha)$ for all
  $\alpha > -1$, together with the counterexample witness `lemma2_2_neg_half_disproof` disproving
  the paper's reversed inequality $g(\alpha) < 1$ on $(-1, 0)$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology

namespace Papers.arxiv_2401_10434

/-! ### Exact Evaluations and Monotonicity of $P_{\alpha,1}(x)$ -/

/-- Boundary value $P_{\alpha,1}(1) = (\alpha + 1)^{-1}$ for $\alpha > -1$. -/
theorem kernelP_one_eq_inv {α : ℝ} (hα : -1 < α) :
    kernelP α 1 1 = (α + 1)⁻¹ := by
  rw [kernelP_one_eq_beta hα le_rfl]
  simp only [Nat.cast_one, Real.Gamma_one, mul_one]
  have hα1 : α + 1 ≠ 0 := by linarith
  have hΓ : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show (1 : ℝ) + α + 1 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1]
  field_simp [hα1, hΓ]

/-- At $\alpha = 0$, $P_{0,1}(x) = 1$ for all $x \in \mathbb{R}$. -/
theorem kernelP_one_zero (x : ℝ) : kernelP 0 1 x = 1 := by
  rw [kernelP_apply]
  simp

private lemma kernelP_one_eq_integral (α x : ℝ) :
    kernelP α 1 x = ∫ t in (0 : ℝ)..1, (1 - t * x) ^ α := by
  rw [kernelP_apply]
  simp

private lemma intervalIntegrable_kernelP_one {α x : ℝ} (hα : -1 < α)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t * x) ^ α) volume 0 1 := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have h_rpow : IntervalIntegrable (fun u : ℝ ↦ u ^ α) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hα
    have h_sub := (h_rpow.comp_sub_left 1).symm
    simpa [sub_self] using h_sub
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.rpow_const ?_ fun t ht ↦ ?_
    · exact continuousOn_const.sub (continuousOn_id.mul continuousOn_const)
    · have htx : t * x ≤ x := mul_le_of_le_one_left hx.1 ht.2
      exact Or.inl (by linarith)

/-- For $\alpha > 0$, $x \mapsto P_{\alpha,1}(x)$ is strictly decreasing on $[0, 1]$. -/
theorem kernelP_one_strictAntiOn_Icc_of_pos {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (kernelP α 1) (Set.Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hα_gt : -1 < α := by linarith
  have hi₁ := intervalIntegrable_kernelP_one hα_gt hx₁
  have hi₂ := intervalIntegrable_kernelP_one hα_gt hx₂
  rw [kernelP_one_eq_integral, kernelP_one_eq_integral, ← sub_pos,
    ← intervalIntegral.integral_sub hi₁ hi₂]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi₁.sub hi₂) ?_ zero_lt_one
  intro t ht
  have htx₂ : t * x₂ ≤ t := mul_le_of_le_one_right ht.1.le hx₂.2
  have htx_lt : t * x₁ < t * x₂ := mul_lt_mul_of_pos_left hlt ht.1
  have hrpow : (1 - t * x₂) ^ α < (1 - t * x₁) ^ α :=
    Real.rpow_lt_rpow (by linarith [ht.2]) (by linarith) hα
  linarith

/-- For $\alpha > 0$, $x \mapsto P_{\alpha,1}(x)$ is strictly decreasing on $[0, 1)$. -/
theorem kernelP_one_strictAntiOn_of_pos {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (kernelP α 1) (Set.Ico 0 1) :=
  (kernelP_one_strictAntiOn_Icc_of_pos hα).mono Set.Ico_subset_Icc_self

/-- For $\alpha \in (-1, 0)$, $x \mapsto P_{\alpha,1}(x)$ is strictly increasing on $[0, 1]$. -/
theorem kernelP_one_strictMonoOn_Icc_of_neg {α : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 0) :
    StrictMonoOn (kernelP α 1) (Set.Icc 0 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hi₁ := intervalIntegrable_kernelP_one hα.1 hx₁
  have hi₂ := intervalIntegrable_kernelP_one hα.1 hx₂
  rw [kernelP_one_eq_integral, kernelP_one_eq_integral, ← sub_pos,
    ← intervalIntegral.integral_sub hi₂ hi₁]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi₂.sub hi₁) ?_ zero_lt_one
  intro t ht
  have htx₂ : t * x₂ ≤ t := mul_le_of_le_one_right ht.1.le hx₂.2
  have htx_lt : t * x₁ < t * x₂ := mul_lt_mul_of_pos_left hlt ht.1
  have hrpow : (1 - t * x₁) ^ α < (1 - t * x₂) ^ α :=
    Real.rpow_lt_rpow_of_neg (by linarith [ht.2]) (by linarith) hα.2
  linarith

/-- For $\alpha \in (-1, 0)$, $x \mapsto P_{\alpha,1}(x)$ is strictly increasing on $[0, 1)$. -/
theorem kernelP_one_strictMonoOn_of_neg {α : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 0) :
    StrictMonoOn (kernelP α 1) (Set.Ico 0 1) :=
  (kernelP_one_strictMonoOn_Icc_of_neg hα).mono Set.Ico_subset_Icc_self

/-! ### Lemma 2.1 (Repaired) and Erratum Disproof Witness -/

/-- Repaired Lemma 2.1(1) for $\alpha > 0$ on $x \in [0, 1)$:
$(\alpha + 1)^{-1} < P_{\alpha,1}(x) \le 1$. -/
theorem lemma2_1_pos {α x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Ico 0 1) :
    (α + 1)⁻¹ < kernelP α 1 x ∧ kernelP α 1 x ≤ 1 := by
  have hanti := kernelP_one_strictAntiOn_Icc_of_pos hα
  have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hx
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlow : (α + 1)⁻¹ < kernelP α 1 x := by
    rw [← kernelP_one_eq_inv (by linarith)]
    exact hanti hx_icc h1_icc hx.2
  have hhigh : kernelP α 1 x ≤ 1 := by
    have h0 : kernelP α 1 0 = 1 := by rw [kernelP_zero α le_rfl]; norm_num
    rw [← h0]
    exact hanti.antitoneOn h0_icc hx_icc hx.1
  exact ⟨hlow, hhigh⟩

/-- Strict upper and lower bounds in Lemma 2.1(1) when $\alpha > 0$ and $x \in (0, 1)$:
$(\alpha + 1)^{-1} < P_{\alpha,1}(x) < 1$. -/
theorem lemma2_1_pos_Ioo {α x : ℝ} (hα : 0 < α) (hx : x ∈ Set.Ioo 0 1) :
    (α + 1)⁻¹ < kernelP α 1 x ∧ kernelP α 1 x < 1 := by
  have hanti := kernelP_one_strictAntiOn_Icc_of_pos hα
  have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlow := (lemma2_1_pos hα (Set.Ioo_subset_Ico_self hx)).1
  have hhigh : kernelP α 1 x < 1 := by
    have h0 : kernelP α 1 0 = 1 := by rw [kernelP_zero α le_rfl]; norm_num
    rw [← h0]
    exact hanti h0_icc hx_icc hx.1
  exact ⟨hlow, hhigh⟩

/-- Repaired Lemma 2.1(1) for $\alpha \ge 0$ and $x \in [0, 1)$:
$(\alpha + 1)^{-1} \le P_{\alpha,1}(x) \le 1$. -/
theorem lemma2_1_nonneg {α x : ℝ} (hα : 0 ≤ α) (hx : x ∈ Set.Ico 0 1) :
    (α + 1)⁻¹ ≤ kernelP α 1 x ∧ kernelP α 1 x ≤ 1 := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · rw [kernelP_one_zero]
    norm_num
  · have h := lemma2_1_pos hpos hx
    exact ⟨h.1.le, h.2⟩

/-- Counterexample witness disproving the paper's strict inequality
$P_{\alpha,1}(x) > (1 + \alpha)^{-1}$ in Lemma 2.1(1) at $\alpha = 0$. -/
theorem lemma2_1_zero_alpha_disproof :
    ¬ ((1 : ℝ) ≥ kernelP 0 1 0 ∧ kernelP 0 1 0 > (1 + 0)⁻¹) := by
  rw [kernelP_one_zero]
  norm_num

/-- Lemma 2.1(2) for $\alpha \in (-1, 0)$ and $x \in [0, 1)$:
$1 \le P_{\alpha,1}(x) < (\alpha + 1)^{-1}$. -/
theorem lemma2_1_neg {α x : ℝ} (hα : α ∈ Set.Ioo (-1) 0) (hx : x ∈ Set.Ico 0 1) :
    1 ≤ kernelP α 1 x ∧ kernelP α 1 x < (α + 1)⁻¹ := by
  have hmono := kernelP_one_strictMonoOn_Icc_of_neg hα
  have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hx
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlow : 1 ≤ kernelP α 1 x := by
    have h0 : kernelP α 1 0 = 1 := by rw [kernelP_zero α le_rfl]; norm_num
    rw [← h0]
    exact hmono.monotoneOn h0_icc hx_icc hx.1
  have hhigh : kernelP α 1 x < (α + 1)⁻¹ := by
    rw [← kernelP_one_eq_inv hα.1]
    exact hmono hx_icc h1_icc hx.2
  exact ⟨hlow, hhigh⟩

/-- Strict lower and upper bounds in Lemma 2.1(2) when $\alpha \in (-1, 0)$ and $x \in (0, 1)$:
$1 < P_{\alpha,1}(x) < (\alpha + 1)^{-1}$. -/
theorem lemma2_1_neg_Ioo {α x : ℝ} (hα : α ∈ Set.Ioo (-1) 0) (hx : x ∈ Set.Ioo 0 1) :
    1 < kernelP α 1 x ∧ kernelP α 1 x < (α + 1)⁻¹ := by
  have hmono := kernelP_one_strictMonoOn_Icc_of_neg hα
  have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have h0_icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlow : 1 < kernelP α 1 x := by
    have h0 : kernelP α 1 0 = 1 := by rw [kernelP_zero α le_rfl]; norm_num
    rw [← h0]
    exact hmono h0_icc hx_icc hx.1
  exact ⟨hlow, (lemma2_1_neg hα (Set.Ioo_subset_Ico_self hx)).2⟩

/-! ### The Function $g(\alpha)$, Lemma 2.2 (Repaired), and Erratum Disproof Witness -/

/-- The Gamma ratio $g(\alpha) = \frac{\Gamma(\alpha + 1)}{(\Gamma(\alpha / 2 + 1))^2}$. -/
def gAlpha (α : ℝ) : ℝ :=
  Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2

/-- Pointwise evaluation of `gAlpha`. -/
@[simp, grind =]
lemma gAlpha_apply (α : ℝ) :
    gAlpha α = Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2 := by rfl

/-- Function-level unfolding of `gAlpha`. -/
lemma gAlpha_def :
    gAlpha = fun α ↦ Real.Gamma (α + 1) / (Real.Gamma (α / 2 + 1)) ^ 2 := by rfl

/-- Value of $g$ at $\alpha = 0$: $g(0) = 1$. -/
theorem gAlpha_zero : gAlpha 0 = 1 := by
  simp [gAlpha_apply]

/-- Positivity of $g(\alpha)$ for all $\alpha > -1$. -/
theorem gAlpha_pos {α : ℝ} (hα : -1 < α) : 0 < gAlpha α := by
  rw [gAlpha_apply]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)

private lemma hasDerivAt_log_gAlpha {α : ℝ} (hα : -1 < α) :
    HasDerivAt (fun x ↦ Real.log (gAlpha x))
      (Real.digamma (α + 1) - Real.digamma (α / 2 + 1)) α := by
  let f : ℝ → ℝ := fun x ↦ Real.log (Real.Gamma (x + 1)) - 2 * Real.log (Real.Gamma (x / 2 + 1))
  have h_eq : (fun x ↦ Real.log (gAlpha x)) =ᶠ[𝓝 α] f := by
    filter_upwards [isOpen_Ioi.mem_nhds hα] with x hx
    have hx_pos : -1 < x := hx
    have hΓ₁ : Real.Gamma (x + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hΓ₂ : Real.Gamma (x / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    dsimp [f]
    rw [gAlpha_apply, Real.log_div hΓ₁ (pow_ne_zero 2 hΓ₂), Real.log_pow]
    norm_num
  have h1 : HasDerivAt (fun x ↦ Real.log (Real.Gamma (x + 1))) (Real.digamma (α + 1) * 1) α := by
    have hΓ := Real.hasDerivAt_log_Gamma (x := α + 1) fun m ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hΓ.comp α ((hasDerivAt_id α).add_const 1)
  have h2 : HasDerivAt (fun x ↦ Real.log (Real.Gamma (x / 2 + 1)))
      (Real.digamma (α / 2 + 1) * (1 / 2)) α := by
    have hΓ := Real.hasDerivAt_log_Gamma (x := α / 2 + 1) fun m ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact hΓ.comp α (((hasDerivAt_id α).div_const 2).add_const 1)
  have hf : HasDerivAt f (Real.digamma (α + 1) - Real.digamma (α / 2 + 1)) α := by
    have hsub := h1.sub (h2.const_mul 2)
    have hval : Real.digamma (α + 1) * 1 - 2 * (Real.digamma (α / 2 + 1) * (1 / 2)) =
        Real.digamma (α + 1) - Real.digamma (α / 2 + 1) := by ring
    rwa [hval] at hsub
  exact hf.congr_of_eventuallyEq h_eq

/-- $g(\alpha)$ is strictly decreasing on $(-1, 0]$. -/
theorem strictAntiOn_gAlpha_Ioc : StrictAntiOn gAlpha (Set.Ioc (-1 : ℝ) 0) := by
  have hlog_anti : StrictAntiOn (fun α ↦ Real.log (gAlpha α)) (Set.Ioc (-1 : ℝ) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc (-1 : ℝ) 0) ?_ ?_
    · exact fun α hα ↦ (hasDerivAt_log_gAlpha hα.1).continuousAt.continuousWithinAt
    · rw [interior_Ioc]
      intro α hα
      rw [(hasDerivAt_log_gAlpha hα.1).deriv, sub_neg]
      refine Real.strictMonoOn_digamma_Ioi ?_ ?_ ?_
      · exact Set.mem_Ioi.mpr (by linarith [hα.1])
      · exact Set.mem_Ioi.mpr (by linarith [hα.1])
      · linarith [hα.2]
  intro α hα β hβ hlt
  exact (Real.log_lt_log_iff (gAlpha_pos hβ.1) (gAlpha_pos hα.1)).mp (hlog_anti hα hβ hlt)

/-- Repaired Lemma 2.2: for $\alpha \in (-1, 0)$, $1 < g(\alpha)$. -/
theorem lemma2_2_repaired {α : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 0) : 1 < gAlpha α := by
  rw [← gAlpha_zero]
  exact strictAntiOn_gAlpha_Ioc (Set.Ioo_subset_Ioc_self hα) ⟨by norm_num, le_rfl⟩ hα.2

/-- $g(\alpha)$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_gAlpha_Ici : StrictMonoOn gAlpha (Set.Ici 0) := by
  have hlog_mono : StrictMonoOn (fun α ↦ Real.log (gAlpha α)) (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) ?_ ?_
    · exact fun α hα ↦
        (hasDerivAt_log_gAlpha (by linarith [Set.mem_Ici.mp hα])).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro α hα
      have hα_pos : 0 < α := hα
      rw [(hasDerivAt_log_gAlpha (by linarith)).deriv, sub_pos]
      refine Real.strictMonoOn_digamma_Ioi ?_ ?_ ?_
      · exact Set.mem_Ioi.mpr (by linarith)
      · exact Set.mem_Ioi.mpr (by linarith)
      · linarith
  intro α hα β hβ hlt
  exact (Real.log_lt_log_iff (gAlpha_pos (by linarith [Set.mem_Ici.mp hα]))
    (gAlpha_pos (by linarith [Set.mem_Ici.mp hβ]))).mp (hlog_mono hα hβ hlt)

/-- For all $\alpha > -1$, $1 \le g(\alpha)$. -/
theorem one_le_gAlpha {α : ℝ} (hα : -1 < α) : 1 ≤ gAlpha α := by
  rcases lt_or_ge α 0 with hneg | hnonneg
  · exact (lemma2_2_repaired ⟨hα, hneg⟩).le
  · rw [← gAlpha_zero]
    exact strictMonoOn_gAlpha_Ici.monotoneOn le_rfl hnonneg hnonneg

/-- Counterexample witness disproving the paper's reversed inequality $g(\alpha) < 1$
in Lemma 2.2 at $\alpha = -1/2$. -/
theorem lemma2_2_neg_half_disproof : ¬ (gAlpha (-1 / 2) < 1) := by
  exact not_lt_of_gt (lemma2_2_repaired (by norm_num))

/-- Quantified refutation of the literal statement of Lemma 2.1(1) (`\label{lem2.1}`, `L234`),
which claims strict inequality `kernelP α 1 x > (1 + α)⁻¹` for all `α ≥ 0` and `x ∈ [0, 1)`. -/
theorem not_lemma2_1_unrepaired :
    ¬ ∀ α : ℝ, 0 ≤ α → ∀ x ∈ Set.Ico (0 : ℝ) 1,
      1 ≥ kernelP α 1 x ∧ kernelP α 1 x > (1 + α)⁻¹ := fun h ↦
  lemma2_1_zero_alpha_disproof (h 0 le_rfl 0 ⟨le_rfl, zero_lt_one⟩)

/-- Quantified refutation of the literal statement of Lemma 2.2 (`\label{lem2.2}`, `L245-247`),
which claims `gAlpha α < 1` for all `α ∈ (-1, 0)`. -/
theorem not_lemma2_2_unrepaired :
    ¬ ∀ α ∈ Set.Ioo (-1 : ℝ) 0, gAlpha α < 1 := fun h ↦
  lemma2_2_neg_half_disproof (h (-1 / 2) ⟨by norm_num, by norm_num⟩)

end Papers.arxiv_2401_10434

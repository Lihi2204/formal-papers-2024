module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prachi Prajna Dash, Jugal Kishore Prajapat,
   "Certain subclass of harmonic functions associated with univalent functions",
   arXiv:2406.13311, https://arxiv.org/abs/2406.13311. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13311.AnalyticClass

import PaperLib.Analysis.Prestarlike.DiscMultiplier
import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import TauCeti.Analysis.Complex.Herglotz

/-!
# Radius, Differential-Criterion, and Convolution Corollaries for $\Omega_{\mathcal{H}}^0(\lambda)$

This module formalizes Subsection 2.1 Corollaries 2.1–2.6 (`\label{c1}`–`\label{c6}`,
`main.tex:156-183`) and Remark 2.1 (`main.tex:185-186`) of Dash and Prajapat
(`arXiv:2406.13311v1`), including explicit counterexamples showing that Corollary 2.2's
convexity radius $1 / (4 \lambda)$ requires $\lambda \ge 1 / 2$, and the full proof of
Remark 2.1 for arbitrary analytic convex functions $F \in \mathcal{A}$ via the
Marx–Strohhäcker theorem and Herglotz integral representation.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_13311

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Interval NNReal

/-! ### Subsection 2.1: Corollaries 2.1–2.6 (`\label{c1}`–`\label{c6}`) and Remark 2.1
(`main.tex:156-186`) -/

/-- **Corollary 2.1 (`\label{c1}`, stable harmonic univalence and starlikeness,
`main.tex:156-158`):**
Every $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ is stable harmonic univalent and
stable harmonic starlike on `Metric.ball (0 : ℂ) r` for $0 < r \le \min(1, 1 / (2 \lambda))$, and
in particular $f$ is univalent and starlike on `Metric.ball (0 : ℂ) r`. -/
theorem isStableHarmonicStarlikeOn_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hr_rad : r ≤ 1 / (2 * lam)) :
    let h := harmonicAnalyticPart f; let g := harmonicCoanalyticPart f
    IsStableHarmonicUnivalentOn h g (ball (0 : ℂ) r) ∧
      IsStableHarmonicStarlikeOn h g (ball (0 : ℂ) r) ∧
      InjOn f (ball (0 : ℂ) r) ∧ StarConvex ℝ 0 (f '' ball (0 : ℂ) r) := by
  intro h g
  have hharm := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.harmonicOnNhd
  have hf0 := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.map_zero
  have hh_diff := differentiableOn_harmonicAnalyticPart hharm
  have hg_diff := differentiableOn_harmonicCoanalyticPart hharm
  have hh0 : h 0 = 0 := by dsimp [h]; rw [harmonicAnalyticPart_zero, hf0]
  have hslice := (inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic hharm hf0).mp hf
  have hana_star : IsStableAnalyticStarlikeOn h g (ball (0 : ℂ) r) :=
    isStableAnalyticStarlikeOn_iff.mpr fun ζ hζ ↦
      ⟨injOn_ball_of_inOmegaAnalytic (hslice ζ hζ) hr1 hr_rad,
        starConvex_zero_image_ball_of_inOmegaAnalytic (hslice ζ hζ) hr0 hr1 hr_rad⟩
  have hharm_star : IsStableHarmonicStarlikeOn h g (ball (0 : ℂ) r) :=
    (isStableHarmonicStarlikeOn_iff_isStableAnalyticStarlikeOn isOpen_ball (mem_ball_self hr0)
      (hh_diff.continuousOn.mono (ball_subset_ball hr1))
      (hg_diff.continuousOn.mono (ball_subset_ball hr1)) hh0
      (harmonicCoanalyticPart_zero f)).mpr hana_star
  have hharm_univ : IsStableHarmonicUnivalentOn h g (ball (0 : ℂ) r) :=
    isStableHarmonicUnivalentOn_iff.mpr fun ζ hζ ↦
      ((isStableHarmonicStarlikeOn_iff.mp hharm_star) ζ hζ).1
  have hfeq : EqOn (harmonicSlice h g 1) f (ball (0 : ℂ) r) := fun z hz ↦ by
    rw [harmonicSlice_apply, one_mul]
    exact harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm (ball_subset_ball hr1 hz)
  have h1_star := (isStableHarmonicStarlikeOn_iff.mp hharm_star) 1 norm_one
  refine ⟨hharm_univ, hharm_star, h1_star.1.congr hfeq, ?_⟩
  rw [← image_congr hfeq]; exact h1_star.2

/-- Specialization of **Corollary 2.1 (`\label{c1}`, `main.tex:156-158`)** to radius
$1 / (2 \lambda)$ when $\lambda \ge 1 / 2$. -/
theorem isStableHarmonicStarlikeOn_inv_two_mul_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) (hlam : 1 / 2 ≤ lam) :
    let h := harmonicAnalyticPart f; let g := harmonicCoanalyticPart f
    IsStableHarmonicUnivalentOn h g (ball (0 : ℂ) (1 / (2 * lam))) ∧
      IsStableHarmonicStarlikeOn h g (ball (0 : ℂ) (1 / (2 * lam))) ∧
      InjOn f (ball (0 : ℂ) (1 / (2 * lam))) ∧
      StarConvex ℝ 0 (f '' ball (0 : ℂ) (1 / (2 * lam))) :=
  isStableHarmonicStarlikeOn_of_inOmegaHarmonicZero hf
    (by have := (inOmegaHarmonicZero_iff.mp hf).1; positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity)) le_rfl

/-- **Corollary 2.2 (`\label{c2}`, stable harmonic convexity, `main.tex:159-161`):**
Every $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ is stable harmonic convex on
`Metric.ball (0 : ℂ) r` for $0 < r \le \min(1 / 2, 1 / (4 \lambda))$, and in particular $f$ is
univalent and convex on `Metric.ball (0 : ℂ) r`. -/
theorem isStableHarmonicConvexOn_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) {r : ℝ} (hr0 : 0 < r) (hr_half : r ≤ 1 / 2)
    (hr_rad : r ≤ 1 / (4 * lam)) :
    let h := harmonicAnalyticPart f; let g := harmonicCoanalyticPart f
    IsStableHarmonicConvexOn h g (ball (0 : ℂ) r) ∧
      InjOn f (ball (0 : ℂ) r) ∧ Convex ℝ (f '' ball (0 : ℂ) r) := by
  intro h g
  have hharm := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.harmonicOnNhd
  have hf0 := (inOmegaHarmonicZero_iff.mp hf).2.1.isNormalizedHarmonic.map_zero
  have hh_diff := differentiableOn_harmonicAnalyticPart hharm
  have hg_diff := differentiableOn_harmonicCoanalyticPart hharm
  have hlam := (inOmegaHarmonicZero_iff.mp hf).1; have hr1 : r ≤ 1 := hr_half.trans (by norm_num)
  have hr_2lam : r ≤ 1 / (2 * lam) :=
    hr_rad.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hslice := (inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic hharm hf0).mp hf
  have hana_conv : IsStableAnalyticConvexOn h g (ball (0 : ℂ) r) :=
    isStableAnalyticConvexOn_iff.mpr fun ζ hζ ↦
      ⟨injOn_ball_of_inOmegaAnalytic (hslice ζ hζ) hr1 hr_2lam,
        convex_image_ball_of_inOmegaAnalytic (hslice ζ hζ) hr0 hr_half hr_rad⟩
  have hharm_conv : IsStableHarmonicConvexOn h g (ball (0 : ℂ) r) :=
    (isStableHarmonicConvexOn_iff_isStableAnalyticConvexOn isOpen_ball
      (hh_diff.continuousOn.mono (ball_subset_ball hr1))
      (hg_diff.continuousOn.mono (ball_subset_ball hr1))).mpr hana_conv
  have hfeq : EqOn (harmonicSlice h g 1) f (ball (0 : ℂ) r) := fun z hz ↦ by
    rw [harmonicSlice_apply, one_mul]
    exact harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm (ball_subset_ball hr1 hz)
  have h1_conv := (isStableHarmonicConvexOn_iff.mp hharm_conv) 1 norm_one
  refine ⟨hharm_conv, h1_conv.1.congr hfeq, ?_⟩
  rw [← image_congr hfeq]; exact h1_conv.2

/-- Specialization of **Corollary 2.2 (`\label{c2}`, `main.tex:159-161`)** to radius
$1 / (4 \lambda)$ when $\lambda \ge 1 / 2$. -/
theorem isStableHarmonicConvexOn_inv_four_mul_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) (hlam : 1 / 2 ≤ lam) :
    let h := harmonicAnalyticPart f; let g := harmonicCoanalyticPart f
    IsStableHarmonicConvexOn h g (ball (0 : ℂ) (1 / (4 * lam))) ∧
      InjOn f (ball (0 : ℂ) (1 / (4 * lam))) ∧
      Convex ℝ (f '' ball (0 : ℂ) (1 / (4 * lam))) :=
  isStableHarmonicConvexOn_of_inOmegaHarmonicZero hf
    (by have := (inOmegaHarmonicZero_iff.mp hf).1; positivity)
    (by
      rw [div_le_div_iff₀ (by have := (inOmegaHarmonicZero_iff.mp hf).1; positivity) (by norm_num)]
      linarith) le_rfl

/-- **Erratum counterexample for Corollary 2.2 (`\label{c2}`, convexity radius at
$\lambda = 1/4$):**
At $\lambda = 1/4$, the harmonic function $f(z) = z + \frac{1}{8} z^3 + \overline{0}$ belongs to
$\Omega_{\mathcal{H}}^0(1/4)$, yet is neither convex nor stable harmonic convex on
$|z| < 1 / (4 \lambda) = 1$. -/
theorem not_isStableHarmonicConvexOn_cubicNonConvexWitness_quarter :
    let f : ℂ → ℂ := fun z ↦ cubicNonConvexWitness (1 / 4) z + conj (0 : ℂ)
    InOmegaHarmonicZero (1 / 4) f ∧
      ¬ Convex ℝ (f '' ball (0 : ℂ) (1 / (4 * (1 / 4 : ℝ)))) ∧
      ¬ IsStableHarmonicConvexOn (cubicNonConvexWitness (1 / 4)) (fun _ ↦ 0)
          (ball (0 : ℂ) (1 / (4 * (1 / 4 : ℝ)))) := by
  intro f
  obtain ⟨hmem, hnot⟩ := not_convex_image_ball_cubicNonConvexWitness_quarter
  have hf_eq : f = cubicNonConvexWitness (1 / 4) := by ext z; simp [f]
  have hf_mem : InOmegaHarmonicZero (1 / 4) f := by
    rw [inOmegaHarmonicZero_add_conj_iff hmem.isNormalizedAnalytic.differentiableOn
      (differentiableOn_const 0) rfl]
    refine ⟨by norm_num, hmem.isNormalizedAnalytic, by simp, fun z hz ↦ ?_⟩
    simpa using hmem.norm_sub_mul_deriv_lt hz
  refine ⟨hf_mem, by rwa [hf_eq], fun hsc ↦ ?_⟩
  have h1 := (isStableHarmonicConvexOn_iff.mp hsc) 1 norm_one
  have hslice1 : harmonicSlice (cubicNonConvexWitness (1 / 4)) (fun _ ↦ 0) 1 =
      cubicNonConvexWitness (1 / 4) := by ext z; simp [harmonicSlice_apply]
  rw [hslice1] at h1
  exact hnot h1.2

/-- **Erratum counterexample for Corollary 2.2 (`\label{c2}`, strict interior radius at
$\lambda = 13/50$):**
At $\lambda = 13/50 < 1/2$, we have $1 / (4\lambda) = 25 / 26 < 1$ and
$f(z) = z + \frac{13}{100} z^3 + \overline{0} \in \Omega_{\mathcal{H}}^0(13/50)$, yet $f$ is
neither convex nor stable harmonic convex on $|z| < 1 / (4\lambda)$. -/
theorem not_isStableHarmonicConvexOn_cubicNonConvexWitness_strict :
    let f : ℂ → ℂ := fun z ↦ cubicNonConvexWitness (13 / 50) z + conj (0 : ℂ)
    InOmegaHarmonicZero (13 / 50) f ∧
      (1 : ℝ) / (4 * (13 / 50 : ℝ)) < 1 ∧
      ¬ Convex ℝ (f '' ball (0 : ℂ) (1 / (4 * (13 / 50 : ℝ)))) ∧
      ¬ IsStableHarmonicConvexOn (cubicNonConvexWitness (13 / 50)) (fun _ ↦ 0)
          (ball (0 : ℂ) (1 / (4 * (13 / 50 : ℝ)))) := by
  intro f
  obtain ⟨hmem, hrad, hnot⟩ := not_convex_image_ball_cubicNonConvexWitness_strict
  have hf_eq : f = cubicNonConvexWitness (13 / 50) := by ext z; simp [f]
  have hf_mem : InOmegaHarmonicZero (13 / 50) f := by
    rw [inOmegaHarmonicZero_add_conj_iff hmem.isNormalizedAnalytic.differentiableOn
      (differentiableOn_const 0) rfl]
    refine ⟨by norm_num, hmem.isNormalizedAnalytic, by simp, fun z hz ↦ ?_⟩
    simpa using hmem.norm_sub_mul_deriv_lt hz
  refine ⟨hf_mem, hrad, by rwa [hf_eq], fun hsc ↦ ?_⟩
  have h1 := (isStableHarmonicConvexOn_iff.mp hsc) 1 norm_one
  have hslice1 : harmonicSlice (cubicNonConvexWitness (13 / 50)) (fun _ ↦ 0) 1 =
      cubicNonConvexWitness (13 / 50) := by ext z; simp [harmonicSlice_apply]
  rw [hslice1] at h1
  exact hnot h1.2

/-- **Corollary 2.3 (`\label{c3}`, unit-disc starlikeness and half-disc convexity for
$\lambda \le 1 / 2$, `main.tex:162-164`):**
When $0 < \lambda \le 1 / 2$, every $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ is
stable harmonic univalent and stable harmonic starlike on $\mathbb{D}$, belongs to
$\mathcal{S}^{*0}_{\mathcal{H}} \subseteq \mathcal{S}_{\mathcal{H}}^0$, and is stable harmonic
convex (and convex) on $\mathbb{D}_{1/2}$. -/
theorem isStarlikeHarmonicZero_and_convex_half_of_inOmegaHarmonicZero {lam : ℝ} {f : ℂ → ℂ}
    (hf : InOmegaHarmonicZero lam f) (hlam : lam ≤ 1 / 2) :
    let h := harmonicAnalyticPart f; let g := harmonicCoanalyticPart f
    IsStableHarmonicUnivalentOn h g (ball (0 : ℂ) 1) ∧
      IsStableHarmonicStarlikeOn h g (ball (0 : ℂ) 1) ∧
      IsStableHarmonicConvexOn h g (ball (0 : ℂ) (1 / 2)) ∧
      IsHarmonicSchlichtZero f ∧ IsStarlikeHarmonicZero f ∧
      Convex ℝ (f '' ball (0 : ℂ) (1 / 2)) := by
  intro h g; have hlam_pos := (inOmegaHarmonicZero_iff.mp hf).1
  have h1_le : (1 : ℝ) ≤ 1 / (2 * lam) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 / (4 * lam) :=
    (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)
  obtain ⟨huniv, hstar, hinj, hstar_f⟩ :=
    isStableHarmonicStarlikeOn_of_inOmegaHarmonicZero hf one_pos le_rfl h1_le
  obtain ⟨hconv, _, hconv_f⟩ :=
    isStableHarmonicConvexOn_of_inOmegaHarmonicZero hf (by norm_num) le_rfl hhalf_le
  have hnorm0 := (inOmegaHarmonicZero_iff.mp hf).2.1
  have hharm := hnorm0.isNormalizedHarmonic.harmonicOnNhd
  have hf0 := hnorm0.isNormalizedHarmonic.map_zero
  have hh_diff := differentiableOn_harmonicAnalyticPart hharm
  have hg_diff := differentiableOn_harmonicCoanalyticPart hharm
  have hslice := (inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic hharm hf0).mp hf
  have hsense : IsSensePreservingOn f (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [← deriv_harmonicAnalyticPart hharm hz, ← norm_conj (planarWirtingerDerivBar f z),
      ← deriv_harmonicCoanalyticPart hharm hz]; change ‖deriv g z‖ < ‖deriv h z‖
    have hd_slice : ∀ ζ : ℂ, deriv (analyticSlice h g ζ) z = deriv h z + ζ * deriv g z :=
      fun ζ ↦ by
        rw [analyticSlice_def]
        exact (((hh_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).add
          (((hg_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).const_mul ζ)).deriv
    by_cases hdg0 : deriv g z = 0
    · rw [hdg0, norm_zero]
      have hre := re_deriv_pos_of_inOmegaAnalytic (hslice 1 norm_one) hz
        ((mem_ball_zero_iff.mp hz).trans_le h1_le)
      rw [hd_slice 1, hdg0, mul_zero, add_zero] at hre
      exact lt_of_lt_of_le hre (Complex.re_le_norm (deriv h z))
    · have hnorm_pos : 0 < ‖deriv g z‖ := norm_pos_iff.mpr hdg0
      set ζ : ℂ := -conj (deriv g z) / (‖deriv g z‖ : ℂ)
      have hζ : ‖ζ‖ = 1 := by simp [ζ, norm_real, div_self hnorm_pos.ne']
      have hζg : ζ * deriv g z = -(‖deriv g z‖ : ℂ) := by
        dsimp [ζ]; rw [neg_div, neg_mul, div_mul_eq_mul_div, mul_comm (conj _), mul_conj,
          normSq_eq_norm_sq, ofReal_pow, sq,
          mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hnorm_pos.ne')]
      have hre := re_deriv_pos_of_inOmegaAnalytic (hslice ζ hζ) hz
        ((mem_ball_zero_iff.mp hz).trans_le h1_le)
      rw [hd_slice ζ, hζg, ← sub_eq_add_neg, sub_re, ofReal_re] at hre
      linarith [Complex.re_le_norm (deriv h z)]
  have hsch : IsHarmonicSchlicht f :=
    isHarmonicSchlicht_iff.mpr
      ⟨hharm, hinj, hsense, hf0, hnorm0.isNormalizedHarmonic.planarWirtingerDeriv_zero⟩
  exact ⟨huniv, hstar, hconv,
    isHarmonicSchlichtZero_iff.mpr ⟨hsch, hnorm0.planarWirtingerDerivBar_zero⟩,
    isStarlikeHarmonicZero_iff.mpr
      ⟨isStarlikeHarmonic_iff.mpr ⟨hsch, hstar_f⟩, hnorm0.planarWirtingerDerivBar_zero⟩,
    hconv_f⟩

/-- **Corollary 2.4 (`\label{c4}`, second-derivative criterion for
$\Omega_{\mathcal{H}}^0(\lambda)$, `main.tex:167-169`):**
If $F_\zeta = h + \zeta g \in \mathcal{A}$ satisfies $\|F_\zeta''(z)\| \le 2 \lambda$ on
$\mathbb{D}$ for every $\|\zeta\| = 1$ (with $g(0) = 0$ and $\lambda > 0$), then
$f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$, and $2 \lambda$ is best possible. -/
theorem inOmegaHarmonicZero_of_forall_analyticSlice_norm_deriv_deriv_le {lam : ℝ} {h g : ℂ → ℂ}
    (hlam : 0 < lam) (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0)
    (hslice : ∀ ζ : ℂ, ‖ζ‖ = 1 → IsNormalizedAnalytic (analyticSlice h g ζ) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (deriv (analyticSlice h g ζ)) z‖ ≤ 2 * lam) :
    InOmegaHarmonicZero lam (fun z ↦ h z + conj (g z)) := by
  rw [inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice hh hg hg0]
  intro ζ hζ; obtain ⟨hFA, hbd⟩ := hslice ζ hζ
  exact inOmegaAnalytic_of_norm_deriv_deriv_le hlam hFA hbd

/-- Sharpness of $2 \lambda$ in **Corollary 2.4 (`\label{c4}`, `main.tex:168-169`)**:
for any $M > 2 \lambda > 0$, taking $h(z) = z + (M / 2) z^2$ and $g(z) = 0$ gives
$F_\zeta \in \mathcal{A}$ and $\|F_\zeta''(z)\| \le M$ for all $\|\zeta\| = 1$, yet
$h + \overline{g} \notin \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem exists_not_inOmegaHarmonicZero_of_gt_two_mul {lam M : ℝ}
    (hlam : 0 < lam) (hM : 2 * lam < M) :
    let h := quadraticOmegaWitness (M / 2) 1; let g : ℂ → ℂ := fun _ ↦ 0
    (∀ ζ : ℂ, ‖ζ‖ = 1 → IsNormalizedAnalytic (analyticSlice h g ζ) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (deriv (analyticSlice h g ζ)) z‖ ≤ M) ∧
      ¬ InOmegaHarmonicZero lam (fun z ↦ h z + conj (g z)) := by
  intro h g; obtain ⟨hFA, hbd, hnot⟩ := exists_not_inOmegaAnalytic_of_gt_two_mul hlam hM
  have hslice_eq : ∀ ζ : ℂ, analyticSlice h g ζ = h := fun ζ ↦ by
    ext z; simp [analyticSlice_apply, g]
  refine ⟨fun ζ _ ↦ by rw [hslice_eq ζ]; exact ⟨hFA, hbd⟩, fun hf ↦ ?_⟩
  have h1 := (inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice
    hFA.differentiableOn (differentiableOn_const 0) rfl).mp hf 1 norm_one
  rw [hslice_eq 1] at h1; exact hnot h1

/-- **Corollary 2.5 (`\label{c5}`, differential operator criterion for
$\Omega_{\mathcal{H}}^0(\lambda)$, `main.tex:172-178`):**
If $F_\zeta = h + \zeta g \in \mathcal{A}$ satisfies
$\|z^2 F_\zeta''(z) + z F_\zeta'(z) - F_\zeta(z)\| \le 3 \lambda$ on $\mathbb{D}$ for every
$\|\zeta\| = 1$ (with $g(0) = 0$ and $\lambda > 0$), then
$f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$, and $3 \lambda$ is best possible. -/
theorem inOmegaHarmonicZero_of_forall_analyticSlice_norm_sq_mul_deriv_deriv_le {lam : ℝ}
    {h g : ℂ → ℂ} (hlam : 0 < lam) (hh : DifferentiableOn ℂ h (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 = 0)
    (hslice : ∀ ζ : ℂ, ‖ζ‖ = 1 → IsNormalizedAnalytic (analyticSlice h g ζ) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ 2 * deriv (deriv (analyticSlice h g ζ)) z +
        z * deriv (analyticSlice h g ζ) z - analyticSlice h g ζ z‖ ≤ 3 * lam) :
    InOmegaHarmonicZero lam (fun z ↦ h z + conj (g z)) := by
  rw [inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice hh hg hg0]
  intro ζ hζ; obtain ⟨hFA, hbd⟩ := hslice ζ hζ
  exact inOmegaAnalytic_of_norm_sq_mul_deriv_deriv_le hlam hFA hbd

/-- Sharpness of $3 \lambda$ in **Corollary 2.5 (`\label{c5}`, `main.tex:177`)**:
for any $M > 3 \lambda > 0$, taking $h(z) = z + (M / 3) z^2$ and $g(z) = 0$ gives
$F_\zeta \in \mathcal{A}$ and $\|z^2 F_\zeta''(z) + z F_\zeta'(z) - F_\zeta(z)\| \le M$ for all
$\|\zeta\| = 1$, yet $h + \overline{g} \notin \Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem exists_not_inOmegaHarmonicZero_of_gt_three_mul {lam M : ℝ}
    (hlam : 0 < lam) (hM : 3 * lam < M) :
    let h := quadraticOmegaWitness (M / 3) 1; let g : ℂ → ℂ := fun _ ↦ 0
    (∀ ζ : ℂ, ‖ζ‖ = 1 → IsNormalizedAnalytic (analyticSlice h g ζ) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖z ^ 2 * deriv (deriv (analyticSlice h g ζ)) z +
        z * deriv (analyticSlice h g ζ) z - analyticSlice h g ζ z‖ ≤ M) ∧
      ¬ InOmegaHarmonicZero lam (fun z ↦ h z + conj (g z)) := by
  intro h g; obtain ⟨hFA, hbd, hnot⟩ := exists_not_inOmegaAnalytic_of_gt_three_mul hlam hM
  have hslice_eq : ∀ ζ : ℂ, analyticSlice h g ζ = h := fun ζ ↦ by
    ext z; simp [analyticSlice_apply, g]
  refine ⟨fun ζ _ ↦ by rw [hslice_eq ζ]; exact ⟨hFA, hbd⟩, fun hf ↦ ?_⟩
  have h1 := (inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice
    hFA.differentiableOn (differentiableOn_const 0) rfl).mp hf 1 norm_one
  rw [hslice_eq 1] at h1; exact hnot h1

private lemma inOmegaAnalytic_congr {lam : ℝ} {F G : ℂ → ℂ} (hF : InOmegaAnalytic lam F)
    (heq : EqOn F G (ball 0 1)) : InOmegaAnalytic lam G := by
  rw [inOmegaAnalytic_iff]; refine ⟨hF.lam_pos, hF.isNormalizedAnalytic.congr heq, fun z hz ↦ ?_⟩
  rw [← heq hz, (heq.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
  exact hF.norm_sub_mul_deriv_lt hz

private lemma inOmegaAnalytic_avg {lam : ℝ} {P₁ P₂ : ℂ → ℂ}
    (hP₁ : InOmegaAnalytic lam P₁) (hP₂ : InOmegaAnalytic lam P₂) :
    InOmegaAnalytic lam (fun z ↦ (P₁ z + P₂ z) / 2) := by
  have hFA₁ := hP₁.isNormalizedAnalytic; have hFA₂ := hP₂.isNormalizedAnalytic
  have hd : ∀ z ∈ ball (0 : ℂ) 1,
      HasDerivAt (fun w ↦ (P₁ w + P₂ w) / 2) ((deriv P₁ z + deriv P₂ z) / 2) z := fun z hz ↦
    (((hFA₁.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.add
      (hFA₂.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).div_const 2)
  rw [inOmegaAnalytic_iff]
  refine ⟨hP₁.lam_pos, isNormalizedAnalytic_iff.mpr
    ⟨fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt,
      by simp [hFA₁.map_zero, hFA₂.map_zero],
      by simpa [hFA₁.deriv_zero, hFA₂.deriv_zero] using (hd 0 (mem_ball_self one_pos)).deriv⟩,
    fun z hz ↦ ?_⟩
  rw [(hd z hz).deriv,
    show (P₁ z + P₂ z) / 2 - z * ((deriv P₁ z + deriv P₂ z) / 2) =
      ((P₁ z - z * deriv P₁ z) + (P₂ z - z * deriv P₂ z)) / 2 by ring,
    norm_div, Complex.norm_ofNat]
  linarith [norm_add_le (P₁ z - z * deriv P₁ z) (P₂ z - z * deriv P₂ z),
    hP₁.norm_sub_mul_deriv_lt hz, hP₂.norm_sub_mul_deriv_lt hz]

private lemma taylorCoeffZero_analyticSlice {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (ζ : ℂ) (n : ℕ) :
    taylorCoeffZero (analyticSlice h g ζ) n = taylorCoeffZero h n + ζ * taylorCoeffZero g n := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball (f := analyticSlice h g ζ)
    (a := fun m ↦ taylorCoeffZero h m + ζ * taylorCoeffZero g m) (fun z hz ↦ ?_) n
  rw [analyticSlice_apply]
  exact (((hasSum_taylorCoeffZero_mul_pow hh hz).add
    ((hasSum_taylorCoeffZero_mul_pow hg hz).mul_left ζ)).congr_fun fun m ↦ by ring)

/-- **Corollary 2.6 (`\label{c6}`, harmonic convolution closure of
$\Omega_{\mathcal{H}}^0(\lambda)$ for $\lambda \le 1$, `main.tex:181-183`):**
If $f_1, f_2 \in \Omega_{\mathcal{H}}^0(\lambda)$ and $\lambda \le 1$, then their harmonic
convolution $f_1 * f_2$ (`Complex.harmonicConv f₁ f₂`) belongs to
$\Omega_{\mathcal{H}}^0(\lambda)$. -/
theorem inOmegaHarmonicZero_harmonicConv {lam : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf₁ : InOmegaHarmonicZero lam f₁) (hf₂ : InOmegaHarmonicZero lam f₂) (hlam1 : lam ≤ 1) :
    InOmegaHarmonicZero lam (harmonicConv f₁ f₂) := by
  have hharm₁ := (inOmegaHarmonicZero_iff.mp hf₁).2.1.isNormalizedHarmonic.harmonicOnNhd
  have hf₁0 := (inOmegaHarmonicZero_iff.mp hf₁).2.1.isNormalizedHarmonic.map_zero
  have hharm₂ := (inOmegaHarmonicZero_iff.mp hf₂).2.1.isNormalizedHarmonic.harmonicOnNhd
  have hf₂0 := (inOmegaHarmonicZero_iff.mp hf₂).2.1.isNormalizedHarmonic.map_zero
  set h₁ := harmonicAnalyticPart f₁; set g₁ := harmonicCoanalyticPart f₁
  set h₂ := harmonicAnalyticPart f₂; set g₂ := harmonicCoanalyticPart f₂
  have hh₁ := differentiableOn_harmonicAnalyticPart hharm₁
  have hg₁ := differentiableOn_harmonicCoanalyticPart hharm₁
  have hh₂ := differentiableOn_harmonicAnalyticPart hharm₂
  have hg₂ := differentiableOn_harmonicCoanalyticPart hharm₂
  have hslice₁ := (inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic hharm₁ hf₁0).mp hf₁
  have hslice₂ := (inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic hharm₂ hf₂0).mp hf₂
  rw [harmonicConv_def,
    inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice
      (differentiableOn_hadamardProd hh₁ hh₂) (differentiableOn_hadamardProd hg₁ hg₂)
      (by rw [hadamardProd_zero, harmonicCoanalyticPart_zero, zero_mul])]
  intro ζ hζ
  have h1 := hslice₁ 1 norm_one; have hm1 := hslice₁ (-1) (by simp)
  have hζ₂ := hslice₂ ζ hζ; have hmζ₂ := hslice₂ (-ζ) (by simp [hζ])
  refine inOmegaAnalytic_congr
    (inOmegaAnalytic_avg (inOmegaAnalytic_hadamardProd h1 hζ₂ hlam1)
      (inOmegaAnalytic_hadamardProd hm1 hmζ₂ hlam1)) (fun z hz ↦ ?_)
  have hs1 := hasSum_hadamardProd h1.isNormalizedAnalytic.differentiableOn
    hζ₂.isNormalizedAnalytic.differentiableOn hz
  have hs2 := hasSum_hadamardProd hm1.isNormalizedAnalytic.differentiableOn
    hmζ₂.isNormalizedAnalytic.differentiableOn hz
  have hsh := hasSum_hadamardProd hh₁ hh₂ hz
  have hsg := (hasSum_hadamardProd hg₁ hg₂ hz).mul_left ζ
  rw [analyticSlice_apply]
  refine ((hs1.add hs2).div_const 2).unique ((hsh.add hsg).congr_fun fun n ↦ ?_)
  rw [taylorCoeffZero_analyticSlice hh₁ hg₁ 1 n, taylorCoeffZero_analyticSlice hh₂ hg₂ ζ n,
    taylorCoeffZero_analyticSlice hh₁ hg₁ (-1) n, taylorCoeffZero_analyticSlice hh₂ hg₂ (-ζ) n]
  ring

/-! ### Marx–Strohhäcker + Herglotz Hadamard Closure and Remark 2.1 (`main.tex:185-186`) -/

private lemma taylorCoeffZero_mul_deriv_sub_of_diff {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (hF0 : F 0 = 0) :
    taylorCoeffZero (fun w ↦ w * deriv F w - F w) 0 = 0 ∧
      ∀ n : ℕ, taylorCoeffZero (fun w ↦ w * deriv F w - F w) (n + 1) =
        (n : ℂ) * taylorCoeffZero F (n + 1) := by
  have hderiv_coeff (n : ℕ) :
      taylorCoeffZero (deriv F) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero F (n + 1) := by
    simp only [taylorCoeffZero_def, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hn1]
  have hsum_D : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ ((m : ℂ) - 1) * taylorCoeffZero F m * z ^ m) (z * deriv F z - F z) := by
    intro z hz
    have hd_sum : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero F (n + 1) * z ^ n)
        (deriv F z) :=
      (hasSum_taylorCoeffZero_mul_pow (hF.deriv isOpen_ball) hz).congr_fun fun n ↦ by
        rw [hderiv_coeff n]
    have hzd : HasSum (fun m : ℕ ↦ (m : ℂ) * taylorCoeffZero F m * z ^ m) (z * deriv F z) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
      exact (hd_sum.mul_left z).congr_fun fun n ↦ by push_cast; ring
    exact (hzd.sub (hasSum_taylorCoeffZero_mul_pow hF hz)).congr_fun fun m ↦ by ring
  refine ⟨by rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum_D 0, taylorCoeffZero_zero, hF0]; simp,
    fun n ↦ ?_⟩
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum_D (n + 1)]
  push_cast; ring

private lemma exists_probMeasure_circle_taylorCoeffZero_of_isConvexAnalytic {F : ℂ → ℂ}
    (hF : IsConvexAnalytic F) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
      ∀ n : ℕ, taylorCoeffZero F (n + 1) = ∫ u : Circle, ((u : ℂ)⁻¹) ^ n ∂μ := by
  have hFA := hF.isNormalizedAnalytic
  have hF_norm : IsNormalizedHolomorphicOn (ball 0 1) F :=
    isNormalizedHolomorphicOn_ball_iff.mpr hFA
  have hF_star0 : IsStarlikeOfOrder 0 (fun z ↦ z * deriv F z) :=
    (isConvexAnalytic_iff_isStarlikeOfOrder_zero.mp hF).2
  have hF_pre0 : IsPrestarlikeOfOrder 0 F := by
    rw [isPrestarlikeOfOrder_iff]
    refine ⟨hF_norm, ?_⟩
    rw [show (2 : ℝ) * (1 - 0) = 2 by norm_num]
    exact hF_star0.congr (ruscheweyhOp_two_eqOn hFA.differentiableOn).symm
  have hF_star_half : IsStarlikeOfOrder (1 / 2) F := by
    have hpre := (isPrestarlikeOfOrder_iff.mp
      (hF_pre0.mono (α' := 1 / 2) (by norm_num) (by norm_num))).2
    rw [show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num] at hpre
    exact hpre.congr (ruscheweyhOp_one_eqOn hFA.differentiableOn hFA.map_zero)
  have hP_car := hF_star_half.isNormalizedCaratheodory_two_mul_dslope_sub_one
  let P : ℂ → ℂ := fun z ↦ 2 * dslope F 0 z - 1
  have hP_car' := isNormalizedCaratheodory_iff.mp hP_car
  have hP_diff : DifferentiableOn ℂ P (ball 0 1) := (isCaratheodoryOnDisc_iff.mp hP_car'.1).1
  have hP_re : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ (P w).re := (isCaratheodoryOnDisc_iff.mp hP_car'.1).2
  have hP0 : P 0 = 1 := hP_car'.2
  obtain ⟨μ, hμ_fin, hP_eq⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hP_diff hP_re
  have hμ_real : μ.real univ = 1 := by
    have h0 := hP_eq 0 (mem_ball_self one_pos)
    rw [hP0, one_im, ofReal_zero, zero_mul, add_zero, Measure.herglotzTransform_zero] at h0
    exact_mod_cast h0.symm
  have hμ_prob : IsProbabilityMeasure μ :=
    ⟨by rw [← ENNReal.ofReal_one, ← hμ_real, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ univ)]⟩
  have hcoe_cont : Continuous (fun u : Circle ↦ (u : ℂ)) := continuous_subtype_val
  refine ⟨μ, hμ_prob, fun n ↦ ?_⟩
  have hF_sum : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦ (if m = 0 then (0 : ℂ)
        else ∫ u : Circle, ((u : ℂ)⁻¹) ^ (m - 1) ∂μ) * z ^ m) (F z) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hker_int : Integrable (fun u : Circle ↦ ((u : ℂ) + z) / ((u : ℂ) - z)) μ := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      refine (hcoe_cont.add continuous_const).div (hcoe_cont.sub continuous_const) fun u ↦ ?_
      intro h0
      have heq : (u : ℂ) = z := sub_eq_zero.mp h0
      have hnorm1 : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
      rw [heq] at hnorm1; linarith
    have hdslope_eq : dslope F 0 z = ∫ u : Circle, (1 - (u : ℂ)⁻¹ * z)⁻¹ ∂μ := by
      have hPz : P z = μ.herglotzTransform z := by simpa [hP0] using hP_eq z hz
      have h1 : dslope F 0 z = (μ.herglotzTransform z + 1) / 2 := by
        rw [← hPz]; dsimp only [P]; ring
      have hadd : (∫ u : Circle, ((u : ℂ) + z) / ((u : ℂ) - z) ∂μ) + 1 =
          ∫ u : Circle, (((u : ℂ) + z) / ((u : ℂ) - z) + 1) ∂μ := by
        rw [integral_add hker_int (integrable_const (1 : ℂ))]; simp [hμ_real]
      rw [h1, Measure.herglotzTransform_def, hadd, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      have hu0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
      have huz : (u : ℂ) - z ≠ 0 := by
        intro h0
        have heq : (u : ℂ) = z := sub_eq_zero.mp h0
        have hnorm1 : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
        rw [heq] at hnorm1; linarith
      have h1uz : 1 - (u : ℂ)⁻¹ * z ≠ 0 := by
        intro h0
        apply huz
        have := congrArg ((u : ℂ) * ·) h0
        simpa [mul_sub, mul_assoc, mul_inv_cancel₀ hu0] using this
      field_simp [hu0, huz, h1uz]
      ring
    have hterm_int (k : ℕ) : Integrable (fun u : Circle ↦ ((u : ℂ)⁻¹ * z) ^ k) μ :=
      ((hcoe_cont.inv₀ Circle.coe_ne_zero).mul continuous_const).pow k
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have htsum_eq : ∫ u : Circle, (∑' k : ℕ, ((u : ℂ)⁻¹ * z) ^ k) ∂μ =
        ∑' k : ℕ, ∫ u : Circle, ((u : ℂ)⁻¹ * z) ^ k ∂μ :=
      integral_tsum (fun k ↦ (hterm_int k).aestronglyMeasurable)
        (by
          have hle : ∀ k : ℕ,
              (∫⁻ u : Circle, ‖((u : ℂ)⁻¹ * z) ^ k‖ₑ ∂μ) = ENNReal.ofReal (‖z‖ ^ k) := fun k ↦ by
            have hpt (u : Circle) : ‖((u : ℂ)⁻¹ * z) ^ k‖ₑ = ENNReal.ofReal (‖z‖ ^ k) := by
              rw [← ofReal_norm, norm_pow, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
            simp [hpt, measure_univ]
          simp_rw [hle]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ pow_nonneg (norm_nonneg z) k)
            (summable_geometric_of_lt_one (norm_nonneg z) hz1)]
          exact ENNReal.ofReal_ne_top)
    have hgeo : ∫ u : Circle, (1 - (u : ℂ)⁻¹ * z)⁻¹ ∂μ =
        ∑' k : ℕ, (∫ u : Circle, ((u : ℂ)⁻¹) ^ k ∂μ) * z ^ k := by
      have hcongr : ∫ u : Circle, (1 - (u : ℂ)⁻¹ * z)⁻¹ ∂μ =
          ∫ u : Circle, (∑' k : ℕ, ((u : ℂ)⁻¹ * z) ^ k) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have hlt : ‖(u : ℂ)⁻¹ * z‖ < 1 := by
          rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]; exact hz1
        exact (hasSum_geometric_of_norm_lt_one hlt).tsum_eq.symm
      rw [hcongr, htsum_eq]
      refine tsum_congr fun k ↦ ?_
      simp_rw [mul_pow, integral_mul_const]
    have hhs_k : HasSum (fun k : ℕ ↦ (∫ u : Circle, ((u : ℂ)⁻¹) ^ k ∂μ) * z ^ k)
        (dslope F 0 z) := by
      have hsumm : Summable (fun k : ℕ ↦ (∫ u : Circle, ((u : ℂ)⁻¹) ^ k ∂μ) * z ^ k) := by
        refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz1)
          fun k ↦ ?_
        rw [norm_mul, norm_pow]
        have hint_le : ‖∫ u : Circle, ((u : ℂ)⁻¹) ^ k ∂μ‖ ≤ 1 := by
          have h1 := norm_integral_le_of_norm_le_const (μ := μ)
            (f := fun u : Circle ↦ ((u : ℂ)⁻¹) ^ k) (C := (1 : ℝ))
            (ae_of_all _ fun u : Circle ↦ by
              rw [norm_pow, norm_inv, Circle.norm_coe, inv_one, one_pow])
          simpa [hμ_real] using h1
        calc
          ‖∫ u : Circle, ((u : ℂ)⁻¹) ^ k ∂μ‖ * ‖z‖ ^ k
              ≤ 1 * ‖z‖ ^ k := mul_le_mul_of_nonneg_right hint_le (pow_nonneg (norm_nonneg z) k)
          _ = ‖z‖ ^ k := one_mul _
      rw [hdslope_eq, hgeo]
      exact hsumm.hasSum
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
    rw [hFA.eq_mul_dslope z]
    exact (hhs_k.mul_left z).congr_fun fun k ↦ by
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; ring
  have hcoef := taylorCoeffZero_eq_of_hasSum_on_ball hF_sum (n + 1)
  simpa using hcoef

/-- For every $\lambda > 0$, if $G \in \Omega(\lambda)$ and $F \in \mathcal{A}$ is an analytic
convex function (`Complex.IsConvexAnalytic F`), then their Hadamard product $G * F$ belongs to
$\Omega(\lambda)$. -/
theorem inOmegaAnalytic_hadamardProd_of_isConvexAnalytic {lam : ℝ} {G F : ℂ → ℂ}
    (hG : InOmegaAnalytic lam G) (hF : IsConvexAnalytic F) :
    InOmegaAnalytic lam (hadamardProd G F) := by
  have hlam := hG.lam_pos
  have hGA := hG.isNormalizedAnalytic
  have hFA := hF.isNormalizedAnalytic
  have hGF_norm : IsNormalizedAnalytic (hadamardProd G F) :=
    isNormalizedHolomorphicOn_ball_iff.mp
      ((isNormalizedHolomorphicOn_ball_iff.mpr hGA).hadamardProd
        (isNormalizedHolomorphicOn_ball_iff.mpr hFA))
  obtain ⟨μ, hμ_prob, hF_coeff⟩ :=
    exists_probMeasure_circle_taylorCoeffZero_of_isConvexAnalytic hF
  have hμ_real : μ.real univ = 1 := by simp [Measure.real, measure_univ]
  have hcoe_cont : Continuous (fun u : Circle ↦ (u : ℂ)) := continuous_subtype_val
  let DG : ℂ → ℂ := fun w ↦ w * deriv G w - G w
  have hDG_diff : DifferentiableOn ℂ DG (ball 0 1) :=
    (differentiableOn_id.mul (hGA.differentiableOn.deriv isOpen_ball)).sub hGA.differentiableOn
  let DGF : ℂ → ℂ := fun w ↦ w * deriv (hadamardProd G F) w - hadamardProd G F w
  have hDGF_diff : DifferentiableOn ℂ DGF (ball 0 1) :=
    (differentiableOn_id.mul (hGF_norm.differentiableOn.deriv isOpen_ball)).sub
      hGF_norm.differentiableOn
  have hDG_lt : ∀ w ∈ ball (0 : ℂ) 1, ‖DG w‖ < lam := fun w hw ↦ by
    dsimp only [DG]; rw [norm_sub_rev]; exact hG.norm_sub_mul_deriv_lt hw
  rw [inOmegaAnalytic_iff]
  refine ⟨hlam, hGF_norm, fun z hz ↦ ?_⟩
  rw [norm_sub_rev]
  change ‖DGF z‖ < lam
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hDGF_eq : DGF z = ∫ u : Circle, (u : ℂ) * DG ((u : ℂ)⁻¹ * z) ∂μ := by
    have hsum_DGF := hasSum_taylorCoeffZero_mul_pow hDGF_diff hz
    have htsum_DGF : DGF z =
        ∑' n : ℕ, taylorCoeffZero DG (n + 1) * (∫ u : Circle, ((u : ℂ)⁻¹) ^ n ∂μ) * z ^ (n + 1) :=
      by
      have h1 := (hasSum_nat_add_iff' 1).mpr hsum_DGF
      have h0 : taylorCoeffZero DGF 0 = 0 :=
        (taylorCoeffZero_mul_deriv_sub_of_diff hGF_norm.differentiableOn hGF_norm.map_zero).1
      simp only [Finset.sum_range_one, h0, pow_zero, mul_one, sub_zero] at h1
      rw [← h1.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      rw [(taylorCoeffZero_mul_deriv_sub_of_diff hGF_norm.differentiableOn hGF_norm.map_zero).2 n,
        taylorCoeffZero_hadamardProd hGA.differentiableOn hFA.differentiableOn (n + 1),
        (taylorCoeffZero_mul_deriv_sub_of_diff hGA.differentiableOn hGA.map_zero).2 n,
        hF_coeff n]
      ring
    have hsumm_DG_norm : Summable (fun n : ℕ ↦ ‖taylorCoeffZero DG (n + 1)‖ * ‖z‖ ^ (n + 1)) := by
      have hfps := hasFPowerSeriesOnBall_taylorCoeffZero hDG_diff
      have hz_eb : z ∈ Metric.eball (0 : ℂ)
          (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero DG)).radius :=
        Metric.eball_subset_eball hfps.r_le (by
          rw [Metric.mem_eball, edist_dist, dist_zero_right]
          exact ENNReal.ofReal_lt_one.mpr hz1)
      have hsn := ((FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero DG)).summable_norm_apply
        hz_eb).comp_injective Nat.succ_injective
      refine hsn.congr fun n ↦ ?_
      simp [FormalMultilinearSeries.ofScalars, norm_pow]
    have hterm_int (n : ℕ) :
        Integrable (fun u : Circle ↦
          (u : ℂ) * (taylorCoeffZero DG (n + 1) * ((u : ℂ)⁻¹ * z) ^ (n + 1))) μ := by
      have hcont : Continuous (fun u : Circle ↦
          (u : ℂ) * (taylorCoeffZero DG (n + 1) * ((u : ℂ)⁻¹ * z) ^ (n + 1))) :=
        hcoe_cont.mul (continuous_const.mul
          (((hcoe_cont.inv₀ Circle.coe_ne_zero).mul continuous_const).pow (n + 1)))
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hswap : ∫ u : Circle, (∑' n : ℕ,
          (u : ℂ) * (taylorCoeffZero DG (n + 1) * ((u : ℂ)⁻¹ * z) ^ (n + 1))) ∂μ =
        ∑' n : ℕ, ∫ u : Circle,
          (u : ℂ) * (taylorCoeffZero DG (n + 1) * ((u : ℂ)⁻¹ * z) ^ (n + 1)) ∂μ :=
      integral_tsum (fun n ↦ (hterm_int n).aestronglyMeasurable)
        (by
          have hle : ∀ n : ℕ,
              (∫⁻ u : Circle,
                ‖(u : ℂ) * (taylorCoeffZero DG (n + 1) * ((u : ℂ)⁻¹ * z) ^ (n + 1))‖ₑ ∂μ) =
              ENNReal.ofReal (‖taylorCoeffZero DG (n + 1)‖ * ‖z‖ ^ (n + 1)) := fun n ↦ by
            have hpt (u : Circle) :
                ‖(u : ℂ) * (taylorCoeffZero DG (n + 1) * ((u : ℂ)⁻¹ * z) ^ (n + 1))‖ₑ =
                ENNReal.ofReal (‖taylorCoeffZero DG (n + 1)‖ * ‖z‖ ^ (n + 1)) := by
              rw [← ofReal_norm, norm_mul, Circle.norm_coe, one_mul, norm_mul,
                norm_pow, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
            simp [hpt, measure_univ]
          simp_rw [hle]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm_DG_norm]
          exact ENNReal.ofReal_ne_top)
    rw [htsum_DGF]
    have hterm_eq (n : ℕ) :
        taylorCoeffZero DG (n + 1) * (∫ u : Circle, ((u : ℂ)⁻¹) ^ n ∂μ) * z ^ (n + 1) =
        ∫ u : Circle, (u : ℂ) * (taylorCoeffZero DG (n + 1) * ((u : ℂ)⁻¹ * z) ^ (n + 1)) ∂μ := by
      have hpull :
          taylorCoeffZero DG (n + 1) * (∫ u : Circle, ((u : ℂ)⁻¹) ^ n ∂μ) * z ^ (n + 1) =
          ∫ u : Circle, taylorCoeffZero DG (n + 1) * (((u : ℂ)⁻¹) ^ n * z ^ (n + 1)) ∂μ := by
        rw [mul_assoc, ← integral_mul_const, ← integral_const_mul]
      rw [hpull]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      have hu0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
      rw [mul_pow, pow_succ' z, pow_succ' ((u : ℂ)⁻¹)]
      calc
        taylorCoeffZero DG (n + 1) * (((u : ℂ)⁻¹) ^ n * (z * z ^ n))
            = ((u : ℂ) * (u : ℂ)⁻¹) *
                (taylorCoeffZero DG (n + 1) * (((u : ℂ)⁻¹) ^ n * (z * z ^ n))) := by
              rw [mul_inv_cancel₀ hu0, one_mul]
        _ = (u : ℂ) * (taylorCoeffZero DG (n + 1) * ((u : ℂ)⁻¹ * ((u : ℂ)⁻¹) ^ n * (z * z ^ n))) :=
              by ring
    simp_rw [hterm_eq, ← hswap]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    have huz : (u : ℂ)⁻¹ * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]; exact hz1
    have hsum_u := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hDG_diff huz)
    have hDG0 : taylorCoeffZero DG 0 = 0 :=
      (taylorCoeffZero_mul_deriv_sub_of_diff hGA.differentiableOn hGA.map_zero).1
    simp only [Finset.sum_range_one, hDG0, pow_zero, mul_one, sub_zero] at hsum_u
    exact (hsum_u.mul_left (u : ℂ)).tsum_eq
  rw [hDGF_eq]
  have hcont_norm : Continuous (fun u : Circle ↦ ‖DG ((u : ℂ)⁻¹ * z)‖) := by
    refine Continuous.norm ?_
    have hmap : Continuous (fun u : Circle ↦ (u : ℂ)⁻¹ * z) :=
      (hcoe_cont.inv₀ Circle.coe_ne_zero).mul continuous_const
    exact hDG_diff.continuousOn.comp_continuous hmap fun u ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]; exact hz1
  obtain ⟨u₀, -, hu₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_norm.continuousOn
  have hbound : ∀ u : Circle, ‖(u : ℂ) * DG ((u : ℂ)⁻¹ * z)‖ ≤ ‖DG ((u₀ : ℂ)⁻¹ * z)‖ := fun u ↦ by
    rw [norm_mul, Circle.norm_coe, one_mul]
    exact hu₀_max (Set.mem_univ u)
  have hle : ‖∫ u : Circle, (u : ℂ) * DG ((u : ℂ)⁻¹ * z) ∂μ‖ ≤ ‖DG ((u₀ : ℂ)⁻¹ * z)‖ := by
    have h1 := norm_integral_le_of_norm_le_const (ae_of_all μ hbound)
    simpa [hμ_real] using h1
  have hu₀_ball : (u₀ : ℂ)⁻¹ * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]; exact hz1
  exact hle.trans_lt (hDG_lt _ hu₀_ball)

/-- **Remark 2.1 (`main.tex:185-186`):**
If $f_1 \in \Omega_{\mathcal{H}}^0(\lambda)$, $F \in \mathcal{A}$ is an analytic convex function
(`Complex.IsConvexAnalytic F`), and $\|\zeta\| = 1$, then
$f_1 * (F + \zeta \overline{F}) \in \Omega_{\mathcal{H}}^0(\lambda)$ (for all $\lambda > 0$, and
in particular for $\lambda \le 1$). -/
theorem inOmegaHarmonicZero_harmonicConv_add_mul_conj {lam : ℝ} {f₁ F : ℂ → ℂ} {ζ : ℂ}
    (hf₁ : InOmegaHarmonicZero lam f₁) (hF : IsConvexAnalytic F) (hζ : ‖ζ‖ = 1) :
    InOmegaHarmonicZero lam (harmonicConv f₁ (fun z ↦ F z + ζ * conj (F z))) := by
  have hharm₁ := (inOmegaHarmonicZero_iff.mp hf₁).2.1.isNormalizedHarmonic.harmonicOnNhd
  have hf₁0 := (inOmegaHarmonicZero_iff.mp hf₁).2.1.isNormalizedHarmonic.map_zero
  have hFA := hF.isNormalizedAnalytic
  set h₁ := harmonicAnalyticPart f₁; set g₁ := harmonicCoanalyticPart f₁
  have hh₁ := differentiableOn_harmonicAnalyticPart hharm₁
  have hg₁ := differentiableOn_harmonicCoanalyticPart hharm₁
  have hg₁0 := harmonicCoanalyticPart_zero f₁
  have hslice₁ := (inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic hharm₁ hf₁0).mp hf₁
  let G₂ : ℂ → ℂ := fun z ↦ conj ζ * F z
  have hG₂_diff : DifferentiableOn ℂ G₂ (ball 0 1) := hFA.differentiableOn.const_mul (conj ζ)
  have hG₂0 : G₂ 0 = 0 := by simp [G₂, hFA.map_zero]
  have hconv_eq : harmonicConv f₁ (fun z ↦ F z + ζ * conj (F z)) =
      fun z ↦ hadamardProd h₁ F z + conj (hadamardProd g₁ G₂ z) :=
    funext (harmonicConv_eq_hadamardProd_add_conj
      (f := f₁) (F := fun z ↦ F z + ζ * conj (F z)) hh₁ hg₁ hg₁0
      (fun w hw ↦ (harmonicAnalyticPart_add_conj_harmonicCoanalyticPart hharm₁ hw).symm)
      hFA.differentiableOn hG₂_diff hG₂0 (fun w _ ↦ by simp [G₂]))
  rw [hconv_eq,
    inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice
      (differentiableOn_hadamardProd hh₁ hFA.differentiableOn)
      (differentiableOn_hadamardProd hg₁ hG₂_diff)
      (by rw [hadamardProd_zero, hg₁0, zero_mul])]
  intro η hη
  have hslice_ηζ := hslice₁ (η * conj ζ) (by simp [hη, hζ])
  refine inOmegaAnalytic_congr
    (inOmegaAnalytic_hadamardProd_of_isConvexAnalytic hslice_ηζ hF) (fun z hz ↦ ?_)
  have hs1 := hasSum_hadamardProd hslice_ηζ.isNormalizedAnalytic.differentiableOn
    hFA.differentiableOn hz
  have hsh := hasSum_hadamardProd hh₁ hFA.differentiableOn hz
  have hsg := (hasSum_hadamardProd hg₁ hG₂_diff hz).mul_left η
  have hc_G₂ : ∀ n : ℕ, taylorCoeffZero G₂ n = conj ζ * taylorCoeffZero F n := fun n ↦
    taylorCoeffZero_eq_of_hasSum_on_ball (f := G₂) (a := fun m ↦ conj ζ * taylorCoeffZero F m)
      (fun w hw ↦ ((hasSum_taylorCoeffZero_mul_pow hFA.differentiableOn hw).mul_left
        (conj ζ)).congr_fun fun m ↦ by ring) n
  rw [analyticSlice_apply]
  exact hs1.unique ((hsh.add hsg).congr_fun fun n ↦ by
    rw [taylorCoeffZero_analyticSlice hh₁ hg₁ (η * conj ζ) n, hc_G₂ n]; ring)

end Papers.arxiv_2406_13311

end

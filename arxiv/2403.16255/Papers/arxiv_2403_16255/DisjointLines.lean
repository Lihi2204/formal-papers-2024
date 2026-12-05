module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2403_16255.NevanlinnaAndBlaschke
public import Papers.arxiv_2403_16255.RightHalfPlaneHardy

import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Papers.arxiv_2403_16255.HorocyclePeriodic
import Papers.arxiv_2403_16255.HorocycleRigidity
import Papers.arxiv_2403_16255.InnerOuterFactorization
import Papers.arxiv_2403_16255.MobiusAutomorphisms

/-!
# Phase Retrieval on Parallel Lines and Internally Tangent Circles

Main rigidity theorems of Subsection 2.3 (`phase_mar27.tex`, lines 526–588) of Isabelle Chalendar
and Jonathan R. Partington, *Phase retrieval on circles and lines* (`arXiv:2403.16255`,
`phase_mar27.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.16255».eq_const_mul_of_inRightHalfPlaneHardyOne_eqOn_norm`,
  `Papers.«arxiv-2403.16255».eq_const_mul_of_eqOn_norm_imagAxis_and_one_add_imagAxis`:
  Theorem 2.13 (`\label{thm:halfp}`), unimodular rigidity in $H^1(\mathbb{C}_+)$ from
  `i\mathbb{R}` and `1 + i\mathbb{R}` (both pure `InRightHalfPlaneHardyOne` and trace-paired
  `IsRightHalfPlaneHardyOne` formulations).
- `Papers.«arxiv-2403.16255».eq_const_mul_of_eqOn_norm_unitCircle_and_tangentCircle`,
  `Papers.«arxiv-2403.16255».eq_const_mul_of_eqOn_norm_unitCircle_and_closed_tangentCircle`:
  Corollary 2.14 (`\label{cor:fin}`), phase retrieval in $H^1(\mathbb{D})$ on $\mathbb{T}$ and
  an internally tangent circle $\{z \in \mathbb{C} : |z - r| = 1 - r\}$ ($0 < r < 1$).
- `Papers.«arxiv-2403.16255».eq_const_mul_of_nevanlinna_eqOn_norm_unitCircle_and_seq_tangentCircle`:
  Remark 2.15 after Corollary 2.14 (`ll. 584–587`), extending to the Nevanlinna class along an
  injective sequence in $\{z \in \mathbb{C} : |z - r| = 1 - r\} \setminus \{1\}$ accumulating at
  an interior point of `Metric.ball (0 : ℂ) 1`.

## Source correspondence

- `phase_mar27.tex`, Theorem 2.13 (`\label{thm:halfp}`,
  lines 526–574): `eq_const_mul_of_inRightHalfPlaneHardyOne_eqOn_norm` and
  `eq_const_mul_of_eqOn_norm_imagAxis_and_one_add_imagAxis`.
- `phase_mar27.tex`, Corollary 2.14 (`\label{cor:fin}`,
  lines 578–582): `eq_const_mul_of_eqOn_norm_unitCircle_and_tangentCircle` and
  `eq_const_mul_of_eqOn_norm_unitCircle_and_closed_tangentCircle`.
- `phase_mar27.tex`, Remark 2.15 (lines 584–587):
  `eq_const_mul_of_nevanlinna_eqOn_norm_unitCircle_and_seq_tangentCircle`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2403_16255

section MainTheorems

private lemma convex_halfSpace_re_gt (a : ℝ) : Convex ℝ {ζ : ℂ | a < ζ.re} := by
  intro x hx y hy u v hu hv huv
  change a < x.re at hx; change a < y.re at hy; change a < (u • x + v • y).re
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_add] at huv; subst huv; linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have h1 : a * (u + v) < u * x.re + v * y.re := by
      nlinarith [mul_pos hu_pos (sub_pos.mpr hx), mul_nonneg hv (sub_pos.mpr hy).le]
    rwa [huv, mul_one] at h1

private lemma convex_halfSpace_re_lt (b : ℝ) : Convex ℝ {ζ : ℂ | ζ.re < b} := by
  intro x hx y hy u v hu hv huv
  change x.re < b at hx; change y.re < b at hy; change (u • x + v • y).re < b
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
  by_cases hu0 : u = 0
  · subst hu0; simp only [zero_add] at huv; subst huv; linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have h1 : u * x.re + v * y.re < b * (u + v) := by
      nlinarith [mul_pos hu_pos (sub_pos.mpr hx), mul_nonneg hv (sub_pos.mpr hy).le]
    rwa [huv, mul_one] at h1

private lemma one_sub_conj_mul_ne_zero {α w : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) : 1 - starRingEnd ℂ α * w ≠ 0 := by
  intro h0
  have h1 : ‖starRingEnd ℂ α * w‖ = 1 := by
    have := sub_eq_zero.mp h0; rw [← this, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  have hlt : ‖α‖ * ‖w‖ < 1 := by
    have hα' : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
    have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    nlinarith [norm_nonneg α, norm_nonneg w]
  linarith

private lemma mem_ball_of_mem_tangentCircle {r : ℝ} (hr0 : 0 < r) {z : ℂ}
    (hz : z ∈ Metric.sphere (r : ℂ) (1 - r) \ {(1 : ℂ)}) :
    z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff]
  have h1 : ‖z - (r : ℂ)‖ = 1 - r := mem_sphere_iff_norm.mp hz.1
  have htri : ‖z‖ ≤ ‖z - (r : ℂ)‖ + ‖(r : ℂ)‖ := by
    simpa using norm_add_le (z - (r : ℂ)) (r : ℂ)
  rw [h1, Complex.norm_real, Real.norm_of_nonneg hr0.le] at htri
  rcases lt_or_eq_of_le htri with hlt | heq1
  · linarith
  · exfalso; apply hz.2; rw [Set.mem_singleton_iff]
    have hz1 : ‖z‖ = 1 := by linarith
    have hsq : ‖z - (r : ℂ)‖ ^ 2 = (1 - r) ^ 2 := by rw [h1]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
    have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz1, one_pow]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero] at hsq
    have hzre : z.re = 1 := by nlinarith
    have hzim : z.im = 0 := by nlinarith
    apply Complex.ext <;> simp [hzre, hzim]

private lemma psiOmegaAlpha_mem_tangentCircle {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {w : ℂ}
    (hw : w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}) :
    psiOmegaAlpha 1 (((2 * r - 1 : ℝ) : ℂ)) w ∈ Metric.sphere (r : ℂ) (1 - r) \ {(1 : ℂ)} := by
  let α : ℂ := ((2 * r - 1 : ℝ) : ℂ)
  have hα_ball : α ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp [α]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_of_mem_sphere_neg_half hw
  obtain ⟨hre, hw1⟩ := mem_sphere_neg_half_iff.mp hw
  have hden_ne : 1 - starRingEnd ℂ α * w ≠ 0 :=
    one_sub_conj_mul_ne_zero hα_ball (Metric.ball_subset_closedBall hw_ball)
  refine ⟨?_, ?_⟩
  · rw [mem_sphere_iff_norm]
    have hdiff : psiOmegaAlpha 1 α w - (r : ℂ) =
        -((1 - r : ℝ) : ℂ) * (1 + ((2 * r + 1 : ℝ) : ℂ) * w) / (1 - starRingEnd ℂ α * w) := by
      rw [psiOmegaAlpha_apply, one_mul, div_sub' hden_ne]; congr 1
      dsimp [α]; simp only [Complex.conj_ofReal]; push_cast; ring
    have hnorm_eq : ‖1 + ((2 * r + 1 : ℝ) : ℂ) * w‖ = ‖1 - starRingEnd ℂ α * w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      dsimp [α]
      simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.mul_im, zero_add]
      linear_combination (8 * r) * hre
    rw [hdiff, norm_div, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), hnorm_eq,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hden_ne)]
  · intro h1
    rw [Set.mem_singleton_iff] at h1
    have hinv := congrArg (psiOmegaAlpha 1 α) h1
    rw [psiOmegaAlpha_one_involutive hα_ball (Metric.ball_subset_closedBall hw_ball)] at hinv
    have hp1 : psiOmegaAlpha 1 α 1 = -1 := by
      rw [psiOmegaAlpha_apply]; dsimp [α]; simp only [one_mul, mul_one, Complex.conj_ofReal]
      have hne : (1 : ℂ) - ((2 * r - 1 : ℝ) : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
      rw [div_eq_iff hne]; push_cast; ring
    exact hw1 (hinv.trans hp1)

/-- **Theorem 2.13** (`\label{thm:halfp}`, pure $H^1(\mathbb{C}_+)$ statement): if $f, g$ belong
to `InRightHalfPlaneHardyOne`, have equal canonical boundary moduli almost everywhere on the
imaginary axis $i\mathbb{R}$, and satisfy $|f(1 + iy)| = |g(1 + iy)|$ for all $y \in \mathbb{R}$,
then $f(s) = c \, g(s)$ on $\{s \in \mathbb{C} : \mathrm{Re}\,s > 0\}$ for a unimodular constant
$c \in \mathbb{C}$ (`c : Circle`). -/
theorem eq_const_mul_of_inRightHalfPlaneHardyOne_eqOn_norm
    {f g : ℂ → ℂ} (hf : InRightHalfPlaneHardyOne f) (hg : InRightHalfPlaneHardyOne g)
    (hbdry : ∀ᵐ y : ℝ, ‖hf.boundaryTrace y‖ = ‖hg.boundaryTrace y‖)
    (hline : ∀ y : ℝ, ‖f (1 + (y : ℂ) * Complex.I)‖ = ‖g (1 + (y : ℂ) * Complex.I)‖) :
    ∃ c : Circle, ∀ s ∈ {s : ℂ | 0 < s.re}, f s = (c : ℂ) * g s := by
  let F := hf.diskHardyOnePullback
  let G := hg.diskHardyOnePullback
  have hFG_bdry : ∀ᵐ ψ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ F : AddCircle (1 : ℝ) → ℂ) ψ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ G : AddCircle (1 : ℝ) → ℂ) ψ‖ :=
    ae_norm_boundaryLp_diskHardyOnePullback_eq hf hg hbdry
  let S : Set ℂ := Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}
  have hS_ball : S ⊆ Metric.ball (0 : ℂ) 1 := fun _ hw ↦ mem_ball_of_mem_sphere_neg_half hw
  have hFG_S : ∀ w ∈ S, ‖F w‖ = ‖G w‖ := by
    intro w hw
    rw [hf.diskHardyOnePullback_apply_of_mem (hS_ball hw),
      hg.diskHardyOnePullback_apply_of_mem (hS_ball hw), norm_mul, norm_mul,
      cayley_eq_one_add_im_of_mem_sphere_neg_half hw, hline]
  rcases exists_inner_reduction_diskHardyOne hS_ball hFG_bdry hFG_S with hzero |
    ⟨I₁, I₂, hI₁, hI₂, hI_S, hI_lift⟩
  · refine ⟨1, fun s hs ↦ ?_⟩
    let w := Complex.rightHalfPlaneCayleyInv 0 1 s
    have hw : w ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one hs)
    have h1w : (1 + w)⁻¹ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (inv_ne_zero (Complex.one_add_ne_zero_of_mem_ball hw))
    have hs_eq : Complex.rightHalfPlaneCayley 0 1 w = s := by
      dsimp [w]
      exact Complex.rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
        (by
          intro h0; have := congrArg Complex.re h0; simp at this
          linarith [show 0 < s.re from hs])
    obtain ⟨hFw, hGw⟩ := hzero w hw
    rw [hf.diskHardyOnePullback_apply_of_mem hw, hs_eq, mul_eq_zero] at hFw
    rw [hg.diskHardyOnePullback_apply_of_mem hw, hs_eq, mul_eq_zero] at hGw
    simp [hFw.resolve_left h1w, hGw.resolve_left h1w]
  · obtain ⟨c, hc⟩ := exists_circle_mul_eq_of_eqOn_sphere_neg_half hI₁ hI₂ hI_S
    have hFG_eq := hI_lift c hc
    refine ⟨c, fun s hs ↦ ?_⟩
    let w := Complex.rightHalfPlaneCayleyInv 0 1 s
    have hw : w ∈ Metric.ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr (Complex.norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one hs)
    have h1w : (1 + w)⁻¹ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (inv_ne_zero (Complex.one_add_ne_zero_of_mem_ball hw))
    have hmul := hFG_eq w hw
    rw [hf.diskHardyOnePullback_apply_of_mem hw, hg.diskHardyOnePullback_apply_of_mem hw] at hmul
    have hs_eq : Complex.rightHalfPlaneCayley 0 1 w = s := by
      dsimp [w]
      exact Complex.rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
        (by
          intro h0; have := congrArg Complex.re h0; simp at this
          linarith [show 0 < s.re from hs])
    rw [hs_eq] at hmul
    exact mul_left_cancel₀ h1w (by linear_combination hmul)

/-- **Theorem 2.13** (`\label{thm:halfp}`, trace-paired statement): if $f, g \in H^1(\mathbb{C}_+)$
have equal boundary moduli almost everywhere on the imaginary axis $i\mathbb{R}$ and satisfy
$|f(1 + iy)| = |g(1 + iy)|$ for all $y \in \mathbb{R}$, then $f(s) = c \, g(s)$ on
$\{s \in \mathbb{C} : \mathrm{Re}\,s > 0\}$ for a unimodular constant $c \in \mathbb{C}$
(`c : Circle`). -/
theorem eq_const_mul_of_eqOn_norm_imagAxis_and_one_add_imagAxis
    {f : ℂ → ℂ} {f₀ : ℝ → ℂ} (hf : IsRightHalfPlaneHardyOne f f₀)
    {g : ℂ → ℂ} {g₀ : ℝ → ℂ} (hg : IsRightHalfPlaneHardyOne g g₀)
    (hbdry : ∀ᵐ y : ℝ, ‖f₀ y‖ = ‖g₀ y‖)
    (hline : ∀ y : ℝ, ‖f (1 + (y : ℂ) * Complex.I)‖ = ‖g (1 + (y : ℂ) * Complex.I)‖) :
    ∃ c : Circle, ∀ s ∈ {s : ℂ | 0 < s.re}, f s = (c : ℂ) * g s := by
  refine eq_const_mul_of_inRightHalfPlaneHardyOne_eqOn_norm
    hf.inRightHalfPlaneHardyOne hg.inRightHalfPlaneHardyOne ?_ hline
  filter_upwards [hf.boundaryTrace_ae_eq, hg.boundaryTrace_ae_eq, hbdry] with y h1 h2 h3
  rw [h1, h2, h3]

/-- **Corollary 2.14** (`\label{cor:fin}`): if $f, g \in H^1(\mathbb{D})$ have equal boundary moduli
`PolydiscHardyCore.unitCircleMeasure`-almost everywhere on $\mathbb{T}$ and satisfy
$\|f(z)\| = \|g(z)\|$ on $\{z \in \mathbb{C} : |z - r| = 1 - r\} \setminus \{1\}$ for some
$r \in (0, 1)$, then $f = c \, g$ on `Metric.ball (0 : ℂ) 1` for some unimodular constant
$c \in \mathbb{C}$ (`c : Circle`). -/
theorem eq_const_mul_of_eqOn_norm_unitCircle_and_tangentCircle
    {f g : Complex.DiskHardySpace 1} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hcirc : ∀ z ∈ Metric.sphere (r : ℂ) (1 - r) \ {(1 : ℂ)}, ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z := by
  let C_r : Set ℂ := Metric.sphere (r : ℂ) (1 - r) \ {(1 : ℂ)}
  have hC_ball : C_r ⊆ Metric.ball (0 : ℂ) 1 := fun _ hz ↦ mem_ball_of_mem_tangentCircle hr0 hz
  rcases exists_inner_reduction_diskHardyOne hC_ball hbdry hcirc with hzero |
    ⟨I₁, I₂, hI₁, hI₂, hI_C, hI_lift⟩
  · exact ⟨1, fun z hz ↦ by obtain ⟨h1, h2⟩ := hzero z hz; simp [h1, h2]⟩
  · let α : ℂ := ((2 * r - 1 : ℝ) : ℂ)
    have hα_ball : α ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; dsimp [α]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    let J₁ : ℂ → ℂ := I₁ ∘ psiOmegaAlpha 1 α
    let J₂ : ℂ → ℂ := I₂ ∘ psiOmegaAlpha 1 α
    have hJ₁ : Complex.IsInnerFunction J₁ :=
      hI₁.comp (isInnerFunction_psiOmegaAlpha (by simp) hα_ball)
    have hJ₂ : Complex.IsInnerFunction J₂ :=
      hI₂.comp (isInnerFunction_psiOmegaAlpha (by simp) hα_ball)
    have hJ_S : ∀ w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}, ‖J₁ w‖ = ‖J₂ w‖ :=
      fun w hw ↦ hI_C _ (psiOmegaAlpha_mem_tangentCircle hr0 hr1 hw)
    obtain ⟨c, hc⟩ := exists_circle_mul_eq_of_eqOn_sphere_neg_half hJ₁ hJ₂ hJ_S
    refine ⟨c, hI_lift c fun z hz ↦ ?_⟩
    let w := psiOmegaAlpha 1 α z
    have hw : w ∈ Metric.ball (0 : ℂ) 1 := mapsTo_psiOmegaAlpha_ball (by simp) hα_ball hz
    have h1 := hc w hw
    dsimp only [J₁, J₂, w, Function.comp_apply] at h1
    rwa [psiOmegaAlpha_one_involutive hα_ball (ball_subset_closedBall hz)] at h1

/-- **Corollary 2.14** (full-circle formulation): variant of
`eq_const_mul_of_eqOn_norm_unitCircle_and_tangentCircle` assuming `‖f z‖ = ‖g z‖` for all
`z ∈ Metric.sphere (r : ℂ) (1 - r)`. -/
theorem eq_const_mul_of_eqOn_norm_unitCircle_and_closed_tangentCircle
    {f g : Complex.DiskHardySpace 1} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ f : AddCircle (1 : ℝ) → ℂ) θ‖ =
        ‖(@Complex.DiskHardySpace.boundaryLp 1 ⟨le_rfl⟩ g : AddCircle (1 : ℝ) → ℂ) θ‖)
    (hcirc : ∀ z ∈ Metric.sphere (r : ℂ) (1 - r), ‖f z‖ = ‖g z‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z :=
  eq_const_mul_of_eqOn_norm_unitCircle_and_tangentCircle hr0 hr1 hbdry
    fun z hz ↦ hcirc z hz.1

/-- **Remark 2.15** (after Corollary 2.14): if $f, g$ belong to the Nevanlinna class
`IsInNevanlinnaClass`, have equal boundary moduli `PolydiscHardyCore.unitCircleMeasure`-almost
everywhere on $\mathbb{T}$, and satisfy $\|f(u_n)\| = \|g(u_n)\|$ along a sequence of distinct
points $(u_n)$ in $\{z \in \mathbb{C} : |z - r| = 1 - r\} \setminus \{1\}$ ($r \in (0, 1)$)
accumulating at an interior point $z_0 \in B(0, 1)$ (`MapClusterPt z₀ atTop u`), then
$f = c \, g$ on `Metric.ball (0 : ℂ) 1` for some unimodular constant $c \in \mathbb{C}$
(`c : Circle`). -/
theorem eq_const_mul_of_nevanlinna_eqOn_norm_unitCircle_and_seq_tangentCircle
    {f g : ℂ → ℂ} (hf : IsInNevanlinnaClass f) (hg : IsInNevanlinnaClass g)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {u : ℕ → ℂ} (hu_mem : ∀ n : ℕ, u n ∈ Metric.sphere (r : ℂ) (1 - r) \ {(1 : ℂ)})
    (hu_inj : Function.Injective u)
    {z₀ : ℂ} (hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1) (hz₀_cl : MapClusterPt z₀ atTop u)
    (hbdry : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖hf.nevanlinnaBoundaryMap θ‖ = ‖hg.nevanlinnaBoundaryMap θ‖)
    (hseq : ∀ n : ℕ, ‖f (u n)‖ = ‖g (u n)‖) :
    ∃ c : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = (c : ℂ) * g z := by
  have hu_ball : ∀ n : ℕ, u n ∈ Metric.ball (0 : ℂ) 1 := fun n ↦
    mem_ball_of_mem_tangentCircle hr0 (hu_mem n)
  rcases exists_inner_reduction_nevanlinna hf hg (S := Set.range u)
    (by rintro _ ⟨n, rfl⟩; exact hu_ball n) hbdry
    (by rintro _ ⟨n, rfl⟩; exact hseq n) with hzero | ⟨I₁, I₂, hI₁, hI₂, hI_seq, hI_lift⟩
  · exact ⟨1, fun z hz ↦ by obtain ⟨h1, h2⟩ := hzero z hz; simp [h1, h2]⟩
  · let α : ℂ := ((2 * r - 1 : ℝ) : ℂ)
    have hα_ball : α ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; dsimp [α]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    let J₁ : ℂ → ℂ := I₁ ∘ psiOmegaAlpha 1 α
    let J₂ : ℂ → ℂ := I₂ ∘ psiOmegaAlpha 1 α
    have hJ₁ : Complex.IsInnerFunction J₁ :=
      hI₁.comp (isInnerFunction_psiOmegaAlpha (by simp) hα_ball)
    have hJ₂ : Complex.IsInnerFunction J₂ :=
      hI₂.comp (isInnerFunction_psiOmegaAlpha (by simp) hα_ball)
    -- Map `u n` to `v n ∈ sphere (-1/2) (1/2) \ {-1}` and then to `1 + y n * I`.
    let v : ℕ → ℂ := fun n ↦ psiOmegaAlpha 1 α (u n)
    have hv_mem : ∀ n : ℕ, v n ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)} := by
      intro n
      have hinv : psiOmegaAlpha 1 α (v n) = u n :=
        psiOmegaAlpha_one_involutive hα_ball (ball_subset_closedBall (hu_ball n))
      have hv_ball : v n ∈ Metric.ball (0 : ℂ) 1 :=
        mapsTo_psiOmegaAlpha_ball (by simp) hα_ball (hu_ball n)
      rw [mem_sphere_neg_half_iff]
      refine ⟨?_, fun hv1 ↦ ?_⟩
      · have hsph := mem_sphere_iff_norm.mp (hu_mem n).1
        rw [← hinv] at hsph
        have hden_ne : 1 - starRingEnd ℂ α * v n ≠ 0 :=
          one_sub_conj_mul_ne_zero hα_ball (ball_subset_closedBall hv_ball)
        have hdiff : psiOmegaAlpha 1 α (v n) - (r : ℂ) =
            -((1 - r : ℝ) : ℂ) * (1 + ((2 * r + 1 : ℝ) : ℂ) * v n) /
              (1 - starRingEnd ℂ α * v n) := by
          rw [psiOmegaAlpha_apply, one_mul, div_sub' hden_ne]; congr 1
          dsimp [α]; simp only [Complex.conj_ofReal]; push_cast; ring
        rw [hdiff, norm_div, norm_mul, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), div_eq_iff (norm_ne_zero_iff.mpr hden_ne),
          mul_left_cancel_iff_of_pos (sub_pos.mpr hr1)] at hsph
        have hsq : ‖1 + ((2 * r + 1 : ℝ) : ℂ) * v n‖ ^ 2 = ‖1 - starRingEnd ℂ α * v n‖ ^ 2 := by
          rw [hsph]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply] at hsq
        dsimp [α] at hsq
        simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.mul_im, zero_add] at hsq
        have h8r : (8 * r) * ((v n).re + ((v n).re ^ 2 + (v n).im ^ 2)) = 0 := by
          linear_combination hsq
        exact (mul_eq_zero.mp h8r).resolve_left (by positivity)
      · rw [hv1] at hinv
        have hp1 : psiOmegaAlpha 1 α (-1) = 1 := by
          rw [psiOmegaAlpha_apply]; dsimp [α]; simp only [one_mul, Complex.conj_ofReal]
          have hne : (1 : ℂ) - ((2 * r - 1 : ℝ) : ℂ) * (-1) ≠ 0 := by
            intro h0; have := congrArg Complex.re h0; simp at this; linarith
          rw [div_eq_iff hne]; push_cast; ring
        exact (hu_mem n).2 (Set.mem_singleton_iff.mpr (hinv.symm.trans hp1))
    have hv_inj : Function.Injective v := fun n m hnm ↦ hu_inj (by
      have h1 := congrArg (psiOmegaAlpha 1 α) hnm
      dsimp only [v] at h1
      rwa [psiOmegaAlpha_one_involutive hα_ball (ball_subset_closedBall (hu_ball n)),
        psiOmegaAlpha_one_involutive hα_ball (ball_subset_closedBall (hu_ball m))] at h1)
    let y : ℕ → ℝ := fun n ↦ (Complex.rightHalfPlaneCayley 0 1 (v n)).im
    have hy_inj : Function.Injective y := fun n m hnm ↦ hv_inj (by
      have h1 := cayley_eq_one_add_im_of_mem_sphere_neg_half (hv_mem n)
      have h2 := cayley_eq_one_add_im_of_mem_sphere_neg_half (hv_mem m)
      have hceq :
          Complex.rightHalfPlaneCayley 0 1 (v n) = Complex.rightHalfPlaneCayley 0 1 (v m) := by
        rw [h1, h2]; dsimp [y] at hnm; rw [hnm]
      have hinv := congrArg (Complex.rightHalfPlaneCayleyInv 0 1) hceq
      have hv_ne1 : ∀ k : ℕ, 1 + v k ≠ 0 := fun k ↦
        Complex.one_add_ne_zero_of_mem_ball (mem_ball_of_mem_sphere_neg_half (hv_mem k))
      rwa [Complex.rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero (hv_ne1 n),
        Complex.rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero (hv_ne1 m)] at hinv)
    -- Extract a convergent subsequence `u (φ k) → z₀`, hence `y (φ k) → y₀`.
    have hfreq : ∀ k : ℕ, ∃ n ≥ k, u n ∈ Metric.ball z₀ (1 / ((k : ℝ) + 1)) := fun k ↦
      Filter.frequently_atTop.mp
        ((mapClusterPt_iff_frequently.mp hz₀_cl) _ (Metric.ball_mem_nhds z₀ (by positivity))) k
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hfreq 0)) fun k prev ↦
      Classical.choose (hfreq (max (prev + 1) (k + 1)))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      have hspec := (Classical.choose_spec (hfreq (max (φ k + 1) (k + 1)))).1
      exact lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hspec)
    have huφ_lim : Tendsto (u ∘ φ) atTop (𝓝 z₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
      cases k with
      | zero => exact (mem_ball.mp (Classical.choose_spec (hfreq 0)).2).le
      | succ k =>
        have hspec := (Classical.choose_spec (hfreq (max (φ k + 1) (k + 1)))).2
        have hlt := mem_ball.mp hspec
        have hle : (1 : ℝ) / ((max (φ k + 1) (k + 1) : ℕ) + 1) ≤
            1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          gcongr
          exact Nat.cast_le.mpr (le_max_right _ _)
        exact hlt.le.trans hle
    let w₀ : ℂ := psiOmegaAlpha 1 α z₀
    have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 :=
      mapsTo_psiOmegaAlpha_ball (by simp) hα_ball hz₀_ball
    have hvφ_lim : Tendsto (v ∘ φ) atTop (𝓝 w₀) :=
      ((differentiableOn_psiOmegaAlpha_ball 1 hα_ball).continuousOn.continuousAt
        (isOpen_ball.mem_nhds hz₀_ball)).tendsto.comp huφ_lim
    let y₀ : ℝ := (Complex.rightHalfPlaneCayley 0 1 w₀).im
    have hyφ_lim : Tendsto (y ∘ φ) atTop (𝓝 y₀) :=
      (Complex.continuous_im.continuousAt.tendsto.comp
        ((Complex.analyticOnNhd_rightHalfPlaneCayley 0 1 w₀ hw₀_ball).continuousAt.tendsto)).comp
        hvφ_lim
    -- Analytic continuation along `1 + iℝ` via `D(ζ) = g₁(ζ) * g₁*(ζ) - g₂(ζ) * g₂*(ζ)`.
    let U₁ : Set ℂ := {ζ : ℂ | 0 < ζ.re ∧ ζ.re < 2}
    have hU₁_conn : IsPreconnected U₁ :=
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 2)).isPreconnected
    let g₁ : ℂ → ℂ := fun ζ ↦ J₁ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)
    let g₂ : ℂ → ℂ := fun ζ ↦ J₂ (Complex.rightHalfPlaneCayleyInv 0 1 ζ)
    let D : ℂ → ℂ := fun ζ ↦
      g₁ ζ * schwarzVertReflect 1 g₁ ζ - g₂ ζ * schwarzVertReflect 1 g₂ ζ
    have hD_an : AnalyticOnNhd ℂ D U₁ := by
      intro ζ hζ
      have hζ2 : ζ.re < 2 * (1 : ℝ) := by linarith [hζ.2]
      dsimp only [D]
      exact ((analyticOnNhd_comp_cayleyInv hJ₁ ζ hζ.1).mul
        (analyticOnNhd_schwarzVertReflect (a := 1) (analyticOnNhd_comp_cayleyInv hJ₁) ζ hζ2)).sub
        ((analyticOnNhd_comp_cayleyInv hJ₂ ζ hζ.1).mul
          (analyticOnNhd_schwarzVertReflect (a := 1) (analyticOnNhd_comp_cayleyInv hJ₂) ζ hζ2))
    have hD_zero_seq : ∀ k : ℕ, D (1 + (y (φ k) : ℂ) * Complex.I) = 0 := by
      intro k
      have hrefl : ∀ g_fn : ℂ → ℂ,
          schwarzVertReflect 1 g_fn (1 + (y (φ k) : ℂ) * Complex.I) =
            starRingEnd ℂ (g_fn (1 + (y (φ k) : ℂ) * Complex.I)) := by
        intro g_fn; rw [schwarzVertReflect_apply]
        congr 2; apply Complex.ext
        · simp; norm_num
        · simp
      dsimp only [D]; rw [hrefl g₁, hrefl g₂, sub_eq_zero, Complex.mul_conj, Complex.mul_conj]
      dsimp only [g₁, g₂]
      have hw_eq :
          Complex.rightHalfPlaneCayleyInv 0 1 (1 + (y (φ k) : ℂ) * Complex.I) = v (φ k) := by
        rw [← cayley_eq_one_add_im_of_mem_sphere_neg_half (hv_mem (φ k)),
          Complex.rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero
            (Complex.one_add_ne_zero_of_mem_ball (mem_ball_of_mem_sphere_neg_half (hv_mem (φ k))))]
      rw [hw_eq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hnorm_eq : ‖J₁ (v (φ k))‖ = ‖J₂ (v (φ k))‖ := by
        dsimp only [J₁, J₂, v, Function.comp_apply]
        rw [psiOmegaAlpha_one_involutive hα_ball (ball_subset_closedBall (hu_ball (φ k)))]
        exact hI_seq (u (φ k)) ⟨φ k, rfl⟩
      have hsq : ‖J₁ (v (φ k))‖ ^ 2 = ‖J₂ (v (φ k))‖ ^ 2 := congrArg (fun t : ℝ ↦ t ^ 2) hnorm_eq
      exact_mod_cast hsq
    have hfreq_D : ∃ᶠ ζ in 𝓝[≠] (1 + (y₀ : ℂ) * Complex.I), D ζ = 0 := by
      have hev_ne : ∀ᶠ k in atTop, y (φ k) ≠ y₀ := by
        by_cases hex : ∃ k₀ : ℕ, y (φ k₀) = y₀
        · obtain ⟨k₀, hk₀⟩ := hex
          filter_upwards [Filter.eventually_gt_atTop k₀] with k hk hky
          exact absurd (hφ_strict.injective (hy_inj (hky.trans hk₀.symm))) (Nat.ne_of_gt hk)
        · push Not at hex; exact Eventually.of_forall hex
      have hlim_nhds : Tendsto (fun k ↦ (1 : ℂ) + (y (φ k) : ℂ) * Complex.I)
          atTop (𝓝[≠] ((1 : ℂ) + (y₀ : ℂ) * Complex.I)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact tendsto_const_nhds.add
            ((Complex.continuous_ofReal.tendsto y₀).comp hyφ_lim |>.mul_const Complex.I)
        · filter_upwards [hev_ne] with k hk h0
          apply hk
          rw [Set.mem_singleton_iff] at h0
          have := congrArg Complex.im h0; simpa using this
      exact hlim_nhds.frequently (Eventually.of_forall hD_zero_seq).frequently
    have hD_all : ∀ ζ ∈ U₁, D ζ = 0 :=
      hD_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU₁_conn
        (⟨by simp, by simp⟩ : (1 + (y₀ : ℂ) * Complex.I) ∈ U₁) hfreq_D
    have hJ_S : ∀ w ∈ Metric.sphere (-1 / 2 : ℂ) (1 / 2) \ {(-1 : ℂ)}, ‖J₁ w‖ = ‖J₂ w‖ := by
      intro w hw
      let t : ℝ := (Complex.rightHalfPlaneCayley 0 1 w).im
      have h0 := hD_all (1 + (t : ℂ) * Complex.I) ⟨by simp, by simp⟩
      have hrefl : ∀ g_fn : ℂ → ℂ,
          schwarzVertReflect 1 g_fn (1 + (t : ℂ) * Complex.I) =
            starRingEnd ℂ (g_fn (1 + (t : ℂ) * Complex.I)) := by
        intro g_fn; rw [schwarzVertReflect_apply]
        congr 2; apply Complex.ext
        · simp; norm_num
        · simp
      dsimp only [D] at h0
      rw [hrefl g₁, hrefl g₂, sub_eq_zero, Complex.mul_conj, Complex.mul_conj] at h0
      dsimp only [g₁, g₂] at h0
      have hw_eq : Complex.rightHalfPlaneCayleyInv 0 1 (1 + (t : ℂ) * Complex.I) = w := by
        rw [← cayley_eq_one_add_im_of_mem_sphere_neg_half hw,
          Complex.rightHalfPlaneCayleyInv_rightHalfPlaneCayley one_ne_zero
            (Complex.one_add_ne_zero_of_mem_ball (mem_ball_of_mem_sphere_neg_half hw))]
      rw [hw_eq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h0
      have hsq : ‖J₁ w‖ ^ 2 = ‖J₂ w‖ ^ 2 := by exact_mod_cast h0
      nlinarith [norm_nonneg (J₁ w), norm_nonneg (J₂ w)]
    obtain ⟨c, hc⟩ := exists_circle_mul_eq_of_eqOn_sphere_neg_half hJ₁ hJ₂ hJ_S
    refine ⟨c, hI_lift c fun z hz ↦ ?_⟩
    let w := psiOmegaAlpha 1 α z
    have hw : w ∈ Metric.ball (0 : ℂ) 1 := mapsTo_psiOmegaAlpha_ball (by simp) hα_ball hz
    have h1 := hc w hw
    dsimp only [J₁, J₂, w, Function.comp_apply] at h1
    rwa [psiOmegaAlpha_one_involutive hα_ball (ball_subset_closedBall hz)] at h1

end MainTheorems

end Papers.arxiv_2403_16255

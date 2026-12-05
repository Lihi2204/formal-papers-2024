module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander G. Ramm, "On the Laplace
   transform", arXiv:2411.12932v1, https://arxiv.org/abs/2411.12932v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.Analysis.LaplaceTransform.BromwichRieszKernel
public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Norm

/-!
# Shared Definitions for "On the Laplace transform" (`arXiv:2411.12932`)

Defines the symmetric Bromwich partial integrals and inversion limits, a.e. vertical boundary
limits, decay conditions at infinity on right half-planes, hypothesis bundles for Theorem 1 and
Lemma 1, the inverse Fourier transform of Section 2(b), the $H^2(\mathbb{C}_+)$ vertical
$L^2$-boundedness conditions for Proposition 1, and the explicit test/counterexample functions
analyzed in the paper (`arXiv:2411.12932`), stated on the canonical unilateral Laplace transform
`LaplaceTransform.complexLaplace`.

## Main declarations

- `Papers.«arxiv-2411.12932».bromwichPartialIntegral`,
  `Papers.«arxiv-2411.12932».HasBromwichSeqLimit`,
  `Papers.«arxiv-2411.12932».HasBromwichLimit`: vertical Bromwich contour integrals and limits.
- `Papers.«arxiv-2411.12932».HasBoundaryLimitsAE`,
  `Papers.«arxiv-2411.12932».HasSeqDecayAtInfinity`,
  `Papers.«arxiv-2411.12932».HasUniformHalfPlaneDecay`,
  `Papers.«arxiv-2411.12932».Theorem1Hypotheses`,
  `Papers.«arxiv-2411.12932».LiteralTheorem1Hypotheses`,
  `Papers.«arxiv-2411.12932».Theorem1Conclusions`,
  `Papers.«arxiv-2411.12932».Lemma1Hypotheses`: hypothesis bundles for Theorem 1 and Lemma 1.
- `Papers.«arxiv-2411.12932».counterexampleFunc`, `Papers.«arxiv-2411.12932».exampleFunc`,
  `Papers.«arxiv-2411.12932».positiveWitnessFunc`: explicit analytic functions on right
  half-planes.
- `Papers.«arxiv-2411.12932».fourierBoundaryInv`, `Papers.«arxiv-2411.12932».HasHalfPlaneL2Bound`:
  Section 2(b) inverse Fourier transform and Section 2(d) vertical $L^2$ condition.

## Source correspondence

In `main.tex`:
- Section 1 (`\label{S:1}`, `\label{e1}`–`\label{e3}`): `LaplaceTransform.complexLaplace`,
  `bromwichPartialIntegral`, `HasBromwichSeqLimit`, `HasBoundaryLimitsAE`,
  `HasSeqDecayAtInfinity`, `HasUniformHalfPlaneDecay`, `Theorem1Hypotheses`,
  `LiteralTheorem1Hypotheses`, `Theorem1Conclusions`.
- Section 2(b) (`\label{e16}`–`\label{e17}`): `fourierBoundaryInv`.
- Section 2(c): `exampleFunc`, `Lemma1Hypotheses`.
- Section 2(d) (`\label{e25}`–`\label{e26}`): `HasHalfPlaneL2Bound`, `HasHalfPlaneL2BoundNonneg`.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_12932

noncomputable section

open Complex Filter MeasureTheory Set Topology

/-- Symmetric Bromwich partial integral along $\mathrm{Re}(q) = \sigma_0$ over $[-R, R]$:
$$\frac{1}{2\pi i} \int_{\sigma_0 - i R}^{\sigma_0 + i R} e^{q t} F(q)\,dq =
  \frac{1}{2\pi} \int_{-R}^{R} e^{(\sigma_0 + i s) t} F(\sigma_0 + i s)\,ds.$$ -/
def bromwichPartialIntegral (σ₀ : ℝ) (F : ℂ → ℂ) (R t : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ s in (-R)..R, Complex.exp (((σ₀ : ℂ) + (s : ℂ) * I) * (t : ℂ)) *
      F ((σ₀ : ℂ) + (s : ℂ) * I)

/-- Definitional unfolding lemma for `bromwichPartialIntegral`. -/
lemma bromwichPartialIntegral_def (σ₀ : ℝ) (F : ℂ → ℂ) (R t : ℝ) :
    bromwichPartialIntegral σ₀ F R t =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s in (-R)..R, Complex.exp (((σ₀ : ℂ) + (s : ℂ) * I) * (t : ℂ)) *
          F ((σ₀ : ℂ) + (s : ℂ) * I) := by
  rw [bromwichPartialIntegral]

/-- Sequential Bromwich limit condition $\lim_{n \to \infty}
\frac{1}{2\pi i} \int_{\sigma_0 - i n}^{\sigma_0 + i n} e^{q t} F(q)\,dq = f(t)$ for all
$t \in \mathbb{R}$. -/
def HasBromwichSeqLimit (σ₀ : ℝ) (F : ℂ → ℂ) (f : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, Tendsto (fun n : ℕ ↦ bromwichPartialIntegral σ₀ F (n : ℝ) t) atTop (𝓝 (f t))

/-- Unfolding characterization of `HasBromwichSeqLimit`. -/
@[simp]
lemma hasBromwichSeqLimit_iff {σ₀ : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ} :
    HasBromwichSeqLimit σ₀ F f ↔
      ∀ t : ℝ, Tendsto (fun n : ℕ ↦ bromwichPartialIntegral σ₀ F (n : ℝ) t) atTop (𝓝 (f t)) := by
  rw [HasBromwichSeqLimit]

/-- Continuous-parameter Bromwich limit condition $\lim_{R \to \infty}
\frac{1}{2\pi i} \int_{\sigma_0 - i R}^{\sigma_0 + i R} e^{q t} F(q)\,dq = f(t)$. -/
def HasBromwichLimit (σ₀ : ℝ) (F : ℂ → ℂ) (f : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, Tendsto (fun R : ℝ ↦ bromwichPartialIntegral σ₀ F R t) atTop (𝓝 (f t))

/-- Unfolding characterization of `HasBromwichLimit`. -/
@[simp]
lemma hasBromwichLimit_iff {σ₀ : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ} :
    HasBromwichLimit σ₀ F f ↔
      ∀ t : ℝ, Tendsto (fun R : ℝ ↦ bromwichPartialIntegral σ₀ F R t) atTop (𝓝 (f t)) := by
  rw [HasBromwichLimit]

/-- Continuous-parameter Bromwich convergence implies sequential Bromwich convergence. -/
lemma HasBromwichLimit.hasBromwichSeqLimit {σ₀ : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ}
    (h : HasBromwichLimit σ₀ F f) : HasBromwichSeqLimit σ₀ F f :=
  fun t ↦ (h t).comp tendsto_natCast_atTop_atTop

/-- Uniqueness of the sequential Bromwich limit. -/
lemma HasBromwichSeqLimit.eq {σ₀ : ℝ} {F : ℂ → ℂ} {f₁ f₂ : ℝ → ℂ}
    (h₁ : HasBromwichSeqLimit σ₀ F f₁) (h₂ : HasBromwichSeqLimit σ₀ F f₂) : f₁ = f₂ :=
  funext fun t ↦ tendsto_nhds_unique (h₁ t) (h₂ t)

/-- When `F` is vertically integrable along $\mathrm{Re}(q) = \sigma_0$, the Bromwich limit
exists everywhere and agrees with `bromwichHalfPlane σ₀ F`. -/
lemma hasBromwichLimit_bromwichHalfPlane_of_verticalIntegrable {σ₀ : ℝ} {F : ℂ → ℂ}
    (hF : Complex.VerticalIntegrable F σ₀) :
    HasBromwichLimit σ₀ F (bromwichHalfPlane σ₀ F) := by
  intro t
  have hint : Integrable (fun s : ℝ ↦
      Complex.exp (((σ₀ : ℂ) + (s : ℂ) * I) * (t : ℂ)) *
        F ((σ₀ : ℂ) + (s : ℂ) * I)) volume := by
    have hcont : Continuous fun s : ℝ ↦
        Complex.exp (((σ₀ : ℂ) + (s : ℂ) * I) * (t : ℂ)) := by fun_prop
    refine (hF.norm.const_mul (Real.exp (σ₀ * t))).mono'
      (hcont.aestronglyMeasurable.mul hF.aestronglyMeasurable) (Eventually.of_forall fun s ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (((σ₀ : ℂ) + (s : ℂ) * I) * (t : ℂ)).re = σ₀ * t := by simp
    rw [hre]
  have htend := MeasureTheory.intervalIntegral_tendsto_integral hint
    tendsto_neg_atTop_atBot tendsto_id
  have hmul := htend.const_mul (2 * (Real.pi : ℂ))⁻¹
  simpa only [bromwichPartialIntegral_def, bromwichHalfPlane_def, verticalLineIntegral_def,
    one_div, id_eq] using hmul

/-- When `F` is vertically integrable along $\mathrm{Re}(q) = \sigma_0$ and `HasBromwichSeqLimit`
holds for `f`, `f` equals `bromwichHalfPlane σ₀ F` pointwise. -/
lemma HasBromwichSeqLimit.eq_bromwichHalfPlane {σ₀ : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ}
    (hF : Complex.VerticalIntegrable F σ₀) (hf : HasBromwichSeqLimit σ₀ F f) :
    f = bromwichHalfPlane σ₀ F :=
  hf.eq (hasBromwichLimit_bromwichHalfPlane_of_verticalIntegrable hF).hasBromwichSeqLimit

/-- Almost-everywhere right-hand vertical boundary limit
$\lim_{\sigma \to \sigma_0^+} F(\sigma + i s) = F(\sigma_0 + i s)$ for a.e. $s \in \mathbb{R}$. -/
def HasBoundaryLimitsAE (σ₀ : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ᵐ s : ℝ ∂volume,
    Tendsto (fun σ : ℝ ↦ F ((σ : ℂ) + (s : ℂ) * I)) (𝓝[>] σ₀)
      (𝓝 (F ((σ₀ : ℂ) + (s : ℂ) * I)))

/-- Unfolding characterization of `HasBoundaryLimitsAE`. -/
@[simp]
lemma hasBoundaryLimitsAE_iff {σ₀ : ℝ} {F : ℂ → ℂ} :
    HasBoundaryLimitsAE σ₀ F ↔
      ∀ᵐ s : ℝ ∂volume,
        Tendsto (fun σ : ℝ ↦ F ((σ : ℂ) + (s : ℂ) * I)) (𝓝[>] σ₀)
          (𝓝 (F ((σ₀ : ℂ) + (s : ℂ) * I))) := by
  rw [HasBoundaryLimitsAE]

/-- Literal sequential decay condition (1) at infinity in the closed half-plane
$\mathrm{Re}(p) \ge \sigma_0$: there exists a sequence $|p_n| \to \infty$ with
$F(p_n) \to 0$. -/
def HasSeqDecayAtInfinity (σ₀ : ℝ) (F : ℂ → ℂ) : Prop :=
  ∃ p : ℕ → ℂ, (∀ n : ℕ, σ₀ ≤ (p n).re) ∧
    Tendsto (fun n ↦ ‖p n‖) atTop atTop ∧ Tendsto (fun n ↦ F (p n)) atTop (𝓝 0)

/-- Unfolding characterization of `HasSeqDecayAtInfinity`. -/
@[simp]
lemma hasSeqDecayAtInfinity_iff {σ₀ : ℝ} {F : ℂ → ℂ} :
    HasSeqDecayAtInfinity σ₀ F ↔
      ∃ p : ℕ → ℂ, (∀ n : ℕ, σ₀ ≤ (p n).re) ∧
        Tendsto (fun n ↦ ‖p n‖) atTop atTop ∧ Tendsto (fun n ↦ F (p n)) atTop (𝓝 0) := by
  rw [HasSeqDecayAtInfinity]

/-- Uniform decay $\lim_{|p| \to \infty,\, \mathrm{Re}(p) \ge \sigma_0} F(p) = 0$ on the closed
right half-plane. -/
def HasUniformHalfPlaneDecay (σ₀ : ℝ) (F : ℂ → ℂ) : Prop :=
  Tendsto F (cocompact ℂ ⊓ 𝓟 {p : ℂ | σ₀ ≤ p.re}) (𝓝 0)

/-- Unfolding characterization of `HasUniformHalfPlaneDecay`. -/
@[simp]
lemma hasUniformHalfPlaneDecay_iff {σ₀ : ℝ} {F : ℂ → ℂ} :
    HasUniformHalfPlaneDecay σ₀ F ↔
      Tendsto F (cocompact ℂ ⊓ 𝓟 {p : ℂ | σ₀ ≤ p.re}) (𝓝 0) := by
  rw [HasUniformHalfPlaneDecay]

/-- Uniform half-plane decay at infinity implies the sequential decay condition along any sequence
$p_n = \sigma_0 + n$. -/
lemma HasUniformHalfPlaneDecay.hasSeqDecayAtInfinity {σ₀ : ℝ} {F : ℂ → ℂ}
    (h : HasUniformHalfPlaneDecay σ₀ F) : HasSeqDecayAtInfinity σ₀ F := by
  let p : ℕ → ℂ := fun n ↦ ((σ₀ + (n : ℝ) : ℝ) : ℂ)
  have hlim : Tendsto (fun n : ℕ ↦ |σ₀ + (n : ℝ)|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  have hnorm : Tendsto (fun n ↦ ‖p n‖) atTop atTop :=
    hlim.congr fun n ↦ ((Complex.norm_real (σ₀ + (n : ℝ))).trans (Real.norm_eq_abs _)).symm
  rw [hasUniformHalfPlaneDecay_iff] at h
  refine ⟨p, fun n ↦ by simp [p], hnorm, h.comp (tendsto_inf.mpr ⟨?_, ?_⟩)⟩
  · rw [hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hnorm (C + 1)
    filter_upwards [eventually_ge_atTop N] with n hn hmem
    linarith [hN n hn, hC (p n) hmem]
  · simp only [tendsto_principal, eventually_atTop]
    exact ⟨0, fun n _ ↦ by simp [p]⟩

/-- Analyticity on the open right half-plane $\mathrm{Re}(p) > \sigma_0$ ($\sigma_0 \ge 0$),
almost-everywhere boundary limits along $\mathrm{Re}(p) = \sigma_0$, and uniform decay to $0$
at infinity in $\mathrm{Re}(p) \ge \sigma_0$. -/
def Theorem1Hypotheses (σ₀ : ℝ) (F : ℂ → ℂ) : Prop :=
  0 ≤ σ₀ ∧ AnalyticOnNhd ℂ F {p : ℂ | σ₀ < p.re} ∧
    HasBoundaryLimitsAE σ₀ F ∧ HasUniformHalfPlaneDecay σ₀ F

/-- Unfolding characterization of `Theorem1Hypotheses`. -/
@[simp]
lemma theorem1Hypotheses_iff {σ₀ : ℝ} {F : ℂ → ℂ} :
    Theorem1Hypotheses σ₀ F ↔
      0 ≤ σ₀ ∧ AnalyticOnNhd ℂ F {p : ℂ | σ₀ < p.re} ∧
        HasBoundaryLimitsAE σ₀ F ∧ HasUniformHalfPlaneDecay σ₀ F := by
  rw [Theorem1Hypotheses]

/-- Analyticity on the open right half-plane $\mathrm{Re}(p) > \sigma_0$ ($\sigma_0 \ge 0$),
almost-everywhere boundary limits along $\mathrm{Re}(p) = \sigma_0$, and sequential decay to $0$
along a sequence $|p_n| \to \infty$ in $\mathrm{Re}(p) \ge \sigma_0$. -/
def LiteralTheorem1Hypotheses (σ₀ : ℝ) (F : ℂ → ℂ) : Prop :=
  0 ≤ σ₀ ∧ AnalyticOnNhd ℂ F {p : ℂ | σ₀ < p.re} ∧
    HasBoundaryLimitsAE σ₀ F ∧ HasSeqDecayAtInfinity σ₀ F

/-- Unfolding characterization of `LiteralTheorem1Hypotheses`. -/
@[simp]
lemma literalTheorem1Hypotheses_iff {σ₀ : ℝ} {F : ℂ → ℂ} :
    LiteralTheorem1Hypotheses σ₀ F ↔
      0 ≤ σ₀ ∧ AnalyticOnNhd ℂ F {p : ℂ | σ₀ < p.re} ∧
        HasBoundaryLimitsAE σ₀ F ∧ HasSeqDecayAtInfinity σ₀ F := by
  rw [LiteralTheorem1Hypotheses]

/-- Uniform half-plane decay hypotheses imply the literal sequential decay hypotheses. -/
lemma Theorem1Hypotheses.toLiteral {σ₀ : ℝ} {F : ℂ → ℂ}
    (h : Theorem1Hypotheses σ₀ F) : LiteralTheorem1Hypotheses σ₀ F := by
  rw [theorem1Hypotheses_iff] at h
  rw [literalTheorem1Hypotheses_iff]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.hasSeqDecayAtInfinity⟩

/-- Representation of $F$ as the unilateral Laplace integral of $f$ on $\mathrm{Re}(p) > \sigma_0$
together with symmetric sequential Bromwich inversion along $\mathrm{Re}(q) = \sigma_0$. -/
def Theorem1Conclusions (σ₀ : ℝ) (F : ℂ → ℂ) (f : ℝ → ℂ) : Prop :=
  (∀ p : ℂ, σ₀ < p.re →
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) * f t) (Ioi 0) volume ∧
    F p = LaplaceTransform.complexLaplace f p) ∧
    HasBromwichSeqLimit σ₀ F f

/-- Unfolding characterization of `Theorem1Conclusions`. -/
@[simp]
lemma theorem1Conclusions_iff {σ₀ : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ} :
    Theorem1Conclusions σ₀ F f ↔
      (∀ p : ℂ, σ₀ < p.re →
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) * f t) (Ioi 0) volume ∧
        F p = LaplaceTransform.complexLaplace f p) ∧
        HasBromwichSeqLimit σ₀ F f := by
  rw [Theorem1Conclusions]

/-- Combined hypotheses at abscissa $\sigma_0 = 0$: analyticity, a.e. boundary limits, uniform
half-plane decay, $L^1$ integrability along $i\mathbb{R}$, and uniform decay
$|p|^b |F(p)| \to 0$ on $\mathrm{Re}(p) > 0$ for some $b > 1$. -/
def Lemma1Hypotheses (b : ℝ) (F : ℂ → ℂ) : Prop :=
  1 < b ∧ Theorem1Hypotheses 0 F ∧
    Integrable (fun s : ℝ ↦ F ((s : ℂ) * I)) volume ∧
    Tendsto (fun p : ℂ ↦ ‖p‖ ^ b * ‖F p‖) (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0)

/-- Unfolding characterization of `Lemma1Hypotheses`. -/
@[simp]
lemma lemma1Hypotheses_iff {b : ℝ} {F : ℂ → ℂ} :
    Lemma1Hypotheses b F ↔
      1 < b ∧ Theorem1Hypotheses 0 F ∧
        Integrable (fun s : ℝ ↦ F ((s : ℂ) * I)) volume ∧
        Tendsto (fun p : ℂ ↦ ‖p‖ ^ b * ‖F p‖)
          (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
  rw [Lemma1Hypotheses]

/-- Explicit analytic test function
$F_{\sigma_0}(p) = e^{(p - \sigma_0)^{-2}} (p - \sigma_0 + 1)^{-2}$
(extended by $0$ at $p = \sigma_0$) on $\mathrm{Re}(p) > \sigma_0$ with
$C^\infty \cap L^1 \cap L^2$ boundary trace and $O(|p|^{-2})$ decay at infinity. -/
def counterexampleFunc (σ₀ : ℝ) (p : ℂ) : ℂ :=
  if p = (σ₀ : ℂ) then 0 else Complex.exp (((p - (σ₀ : ℂ)) ^ 2)⁻¹) / (p - (σ₀ : ℂ) + 1) ^ 2

/-- Unfolding lemma for `counterexampleFunc`. -/
lemma counterexampleFunc_def (σ₀ : ℝ) (p : ℂ) :
    counterexampleFunc σ₀ p =
      if p = (σ₀ : ℂ) then 0
      else Complex.exp (((p - (σ₀ : ℂ)) ^ 2)⁻¹) / (p - (σ₀ : ℂ) + 1) ^ 2 := by
  rw [counterexampleFunc]

/-- Evaluation of `counterexampleFunc` away from `σ₀`. -/
lemma counterexampleFunc_of_ne {σ₀ : ℝ} {p : ℂ} (hp : p ≠ (σ₀ : ℂ)) :
    counterexampleFunc σ₀ p =
      Complex.exp (((p - (σ₀ : ℂ)) ^ 2)⁻¹) / (p - (σ₀ : ℂ) + 1) ^ 2 := by
  simp [counterexampleFunc_def, hp]

/-- Evaluation of `counterexampleFunc` at `σ₀`. -/
@[simp]
lemma counterexampleFunc_at_abscissa (σ₀ : ℝ) : counterexampleFunc σ₀ (σ₀ : ℂ) = 0 := by
  simp [counterexampleFunc_def]

/-- Explicit analytic test function $F(p) = \frac{1}{(1 + p) p^{1/4}}$ on the open right
half-plane $\mathrm{Re}(p) > 0$. -/
def exampleFunc (p : ℂ) : ℂ :=
  ((1 + p) * p ^ ((1 : ℂ) / 4))⁻¹

/-- Unfolding lemma for `exampleFunc`. -/
lemma exampleFunc_def (p : ℂ) :
    exampleFunc p = ((1 + p) * p ^ ((1 : ℂ) / 4))⁻¹ := by
  rw [exampleFunc]

/-- Explicit integrable witness function $F(p) = (p - \sigma_0 + 1)^{-2}$ on the closed right
half-plane $\mathrm{Re}(p) \ge \sigma_0$. -/
def positiveWitnessFunc (σ₀ : ℝ) (p : ℂ) : ℂ :=
  ((p - (σ₀ : ℂ) + 1) ^ 2)⁻¹

/-- Unfolding lemma for `positiveWitnessFunc`. -/
lemma positiveWitnessFunc_def (σ₀ : ℝ) (p : ℂ) :
    positiveWitnessFunc σ₀ p = ((p - (σ₀ : ℂ) + 1) ^ 2)⁻¹ := by
  rw [positiveWitnessFunc]

/-- Normalized inverse Fourier transform $f(t) = \frac{1}{2\pi} \int_{-\infty}^\infty
F(i s) e^{-i s t}\,ds$ of the vertical boundary trace along $i\mathbb{R}$. -/
def fourierBoundaryInv (F : ℂ → ℂ) (t : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ s : ℝ, F ((s : ℂ) * I) * Complex.exp (-((s : ℂ) * I) * (t : ℂ))

/-- Unfolding lemma for `fourierBoundaryInv`. -/
lemma fourierBoundaryInv_def (F : ℂ → ℂ) (t : ℝ) :
    fourierBoundaryInv F t =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s : ℝ, F ((s : ℂ) * I) * Complex.exp (-((s : ℂ) * I) * (t : ℂ)) := by
  rw [fourierBoundaryInv]

/-- Bridge expressing `fourierBoundaryInv` as the horizontal-time negation of
`bromwichHalfPlane 0 F`. -/
lemma fourierBoundaryInv_eq_bromwichHalfPlane_neg (F : ℂ → ℂ) (t : ℝ) :
    fourierBoundaryInv F t = bromwichHalfPlane 0 F (-t) := by
  rw [fourierBoundaryInv_def, bromwichHalfPlane_def, verticalLineIntegral_def, one_div]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [ofReal_zero, zero_add, ofReal_neg, mul_neg, neg_mul]
  ring

/-- Uniform vertical $L^2$-boundedness condition $\sup_{\sigma > 0} \int_{-\infty}^\infty
|F(\sigma + i s)|^2\,ds \le C$ on the open right half-plane $\mathrm{Re}(p) > 0$. -/
def HasHalfPlaneL2Bound (F : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ →
    Integrable (fun s : ℝ ↦ ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2) volume ∧
    ∫ s : ℝ, ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2 ≤ C

/-- Unfolding characterization of `HasHalfPlaneL2Bound`. -/
@[simp]
lemma hasHalfPlaneL2Bound_iff {F : ℂ → ℂ} {C : ℝ} :
    HasHalfPlaneL2Bound F C ↔
      ∀ σ : ℝ, 0 < σ →
        Integrable (fun s : ℝ ↦ ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2) volume ∧
        ∫ s : ℝ, ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2 ≤ C := by
  rw [HasHalfPlaneL2Bound]

/-- Uniform vertical $L^2$-boundedness condition including the boundary line $\sigma = 0$:
$\sup_{\sigma \ge 0} \int_{-\infty}^\infty |F(\sigma + i s)|^2\,ds \le C$. -/
def HasHalfPlaneL2BoundNonneg (F : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ σ : ℝ, 0 ≤ σ →
    Integrable (fun s : ℝ ↦ ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2) volume ∧
    ∫ s : ℝ, ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2 ≤ C

/-- Unfolding characterization of `HasHalfPlaneL2BoundNonneg`. -/
@[simp]
lemma hasHalfPlaneL2BoundNonneg_iff {F : ℂ → ℂ} {C : ℝ} :
    HasHalfPlaneL2BoundNonneg F C ↔
      ∀ σ : ℝ, 0 ≤ σ →
        Integrable (fun s : ℝ ↦ ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2) volume ∧
        ∫ s : ℝ, ‖F ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2 ≤ C := by
  rw [HasHalfPlaneL2BoundNonneg]

/-- `HasHalfPlaneL2BoundNonneg` implies `HasHalfPlaneL2Bound`. -/
lemma HasHalfPlaneL2BoundNonneg.toOpen {F : ℂ → ℂ} {C : ℝ}
    (h : HasHalfPlaneL2BoundNonneg F C) : HasHalfPlaneL2Bound F C := by
  rw [hasHalfPlaneL2BoundNonneg_iff] at h
  rw [hasHalfPlaneL2Bound_iff]
  exact fun σ hσ ↦ h σ hσ.le

end

end Papers.arxiv_2411_12932

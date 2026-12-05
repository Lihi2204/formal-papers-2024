module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Solvability of some integro-differential equations with the logarithmic Laplacian",
   arXiv:2406.16126, https://arxiv.org/abs/2406.16126. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_16126/README.md.
-/

public import PaperLib.Analysis.PDE.LogarithmicLaplacian.ConvolutionMultiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions, Logarithmic Laplacian Formulation, and Appendix Lemmas A1–A2

This module formalizes the foundational definitions, equations, regularity assumptions, and
Appendix auxiliary propositions of Vitali Vougalter and Vitaly Volpert, *Solvability of some
integro-differential equations with the logarithmic Laplacian* (`arXiv:2406.16126`).

## Main declarations

* `Papers.arxiv_2406_16126.Eucl`: Euclidean space $\mathbb{R}^d$ modeled as
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2406_16126.l2Pairing`, `Papers.arxiv_2406_16126.l2Pairing_eq_bochnerFourier`:
  the generalized $L^2(\mathbb{R}^d)$ pairing `(f₁, f₂)_{L^2(\mathbb{R}^d)}` (`(\ref{ip})`) and its
  exact agreement with `MeasureTheory.bochnerFourier` on plane-wave characters.
* `Papers.arxiv_2406_16126.resonantQuotientNorm`: the resonant-sphere logarithmic Fourier
  quotient norm $N_a$ (`(\ref{Na})`) and $N_{a,m}$ (`(\ref{Nam})`).
* `Papers.arxiv_2406_16126.OrthogonalityCond1D`,
  `Papers.arxiv_2406_16126.OrthogonalityCondHD`: the resonant-sphere orthogonality conditions
  (`(\ref{or1})`–`(\ref{or4})`) for $d = 1$ and $d \ge 2$.
* `Papers.arxiv_2406_16126.lemmaA1_one`, `Papers.arxiv_2406_16126.lemmaA1_high`: Lemma A1
  characterizing $N_a < \infty$ via resonant-sphere orthogonality in $d = 1$ and $d \ge 2$.
* `Papers.arxiv_2406_16126.lemmaA2_one`, `Papers.arxiv_2406_16126.lemmaA2_high`: Lemma A2
  establishing $L^\infty(\mathbb{R}^d)$ convergence of the logarithmic Fourier quotients and
  preservation of the contraction bound $(2\pi)^{d/2} N_a l \le 1 - \varepsilon$ in the limit.
* `Papers.arxiv_2406_16126.CaratheodoryLipschitzKernel`: Assumption 1 on the nonlinear
  Carathéodory–Lipschitz function $F : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$
  (`(\ref{ub1})`, `(\ref{lk1})`).
* `Papers.arxiv_2406_16126.InLogLaplacianDomain`,
  `Papers.arxiv_2406_16126.halfLogNegLaplacian`,
  `Papers.arxiv_2406_16126.IsAuxEquationSol`,
  `Papers.arxiv_2406_16126.IsIntegroDiffSol`: spectral realization of $\frac{1}{2}\ln(-\Delta)$
  (`(\ref{la})`, `(\ref{ess})`), the auxiliary equation (`(\ref{ae1})`), and the main stationary
  integro-differential equation (`(\ref{id1})`).

## Source correspondence

* `main.tex` (`arXiv:2406.16126`):
  * `(\ref{id1})`, `(\ref{la})`, `(\ref{ess})`: `InLogLaplacianDomain`, `halfLogNegLaplacian`,
    `IsIntegroDiffSol`
  * Assumption 1 (`(\ref{ub1})`, `(\ref{lk1})`): `CaratheodoryLipschitzKernel`
  * `(\ref{ae1})`, `(\ref{ip})`: `IsAuxEquationSol`, `l2Pairing`
  * `(\ref{ft})`, `(\ref{inf1})`, `(\ref{Na})`, `(\ref{Nam})`: `resonantQuotientNorm`
  * Lemma A1 (`(\ref{or1})`, `(\ref{or2})`): `OrthogonalityCond1D`, `OrthogonalityCondHD`,
    `lemmaA1_one`, `lemmaA1_high`
  * Lemma A2 (`(\ref{or3})`, `(\ref{or4})`, `(\ref{2rnabml0})`, `(\ref{Gmpaib})`,
    `(\ref{Gmpaibc})`, `(\ref{Nabeps})`): `lemmaA2_one`, `lemmaA2_high`

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_16126

open MeasureTheory PaperLib.MeasureTheory Real Set Filter Complex
open scoped ENNReal FourierTransform InnerProductSpace

/-! ### 1. Euclidean space $\mathbb{R}^d$ and generalized $L^2(\mathbb{R}^d)$ pairing -/

/-- Canonical carrier for $\mathbb{R}^d$ equipped with the Euclidean inner product and
Lebesgue measure. -/
abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- For every positive dimension `d` (`[NeZero d]`), `Eucl d` is a nontrivial normed space. -/
theorem nontrivial_eucl (d : ℕ) [NeZero d] : Nontrivial (Eucl d) := by
  have h0 : (0 : Fin d) ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  have hcard : 0 < Fintype.card (Fin d) := Finset.card_pos.mpr ⟨0, h0⟩
  rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
  simpa using hcard

/-- Generalized $L^2(\mathbb{R}^d)$ pairing
`(f₁, f₂)_{L^2(\mathbb{R}^d)} = ∫ x, f₁ x * star (f₂ x)` (`(\ref{ip})`), defined whenever
`f₁ ∈ L^1(\mathbb{R}^d; \mathbb{R})` and `f₂ ∈ L^\infty(\mathbb{R}^d; \mathbb{C})`. -/
def l2Pairing {d : ℕ} (f₁ : Eucl d → ℝ) (f₂ : Eucl d → ℂ) : ℂ :=
  ∫ x : Eucl d, (f₁ x : ℂ) * star (f₂ x)

/-- Definitional unfolding of `l2Pairing`. -/
theorem l2Pairing_def {d : ℕ} (f₁ : Eucl d → ℝ) (f₂ : Eucl d → ℂ) :
    l2Pairing f₁ f₂ = ∫ x : Eucl d, (f₁ x : ℂ) * star (f₂ x) := by
  unfold l2Pairing
  rfl

/-- Evaluation formula for `l2Pairing`. -/
@[simp, grind =]
theorem l2Pairing_apply {d : ℕ} (f₁ : Eucl d → ℝ) (f₂ : Eucl d → ℂ) :
    l2Pairing f₁ f₂ = ∫ x : Eucl d, (f₁ x : ℂ) * star (f₂ x) := by
  unfold l2Pairing
  rfl

/-- Pairing a real kernel `G : Eucl d → ℝ` with the normalized plane wave
`x ↦ exp (i ⟪x, p⟫) / (2π)^{d/2}` equals the angular-frequency Bochner–Fourier transform
`bochnerFourier (fun x ↦ (G x : ℂ)) p`. -/
theorem l2Pairing_eq_bochnerFourier {d : ℕ} (G : Eucl d → ℝ) (p : Eucl d) :
    l2Pairing G
      (fun x : Eucl d ↦
        Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) /
          (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) =
      bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p := by
  have hfinrank : Module.finrank ℝ (Eucl d) = d := finrank_euclideanSpace_fin
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [l2Pairing_def, bochnerFourier_def, hfinrank, Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp only [RCLike.star_def, map_div₀, ← Complex.exp_conj, Complex.conj_ofReal, smul_eq_mul,
    map_mul, Complex.conj_I]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.rpow_neg hpi_pos.le]
  have hexp_eq : ((2 * Real.pi) ^ (-((d : ℝ) / 2)) : ℝ) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    congr 1
    ring
  rw [hexp_eq, mul_comm (↑(G x) : ℂ), ← mul_assoc, mul_comm (Complex.exp _)]
  congr 2
  ring

/-! ### 2. Resonant-sphere quotient norm and orthogonality -/

/-- The resonant-sphere logarithmic Fourier quotient norm
`N_a = ‖\widehat{G}(p) / \ln(|p| / e^a)‖_{L^\infty(\mathbb{R}^d)}` (`(\ref{Na})`, `(\ref{Nam})`). -/
def resonantQuotientNorm {d : ℕ} (a : ℝ) (G : Eucl d → ℝ) : ℝ :=
  (eLpNorm (logSphereQuotient a G) ⊤ volume).toReal

/-- Definitional unfolding of `resonantQuotientNorm`. -/
theorem resonantQuotientNorm_def {d : ℕ} (a : ℝ) (G : Eucl d → ℝ) :
    resonantQuotientNorm a G = (eLpNorm (logSphereQuotient a G) ⊤ volume).toReal := by
  unfold resonantQuotientNorm
  rfl

/-- `resonantQuotientNorm a G` is always nonnegative. -/
theorem resonantQuotientNorm_nonneg {d : ℕ} (a : ℝ) (G : Eucl d → ℝ) :
    0 ≤ resonantQuotientNorm a G := by
  unfold resonantQuotientNorm
  exact ENNReal.toReal_nonneg

/-- When `eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤`, the extended `L^\infty` norm equals
`ENNReal.ofReal (resonantQuotientNorm a G)`. -/
theorem eLpNorm_logSphereQuotient_eq_ofReal {d : ℕ} {a : ℝ} {G : Eucl d → ℝ}
    (hlt : eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤) :
    eLpNorm (logSphereQuotient a G) ⊤ volume = ENNReal.ofReal (resonantQuotientNorm a G) := by
  unfold resonantQuotientNorm
  exact (ENNReal.ofReal_toReal hlt.ne).symm

/-- Resonant-sphere orthogonality conditions in dimension `d = 1` (`(\ref{or1})`, `(\ref{or3})`):
`(G(x), e^{\pm i e^a x} / \sqrt{2\pi})_{L^2(\mathbb{R})} = 0`. -/
def OrthogonalityCond1D (a : ℝ) (G : Eucl 1 → ℝ) : Prop :=
  l2Pairing G
      (fun x : Eucl 1 ↦
        Complex.exp (((Real.exp a * x 0 : ℝ) : ℂ) * Complex.I) /
          (Real.sqrt (2 * Real.pi) : ℂ)) = 0 ∧
    l2Pairing G
      (fun x : Eucl 1 ↦
        Complex.exp (((-Real.exp a * x 0 : ℝ) : ℂ) * Complex.I) /
          (Real.sqrt (2 * Real.pi) : ℂ)) = 0

/-- Resonant-sphere orthogonality conditions in dimension `d ≥ 2` (`(\ref{or2})`, `(\ref{or4})`):
`(G(x), e^{i \langle x, p\rangle} / (2\pi)^{d/2})_{L^2(\mathbb{R}^d)} = 0` for all
`p ∈ S_{e^a}^d`. -/
def OrthogonalityCondHD (d : ℕ) (a : ℝ) (G : Eucl d → ℝ) : Prop :=
  ∀ p ∈ Metric.sphere (0 : Eucl d) (Real.exp a),
    l2Pairing G
      (fun x : Eucl d ↦
        Complex.exp ((⟪x, p⟫_ℝ : ℂ) * Complex.I) /
          (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) : ℂ)) = 0

/-- In dimension `d = 1`, `OrthogonalityCond1D a G` is equivalent to vanishing of
`bochnerFourier G` on `Metric.sphere (0 : Eucl 1) (Real.exp a)`. -/
theorem orthogonalityCond1D_iff_sphere_zero (a : ℝ) (G : Eucl 1 → ℝ) :
    OrthogonalityCond1D a G ↔
      ∀ p ∈ Metric.sphere (0 : Eucl 1) (Real.exp a),
        bochnerFourier (fun x : Eucl 1 ↦ (G x : ℂ)) p = 0 := by
  have hsqrt : (Real.sqrt (2 * Real.pi) : ℂ) = (((2 * Real.pi) ^ ((1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) := by
    congr 1
    rw [Nat.cast_one, Real.sqrt_eq_rpow]
  have hpos_pair :
      l2Pairing G
        (fun x : Eucl 1 ↦
          Complex.exp (((Real.exp a * x 0 : ℝ) : ℂ) * Complex.I) /
            (Real.sqrt (2 * Real.pi) : ℂ)) =
      bochnerFourier (fun x : Eucl 1 ↦ (G x : ℂ)) (EuclideanSpace.single 0 (Real.exp a)) := by
    rw [← l2Pairing_eq_bochnerFourier]
    congr 1
    ext x
    rw [hsqrt]
    congr 2
    have hinner : ⟪x, EuclideanSpace.single 0 (Real.exp a)⟫_ℝ = Real.exp a * x 0 := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hinner]
  have hneg_pair :
      l2Pairing G
        (fun x : Eucl 1 ↦
          Complex.exp (((-Real.exp a * x 0 : ℝ) : ℂ) * Complex.I) /
            (Real.sqrt (2 * Real.pi) : ℂ)) =
      bochnerFourier (fun x : Eucl 1 ↦ (G x : ℂ)) (EuclideanSpace.single 0 (-Real.exp a)) := by
    rw [← l2Pairing_eq_bochnerFourier]
    congr 1
    ext x
    rw [hsqrt]
    congr 2
    have hinner : ⟪x, EuclideanSpace.single 0 (-Real.exp a)⟫_ℝ = -Real.exp a * x 0 := by
      rw [EuclideanSpace.inner_single_right]
      simp
    rw [hinner]
  rw [OrthogonalityCond1D, hpos_pair, hneg_pair]
  constructor
  · rintro ⟨hpos, hneg⟩ p hp
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hp
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs] at hp
    have hsq : p 0 ^ 2 = (Real.exp a) ^ 2 := by
      calc p 0 ^ 2 = (Real.sqrt (p 0 ^ 2)) ^ 2 := (Real.sq_sqrt (sq_nonneg _)).symm
        _ = (Real.exp a) ^ 2 := by rw [hp]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp0 | hp0
    · have hp_eq : p = EuclideanSpace.single 0 (Real.exp a) := by
        ext i
        fin_cases i
        simpa using hp0
      rwa [hp_eq]
    · have hp_eq : p = EuclideanSpace.single 0 (-Real.exp a) := by
        ext i
        fin_cases i
        simpa using hp0
      rwa [hp_eq]
  · intro hall
    refine ⟨hall _ ?_, hall _ ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq (Real.exp_pos a).le]
    · rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq (Real.exp_pos a).le]

/-- In any dimension `d`, `OrthogonalityCondHD d a G` is equivalent to vanishing of
`bochnerFourier G` on `Metric.sphere (0 : Eucl d) (Real.exp a)`. -/
theorem orthogonalityCondHD_iff_sphere_zero (d : ℕ) (a : ℝ) (G : Eucl d → ℝ) :
    OrthogonalityCondHD d a G ↔
      ∀ p ∈ Metric.sphere (0 : Eucl d) (Real.exp a),
        bochnerFourier (fun x : Eucl d ↦ (G x : ℂ)) p = 0 := by
  simp only [OrthogonalityCondHD, l2Pairing_eq_bochnerFourier]

/-! ### 3. Appendix Lemma A1 and Lemma A2 (`Section 4`) -/

/-- **Lemma A1 (a) (`d = 1`)**: for `G ∈ L^1(\mathbb{R})` with `x ↦ G x • x ∈ L^1(\mathbb{R})`,
`eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤` (`N_a < \infty`) if and only if the orthogonality
relations `OrthogonalityCond1D a G` (`(\ref{or1})`) hold. -/
theorem lemmaA1_one {a : ℝ} {G : Eucl 1 → ℝ}
    (hG : Integrable G volume) (hxG : Integrable (fun x : Eucl 1 ↦ G x • x) volume) :
    eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ ↔ OrthogonalityCond1D a G := by
  have : Nontrivial (Eucl 1) := nontrivial_eucl 1
  rw [eLpNorm_logSphereQuotient_lt_top_iff hG hxG, orthogonalityCond1D_iff_sphere_zero]

/-- **Lemma A1 (b) (`d ≥ 2`)**: for `d ≥ 2` and `G ∈ L^1(\mathbb{R}^d)` with
`x ↦ G x • x ∈ L^1(\mathbb{R}^d)`, `eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤` (`N_a < \infty`)
if and only if the orthogonality conditions `OrthogonalityCondHD d a G` (`(\ref{or2})`) hold. -/
theorem lemmaA1_high {d : ℕ} (hd : 2 ≤ d) {a : ℝ} {G : Eucl d → ℝ}
    (hG : Integrable G volume) (hxG : Integrable (fun x : Eucl d ↦ G x • x) volume) :
    eLpNorm (logSphereQuotient a G) ⊤ volume < ⊤ ↔ OrthogonalityCondHD d a G := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Eucl d) := nontrivial_eucl d
  rw [eLpNorm_logSphereQuotient_lt_top_iff hG hxG, orthogonalityCondHD_iff_sphere_zero]

/-- **Lemma A2 (a) (`d = 1`)**: if `G_m, G ∈ L^1(\mathbb{R})` with integrable first moments
converge in `L^1` together with their first moments, satisfy `OrthogonalityCond1D a (G_m m)`
(`(\ref{or3})`), and obey `(2π)^{1/2} N_{a,m} l ≤ 1 - ε` (`(\ref{2rnabml0})`), then
`logSphereQuotient a (G_m m) → logSphereQuotient a G` in `L^\infty`,
`N_{a,m} → N_a` (`(\ref{Gmpaibc})`), and `(2π)^{1/2} N_a l ≤ 1 - ε` (`(\ref{Nabeps})`). -/
theorem lemmaA2_one {a l ε : ℝ}
    {G_m : ℕ → Eucl 1 → ℝ} {G : Eucl 1 → ℝ}
    (hGm : ∀ m, Integrable (G_m m) volume)
    (hxGm : ∀ m, Integrable (fun x : Eucl 1 ↦ G_m m x • x) volume)
    (hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x - G x) 1 volume)
      Filter.atTop (nhds 0))
    (hxconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x • x - G x • x) 1 volume)
      Filter.atTop (nhds 0))
    (horth : ∀ m, OrthogonalityCond1D a (G_m m))
    (hcontr : ∀ m,
      (2 * Real.pi) ^ ((1 : ℝ) / 2) * resonantQuotientNorm a (G_m m) * l ≤ 1 - ε) :
    Filter.Tendsto
        (fun m ↦ eLpNorm (fun p ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p)
          ⊤ volume)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m ↦ resonantQuotientNorm a (G_m m))
        Filter.atTop (nhds (resonantQuotientNorm a G)) ∧
      (2 * Real.pi) ^ ((1 : ℝ) / 2) * resonantQuotientNorm a G * l ≤ 1 - ε := by
  have : Nontrivial (Eucl 1) := nontrivial_eucl 1
  have hsphere : ∀ m, ∀ p ∈ Metric.sphere (0 : Eucl 1) (Real.exp a),
      bochnerFourier (fun x : Eucl 1 ↦ (G_m m x : ℂ)) p = 0 := fun m ↦
    (orthogonalityCond1D_iff_sphere_zero a (G_m m)).mp (horth m)
  refine ⟨tendsto_eLpNorm_logSphereQuotient_sub hGm hxGm hconv hxconv hsphere,
    tendsto_toReal_eLpNorm_logSphereQuotient hGm hxGm hconv hxconv hsphere, ?_⟩
  have hlim : Filter.Tendsto
      (fun m ↦ (2 * Real.pi) ^ ((1 : ℝ) / 2) * resonantQuotientNorm a (G_m m) * l)
      Filter.atTop
      (nhds ((2 * Real.pi) ^ ((1 : ℝ) / 2) * resonantQuotientNorm a G * l)) :=
    ((tendsto_toReal_eLpNorm_logSphereQuotient hGm hxGm hconv hxconv hsphere).const_mul
      _).mul_const l
  exact le_of_tendsto' hlim hcontr

/-- **Lemma A2 (b) (`d ≥ 2`)**: if `G_m, G ∈ L^1(\mathbb{R}^d)` (`d ≥ 2`) with integrable first
moments converge in `L^1` together with their first moments, satisfy
`OrthogonalityCondHD d a (G_m m)` (`(\ref{or4})`), and obey `(2π)^{d/2} N_{a,m} l ≤ 1 - ε`
(`(\ref{2rnabml0})`), then `logSphereQuotient a (G_m m) → logSphereQuotient a G` in `L^\infty`,
`N_{a,m} → N_a` (`(\ref{Gmpaibc})`), and `(2π)^{d/2} N_a l ≤ 1 - ε` (`(\ref{Nabeps})`). -/
theorem lemmaA2_high {d : ℕ} (hd : 2 ≤ d) {a l ε : ℝ}
    {G_m : ℕ → Eucl d → ℝ} {G : Eucl d → ℝ}
    (hGm : ∀ m, Integrable (G_m m) volume)
    (hxGm : ∀ m, Integrable (fun x : Eucl d ↦ G_m m x • x) volume)
    (hconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x - G x) 1 volume)
      Filter.atTop (nhds 0))
    (hxconv : Filter.Tendsto (fun m ↦ eLpNorm (fun x ↦ G_m m x • x - G x • x) 1 volume)
      Filter.atTop (nhds 0))
    (horth : ∀ m, OrthogonalityCondHD d a (G_m m))
    (hcontr : ∀ m,
      (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a (G_m m) * l ≤ 1 - ε) :
    Filter.Tendsto
        (fun m ↦ eLpNorm (fun p ↦ logSphereQuotient a (G_m m) p - logSphereQuotient a G p)
          ⊤ volume)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun m ↦ resonantQuotientNorm a (G_m m))
        Filter.atTop (nhds (resonantQuotientNorm a G)) ∧
      (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l ≤ 1 - ε := by
  have : NeZero d := ⟨by omega⟩
  have : Nontrivial (Eucl d) := nontrivial_eucl d
  have hsphere : ∀ m, ∀ p ∈ Metric.sphere (0 : Eucl d) (Real.exp a),
      bochnerFourier (fun x : Eucl d ↦ (G_m m x : ℂ)) p = 0 := fun m ↦
    (orthogonalityCondHD_iff_sphere_zero d a (G_m m)).mp (horth m)
  refine ⟨tendsto_eLpNorm_logSphereQuotient_sub hGm hxGm hconv hxconv hsphere,
    tendsto_toReal_eLpNorm_logSphereQuotient hGm hxGm hconv hxconv hsphere, ?_⟩
  have hlim : Filter.Tendsto
      (fun m ↦ (2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a (G_m m) * l)
      Filter.atTop
      (nhds ((2 * Real.pi) ^ ((d : ℝ) / 2) * resonantQuotientNorm a G * l)) :=
    ((tendsto_toReal_eLpNorm_logSphereQuotient hGm hxGm hconv hxconv hsphere).const_mul
      _).mul_const l
  exact le_of_tendsto' hlim hcontr

/-! ### 4. Assumption 1 and the logarithmic Laplacian equations -/

/-- **Assumption 1**: regularity, linear-plus-$L^2$ growth (`(\ref{ub1})`), and global Lipschitz
continuity (`(\ref{lk1})`) of the nonlinear function `F : ℝ × Eucl d → ℝ` with constants
`k > 0`, `l > 0`, and nonnegative `h ∈ L^2(\mathbb{R}^d)`. -/
structure CaratheodoryLipschitzKernel (d : ℕ) (F : ℝ → Eucl d → ℝ)
    (k l : ℝ) (h : Eucl d → ℝ) : Prop where
  /-- Positivity of the linear growth constant `k > 0`. -/
  k_pos : 0 < k
  /-- Positivity of the Lipschitz constant `l > 0`. -/
  l_pos : 0 < l
  /-- Nonnegativity `h(x) ≥ 0` (`(\ref{ub1})`). -/
  h_nonneg : ∀ x : Eucl d, 0 ≤ h x
  /-- Square-integrability `h ∈ L^2(\mathbb{R}^d)` (`(\ref{ub1})`). -/
  h_memLp : MemLp h 2 volume
  /-- Carathéodory measurability in the spatial variable `x` for every `u ∈ ℝ`. -/
  measurable_right : ∀ u : ℝ, Measurable (fun x : Eucl d ↦ F u x)
  /-- Linear-plus-$L^2$ upper bound `|F(u, x)| ≤ k |u| + h(x)` (`(\ref{ub1})`). -/
  growth_bound : ∀ (u : ℝ) (x : Eucl d), |F u x| ≤ k * |u| + h x
  /-- Global Lipschitz condition `|F(u₁, x) - F(u₂, x)| ≤ l |u₁ - u₂|` (`(\ref{lk1})`). -/
  lipschitz_bound : ∀ (u₁ u₂ : ℝ) (x : Eucl d), |F u₁ x - F u₂ x| ≤ l * |u₁ - u₂|

/-- Complexification embedding of `Lp ℝ 2 volume` into `Lp ℂ 2 volume`. -/
def ofRealLp {d : ℕ} (u : Lp ℝ 2 (volume : Measure (Eucl d))) :
    Lp ℂ 2 (volume : Measure (Eucl d)) :=
  (Complex.ofRealCLM.compLpL 2 volume) u

/-- Definitional unfolding of `ofRealLp`. -/
theorem ofRealLp_def {d : ℕ} (u : Lp ℝ 2 (volume : Measure (Eucl d))) :
    ofRealLp u = (Complex.ofRealCLM.compLpL 2 volume) u := by
  unfold ofRealLp
  rfl

/-- `ofRealLp` maps `0` to `0`. -/
@[simp, grind =]
theorem ofRealLp_zero {d : ℕ} :
    ofRealLp (0 : Lp ℝ 2 (volume : Measure (Eucl d))) = 0 := by
  unfold ofRealLp
  exact map_zero _

/-- `ofRealLp` preserves subtraction. -/
@[simp, grind =]
theorem ofRealLp_sub {d : ℕ} (u v : Lp ℝ 2 (volume : Measure (Eucl d))) :
    ofRealLp (u - v) = ofRealLp u - ofRealLp v := by
  unfold ofRealLp
  exact map_sub _ u v

/-- `ofRealLp` is an `L^2` isometry: `‖ofRealLp u‖ = ‖u‖`. -/
@[simp, grind =]
theorem norm_ofRealLp {d : ℕ} (u : Lp ℝ 2 (volume : Measure (Eucl d))) :
    ‖ofRealLp u‖ = ‖u‖ := by
  have hae : eLpNorm (⇑(ofRealLp u)) 2 volume = eLpNorm (⇑u) 2 volume := by
    refine eLpNorm_congr_norm_ae (f := (⇑(ofRealLp u) : Eucl d → ℂ)) (g := (⇑u : Eucl d → ℝ))
      (Lp.aestronglyMeasurable (ofRealLp u)) (Lp.aestronglyMeasurable u) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL u] with x hx
    change ‖(⇑((Complex.ofRealCLM.compLpL 2 volume) u) : Eucl d → ℂ) x‖ = ‖u x‖
    rw [hx, Complex.ofRealCLM_apply]
    simp
  rw [Lp.norm_def, Lp.norm_def, hae]

/-- `ofRealLp` is injective. -/
theorem ofRealLp_injective {d : ℕ} : Function.Injective (ofRealLp (d := d)) := by
  intro u v huv
  apply Lp.ext_iff.mpr
  have h1 := Complex.ofRealCLM.coeFn_compLpL u
  have h2 := Complex.ofRealCLM.coeFn_compLpL v
  have h3 : (⇑(ofRealLp u) : Eucl d → ℂ) =ᵐ[volume] ⇑(ofRealLp v) :=
    Filter.EventuallyEq.of_eq
      (congrArg (fun f : Lp ℂ 2 (volume : Measure (Eucl d)) ↦ (f : Eucl d → ℂ)) huv)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  change (⇑((Complex.ofRealCLM.compLpL 2 volume) u) : Eucl d → ℂ) x =
    (⇑((Complex.ofRealCLM.compLpL 2 volume) v) : Eucl d → ℂ) x at hx3
  rw [hx1, hx2, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply] at hx3
  exact Complex.ofReal_injective hx3

/-- Spectral domain of the logarithmic Laplacian operator $\frac{1}{2}\ln(-\Delta)$ on
$L^2(\mathbb{R}^d)$: those `u ∈ Lp ℝ 2 volume` for which the Fourier multiplier
`p ↦ (Real.log ‖p‖ : ℂ) * (bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) p` belongs to
`L^2(\mathbb{R}^d; \mathbb{C})`. -/
def InLogLaplacianDomain {d : ℕ} (u : Lp ℝ 2 (volume : Measure (Eucl d))) : Prop :=
  MemLp
    (fun p : Eucl d ↦
      (Real.log ‖p‖ : ℂ) *
        (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) p)
    2 volume

/-- Membership characterization of `InLogLaplacianDomain`. -/
@[simp, grind =]
theorem inLogLaplacianDomain_iff {d : ℕ} (u : Lp ℝ 2 (volume : Measure (Eucl d))) :
    InLogLaplacianDomain u ↔
      MemLp
        (fun p : Eucl d ↦
          (Real.log ‖p‖ : ℂ) *
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) p)
        2 volume := by
  unfold InLogLaplacianDomain
  rfl

/-- The operator $\frac{1}{2}\ln(-\Delta)$ defined via its Fourier symbol $\ln|p|$ (`(\ref{ess})`):
for `u ∈ InLogLaplacianDomain`, `halfLogNegLaplacian u` is the inverse Bochner–Plancherel image
of `p ↦ (Real.log ‖p‖ : ℂ) * (bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) p`. -/
def halfLogNegLaplacian {d : ℕ} (u : Lp ℝ 2 (volume : Measure (Eucl d))) :
    Lp ℂ 2 (volume : Measure (Eucl d)) :=
  let _ := Classical.dec (InLogLaplacianDomain u)
  if hu : InLogLaplacianDomain u then
    (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).symm
      (hu.toLp (fun p : Eucl d ↦
        (Real.log ‖p‖ : ℂ) *
          (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) p))
  else 0

/-- Fourier multiplier characterization of `halfLogNegLaplacian` on its domain:
`bochnerPlancherelEquiv (halfLogNegLaplacian u) p` agrees a.e. with
`Real.log ‖p‖ * bochnerPlancherelEquiv (ofRealLp u) p`. -/
theorem coeFn_bochnerPlancherelEquiv_halfLogNegLaplacian {d : ℕ}
    {u : Lp ℝ 2 (volume : Measure (Eucl d))} (hu : InLogLaplacianDomain u) :
    (⇑(Lp.bochnerPlancherelEquiv (Eucl d) ℂ (halfLogNegLaplacian u)) : Eucl d → ℂ) =ᵐ[volume]
      fun p : Eucl d ↦
        (Real.log ‖p‖ : ℂ) *
          (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) p := by
  have hdef : halfLogNegLaplacian u =
      (Lp.bochnerPlancherelEquiv (Eucl d) ℂ).symm
        (hu.toLp (fun p : Eucl d ↦
          (Real.log ‖p‖ : ℂ) *
            (Lp.bochnerPlancherelEquiv (Eucl d) ℂ (ofRealLp u)) p)) := by
    unfold halfLogNegLaplacian
    rw [dite_eq_left]
  rw [hdef, LinearIsometryEquiv.apply_symm_apply]
  exact hu.coeFn_toLp

/-- Auxiliary equation `(\ref{ae1})`:
`[\frac{1}{2}\ln(-\Delta)] u - a u = \int_{\mathbb{R}^d} G(x - y) F(v(y), y)\,dy` in
`L^2(\mathbb{R}^d)`. -/
def IsAuxEquationSol {d : ℕ} (a : ℝ) (G : Eucl d → ℝ) (hG : Integrable G volume)
    (nemytskii : Lp ℝ 2 (volume : Measure (Eucl d)) → Lp ℝ 2 (volume : Measure (Eucl d)))
    (v u : Lp ℝ 2 (volume : Measure (Eucl d))) : Prop :=
  InLogLaplacianDomain u ∧
    halfLogNegLaplacian u - (a : ℂ) • ofRealLp u =
      ofRealLp (realConvL2CLM G hG (nemytskii v))

/-- Unfolding equivalence for `IsAuxEquationSol`. -/
@[simp, grind =]
theorem isAuxEquationSol_iff {d : ℕ} (a : ℝ) (G : Eucl d → ℝ) (hG : Integrable G volume)
    (nemytskii : Lp ℝ 2 (volume : Measure (Eucl d)) → Lp ℝ 2 (volume : Measure (Eucl d)))
    (v u : Lp ℝ 2 (volume : Measure (Eucl d))) :
    IsAuxEquationSol a G hG nemytskii v u ↔
      InLogLaplacianDomain u ∧
        halfLogNegLaplacian u - (a : ℂ) • ofRealLp u =
          ofRealLp (realConvL2CLM G hG (nemytskii v)) := by
  unfold IsAuxEquationSol
  rfl

/-- Main stationary nonlinear integro-differential equation `(\ref{id1})` (and `(\ref{id1m})`):
`[-\frac{1}{2}\ln(-\Delta)] u + a u + \int_{\mathbb{R}^d} G(x - y) F(u(y), y)\,dy = 0` in
`L^2(\mathbb{R}^d)`. -/
def IsIntegroDiffSol {d : ℕ} (a : ℝ) (G : Eucl d → ℝ) (hG : Integrable G volume)
    (nemytskii : Lp ℝ 2 (volume : Measure (Eucl d)) → Lp ℝ 2 (volume : Measure (Eucl d)))
    (u : Lp ℝ 2 (volume : Measure (Eucl d))) : Prop :=
  InLogLaplacianDomain u ∧
    -halfLogNegLaplacian u + (a : ℂ) • ofRealLp u +
      ofRealLp (realConvL2CLM G hG (nemytskii u)) = 0

/-- Unfolding equivalence for `IsIntegroDiffSol`. -/
@[simp, grind =]
theorem isIntegroDiffSol_iff {d : ℕ} (a : ℝ) (G : Eucl d → ℝ) (hG : Integrable G volume)
    (nemytskii : Lp ℝ 2 (volume : Measure (Eucl d)) → Lp ℝ 2 (volume : Measure (Eucl d)))
    (u : Lp ℝ 2 (volume : Measure (Eucl d))) :
    IsIntegroDiffSol a G hG nemytskii u ↔
      InLogLaplacianDomain u ∧
        -halfLogNegLaplacian u + (a : ℂ) • ofRealLp u +
          ofRealLp (realConvL2CLM G hG (nemytskii u)) = 0 := by
  unfold IsIntegroDiffSol
  rfl

/-- `u` solves the stationary integro-differential equation `(\ref{id1})` if and only if `u` is a
fixed point of the auxiliary equation `(\ref{ae1})` (`IsAuxEquationSol a G hG nemytskii u u`). -/
theorem isIntegroDiffSol_iff_isAuxEquationSol_self {d : ℕ} (a : ℝ) (G : Eucl d → ℝ)
    (hG : Integrable G volume)
    (nemytskii : Lp ℝ 2 (volume : Measure (Eucl d)) → Lp ℝ 2 (volume : Measure (Eucl d)))
    (u : Lp ℝ 2 (volume : Measure (Eucl d))) :
    IsIntegroDiffSol a G hG nemytskii u ↔ IsAuxEquationSol a G hG nemytskii u u := by
  simp only [isIntegroDiffSol_iff, isAuxEquationSol_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    calc halfLogNegLaplacian u - (a : ℂ) • ofRealLp u
        = -(-halfLogNegLaplacian u + (a : ℂ) • ofRealLp u) := by abel
      _ = ofRealLp (realConvL2CLM G hG (nemytskii u)) := by
          rw [eq_neg_of_add_eq_zero_left h, neg_neg]
  · intro h
    rw [← h]
    abel

end Papers.arxiv_2406_16126

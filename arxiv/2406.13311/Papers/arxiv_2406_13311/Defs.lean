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

public import PaperLib.Analysis.HarmonicMapping.Convolution
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

import PaperLib.Analysis.HarmonicMapping.Lewy
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Definitions, Stable Harmonic Classes, and the
# $\Omega_{\mathcal{H}}^0(\lambda)$–$\Omega(\lambda)$ Association

This module formalizes Section 1 (definitions and Lemma 1.1) and Theorem 2.1 of Dash and Prajapat
(`arXiv:2406.13311v1`):

- Normalized planar harmonic classes $\mathcal{H}$ (`IsNormalizedHarmonic`) and $\mathcal{H}^0$
  (`IsNormalizedHarmonicZero`) on `Metric.ball (0 : ℂ) 1`, their canonical power-series
  decompositions (1.1) and (1.2), starlike and close-to-convex harmonic subclasses
  $\mathcal{S}^*_{\mathcal{H}}$, $\mathcal{S}^{*0}_{\mathcal{H}}$, $\mathcal{C}_{\mathcal{H}}$,
  $\mathcal{C}^0_{\mathcal{H}}$, and Ponnusamy et al.'s classes $C^2_{\mathcal{H}} \subseteq
  C^1_{\mathcal{H}}$.
- Subsection 1.1: stable analytic and stable harmonic univalence, convexity, starlikeness, and
  close-to-convexity on discs `Metric.ball (0 : ℂ) r`, together with Lemma 1.1 (`\label{l2}`,
  Hernández–Martín 2013) establishing the equivalence between stable harmonic and stable analytic
  univalence, convexity, and starlikeness.
- Definition 1.1 (`\label{d1}`): the harmonic subclass $\Omega_{\mathcal{H}}^0(\lambda)$
  (`InOmegaHarmonicZero`, `OmegaHarmonicZero`).
- Definition 1.2 (`\label{d2}`): the analytic subclass $\Omega(\lambda)$ (`InOmegaAnalytic`,
  `OmegaAnalytic`), its monotonicity $\Omega(\lambda_1) \subseteq \Omega(\lambda_2)$, and the cubic
  polynomial witness (1.3) $F(z) = z + \frac{\lambda}{2} z^2 + \frac{\lambda}{4} z^3 \in
  \Omega(\lambda)$.
- Theorem 2.1 (`\label{th1}`): $f = h + \overline{g} \in \Omega_{\mathcal{H}}^0(\lambda)$ if and
  only if $F_\zeta = h + \zeta g \in \Omega(\lambda)$ for every $|\zeta| = 1$.

## Main declarations

- `Papers.«arxiv-2406.13311».IsNormalizedHarmonic`,
  `Papers.«arxiv-2406.13311».IsNormalizedHarmonicZero`
- `Papers.«arxiv-2406.13311».IsStarlikeHarmonic`,
  `Papers.«arxiv-2406.13311».IsStarlikeHarmonicZero`,
  `Papers.«arxiv-2406.13311».IsCloseToConvexDomain`,
  `Papers.«arxiv-2406.13311».IsCloseToConvexHarmonic`,
  `Papers.«arxiv-2406.13311».IsCloseToConvexHarmonicZero`
- `Papers.«arxiv-2406.13311».analyticSlice`, `Papers.«arxiv-2406.13311».harmonicSlice`
- `Papers.«arxiv-2406.13311».IsStableAnalyticUnivalentOn`,
  `Papers.«arxiv-2406.13311».IsStableAnalyticConvexOn`,
  `Papers.«arxiv-2406.13311».IsStableAnalyticStarlikeOn`,
  `Papers.«arxiv-2406.13311».IsStableHarmonicUnivalentOn`,
  `Papers.«arxiv-2406.13311».IsStableHarmonicConvexOn`,
  `Papers.«arxiv-2406.13311».IsStableHarmonicStarlikeOn`
- `Papers.«arxiv-2406.13311».isStableHarmonicUnivalentOn_iff_isStableAnalyticUnivalentOn`,
  `Papers.«arxiv-2406.13311».isStableHarmonicConvexOn_iff_isStableAnalyticConvexOn`,
  `Papers.«arxiv-2406.13311».isStableHarmonicStarlikeOn_iff_isStableAnalyticStarlikeOn`
  (Lemma 1.1, `\label{l2}`)
- `Papers.«arxiv-2406.13311».InOmegaHarmonicZero`, `Papers.«arxiv-2406.13311».OmegaHarmonicZero`
  (Definition 1.1, `\label{d1}`)
- `Papers.«arxiv-2406.13311».InOmegaAnalytic`, `Papers.«arxiv-2406.13311».OmegaAnalytic`,
  `Papers.«arxiv-2406.13311».cubicOmegaWitness`,
  `Papers.«arxiv-2406.13311».inOmegaAnalytic_cubicOmegaWitness`
  (Definition 1.2, `\label{d2}`, and equation (1.3))
- `Papers.«arxiv-2406.13311».inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic`,
  `Papers.«arxiv-2406.13311».inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice`
  (Theorem 2.1, `\label{th1}`)
-/

public section

noncomputable section

namespace Papers.arxiv_2406_13311

open Complex Filter InnerProductSpace Metric Set Topology
open scoped ComplexConjugate

/-! ### Section 1: Normalized harmonic function classes $\mathcal{H}$ and $\mathcal{H}^0$ -/

/-- The class $\mathcal{H}$ of complex-valued harmonic functions on `Metric.ball (0 : ℂ) 1`
normalized by $f(0) = 0$ and $f_z(0) = 1$ (`main.tex:51-54`). -/
def IsNormalizedHarmonic (f : ℂ → ℂ) : Prop :=
  HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1

theorem isNormalizedHarmonic_def {f : ℂ → ℂ} :
    IsNormalizedHarmonic f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1 := Iff.rfl

@[simp, grind =]
theorem isNormalizedHarmonic_iff {f : ℂ → ℂ} :
    IsNormalizedHarmonic f ↔
      HarmonicOnNhd f (ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ planarWirtingerDeriv f 0 = 1 := Iff.rfl

theorem IsNormalizedHarmonic.harmonicOnNhd {f : ℂ → ℂ} (hf : IsNormalizedHarmonic f) :
    HarmonicOnNhd f (ball (0 : ℂ) 1) := hf.1

theorem IsNormalizedHarmonic.map_zero {f : ℂ → ℂ} (hf : IsNormalizedHarmonic f) :
    f 0 = 0 := hf.2.1

theorem IsNormalizedHarmonic.planarWirtingerDeriv_zero {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonic f) : planarWirtingerDeriv f 0 = 1 := hf.2.2

theorem IsNormalizedHarmonic.isNormalizedAnalytic_harmonicAnalyticPart {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonic f) : IsNormalizedAnalytic (harmonicAnalyticPart f) := by
  rw [isNormalizedAnalytic_iff]
  refine ⟨differentiableOn_harmonicAnalyticPart hf.harmonicOnNhd, ?_, ?_⟩
  · rw [harmonicAnalyticPart_zero, hf.map_zero]
  · rw [deriv_harmonicAnalyticPart hf.harmonicOnNhd (mem_ball_self one_pos),
      hf.planarWirtingerDeriv_zero]

/-- The subclass $\mathcal{H}^0 = \{f \in \mathcal{H} : f_{\bar z}(0) = 0\}$ on
`Metric.ball (0 : ℂ) 1` (`main.tex:55-58`). -/
def IsNormalizedHarmonicZero (f : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonic f ∧ planarWirtingerDerivBar f 0 = 0

theorem isNormalizedHarmonicZero_def {f : ℂ → ℂ} :
    IsNormalizedHarmonicZero f ↔ IsNormalizedHarmonic f ∧ planarWirtingerDerivBar f 0 = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isNormalizedHarmonicZero_iff {f : ℂ → ℂ} :
    IsNormalizedHarmonicZero f ↔ IsNormalizedHarmonic f ∧ planarWirtingerDerivBar f 0 = 0 :=
  Iff.rfl

theorem IsNormalizedHarmonicZero.isNormalizedHarmonic {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) : IsNormalizedHarmonic f := hf.1

theorem IsNormalizedHarmonicZero.planarWirtingerDerivBar_zero {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) : planarWirtingerDerivBar f 0 = 0 := hf.2

theorem IsNormalizedHarmonicZero.deriv_harmonicCoanalyticPart_zero {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) : deriv (harmonicCoanalyticPart f) 0 = 0 := by
  rw [deriv_harmonicCoanalyticPart hf.1.harmonicOnNhd (mem_ball_self one_pos),
    hf.planarWirtingerDerivBar_zero, map_zero]

/-- Decomposed characterization of $\mathcal{H}$ for $f = h + \overline{g}$ with $h, g$ analytic on
`Metric.ball (0 : ℂ) 1` and $g(0) = 0$. -/
theorem isNormalizedHarmonic_add_conj_iff {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) :
    IsNormalizedHarmonic (fun z ↦ h z + conj (g z)) ↔ IsNormalizedAnalytic h := by
  have hh_an := hh.analyticOnNhd isOpen_ball
  have hg_an := hg.analyticOnNhd isOpen_ball
  have hharm := harmonicOnNhd_add_conj_of_analyticOnNhd hh_an hg_an
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [isNormalizedHarmonic_iff, isNormalizedAnalytic_iff,
    planarWirtingerDeriv_add_conj (hh_an 0 h0).differentiableAt (hg_an 0 h0).differentiableAt]
  simp [hg0, hharm, hh]

/-- Decomposed characterization of $\mathcal{H}^0$ for $f = h + \overline{g}$ with $h, g$ analytic
on `Metric.ball (0 : ℂ) 1` and $g(0) = 0$. -/
theorem isNormalizedHarmonicZero_add_conj_iff {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) :
    IsNormalizedHarmonicZero (fun z ↦ h z + conj (g z)) ↔
      IsNormalizedAnalytic h ∧ deriv g 0 = 0 := by
  have hh_an := hh.analyticOnNhd isOpen_ball
  have hg_an := hg.analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  rw [isNormalizedHarmonicZero_iff, isNormalizedHarmonic_add_conj_iff hh hg hg0,
    planarWirtingerDerivBar_add_conj (hh_an 0 h0).differentiableAt (hg_an 0 h0).differentiableAt,
    map_eq_zero]

/-- Every function in $\mathcal{S}_{\mathcal{H}}$ (`Complex.IsHarmonicSchlicht`) belongs to
$\mathcal{H}$. -/
theorem isNormalizedHarmonic_of_isHarmonicSchlicht {f : ℂ → ℂ} (hf : IsHarmonicSchlicht f) :
    IsNormalizedHarmonic f :=
  ⟨hf.harmonicOnNhd, hf.map_zero, hf.planarWirtingerDeriv_zero⟩

/-- Every function in $\mathcal{S}_{\mathcal{H}}^0$ (`Complex.IsHarmonicSchlichtZero`) belongs to
$\mathcal{H}^0$, and $\mathcal{S}_{\mathcal{H}}^0 \subseteq \mathcal{S}_{\mathcal{H}}$
(`main.tex:59`). -/
theorem isNormalizedHarmonicZero_of_isHarmonicSchlichtZero {f : ℂ → ℂ}
    (hf : IsHarmonicSchlichtZero f) : IsNormalizedHarmonicZero f :=
  ⟨isNormalizedHarmonic_of_isHarmonicSchlicht hf.isHarmonicSchlicht,
    hf.planarWirtingerDerivBar_zero⟩

/-- Power-series representation (1.1) for $f \in \mathcal{H}$ (`main.tex:52-54`): on
`Metric.ball (0 : ℂ) 1`, $h(z) = z + \sum_{n=2}^\infty a_n z^n$ and
$g(z) = \sum_{n=1}^\infty b_n z^n$. -/
theorem hasSum_harmonicParts_of_isNormalizedHarmonic {f : ℂ → ℂ} (hf : IsNormalizedHarmonic f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero (harmonicAnalyticPart f) (n + 2) * z ^ (n + 2))
        (harmonicAnalyticPart f z - z) ∧
      HasSum (fun n : ℕ ↦ taylorCoeffZero (harmonicCoanalyticPart f) (n + 1) * z ^ (n + 1))
        (harmonicCoanalyticPart f z) := by
  have hhA := hf.isNormalizedAnalytic_harmonicAnalyticPart
  have hgD := differentiableOn_harmonicCoanalyticPart hf.harmonicOnNhd
  have hh_sum :=
    (hasSum_nat_add_iff' 2).mpr (hasSum_taylorCoeffZero_mul_pow hhA.differentiableOn hz)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, taylorCoeffZero_zero,
    hhA.map_zero, zero_mul, taylorCoeffZero_one, hhA.deriv_zero, pow_one, one_mul] at hh_sum
  have hg_sum := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hgD hz)
  simp only [Finset.sum_range_one, taylorCoeffZero_zero, harmonicCoanalyticPart_zero, zero_mul,
    sub_zero] at hg_sum
  exact ⟨hh_sum, hg_sum⟩

/-- Power-series representation (1.2) for $f \in \mathcal{H}^0$ (`main.tex:56-58`): on
`Metric.ball (0 : ℂ) 1`, $h(z) = z + \sum_{n=2}^\infty a_n z^n$ and
$g(z) = \sum_{n=2}^\infty b_n z^n$. -/
theorem hasSum_harmonicParts_of_isNormalizedHarmonicZero {f : ℂ → ℂ}
    (hf : IsNormalizedHarmonicZero f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero (harmonicAnalyticPart f) (n + 2) * z ^ (n + 2))
        (harmonicAnalyticPart f z - z) ∧
      HasSum (fun n : ℕ ↦ taylorCoeffZero (harmonicCoanalyticPart f) (n + 2) * z ^ (n + 2))
        (harmonicCoanalyticPart f z) := by
  refine ⟨(hasSum_harmonicParts_of_isNormalizedHarmonic hf.isNormalizedHarmonic hz).1, ?_⟩
  have hgD := differentiableOn_harmonicCoanalyticPart hf.isNormalizedHarmonic.harmonicOnNhd
  have hg_sum := (hasSum_nat_add_iff' 2).mpr (hasSum_taylorCoeffZero_mul_pow hgD hz)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, taylorCoeffZero_zero,
    harmonicCoanalyticPart_zero, zero_mul, taylorCoeffZero_one,
    hf.deriv_harmonicCoanalyticPart_zero, sub_zero] at hg_sum
  exact hg_sum

/-- The class $\mathcal{S}^*_{\mathcal{H}}$ of harmonic starlike functions in
$\mathcal{S}_{\mathcal{H}}$ mapping `Metric.ball (0 : ℂ) 1` onto a domain starlike with respect to
the origin (`main.tex:61`). -/
def IsStarlikeHarmonic (f : ℂ → ℂ) : Prop :=
  IsHarmonicSchlicht f ∧ StarConvex ℝ 0 (f '' ball (0 : ℂ) 1)

theorem isStarlikeHarmonic_def {f : ℂ → ℂ} :
    IsStarlikeHarmonic f ↔ IsHarmonicSchlicht f ∧ StarConvex ℝ 0 (f '' ball (0 : ℂ) 1) := Iff.rfl

@[simp, grind =]
theorem isStarlikeHarmonic_iff {f : ℂ → ℂ} :
    IsStarlikeHarmonic f ↔ IsHarmonicSchlicht f ∧ StarConvex ℝ 0 (f '' ball (0 : ℂ) 1) := Iff.rfl

/-- The subclass $\mathcal{S}^{*0}_{\mathcal{H}} = \{f \in \mathcal{S}^*_{\mathcal{H}} :
f_{\bar z}(0) = 0\}$ (`main.tex:61`). -/
def IsStarlikeHarmonicZero (f : ℂ → ℂ) : Prop :=
  IsStarlikeHarmonic f ∧ planarWirtingerDerivBar f 0 = 0

theorem isStarlikeHarmonicZero_def {f : ℂ → ℂ} :
    IsStarlikeHarmonicZero f ↔ IsStarlikeHarmonic f ∧ planarWirtingerDerivBar f 0 = 0 := Iff.rfl

@[simp, grind =]
theorem isStarlikeHarmonicZero_iff {f : ℂ → ℂ} :
    IsStarlikeHarmonicZero f ↔ IsStarlikeHarmonic f ∧ planarWirtingerDerivBar f 0 = 0 := Iff.rfl

/-- Every convex harmonic mapping in $\mathcal{K}_{\mathcal{H}}$ (`Complex.IsConvexHarmonic`) is
starlike in $\mathcal{S}^*_{\mathcal{H}}$. -/
theorem isStarlikeHarmonic_of_isConvexHarmonic {f : ℂ → ℂ} (hf : IsConvexHarmonic f) :
    IsStarlikeHarmonic f :=
  ⟨hf.isHarmonicSchlicht, hf.convex_image.starConvex ⟨0, mem_ball_self one_pos, hf.1.map_zero⟩⟩

/-- A domain $\Omega \subseteq \mathbb{C}$ is close-to-convex if its complement $\Omega^c$ can be
written as a pairwise disjoint union of closed half-lines (rays) $\{w_0 + t v : t \ge 0\}$ with
$v \ne 0$ (`main.tex:61`). -/
def IsCloseToConvexDomain (Ω : Set ℂ) : Prop :=
  ∃ (ι : Type) (w₀ v : ι → ℂ), (∀ i, v i ≠ 0) ∧
    Pairwise (fun i j ↦ Disjoint {w | ∃ t : ℝ, 0 ≤ t ∧ w = w₀ i + (t : ℂ) * v i}
      {w | ∃ t : ℝ, 0 ≤ t ∧ w = w₀ j + (t : ℂ) * v j}) ∧
    Ωᶜ = ⋃ i : ι, {w | ∃ t : ℝ, 0 ≤ t ∧ w = w₀ i + (t : ℂ) * v i}

theorem isCloseToConvexDomain_def {Ω : Set ℂ} :
    IsCloseToConvexDomain Ω ↔
      ∃ (ι : Type) (w₀ v : ι → ℂ), (∀ i, v i ≠ 0) ∧
        Pairwise (fun i j ↦ Disjoint {w | ∃ t : ℝ, 0 ≤ t ∧ w = w₀ i + (t : ℂ) * v i}
          {w | ∃ t : ℝ, 0 ≤ t ∧ w = w₀ j + (t : ℂ) * v j}) ∧
        Ωᶜ = ⋃ i : ι, {w | ∃ t : ℝ, 0 ≤ t ∧ w = w₀ i + (t : ℂ) * v i} := Iff.rfl

/-- The class $\mathcal{C}_{\mathcal{H}}$ of harmonic close-to-convex mappings in
$\mathcal{S}_{\mathcal{H}}$ (`main.tex:61`). -/
def IsCloseToConvexHarmonic (f : ℂ → ℂ) : Prop :=
  IsHarmonicSchlicht f ∧ IsCloseToConvexDomain (f '' ball (0 : ℂ) 1)

theorem isCloseToConvexHarmonic_def {f : ℂ → ℂ} :
    IsCloseToConvexHarmonic f ↔
      IsHarmonicSchlicht f ∧ IsCloseToConvexDomain (f '' ball (0 : ℂ) 1) := Iff.rfl

@[simp, grind =]
theorem isCloseToConvexHarmonic_iff {f : ℂ → ℂ} :
    IsCloseToConvexHarmonic f ↔
      IsHarmonicSchlicht f ∧ IsCloseToConvexDomain (f '' ball (0 : ℂ) 1) := Iff.rfl

/-- The subclass $\mathcal{C}^0_{\mathcal{H}} = \{f \in \mathcal{C}_{\mathcal{H}} :
f_{\bar z}(0) = 0\}$ (`main.tex:61`). -/
def IsCloseToConvexHarmonicZero (f : ℂ → ℂ) : Prop :=
  IsCloseToConvexHarmonic f ∧ planarWirtingerDerivBar f 0 = 0

theorem isCloseToConvexHarmonicZero_def {f : ℂ → ℂ} :
    IsCloseToConvexHarmonicZero f ↔
      IsCloseToConvexHarmonic f ∧ planarWirtingerDerivBar f 0 = 0 := Iff.rfl

@[simp, grind =]
theorem isCloseToConvexHarmonicZero_iff {f : ℂ → ℂ} :
    IsCloseToConvexHarmonicZero f ↔
      IsCloseToConvexHarmonic f ∧ planarWirtingerDerivBar f 0 = 0 := Iff.rfl

/-- Ponnusamy–Yamamoto–Yanagihara subclass
$C^2_{\mathcal{H}} = \{f = h + \overline{g} \in \mathcal{H} : |h'(z) - 1| < 1 - |g'(z)|\}$
(`main.tex:78`). -/
def InPonnusamyC2 (f : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonic f ∧
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖deriv (harmonicAnalyticPart f) z - 1‖ < 1 - ‖deriv (harmonicCoanalyticPart f) z‖

theorem inPonnusamyC2_def {f : ℂ → ℂ} :
    InPonnusamyC2 f ↔
      IsNormalizedHarmonic f ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          ‖deriv (harmonicAnalyticPart f) z - 1‖ < 1 - ‖deriv (harmonicCoanalyticPart f) z‖ :=
  Iff.rfl

/-- Ponnusamy–Yamamoto–Yanagihara subclass
$C^1_{\mathcal{H}} = \{f = h + \overline{g} \in \mathcal{H} : \mathrm{Re}(h'(z)) >
\mathrm{Re}(g'(z))\}$ (`main.tex:79`). -/
def InPonnusamyC1 (f : ℂ → ℂ) : Prop :=
  IsNormalizedHarmonic f ∧
    ∀ z ∈ ball (0 : ℂ) 1,
      (deriv (harmonicCoanalyticPart f) z).re < (deriv (harmonicAnalyticPart f) z).re

theorem inPonnusamyC1_def {f : ℂ → ℂ} :
    InPonnusamyC1 f ↔
      IsNormalizedHarmonic f ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          (deriv (harmonicCoanalyticPart f) z).re < (deriv (harmonicAnalyticPart f) z).re :=
  Iff.rfl

/-- Inclusion $C^2_{\mathcal{H}} \subseteq C^1_{\mathcal{H}}$ (`main.tex:78-79`). -/
theorem inPonnusamyC1_of_inPonnusamyC2 {f : ℂ → ℂ} (hf : InPonnusamyC2 f) : InPonnusamyC1 f := by
  refine ⟨hf.1, fun z hz ↦ ?_⟩
  have h1 := hf.2 z hz
  have hre1 : 1 - (deriv (harmonicAnalyticPart f) z).re ≤
      ‖deriv (harmonicAnalyticPart f) z - 1‖ := by
    have h := Complex.re_le_norm (1 - deriv (harmonicAnalyticPart f) z)
    rwa [norm_sub_rev, sub_re, one_re] at h
  have hre2 : (deriv (harmonicCoanalyticPart f) z).re ≤
      ‖deriv (harmonicCoanalyticPart f) z‖ := Complex.re_le_norm _
  linarith

/-! ### Subsection 1.1: Stable analytic/harmonic functions and Lemma 1.1 (`\label{l2}`) -/

/-- The family of analytic functions $F_\zeta(z) = h(z) + \zeta g(z)$ associated to $(h, g)$
(`main.tex:64`). -/
def analyticSlice (h g : ℂ → ℂ) (ζ z : ℂ) : ℂ := h z + ζ * g z

theorem analyticSlice_def (h g : ℂ → ℂ) (ζ : ℂ) :
    analyticSlice h g ζ = fun z ↦ h z + ζ * g z := by rfl

@[simp, grind =]
theorem analyticSlice_apply (h g : ℂ → ℂ) (ζ z : ℂ) :
    analyticSlice h g ζ z = h z + ζ * g z := by rfl

/-- The family of harmonic functions $f_\zeta(z) = h(z) + \zeta \overline{g(z)}$ associated to
$(h, g)$ (`main.tex:64`). -/
def harmonicSlice (h g : ℂ → ℂ) (ζ z : ℂ) : ℂ := h z + ζ * conj (g z)

theorem harmonicSlice_def (h g : ℂ → ℂ) (ζ : ℂ) :
    harmonicSlice h g ζ = fun z ↦ h z + ζ * conj (g z) := by rfl

@[simp, grind =]
theorem harmonicSlice_apply (h g : ℂ → ℂ) (ζ z : ℂ) :
    harmonicSlice h g ζ z = h z + ζ * conj (g z) := by rfl

/-- The pair $(h, g)$ (representing $F = h + g$) is *stable analytic univalent* on a domain
$U \subseteq \mathbb{C}$ if $F_\zeta = h + \zeta g$ is injective on $U$ for every $|\zeta| = 1$
(`main.tex:64`). -/
def IsStableAnalyticUnivalentOn (h g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (analyticSlice h g ζ) U

theorem isStableAnalyticUnivalentOn_def {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableAnalyticUnivalentOn h g U ↔ ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (analyticSlice h g ζ) U := Iff.rfl

@[simp, grind =]
theorem isStableAnalyticUnivalentOn_iff {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableAnalyticUnivalentOn h g U ↔ ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (analyticSlice h g ζ) U := Iff.rfl

/-- The pair $(h, g)$ (representing $f = h + \overline{g}$) is *stable harmonic univalent* on a
domain $U \subseteq \mathbb{C}$ if $f_\zeta = h + \zeta \overline{g}$ is injective on $U$ for every
$|\zeta| = 1$ (`main.tex:64`). -/
def IsStableHarmonicUnivalentOn (h g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (harmonicSlice h g ζ) U

theorem isStableHarmonicUnivalentOn_def {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableHarmonicUnivalentOn h g U ↔ ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (harmonicSlice h g ζ) U := Iff.rfl

@[simp, grind =]
theorem isStableHarmonicUnivalentOn_iff {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableHarmonicUnivalentOn h g U ↔ ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (harmonicSlice h g ζ) U := Iff.rfl

/-- The pair $(h, g)$ is *stable analytic convex* on $U \subseteq \mathbb{C}$ if for every
$|\zeta| = 1$, $F_\zeta = h + \zeta g$ is injective on $U$ and maps $U$ onto a convex set
(`main.tex:64`). -/
def IsStableAnalyticConvexOn (h g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (analyticSlice h g ζ) U ∧ Convex ℝ (analyticSlice h g ζ '' U)

theorem isStableAnalyticConvexOn_def {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableAnalyticConvexOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (analyticSlice h g ζ) U ∧ Convex ℝ (analyticSlice h g ζ '' U) :=
  Iff.rfl

@[simp, grind =]
theorem isStableAnalyticConvexOn_iff {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableAnalyticConvexOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (analyticSlice h g ζ) U ∧ Convex ℝ (analyticSlice h g ζ '' U) :=
  Iff.rfl

/-- The pair $(h, g)$ is *stable harmonic convex* on $U \subseteq \mathbb{C}$ if for every
$|\zeta| = 1$, $f_\zeta = h + \zeta \overline{g}$ is injective on $U$ and maps $U$ onto a convex
set (`main.tex:64`). -/
def IsStableHarmonicConvexOn (h g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (harmonicSlice h g ζ) U ∧ Convex ℝ (harmonicSlice h g ζ '' U)

theorem isStableHarmonicConvexOn_def {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableHarmonicConvexOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (harmonicSlice h g ζ) U ∧ Convex ℝ (harmonicSlice h g ζ '' U) :=
  Iff.rfl

@[simp, grind =]
theorem isStableHarmonicConvexOn_iff {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableHarmonicConvexOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (harmonicSlice h g ζ) U ∧ Convex ℝ (harmonicSlice h g ζ '' U) :=
  Iff.rfl

/-- The pair $(h, g)$ is *stable analytic starlike* on $U \subseteq \mathbb{C}$ if for every
$|\zeta| = 1$, $F_\zeta = h + \zeta g$ is injective on $U$ and maps $U$ onto a domain starlike with
respect to the origin (`main.tex:64`). -/
def IsStableAnalyticStarlikeOn (h g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (analyticSlice h g ζ) U ∧ StarConvex ℝ 0 (analyticSlice h g ζ '' U)

theorem isStableAnalyticStarlikeOn_def {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableAnalyticStarlikeOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 →
        InjOn (analyticSlice h g ζ) U ∧ StarConvex ℝ 0 (analyticSlice h g ζ '' U) :=
  Iff.rfl

@[simp, grind =]
theorem isStableAnalyticStarlikeOn_iff {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableAnalyticStarlikeOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 →
        InjOn (analyticSlice h g ζ) U ∧ StarConvex ℝ 0 (analyticSlice h g ζ '' U) :=
  Iff.rfl

/-- The pair $(h, g)$ is *stable harmonic starlike* on $U \subseteq \mathbb{C}$ if for every
$|\zeta| = 1$, $f_\zeta = h + \zeta \overline{g}$ is injective on $U$ and maps $U$ onto a domain
starlike with respect to the origin (`main.tex:64`). -/
def IsStableHarmonicStarlikeOn (h g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → InjOn (harmonicSlice h g ζ) U ∧ StarConvex ℝ 0 (harmonicSlice h g ζ '' U)

theorem isStableHarmonicStarlikeOn_def {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableHarmonicStarlikeOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 →
        InjOn (harmonicSlice h g ζ) U ∧ StarConvex ℝ 0 (harmonicSlice h g ζ '' U) :=
  Iff.rfl

@[simp, grind =]
theorem isStableHarmonicStarlikeOn_iff {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableHarmonicStarlikeOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 →
        InjOn (harmonicSlice h g ζ) U ∧ StarConvex ℝ 0 (harmonicSlice h g ζ '' U) :=
  Iff.rfl

/-- The pair $(h, g)$ is *stable analytic close-to-convex* on $U \subseteq \mathbb{C}$ if for every
$|\zeta| = 1$, $F_\zeta = h + \zeta g$ is injective on $U$ and maps $U$ onto a close-to-convex
domain (`main.tex:64`). -/
def IsStableAnalyticCloseToConvexOn (h g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 →
    InjOn (analyticSlice h g ζ) U ∧ IsCloseToConvexDomain (analyticSlice h g ζ '' U)

theorem isStableAnalyticCloseToConvexOn_def {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableAnalyticCloseToConvexOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 →
        InjOn (analyticSlice h g ζ) U ∧ IsCloseToConvexDomain (analyticSlice h g ζ '' U) :=
  Iff.rfl

/-- The pair $(h, g)$ is *stable harmonic close-to-convex* on $U \subseteq \mathbb{C}$ if for every
$|\zeta| = 1$, $f_\zeta = h + \zeta \overline{g}$ is injective on $U$ and maps $U$ onto a
close-to-convex domain (`main.tex:64`). -/
def IsStableHarmonicCloseToConvexOn (h g : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 →
    InjOn (harmonicSlice h g ζ) U ∧ IsCloseToConvexDomain (harmonicSlice h g ζ '' U)

theorem isStableHarmonicCloseToConvexOn_def {h g : ℂ → ℂ} {U : Set ℂ} :
    IsStableHarmonicCloseToConvexOn h g U ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 →
        InjOn (harmonicSlice h g ζ) U ∧ IsCloseToConvexDomain (harmonicSlice h g ζ '' U) :=
  Iff.rfl

private lemma exists_unit_add_mul_eq_zero_iff {a b : ℂ} :
    (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ a + ζ * b = 0) ↔ ‖a‖ = ‖b‖ := by
  constructor
  · rintro ⟨ζ, hζ, heq⟩
    have ha : a = -(ζ * b) := eq_neg_of_add_eq_zero_left heq
    rw [ha, norm_neg, norm_mul, hζ, one_mul]
  · intro hnorm
    by_cases hb : b = 0
    · refine ⟨1, norm_one, ?_⟩
      have ha : a = 0 := norm_eq_zero.mp (by simpa [hb] using hnorm)
      simp [ha, hb]
    · refine ⟨-a / b, ?_, ?_⟩
      · rw [norm_div, norm_neg, hnorm, div_self (norm_ne_zero_iff.mpr hb)]
      · rw [div_mul_cancel₀ _ hb, add_neg_cancel]

/-- **Lemma 1.1 (`\label{l2}`, part 1: stable univalence equivalence, `main.tex:66-68`):**
$f = h + \overline{g}$ is stable harmonic univalent on $U \subseteq \mathbb{C}$ if and only if
$F = h + g$ is stable analytic univalent on $U$. -/
theorem isStableHarmonicUnivalentOn_iff_isStableAnalyticUnivalentOn (h g : ℂ → ℂ) (U : Set ℂ) :
    IsStableHarmonicUnivalentOn h g U ↔ IsStableAnalyticUnivalentOn h g U := by
  constructor
  · intro hharm ζ hζ z₁ hz₁ z₂ hz₂ heq
    have hdiff : (h z₁ - h z₂) + ζ * (g z₁ - g z₂) = 0 := by
      simp only [analyticSlice_apply] at heq
      linear_combination heq
    have hnorm : ‖h z₁ - h z₂‖ = ‖conj (g z₁ - g z₂)‖ := by
      rw [norm_conj]
      exact exists_unit_add_mul_eq_zero_iff.mp ⟨ζ, hζ, hdiff⟩
    obtain ⟨η, hη, hη_eq⟩ := exists_unit_add_mul_eq_zero_iff.mpr hnorm
    exact hharm η hη hz₁ hz₂ (by
      simp only [harmonicSlice_apply]
      rw [map_sub] at hη_eq
      linear_combination hη_eq)
  · intro hana ζ hζ z₁ hz₁ z₂ hz₂ heq
    have hdiff : (h z₁ - h z₂) + ζ * conj (g z₁ - g z₂) = 0 := by
      simp only [harmonicSlice_apply] at heq
      rw [map_sub]
      linear_combination heq
    have hnorm : ‖h z₁ - h z₂‖ = ‖g z₁ - g z₂‖ := by
      rw [← norm_conj (g z₁ - g z₂)]
      exact exists_unit_add_mul_eq_zero_iff.mp ⟨ζ, hζ, hdiff⟩
    obtain ⟨η, hη, hη_eq⟩ := exists_unit_add_mul_eq_zero_iff.mpr hnorm
    exact hana η hη hz₁ hz₂ (by
      simp only [analyticSlice_apply]
      linear_combination hη_eq)

/-- Horizontal shear imaginary-part transfer between `harmonicSlice` and `analyticSlice`:
for $\|u\| = 1$ and $\eta = -\overline{u^2 \zeta}$,
$\mathrm{Im}(u f_\zeta(z)) = \mathrm{Im}(u F_\eta(z))$ for all $z \in \mathbb{C}$. -/
private lemma im_mul_harmonicSlice_eq_im_mul_analyticSlice (h g : ℂ → ℂ) {u ζ : ℂ}
    (hu : ‖u‖ = 1) (z : ℂ) :
    (u * harmonicSlice h g ζ z).im = (u * analyticSlice h g (-conj (u ^ 2 * ζ)) z).im := by
  have hu_conj : u * conj u = 1 := by
    rw [mul_conj, ofReal_eq_one, normSq_eq_norm_sq, hu, one_pow]
  have hterm : u * (-conj (u ^ 2 * ζ) * g z) = -conj (u * (ζ * conj (g z))) := by
    simp only [map_mul, map_pow, conj_conj]
    calc
      u * (-((conj u) ^ 2 * conj ζ) * g z) = -((u * conj u) * conj u * conj ζ * g z) := by ring
      _ = -(1 * conj u * conj ζ * g z) := by rw [hu_conj]
      _ = -(conj u * (conj ζ * g z)) := by ring
  simp only [harmonicSlice_apply, analyticSlice_apply, mul_add, add_im]
  rw [hterm, neg_im, conj_im, neg_neg]

/-- Master Clunie–Sheil-Small shear segment lifting lemma: if $U \subseteq \mathbb{C}$ is open,
$p, q : \mathbb{C} \to \mathbb{C}$ are continuous on $U$, $p$ is injective on $U$,
$\mathrm{Im}(u q(z)) = \mathrm{Im}(u p(z))$ on $U$ for $\|u\| = 1$, and $z_1, z_2 \in U$ satisfy
$\mathrm{Im}(u q(z_1)) = \mathrm{Im}(u q(z_2))$ and $(1 - s) p(z_1) + s p(z_2) \in p(U)$ for all
$s \in [0, 1]$, then $(1 - t) q(z_1) + t q(z_2) \in q(U)$ for all $t \in [0, 1]$. -/
private lemma mem_image_segment_of_im_eq {U : Set ℂ} (hU : IsOpen U) {p q : ℂ → ℂ}
    (hp_cont : ContinuousOn p U) (hq_cont : ContinuousOn q U) (hp_inj : InjOn p U)
    {u : ℂ} (hu : ‖u‖ = 1) (him : ∀ z ∈ U, (u * q z).im = (u * p z).im)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ U) (hz₂ : z₂ ∈ U)
    (him12 : (u * q z₁).im = (u * q z₂).im)
    (hp_seg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • p z₁ + s • p z₂ ∈ p '' U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • q z₁ + t • q z₂ ∈ q '' U := by
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hOE : IsOpenEmbedding (U.domRestrict p) :=
    hU.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) hp_cont hp_inj rfl
  let e : U ≃ₜ range (U.domRestrict p) := hOE.isEmbedding.toHomeomorph
  have hmem_range : ∀ s : Icc (0 : ℝ) 1,
      (1 - (s : ℝ)) • p z₁ + (s : ℝ) • p z₂ ∈ range (U.domRestrict p) := by
    intro s
    rw [Set.range_domRestrict]
    exact hp_seg s.1 s.2
  let seg : Icc (0 : ℝ) 1 → range (U.domRestrict p) := fun s ↦
    ⟨(1 - (s : ℝ)) • p z₁ + (s : ℝ) • p z₂, hmem_range s⟩
  have hseg_cont : Continuous seg :=
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)).subtype_mk _
  let γ : Icc (0 : ℝ) 1 → U := e.symm ∘ seg
  have hγ_cont : Continuous γ := e.symm.continuous.comp hseg_cont
  let s0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let s1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hpγ (s : Icc (0 : ℝ) 1) : p (γ s).1 = (1 - (s : ℝ)) • p z₁ + (s : ℝ) • p z₂ :=
    congrArg Subtype.val (e.apply_symm_apply (seg s))
  have hγ0 : (γ s0).1 = z₁ := by
    refine hp_inj (γ s0).2 hz₁ ?_
    simpa [s0] using hpγ s0
  have hγ1 : (γ s1).1 = z₂ := by
    refine hp_inj (γ s1).2 hz₂ ?_
    simpa [s1] using hpγ s1
  have him_p12 : (u * p z₁).im = (u * p z₂).im := by
    rw [← him z₁ hz₁, ← him z₂ hz₂, him12]
  have him_γ (s : Icc (0 : ℝ) 1) : (u * q (γ s).1).im = (u * q z₁).im := by
    rw [him (γ s).1 (γ s).2, hpγ s, Complex.real_smul, Complex.real_smul, mul_add]
    have hlin : u * (((1 - (s : ℝ) : ℝ) : ℂ) * p z₁) + u * (((s : ℝ) : ℂ) * p z₂) =
        ((1 - (s : ℝ) : ℝ) : ℂ) * (u * p z₁) + ((s : ℝ) : ℂ) * (u * p z₂) := by ring
    rw [hlin, add_im, im_ofReal_mul, im_ofReal_mul, ← him_p12, ← him z₁ hz₁]
    ring
  let φ : ℝ → ℝ := fun r ↦ (u * q (γ (projIcc 0 1 zero_le_one r)).1).re
  have hφ_cont : Continuous φ :=
    Complex.continuous_re.comp (continuous_const.mul
      (hq_cont.comp_continuous (continuous_subtype_val.comp (hγ_cont.comp continuous_projIcc))
        fun r ↦ (γ (projIcc 0 1 zero_le_one r)).2))
  have hproj0 : projIcc 0 1 zero_le_one 0 = s0 := by ext; simp [s0]
  have hproj1 : projIcc 0 1 zero_le_one 1 = s1 := by ext; simp [s1]
  have hφ0 : φ 0 = (u * q z₁).re := by dsimp [φ]; rw [hproj0, hγ0]
  have hφ1 : φ 1 = (u * q z₂).re := by dsimp [φ]; rw [hproj1, hγ1]
  have htarget_mem : (1 - t) * (u * q z₁).re + t * (u * q z₂).re ∈ uIcc (φ 0) (φ 1) := by
    rw [hφ0, hφ1]
    rcases le_total (u * q z₁).re (u * q z₂).re with hle | hle
    · rw [uIcc_of_le hle]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · rw [uIcc_of_ge hle]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  obtain ⟨r, hr_mem, hr_eq⟩ :=
    intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hφ_cont.continuousOn htarget_mem
  rw [uIcc_of_le zero_le_one] at hr_mem
  let s : Icc (0 : ℝ) 1 := projIcc 0 1 zero_le_one r
  refine ⟨(γ s).1, (γ s).2, ?_⟩
  apply mul_left_cancel₀ hu_ne
  apply Complex.ext
  · change φ r = (u * ((1 - t) • q z₁ + t • q z₂)).re
    rw [hr_eq, Complex.real_smul, Complex.real_smul]
    have hlin : u * (((1 - t : ℝ) : ℂ) * q z₁ + (t : ℂ) * q z₂) =
        ((1 - t : ℝ) : ℂ) * (u * q z₁) + (t : ℂ) * (u * q z₂) := by ring
    rw [hlin, add_re, re_ofReal_mul, re_ofReal_mul]
  · rw [him_γ s, Complex.real_smul, Complex.real_smul]
    have hlin : u * (((1 - t : ℝ) : ℂ) * q z₁ + (t : ℂ) * q z₂) =
        ((1 - t : ℝ) : ℂ) * (u * q z₁) + (t : ℂ) * (u * q z₂) := by ring
    rw [hlin, add_im, im_ofReal_mul, im_ofReal_mul, ← him12]
    ring

private lemma unit_dir_of_ne {w₁ w₂ : ℂ} (hne : w₁ ≠ w₂) :
    ‖conj (w₂ - w₁) / (‖w₂ - w₁‖ : ℂ)‖ = 1 ∧
      (conj (w₂ - w₁) / (‖w₂ - w₁‖ : ℂ) * w₁).im =
        (conj (w₂ - w₁) / (‖w₂ - w₁‖ : ℂ) * w₂).im := by
  have hd : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hnorm_pos : 0 < ‖w₂ - w₁‖ := norm_pos_iff.mpr hd
  refine ⟨?_, ?_⟩
  · rw [norm_div, norm_conj, norm_real, Real.norm_of_nonneg hnorm_pos.le,
      div_self hnorm_pos.ne']
  · symm
    rw [← sub_eq_zero, ← sub_im, ← mul_sub]
    have hreal : conj (w₂ - w₁) / (‖w₂ - w₁‖ : ℂ) * (w₂ - w₁) = (‖w₂ - w₁‖ : ℂ) := by
      rw [div_mul_eq_mul_div, mul_comm (conj _), mul_conj, normSq_eq_norm_sq, ofReal_pow, sq,
        mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hnorm_pos.ne')]
    rw [hreal, ofReal_im]

/-- **Lemma 1.1 (`\label{l2}`, part 2: stable convexity equivalence, `main.tex:66-68`):**
On any open domain $U \subseteq \mathbb{C}$, if $h$ and $g$ are continuous on $U$, then
$f = h + \overline{g}$ is stable harmonic convex on $U$ if and only if $F = h + g$ is stable
analytic convex on $U$. -/
theorem isStableHarmonicConvexOn_iff_isStableAnalyticConvexOn {h g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hh : ContinuousOn h U) (hg : ContinuousOn g U) :
    IsStableHarmonicConvexOn h g U ↔ IsStableAnalyticConvexOn h g U := by
  have hcont_a (ζ : ℂ) : ContinuousOn (analyticSlice h g ζ) U :=
    hh.add (continuousOn_const.mul hg)
  have hcont_h (ζ : ℂ) : ContinuousOn (harmonicSlice h g ζ) U :=
    hh.add (continuousOn_const.mul (continuous_conj.comp_continuousOn hg))
  constructor
  · intro hharm
    have huniv : IsStableAnalyticUnivalentOn h g U :=
      (isStableHarmonicUnivalentOn_iff_isStableAnalyticUnivalentOn h g U).mp
        fun ζ hζ ↦ (hharm ζ hζ).1
    intro η hη
    refine ⟨huniv η hη, ?_⟩
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    by_cases hne : analyticSlice h g η z₁ = analyticSlice h g η z₂
    · rw [← hne, ← add_smul, sub_add_cancel, one_smul]
      exact mem_image_of_mem _ hz₁
    · obtain ⟨hu, him12⟩ := unit_dir_of_ne hne
      set u : ℂ := conj (analyticSlice h g η z₂ - analyticSlice h g η z₁) /
        (‖analyticSlice h g η z₂ - analyticSlice h g η z₁‖ : ℂ)
      set ζ : ℂ := -conj (u ^ 2 * η)
      have hζ : ‖ζ‖ = 1 := by simp [ζ, hu, hη]
      have hη_eq : -conj (u ^ 2 * ζ) = η := by
        simp only [ζ, mul_neg, map_neg, map_mul, map_pow, conj_conj, neg_neg]
        have hu_conj : u * conj u = 1 := by
          rw [mul_conj, ofReal_eq_one, normSq_eq_norm_sq, hu, one_pow]
        calc
          (conj u) ^ 2 * (u ^ 2 * η) = (u * conj u) ^ 2 * η := by ring
          _ = 1 ^ 2 * η := by rw [hu_conj]
          _ = η := by ring
      exact mem_image_segment_of_im_eq hU (hcont_h ζ) (hcont_a η) (hharm ζ hζ).1 hu
        (fun z _ ↦ by
          have := im_mul_harmonicSlice_eq_im_mul_analyticSlice h g hu z (ζ := ζ)
          rw [hη_eq] at this
          exact this.symm)
        hz₁ hz₂ him12
        (fun s hs ↦ (hharm ζ hζ).2 (mem_image_of_mem _ hz₁) (mem_image_of_mem _ hz₂)
          (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
        ⟨hb, by linarith⟩
  · intro hana
    have huniv : IsStableHarmonicUnivalentOn h g U :=
      (isStableHarmonicUnivalentOn_iff_isStableAnalyticUnivalentOn h g U).mpr
        fun ζ hζ ↦ (hana ζ hζ).1
    intro ζ hζ
    refine ⟨huniv ζ hζ, ?_⟩
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    by_cases hne : harmonicSlice h g ζ z₁ = harmonicSlice h g ζ z₂
    · rw [← hne, ← add_smul, sub_add_cancel, one_smul]
      exact mem_image_of_mem _ hz₁
    · obtain ⟨hu, him12⟩ := unit_dir_of_ne hne
      set u : ℂ := conj (harmonicSlice h g ζ z₂ - harmonicSlice h g ζ z₁) /
        (‖harmonicSlice h g ζ z₂ - harmonicSlice h g ζ z₁‖ : ℂ)
      set η : ℂ := -conj (u ^ 2 * ζ)
      have hη : ‖η‖ = 1 := by simp [η, hu, hζ]
      exact mem_image_segment_of_im_eq hU (hcont_a η) (hcont_h ζ) (hana η hη).1 hu
        (fun z _ ↦ im_mul_harmonicSlice_eq_im_mul_analyticSlice h g hu z)
        hz₁ hz₂ him12
        (fun s hs ↦ (hana η hη).2 (mem_image_of_mem _ hz₁) (mem_image_of_mem _ hz₂)
          (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
        ⟨hb, by linarith⟩

/-- **Lemma 1.1 (`\label{l2}`, part 3: stable starlikeness equivalence, `main.tex:66-68`):**
On any open domain $U \subseteq \mathbb{C}$ containing $0$, if $h, g$ are continuous on $U$ and
$h(0) = g(0) = 0$ (so $f_\zeta(0) = 0$ for all $|\zeta| = 1$), then $f = h + \overline{g}$ is
stable harmonic starlike on $U$ if and only if $F = h + g$ is stable analytic starlike on $U$. -/
theorem isStableHarmonicStarlikeOn_iff_isStableAnalyticStarlikeOn {h g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hh : ContinuousOn h U) (hg : ContinuousOn g U)
    (hh0 : h 0 = 0) (hg0 : g 0 = 0) :
    IsStableHarmonicStarlikeOn h g U ↔ IsStableAnalyticStarlikeOn h g U := by
  have hcont_a (ζ : ℂ) : ContinuousOn (analyticSlice h g ζ) U :=
    hh.add (continuousOn_const.mul hg)
  have hcont_h (ζ : ℂ) : ContinuousOn (harmonicSlice h g ζ) U :=
    hh.add (continuousOn_const.mul (continuous_conj.comp_continuousOn hg))
  have ha0 (ζ : ℂ) : analyticSlice h g ζ 0 = 0 := by simp [analyticSlice_apply, hh0, hg0]
  have hh_zero (ζ : ℂ) : harmonicSlice h g ζ 0 = 0 := by simp [harmonicSlice_apply, hh0, hg0]
  constructor
  · intro hharm
    have huniv : IsStableAnalyticUnivalentOn h g U :=
      (isStableHarmonicUnivalentOn_iff_isStableAnalyticUnivalentOn h g U).mp
        fun ζ hζ ↦ (hharm ζ hζ).1
    intro η hη
    refine ⟨huniv η hη, ?_⟩
    rintro _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    rw [smul_zero, zero_add]
    by_cases hne : analyticSlice h g η 0 = analyticSlice h g η z₂
    · rw [← hne, ha0 η, smul_zero, ← ha0 η]
      exact mem_image_of_mem _ h0
    · obtain ⟨hu, him12⟩ := unit_dir_of_ne hne
      set u : ℂ := conj (analyticSlice h g η z₂ - analyticSlice h g η 0) /
        (‖analyticSlice h g η z₂ - analyticSlice h g η 0‖ : ℂ)
      set ζ : ℂ := -conj (u ^ 2 * η)
      have hζ : ‖ζ‖ = 1 := by simp [ζ, hu, hη]
      have hη_eq : -conj (u ^ 2 * ζ) = η := by
        simp only [ζ, mul_neg, map_neg, map_mul, map_pow, conj_conj, neg_neg]
        have hu_conj : u * conj u = 1 := by
          rw [mul_conj, ofReal_eq_one, normSq_eq_norm_sq, hu, one_pow]
        calc
          (conj u) ^ 2 * (u ^ 2 * η) = (u * conj u) ^ 2 * η := by ring
          _ = 1 ^ 2 * η := by rw [hu_conj]
          _ = η := by ring
      have hseg := mem_image_segment_of_im_eq hU (hcont_h ζ) (hcont_a η) (hharm ζ hζ).1 hu
        (fun z _ ↦ by
          have := im_mul_harmonicSlice_eq_im_mul_analyticSlice h g hu z (ζ := ζ)
          rw [hη_eq] at this
          exact this.symm)
        h0 hz₂ him12
        (fun s hs ↦ by
          rw [hh_zero ζ, smul_zero, zero_add]
          simpa using (hharm ζ hζ).2 (mem_image_of_mem _ hz₂) (sub_nonneg.mpr hs.2) hs.1
            (sub_add_cancel 1 s))
        ⟨hb, by linarith⟩
      rwa [ha0 η, smul_zero, zero_add] at hseg
  · intro hana
    have huniv : IsStableHarmonicUnivalentOn h g U :=
      (isStableHarmonicUnivalentOn_iff_isStableAnalyticUnivalentOn h g U).mpr
        fun ζ hζ ↦ (hana ζ hζ).1
    intro ζ hζ
    refine ⟨huniv ζ hζ, ?_⟩
    rintro _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    rw [smul_zero, zero_add]
    by_cases hne : harmonicSlice h g ζ 0 = harmonicSlice h g ζ z₂
    · rw [← hne, hh_zero ζ, smul_zero, ← hh_zero ζ]
      exact mem_image_of_mem _ h0
    · obtain ⟨hu, him12⟩ := unit_dir_of_ne hne
      set u : ℂ := conj (harmonicSlice h g ζ z₂ - harmonicSlice h g ζ 0) /
        (‖harmonicSlice h g ζ z₂ - harmonicSlice h g ζ 0‖ : ℂ)
      set η : ℂ := -conj (u ^ 2 * ζ)
      have hη : ‖η‖ = 1 := by simp [η, hu, hζ]
      have hseg := mem_image_segment_of_im_eq hU (hcont_a η) (hcont_h ζ) (hana η hη).1 hu
        (fun z _ ↦ im_mul_harmonicSlice_eq_im_mul_analyticSlice h g hu z)
        h0 hz₂ him12
        (fun s hs ↦ by
          rw [ha0 η, smul_zero, zero_add]
          simpa using (hana η hη).2 (mem_image_of_mem _ hz₂) (sub_nonneg.mpr hs.2) hs.1
            (sub_add_cancel 1 s))
        ⟨hb, by linarith⟩
      rwa [hh_zero ζ, smul_zero, zero_add] at hseg

/-! ### Definitions 1.1 (`\label{d1}`), 1.2 (`\label{d2}`), and Theorem 2.1 (`\label{th1}`) -/

/-- **Definition 1.1 (`\label{d1}`, `main.tex:83-86`):**
For $\lambda > 0$, the harmonic subclass
$\Omega_{\mathcal{H}}^0(\lambda) = \{f = h + \overline{g} \in \mathcal{H}^0 :
|h(z) - z h'(z)| < \lambda - |g(z) - z g'(z)|, \; z \in \mathbb{D}\}$. -/
def InOmegaHarmonicZero (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < lam ∧ IsNormalizedHarmonicZero f ∧
    ∀ z ∈ ball (0 : ℂ) 1,
      ‖harmonicAnalyticPart f z - z * deriv (harmonicAnalyticPart f) z‖ <
        lam - ‖harmonicCoanalyticPart f z - z * deriv (harmonicCoanalyticPart f) z‖

theorem inOmegaHarmonicZero_def {lam : ℝ} {f : ℂ → ℂ} :
    InOmegaHarmonicZero lam f ↔
      0 < lam ∧ IsNormalizedHarmonicZero f ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          ‖harmonicAnalyticPart f z - z * deriv (harmonicAnalyticPart f) z‖ <
            lam - ‖harmonicCoanalyticPart f z - z * deriv (harmonicCoanalyticPart f) z‖ := Iff.rfl

@[simp, grind =]
theorem inOmegaHarmonicZero_iff {lam : ℝ} {f : ℂ → ℂ} :
    InOmegaHarmonicZero lam f ↔
      0 < lam ∧ IsNormalizedHarmonicZero f ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          ‖harmonicAnalyticPart f z - z * deriv (harmonicAnalyticPart f) z‖ <
            lam - ‖harmonicCoanalyticPart f z - z * deriv (harmonicCoanalyticPart f) z‖ := Iff.rfl

/-- The set $\Omega_{\mathcal{H}}^0(\lambda)$ of harmonic mappings satisfying Definition 1.1
(`\label{d1}`). -/
def OmegaHarmonicZero (lam : ℝ) : Set (ℂ → ℂ) := {f | InOmegaHarmonicZero lam f}

theorem omegaHarmonicZero_def (lam : ℝ) :
    OmegaHarmonicZero lam = {f | InOmegaHarmonicZero lam f} := by rfl

@[simp, grind =]
theorem mem_omegaHarmonicZero_iff {lam : ℝ} {f : ℂ → ℂ} :
    f ∈ OmegaHarmonicZero lam ↔ InOmegaHarmonicZero lam f := Iff.rfl

/-- Decomposed characterization of `InOmegaHarmonicZero` for $f = h + \overline{g}$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem inOmegaHarmonicZero_add_conj_iff {lam : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) :
    InOmegaHarmonicZero lam (fun z ↦ h z + conj (g z)) ↔
      0 < lam ∧ IsNormalizedAnalytic h ∧ deriv g 0 = 0 ∧
        ∀ z ∈ ball (0 : ℂ) 1, ‖h z - z * deriv h z‖ < lam - ‖g z - z * deriv g z‖ := by
  have heq_h : EqOn (harmonicAnalyticPart (fun z ↦ h z + conj (g z))) h (ball 0 1) :=
    fun z hz ↦ harmonicAnalyticPart_eq_of_add_conj hh hg hg0 (fun _ _ ↦ rfl) hz
  have heq_g : EqOn (harmonicCoanalyticPart (fun z ↦ h z + conj (g z))) g (ball 0 1) :=
    fun z hz ↦ harmonicCoanalyticPart_eq_of_add_conj hh hg hg0 (fun _ _ ↦ rfl) hz
  have hdh : EqOn (deriv (harmonicAnalyticPart (fun z ↦ h z + conj (g z)))) (deriv h) (ball 0 1) :=
    fun z hz ↦ (heq_h.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hdg : EqOn (deriv (harmonicCoanalyticPart (fun z ↦ h z + conj (g z)))) (deriv g)
      (ball 0 1) :=
    fun z hz ↦ (heq_g.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  rw [inOmegaHarmonicZero_iff, isNormalizedHarmonicZero_add_conj_iff hh hg hg0]
  refine ⟨fun ⟨hlam, ⟨hhA, hdg0⟩, hineq⟩ ↦ ⟨hlam, hhA, hdg0, fun z hz ↦ ?_⟩,
    fun ⟨hlam, hhA, hdg0, hineq⟩ ↦ ⟨hlam, ⟨hhA, hdg0⟩, fun z hz ↦ ?_⟩⟩
  · simpa only [heq_h hz, heq_g hz, hdh hz, hdg hz] using hineq z hz
  · simpa only [heq_h hz, heq_g hz, hdh hz, hdg hz] using hineq z hz

/-- The identity mapping $f(z) = z$ belongs to $\Omega_{\mathcal{H}}^0(\lambda)$ for every
$\lambda > 0$. -/
theorem inOmegaHarmonicZero_id {lam : ℝ} (hlam : 0 < lam) :
    InOmegaHarmonicZero lam id := by
  have hfn : (id : ℂ → ℂ) = fun z ↦ id z + conj ((fun _ : ℂ ↦ (0 : ℂ)) z) := by
    ext z; simp
  rw [hfn, inOmegaHarmonicZero_add_conj_iff differentiableOn_id (differentiableOn_const 0) rfl]
  refine ⟨hlam, isNormalizedAnalytic_id, by simp, fun z _ ↦ ?_⟩
  simp [hlam]

/-- **Definition 1.2 (`\label{d2}`, `main.tex:88-91`):**
For $\lambda > 0$, the analytic subclass
$\Omega(\lambda) = \{F \in \mathcal{A} : |F(z) - z F'(z)| < \lambda, \; z \in \mathbb{D}\}$. -/
def InOmegaAnalytic (lam : ℝ) (F : ℂ → ℂ) : Prop :=
  0 < lam ∧ IsNormalizedAnalytic F ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖F z - z * deriv F z‖ < lam

theorem inOmegaAnalytic_def {lam : ℝ} {F : ℂ → ℂ} :
    InOmegaAnalytic lam F ↔
      0 < lam ∧ IsNormalizedAnalytic F ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖F z - z * deriv F z‖ < lam :=
  Iff.rfl

@[simp, grind =]
theorem inOmegaAnalytic_iff {lam : ℝ} {F : ℂ → ℂ} :
    InOmegaAnalytic lam F ↔
      0 < lam ∧ IsNormalizedAnalytic F ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖F z - z * deriv F z‖ < lam :=
  Iff.rfl

/-- The set $\Omega(\lambda)$ of analytic functions satisfying Definition 1.2 (`\label{d2}`). -/
def OmegaAnalytic (lam : ℝ) : Set (ℂ → ℂ) := {F | InOmegaAnalytic lam F}

theorem omegaAnalytic_def (lam : ℝ) :
    OmegaAnalytic lam = {F | InOmegaAnalytic lam F} := by rfl

@[simp, grind =]
theorem mem_omegaAnalytic_iff {lam : ℝ} {F : ℂ → ℂ} :
    F ∈ OmegaAnalytic lam ↔ InOmegaAnalytic lam F := Iff.rfl

/-- The identity function belongs to $\Omega(\lambda)$ for every $\lambda > 0$, so
$\Omega(\lambda)$ is non-empty (`main.tex:92`). -/
theorem inOmegaAnalytic_id {lam : ℝ} (hlam : 0 < lam) : InOmegaAnalytic lam id := by
  refine ⟨hlam, isNormalizedAnalytic_id, fun z _ ↦ ?_⟩
  simp [hlam]

/-- Monotonicity $\Omega(\lambda_1) \subseteq \Omega(\lambda_2)$ when $0 < \lambda_1 \le \lambda_2$
(`main.tex:92`). -/
theorem omegaAnalytic_mono {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    OmegaAnalytic lam₁ ⊆ OmegaAnalytic lam₂ :=
  fun _ ⟨hlam₁, hFA, hineq⟩ ↦ ⟨hlam₁.trans_le hle, hFA, fun z hz ↦ (hineq z hz).trans_le hle⟩

/-- The cubic polynomial witness $F(z) = z + \frac{\lambda z^2}{2} + \frac{\lambda z^3}{4}$ from
equation (1.3) (`main.tex:93-95`). -/
def cubicOmegaWitness (lam : ℝ) (z : ℂ) : ℂ :=
  z + (lam : ℂ) * z ^ 2 / 2 + (lam : ℂ) * z ^ 3 / 4

theorem cubicOmegaWitness_def (lam : ℝ) :
    cubicOmegaWitness lam = fun z ↦ z + (lam : ℂ) * z ^ 2 / 2 + (lam : ℂ) * z ^ 3 / 4 := by rfl

@[simp, grind =]
theorem cubicOmegaWitness_apply (lam : ℝ) (z : ℂ) :
    cubicOmegaWitness lam z = z + (lam : ℂ) * z ^ 2 / 2 + (lam : ℂ) * z ^ 3 / 4 := by rfl

/-- The cubic polynomial (1.3) $F(z) = z + \frac{\lambda z^2}{2} + \frac{\lambda z^3}{4}$ belongs to
$\Omega(\lambda)$ for every $\lambda > 0$ (`main.tex:93-96`). -/
theorem inOmegaAnalytic_cubicOmegaWitness {lam : ℝ} (hlam : 0 < lam) :
    InOmegaAnalytic lam (cubicOmegaWitness lam) := by
  have hd (z : ℂ) : HasDerivAt (cubicOmegaWitness lam)
      (1 + (lam : ℂ) * z + 3 * (lam : ℂ) * z ^ 2 / 4) z := by
    unfold cubicOmegaWitness
    have h1 := hasDerivAt_id z
    have h2 := ((hasDerivAt_pow 2 z).const_mul (lam : ℂ)).div_const (2 : ℂ)
    have h3 := ((hasDerivAt_pow 3 z).const_mul (lam : ℂ)).div_const (4 : ℂ)
    refine ((h1.add h2).add h3).congr_deriv ?_
    push_cast
    ring
  refine ⟨hlam, isNormalizedAnalytic_iff.mpr
    ⟨fun z _ ↦ (hd z).differentiableAt.differentiableWithinAt,
      by simp [cubicOmegaWitness_apply], by simpa using (hd 0).deriv⟩, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [(hd z).deriv, cubicOmegaWitness_apply]
  have hsub : z + (lam : ℂ) * z ^ 2 / 2 + (lam : ℂ) * z ^ 3 / 4 -
      z * (1 + (lam : ℂ) * z + 3 * (lam : ℂ) * z ^ 2 / 4) =
      -((lam : ℂ) / 2 * z ^ 2) - (lam : ℂ) / 2 * z ^ 3 := by ring
  rw [hsub]
  have htri := norm_sub_le (-((lam : ℂ) / 2 * z ^ 2)) ((lam : ℂ) / 2 * z ^ 3)
  simp only [norm_neg, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hlam.le,
    Complex.norm_ofNat, norm_pow] at htri
  have hpow2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hpow3 : ‖z‖ ^ 3 < 1 := by nlinarith [norm_nonneg z, sq_nonneg ‖z‖]
  nlinarith

/-- **Theorem 2.1 (`\label{th1}`, decomposed form, `main.tex:137-153`):**
For $h, g$ holomorphic on `Metric.ball (0 : ℂ) 1` with $g(0) = 0$, the harmonic function
$f(z) = h(z) + \overline{g(z)}$ belongs to $\Omega_{\mathcal{H}}^0(\lambda)$ if and only if
$F_\zeta(z) = h(z) + \zeta g(z)$ belongs to $\Omega(\lambda)$ for every $|\zeta| = 1$. -/
theorem inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice {lam : ℝ} {h g : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball 0 1)) (hg : DifferentiableOn ℂ g (ball 0 1))
    (hg0 : g 0 = 0) :
    InOmegaHarmonicZero lam (fun z ↦ h z + conj (g z)) ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 → InOmegaAnalytic lam (analyticSlice h g ζ) := by
  rw [inOmegaHarmonicZero_add_conj_iff hh hg hg0]
  have hd_slice (ζ : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
      deriv (analyticSlice h g ζ) z = deriv h z + ζ * deriv g z := by
    have hh_at := (hh.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hg_at := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    exact (hh_at.add (hg_at.const_mul ζ)).deriv
  constructor
  · rintro ⟨hlam, hhA, hdg0, hineq⟩ ζ hζ
    refine ⟨hlam, isNormalizedAnalytic_iff.mpr
      ⟨hh.add (hg.const_mul ζ), by simp [analyticSlice_apply, hhA.map_zero, hg0], ?_⟩,
      fun z hz ↦ ?_⟩
    · rw [hd_slice ζ (mem_ball_self one_pos), hhA.deriv_zero, hdg0, mul_zero, add_zero]
    · rw [analyticSlice_apply, hd_slice ζ hz]
      have hrew : h z + ζ * g z - z * (deriv h z + ζ * deriv g z) =
          (h z - z * deriv h z) + ζ * (g z - z * deriv g z) := by ring
      rw [hrew]
      have htri := norm_add_le (h z - z * deriv h z) (ζ * (g z - z * deriv g z))
      rw [norm_mul, hζ, one_mul] at htri
      linarith [hineq z hz]
  · intro hforall
    have h1 := hforall 1 norm_one
    have hm1 := hforall (-1) (by simp)
    have hlam : 0 < lam := h1.1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hh0 : h 0 = 0 := by
      have := h1.2.1.map_zero
      simpa [analyticSlice_apply, hg0] using this
    have hdh0 : deriv h 0 = 1 := by
      have hd1 := h1.2.1.deriv_zero
      have hdm1 := hm1.2.1.deriv_zero
      rw [hd_slice 1 h0, one_mul] at hd1
      rw [hd_slice (-1) h0, neg_one_mul] at hdm1
      linear_combination (hd1 + hdm1) / 2
    have hdg0 : deriv g 0 = 0 := by
      have hd1 := h1.2.1.deriv_zero
      have hdm1 := hm1.2.1.deriv_zero
      rw [hd_slice 1 h0, one_mul] at hd1
      rw [hd_slice (-1) h0, neg_one_mul] at hdm1
      linear_combination (hd1 - hdm1) / 2
    refine ⟨hlam, isNormalizedAnalytic_iff.mpr ⟨hh, hh0, hdh0⟩, hdg0, fun z hz ↦ ?_⟩
    set u : ℂ := h z - z * deriv h z
    set v : ℂ := g z - z * deriv g z
    by_cases hv : v = 0
    · have h1z := h1.2.2 z hz
      rw [analyticSlice_apply, hd_slice 1 hz] at h1z
      have hrew : h z + 1 * g z - z * (deriv h z + 1 * deriv g z) = u + v := by ring
      rw [hrew, hv, add_zero] at h1z
      simpa [hv] using h1z
    · by_cases hu : u = 0
      · have h1z := h1.2.2 z hz
        rw [analyticSlice_apply, hd_slice 1 hz] at h1z
        have hrew : h z + 1 * g z - z * (deriv h z + 1 * deriv g z) = u + v := by ring
        rw [hrew, hu, zero_add] at h1z
        simpa [hu] using h1z
      · set ζ : ℂ := (u / (‖u‖ : ℂ)) * ((‖v‖ : ℂ) / v)
        have hnorm_u : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hnorm_v : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hζ : ‖ζ‖ = 1 := by
          simp only [ζ, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hnorm_u.le,
            Real.norm_of_nonneg hnorm_v.le, div_self hnorm_u.ne', div_self hnorm_v.ne', mul_one]
        have hζv : u + ζ * v = (u / (‖u‖ : ℂ)) * ((‖u‖ : ℂ) + (‖v‖ : ℂ)) := by
          dsimp only [ζ]
          have hu_eq : u = (u / (‖u‖ : ℂ)) * (‖u‖ : ℂ) :=
            (div_mul_cancel₀ u (ofReal_ne_zero.mpr hnorm_u.ne')).symm
          have hv_eq : ((‖v‖ : ℂ) / v) * v = (‖v‖ : ℂ) := div_mul_cancel₀ _ hv
          calc
            u + u / (‖u‖ : ℂ) * ((‖v‖ : ℂ) / v) * v
                = u + (u / (‖u‖ : ℂ)) * (((‖v‖ : ℂ) / v) * v) := by ring
            _ = (u / (‖u‖ : ℂ)) * (‖u‖ : ℂ) + (u / (‖u‖ : ℂ)) * (‖v‖ : ℂ) := by
                rw [hv_eq, ← hu_eq]
            _ = (u / (‖u‖ : ℂ)) * ((‖u‖ : ℂ) + (‖v‖ : ℂ)) := by ring
        have hnorm_sum : ‖u + ζ * v‖ = ‖u‖ + ‖v‖ := by
          rw [hζv, norm_mul, norm_div, norm_real, Real.norm_of_nonneg hnorm_u.le,
            div_self hnorm_u.ne', one_mul, ← ofReal_add, norm_real,
            Real.norm_of_nonneg (by positivity)]
        have hζz := (hforall ζ hζ).2.2 z hz
        rw [analyticSlice_apply, hd_slice ζ hz] at hζz
        have hrew : h z + ζ * g z - z * (deriv h z + ζ * deriv g z) = u + ζ * v := by
          dsimp only [u, v]; ring
        rw [hrew, hnorm_sum] at hζz
        linarith

/-- **Theorem 2.1 (`\label{th1}`, canonical-part form, `main.tex:137-153`):**
For any harmonic mapping $f$ on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$,
$f \in \Omega_{\mathcal{H}}^0(\lambda)$ if and only if
$F_\zeta = h + \zeta g \in \Omega(\lambda)$ for all $|\zeta| = 1$, where $h$ and $g$ are the
canonical analytic and co-analytic parts of $f$. -/
theorem inOmegaHarmonicZero_iff_forall_analyticSlice_inOmegaAnalytic {lam : ℝ} {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    InOmegaHarmonicZero lam f ↔
      ∀ ζ : ℂ, ‖ζ‖ = 1 →
        InOmegaAnalytic lam
          (analyticSlice (harmonicAnalyticPart f) (harmonicCoanalyticPart f) ζ) := by
  have hh := differentiableOn_harmonicAnalyticPart hf
  have hg := differentiableOn_harmonicCoanalyticPart hf
  have hg0 := harmonicCoanalyticPart_zero f
  rw [← inOmegaHarmonicZero_add_conj_iff_forall_analyticSlice hh hg hg0]
  rw [inOmegaHarmonicZero_iff, inOmegaHarmonicZero_add_conj_iff hh hg hg0,
    isNormalizedAnalytic_iff]
  have hh0 : harmonicAnalyticPart f 0 = 0 := by rw [harmonicAnalyticPart_zero, hf0]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨fun ⟨hlam, ⟨⟨_, _, hdh0⟩, hdg0⟩, hineq⟩ ↦
    ⟨hlam, ⟨hh, hh0, by rw [deriv_harmonicAnalyticPart hf h0, hdh0]⟩,
      by rw [deriv_harmonicCoanalyticPart hf h0, hdg0, map_zero], hineq⟩,
    fun ⟨hlam, ⟨_, _, hdh0⟩, hdg0, hineq⟩ ↦
      ⟨hlam, ⟨⟨hf, hf0, by rwa [deriv_harmonicAnalyticPart hf h0] at hdh0⟩,
        by
          have h1 := hdg0
          rw [deriv_harmonicCoanalyticPart hf h0, map_eq_zero] at h1
          exact h1⟩, hineq⟩⟩

end Papers.arxiv_2406_13311

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A Zalik, "On the Hartree-Fock
   Eigenvalue Problem", arXiv:2408.07708, https://arxiv.org/abs/2408.07708. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07708.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import PaperLib.Analysis.HarmonicAnalysis.ConvolutionVanishing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2408_07708.OrbitalRegularity

/-!
# Commutation of the Laplacian and Convolution (Theorems 2 and 3)

This module formalizes Section 3 Theorem 2 (Eqs. (6)–(9)), the Schwartz space admissibility
corollary, and Section 4 Theorem 3 (Eq. (10)) of `f.tex`.

## Main declarations

* `Papers.arxiv_2408_07708.IsIsolatedPointSet`: closed discrete subsets `G ⊆ ℝ³`.
* `Papers.arxiv_2408_07708.tendsto_divDiff2_of_secondDeriv`,
  `Papers.arxiv_2408_07708.tendsto_coordDivDiff2`,
  `Papers.arxiv_2408_07708.tendsto_laplacianDivDiff2`: 1D and 3D Peano convergence
  (Eqs. (8)–(9)).
* `Papers.arxiv_2408_07708.norm_divDiff2_le`: uniform second divided-difference bound.
* `Papers.arxiv_2408_07708.convolution_coordLaplacian_eq_coordLaplacian_convolution`:
  pointwise identity `(∇² ψ ⋆ w) x = ∇² (ψ ⋆ w) x` off `G`.
* `Papers.arxiv_2408_07708.thm2_convolution_c0_uniform`: `C₀` and uniform continuity of
  `(∇² ψ) ⋆ w` and `ψ ⋆ (∇² w)`.
* `Papers.arxiv_2408_07708.thm2a`, `Papers.arxiv_2408_07708.thm2b`: parts (a) and (b) of
  Theorem 2.
* `Papers.arxiv_2408_07708.schwartzMap_admissible`,
  `Papers.arxiv_2408_07708.schwartzMap_satisfies_thm2b`: Schwartz space functions satisfy
  the hypotheses of Theorem 2(b) and Eq. (7).
* `Papers.arxiv_2408_07708.thm3`, `Papers.arxiv_2408_07708.thm3_of_thm2b`,
  `Papers.arxiv_2408_07708.thm3_schwartz`: Theorem 3 (Eq. (10) with repaired factor
  `2 * ε_a`), along with `UniformContinuous` and `C₀` of `ψ_a ⋆ℂ w`.

## Source correspondence

* `f.tex` (`arXiv:2408.07708`): Section 3 Theorem 2 (Eqs. (6)–(9)), Schwartz space inclusion
  (`f.tex:398-407`), and Section 4 Theorem 3 (Eq. (10)).

## Formalization notes

* Eq. (10) (`f.tex:417`) inherits the missing factor of `2` on `ε_a` from Eq. (2) (`f.tex:212`);
  `thm3`, `thm3_of_thm2b`, and `thm3_schwartz` formalize the repaired coefficient `2 * (ε a : ℂ)`.
* `f.tex:423` asserts `∂_j² ψ_a ∈ L²` from the standing assumptions, whereas Theorem 1 proves
  `∇² ψ_a ∈ L²`; `thm3` avoids any unstated `∂_j² ψ_a ∈ L²` hypothesis via
  `thm1_memLp_two_coordLaplacian`.
* `f.tex:411` writes "exist almost everywhere" while applying Theorem 2 (`f.tex:423`), which
  requires second partial differentiability off a closed discrete set `G` (`IsIsolatedPointSet G`)
  along with `hconv_diff` and the standing essential boundedness `∂_j² ψ_a ∈ L^∞` (`f.tex:135–136`);
  `thm3` retains these explicit hypotheses, while `thm3_of_thm2b` and `thm3_schwartz` discharge
  `hconv_diff` and Eq. (7) via Theorem 2(b).
-/

public section

noncomputable section

open Filter InnerProductSpace LineDeriv MeasureTheory Metric Set Topology
open scoped Convolution ENNReal SchwartzMap

namespace Papers.arxiv_2408_07708

/-- Convolution with respect to Lebesgue volume and complex multiplication on `Euclid3`. -/
scoped notation:65 f " ⋆ℂ " g =>
  MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℂ) volume

section IsolatedPointSets

/-- A set of isolated points in `ℝ³` in the sense of `f.tex:305,328`: closed and discrete. -/
def IsIsolatedPointSet (G : Set Euclid3) : Prop :=
  IsClosed G ∧ DiscreteTopology G

theorem isIsolatedPointSet_def (G : Set Euclid3) :
    IsIsolatedPointSet G = (IsClosed G ∧ DiscreteTopology G) := (rfl)

@[simp]
theorem isIsolatedPointSet_iff (G : Set Euclid3) :
    IsIsolatedPointSet G ↔ IsClosed G ∧ DiscreteTopology G := Iff.rfl

theorem IsIsolatedPointSet.isClosed {G : Set Euclid3} (h : IsIsolatedPointSet G) : IsClosed G :=
  h.1

theorem IsIsolatedPointSet.discreteTopology {G : Set Euclid3} (h : IsIsolatedPointSet G) :
    DiscreteTopology G := h.2

theorem IsIsolatedPointSet.countable {G : Set Euclid3} (h : IsIsolatedPointSet G) :
    G.Countable := by
  have : DiscreteTopology G := h.2
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

theorem IsIsolatedPointSet.measure_zero {G : Set Euclid3} (h : IsIsolatedPointSet G) :
    volume G = 0 := h.countable.measure_zero volume

theorem IsIsolatedPointSet.ae_notMem {G : Set Euclid3} (h : IsIsolatedPointSet G) :
    ∀ᵐ x : Euclid3, x ∉ G := by
  rw [ae_iff]; simpa using h.measure_zero

theorem IsIsolatedPointSet.dense_compl {G : Set Euclid3} (h : IsIsolatedPointSet G) :
    Dense Gᶜ := by
  refine Metric.dense_iff.2 fun x r hr ↦ ?_
  by_contra hne; rw [Set.not_nonempty_iff_eq_empty] at hne
  have hsub : Metric.ball x r ⊆ G := fun y hy ↦ by
    by_contra hy_not; exact hne.subset ⟨hy, hy_not⟩
  exact (Metric.measure_ball_pos volume x hr).ne' (measure_mono_null hsub h.measure_zero)

theorem isIsolatedPointSet_empty : IsIsolatedPointSet (∅ : Set Euclid3) :=
  ⟨isClosed_empty, inferInstance⟩

theorem isIsolatedPointSet_of_finite {G : Set Euclid3} (hG : G.Finite) :
    IsIsolatedPointSet G :=
  ⟨hG.isClosed, @Finite.instDiscreteTopology _ _ _ hG.to_subtype⟩

private lemma isolated_open_subset_singleton {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    (x : Euclid3) : ∃ U : Set Euclid3, IsOpen U ∧ x ∈ U ∧ U ∩ G ⊆ {x} := by
  by_cases hx : x ∈ G
  · have : DiscreteTopology G := hG.2
    obtain ⟨U, hUo, hUe⟩ := isOpen_induced_iff.1 (isOpen_discrete ({⟨x, hx⟩} : Set G))
    have hxU : x ∈ U := by
      have : (⟨x, hx⟩ : G) ∈ (Subtype.val ⁻¹' U : Set G) := by rw [hUe]; simp
      exact this
    refine ⟨U, hUo, hxU, fun y ⟨hyU, hyG⟩ ↦ ?_⟩
    have : (⟨y, hyG⟩ : G) ∈ ({⟨x, hx⟩} : Set G) := by rw [← hUe]; exact hyU
    simpa using this
  · exact ⟨Gᶜ, hG.1.isOpen_compl, hx, fun y ⟨hy1, hy2⟩ ↦ False.elim (hy1 hy2)⟩

theorem IsIsolatedPointSet.union {G₁ G₂ : Set Euclid3}
    (h₁ : IsIsolatedPointSet G₁) (h₂ : IsIsolatedPointSet G₂) :
    IsIsolatedPointSet (G₁ ∪ G₂) := by
  refine ⟨h₁.1.union h₂.1, discreteTopology_iff_isOpen_singleton.2 fun ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨U₁, hU₁o, hxU₁, hU₁s⟩ := isolated_open_subset_singleton h₁ x
  obtain ⟨U₂, hU₂o, hxU₂, hU₂s⟩ := isolated_open_subset_singleton h₂ x
  refine isOpen_induced_iff.2 ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, ?_⟩
  ext ⟨y, hy⟩
  simp only [mem_preimage, mem_inter_iff, mem_singleton_iff, Subtype.mk.injEq]
  refine ⟨fun ⟨hy1, hy2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hxU₁, hxU₂⟩⟩
  rcases hy with hy1G | hy2G
  · exact hU₁s ⟨hy1, hy1G⟩
  · exact hU₂s ⟨hy2, hy2G⟩

end IsolatedPointSets

section DividedDifferences1D

private lemma divDiff2_real_component_bound {g g' : ℝ → ℂ} {g''₀ : ℂ} (L : ℂ →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 1) {δ r ε : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hg : ∀ t : ℝ, |t| < δ → HasDerivAt g (g' t) t)
    (hslope : ∀ u : ℝ, 0 < |u| → |u| < r → ‖(u : ℂ)⁻¹ * (g' u - g' 0) - g''₀‖ < ε / 3)
    {η : ℝ} (hη0 : η ≠ 0) (hηδ : |η| < δ / 2) (hηr : |η| < r / 2) :
    |L (divDiff2 g η - (1 / 2 : ℝ) • g''₀)| < ε / 2 := by
  let F : ℝ → ℝ := fun t ↦ L (g (2 * t) - (2 : ℝ) • g t + g 0)
  let F' : ℝ → ℝ := fun t ↦ 2 * L (g' (2 * t) - g' t)
  have hF_deriv : ∀ t : ℝ, |t| < δ / 2 → HasDerivAt F (F' t) t := fun t ht ↦ by
    have hmul : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h1 := (hg (2 * t) (by rw [abs_mul, abs_of_pos two_pos]; linarith)).scomp t hmul
    have h2 := (hg t (ht.trans (half_lt_self hδ))).const_smul (2 : ℝ)
    have h3 : HasDerivAt (fun u : ℝ ↦ g (2 * u) - (2 : ℝ) • g u + g 0)
        ((2 : ℝ) • (g' (2 * t) - g' t)) t := by
      simpa [smul_sub] using (h1.sub h2).add_const (g 0)
    have h4 := L.hasFDerivAt.comp_hasDerivAt t h3
    dsimp [F, F']; rwa [← smul_eq_mul, ← map_smul]
  have hF0 : F 0 = 0 := by simp [F, two_smul]
  have hFη : F η = L (g 0 - (2 : ℝ) • g η + g (2 * η)) := by dsimp [F]; congr 1; abel
  have hIcc : ∀ {a b : ℝ}, |a| < δ / 2 → |b| < δ / 2 → a < b → ∃ c ∈ Ioo a b,
      (2 * b ^ 2 - 2 * a ^ 2) * F' c = (F b - F a) * (4 * c) := fun ha hb hab ↦
    exists_ratio_hasDerivAt_eq_ratio_slope F F' hab
      (fun t ht ↦ (hF_deriv t (abs_lt.2 ⟨by linarith [ht.1, (abs_lt.1 ha).1],
        by linarith [ht.2, (abs_lt.1 hb).2]⟩)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hF_deriv t (abs_lt.2 ⟨by linarith [ht.1, (abs_lt.1 ha).1],
        by linarith [ht.2, (abs_lt.1 hb).2]⟩))
      (fun t ↦ 2 * t ^ 2) (fun t ↦ 4 * t)
      (continuous_const.mul (continuous_pow 2)).continuousOn
      fun t _ ↦ by convert (hasDerivAt_pow 2 t).const_mul (2 : ℝ) using 1; ring
  have hc_exists : ∃ c : ℝ, 0 < |c| ∧ |c| < |η| ∧
      (2 * η ^ 2) * (2 * L (g' (2 * c) - g' c)) =
        L (g 0 - (2 : ℝ) • g η + g (2 * η)) * (4 * c) := by
    rcases lt_or_gt_of_ne hη0 with hneg | hpos
    · obtain ⟨c, hc, hr⟩ := hIcc hηδ (by simpa using half_pos hδ) hneg
      refine ⟨c, abs_pos.2 hc.2.ne, ?_, by simp only [hF0, hFη, zero_sub, F'] at hr; linarith⟩
      rw [abs_of_neg hc.2, abs_of_neg hneg]; linarith [hc.1]
    · obtain ⟨c, hc, hr⟩ := hIcc (by simpa using half_pos hδ) hηδ hpos
      refine ⟨c, abs_pos.2 hc.1.ne', ?_, by simp only [hF0, hFη, sub_zero, F'] at hr; linarith⟩
      rw [abs_of_pos hc.1, abs_of_pos hpos]; exact hc.2
  obtain ⟨c, hc_pos, hc_lt, hratio⟩ := hc_exists
  have hc0 : c ≠ 0 := abs_pos.1 hc_pos
  have hdiv_eq : L (divDiff2 g η) = L ((2 * (c : ℂ))⁻¹ * (g' (2 * c) - g' c)) := by
    rw [divDiff2_def, map_smul, smul_eq_mul]
    have hre : (2 * (c : ℂ))⁻¹ * (g' (2 * c) - g' c) = (2 * c)⁻¹ • (g' (2 * c) - g' c) := by
      rw [Complex.real_smul]; push_cast; rfl
    rw [hre, map_smul, smul_eq_mul]
    field_simp [show (2 : ℝ) * η ^ 2 ≠ 0 by positivity, mul_ne_zero two_ne_zero hc0]; linarith
  have hdiff_c : ‖(2 * (c : ℂ))⁻¹ * (g' (2 * c) - g' c) - (1 / 2 : ℝ) • g''₀‖ < ε / 2 := by
    have hA := hslope (2 * c) (by rw [abs_mul, abs_of_pos two_pos]; positivity)
      (by rw [abs_mul, abs_of_pos two_pos]; linarith [hηr, half_lt_self hr])
    have hB := hslope c hc_pos (hc_lt.trans (hηr.trans (half_lt_self hr)))
    have hid : (2 * (c : ℂ))⁻¹ * (g' (2 * c) - g' c) - (1 / 2 : ℝ) • g''₀ =
        (((2 * c : ℝ) : ℂ)⁻¹ * (g' (2 * c) - g' 0) - g''₀) -
          (1 / 2 : ℂ) * ((c : ℂ)⁻¹ * (g' c - g' 0) - g''₀) := by
      rw [Complex.real_smul]; push_cast; field_simp [hc0]; ring
    rw [hid]
    calc ‖(((2 * c : ℝ) : ℂ)⁻¹ * (g' (2 * c) - g' 0) - g''₀) -
            (1 / 2 : ℂ) * ((c : ℂ)⁻¹ * (g' c - g' 0) - g''₀)‖
        ≤ ‖((2 * c : ℝ) : ℂ)⁻¹ * (g' (2 * c) - g' 0) - g''₀‖ +
            (1 / 2 : ℝ) * ‖(c : ℂ)⁻¹ * (g' c - g' 0) - g''₀‖ := by
          refine (norm_sub_le _ _).trans_eq ?_; rw [norm_mul]; norm_num
      _ < ε / 3 + (1 / 2 : ℝ) * (ε / 3) := by linarith
      _ = ε / 2 := by ring
  rw [map_sub, hdiv_eq, ← map_sub, ← Real.norm_eq_abs]
  exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))).trans_lt
    (by simpa using hdiff_c)

/-- **1D Peano convergence for second divided differences** (`\eqref{eq8}` / `\eqref{eq9}`):
if `g : ℝ → ℂ` has derivative `g'` on a neighborhood of `0` and `g'` has derivative `g''₀` at `0`,
then `divDiff2 g η → (1 / 2) • g''₀` as `η → 0`, `η ≠ 0`. -/
theorem tendsto_divDiff2_of_secondDeriv {g g' : ℝ → ℂ} {g''₀ : ℂ}
    (hg : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt g (g' t) t) (hg' : HasDerivAt g' g''₀ 0) :
    Tendsto (fun η : ℝ ↦ divDiff2 g η) (𝓝[≠] 0) (𝓝 ((1 / 2 : ℝ) • g''₀)) := by
  obtain ⟨δ, hδ, hgδ⟩ := Metric.eventually_nhds_iff.1 hg
  have hslope_lim : Tendsto (fun u : ℝ ↦ (u : ℂ)⁻¹ * (g' u - g' 0)) (𝓝[≠] 0) (𝓝 g''₀) :=
    (hasDerivAt_iff_tendsto_slope.1 hg').congr'
      (eventually_mem_nhdsWithin.mono fun u _ ↦ by simp [slope_def_module, Complex.real_smul])
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope_lim ⊢
  intro ε hε
  obtain ⟨r, hr, hslope_r⟩ := hslope_lim (ε / 3) (by positivity)
  refine ⟨min (δ / 2) (r / 2), lt_min (half_pos hδ) (half_pos hr), fun {η} hη0 hη_lt ↦ ?_⟩
  have hre_bd : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by simpa using Complex.abs_re_le_norm z
  have him_bd : ‖Complex.imCLM‖ ≤ 1 :=
    Complex.imCLM.opNorm_le_bound zero_le_one fun z ↦ by simpa using Complex.abs_im_le_norm z
  have hslope' : ∀ u : ℝ, 0 < |u| → |u| < r → ‖(u : ℂ)⁻¹ * (g' u - g' 0) - g''₀‖ < ε / 3 :=
    fun u hu0 hur ↦ by
      simpa [dist_eq_norm] using hslope_r (abs_pos.1 hu0)
        (by simpa [Real.dist_eq, sub_zero] using hur)
  have hg_ball : ∀ t : ℝ, |t| < δ → HasDerivAt g (g' t) t := fun t ht ↦
    hgδ (by simpa [Real.dist_eq, sub_zero] using ht)
  have hηδ : |η| < δ / 2 := by
    simpa [Real.dist_eq, sub_zero] using hη_lt.trans_le (min_le_left _ _)
  have hηr : |η| < r / 2 := by
    simpa [Real.dist_eq, sub_zero] using hη_lt.trans_le (min_le_right _ _)
  have hre := divDiff2_real_component_bound Complex.reCLM hre_bd hδ hr hg_ball hslope' hη0 hηδ hηr
  have him := divDiff2_real_component_bound Complex.imCLM him_bd hδ hr hg_ball hslope' hη0 hηδ hηr
  rw [Complex.reCLM_apply] at hre; rw [Complex.imCLM_apply] at him; rw [dist_eq_norm]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

/-- Coordinate Peano convergence: `coordDivDiff2 j f x η → (1 / 2) * partialDeriv2 j f x`. -/
theorem tendsto_coordDivDiff2 {j : Fin 3} {f : Euclid3 → ℂ} {x : Euclid3}
    (hf : SecondPartialDifferentiableAt j f x) :
    Tendsto (fun η : ℝ ↦ coordDivDiff2 j f x η) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℂ) * partialDeriv2 j f x)) := by
  let g : ℝ → ℂ := fun t ↦ f (x + t • dirVec j)
  have hg : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt g (deriv g t) t :=
    hf.eventually_line.mono fun t ht ↦ ht.hasDerivAt
  have hg' : HasDerivAt (deriv g) (partialDeriv2 j f x) 0 := by
    rw [partialDeriv2_eq_deriv]; exact hf.deriv_differentiableAt.hasDerivAt
  simpa [coordDivDiff2_def, g, Complex.real_smul] using tendsto_divDiff2_of_secondDeriv hg hg'

/-- Laplacian Peano convergence (`\eqref{eq8}`):
`laplacianDivDiff2 f x η → (1 / 2) * coordLaplacian f x` as `η → 0`, `η ≠ 0`. -/
theorem tendsto_laplacianDivDiff2 {f : Euclid3 → ℂ} {x : Euclid3}
    (hf : ∀ j : Fin 3, SecondPartialDifferentiableAt j f x) :
    Tendsto (fun η : ℝ ↦ laplacianDivDiff2 f x η) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℂ) * coordLaplacian f x)) := by
  have h := ((tendsto_coordDivDiff2 (hf 0)).add (tendsto_coordDivDiff2 (hf 1))).add
    (tendsto_coordDivDiff2 (hf 2))
  simpa [laplacianDivDiff2_def, coordLaplacian_def, Fin.sum_univ_three,
    mul_add, add_assoc] using h

private lemma measurable_deriv_of_differentiable {f : ℝ → ℂ}
    (hf : ∀ t : ℝ, DifferentiableAt ℝ f t) : Measurable (deriv f) := by
  have hcont : Continuous f := Differentiable.continuous hf
  let q : ℕ → ℝ → ℂ :=
    fun k t ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)⁻¹ * (f (t + 1 / ((k : ℝ) + 1)) - f t)
  have hq_meas : ∀ k : ℕ, Measurable (q k) := fun k ↦
    measurable_const.mul ((hcont.comp (continuous_id.add continuous_const)).sub hcont).measurable
  have hq_lim : ∀ t : ℝ, Tendsto (fun k : ℕ ↦ q k t) atTop (𝓝 (deriv f t)) := fun t ↦ by
    have hcont_t : Continuous (fun h : ℝ ↦ t + h) := continuous_const.add continuous_id
    have hadd0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
      have h0 : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 (t + 0)) := hcont_t.continuousAt.tendsto
      rw [add_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    have hadd : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝[≠] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hadd0
        (eventually_mem_nhdsWithin.mono fun h hh ↦ add_ne_left.2 hh)
    have hslope : Tendsto (fun h : ℝ ↦ (h : ℂ)⁻¹ * (f (t + h) - f t))
        (𝓝[≠] 0) (𝓝 (deriv f t)) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 (hf t).hasDerivAt).comp hadd).congr' ?_
      filter_upwards [eventually_mem_nhdsWithin] with h _
      simp [slope_def_module, Complex.real_smul, add_sub_cancel_left]
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun k ↦ one_div_ne_zero (by positivity))
    exact (hslope.comp hinv).congr' (.of_forall fun k ↦ rfl)
  exact measurable_of_tendsto_metrizable hq_meas (tendsto_pi_nhds.2 hq_lim)

/-- Uniform 1D second divided-difference bound: if `g''` is bounded a.e. by `M`, then
`‖divDiff2 g η‖ ≤ (1 / 2) * M` for all `η ≠ 0`. -/
theorem norm_divDiff2_le {g : ℝ → ℂ} {M : ℝ}
    (hg1 : ∀ t : ℝ, DifferentiableAt ℝ g t)
    (hg2 : ∀ t : ℝ, DifferentiableAt ℝ (deriv g) t)
    (hbd : ∀ᵐ t : ℝ, ‖deriv (deriv g) t‖ ≤ M) {η : ℝ} (hη : η ≠ 0) :
    ‖divDiff2 g η‖ ≤ (1 / 2 : ℝ) * M := by
  have hg'_cont : Continuous (deriv g) := Differentiable.continuous hg2
  have hg''_meas := measurable_deriv_of_differentiable hg2
  have hg''_int : ∀ a b : ℝ, IntervalIntegrable (deriv (deriv g)) volume a b := fun a b ↦ by
    have hio : ∀ u v : ℝ, u ≤ v → IntervalIntegrable (deriv (deriv g)) volume u v := fun u v huv ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
        (IntegrableOn.of_bound measure_Ioc_lt_top hg''_meas.aestronglyMeasurable M
          (ae_restrict_of_ae hbd))
    rcases le_total a b with hab | hba
    · exact hio a b hab
    · exact (hio b a hba).symm
  have hderiv_diff : ∀ t : ℝ, ‖deriv g (t + η) - deriv g t‖ ≤ M * |η| := fun t ↦ by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hg2 u).hasDerivAt)
      (hg''_int t (t + η))]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const_ae
      (hbd.mono fun u hu _ ↦ hu)).trans_eq (by simp [add_sub_cancel_left])
  let h : ℝ → ℂ := fun t ↦ g (t + η) - g t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (deriv g (t + η) - deriv g t) t := fun t ↦ by
    have h1 := (hg1 (t + η)).hasDerivAt.scomp t ((hasDerivAt_id' t).add_const η)
    rw [one_smul] at h1
    change HasDerivAt (fun x ↦ (g ∘ fun u ↦ u + η) x - g x) (deriv g (t + η) - deriv g t) t
    exact h1.fun_sub (hg1 t).hasDerivAt
  have hh_int : IntervalIntegrable (fun t : ℝ ↦ deriv g (t + η) - deriv g t) volume 0 η :=
    ((hg'_cont.comp (continuous_id.add continuous_const)).sub hg'_cont).intervalIntegrable 0 η
  have hval : g 0 - (2 : ℝ) • g η + g (2 * η) =
      ∫ t in (0 : ℝ)..η, (deriv g (t + η) - deriv g t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hh_deriv t) hh_int]
    simp only [h, zero_add, two_mul, two_smul]; abel
  have hbound_num : ‖g 0 - (2 : ℝ) • g η + g (2 * η)‖ ≤ M * η ^ 2 := by
    rw [hval]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hderiv_diff t).trans_eq ?_
    rw [sub_zero, mul_assoc, ← sq, sq_abs]
  rw [divDiff2_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by positivity))]
  calc (2 * η ^ 2)⁻¹ * ‖g 0 - (2 : ℝ) • g η + g (2 * η)‖
      ≤ (2 * η ^ 2)⁻¹ * (M * η ^ 2) := mul_le_mul_of_nonneg_left hbound_num (by positivity)
    _ = (1 / 2 : ℝ) * M := by field_simp [hη]

end DividedDifferences1D

section LineSlices

private def lineEquiv (j : Fin 3) : Euclid3 ≃ᵐ (Fin 2 → ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j)).trans
    MeasurableEquiv.prodComm

private def lineOrigin (j : Fin 3) (y' : Fin 2 → ℝ) : Euclid3 :=
  (lineEquiv j).symm (y', 0)

private lemma measurePreserving_lineEquiv (j : Fin 3) :
    MeasurePreserving (lineEquiv j) volume (volume.prod volume) :=
  (Measure.measurePreserving_swap.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) j)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

private lemma lineEquiv_symm_eq (j : Fin 3) (p : (Fin 2 → ℝ) × ℝ) :
    (lineEquiv j).symm p = lineOrigin j p.1 + p.2 • dirVec j := by
  ext k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dirVec_apply]
  change Fin.insertNth (α := fun _ ↦ ℝ) j p.2 p.1 k =
    Fin.insertNth (α := fun _ ↦ ℝ) j (0 : ℝ) p.1 k + p.2 * if k = j then 1 else 0
  by_cases hkj : k = j
  · subst hkj; simp
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj; simp [Fin.succAbove_ne j m]

private lemma ae_norm_le_of_memLp_top {E : Type*} [NormedAddCommGroup E] {f : Euclid3 → E}
    (hf : MemLp f ∞ volume) :
    ∀ᵐ z : Euclid3, ‖f z‖ ≤ (eLpNorm f ∞ volume).toReal := by
  have htop : eLpNormEssSup f volume ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with z hz
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable,
    ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal htop, ofReal_norm]
  exact hz

private lemma differentiableAt_of_translate_zero {φ : ℝ → ℂ} {t : ℝ}
    (h : DifferentiableAt ℝ (fun v : ℝ ↦ φ (v + t)) 0) : DifferentiableAt ℝ φ t := by
  have ht0 : DifferentiableAt ℝ (fun v : ℝ ↦ φ (v + t)) (t - t) := by
    simpa only [sub_self] using h
  exact (DifferentiableAt.comp (f := fun v : ℝ ↦ v - t) t ht0
    (differentiableAt_id.sub_const t)).congr_of_eventuallyEq (.of_forall fun v ↦ by simp)

private lemma line_secondDeriv_props {f : Euclid3 → ℂ} {j : Fin 3} {x₀ : Euclid3}
    (hf : ∀ t : ℝ, SecondPartialDifferentiableAt j f (x₀ + t • dirVec j)) :
    let g : ℝ → ℂ := fun t ↦ f (x₀ + t • dirVec j)
    (∀ t : ℝ, DifferentiableAt ℝ g t) ∧
      (∀ t : ℝ, DifferentiableAt ℝ (deriv g) t) ∧
      (∀ t : ℝ, deriv g t = partialDeriv j f (x₀ + t • dirVec j)) ∧
      (∀ t : ℝ, deriv (deriv g) t = partialDeriv2 j f (x₀ + t • dirVec j)) := by
  intro g
  have hshift : ∀ t : ℝ, (fun u : ℝ ↦ f ((x₀ + t • dirVec j) + u • dirVec j)) =
      fun u ↦ g (u + t) := fun t ↦ by ext u; simp [g, add_assoc, ← add_smul, add_comm t u]
  have hde : ∀ t : ℝ, (fun v : ℝ ↦ deriv (fun u : ℝ ↦ f ((x₀ + t • dirVec j) + u • dirVec j)) v) =
      fun v ↦ deriv g (v + t) := fun t ↦ by
    ext v; rw [hshift t]; exact deriv_comp_add_const g t v
  refine ⟨fun t ↦ differentiableAt_of_translate_zero <| by
      simpa only [hshift t] using (hf t).partialDifferentiableAt.differentiableAt,
    fun t ↦ differentiableAt_of_translate_zero <| by
      have ht := (hf t).deriv_differentiableAt; rwa [hde t] at ht,
    fun t ↦ (partialDeriv_line_eq_deriv j f t x₀).symm,
    fun t ↦ by
      rw [partialDeriv2_eq_deriv, hde t]
      simpa [zero_add] using (deriv_comp_add_const (deriv g) t 0).symm⟩

private lemma ae_line_avoid_of_countable {G : Set Euclid3} (hG : G.Countable) (j : Fin 3) :
    ∀ᵐ y' : Fin 2 → ℝ, ∀ t : ℝ, lineOrigin j y' + t • dirVec j ∉ G := by
  let proj : Euclid3 → Fin 2 → ℝ := fun z ↦ (lineEquiv j z).1
  have hae : ∀ᵐ y' : Fin 2 → ℝ, y' ∉ proj '' G := by
    rw [ae_iff]; convert (hG.image proj).measure_zero volume using 2; ext y'; simp
  filter_upwards [hae] with y' hy' t hmem
  apply hy'
  refine ⟨lineOrigin j y' + t • dirVec j, hmem, ?_⟩
  rw [← lineEquiv_symm_eq j (y', t)]; simp [proj]

private lemma ae_sub_line_of_ae_slice {P : (Fin 2 → ℝ) → Prop} (j : Fin 3) (x : Euclid3)
    (hP : ∀ᵐ y' : Fin 2 → ℝ, P y') :
    ∀ᵐ s : Euclid3, P (lineEquiv j (x - s)).1 :=
  (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae <|
    (measurePreserving_lineEquiv j).quasiMeasurePreserving.ae <|
      (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure (Fin 2 → ℝ))) (ν := (volume : Measure ℝ))).ae hP

private lemma ae_sub_line_avoid_of_countable {G : Set Euclid3} (hG : G.Countable)
    (j : Fin 3) (x : Euclid3) :
    ∀ᵐ s : Euclid3, ∀ t : ℝ, x - s + t • dirVec j ∉ G := by
  filter_upwards [ae_sub_line_of_ae_slice j x (ae_line_avoid_of_countable hG j)] with s hs t
  have hxs : x - s = lineOrigin j (lineEquiv j (x - s)).1 +
      (lineEquiv j (x - s)).2 • dirVec j := by
    rw [← lineEquiv_symm_eq j (lineEquiv j (x - s)), (lineEquiv j).symm_apply_apply]
  rw [hxs, add_assoc, ← add_smul]; exact hs _

private lemma ae_norm_coordDivDiff2_le {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    {ψ : Euclid3 → ℂ} (hψ_diff : ∀ j : Fin 3, ∀ y ∉ G, SecondPartialDifferentiableAt j ψ y)
    (hψ2_top : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) ∞ volume)
    (j : Fin 3) (x : Euclid3) :
    ∀ᵐ s : Euclid3, ∀ η : ℝ, η ≠ 0 →
      ‖coordDivDiff2 j ψ (x - s) η‖ ≤
        (1 / 2 : ℝ) * (eLpNorm (partialDeriv2 j ψ) ∞ volume).toReal := by
  let M := (eLpNorm (partialDeriv2 j ψ) ∞ volume).toReal
  have hbd_p : ∀ᵐ p : (Fin 2 → ℝ) × ℝ,
      ‖partialDeriv2 j ψ (lineOrigin j p.1 + p.2 • dirVec j)‖ ≤ M := by
    have hq := (measurePreserving_lineEquiv j).symm.quasiMeasurePreserving.ae
      (ae_norm_le_of_memLp_top (hψ2_top j))
    filter_upwards [hq] with p hp; rwa [← lineEquiv_symm_eq j p]
  have hgood_y' :=
    (ae_line_avoid_of_countable hG.countable j).and (Measure.ae_ae_of_ae_prod hbd_p)
  filter_upwards [ae_sub_line_of_ae_slice j x hgood_y'] with s ⟨hs_avoid, hs_bd⟩ η hη0
  set y' : Fin 2 → ℝ := (lineEquiv j (x - s)).1
  set t₀ : ℝ := (lineEquiv j (x - s)).2
  have hxs : x - s = lineOrigin j y' + t₀ • dirVec j := by
    rw [← lineEquiv_symm_eq j (lineEquiv j (x - s)), (lineEquiv j).symm_apply_apply]
  have hline : ∀ u : ℝ, SecondPartialDifferentiableAt j ψ ((x - s) + u • dirVec j) := fun u ↦
    hψ_diff j ((x - s) + u • dirVec j) (by rw [hxs, add_assoc, ← add_smul]; exact hs_avoid (t₀ + u))
  obtain ⟨hg1, hg2, _, hg4⟩ := line_secondDeriv_props hline
  have hg_bd : ∀ᵐ u : ℝ, ‖deriv (deriv fun v ↦ ψ ((x - s) + v • dirVec j)) u‖ ≤ M := by
    filter_upwards [(measurePreserving_add_left volume t₀).quasiMeasurePreserving.ae hs_bd]
      with u hu
    rw [hg4 u, hxs, add_assoc, ← add_smul]; exact hu
  rw [coordDivDiff2_def]
  exact norm_divDiff2_le hg1 hg2 hg_bd hη0

end LineSlices

section LaplacianConvolution

private lemma memLp_coordLaplacian {p : ℝ≥0∞} {f : Euclid3 → ℂ}
    (hf : ∀ j : Fin 3, MemLp (partialDeriv2 j f) p volume) :
    MemLp (coordLaplacian f) p volume := by
  have heq : coordLaplacian f = (partialDeriv2 0 f + partialDeriv2 1 f) + partialDeriv2 2 f := by
    ext x; simp [coordLaplacian_def, Fin.sum_univ_three, add_assoc]
  rw [heq]; exact ((hf 0).add (hf 1)).add (hf 2)

private lemma convolution_eq_integral_swap {f g : Euclid3 → ℂ} (x : Euclid3) :
    (f ⋆ℂ g) x = ∫ s : Euclid3, f (x - s) * g s := by
  rw [MeasureTheory.convolution_eq_swap]; rfl

private lemma integrable_mul_sub_of_memLp_top_integrable {f g : Euclid3 → ℂ}
    (hf : MemLp f ∞ volume) (hg : Integrable g volume) (y : Euclid3) :
    Integrable (fun s : Euclid3 ↦ f (y - s) * g s) volume :=
  (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ)
    (memLp_one_iff_integrable.2 hg) hf y).integrable.congr (.of_forall fun s ↦ by simp [mul_comm])

private lemma integrable_mul_sub_of_memLp_two {f g : Euclid3 → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (y : Euclid3) :
    Integrable (fun s : Euclid3 ↦ f (y - s) * g s) volume := by
  have : ENNReal.HolderConjugate 2 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  exact (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ)
    hg hf y).integrable.congr (.of_forall fun s ↦ by simp [mul_comm])

/-- **Theorem 2 pointwise commutation identity** (`\eqref{eq8}`–`\eqref{eq9}`):
if `ψ, ∂_j² ψ` exist outside a closed discrete set `G`, `ψ ∈ L^∞`, `∂_j² ψ ∈ L^∞`, `w ∈ L¹`,
and `ψ ⋆ℂ w` is twice partially differentiable outside `G`, then `(∇² ψ ⋆ℂ w) x = ∇² (ψ ⋆ℂ w) x`
for every `x ∉ G`. -/
theorem convolution_coordLaplacian_eq_coordLaplacian_convolution
    {G : Set Euclid3} (hG : IsIsolatedPointSet G) {ψ w : Euclid3 → ℂ}
    (hψ_diff : ∀ j : Fin 3, ∀ y ∉ G, SecondPartialDifferentiableAt j ψ y)
    (hψ_top : MemLp ψ ∞ volume)
    (hψ2_top : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) ∞ volume)
    (hw_int : Integrable w volume)
    (hconv_diff : ∀ j : Fin 3, ∀ y ∉ G, SecondPartialDifferentiableAt j (ψ ⋆ℂ w) y)
    {x : Euclid3} (hx : x ∉ G) :
    (coordLaplacian ψ ⋆ℂ w) x = coordLaplacian (ψ ⋆ℂ w) x := by
  let Mj : Fin 3 → ℝ := fun j ↦ (eLpNorm (partialDeriv2 j ψ) ∞ volume).toReal
  let M : ℝ := (1 / 2 : ℝ) * ∑ j : Fin 3, Mj j
  have hcoord : ∀ (j : Fin 3) (η : ℝ),
      Integrable (fun s : Euclid3 ↦ coordDivDiff2 j ψ (x - s) η * w s) volume ∧
        coordDivDiff2 j (ψ ⋆ℂ w) x η = ∫ s : Euclid3, coordDivDiff2 j ψ (x - s) η * w s := by
    intro j η
    have hi0 := integrable_mul_sub_of_memLp_top_integrable hψ_top hw_int x
    have hi1 := integrable_mul_sub_of_memLp_top_integrable hψ_top hw_int (x + η • dirVec j)
    have hi2 :=
      integrable_mul_sub_of_memLp_top_integrable hψ_top hw_int (x + (2 * η) • dirVec j)
    have hi1s : Integrable (fun s : Euclid3 ↦ (2 : ℝ) • (ψ (x + η • dirVec j - s) * w s))
        volume := hi1.smul (2 : ℝ)
    have hi01 : Integrable
        (fun s : Euclid3 ↦ ψ (x - s) * w s - (2 : ℝ) • (ψ (x + η • dirVec j - s) * w s))
        volume := hi0.sub hi1s
    have hpt : (fun s : Euclid3 ↦ coordDivDiff2 j ψ (x - s) η * w s) =
        fun s ↦ (2 * η ^ 2)⁻¹ • (ψ (x - s) * w s -
          (2 : ℝ) • (ψ (x + η • dirVec j - s) * w s) + ψ (x + (2 * η) • dirVec j - s) * w s) := by
      ext s; simp only [coordDivDiff2_def, divDiff2_def, zero_smul, add_zero, Complex.real_smul]
      rw [show x - s + η • dirVec j = x + η • dirVec j - s by abel,
        show x - s + (2 * η) • dirVec j = x + (2 * η) • dirVec j - s by abel]; ring
    refine ⟨((hi01.add hi2).smul (2 * η ^ 2)⁻¹).congr (.of_forall fun s ↦ (congrFun hpt s).symm),
      ?_⟩
    symm
    calc ∫ s : Euclid3, coordDivDiff2 j ψ (x - s) η * w s
        = (2 * η ^ 2)⁻¹ • ((∫ s, ψ (x - s) * w s) -
            (2 : ℝ) • (∫ s, ψ (x + η • dirVec j - s) * w s) +
            (∫ s, ψ (x + (2 * η) • dirVec j - s) * w s)) := by
          rw [hpt, integral_smul, integral_add hi01 hi2, integral_sub hi0 hi1s, integral_smul]
      _ = coordDivDiff2 j (ψ ⋆ℂ w) x η := by
          simp [coordDivDiff2_def, divDiff2_def, convolution_eq_integral_swap]
  have hdd_eq : ∀ η : ℝ, laplacianDivDiff2 (ψ ⋆ℂ w) x η =
        ∫ s : Euclid3, laplacianDivDiff2 ψ (x - s) η * w s := fun η ↦ by
    rw [laplacianDivDiff2_def, Fin.sum_univ_three, (hcoord 0 η).2, (hcoord 1 η).2, (hcoord 2 η).2]
    have hd01 : Integrable (fun s : Euclid3 ↦
        coordDivDiff2 0 ψ (x - s) η * w s + coordDivDiff2 1 ψ (x - s) η * w s) volume :=
      (hcoord 0 η).1.add (hcoord 1 η).1
    symm
    calc ∫ s : Euclid3, laplacianDivDiff2 ψ (x - s) η * w s
        = ∫ s : Euclid3, (coordDivDiff2 0 ψ (x - s) η * w s +
            coordDivDiff2 1 ψ (x - s) η * w s) + coordDivDiff2 2 ψ (x - s) η * w s :=
          integral_congr_ae (.of_forall fun s ↦ by
            simp [laplacianDivDiff2_def, Fin.sum_univ_three, add_mul, add_assoc])
      _ = _ := by rw [integral_add hd01 (hcoord 2 η).1, integral_add (hcoord 0 η).1 (hcoord 1 η).1]
  have hmeas : ∀ᶠ η : ℝ in 𝓝[≠] 0,
      AEStronglyMeasurable (fun s : Euclid3 ↦ laplacianDivDiff2 ψ (x - s) η * w s) volume :=
    .of_forall fun η ↦ ((((hcoord 0 η).1.add (hcoord 1 η).1).add (hcoord 2 η).1).congr
      (.of_forall fun s ↦ by simp [laplacianDivDiff2_def, Fin.sum_univ_three, add_mul,
        add_assoc])).aestronglyMeasurable
  have hbd_ae : ∀ᶠ η : ℝ in 𝓝[≠] 0, ∀ᵐ s : Euclid3,
      ‖laplacianDivDiff2 ψ (x - s) η * w s‖ ≤ M * ‖w s‖ := by
    filter_upwards [eventually_mem_nhdsWithin] with η hη0
    filter_upwards [ae_norm_coordDivDiff2_le hG hψ_diff hψ2_top 0 x,
      ae_norm_coordDivDiff2_le hG hψ_diff hψ2_top 1 x,
      ae_norm_coordDivDiff2_le hG hψ_diff hψ2_top 2 x] with s hs0 hs1 hs2
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hsum_le : ‖laplacianDivDiff2 ψ (x - s) η‖ ≤
        ∑ j : Fin 3, ‖coordDivDiff2 j ψ (x - s) η‖ := by
      rw [laplacianDivDiff2_def]; exact norm_sum_le Finset.univ _
    have h0 := hs0 η hη0; have h1 := hs1 η hη0; have h2 := hs2 η hη0
    simp only [M, Mj, Fin.sum_univ_three] at hsum_le h0 h1 h2 ⊢; linarith
  have hlim_ae : ∀ᵐ s : Euclid3,
      Tendsto (fun η : ℝ ↦ laplacianDivDiff2 ψ (x - s) η * w s) (𝓝[≠] 0)
        (𝓝 ((1 / 2 : ℂ) * coordLaplacian ψ (x - s) * w s)) := by
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      hG.ae_notMem] with s hs
    exact (tendsto_laplacianDivDiff2 fun j ↦ hψ_diff j (x - s) hs).mul_const (w s)
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (fun s : Euclid3 ↦ M * ‖w s‖) hmeas hbd_ae (hw_int.norm.const_mul M) hlim_ae
  have hdct' : Tendsto (fun η : ℝ ↦ laplacianDivDiff2 (ψ ⋆ℂ w) x η) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℂ) * (coordLaplacian ψ ⋆ℂ w) x)) := by
    refine hdct.congr' (.of_forall fun η ↦ (hdd_eq η).symm) |>.trans_eq ?_
    rw [convolution_eq_integral_swap]; simp_rw [mul_assoc]; rw [integral_const_mul]
  exact mul_left_cancel₀ (by norm_num) (tendsto_nhds_unique hdct'
    (tendsto_laplacianDivDiff2 fun j ↦ hconv_diff j x hx))

private lemma thm2_convolution_c0_uniform_of_coordLaplacian {ψ w : Euclid3 → ℂ}
    (hψ2 : MemLp ψ 2 volume) (hw2 : MemLp w 2 volume)
    (hLψ : MemLp (coordLaplacian ψ) 2 volume) (hLw : MemLp (coordLaplacian w) 2 volume) :
    ConvolutionExists (coordLaplacian ψ) w (ContinuousLinearMap.mul ℝ ℂ) volume ∧
      UniformContinuous (coordLaplacian ψ ⋆ℂ w) ∧
      Tendsto (coordLaplacian ψ ⋆ℂ w) (cocompact Euclid3) (𝓝 0) ∧
      ConvolutionExists ψ (coordLaplacian w) (ContinuousLinearMap.mul ℝ ℂ) volume ∧
      UniformContinuous (ψ ⋆ℂ coordLaplacian w) ∧
      Tendsto (ψ ⋆ℂ coordLaplacian w) (cocompact Euclid3) (𝓝 0) := by
  have : ENNReal.HolderConjugate 2 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  refine ⟨ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ) hLψ hw2,
    MeasureTheory.uniformContinuous_convolution_of_memLp (ContinuousLinearMap.mul ℝ ℂ) hLψ hw2,
    MeasureTheory.tendsto_cocompact_convolution_of_memLp (by norm_num) (by norm_num)
      (ContinuousLinearMap.mul ℝ ℂ) hLψ hw2,
    ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ) hψ2 hLw,
    MeasureTheory.uniformContinuous_convolution_of_memLp (ContinuousLinearMap.mul ℝ ℂ) hψ2 hLw,
    MeasureTheory.tendsto_cocompact_convolution_of_memLp (by norm_num) (by norm_num)
      (ContinuousLinearMap.mul ℝ ℂ) hψ2 hLw⟩

/-- **Theorem 2 (`C₀` and uniform continuity)**: if `ψ, w, ∂_j² ψ, ∂_j² w ∈ L²(ℝ³)`, then both
`∇² ψ ⋆ℂ w` and `ψ ⋆ℂ ∇² w` exist everywhere, vanish at infinity, and are uniformly continuous. -/
theorem thm2_convolution_c0_uniform {ψ w : Euclid3 → ℂ}
    (hψ2 : MemLp ψ 2 volume) (hw2 : MemLp w 2 volume)
    (hψ2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) 2 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume) :
    ConvolutionExists (coordLaplacian ψ) w (ContinuousLinearMap.mul ℝ ℂ) volume ∧
      UniformContinuous (coordLaplacian ψ ⋆ℂ w) ∧
      Tendsto (coordLaplacian ψ ⋆ℂ w) (cocompact Euclid3) (𝓝 0) ∧
      ConvolutionExists ψ (coordLaplacian w) (ContinuousLinearMap.mul ℝ ℂ) volume ∧
      UniformContinuous (ψ ⋆ℂ coordLaplacian w) ∧
      Tendsto (ψ ⋆ℂ coordLaplacian w) (cocompact Euclid3) (𝓝 0) :=
  thm2_convolution_c0_uniform_of_coordLaplacian hψ2 hw2
    (memLp_coordLaplacian hψ2_2) (memLp_coordLaplacian hw2_2)

private lemma thm2a_of_coordLaplacian {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    {ψ w : Euclid3 → ℂ}
    (hψ_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j ψ x)
    (hψ2 : MemLp ψ 2 volume) (hψ_top : MemLp ψ ∞ volume)
    (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hLψ : MemLp (coordLaplacian ψ) 2 volume)
    (hψ2_top : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) ∞ volume)
    (hLw : MemLp (coordLaplacian w) 2 volume)
    (hconv_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ ⋆ℂ w) x)
    (heq7 : ∀ x ∉ G, coordLaplacian (ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x) :
    UniformContinuous (coordLaplacian ψ ⋆ℂ w) ∧
      Tendsto (coordLaplacian ψ ⋆ℂ w) (cocompact Euclid3) (𝓝 0) ∧
      UniformContinuous (ψ ⋆ℂ coordLaplacian w) ∧
      Tendsto (ψ ⋆ℂ coordLaplacian w) (cocompact Euclid3) (𝓝 0) ∧
      (∀ x : Euclid3, (coordLaplacian ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x) := by
  have hc0 := thm2_convolution_c0_uniform_of_coordLaplacian hψ2 hw2 hLψ hLw
  have hw_int : Integrable w volume := memLp_one_iff_integrable.1 hw1
  have heq_compl : Set.EqOn (coordLaplacian ψ ⋆ℂ w) (ψ ⋆ℂ coordLaplacian w) Gᶜ := fun x hx ↦ by
    rw [convolution_coordLaplacian_eq_coordLaplacian_convolution hG hψ_diff hψ_top hψ2_top
      hw_int hconv_diff hx, heq7 x hx]
  have heq_all : ∀ x : Euclid3, (coordLaplacian ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x := fun x ↦
    congrFun (Continuous.ext_on hG.dense_compl hc0.2.1.continuous hc0.2.2.2.2.1.continuous
      heq_compl) x
  exact ⟨hc0.2.1, hc0.2.2.1, hc0.2.2.2.2.1, hc0.2.2.2.2.2, heq_all⟩

/-- **Theorem 2(a)** (`f.tex:306-314`): if `∇²(ψ ⋆ℂ w) = ψ ⋆ℂ ∇² w` outside `G`, then
`(∇² ψ ⋆ℂ w) x = (ψ ⋆ℂ ∇² w) x` for **every** `x ∈ ℝ³`. -/
theorem thm2a {G : Set Euclid3} (hG : IsIsolatedPointSet G) {ψ w : Euclid3 → ℂ}
    (hψ_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j ψ x)
    (hψ2 : MemLp ψ 2 volume) (hψ_top : MemLp ψ ∞ volume)
    (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hψ2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) 2 volume)
    (hψ2_top : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) ∞ volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (hconv_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ ⋆ℂ w) x)
    (heq7 : ∀ x ∉ G, coordLaplacian (ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x) :
    UniformContinuous (coordLaplacian ψ ⋆ℂ w) ∧
      Tendsto (coordLaplacian ψ ⋆ℂ w) (cocompact Euclid3) (𝓝 0) ∧
      UniformContinuous (ψ ⋆ℂ coordLaplacian w) ∧
      Tendsto (ψ ⋆ℂ coordLaplacian w) (cocompact Euclid3) (𝓝 0) ∧
      (∀ x : Euclid3, (coordLaplacian ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x) :=
  thm2a_of_coordLaplacian hG hψ_diff hψ2 hψ_top hw1 hw2
    (memLp_coordLaplacian hψ2_2) hψ2_top (memLp_coordLaplacian hw2_2) hconv_diff heq7

private lemma aestronglyMeasurable_partialDeriv {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    (j : Fin 3) {w : Euclid3 → ℂ} (hw : AEStronglyMeasurable w volume)
    (hw_diff : ∀ x ∉ G, PartialDifferentiableAt j w x) :
    AEStronglyMeasurable (partialDeriv j w) volume := by
  let q : ℕ → Euclid3 → ℂ := fun k x ↦
    ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)⁻¹ * (w (x + (1 / ((k : ℝ) + 1)) • dirVec j) - w x)
  have hq_meas : ∀ k : ℕ, AEStronglyMeasurable (q k) volume := fun k ↦
    aestronglyMeasurable_const.mul ((hw.comp_measurePreserving
      (measurePreserving_add_right volume ((1 / ((k : ℝ) + 1)) • dirVec j))).sub hw)
  have hq_lim : ∀ᵐ x : Euclid3, Tendsto (fun k : ℕ ↦ q k x) atTop (𝓝 (partialDeriv j w x)) := by
    filter_upwards [hG.ae_notMem] with x hx
    have hderiv : HasDerivAt (fun t : ℝ ↦ w (x + t • dirVec j)) (partialDeriv j w x) 0 := by
      rw [partialDeriv_eq_deriv]; exact (hw_diff x hx).differentiableAt.hasDerivAt
    have hslope : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (w (x + t • dirVec j) - w x))
        (𝓝[≠] 0) (𝓝 (partialDeriv j w x)) :=
      (hasDerivAt_iff_tendsto_slope.1 hderiv).congr'
        (eventually_mem_nhdsWithin.mono fun t _ ↦ by simp [slope_def_module, Complex.real_smul])
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun k ↦ one_div_ne_zero (by positivity))
    exact (hslope.comp hinv).congr' (.of_forall fun k ↦ rfl)
  exact aestronglyMeasurable_of_tendsto_ae atTop hq_meas hq_lim

private lemma memLp_top_of_one_add_norm_mul {f : Euclid3 → ℂ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_bd : MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖f x‖) ∞ volume) :
    MemLp f ∞ volume := by
  refine memLp_top_of_bound hf_meas
    (eLpNorm (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖f x‖) ∞ volume).toReal ?_
  filter_upwards [ae_norm_le_of_memLp_top hf_bd] with x hx
  have h1 : ‖f x‖ ≤ (1 + ‖x‖) * ‖f x‖ := by
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x; nlinarith [norm_nonneg (f x)]
  exact (h1.trans (le_abs_self _)).trans hx

private lemma tendsto_cocompact_zero_of_lipschitz_l2 {g : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg_lip : ∀ a b : ℝ, ‖g b - g a‖ ≤ C * |b - a|)
    (hg2 : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume) :
    Tendsto g (cocompact ℝ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact, Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (C + 1)); have hδ : 0 < δ := by positivity
  have htail : ∀ (s : ℝ → Set ℝ), (∀ R, MeasurableSet (s R)) →
      (∀ u : ℝ, ∀ᶠ R in atTop, u ∉ s R) →
      Tendsto (fun R : ℝ ↦ ∫ u in s R, ‖g u‖ ^ 2) atTop (𝓝 0) := fun s hs hnot ↦ by
    have hd := tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖g u‖ ^ 2)
      (.of_forall fun R ↦ hg2.aestronglyMeasurable.indicator (hs R))
      (.of_forall fun R ↦ .of_forall fun u ↦ by by_cases hu : u ∈ s R <;> simp [hu, norm_nonneg])
      hg2 (.of_forall fun u ↦ tendsto_const_nhds.congr' ((hnot u).mono fun R hR ↦
        (indicator_of_notMem hR _).symm))
    simpa [integral_indicator (hs _)] using hd
  have hbp : 0 < (ε / 2) ^ 2 * (2 * δ) := by positivity
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1
    ((htail Ioi (fun _ ↦ measurableSet_Ioi) fun u ↦ (eventually_ge_atTop u).mono
      fun _ h ↦ not_lt.2 h).eventually (Iio_mem_nhds hbp))
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1
    ((htail (fun R ↦ Iio (-R)) (fun _ ↦ measurableSet_Iio) fun u ↦ (eventually_ge_atTop (-u)).mono
      fun _ _ ↦ show ¬ u < _ by linarith).eventually (Iio_mem_nhds hbp))
  set R₀ : ℝ := max (max R₁ R₂) 0
  have hIoi := hR₁ R₀ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hIio := hR₂ R₀ (le_trans (le_max_right _ _) (le_max_left _ _))
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℝ)).eventually_iff]
  refine ⟨R₀ + δ, trivial, fun t ht ↦ ?_⟩
  have ht_abs : R₀ + δ < |t| := by simpa [mem_closedBall, dist_zero_right] using ht
  rw [dist_zero_right]; by_contra hge; push Not at hge
  have hlower : ∀ u ∈ Ioo (t - δ) (t + δ), (ε / 2) ^ 2 ≤ ‖g u‖ ^ 2 := fun u hu ↦ by
    have hud : |u - t| ≤ δ := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hdiff : ‖g u - g t‖ ≤ ε / 2 := calc
      ‖g u - g t‖ ≤ C * |u - t| := hg_lip t u
      _ ≤ (C + 1) * δ := by nlinarith
      _ = ε / 2 := by dsimp [δ]; field_simp [(show C + 1 ≠ 0 by positivity)]
    have htri : ‖g t‖ ≤ ‖g u - g t‖ + ‖g u‖ := by
      simpa [norm_sub_rev] using norm_le_norm_sub_add (g t) (g u)
    nlinarith
  have hmeas_Ioo : (ε / 2) ^ 2 * (2 * δ) ≤ ∫ u in Ioo (t - δ) (t + δ), ‖g u‖ ^ 2 := by
    have hconst : ∫ u in Ioo (t - δ) (t + δ), ((ε / 2) ^ 2 : ℝ) = (ε / 2) ^ 2 * (2 * δ) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      hg2.integrableOn measurableSet_Ioo hlower
  rcases le_or_gt 0 t with ht0 | ht0
  · have ht_gt : R₀ + δ < t := by rwa [abs_of_nonneg ht0] at ht_abs
    have hsub : Ioo (t - δ) (t + δ) ≤ᵐ[volume] Ioi R₀ :=
      Filter.Eventually.of_forall fun u (hu : u ∈ Ioo (t - δ) (t + δ)) ↦
        (by simp only [mem_Ioo, mem_Ioi] at hu ⊢; linarith [hu.1] : u ∈ Ioi R₀)
    have hle := setIntegral_mono_set hg2.integrableOn (.of_forall fun _ ↦ sq_nonneg _) hsub
    linarith
  · have ht_lt : t < -(R₀ + δ) := by rw [abs_of_neg ht0] at ht_abs; linarith
    have hsub : Ioo (t - δ) (t + δ) ≤ᵐ[volume] Iio (-R₀) :=
      Filter.Eventually.of_forall fun u (hu : u ∈ Ioo (t - δ) (t + δ)) ↦
        (by simp only [mem_Ioo, mem_Iio] at hu ⊢; linarith [hu.2] : u ∈ Iio (-R₀))
    have hle := setIntegral_mono_set hg2.integrableOn (.of_forall fun _ ↦ sq_nonneg _) hsub
    linarith

private lemma integrable_sq_deriv_of_secondDeriv {g : ℝ → ℂ} {C : ℝ}
    (hg1 : ∀ t : ℝ, DifferentiableAt ℝ g t)
    (hg2 : ∀ t : ℝ, DifferentiableAt ℝ (deriv g) t)
    (hbd : ∀ᵐ t : ℝ, ‖deriv g t‖ ≤ C)
    (hg_mem : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2) volume)
    (hg''_mem : Integrable (fun t : ℝ ↦ ‖deriv (deriv g) t‖ ^ 2) volume) :
    Integrable (fun t : ℝ ↦ ‖deriv g t‖ ^ 2) volume ∧
      ∫ t : ℝ, ‖deriv g t‖ ^ 2 ≤
        (1 / 2 : ℝ) * ((∫ t : ℝ, ‖g t‖ ^ 2) + (∫ t : ℝ, ‖deriv (deriv g) t‖ ^ 2)) := by
  have hC : 0 ≤ C := by obtain ⟨t, ht⟩ := hbd.exists; exact (norm_nonneg _).trans ht
  have hg'_cont : Continuous (deriv g) := Differentiable.continuous hg2
  have hbd_all : ∀ t : ℝ, ‖deriv g t‖ ≤ C := fun t ↦ by
    by_contra hlt; push Not at hlt
    exact (isOpen_lt continuous_const hg'_cont.norm).measure_pos volume ⟨t, hlt⟩ |>.ne'
      (measure_mono_null (fun u hu ↦ not_le.2 hu) (ae_iff.1 hbd))
  have hg_lip : ∀ a b : ℝ, ‖g b - g a‖ ≤ C * |b - a| := fun a b ↦ by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hg1 t).hasDerivAt)
      (hg'_cont.intervalIntegrable a b)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ hbd_all t
  have hg_tend0 := tendsto_cocompact_zero_of_lipschitz_l2 hC hg_lip hg_mem
  have hg_mem2 : MemLp g 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (Differentiable.continuous hg1).aestronglyMeasurable).2 hg_mem
  have hg''_mem2 : MemLp (deriv (deriv g)) 2 volume :=
    (memLp_two_iff_integrable_sq_norm
      (measurable_deriv_of_differentiable hg2).aestronglyMeasurable).2 hg''_mem
  have : ENNReal.HolderConjugate 2 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hprod_int : Integrable (fun t : ℝ ↦ star (g t) * deriv (deriv g) t) volume :=
    (by convert hg_mem2.star : MemLp (fun t ↦ star (g t)) 2 volume).integrable_mul hg''_mem2
  have hnorm_prod_int : Integrable (fun t : ℝ ↦ ‖g t‖ * ‖deriv (deriv g) t‖) volume := by
    simpa [norm_mul, norm_star] using hprod_int.norm
  have hibp : ∀ R : ℝ, 0 ≤ R →
      ∫ t in (-R)..R, ‖deriv g t‖ ^ 2 ≤
        ‖g R‖ * C + ‖g (-R)‖ * C + ∫ t : ℝ, ‖g t‖ * ‖deriv (deriv g) t‖ := fun R hR ↦ by
    let φ : ℝ → ℂ := fun t ↦ star (g t) * deriv g t
    have h1_int : IntervalIntegrable (fun t : ℝ ↦ star (deriv g t) * deriv g t) volume (-R) R :=
      ((continuous_star.comp hg'_cont).mul hg'_cont).intervalIntegrable (-R) R
    have h2_int : IntervalIntegrable (fun t : ℝ ↦ star (g t) * deriv (deriv g) t) volume (-R) R :=
      hprod_int.intervalIntegrable
    have hre := congrArg Complex.reCLM <| intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((hg1 t).hasDerivAt.star).mul (hg2 t).hasDerivAt) (h1_int.add h2_int)
    rw [intervalIntegral.integral_add h1_int h2_int, map_add,
      ← Complex.reCLM.intervalIntegral_comp_comm h1_int,
      ← Complex.reCLM.intervalIntegral_comp_comm h2_int] at hre
    have hre1 : (fun t : ℝ ↦ Complex.reCLM (star (deriv g t) * deriv g t)) =
        fun t ↦ ‖deriv g t‖ ^ 2 := by ext t; simp [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hre1] at hre
    change (∫ t in -R..R, ‖deriv g t‖ ^ 2) +
        ∫ t in -R..R, Complex.reCLM (star (g t) * deriv (deriv g) t) =
      Complex.reCLM (φ R - φ (-R)) at hre
    have hbdφ : ∀ t : ℝ, ‖φ t‖ ≤ ‖g t‖ * C := fun t ↦ by
      simpa [φ, norm_mul, norm_star] using mul_le_mul_of_nonneg_left (hbd_all t) (norm_nonneg _)
    have hbd1 : Complex.reCLM (φ R - φ (-R)) ≤ ‖g R‖ * C + ‖g (-R)‖ * C := by
      have h1 := (Complex.re_le_norm (φ R - φ (-R))).trans (norm_sub_le (φ R) (φ (-R)))
      rw [Complex.reCLM_apply]; linarith [hbdφ R, hbdφ (-R)]
    have hbd2 : -∫ t in (-R)..R, Complex.reCLM (star (g t) * deriv (deriv g) t) ≤
        ∫ t : ℝ, ‖g t‖ * ‖deriv (deriv g) t‖ := by
      refine (neg_le_abs _).trans ?_; rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
      refine (intervalIntegral.integral_mono_on (by linarith)
        ((Complex.reCLM.integrable_comp hprod_int).norm.intervalIntegrable)
        hnorm_prod_int.intervalIntegrable fun t _ ↦
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])).trans ?_
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hnorm_prod_int (.of_forall fun _ ↦ by positivity)
    linarith
  have hlim_pn : Tendsto (fun n : ℕ ↦ ‖g n‖ * C + ‖g (-(n : ℝ))‖ * C) atTop (𝓝 0) := by
    have hp : Tendsto (fun n : ℕ ↦ ‖g n‖ * C) atTop (𝓝 0) := by
      simpa using (hg_tend0.comp
        (tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact)).norm.mul_const C
    have hn : Tendsto (fun n : ℕ ↦ ‖g (-(n : ℝ))‖ * C) atTop (𝓝 0) := by
      simpa using (hg_tend0.comp ((tendsto_neg_atTop_atBot.comp
        tendsto_natCast_atTop_atTop).mono_right atBot_le_cocompact)).norm.mul_const C
    simpa using hp.add hn
  have hbd_ev : ∀ᶠ n : ℕ in atTop,
      ∫ t in (-(n : ℝ))..(n : ℝ), ‖(fun t ↦ ‖deriv g t‖ ^ 2) t‖ ≤
        1 + ∫ t : ℝ, ‖g t‖ * ‖deriv (deriv g) t‖ := by
    filter_upwards [hlim_pn.eventually (Iio_mem_nhds one_pos)] with n hn
    have h1 := hibp (n : ℝ) (Nat.cast_nonneg n)
    simp_rw [show ∀ t : ℝ, ‖‖deriv g t‖ ^ 2‖ = ‖deriv g t‖ ^ 2 from
      fun t ↦ Real.norm_of_nonneg (sq_nonneg _)]; linarith
  have hderiv_int : Integrable (fun t : ℝ ↦ ‖deriv g t‖ ^ 2) volume :=
    integrable_of_intervalIntegral_norm_bounded (1 + ∫ t : ℝ, ‖g t‖ * ‖deriv (deriv g) t‖)
      (fun _ ↦ (hg'_cont.norm.pow 2).integrableOn_Ioc)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop hbd_ev
  have hint_le1 := le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral hderiv_int
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop)
    (by simpa using hlim_pn.add_const _) (.of_forall fun n ↦ hibp (n : ℝ) (Nat.cast_nonneg n))
  have hint_le2 : ∫ t : ℝ, ‖g t‖ * ‖deriv (deriv g) t‖ ≤
      (1 / 2 : ℝ) * ((∫ t : ℝ, ‖g t‖ ^ 2) + (∫ t : ℝ, ‖deriv (deriv g) t‖ ^ 2)) := by
    rw [← integral_add hg_mem hg''_mem, ← integral_const_mul]
    refine integral_mono hnorm_prod_int ((hg_mem.add hg''_mem).const_mul (1 / 2 : ℝ)) fun t ↦ ?_
    nlinarith [sq_nonneg (‖g t‖ - ‖deriv (deriv g) t‖)]
  exact ⟨hderiv_int, hint_le1.trans hint_le2⟩

private lemma memLp_two_partialDeriv {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    {w : Euclid3 → ℂ} (hw_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j w x)
    (hw2 : MemLp w 2 volume)
    (hw1_top : ∀ j : Fin 3, MemLp (partialDeriv j w) ∞ volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (j : Fin 3) :
    MemLp (partialDeriv j w) 2 volume := by
  have hw1_meas := aestronglyMeasurable_partialDeriv hG j hw2.aestronglyMeasurable
    fun x hx ↦ (hw_diff j x hx).partialDifferentiableAt
  rw [memLp_two_iff_integrable_sq_norm hw1_meas]
  let C : ℝ := (eLpNorm (partialDeriv j w) ∞ volume).toReal
  have hmp := (measurePreserving_lineEquiv j).symm
  have hline_int : ∀ {f : Euclid3 → ℂ}, MemLp f 2 volume →
      Integrable (fun p : (Fin 2 → ℝ) × ℝ ↦
        ‖f (lineOrigin j p.1 + p.2 • dirVec j)‖ ^ 2) (volume.prod volume) := fun {f} hf ↦
    ((hmp.integrable_comp_emb (lineEquiv j).symm.measurableEmbedding).2
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)).congr
      (.of_forall fun p ↦ by simp [lineEquiv_symm_eq])
  have hw_prod_int := hline_int hw2
  have hw2_prod_int := hline_int (hw2_2 j)
  have hw1_prod_meas : AEStronglyMeasurable (fun p : (Fin 2 → ℝ) × ℝ ↦
      ‖partialDeriv j w (lineOrigin j p.1 + p.2 • dirVec j)‖ ^ 2) (volume.prod volume) :=
    ((hw1_meas.norm.pow 2).comp_measurePreserving hmp).congr
      (.of_forall fun p ↦ by simp [lineEquiv_symm_eq])
  have hC_prod : ∀ᵐ p : (Fin 2 → ℝ) × ℝ,
      ‖partialDeriv j w (lineOrigin j p.1 + p.2 • dirVec j)‖ ≤ C := by
    filter_upwards [hmp.quasiMeasurePreserving.ae (ae_norm_le_of_memLp_top (hw1_top j))] with p hp
    rwa [← lineEquiv_symm_eq j p]
  have hae_y' : ∀ᵐ y' : Fin 2 → ℝ,
      Integrable (fun t : ℝ ↦ ‖partialDeriv j w (lineOrigin j y' + t • dirVec j)‖ ^ 2) volume ∧
        ∫ t : ℝ, ‖partialDeriv j w (lineOrigin j y' + t • dirVec j)‖ ^ 2 ≤
          (1 / 2 : ℝ) * ((∫ t : ℝ, ‖w (lineOrigin j y' + t • dirVec j)‖ ^ 2) +
            (∫ t : ℝ, ‖partialDeriv2 j w (lineOrigin j y' + t • dirVec j)‖ ^ 2)) := by
    filter_upwards [ae_line_avoid_of_countable hG.countable j, Measure.ae_ae_of_ae_prod hC_prod,
      hw_prod_int.prod_right_ae, hw2_prod_int.prod_right_ae] with y' hy_avoid hy_C hy_w hy_w2
    obtain ⟨hg1, hg2, hderiv_eq, hderiv2_eq⟩ :=
      line_secondDeriv_props fun t ↦ hw_diff j _ (hy_avoid t)
    have hibp := integrable_sq_deriv_of_secondDeriv hg1 hg2
      (hy_C.mono fun t ht ↦ by rwa [hderiv_eq t]) hy_w (by simpa [hderiv2_eq] using hy_w2)
    simpa [hderiv_eq, hderiv2_eq] using hibp
  have hw1_prod_int : Integrable (fun p : (Fin 2 → ℝ) × ℝ ↦
      ‖partialDeriv j w (lineOrigin j p.1 + p.2 • dirVec j)‖ ^ 2) (volume.prod volume) := by
    rw [integrable_prod_iff hw1_prod_meas]
    refine ⟨hae_y'.mono fun _ hy' ↦ hy'.1, ?_⟩
    have hi : ∀ {f : Euclid3 → ℂ},
        Integrable (fun p : (Fin 2 → ℝ) × ℝ ↦ ‖f (lineOrigin j p.1 + p.2 • dirVec j)‖ ^ 2)
          (volume.prod volume) →
        Integrable (fun y' : Fin 2 → ℝ ↦ ∫ t : ℝ, ‖f (lineOrigin j y' + t • dirVec j)‖ ^ 2)
          volume := fun h ↦ by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using h.integral_norm_prod_left
    have hnorm_eq : (fun y' : Fin 2 → ℝ ↦
        ∫ t : ℝ, ‖‖partialDeriv j w (lineOrigin j y' + t • dirVec j)‖ ^ 2‖) =
        fun y' ↦ ∫ t : ℝ, ‖partialDeriv j w (lineOrigin j y' + t • dirVec j)‖ ^ 2 := by
      ext y'; simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [hnorm_eq]
    refine (((hi hw_prod_int).add (hi hw2_prod_int)).const_mul
      (1 / 2 : ℝ)).mono' hw1_prod_meas.integral_prod_right' ?_
    filter_upwards [hae_y'] with y' hy'
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact hy'.2
  exact (hmp.integrable_comp_emb (lineEquiv j).symm.measurableEmbedding).1
    (hw1_prod_int.congr (.of_forall fun p ↦ by simp [lineEquiv_symm_eq]))

private lemma quasiMeasurePreserving_line_sub {j : Fin 3} (x : Euclid3) (μ : Measure ℝ)
    [SFinite μ] :
    QuasiMeasurePreserving (fun p : Euclid3 × ℝ ↦ x - p.1 + p.2 • dirVec j)
      (volume.prod μ) volume := by
  have hmeas : Measurable (fun p : Euclid3 × ℝ ↦ x - p.1 + p.2 • dirVec j) :=
    (measurable_const.sub measurable_fst).add (measurable_snd.smul measurable_const)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs)]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_right (hmeas hs)) |>.2
    (.of_forall fun t ↦ ?_)
  have hmp : MeasurePreserving (fun y : Euclid3 ↦ x - y + t • dirVec j) volume volume :=
    (measurePreserving_add_right volume (t • dirVec j)).comp (volume.measurePreserving_sub_left x)
  have hpre : (fun y : Euclid3 ↦ (y, t)) ⁻¹'
      ((fun p : Euclid3 × ℝ ↦ x - p.1 + p.2 • dirVec j) ⁻¹' s) =
      (fun y : Euclid3 ↦ x - y + t • dirVec j) ⁻¹' s := rfl
  change volume ((fun y : Euclid3 ↦ (y, t)) ⁻¹'
    ((fun p : Euclid3 × ℝ ↦ x - p.1 + p.2 • dirVec j) ⁻¹' s)) = 0
  rw [hpre, hmp.measure_preimage hs.nullMeasurableSet]; exact hs0

private lemma hasDerivAt_convolution_line {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    {ψ u v : Euclid3 → ℂ} (j : Fin 3)
    (hψ2 : MemLp ψ 2 volume) (hu2 : MemLp u 2 volume)
    (hv2 : MemLp v 2 volume) (hv_top : MemLp v ∞ volume)
    (hderiv_u : ∀ y ∉ G, HasDerivAt (fun t : ℝ ↦ u (y + t • dirVec j)) (v y) 0) :
    ∀ (x : Euclid3) (t : ℝ),
      HasDerivAt (fun τ : ℝ ↦ (ψ ⋆ℂ u) (x + τ • dirVec j)) ((ψ ⋆ℂ v) (x + t • dirVec j)) t := by
  have : ENNReal.HolderConjugate 2 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have hv_cont : Continuous (ψ ⋆ℂ v) :=
    (MeasureTheory.uniformContinuous_convolution_of_memLp
      (ContinuousLinearMap.mul ℝ ℂ) hψ2 hv2).continuous
  have hftc_int : ∀ (x : Euclid3) (a b : ℝ),
      ∫ τ in a..b, (ψ ⋆ℂ v) (x + τ • dirVec j) =
        (ψ ⋆ℂ u) (x + b • dirVec j) - (ψ ⋆ℂ u) (x + a • dirVec j) := by
    suffices hle : ∀ (x : Euclid3) (a b : ℝ), a ≤ b →
        ∫ τ in a..b, (ψ ⋆ℂ v) (x + τ • dirVec j) =
          (ψ ⋆ℂ u) (x + b • dirVec j) - (ψ ⋆ℂ u) (x + a • dirVec j) by
      intro x a b
      rcases le_total a b with hab | hba
      · exact hle x a b hab
      · rw [intervalIntegral.integral_symm, hle x b a hba, neg_sub]
    intro x a b hab
    let μt : Measure ℝ := volume.restrict (Ioc a b)
    have : IsFiniteMeasure μt := ⟨by simp [μt]⟩
    let K : Euclid3 × ℝ → ℂ := fun p ↦ ψ p.1 * v (x - p.1 + p.2 • dirVec j)
    have hqmp := quasiMeasurePreserving_line_sub (j := j) x μt
    have hv_prod_meas : AEStronglyMeasurable
        (fun p : Euclid3 × ℝ ↦ v (x - p.1 + p.2 • dirVec j)) (volume.prod μt) :=
      hv2.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    have hK_meas : AEStronglyMeasurable K (volume.prod μt) :=
      hψ2.aestronglyMeasurable.comp_fst.mul hv_prod_meas
    have hK_int : Integrable K (volume.prod μt) := by
      rw [integrable_prod_iff' hK_meas]
      refine ⟨.of_forall fun τ ↦ (ConvolutionExists.of_memLp_memLp
          (ContinuousLinearMap.mul ℝ ℂ) hψ2 hv2 (x + τ • dirVec j)).integrable.congr
          (.of_forall fun s ↦ by
            simp [K, show x + τ • dirVec j - s = x - s + τ • dirVec j by abel]), ?_⟩
      let B : ℝ := (eLpNorm ψ 2 volume).toReal * (eLpNorm v 2 volume).toReal
      refine (integrable_const B).mono' hK_meas.norm.prod_swap.integral_prod_right'
        (.of_forall fun τ ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hbd := MeasureTheory.norm_convolution_le_mul_eLpNorm (ContinuousLinearMap.mul ℝ ℝ)
        hψ2.norm hv2.norm (x + τ • dirVec j)
      have hnn : 0 ≤ ((fun y ↦ ‖ψ y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun y ↦ ‖v y‖))
          (x + τ • dirVec j) := by
        rw [MeasureTheory.convolution_def]
        exact integral_nonneg fun _ ↦ by simp only [ContinuousLinearMap.mul_apply']; positivity
      have heq_int : ∫ s : Euclid3, ‖K (s, τ)‖ = ‖((fun y ↦ ‖ψ y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ,
          volume] (fun y ↦ ‖v y‖)) (x + τ • dirVec j)‖ := by
        rw [Real.norm_of_nonneg hnn, MeasureTheory.convolution_def]
        exact integral_congr_ae (.of_forall fun s ↦ by
          simp [K, show x + τ • dirVec j - s = x - s + τ • dirVec j by abel])
      rw [heq_int]
      refine hbd.trans ?_
      rw [eLpNorm_norm ψ hψ2.aestronglyMeasurable, eLpNorm_norm v hv2.aestronglyMeasurable]
      have hmul1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ * (eLpNorm ψ 2 volume).toReal ≤
          (eLpNorm ψ 2 volume).toReal :=
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
          ENNReal.toReal_nonneg).trans_eq (one_mul _)
      exact mul_le_mul_of_nonneg_right hmul1 ENNReal.toReal_nonneg
    have hfub : ∫ τ in Ioc a b, (ψ ⋆ℂ v) (x + τ • dirVec j) =
        ∫ s : Euclid3, ψ s * ∫ τ in Ioc a b, v (x - s + τ • dirVec j) := by
      have hl : ∫ τ in Ioc a b, (ψ ⋆ℂ v) (x + τ • dirVec j) =
          ∫ τ, (∫ s : Euclid3, K (s, τ)) ∂μt := by
        refine integral_congr_ae (.of_forall fun τ ↦ ?_)
        dsimp only; rw [MeasureTheory.convolution_def]
        exact integral_congr_ae (.of_forall fun s ↦ by
          simp [K, show x + τ • dirVec j - s = x - s + τ • dirVec j by abel])
      rw [hl, ← integral_integral_swap hK_int]
      exact integral_congr_ae (.of_forall fun s ↦ by
        simpa [K] using integral_const_mul (ψ s) (fun τ : ℝ ↦ v (x - s + τ • dirVec j)))
    rw [intervalIntegral.integral_of_le hab, hfub]
    let Cv : ℝ := (eLpNorm v ∞ volume).toReal
    have hv_line_bd := Measure.ae_ae_of_ae_prod (hqmp.ae (ae_norm_le_of_memLp_top hv_top))
    have hs_ftc : ∀ᵐ s : Euclid3,
        ψ s * ∫ τ in Ioc a b, v (x - s + τ • dirVec j) =
          ψ s * u (x + b • dirVec j - s) - ψ s * u (x + a • dirVec j - s) := by
      filter_upwards [ae_sub_line_avoid_of_countable hG.countable j x,
        hv_prod_meas.prodMk_left, hv_line_bd] with s hs_avoid hs_meas hs_bd
      have hv_int_Ioc : IntervalIntegrable (fun τ : ℝ ↦ v (x - s + τ • dirVec j)) volume a b :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
          (IntegrableOn.of_bound measure_Ioc_lt_top hs_meas Cv hs_bd)
      have hderiv_line : ∀ τ : ℝ,
          HasDerivAt (fun r : ℝ ↦ u (x - s + r • dirVec j)) (v (x - s + τ • dirVec j)) τ := by
        intro τ
        have h0 := hderiv_u (x - s + τ • dirVec j) (hs_avoid τ)
        have hfun : (fun r : ℝ ↦ u ((x - s + τ • dirVec j) + r • dirVec j)) =
            fun r ↦ u (x - s + (r + τ) • dirVec j) := by
          ext r; rw [add_assoc, ← add_smul, add_comm τ r]
        rw [hfun] at h0
        simpa using (h0.scomp_of_eq τ ((hasDerivAt_id' τ).sub_const τ)
          (sub_self τ).symm).congr_of_eventuallyEq (.of_forall fun r ↦ by simp)
      rw [← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv_line τ) hv_int_Ioc,
        show x - s + b • dirVec j = x + b • dirVec j - s by abel,
        show x - s + a • dirVec j = x + a • dirVec j - s by abel, mul_sub]
    have hi_b := (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ)
      hψ2 hu2 (x + b • dirVec j)).integrable
    have hi_a := (ConvolutionExists.of_memLp_memLp (ContinuousLinearMap.mul ℝ ℂ)
      hψ2 hu2 (x + a • dirVec j)).integrable
    simp only [ContinuousLinearMap.mul_apply'] at hi_b hi_a
    rw [integral_congr_ae hs_ftc, integral_sub hi_b hi_a]; rfl
  intro x t
  have hcont_line : Continuous (fun τ : ℝ ↦ (ψ ⋆ℂ v) (x + τ • dirVec j)) :=
    hv_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hF : HasDerivAt (fun τ : ℝ ↦ (ψ ⋆ℂ u) x + ∫ r in (0 : ℝ)..τ, (ψ ⋆ℂ v) (x + r • dirVec j))
      ((ψ ⋆ℂ v) (x + t • dirVec j)) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hcont_line.intervalIntegrable 0 t)
      (hcont_line.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_line.continuousAt).const_add
      ((ψ ⋆ℂ u) x)
  refine hF.congr_of_eventuallyEq (.of_forall fun τ ↦ ?_)
  dsimp only; rw [hftc_int x 0 τ, zero_smul, add_zero, add_sub_cancel]

private lemma thm2b_of_coordLaplacian {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    {ψ w : Euclid3 → ℂ}
    (hψ_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j ψ x)
    (hw_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j w x)
    (hψ2 : MemLp ψ 2 volume) (hψ_top : MemLp ψ ∞ volume)
    (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hLψ : MemLp (coordLaplacian ψ) 2 volume)
    (hψ2_top : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) ∞ volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (hw1_bd : ∀ j : Fin 3, MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv j w x‖) ∞ volume)
    (hw2_bd :
      ∀ j : Fin 3, MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv2 j w x‖) ∞ volume) :
    (∀ j : Fin 3, ∀ x : Euclid3, SecondPartialDifferentiableAt j (ψ ⋆ℂ w) x) ∧
      (∀ x : Euclid3, coordLaplacian (ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x) ∧
      UniformContinuous (coordLaplacian ψ ⋆ℂ w) ∧
      Tendsto (coordLaplacian ψ ⋆ℂ w) (cocompact Euclid3) (𝓝 0) ∧
      UniformContinuous (ψ ⋆ℂ coordLaplacian w) ∧
      Tendsto (ψ ⋆ℂ coordLaplacian w) (cocompact Euclid3) (𝓝 0) ∧
      (∀ x : Euclid3, (coordLaplacian ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x) := by
  have hw1_top : ∀ j : Fin 3, MemLp (partialDeriv j w) ∞ volume := fun j ↦
    memLp_top_of_one_add_norm_mul (aestronglyMeasurable_partialDeriv hG j hw2.aestronglyMeasurable
      fun x hx ↦ (hw_diff j x hx).partialDifferentiableAt) (hw1_bd j)
  have hw1_2 : ∀ j : Fin 3, MemLp (partialDeriv j w) 2 volume := fun j ↦
    memLp_two_partialDeriv hG hw_diff hw2 hw1_top hw2_2 j
  have hw2_top : ∀ j : Fin 3, MemLp (partialDeriv2 j w) ∞ volume := fun j ↦
    memLp_top_of_one_add_norm_mul (hw2_2 j).aestronglyMeasurable (hw2_bd j)
  have hderiv1 : ∀ (j : Fin 3) (x : Euclid3) (t : ℝ),
      HasDerivAt (fun τ : ℝ ↦ (ψ ⋆ℂ w) (x + τ • dirVec j))
        ((ψ ⋆ℂ partialDeriv j w) (x + t • dirVec j)) t := fun j ↦
    hasDerivAt_convolution_line hG j hψ2 hw2 (hw1_2 j) (hw1_top j) fun y hy ↦ by
      rw [partialDeriv_eq_deriv]
      exact (hw_diff j y hy).partialDifferentiableAt.differentiableAt.hasDerivAt
  have hderiv2 : ∀ (j : Fin 3) (x : Euclid3) (t : ℝ),
      HasDerivAt (fun τ : ℝ ↦ (ψ ⋆ℂ partialDeriv j w) (x + τ • dirVec j))
        ((ψ ⋆ℂ partialDeriv2 j w) (x + t • dirVec j)) t := fun j ↦
    hasDerivAt_convolution_line hG j hψ2 (hw1_2 j) (hw2_2 j) (hw2_top j) fun y hy ↦ by
      rw [partialDeriv2_def, partialDeriv_eq_deriv]
      exact ((secondPartialDifferentiableAt_iff _ _ _).1
        (hw_diff j y hy)).2.differentiableAt.hasDerivAt
  have hconv_pd1 : ∀ (j : Fin 3) (y : Euclid3),
      PartialDifferentiableAt j (ψ ⋆ℂ w) y ∧
        partialDeriv j (ψ ⋆ℂ w) y = (ψ ⋆ℂ partialDeriv j w) y := fun j y ↦ by
    have h0 := hderiv1 j y 0; simp only [zero_smul, add_zero] at h0
    exact ⟨(partialDifferentiableAt_iff _ _ _).2 h0.differentiableAt,
      by rw [partialDeriv_eq_deriv]; exact h0.deriv⟩
  have hconv_diff : ∀ j : Fin 3, ∀ x : Euclid3, SecondPartialDifferentiableAt j (ψ ⋆ℂ w) x := by
    intro j x
    refine (secondPartialDifferentiableAt_iff _ _ _).2 ⟨.of_forall fun t ↦ (hconv_pd1 j _).1, ?_⟩
    rw [partialDifferentiableAt_iff, show (fun t : ℝ ↦ partialDeriv j (ψ ⋆ℂ w)
      (x + t • dirVec j)) = fun t ↦ (ψ ⋆ℂ partialDeriv j w) (x + t • dirVec j) from
      funext fun t ↦ (hconv_pd1 j _).2]
    exact (hderiv2 j x 0).differentiableAt
  have hconv_pd2 : ∀ (j : Fin 3) (x : Euclid3),
      partialDeriv2 j (ψ ⋆ℂ w) x = (ψ ⋆ℂ partialDeriv2 j w) x := fun j x ↦ by
    rw [partialDeriv2_def, partialDeriv_eq_deriv, show (fun t : ℝ ↦ partialDeriv j (ψ ⋆ℂ w)
      (x + t • dirVec j)) = fun t ↦ (ψ ⋆ℂ partialDeriv j w) (x + t • dirVec j) from
      funext fun t ↦ (hconv_pd1 j _).2]
    simpa using (hderiv2 j x 0).deriv
  have heq7 : ∀ x : Euclid3, coordLaplacian (ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x := fun x ↦ by
    rw [coordLaplacian_def, Fin.sum_univ_three, hconv_pd2 0, hconv_pd2 1, hconv_pd2 2]
    simp_rw [convolution_eq_integral_swap]
    have hi0 := integrable_mul_sub_of_memLp_two hψ2 (hw2_2 0) x
    have hi1 := integrable_mul_sub_of_memLp_two hψ2 (hw2_2 1) x
    have hi2 := integrable_mul_sub_of_memLp_two hψ2 (hw2_2 2) x
    have hi01 : Integrable (fun s : Euclid3 ↦
        ψ (x - s) * partialDeriv2 0 w s + ψ (x - s) * partialDeriv2 1 w s) volume := hi0.add hi1
    symm
    calc ∫ s : Euclid3, ψ (x - s) * coordLaplacian w s
        = ∫ s : Euclid3, (ψ (x - s) * partialDeriv2 0 w s + ψ (x - s) * partialDeriv2 1 w s) +
            ψ (x - s) * partialDeriv2 2 w s := integral_congr_ae (.of_forall fun s ↦ by
            simp [coordLaplacian_def, Fin.sum_univ_three, mul_add, add_assoc])
      _ = _ := by rw [integral_add hi01 hi2, integral_add hi0 hi1]
  have h2a := thm2a_of_coordLaplacian hG hψ_diff hψ2 hψ_top hw1 hw2 hLψ hψ2_top
    (memLp_coordLaplacian hw2_2) (fun j x _ ↦ hconv_diff j x) (fun x _ ↦ heq7 x)
  exact ⟨hconv_diff, heq7, h2a.1, h2a.2.1, h2a.2.2.1, h2a.2.2.2.1, h2a.2.2.2.2⟩

/-- **Theorem 2(b)** (`f.tex:315`): if in addition `(1 + ‖x‖) * ‖∂_j w(x)‖` and
`(1 + ‖x‖) * ‖∂_j² w(x)‖` lie in `L^∞`, then `∂_j² (ψ ⋆ℂ w)` exists everywhere on `ℝ³`,
`\eqref{eq7}` holds everywhere, `(∇² ψ ⋆ℂ w) x = (ψ ⋆ℂ ∇² w) x` for all `x ∈ ℝ³`, and both
convolutions are uniformly continuous and in `C₀`. -/
theorem thm2b {G : Set Euclid3} (hG : IsIsolatedPointSet G) {ψ w : Euclid3 → ℂ}
    (hψ_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j ψ x)
    (hw_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j w x)
    (hψ2 : MemLp ψ 2 volume) (hψ_top : MemLp ψ ∞ volume)
    (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hψ2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) 2 volume)
    (hψ2_top : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) ∞ volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (hw1_bd : ∀ j : Fin 3, MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv j w x‖) ∞ volume)
    (hw2_bd :
      ∀ j : Fin 3, MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv2 j w x‖) ∞ volume) :
    (∀ j : Fin 3, ∀ x : Euclid3, SecondPartialDifferentiableAt j (ψ ⋆ℂ w) x) ∧
      (∀ x : Euclid3, coordLaplacian (ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x) ∧
      UniformContinuous (coordLaplacian ψ ⋆ℂ w) ∧
      Tendsto (coordLaplacian ψ ⋆ℂ w) (cocompact Euclid3) (𝓝 0) ∧
      UniformContinuous (ψ ⋆ℂ coordLaplacian w) ∧
      Tendsto (ψ ⋆ℂ coordLaplacian w) (cocompact Euclid3) (𝓝 0) ∧
      (∀ x : Euclid3, (coordLaplacian ψ ⋆ℂ w) x = (ψ ⋆ℂ coordLaplacian w) x) :=
  thm2b_of_coordLaplacian hG hψ_diff hw_diff hψ2 hψ_top hw1 hw2
    (memLp_coordLaplacian hψ2_2) hψ2_top hw2_2 hw1_bd hw2_bd

end LaplacianConvolution

section SchwartzSpace

private lemma schwartzMap_memLp_one_add_norm_mul (g : 𝓢(Euclid3, ℂ)) :
    MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖g x‖) ∞ volume := by
  obtain ⟨C₀, _, hC₀⟩ := g.decay 0 0
  obtain ⟨C₁, _, hC₁⟩ := g.decay 1 0
  have hcont : Continuous (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖g x‖) :=
    (continuous_const.add continuous_norm).mul g.continuous.norm
  refine memLp_top_of_bound hcont.aestronglyMeasurable (C₀ + C₁) (.of_forall fun x ↦ ?_)
  have hx0 : ‖g x‖ ≤ C₀ := by simpa using hC₀ x
  have hx1 : ‖x‖ * ‖g x‖ ≤ C₁ := by simpa using hC₁ x
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]; linarith

/-- Every Schwartz function `w ∈ 𝓢(ℝ³, ℂ)` satisfies all hypotheses of Theorem 2(b) with
`G = ∅`. -/
theorem schwartzMap_admissible (w : 𝓢(Euclid3, ℂ)) :
    MemLp (w : Euclid3 → ℂ) 1 volume ∧
      MemLp (w : Euclid3 → ℂ) 2 volume ∧
      MemLp (w : Euclid3 → ℂ) ∞ volume ∧
      (∀ j : Fin 3, ∀ x : Euclid3, SecondPartialDifferentiableAt j w x) ∧
      (∀ j : Fin 3, MemLp (partialDeriv2 j (w : Euclid3 → ℂ)) 2 volume) ∧
      (∀ j : Fin 3, MemLp (partialDeriv2 j (w : Euclid3 → ℂ)) ∞ volume) ∧
      (∀ j : Fin 3, MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv j w x‖) ∞ volume) ∧
      (∀ j : Fin 3, MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv2 j w x‖) ∞ volume) := by
  have hpd1 : ∀ j : Fin 3, partialDeriv j (w : Euclid3 → ℂ) =
      ⇑(∂_{dirVec j} w : 𝓢(Euclid3, ℂ)) := fun j ↦ by
    ext x; rw [partialDeriv_def, SchwartzMap.lineDerivOp_apply]
  have hpd2 : ∀ j : Fin 3, partialDeriv2 j (w : Euclid3 → ℂ) =
      ⇑(∂_{dirVec j} (∂_{dirVec j} w : 𝓢(Euclid3, ℂ)) : 𝓢(Euclid3, ℂ)) := fun j ↦ by
    ext x; rw [partialDeriv2_def, hpd1 j, partialDeriv_def, SchwartzMap.lineDerivOp_apply]
  refine ⟨w.memLp 1 volume, w.memLp 2 volume, w.memLp ∞ volume,
    fun j x ↦ ContDiffAt.secondPartialDifferentiableAt ((w.smooth ⊤).contDiffAt.of_le (by simp)),
    fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hpd2 j]
    exact (∂_{dirVec j} (∂_{dirVec j} w : 𝓢(Euclid3, ℂ)) : 𝓢(Euclid3, ℂ)).memLp 2 volume
  · rw [hpd2 j]
    exact (∂_{dirVec j} (∂_{dirVec j} w : 𝓢(Euclid3, ℂ)) : 𝓢(Euclid3, ℂ)).memLp ∞ volume
  · simp_rw [hpd1 j]; exact schwartzMap_memLp_one_add_norm_mul (∂_{dirVec j} w : 𝓢(Euclid3, ℂ))
  · simp_rw [hpd2 j]
    exact schwartzMap_memLp_one_add_norm_mul (∂_{dirVec j} (∂_{dirVec j} w : 𝓢(Euclid3, ℂ)))

/-- **Schwartz space corollary** (`f.tex:398-407`): every `w ∈ 𝓢(ℝ³, ℂ)` satisfies the hypotheses
of Theorem 2(b) (`G = ∅`), and hence satisfies `\eqref{eq7}` and `(∇² ψ ⋆ℂ w) = (ψ ⋆ℂ ∇² w)`
everywhere on `ℝ³`. -/
theorem schwartzMap_satisfies_thm2b {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    {ψ : Euclid3 → ℂ}
    (hψ_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j ψ x)
    (hψ2 : MemLp ψ 2 volume) (hψ_top : MemLp ψ ∞ volume)
    (hψ2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) 2 volume)
    (hψ2_top : ∀ j : Fin 3, MemLp (partialDeriv2 j ψ) ∞ volume)
    (w : 𝓢(Euclid3, ℂ)) :
    (∀ j : Fin 3, ∀ x : Euclid3, SecondPartialDifferentiableAt j (ψ ⋆ℂ (w : Euclid3 → ℂ)) x) ∧
      (∀ x : Euclid3, coordLaplacian (ψ ⋆ℂ (w : Euclid3 → ℂ)) x =
        (ψ ⋆ℂ coordLaplacian (w : Euclid3 → ℂ)) x) ∧
      UniformContinuous (coordLaplacian ψ ⋆ℂ (w : Euclid3 → ℂ)) ∧
      Tendsto (coordLaplacian ψ ⋆ℂ (w : Euclid3 → ℂ)) (cocompact Euclid3) (𝓝 0) ∧
      UniformContinuous (ψ ⋆ℂ coordLaplacian (w : Euclid3 → ℂ)) ∧
      Tendsto (ψ ⋆ℂ coordLaplacian (w : Euclid3 → ℂ)) (cocompact Euclid3) (𝓝 0) ∧
      (∀ x : Euclid3, (coordLaplacian ψ ⋆ℂ (w : Euclid3 → ℂ)) x =
        (ψ ⋆ℂ coordLaplacian (w : Euclid3 → ℂ)) x) := by
  have hadm := schwartzMap_admissible w
  exact thm2b hG hψ_diff (fun j x _ ↦ hadm.2.2.2.1 j x) hψ2 hψ_top
    hadm.1 hadm.2.1 hψ2_2 hψ2_top
    hadm.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2

end SchwartzSpace

section Theorem3

private lemma memLp_two_hfForce {n : ℕ} (Z : Fin n → ℝ) (ξ : Fin n → Euclid3)
    {ψ : Fin n → Euclid3 → ℂ} (hψ : IsClosedShellOrbitals ψ) (a : Fin n) :
    MemLp (fun y : Euclid3 ↦
      (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
        2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) 2 volume := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have hqψ : MemLp (fun y ↦ coulombPotential ψ y * ψ a y) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun y ↦ coulombPotential ψ y * ψ a y) volume :=
      (continuous_coulombPotential hψ).aestronglyMeasurable.mul (hcs.2.2.1 a).aestronglyMeasurable
    refine (hcs.2.2.1 a).of_le_mul (c := 4 * (n : ℝ) * (2 * Real.sqrt Real.pi + 1))
      hmeas (.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (coulombPotential_norm_le hψ y) (norm_nonneg _)
  have hpψ : MemLp (fun y ↦ (nuclearPotential Z ξ y : ℂ) * ψ a y) 2 volume :=
    memLp_two_nuclearPotential_mul Z ξ hψ a
  have hsum : MemLp (fun y : Euclid3 ↦ ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) 2 volume := by
    classical
    have hfn : (fun y : Euclid3 ↦ ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) =
        ∑ c : Fin n, fun y ↦ exchangeKernel ψ a c y * ψ c y := by
      ext y; simp
    rw [hfn]
    refine Finset.sum_induction (p := fun f : Euclid3 → ℂ ↦ MemLp f 2 volume)
      (fun c y ↦ exchangeKernel ψ a c y * ψ c y) (fun f g hf hg ↦ hf.add hg) MemLp.zero ?_
    intro c _
    have hmeas : AEStronglyMeasurable (fun y ↦ exchangeKernel ψ a c y * ψ c y) volume :=
      (continuous_exchangeKernel hψ a c).aestronglyMeasurable.mul
        (hcs.2.2.1 c).aestronglyMeasurable
    refine (hcs.2.2.1 c).of_le_mul (c := 2 * Real.sqrt Real.pi + 1)
      hmeas (.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (exchangeKernel_norm_le hψ a c y) (norm_nonneg _)
  have heq : (fun y : Euclid3 ↦
      (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
        2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) =
      fun y ↦ (coulombPotential ψ y * ψ a y - (nuclearPotential Z ξ y : ℂ) * ψ a y) -
        2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y := by
    ext y; ring
  rw [heq]
  exact (hqψ.sub hpψ).sub (hsum.const_mul 2)

private lemma memLp_two_conv_c0_uniform {ψ w : Euclid3 → ℂ}
    (hψ2 : MemLp ψ 2 volume) (hw2 : MemLp w 2 volume) :
    UniformContinuous (ψ ⋆ℂ w) ∧ Tendsto (ψ ⋆ℂ w) (cocompact Euclid3) (𝓝 0) := by
  have : ENNReal.HolderConjugate 2 2 := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  exact ⟨MeasureTheory.uniformContinuous_convolution_of_memLp (ContinuousLinearMap.mul ℝ ℂ) hψ2 hw2,
    MeasureTheory.tendsto_cocompact_convolution_of_memLp (by norm_num) (by norm_num)
      (ContinuousLinearMap.mul ℝ ℂ) hψ2 hw2⟩

/-- **Theorem 3** (`\label{thm3}`, `\eqref{eq10}` with repaired factor `2 * ε_a`):
under the standing Hartree–Fock assumptions (`IsClosedShellOrbitals`, `IsHartreeFockEq`,
`SecondPartialDifferentiableAt` off `G`, `∂_j² ψ_a ∈ L^∞`) and `w ∈ L¹ ∩ L²`, `∂_j² w ∈ L²`
satisfying `\eqref{eq7}` off `G`, the convolved Hartree–Fock identity holds at every `x ∈ ℝ³`,
and `ψ_a ⋆ℂ w` is uniformly continuous and vanishes at infinity (`C₀`). -/
theorem thm3 {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    (hψ_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a) x)
    (hψ2_top : ∀ a : Fin n, ∀ j : Fin 3, MemLp (partialDeriv2 j (ψ a)) ∞ volume)
    {w : Euclid3 → ℂ} (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (hconv_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a ⋆ℂ w) x)
    (heq7 : ∀ a : Fin n, ∀ x ∉ G, coordLaplacian (ψ a ⋆ℂ w) x = (ψ a ⋆ℂ coordLaplacian w) x) :
    (∀ a : Fin n, ∀ x : Euclid3,
      2 * (ε a : ℂ) * (ψ a ⋆ℂ w) x =
        ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
          2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ w) x -
          (ψ a ⋆ℂ coordLaplacian w) x) ∧
      (∀ a : Fin n, UniformContinuous (ψ a ⋆ℂ w) ∧
        Tendsto (ψ a ⋆ℂ w) (cocompact Euclid3) (𝓝 0)) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  refine ⟨fun a x ↦ ?_, fun a ↦ memLp_two_conv_c0_uniform (hcs.2.2.1 a) hw2⟩
  have hψ_top : MemLp (ψ a) ∞ volume :=
    memLp_top_of_bound (hcs.1 a).aestronglyMeasurable 1 (.of_forall (hcs.2.1 a))
  have hLψ : MemLp (coordLaplacian (ψ a)) 2 volume := thm1_memLp_two_coordLaplacian hψ hhf a
  have h2a := thm2a_of_coordLaplacian hG (hψ_diff a) (hcs.2.2.1 a) hψ_top hw1 hw2
    hLψ (hψ2_top a) (memLp_coordLaplacian hw2_2) (hconv_diff a) (heq7 a)
  let F : Euclid3 → ℂ := fun y ↦
    (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
      2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y
  have hF2 : MemLp F 2 volume := memLp_two_hfForce Z ξ hψ a
  have hae : (fun y : Euclid3 ↦ 2 * (ε a : ℂ) * ψ a y) =ᵐ[volume]
      fun y ↦ F y - coordLaplacian (ψ a) y := by
    filter_upwards [ae_mem_nonsingularSet ξ] with y hy
    have hred := (isReducedHartreeFockEq_iff Z ξ ψ ε).1
      ((isHartreeFockEq_iff_isReducedHartreeFockEq Z ξ ψ ε).1 hhf) a y hy
    calc 2 * (ε a : ℂ) * ψ a y
        = F y - ((coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ) - 2 * (ε a : ℂ)) * ψ a y -
            2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) := by dsimp only [F]; ring
      _ = F y - coordLaplacian (ψ a) y := by rw [← hred]
  have hlhs : 2 * (ε a : ℂ) * (ψ a ⋆ℂ w) x =
      ∫ s : Euclid3, (2 * (ε a : ℂ) * ψ a (x - s)) * w s := by
    rw [convolution_eq_integral_swap,
      ← integral_const_mul (2 * (ε a : ℂ)) (fun s : Euclid3 ↦ ψ a (x - s) * w s)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    ring
  have hae_sub : (fun s : Euclid3 ↦ (2 * (ε a : ℂ) * ψ a (x - s)) * w s) =ᵐ[volume]
      fun s ↦ F (x - s) * w s - coordLaplacian (ψ a) (x - s) * w s := by
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae hae]
      with s hs
    rw [hs, sub_mul]
  have hiF := integrable_mul_sub_of_memLp_two hF2 hw2 x
  have hiL := integrable_mul_sub_of_memLp_two hLψ hw2 x
  rw [hlhs, integral_congr_ae hae_sub, integral_sub hiF hiL,
    ← convolution_eq_integral_swap (f := F) (g := w) x,
    ← convolution_eq_integral_swap (f := coordLaplacian (ψ a)) (g := w) x, h2a.2.2.2.2 x]

/-- **Theorem 3 (Theorem 2(b) form)**: when `w` additionally satisfies the decay hypotheses
of Theorem 2(b), `\eqref{eq7}` holds automatically and `\eqref{eq10}` (repaired `2 * ε_a`),
uniform continuity, and `C₀` decay of `ψ_a ⋆ℂ w` follow without assuming `\eqref{eq7}`. -/
theorem thm3_of_thm2b {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    (hψ_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a) x)
    (hψ2_top : ∀ a : Fin n, ∀ j : Fin 3, MemLp (partialDeriv2 j (ψ a)) ∞ volume)
    {w : Euclid3 → ℂ}
    (hw_diff : ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j w x)
    (hw1 : MemLp w 1 volume) (hw2 : MemLp w 2 volume)
    (hw2_2 : ∀ j : Fin 3, MemLp (partialDeriv2 j w) 2 volume)
    (hw1_bd : ∀ j : Fin 3, MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv j w x‖) ∞ volume)
    (hw2_bd :
      ∀ j : Fin 3, MemLp (fun x : Euclid3 ↦ (1 + ‖x‖) * ‖partialDeriv2 j w x‖) ∞ volume) :
    (∀ a : Fin n, ∀ j : Fin 3, ∀ x : Euclid3, SecondPartialDifferentiableAt j (ψ a ⋆ℂ w) x) ∧
      (∀ a : Fin n, ∀ x : Euclid3, coordLaplacian (ψ a ⋆ℂ w) x = (ψ a ⋆ℂ coordLaplacian w) x) ∧
      (∀ a : Fin n, ∀ x : Euclid3,
        2 * (ε a : ℂ) * (ψ a ⋆ℂ w) x =
          ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
            2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ w) x -
            (ψ a ⋆ℂ coordLaplacian w) x) ∧
      (∀ a : Fin n, UniformContinuous (ψ a ⋆ℂ w) ∧
        Tendsto (ψ a ⋆ℂ w) (cocompact Euclid3) (𝓝 0)) := by
  have hcs := (isClosedShellOrbitals_iff ψ).1 hψ
  have h2b : ∀ a : Fin n,
      (∀ j : Fin 3, ∀ x : Euclid3, SecondPartialDifferentiableAt j (ψ a ⋆ℂ w) x) ∧
        (∀ x : Euclid3, coordLaplacian (ψ a ⋆ℂ w) x = (ψ a ⋆ℂ coordLaplacian w) x) := fun a ↦ by
    have hψ_top : MemLp (ψ a) ∞ volume :=
      memLp_top_of_bound (hcs.1 a).aestronglyMeasurable 1 (.of_forall (hcs.2.1 a))
    have h := thm2b_of_coordLaplacian hG (hψ_diff a) hw_diff (hcs.2.2.1 a) hψ_top hw1 hw2
      (thm1_memLp_two_coordLaplacian hψ hhf a) (hψ2_top a) hw2_2 hw1_bd hw2_bd
    exact ⟨h.1, h.2.1⟩
  have h3 := thm3 hψ hhf hG hψ_diff hψ2_top hw1 hw2 hw2_2
    (fun a j x _ ↦ (h2b a).1 j x) (fun a x _ ↦ (h2b a).2 x)
  exact ⟨fun a ↦ (h2b a).1, fun a ↦ (h2b a).2, h3.1, h3.2⟩

/-- **Theorem 3 (Schwartz space specialization)**: every `w ∈ 𝓢(ℝ³, ℂ)` satisfies `\eqref{eq7}`
and `\eqref{eq10}` (with repaired `2 * ε_a`). -/
theorem thm3_schwartz {n : ℕ} {Z : Fin n → ℝ} {ξ : Fin n → Euclid3}
    {ψ : Fin n → Euclid3 → ℂ} {ε : Fin n → ℝ}
    (hψ : IsClosedShellOrbitals ψ) (hhf : IsHartreeFockEq Z ξ ψ ε)
    {G : Set Euclid3} (hG : IsIsolatedPointSet G)
    (hψ_diff : ∀ a : Fin n, ∀ j : Fin 3, ∀ x ∉ G, SecondPartialDifferentiableAt j (ψ a) x)
    (hψ2_top : ∀ a : Fin n, ∀ j : Fin 3, MemLp (partialDeriv2 j (ψ a)) ∞ volume)
    (w : 𝓢(Euclid3, ℂ)) :
    (∀ a : Fin n, ∀ j : Fin 3, ∀ x : Euclid3,
        SecondPartialDifferentiableAt j (ψ a ⋆ℂ (w : Euclid3 → ℂ)) x) ∧
      (∀ a : Fin n, ∀ x : Euclid3,
        coordLaplacian (ψ a ⋆ℂ (w : Euclid3 → ℂ)) x =
          (ψ a ⋆ℂ coordLaplacian (w : Euclid3 → ℂ)) x) ∧
      (∀ a : Fin n, ∀ x : Euclid3,
        2 * (ε a : ℂ) * (ψ a ⋆ℂ (w : Euclid3 → ℂ)) x =
          ((fun y ↦ (coulombPotential ψ y - (nuclearPotential Z ξ y : ℂ)) * ψ a y -
            2 * ∑ c : Fin n, exchangeKernel ψ a c y * ψ c y) ⋆ℂ (w : Euclid3 → ℂ)) x -
            (ψ a ⋆ℂ coordLaplacian (w : Euclid3 → ℂ)) x) ∧
      (∀ a : Fin n, UniformContinuous (ψ a ⋆ℂ (w : Euclid3 → ℂ)) ∧
        Tendsto (ψ a ⋆ℂ (w : Euclid3 → ℂ)) (cocompact Euclid3) (𝓝 0)) := by
  have hadm := schwartzMap_admissible w
  exact thm3_of_thm2b hψ hhf hG hψ_diff hψ2_top (fun j x _ ↦ hadm.2.2.2.1 j x)
    hadm.1 hadm.2.1 hadm.2.2.2.2.1 hadm.2.2.2.2.2.2.1 hadm.2.2.2.2.2.2.2

end Theorem3

end Papers.arxiv_2408_07708

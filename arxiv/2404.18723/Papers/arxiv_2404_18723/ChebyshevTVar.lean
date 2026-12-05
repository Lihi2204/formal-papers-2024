module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Akansha, "Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of
Bounded Variation", arXiv:2404.18723 (v1), https://arxiv.org/abs/2404.18723. Original paper
copyright (c) 2024 S. Akansha, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2404_18723.Preliminaries
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chebyshev $T$-Variation on General Intervals (Section 3, Eq. 3.2 and Remark 3.1)

This module formalizes the Chebyshev $T$-variation functional (`\label{eq:chebnormscale}`) and
Remark 3.1 from Section 3 of S. Akansha, *Exploring Chebyshev Polynomial Approximations: Error
Estimates for Functions of Bounded Variation* (`arXiv:2404.18723v1`), under standard Lean axioms:

* **Classical and distributional Chebyshev $T$-variation (`\label{eq:chebnormscale}`)**:
  $\mathcal{V}_T^{\mathrm{cl}}(a, b; g) =
  \int_0^\pi |g'(\mathsf{G}(\cos \theta))|\,\mathrm{d}\theta$
  and $\mathcal{V}_T(a, b; g) = \frac{2}{b - a} \int_{(a, b)} (1 - (\mathsf{G}^{-1}(x))^2)^{-1/2}\,
  \mathrm{d}|Dg|(x) \in [0, \infty]$.
* **Variation domination**: $\mathrm{Var}_{(a, b)}(g) \le \frac{b - a}{2}\mathcal{V}_T(a, b; g)$
  for right-continuous functions on $(a, b)$, and
  $\mathrm{Var}_{[a, b]}(g) \le \frac{b - a}{2}\mathcal{V}_T(a, b; g)$ when $g$ is continuous on
  $[a, b]$.
* **Exact evaluation for FTC and piecewise-jump functions**: agreement
  $\mathcal{V}_T(a, b; g) = \mathrm{ENNReal.ofReal}(\int_0^\pi |g'(\mathsf{G}(\cos \theta))|\,
  \mathrm{d}\theta)$ for functions satisfying the fundamental theorem of calculus on $[a, b]$, and
  exact jump-plus-integral evaluation when $g$ has an interior jump at $c \in (a, b)$.
* **Remark 3.1 separation witness**: $\mathcal{V}_T(-1, 1; \mathrm{id}) = \pi \ne 2 =
  \mathrm{Var}_{[-1, 1]}(\mathrm{id})$.

## Main declarations

* `Papers.«arxiv-2404.18723».clampIcc`
* `Papers.«arxiv-2404.18723».chebyshevClassicalTVar`, `Papers.«arxiv-2404.18723».chebyshevTVar`
* `Papers.«arxiv-2404.18723».variation_Ioo_le_chebyshevTVar`
* `Papers.«arxiv-2404.18723».eVariationOn_Ioo_le_chebyshevTVar`
* `Papers.«arxiv-2404.18723».eVariationOn_Icc_le_chebyshevTVar`
* `Papers.«arxiv-2404.18723».chebyshevTVar_eq_ofReal_integral_abs_deriv`
* `Papers.«arxiv-2404.18723».chebyshevTVar_piecewise_jump_eq`
* `Papers.«arxiv-2404.18723».chebyshevTVar_id_neg_one_one_ne_eVariationOn`

## Source correspondence

`errestimates.tex` (`arXiv:2404.18723v1`, Section 3, lines 342–410):
* Equation (3.2) (`\label{eq:chebnormscale}`, lines 343–345): `chebyshevClassicalTVar`,
  `chebyshevTVar`, `chebyshevTVar_eq_ofReal_integral_abs_deriv`, `chebyshevTVar_piecewise_jump_eq`.
* Remark 3.1 (lines 408–410): `chebyshevTVar_eq_ofReal_integral_abs_deriv`,
  `eVariationOn_Ioo_le_chebyshevTVar`, `eVariationOn_Icc_le_chebyshevTVar`,
  `chebyshevTVar_id_neg_one_one_ne_eVariationOn`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial.Chebyshev Set Topology
open scoped Polynomial Real ENNReal

namespace Papers.arxiv_2404_18723

/-- Constant-outside-$[a, b]$ clamping of a function $g : \mathbb{R} \to \mathbb{R}$:
`clampIcc a b g x = g (min (max x a) b)`. -/
def clampIcc (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g (min (max x a) b)

/-- Definitional formula for `clampIcc`. -/
theorem clampIcc_def (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    clampIcc a b g x = g (min (max x a) b) := rfl

@[simp]
theorem clampIcc_of_mem_Icc {a b : ℝ} (g : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampIcc a b g x = g x := by
  rw [clampIcc_def, max_eq_left hx.1, min_eq_left hx.2]

theorem clampIcc_of_le_left {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) {x : ℝ} (hx : x ≤ a) :
    clampIcc a b g x = g a := by
  rw [clampIcc_def, max_eq_right hx, min_eq_left hab]

theorem clampIcc_of_ge_right {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) {x : ℝ} (hx : b ≤ x) :
    clampIcc a b g x = g b := by
  rw [clampIcc_def, max_eq_left (hab.trans hx), min_eq_right hx]

/-- Clamping a function of bounded variation on $[a, b]$ produces a function of bounded variation
on all of $\mathbb{R}$. -/
theorem boundedVariationOn_clampIcc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc a b)) :
    BoundedVariationOn (clampIcc a b g) Set.univ := by
  let proj : ℝ → ℝ := fun x ↦ min (max x a) b
  have hproj_mono : Monotone proj := fun _ _ hxy ↦
    min_le_min_right b (max_le_max_right a hxy)
  have hproj_mem : ∀ x ∈ (Set.univ : Set ℝ), proj x ∈ Set.Icc a b := fun x _ ↦
    ⟨le_min (le_max_right x a) hab, min_le_right _ b⟩
  exact ne_top_of_le_ne_top hg
    (eVariationOn.comp_le_of_monotoneOn g proj (hproj_mono.monotoneOn _) hproj_mem)

/-- Classical Chebyshev $T$-variation of $g$ on $[a, b]$:
$\mathcal{V}_T^{\mathrm{cl}}(a, b; g) = \int_0^\pi |g'(\mathsf{G}(\cos \theta))|\,\mathrm{d}\theta$,
using the within-interval derivative on $[a, b]$. -/
noncomputable def chebyshevClassicalTVar (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, |derivWithin g (Set.Icc a b) (affineMap a b (Real.cos θ))|

/-- Definitional formula for `chebyshevClassicalTVar`. -/
theorem chebyshevClassicalTVar_def (a b : ℝ) (g : ℝ → ℝ) :
    chebyshevClassicalTVar a b g =
      ∫ θ in (0 : ℝ)..Real.pi, |derivWithin g (Set.Icc a b) (affineMap a b (Real.cos θ))| := rfl

/-- Distributional Chebyshev $T$-variation $\mathcal{V}_T(a, b; g) \in [0, \infty]$ on $(a, b)$:
$\frac{2}{b - a} \int_{(a, b)} (1 - (\mathsf{G}^{-1}(x))^2)^{-1/2}\,\mathrm{d}|D\tilde{g}|(x)$
when $g \in \mathrm{BV}([a, b])$ ($a < b$), and $\top$ otherwise. -/
noncomputable def chebyshevTVar (a b : ℝ) (g : ℝ → ℝ) : ℝ≥0∞ := by
  classical
  exact if h : a < b ∧ BoundedVariationOn (clampIcc a b g) Set.univ then
    ENNReal.ofReal (2 / (b - a)) *
      ∫⁻ x in Set.Ioo a b,
        ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹) ∂h.2.vectorMeasure.variation
  else
    ⊤

/-- Evaluation formula for `chebyshevTVar` when $a < b$ and `clampIcc a b g` has bounded variation
on $\mathbb{R}$. -/
theorem chebyshevTVar_of_boundedVariationOn {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : BoundedVariationOn (clampIcc a b g) Set.univ) :
    chebyshevTVar a b g =
      ENNReal.ofReal (2 / (b - a)) *
        ∫⁻ x in Set.Ioo a b,
          ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
            ∂hg.vectorMeasure.variation := by
  classical
  unfold chebyshevTVar
  split_ifs with h
  · rfl
  · exact absurd ⟨hab, hg⟩ h

private lemma one_le_inv_sqrt_one_sub_affineInv_sq {a b x : ℝ} (hab : a < b)
    (hx : x ∈ Set.Ioo a b) :
    1 ≤ (Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹ := by
  have ht_mem : affineInv a b x ∈ Set.Icc (-1 : ℝ) 1 :=
    affineInv_mem_Icc hab ⟨hx.1.le, hx.2.le⟩
  have ht_ne_neg1 : affineInv a b x ≠ -1 := fun h ↦ by
    have := congr_arg (affineMap a b) h
    rw [affineMap_affineInv hab.ne, affineMap_neg_one] at this
    linarith [hx.1]
  have ht_ne_1 : affineInv a b x ≠ 1 := fun h ↦ by
    have := congr_arg (affineMap a b) h
    rw [affineMap_affineInv hab.ne, affineMap_one] at this
    linarith [hx.2]
  have h1_lt : -1 < affineInv a b x := lt_of_le_of_ne ht_mem.1 (Ne.symm ht_ne_neg1)
  have h2_lt : affineInv a b x < 1 := lt_of_le_of_ne ht_mem.2 ht_ne_1
  have hpos : 0 < 1 - (affineInv a b x) ^ 2 := by nlinarith
  have hle1 : 1 - (affineInv a b x) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (affineInv a b x)]
  rw [one_le_inv₀ (Real.sqrt_pos.mpr hpos)]
  calc Real.sqrt (1 - (affineInv a b x) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle1
    _ = 1 := Real.sqrt_one

/-- Domination of the total-variation measure on $(a, b)$ by
$\frac{b - a}{2} \mathcal{V}_T(a, b; g)$. -/
theorem variation_Ioo_le_chebyshevTVar {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : BoundedVariationOn (clampIcc a b g) Set.univ) :
    hg.vectorMeasure.variation (Set.Ioo a b) ≤
      ENNReal.ofReal ((b - a) / 2) * chebyshevTVar a b g := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [chebyshevTVar_of_boundedVariationOn hab hg]
  have hlint :
      hg.vectorMeasure.variation (Set.Ioo a b) ≤
        ∫⁻ x in Set.Ioo a b,
          ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
            ∂hg.vectorMeasure.variation := by
    rw [← setLIntegral_one]
    refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
    simpa using ENNReal.ofReal_le_ofReal (one_le_inv_sqrt_one_sub_affineInv_sq hab hx)
  calc hg.vectorMeasure.variation (Set.Ioo a b)
      ≤ ∫⁻ x in Set.Ioo a b,
          ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
            ∂hg.vectorMeasure.variation := hlint
    _ = (ENNReal.ofReal ((b - a) / 2) * ENNReal.ofReal (2 / (b - a))) *
          ∫⁻ x in Set.Ioo a b,
            ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
              ∂hg.vectorMeasure.variation := by
        rw [← ENNReal.ofReal_mul (by positivity),
          show ((b - a) / 2) * (2 / (b - a)) = 1 by field_simp [hba_pos.ne'],
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal ((b - a) / 2) *
          (ENNReal.ofReal (2 / (b - a)) *
            ∫⁻ x in Set.Ioo a b,
              ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
                ∂hg.vectorMeasure.variation) := by ring

private lemma rightLim_clampIcc_eq_of_continuousWithinAt {a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    {g : ℝ → ℝ} (hrc : ContinuousWithinAt g (Set.Ici x) x) :
    (clampIcc a b g).rightLim x = g x := by
  have h_ev : clampIcc a b g =ᶠ[𝓝[>] x] g := by
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    exact clampIcc_of_mem_Icc g ⟨hx.1.le.trans hy.1.le, hy.2.le⟩
  have ht_g : Tendsto g (𝓝[>] x) (𝓝 (g x)) :=
    hrc.tendsto.mono_left (nhdsWithin_mono x Ioi_subset_Ici_self)
  have _ : (𝓝[>] x).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact rightLim_eq_of_tendsto (ht_g.congr' h_ev.symm)

private lemma rightLim_clampIcc_eq_left {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hca : ContinuousWithinAt g (Set.Icc a b) a) :
    (clampIcc a b g).rightLim a = g a := by
  have h_ev : clampIcc a b g =ᶠ[𝓝[>] a] g := by
    filter_upwards [Ioo_mem_nhdsGT hab] with y hy
    exact clampIcc_of_mem_Icc g ⟨hy.1.le, hy.2.le⟩
  have h_mem : ∀ᶠ y in 𝓝[>] a, y ∈ Set.Icc a b := by
    filter_upwards [Ioo_mem_nhdsGT hab] with y hy
    exact ⟨hy.1.le, hy.2.le⟩
  have ht_id : Tendsto id (𝓝[>] a) (𝓝[Set.Icc a b] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
      (tendsto_id.mono_left nhdsWithin_le_nhds) h_mem
  have ht_g : Tendsto g (𝓝[>] a) (𝓝 (g a)) := hca.tendsto.comp ht_id
  have _ : (𝓝[>] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact rightLim_eq_of_tendsto (ht_g.congr' h_ev.symm)

private lemma rightLim_clampIcc_eq_right {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (clampIcc a b g).rightLim b = g b := by
  have h_ev : clampIcc a b g =ᶠ[𝓝[>] b] fun _ ↦ g b := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : _ ∈ Set.Ioi b)
    exact clampIcc_of_ge_right hab g hy.le
  have _ : (𝓝[>] b).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact rightLim_eq_of_tendsto (tendsto_const_nhds.congr' h_ev.symm)

private lemma leftLim_clampIcc_eq_left {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (clampIcc a b g).leftLim a = g a := by
  have h_ev : clampIcc a b g =ᶠ[𝓝[<] a] fun _ ↦ g a := by
    filter_upwards [self_mem_nhdsWithin] with y (hy : _ ∈ Set.Iio a)
    exact clampIcc_of_le_left hab g hy.le
  have hnb : (𝓝[<] a).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' h_ev.symm)

private lemma leftLim_clampIcc_eq_right {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hcb : ContinuousWithinAt g (Set.Icc a b) b) :
    (clampIcc a b g).leftLim b = g b := by
  have h_ev : clampIcc a b g =ᶠ[𝓝[<] b] g := by
    filter_upwards [Ioo_mem_nhdsLT hab] with y hy
    exact clampIcc_of_mem_Icc g ⟨hy.1.le, hy.2.le⟩
  have h_mem : ∀ᶠ y in 𝓝[<] b, y ∈ Set.Icc a b := by
    filter_upwards [Ioo_mem_nhdsLT hab] with y hy
    exact ⟨hy.1.le, hy.2.le⟩
  have ht_id : Tendsto id (𝓝[<] b) (𝓝[Set.Icc a b] b) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
      (tendsto_id.mono_left nhdsWithin_le_nhds) h_mem
  have ht_g : Tendsto g (𝓝[<] b) (𝓝 (g b)) := hcb.tendsto.comp ht_id
  have hnb : (𝓝[<] b).NeBot := nhdsWithin_Iio_neBot le_rfl
  exact leftLim_eq_of_tendsto (ht_g.congr' h_ev.symm)

/-- Interior Jordan variation domination for right-continuous functions on $(a, b)$:
$\mathrm{Var}_{(a, b)}(g) \le \frac{b - a}{2} \mathcal{V}_T(a, b; g)$. -/
theorem eVariationOn_Ioo_le_chebyshevTVar {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc a b))
    (hrc : ∀ x ∈ Set.Ioo a b, ContinuousWithinAt g (Set.Ici x) x) :
    eVariationOn g (Set.Ioo a b) ≤ ENNReal.ofReal ((b - a) / 2) * chebyshevTVar a b g := by
  have hg_univ := boundedVariationOn_clampIcc hab.le hg
  have hvar_eq : hg_univ.vectorMeasure.variation (Set.Ioo a b) = eVariationOn g (Set.Ioo a b) := by
    rw [hg_univ.variation_vectorMeasure_Ioo_right]
    exact eVariationOn.congr fun x hx ↦ rightLim_clampIcc_eq_of_continuousWithinAt hx (hrc x hx)
  rw [← hvar_eq]
  exact variation_Ioo_le_chebyshevTVar hab hg_univ

/-- Closed-interval Jordan variation domination when $g$ is continuous on $[a, b]$:
$\mathrm{Var}_{[a, b]}(g) \le \frac{b - a}{2} \mathcal{V}_T(a, b; g)$. -/
theorem eVariationOn_Icc_le_chebyshevTVar {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : BoundedVariationOn g (Set.Icc a b)) (hcont : ContinuousOn g (Set.Icc a b)) :
    eVariationOn g (Set.Icc a b) ≤ ENNReal.ofReal ((b - a) / 2) * chebyshevTVar a b g := by
  have hg_univ := boundedVariationOn_clampIcc hab.le hg
  have h_eq_rl : Set.EqOn g (clampIcc a b g).rightLim (Set.Icc a b) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hgt
    · exact (rightLim_clampIcc_eq_left hab (hcont a ⟨le_rfl, hab.le⟩)).symm
    · rcases hx.2.eq_or_lt with rfl | hlt
      · exact (rightLim_clampIcc_eq_right hab.le g).symm
      · exact (rightLim_clampIcc_eq_of_continuousWithinAt ⟨hgt, hlt⟩
          (hcont.continuousAt (Icc_mem_nhds hgt hlt)).continuousWithinAt).symm
  have h_ioc : Set.Icc a b ⊆ Set.Ioc (a - 1) b := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hconst : Set.EqOn (clampIcc a b g).rightLim (fun _ ↦ g a) (Set.Ioo (a - 1) a) := by
    intro x hx
    have h_ev : clampIcc a b g =ᶠ[𝓝[>] x] fun _ ↦ g a := by
      filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
      exact clampIcc_of_le_left hab.le g hy.2.le
    have _ : (𝓝[>] x).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact rightLim_eq_of_tendsto (tendsto_const_nhds.congr' h_ev.symm)
  have h_split : Set.Ioc (a - 1) b = Set.Ioo (a - 1) a ∪ Set.Icc a b := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · intro hx
      rcases lt_or_ge x a with hlt | hge
      · exact Or.inl ⟨hx.1, hlt⟩
      · exact Or.inr ⟨hge, hx.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.le.trans hab.le⟩
      · exact ⟨by linarith, h2⟩
  have ha_sing : hg_univ.vectorMeasure.variation {a} = 0 := by
    rw [hg_univ.variation_vectorMeasure_singleton,
      rightLim_clampIcc_eq_left hab (hcont a ⟨le_rfl, hab.le⟩),
      leftLim_clampIcc_eq_left hab.le g, sub_self, eNorm_zero]
  have hb_sing : hg_univ.vectorMeasure.variation {b} = 0 := by
    rw [hg_univ.variation_vectorMeasure_singleton,
      rightLim_clampIcc_eq_right hab.le g,
      leftLim_clampIcc_eq_right hab (hcont b ⟨hab.le, le_rfl⟩), sub_self, eNorm_zero]
  have hIcc_Ioo : hg_univ.vectorMeasure.variation (Set.Icc a b) =
      hg_univ.vectorMeasure.variation (Set.Ioo a b) := by
    have h_ins : ({b} ∪ ({a} ∪ Set.Ioo a b) : Set ℝ) = Set.Icc a b := by
      ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo, Set.mem_Icc]
      constructor
      · rintro (rfl | rfl | ⟨h1, h2⟩)
        · exact ⟨hab.le, le_rfl⟩
        · exact ⟨le_rfl, hab.le⟩
        · exact ⟨h1.le, h2.le⟩
      · intro hx
        rcases hx.2.eq_or_lt with rfl | h2
        · exact Or.inl rfl
        · rcases hx.1.eq_or_lt with rfl | h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
    have hd1 : Disjoint ({b} : Set ℝ) ({a} ∪ Set.Ioo a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Set.mem_singleton_iff] at h1; subst h1
        rcases h2 with h2 | h2
        · rw [Set.mem_singleton_iff] at h2; linarith
        · exact lt_irrefl _ h2.2
    have hd2 : Disjoint ({a} : Set ℝ) (Set.Ioo a b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Set.mem_singleton_iff] at h1; subst h1; exact lt_irrefl _ h2.1
    rw [← h_ins, measure_union hd1 (measurableSet_singleton a |>.union measurableSet_Ioo),
      measure_union hd2 measurableSet_Ioo, ha_sing, hb_sing, zero_add, zero_add]
  have hvar_zero : eVariationOn (fun _ : ℝ ↦ g a) (Set.Ioo (a - 1) a) = 0 := by
    unfold eVariationOn
    simp
  have hvar_le : eVariationOn g (Set.Icc a b) ≤ hg_univ.vectorMeasure.variation (Set.Ioo a b) := by
    have h_disj : Disjoint (Set.Ioo (a - 1) a) (Set.Icc a b) :=
      Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioo (a - 1) a) (h2 : _ ∈ Set.Icc a b) ↦
        not_lt_of_ge h2.1 h1.2
    have h_union := measure_union (μ := hg_univ.vectorMeasure.variation) h_disj measurableSet_Icc
    rw [← h_split, hg_univ.variation_vectorMeasure_Ioc,
      hg_univ.variation_vectorMeasure_Ioo_right, eVariationOn.congr hconst,
      hvar_zero, zero_add, hIcc_Ioo] at h_union
    calc eVariationOn g (Set.Icc a b)
        = eVariationOn (clampIcc a b g).rightLim (Set.Icc a b) := eVariationOn.congr h_eq_rl
      _ ≤ eVariationOn (clampIcc a b g).rightLim (Set.Ioc (a - 1) b) := eVariationOn.mono _ h_ioc
      _ = hg_univ.vectorMeasure.variation (Set.Ioo a b) := h_union
  exact hvar_le.trans (variation_Ioo_le_chebyshevTVar hab hg_univ)

/-! ### Exact evaluation for FTC and piecewise-jump functions, and Remark 3.1 witness -/

private lemma boundedVariationOn_of_ftc {u v : ℝ} (huv : u ≤ v) {g g' : ℝ → ℝ}
    (hg'_cont : ContinuousOn g' (Set.Icc u v))
    (hftc : ∀ x ∈ Set.Icc u v, g x - g u = ∫ t in u..x, g' t) :
    BoundedVariationOn g (Set.Icc u v) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  let C : ℝ := max M 0
  have hC_nn : 0 ≤ C := le_max_right M 0
  have h_lip : ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, x ≤ y → |g y - g x| ≤ C * (y - x) := by
    intro x hx y hy hxy
    have hi_ux : IntervalIntegrable g' volume u x :=
      (hg'_cont.mono (Set.Icc_subset_Icc le_rfl (hxy.trans hy.2))).intervalIntegrable_of_Icc hx.1
    have hi_xy : IntervalIntegrable g' volume x y :=
      (hg'_cont.mono (Set.Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy
    have hgyx : g y - g x = ∫ t in x..y, g' t := by
      have h1 := hftc x hx
      have h2 := hftc y hy
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_ux hi_xy] at h2
      linarith
    rw [hgyx]
    refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans ?_
    refine (intervalIntegral.integral_mono_on hxy
      ((hg'_cont.abs.mono (Set.Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy)
      intervalIntegrable_const fun t ht ↦ ?_).trans_eq (by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
    have ht_uv : t ∈ Set.Icc u v := ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩
    have hmt : |g' t| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht_uv
    exact hmt.trans (le_max_left M 0)
  let h1 : ℝ → ℝ := fun x ↦ g x + C * x
  let h2 : ℝ → ℝ := fun x ↦ C * x
  have hh1_mono : MonotoneOn h1 (Set.Icc u v) := fun x hx y hy hxy ↦ by
    dsimp only [h1]
    have habs := h_lip x hx y hy hxy
    linarith [neg_abs_le (g y - g x)]
  have hh2_mono : MonotoneOn h2 (Set.Icc u v) := fun x _ y _ hxy ↦ by
    dsimp only [h2]; exact mul_le_mul_of_nonneg_left hxy hC_nn
  have hh1_bv : BoundedVariationOn h1 (Set.Icc u v) :=
    hh1_mono.boundedVariationOn (C := max |h1 u| |h1 v|) fun x hx ↦ abs_le.mpr
      ⟨by linarith [hh1_mono ⟨le_rfl, huv⟩ hx hx.1, neg_abs_le (h1 u), le_max_left |h1 u| |h1 v|],
       by linarith [hh1_mono hx ⟨huv, le_rfl⟩ hx.2, le_abs_self (h1 v), le_max_right |h1 u| |h1 v|]⟩
  have hh2_bv : BoundedVariationOn h2 (Set.Icc u v) :=
    hh2_mono.boundedVariationOn (C := max |h2 u| |h2 v|) fun x hx ↦ abs_le.mpr
      ⟨by linarith [hh2_mono ⟨le_rfl, huv⟩ hx hx.1, neg_abs_le (h2 u), le_max_left |h2 u| |h2 v|],
       by linarith [hh2_mono hx ⟨huv, le_rfl⟩ hx.2, le_abs_self (h2 v), le_max_right |h2 u| |h2 v|]⟩
  have hg_eq : g = h1 - h2 := by ext x; dsimp only [Pi.sub_apply, h1, h2]; ring
  rw [hg_eq]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hh1_bv, hh2_bv⟩) ?_
  refine iSup_le fun ⟨n, f, hf_mono, hf_mem⟩ ↦ ?_
  have hstep : ∀ i ∈ Finset.range n,
      edist ((h1 - h2) (f (i + 1))) ((h1 - h2) (f i)) ≤
        edist (h1 (f (i + 1))) (h1 (f i)) + edist (h2 (f (i + 1))) (h2 (f i)) := fun i _ ↦ by
    simp only [Pi.sub_apply, edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc |(h1 (f (i + 1)) - h2 (f (i + 1))) - (h1 (f i) - h2 (f i))|
        = |(h1 (f (i + 1)) - h1 (f i)) - (h2 (f (i + 1)) - h2 (f i))| := by ring_nf
      _ ≤ |h1 (f (i + 1)) - h1 (f i)| + |h2 (f (i + 1)) - h2 (f i)| := abs_sub _ _
  exact (Finset.sum_le_sum hstep).trans (by
    rw [Finset.sum_add_distrib]
    exact add_le_add
      (le_iSup (fun (p : ℕ × { w : ℕ → ℝ // Monotone w ∧ ∀ i, w i ∈ Set.Icc u v }) ↦
        ∑ i ∈ Finset.range p.1, edist (h1 (p.2.1 (i + 1))) (h1 (p.2.1 i))) ⟨n, f, hf_mono, hf_mem⟩)
      (le_iSup (fun (p : ℕ × { w : ℕ → ℝ // Monotone w ∧ ∀ i, w i ∈ Set.Icc u v }) ↦
        ∑ i ∈ Finset.range p.1, edist (h2 (p.2.1 (i + 1))) (h2 (p.2.1 i))) ⟨n, f, hf_mono, hf_mem⟩))

/-- On any open subinterval $(u, v) \subseteq (a, b)$ where $g$ is continuous on $[u, v]$ and
$g(x) - g(u) = \int_u^x g'(t)\,\mathrm{d}t$ with $g'$ continuous on $[u, v]$, the Radon–Stieltjes
total-variation measure of `clampIcc a b g` restricted to $(u, v)$ has Lebesgue density $|g'|$. -/
private lemma variation_restrict_Ioo_eq_withDensity {a b u v : ℝ} (hau : a ≤ u) (_ : u < v)
    (hvb : v ≤ b) {g g' : ℝ → ℝ} (hg_univ : BoundedVariationOn (clampIcc a b g) Set.univ)
    (hg_cont : ContinuousOn g (Set.Icc u v))
    (hg'_cont : ContinuousOn g' (Set.Icc u v))
    (hftc : ∀ x ∈ Set.Icc u v, g x - g u = ∫ t in u..x, g' t) :
    hg_univ.vectorMeasure.variation.restrict (Set.Ioo u v) =
      (volume.restrict (Set.Ioo u v)).withDensity (fun t ↦ ENNReal.ofReal |g' t|) := by
  refine MeasureTheory.Measure.ext_of_Ioc _ _ fun x y hxy ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ioc,
    withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]
  rcases le_or_gt (min y v) (max x u) with hle | hlt
  · have hemp : Set.Ioc x y ∩ Set.Ioo u v = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hxu : max x u < t := max_lt h1 h3
      have hyv : t ≤ min y v := le_min h2 h4.le
      linarith
    simp [hemp]
  · set p : ℝ := max x u
    set q : ℝ := min y v
    have hup : u ≤ p := le_max_right x u
    have hqv : q ≤ v := min_le_right y v
    have hpq_sub : Set.Icc p q ⊆ Set.Icc u v := Set.Icc_subset_Icc hup hqv
    have h_meas_eq_Ioo :
        hg_univ.vectorMeasure.variation (Set.Ioc x y ∩ Set.Ioo u v) =
          hg_univ.vectorMeasure.variation (Set.Ioo p q) ∧
        ∫⁻ t in Set.Ioc x y ∩ Set.Ioo u v, ENNReal.ofReal |g' t| =
          ∫⁻ t in Set.Ioo p q, ENNReal.ofReal |g' t| := by
      rcases lt_or_ge y v with hyv | hvy
      · have hq_eq : q = y := min_eq_left hyv.le
        have h_set : Set.Ioc x y ∩ Set.Ioo u v = Set.Ioo p q ∪ {y} := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_union,
            Set.mem_singleton_iff, p, q, hq_eq, max_lt_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩
            rcases h2.eq_or_lt with rfl | h2'
            · exact Or.inr rfl
            · exact Or.inl ⟨⟨h1, h3⟩, h2'⟩
          · rintro (⟨⟨h1, h3⟩, h2⟩ | rfl)
            · exact ⟨⟨h1, h2.le⟩, ⟨h3, h2.trans hyv⟩⟩
            · exact ⟨⟨hxy, le_rfl⟩, ⟨hup.trans_lt (hq_eq ▸ hlt), hyv⟩⟩
        have h_disj : Disjoint (Set.Ioo p q) {y} :=
          Set.disjoint_singleton_right.mpr (by simp [p, q, hq_eq])
        have hy_uv : y ∈ Set.Ioo u v :=
          ⟨hup.trans_lt (hq_eq ▸ hlt), hyv⟩
        have hy_cont : ContinuousAt (clampIcc a b g) y := by
          have h_ev : clampIcc a b g =ᶠ[𝓝 y] g := by
            filter_upwards [Ioo_mem_nhds (hau.trans_lt hy_uv.1) (hy_uv.2.trans_le hvb)] with z hz
            exact clampIcc_of_mem_Icc g ⟨hz.1.le, hz.2.le⟩
          exact (hg_cont.continuousAt (Icc_mem_nhds hy_uv.1 hy_uv.2)).congr_of_eventuallyEq h_ev
        have hnb1 : (𝓝[>] y).NeBot := nhdsWithin_Ioi_neBot le_rfl
        have hnb2 : (𝓝[<] y).NeBot := nhdsWithin_Iio_neBot le_rfl
        have hy_var : hg_univ.vectorMeasure.variation {y} = 0 := by
          rw [hg_univ.variation_vectorMeasure_singleton,
            rightLim_eq_of_tendsto (hy_cont.tendsto.mono_left nhdsWithin_le_nhds),
            leftLim_eq_of_tendsto (hy_cont.tendsto.mono_left nhdsWithin_le_nhds),
            sub_self, eNorm_zero]
        rw [h_set, measure_union h_disj (measurableSet_singleton y), hy_var, add_zero,
          lintegral_union (measurableSet_singleton y) h_disj, setLIntegral_measure_zero _ _
            (measure_singleton y), add_zero]
        exact ⟨rfl, rfl⟩
      · have h_set : Set.Ioc x y ∩ Set.Ioo u v = Set.Ioo p q := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, p, q, max_lt_iff,
            lt_min_iff]
          constructor
          · rintro ⟨⟨h1, _⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, ⟨h4.trans_le hvy, h4⟩⟩
          · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩; exact ⟨⟨h1, h2.le⟩, ⟨h3, h4⟩⟩
        exact ⟨congr_arg _ h_set, by rw [h_set]⟩
    rw [h_meas_eq_Ioo.1, h_meas_eq_Ioo.2]
    have h_rl_eq : Set.EqOn (clampIcc a b g).rightLim g (Set.Ioo p q) := fun t ht ↦
      rightLim_clampIcc_eq_of_continuousWithinAt ⟨hau.trans_lt (hup.trans_lt ht.1),
        ht.2.trans_le (hqv.trans hvb)⟩
        ((hg_cont.continuousAt (Icc_mem_nhds (hup.trans_lt ht.1)
          (ht.2.trans_le hqv))).continuousWithinAt)
    have h_rhs : ∫⁻ t in Set.Ioo p q, ENNReal.ofReal |g' t| =
        ENNReal.ofReal (∫ t in p..q, |g' t|) := by
      have hi : IntegrableOn (fun t ↦ |g' t|) (Set.Ioc p q) volume :=
        (hg'_cont.abs.mono hpq_sub).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [setLIntegral_congr Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ abs_nonneg _),
        intervalIntegral.integral_of_le hlt.le]
    rw [hg_univ.variation_vectorMeasure_Ioo_right, eVariationOn.congr h_rl_eq, h_rhs]
    have h_ftc_pq : ∀ s t, p ≤ s → s ≤ t → t ≤ q → g t - g s = ∫ r in s..t, g' r := by
      intro s t hps hst htq
      have hs := hftc s (hpq_sub ⟨hps, hst.trans htq⟩)
      have ht := hftc t (hpq_sub ⟨hps.trans hst, htq⟩)
      have hi_us : IntervalIntegrable g' volume u s :=
        (hg'_cont.mono (Set.Icc_subset_Icc le_rfl
          ((hst.trans htq).trans hqv))).intervalIntegrable_of_Icc (hup.trans hps)
      have hi_st : IntervalIntegrable g' volume s t :=
        (hg'_cont.mono (Set.Icc_subset_Icc (hup.trans hps)
          (htq.trans hqv))).intervalIntegrable_of_Icc hst
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_us hi_st] at ht
      linarith
    have h_upper : eVariationOn g (Set.Ioo p q) ≤ ENNReal.ofReal (∫ t in p..q, |g' t|) := by
      let F : ℝ → ℝ := fun t ↦ ∫ r in p..t, |g' r|
      have hF_mono : MonotoneOn F (Set.Ioo p q) := by
        intro s hs t ht hst
        dsimp only [F]
        have hi1 : IntervalIntegrable (fun r ↦ |g' r|) volume p s :=
          (hg'_cont.abs.mono (Set.Icc_subset_Icc hup
            (hs.2.le.trans hqv))).intervalIntegrable_of_Icc hs.1.le
        have hi2 : IntervalIntegrable (fun r ↦ |g' r|) volume s t :=
          (hg'_cont.abs.mono (Set.Icc_subset_Icc (hup.trans hs.1.le)
            (ht.2.le.trans hqv))).intervalIntegrable_of_Icc hst
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        have hnn : 0 ≤ ∫ r in s..t, |g' r| :=
          intervalIntegral.integral_nonneg hst fun _ _ ↦ abs_nonneg _
        linarith
      have h_lip : ∀ s t, s ∈ Set.Ioo p q → t ∈ Set.Ioo p q → s ≤ t →
          edist (g s) (g t) ≤ edist (F s) (F t) := by
        intro s t hs ht hst
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, abs_sub_comm (g s),
          abs_sub_comm (F s), abs_of_nonneg (sub_nonneg.mpr (hF_mono hs ht hst))]
        apply ENNReal.ofReal_le_ofReal
        rw [h_ftc_pq s t hs.1.le hst ht.2.le]
        dsimp only [F]
        have hi1 : IntervalIntegrable (fun r ↦ |g' r|) volume p s :=
          (hg'_cont.abs.mono (Set.Icc_subset_Icc hup
            (hs.2.le.trans hqv))).intervalIntegrable_of_Icc hs.1.le
        have hi2 : IntervalIntegrable (fun r ↦ |g' r|) volume s t :=
          (hg'_cont.abs.mono (Set.Icc_subset_Icc (hup.trans hs.1.le)
            (ht.2.le.trans hqv))).intervalIntegrable_of_Icc hst
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_sub_cancel_left]
        exact intervalIntegral.abs_integral_le_integral_abs hst
      have h_ev_le : eVariationOn g (Set.Ioo p q) ≤ eVariationOn F (Set.Ioo p q) := by
        unfold eVariationOn
        refine iSup_le fun ⟨n, f, hf_mono, hf_mem⟩ ↦ ?_
        calc ∑ i ∈ Finset.range n, edist (g (f (i + 1))) (g (f i))
            ≤ ∑ i ∈ Finset.range n, edist (F (f (i + 1))) (F (f i)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [edist_comm (g _), edist_comm (F _)]
              exact h_lip _ _ (hf_mem i) (hf_mem (i + 1)) (hf_mono (Nat.le_succ i))
          _ ≤ ⨆ (p' : ℕ × { f : ℕ → ℝ // Monotone f ∧ ∀ i, f i ∈ Set.Ioo p q }),
                ∑ i ∈ Finset.range p'.1, edist (F (p'.2.1 (i + 1))) (F (p'.2.1 i)) :=
              le_iSup (fun (p' : ℕ × { f : ℕ → ℝ // Monotone f ∧ ∀ i, f i ∈ Set.Ioo p q }) ↦
                ∑ i ∈ Finset.range p'.1, edist (F (p'.2.1 (i + 1))) (F (p'.2.1 i)))
                ⟨n, f, hf_mono, hf_mem⟩
      refine h_ev_le.trans ?_
      unfold eVariationOn
      refine iSup_le fun ⟨n, f, hf_mono, hf_mem⟩ ↦ ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h_tel : ∀ m : ℕ, ∑ i ∈ Finset.range m, edist (F (f (i + 1))) (F (f i)) =
            ENNReal.ofReal (F (f m) - F (f 0)) := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, edist_dist, Real.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr (hF_mono (hf_mem m) (hf_mem (m + 1))
                (hf_mono (Nat.le_succ m)))),
              ← ENNReal.ofReal_add (sub_nonneg.mpr (hF_mono (hf_mem 0) (hf_mem m)
                (hf_mono (Nat.zero_le m))))
                (sub_nonneg.mpr (hF_mono (hf_mem m) (hf_mem (m + 1)) (hf_mono (Nat.le_succ m))))]
            congr 1; ring
        rw [h_tel n]
        apply ENNReal.ofReal_le_ofReal
        have hf0 := hf_mem 0
        have hfn := hf_mem n
        have hF0_nn : 0 ≤ F (f 0) :=
          intervalIntegral.integral_nonneg hf0.1.le fun _ _ ↦ abs_nonneg _
        have hFn_le : F (f n) ≤ ∫ r in p..q, |g' r| := by
          dsimp only [F]
          have hi1 : IntervalIntegrable (fun r ↦ |g' r|) volume p (f n) :=
            (hg'_cont.abs.mono (Set.Icc_subset_Icc hup
              (hfn.2.le.trans hqv))).intervalIntegrable_of_Icc hfn.1.le
          have hi2 : IntervalIntegrable (fun r ↦ |g' r|) volume (f n) q :=
            (hg'_cont.abs.mono (Set.Icc_subset_Icc (hup.trans hfn.1.le)
              hqv)).intervalIntegrable_of_Icc hfn.2.le
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          have hnn : 0 ≤ ∫ r in (f n)..q, |g' r| :=
            intervalIntegral.integral_nonneg hfn.2.le fun _ _ ↦ abs_nonneg _
          linarith
        linarith
    have h_lower : ENNReal.ofReal (∫ t in p..q, |g' t|) ≤ eVariationOn g (Set.Ioo p q) := by
      have h_ne_top : eVariationOn g (Set.Ioo p q) ≠ ⊤ := by
        refine ne_top_of_le_ne_top hg_univ ?_
        calc eVariationOn g (Set.Ioo p q)
            = eVariationOn (clampIcc a b g) (Set.Ioo p q) :=
              eVariationOn.congr fun t ht ↦
                (clampIcc_of_mem_Icc g ⟨hau.trans (hup.trans ht.1.le),
                  (ht.2.le.trans hqv).trans hvb⟩).symm
          _ ≤ eVariationOn (clampIcc a b g) Set.univ :=
              eVariationOn.mono _ (Set.subset_univ _)
      rw [← ENNReal.ofReal_toReal h_ne_top]
      apply ENNReal.ofReal_le_ofReal
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hqp_pos : 0 < q - p := sub_pos.mpr hlt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg'_cont.mono hpq_sub)
      have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM p ⟨le_rfl, hlt.le⟩)
      have huc : UniformContinuousOn g' (Set.Icc p q) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hg'_cont.mono hpq_sub)
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.uniformContinuousOn_iff.mp huc (ε / (3 * (q - p))) (by positivity)
      obtain ⟨N0, hN0⟩ := exists_nat_gt ((q - p) / δ)
      obtain ⟨N1, hN1⟩ := exists_nat_gt (6 * (M + 1) * (q - p) / ε)
      let N : ℕ := max 3 (max N0 N1)
      have hN_ge3 : 3 ≤ N := le_max_left _ _
      have hN_real : (0 : ℝ) < (N : ℝ) := by positivity
      let grid : ℕ → ℝ := fun m ↦ p + (m : ℝ) * (q - p) / (N : ℝ)
      have hgrid0 : grid 0 = p := by simp [grid]
      have hgridN : grid N = q := by dsimp only [grid]; field_simp [hN_real.ne']; ring
      have hgrid_mono : Monotone grid := fun _ _ hmn ↦ by dsimp only [grid]; gcongr
      have hgrid_step : ∀ m : ℕ, grid (m + 1) - grid m = (q - p) / (N : ℝ) := fun m ↦ by
        dsimp only [grid]; push_cast; ring
      have hgrid_dist_lt : ∀ m : ℕ, grid (m + 1) - grid m < δ := fun m ↦ by
        rw [hgrid_step m, div_lt_iff₀ hN_real]
        have hlt0 : (q - p) / δ < (N : ℝ) :=
          hN0.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
        have := (div_lt_iff₀ hδ_pos).mp hlt0
        linarith
      have h_int_eq : ∫ t in p..q, |g' t| =
          ∑ m ∈ Finset.range N, ∫ t in grid m..grid (m + 1), |g' t| := by
        rw [← hgrid0, ← hgridN]
        exact (intervalIntegral.sum_integral_adjacent_intervals fun m hm ↦
          (hg'_cont.abs.mono (Set.Icc_subset_Icc
            (hup.trans (hgrid0 ▸ hgrid_mono (Nat.zero_le m)))
            ((hgridN ▸ hgrid_mono hm).trans hqv))).intervalIntegrable_of_Icc
            (hgrid_mono (Nat.le_succ m))).symm
      have h_term_bd : ∀ m ∈ Finset.range N,
          ∫ t in grid m..grid (m + 1), |g' t| ≤
            |g (grid (m + 1)) - g (grid m)| + (2 * ε / (3 * (q - p))) * ((q - p) / (N : ℝ)) := by
        intro m hm
        have hmN : m < N := Finset.mem_range.mp hm
        have hgm_ge : p ≤ grid m := hgrid0 ▸ hgrid_mono (Nat.zero_le m)
        have hgm1_le : grid (m + 1) ≤ q := hgridN ▸ hgrid_mono hmN
        have hstep_nn : 0 ≤ (q - p) / (N : ℝ) := div_nonneg hqp_pos.le hN_real.le
        have h_err_int : ∫ t in grid m..grid (m + 1), |g' t - g' (grid m)| ≤
            (ε / (3 * (q - p))) * ((q - p) / (N : ℝ)) := by
          refine (intervalIntegral.integral_mono_on (hgrid_mono (Nat.le_succ m))
            (((hg'_cont.mono (Set.Icc_subset_Icc (hup.trans hgm_ge)
              (hgm1_le.trans hqv))).sub continuousOn_const).abs.intervalIntegrable_of_Icc
              (hgrid_mono (Nat.le_succ m)))
            intervalIntegrable_const fun t ht ↦ ?_).trans_eq (by
              rw [intervalIntegral.integral_const, smul_eq_mul, hgrid_step m, mul_comm])
          have hdist_t : dist t (grid m) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            exact (sub_le_sub_right ht.2 _).trans_lt (hgrid_dist_lt m)
          have hclose := hδ t ⟨hgm_ge.trans ht.1, ht.2.trans hgm1_le⟩
            (grid m) ⟨hgm_ge, (hgrid_mono (Nat.le_succ m)).trans hgm1_le⟩ hdist_t
          rw [Real.dist_eq] at hclose
          exact hclose.le
        have h_diff1 : (∫ t in grid m..grid (m + 1), |g' t|) -
            |g' (grid m)| * ((q - p) / (N : ℝ)) ≤
            (ε / (3 * (q - p))) * ((q - p) / (N : ℝ)) := by
          have hc_int : ∫ t in grid m..grid (m + 1), |g' (grid m)| =
              |g' (grid m)| * ((q - p) / (N : ℝ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hgrid_step m, mul_comm]
          rw [← hc_int, ← intervalIntegral.integral_sub
            ((hg'_cont.abs.mono (Set.Icc_subset_Icc (hup.trans hgm_ge)
              (hgm1_le.trans hqv))).intervalIntegrable_of_Icc (hgrid_mono (Nat.le_succ m)))
            intervalIntegrable_const]
          exact (intervalIntegral.integral_mono_on (hgrid_mono (Nat.le_succ m))
            (((hg'_cont.abs.mono (Set.Icc_subset_Icc (hup.trans hgm_ge)
              (hgm1_le.trans hqv))).sub continuousOn_const).intervalIntegrable_of_Icc
              (hgrid_mono (Nat.le_succ m)))
            (((hg'_cont.mono (Set.Icc_subset_Icc (hup.trans hgm_ge)
              (hgm1_le.trans hqv))).sub continuousOn_const).abs.intervalIntegrable_of_Icc
              (hgrid_mono (Nat.le_succ m)))
            fun _ _ ↦ abs_sub_abs_le_abs_sub _ _).trans h_err_int
        have h_diff2 : |g' (grid m)| * ((q - p) / (N : ℝ)) ≤
            |g (grid (m + 1)) - g (grid m)| + (ε / (3 * (q - p))) * ((q - p) / (N : ℝ)) := by
          rw [h_ftc_pq (grid m) (grid (m + 1)) hgm_ge (hgrid_mono (Nat.le_succ m)) hgm1_le]
          have hc_eq : |g' (grid m)| * ((q - p) / (N : ℝ)) =
              |∫ t in grid m..grid (m + 1), g' (grid m)| := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hgrid_step m, abs_mul,
              abs_of_nonneg hstep_nn, mul_comm]
          rw [hc_eq]
          have hsub_eq : (∫ t in grid m..grid (m + 1), g' (grid m)) =
              (∫ t in grid m..grid (m + 1), g' t) -
                ∫ t in grid m..grid (m + 1), (g' t - g' (grid m)) := by
            have hi1 : IntervalIntegrable g' volume (grid m) (grid (m + 1)) :=
              (hg'_cont.mono (Set.Icc_subset_Icc (hup.trans hgm_ge)
                (hgm1_le.trans hqv))).intervalIntegrable_of_Icc (hgrid_mono (Nat.le_succ m))
            have hi2 : IntervalIntegrable (fun t ↦ g' t - g' (grid m)) volume
                (grid m) (grid (m + 1)) :=
              ((hg'_cont.mono (Set.Icc_subset_Icc (hup.trans hgm_ge)
                (hgm1_le.trans hqv))).sub continuousOn_const).intervalIntegrable_of_Icc
                (hgrid_mono (Nat.le_succ m))
            calc (∫ t in grid m..grid (m + 1), g' (grid m))
                = ∫ t in grid m..grid (m + 1), (g' t - (g' t - g' (grid m))) :=
                    intervalIntegral.integral_congr fun _ _ ↦ by ring
              _ = (∫ t in grid m..grid (m + 1), g' t) -
                    ∫ t in grid m..grid (m + 1), (g' t - g' (grid m)) :=
                    intervalIntegral.integral_sub hi1 hi2
          rw [hsub_eq]
          exact ((abs_sub _ _).trans (add_le_add le_rfl
            (intervalIntegral.abs_integral_le_integral_abs (hgrid_mono (Nat.le_succ m))))).trans
            (add_le_add le_rfl h_err_int)
        have h2eps : (2 * ε / (3 * (q - p))) * ((q - p) / (N : ℝ)) =
            (ε / (3 * (q - p))) * ((q - p) / (N : ℝ)) +
              (ε / (3 * (q - p))) * ((q - p) / (N : ℝ)) := by ring
        linarith
      have h_end_bd : ∀ m ∈ Finset.range N,
          |g (grid (m + 1)) - g (grid m)| ≤ M * ((q - p) / (N : ℝ)) := by
        intro m hm
        have hmN : m < N := Finset.mem_range.mp hm
        have hgm_ge : p ≤ grid m := hgrid0 ▸ hgrid_mono (Nat.zero_le m)
        have hgm1_le : grid (m + 1) ≤ q := hgridN ▸ hgrid_mono hmN
        rw [h_ftc_pq (grid m) (grid (m + 1)) hgm_ge (hgrid_mono (Nat.le_succ m)) hgm1_le]
        refine (intervalIntegral.abs_integral_le_integral_abs (hgrid_mono (Nat.le_succ m))).trans ?_
        refine (intervalIntegral.integral_mono_on (hgrid_mono (Nat.le_succ m))
          ((hg'_cont.abs.mono (Set.Icc_subset_Icc (hup.trans hgm_ge)
            (hgm1_le.trans hqv))).intervalIntegrable_of_Icc (hgrid_mono (Nat.le_succ m)))
          intervalIntegrable_const fun t ht ↦ ?_).trans_eq (by
            rw [intervalIntegral.integral_const, smul_eq_mul, hgrid_step m, mul_comm])
        simpa [Real.norm_eq_abs] using hM t ⟨hgm_ge.trans ht.1, ht.2.trans hgm1_le⟩
      have h_interior_sum :
          ∑ m ∈ Finset.Icc 1 (N - 2), |g (grid (m + 1)) - g (grid m)| ≤
            (eVariationOn g (Set.Ioo p q)).toReal := by
        let K : ℕ := N - 2
        let f_sub : ℕ → ℝ := fun i ↦ grid (min (i + 1) (N - 1))
        have hf_sub_mono : Monotone f_sub := fun i j hij ↦
          hgrid_mono (min_le_min_right _ (Nat.add_le_add_right hij 1))
        have hf_sub_mem : ∀ i, f_sub i ∈ Set.Ioo p q := fun i ↦ by
          dsimp only [f_sub]
          have h1 : 0 < min (i + 1) (N - 1) := by omega
          have h2 : min (i + 1) (N - 1) < N := by omega
          have hdiv : 0 < (q - p) / (N : ℝ) := div_pos hqp_pos hN_real
          refine ⟨?_, ?_⟩
          · rw [← hgrid0]; dsimp only [grid]
            simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
            have h1' : (0 : ℝ) < ((min (i + 1) (N - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr h1
            have : (0 : ℝ) < ((min (i + 1) (N - 1) : ℕ) : ℝ) * ((q - p) / (N : ℝ)) :=
              mul_pos h1' hdiv
            linarith [mul_div_assoc ((min (i + 1) (N - 1) : ℕ) : ℝ) (q - p) (N : ℝ)]
          · rw [← hgridN]; dsimp only [grid]
            have h2' : ((min (i + 1) (N - 1) : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr h2
            have : ((min (i + 1) (N - 1) : ℕ) : ℝ) * ((q - p) / (N : ℝ)) <
                (N : ℝ) * ((q - p) / (N : ℝ)) := mul_lt_mul_of_pos_right h2' hdiv
            linarith [mul_div_assoc ((min (i + 1) (N - 1) : ℕ) : ℝ) (q - p) (N : ℝ),
              mul_div_assoc (N : ℝ) (q - p) (N : ℝ)]
        have h_term_eq : ∑ i ∈ Finset.range K, edist (g (f_sub (i + 1))) (g (f_sub i)) =
            ∑ m ∈ Finset.Icc 1 (N - 2), ENNReal.ofReal |g (grid (m + 1)) - g (grid m)| := by
          have h_sum_shift : ∀ r : ℕ, r ≤ N - 2 →
              ∑ i ∈ Finset.range r, edist (g (f_sub (i + 1))) (g (f_sub i)) =
                ∑ m ∈ Finset.Icc 1 r, ENNReal.ofReal |g (grid (m + 1)) - g (grid m)| := by
            intro r hr
            induction r with
            | zero => simp
            | succ r ihr =>
              rw [Finset.sum_range_succ, ihr (by omega),
                Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1), edist_dist, Real.dist_eq]
              congr 2
              dsimp only [f_sub]
              rw [min_eq_left (by omega : r + 1 + 1 ≤ N - 1),
                min_eq_left (by omega : r + 1 ≤ N - 1)]
          exact h_sum_shift K le_rfl
        have h_enn : ∑ m ∈ Finset.Icc 1 (N - 2), ENNReal.ofReal |g (grid (m + 1)) - g (grid m)| ≤
            eVariationOn g (Set.Ioo p q) := by
          rw [← h_term_eq]
          exact le_iSup (fun (p' : ℕ × { f : ℕ → ℝ // Monotone f ∧ ∀ i, f i ∈ Set.Ioo p q }) ↦
            ∑ i ∈ Finset.range p'.1, edist (g (p'.2.1 (i + 1))) (g (p'.2.1 i)))
            ⟨K, f_sub, hf_sub_mono, hf_sub_mem⟩
        have h_toReal := ENNReal.toReal_mono h_ne_top h_enn
        rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)] at h_toReal
        simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using h_toReal
      have h_split_range : Finset.range N =
          insert 0 (insert (N - 1) (Finset.Icc 1 (N - 2))) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have h_sum_le : ∑ m ∈ Finset.range N, |g (grid (m + 1)) - g (grid m)| ≤
          2 * (M * ((q - p) / (N : ℝ))) + (eVariationOn g (Set.Ioo p q)).toReal := by
        rw [h_split_range, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
        have h0 := h_end_bd 0 (Finset.mem_range.mpr (by omega))
        have hN1_mem := h_end_bd (N - 1) (Finset.mem_range.mpr (by omega))
        linarith
      have h_small_end : 2 * (M * ((q - p) / (N : ℝ))) ≤ ε / 3 := by
        have hlt1 : 6 * (M + 1) * (q - p) / ε < (N : ℝ) :=
          hN1.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
        have h1 : 6 * (M + 1) * (q - p) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlt1
        have h2 : 2 * (M * (q - p)) ≤ (N : ℝ) * (ε / 3) := by nlinarith
        calc 2 * (M * ((q - p) / (N : ℝ)))
            = (2 * (M * (q - p))) / (N : ℝ) := by ring
          _ ≤ ((N : ℝ) * (ε / 3)) / (N : ℝ) := div_le_div_of_nonneg_right h2 hN_real.le
          _ = ε / 3 := mul_div_cancel_left₀ _ hN_real.ne'
      calc ∫ t in p..q, |g' t|
          = ∑ m ∈ Finset.range N, ∫ t in grid m..grid (m + 1), |g' t| := h_int_eq
        _ ≤ ∑ m ∈ Finset.range N,
              (|g (grid (m + 1)) - g (grid m)| + (2 * ε / (3 * (q - p))) * ((q - p) / (N : ℝ))) :=
            Finset.sum_le_sum h_term_bd
        _ = (∑ m ∈ Finset.range N, |g (grid (m + 1)) - g (grid m)|) +
              (N : ℝ) * ((2 * ε / (3 * (q - p))) * ((q - p) / (N : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (2 * (M * ((q - p) / (N : ℝ))) + (eVariationOn g (Set.Ioo p q)).toReal) +
              2 * ε / 3 := by
            have hcancel :
                (N : ℝ) * ((2 * ε / (3 * (q - p))) * ((q - p) / (N : ℝ))) = 2 * ε / 3 := by
              field_simp [hN_real.ne', hqp_pos.ne']
            linarith
        _ ≤ (eVariationOn g (Set.Ioo p q)).toReal + ε := by linarith
    exact le_antisymm h_upper h_lower

private lemma two_div_mul_lintegral_inv_sqrt_mul_abs_eq {a b u v : ℝ} (hau : a ≤ u) (huv : u < v)
    (hvb : v ≤ b) (g' : ℝ → ℝ) :
    ENNReal.ofReal (2 / (b - a)) *
        ∫⁻ x in Set.Ioo u v,
          ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹ * |g' x|) =
      ∫⁻ θ in Set.Ioo (Real.arccos (affineInv a b v)) (Real.arccos (affineInv a b u)),
        ENNReal.ofReal |g' (affineMap a b (Real.cos θ))| := by
  have hab : a < b := hau.trans_lt (huv.trans_le hvb)
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun θ ↦ affineMap a b (Real.cos θ)
  let φ' : ℝ → ℝ := fun θ ↦ -((b - a) / 2) * Real.sin θ
  set θ_v : ℝ := Real.arccos (affineInv a b v)
  set θ_u : ℝ := Real.arccos (affineInv a b u)
  have hu_mem : affineInv a b u ∈ Set.Icc (-1 : ℝ) 1 :=
    affineInv_mem_Icc hab ⟨hau, huv.le.trans hvb⟩
  have hv_mem : affineInv a b v ∈ Set.Icc (-1 : ℝ) 1 :=
    affineInv_mem_Icc hab ⟨hau.trans huv.le, hvb⟩
  have hθ_lt : θ_v < θ_u :=
    Real.arccos_lt_arccos hu_mem.1 ((strictMono_affineInv hab) huv) hv_mem.2
  have hθ_sub : Set.Ioo θ_v θ_u ⊆ Set.Ioo 0 Real.pi := fun θ hθ ↦
    ⟨lt_of_le_of_lt (Real.arccos_nonneg _) hθ.1,
     lt_of_lt_of_le hθ.2 (Real.arccos_le_pi _)⟩
  have h_img : φ '' Set.Ioo θ_v θ_u = Set.Ioo u v := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioo, φ]
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      have hθ0 : 0 ≤ θ := (Real.arccos_nonneg _).trans h1.le
      have hθpi : θ ≤ Real.pi := h2.le.trans (Real.arccos_le_pi _)
      constructor
      · have hcos : affineInv a b u < Real.cos θ := by
          simpa [θ_u, Real.cos_arccos hu_mem.1 hu_mem.2] using
            Real.strictAntiOn_cos ⟨hθ0, hθpi⟩ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ h2
        simpa [affineMap_affineInv hab.ne] using (strictMono_affineMap hab) hcos
      · have hcos : Real.cos θ < affineInv a b v := by
          simpa [θ_v, Real.cos_arccos hv_mem.1 hv_mem.2] using
            Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨hθ0, hθpi⟩ h1
        simpa [affineMap_affineInv hab.ne] using (strictMono_affineMap hab) hcos
    · rintro ⟨hx1, hx2⟩
      have hx_mem : affineInv a b x ∈ Set.Icc (-1 : ℝ) 1 :=
        affineInv_mem_Icc hab ⟨hau.trans hx1.le, hx2.le.trans hvb⟩
      refine ⟨Real.arccos (affineInv a b x), ⟨?_, ?_⟩, ?_⟩
      · exact Real.arccos_lt_arccos hx_mem.1 ((strictMono_affineInv hab) hx2) hv_mem.2
      · exact Real.arccos_lt_arccos hu_mem.1 ((strictMono_affineInv hab) hx1) hx_mem.2
      · rw [Real.cos_arccos hx_mem.1 hx_mem.2, affineMap_affineInv hab.ne]
  have h_deriv : ∀ θ ∈ Set.Ioo θ_v θ_u,
      HasDerivWithinAt φ (φ' θ) (Set.Ioo θ_v θ_u) θ := fun θ _ ↦ by
    have hd := (hasDerivAt_affineMap a b (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    exact (hd.congr_deriv (by dsimp only [φ']; ring)).hasDerivWithinAt
  have h_inj : Set.InjOn φ (Set.Ioo θ_v θ_u) := fun θ₁ h₁ θ₂ h₂ heq ↦
    (strictAntiOn_affineMap_cos hab).injOn
      ⟨(hθ_sub h₁).1.le, (hθ_sub h₁).2.le⟩ ⟨(hθ_sub h₂).1.le, (hθ_sub h₂).2.le⟩ heq
  rw [← h_img,
    MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo h_deriv h_inj,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (hθ_sub hθ).1 (hθ_sub hθ).2
  have h_abs_φ' : |φ' θ| = ((b - a) / 2) * Real.sin θ := by
    dsimp only [φ']
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < (b - a) / 2), abs_of_pos hsin_pos]
  have h_sqrt : Real.sqrt (1 - (affineInv a b (φ θ)) ^ 2) = Real.sin θ := by
    dsimp only [φ]
    rw [affineInv_affineMap hab.ne, ← Real.sin_sq, Real.sqrt_sq hsin_pos.le]
  rw [h_abs_φ', h_sqrt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hba_pos.ne', hsin_pos.ne']
  ring

private lemma setLIntegral_variation_Ioo_eq_angular {a b u v : ℝ} (hau : a ≤ u) (huv : u < v)
    (hvb : v ≤ b) {g g' : ℝ → ℝ} (hg_univ : BoundedVariationOn (clampIcc a b g) Set.univ)
    (hg_cont : ContinuousOn g (Set.Icc u v))
    (hg'_cont : ContinuousOn g' (Set.Icc u v))
    (hftc : ∀ x ∈ Set.Icc u v, g x - g u = ∫ t in u..x, g' t) :
    ENNReal.ofReal (2 / (b - a)) *
        ∫⁻ x in Set.Ioo u v,
          ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
            ∂hg_univ.vectorMeasure.variation =
      ∫⁻ θ in Set.Ioo (Real.arccos (affineInv a b v)) (Real.arccos (affineInv a b u)),
        ENNReal.ofReal |g' (affineMap a b (Real.cos θ))| := by
  have h_dens := variation_restrict_Ioo_eq_withDensity hau huv hvb hg_univ hg_cont hg'_cont hftc
  have h_meas_w : Measurable fun x ↦ ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_affineInv a b).pow 2))).measurable.inv)
  let g'_ext : ℝ → ℝ := Set.piecewise (Set.Icc u v) g' 0
  have hg'_ext_meas : Measurable g'_ext :=
    hg'_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
  have h_meas_g' : Measurable fun t ↦ ENNReal.ofReal |g'_ext t| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg'_ext_meas)
  have h_ae_g' : (fun t ↦ ENNReal.ofReal |g' t|) =ᵐ[volume.restrict (Set.Ioo u v)]
      fun t ↦ ENNReal.ofReal |g'_ext t| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hx_icc : t ∈ Set.Icc u v := Set.Ioo_subset_Icc_self ht
    dsimp only [g'_ext]
    rw [Set.piecewise_eq_of_mem _ _ _ hx_icc]
  have h_lint :
      ∫⁻ x in Set.Ioo u v, ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
        ∂hg_univ.vectorMeasure.variation =
      ∫⁻ x in Set.Ioo u v,
        ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹ * |g' x|) := by
    rw [h_dens, withDensity_congr_ae h_ae_g',
      lintegral_withDensity_eq_lintegral_mul (μ := volume.restrict (Set.Ioo u v))
        (f := fun t ↦ ENNReal.ofReal |g'_ext t|) h_meas_g' h_meas_w]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx_icc : x ∈ Set.Icc u v := Set.Ioo_subset_Icc_self hx
    simp only [Pi.mul_apply]
    dsimp only [g'_ext]
    rw [Set.piecewise_eq_of_mem _ _ _ hx_icc, mul_comm,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [h_lint]
  exact two_div_mul_lintegral_inv_sqrt_mul_abs_eq hau huv hvb g'

private lemma integral_abs_comp_affineMap_cos_integrable {a b u v : ℝ} (hab : a < b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) {g' : ℝ → ℝ}
    (hg'_cont : ContinuousOn g' (Set.Icc u v)) :
    IntervalIntegrable (fun θ ↦ |g' (affineMap a b (Real.cos θ))|) volume
      (Real.arccos (affineInv a b v)) (Real.arccos (affineInv a b u)) := by
  have hu_mem : affineInv a b u ∈ Set.Icc (-1 : ℝ) 1 :=
    affineInv_mem_Icc hab ⟨hau, huv.trans hvb⟩
  have hv_mem : affineInv a b v ∈ Set.Icc (-1 : ℝ) 1 :=
    affineInv_mem_Icc hab ⟨hau.trans huv, hvb⟩
  have hθ_le : Real.arccos (affineInv a b v) ≤ Real.arccos (affineInv a b u) :=
    Real.arccos_le_arccos ((strictMono_affineInv hab).monotone huv)
  refine ContinuousOn.intervalIntegrable_of_Icc hθ_le ?_
  refine (hg'_cont.abs).comp
    ((continuous_affineMap a b).continuousOn.comp Real.continuous_cos.continuousOn
      (fun _ _ ↦ Set.mem_univ _)) fun θ hθ ↦ ?_
  have hθ0 : 0 ≤ θ := (Real.arccos_nonneg _).trans hθ.1
  have hθpi : θ ≤ Real.pi := hθ.2.trans (Real.arccos_le_pi _)
  have hcos1 : affineInv a b u ≤ Real.cos θ := by
    simpa [Real.cos_arccos hu_mem.1 hu_mem.2] using
      Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (Real.arccos_le_pi _) hθ.2
  have hcos2 : Real.cos θ ≤ affineInv a b v := by
    simpa [Real.cos_arccos hv_mem.1 hv_mem.2] using
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hθpi hθ.1
  exact ⟨by simpa [affineMap_affineInv hab.ne] using (strictMono_affineMap hab).monotone hcos1,
    by simpa [affineMap_affineInv hab.ne] using (strictMono_affineMap hab).monotone hcos2⟩

private lemma setLIntegral_ofReal_abs_eq_ofReal_integral {u v : ℝ} (huv : u ≤ v) {h : ℝ → ℝ}
    (hint : IntervalIntegrable (fun θ ↦ |h θ|) volume u v) :
    ∫⁻ θ in Set.Ioo u v, ENNReal.ofReal |h θ| = ENNReal.ofReal (∫ θ in u..v, |h θ|) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_of_all _ fun _ ↦ abs_nonneg _),
    intervalIntegral.integral_of_le huv]

private lemma affineInv_right_eq_one {a b : ℝ} (hab : a < b) : affineInv a b b = 1 := by
  rw [affineInv_def]
  field_simp [(sub_pos.mpr hab).ne']
  ring

private lemma affineInv_left_eq_neg_one {a b : ℝ} (hab : a < b) : affineInv a b a = -1 := by
  rw [affineInv_def]
  field_simp [(sub_pos.mpr hab).ne']
  ring

/-- Exact evaluation of `chebyshevTVar` for functions satisfying the fundamental theorem of
calculus on $[a, b]$ with continuous derivative $g'$:
$\mathcal{V}_T(a, b; g) = \mathrm{ENNReal.ofReal}\left(\int_0^\pi |g'(\mathsf{G}(\cos \theta))|\,
\mathrm{d}\theta\right)$. -/
theorem chebyshevTVar_eq_ofReal_integral_abs_deriv {a b : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hftc : ∀ x ∈ Set.Icc a b, g x - g a = ∫ t in a..x, g' t) :
    chebyshevTVar a b g =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..Real.pi, |g' (affineMap a b (Real.cos θ))|) := by
  have hg_bv := boundedVariationOn_of_ftc hab.le hg'_cont hftc
  have hg_univ := boundedVariationOn_clampIcc hab.le hg_bv
  rw [chebyshevTVar_of_boundedVariationOn hab hg_univ,
    setLIntegral_variation_Ioo_eq_angular le_rfl hab le_rfl hg_univ hg_cont hg'_cont hftc]
  have hint := integral_abs_comp_affineMap_cos_integrable hab le_rfl hab.le le_rfl hg'_cont
  rw [affineInv_right_eq_one hab, Real.arccos_one,
    affineInv_left_eq_neg_one hab, Real.arccos_neg_one] at hint ⊢
  exact setLIntegral_ofReal_abs_eq_ofReal_integral Real.pi_pos.le hint

private lemma variation_restrict_Ioo_eq_of_eqOn {u v : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : BoundedVariationOn f₁ Set.univ) (hf₂ : BoundedVariationOn f₂ Set.univ)
    (heq : Set.EqOn f₁ f₂ (Set.Ioo u v)) :
    hf₁.vectorMeasure.variation.restrict (Set.Ioo u v) =
      hf₂.vectorMeasure.variation.restrict (Set.Ioo u v) := by
  refine MeasureTheory.Measure.ext_of_Ioc _ _ fun x y hxy ↦ ?_
  rw [Measure.restrict_apply measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
  rcases le_or_gt (min y v) (max x u) with hle | hlt
  · have hemp : Set.Ioc x y ∩ Set.Ioo u v = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      have hxu : max x u < t := max_lt h1 h3
      have hyv : t ≤ min y v := le_min h2 h4.le
      linarith
    simp [hemp]
  · set p : ℝ := max x u
    set q : ℝ := min y v
    have h_rl_eq : ∀ z ∈ Set.Ioo u v, f₁.rightLim z = f₂.rightLim z := fun z hz ↦ by
      have h_ev : f₁ =ᶠ[𝓝[>] z] f₂ := by
        filter_upwards [Ioo_mem_nhdsGT hz.2] with w hw
        exact heq ⟨hz.1.trans hw.1, hw.2⟩
      have _ : (𝓝[>] z).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact rightLim_eq_of_tendsto ((hf₂.tendsto_rightLim z).congr' h_ev.symm)
    rcases lt_or_ge y v with hyv | hvy
    · have h_set : Set.Ioc x y ∩ Set.Ioo u v = Set.Ioc p y := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, p, max_lt_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩; exact ⟨⟨h1, h3⟩, h2⟩
        · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h2.trans_lt hyv⟩⟩
      rw [h_set, hf₁.variation_vectorMeasure_Ioc, hf₂.variation_vectorMeasure_Ioc]
      exact eVariationOn.congr fun z hz ↦ h_rl_eq z ⟨(le_max_right x u).trans_lt hz.1,
        hz.2.trans_lt hyv⟩
    · have h_set : Set.Ioc x y ∩ Set.Ioo u v = Set.Ioo p v := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, p, max_lt_iff]
        constructor
        · rintro ⟨⟨h1, _⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, h4⟩
        · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨⟨h1, h4.le.trans hvy⟩, ⟨h3, h4⟩⟩
      rw [h_set, hf₁.variation_vectorMeasure_Ioo_right, hf₂.variation_vectorMeasure_Ioo_right]
      exact eVariationOn.congr fun z hz ↦ h_rl_eq z ⟨(le_max_right x u).trans_lt hz.1, hz.2⟩

/-- Exact evaluation of `chebyshevTVar` for a piecewise-FTC function on $[a, b]$ with a single
interior jump at $c \in (a, b)$ ($g(c^-) = g_1(c)$, $g(c^+) = g(c) = g_2(c)$) and separate
left/right derivatives $g'_1$ on $[a, c]$ and $g'_2$ on $[c, b]$:
$\mathcal{V}_T(a, b; g) = \mathrm{ENNReal.ofReal}\left(\frac{2}{b - a}
(1 - (\mathsf{G}^{-1}(c))^2)^{-1/2}|g_2(c) - g_1(c)| +
\int_0^{\arccos(\mathsf{G}^{-1}(c))} |g'_2(\mathsf{G}(\cos \theta))|\,\mathrm{d}\theta +
\int_{\arccos(\mathsf{G}^{-1}(c))}^\pi |g'_1(\mathsf{G}(\cos \theta))|\,\mathrm{d}\theta\right)$. -/
theorem chebyshevTVar_piecewise_jump_eq' {a b c : ℝ} (hac : a < c) (hcb : c < b)
    {g g₁ g₂ g'₁ g'₂ : ℝ → ℝ}
    (hg₁_cont : ContinuousOn g₁ (Set.Icc a c)) (hg'₁_cont : ContinuousOn g'₁ (Set.Icc a c))
    (hftc₁ : ∀ x ∈ Set.Icc a c, g₁ x - g₁ a = ∫ t in a..x, g'₁ t)
    (hg_eq₁ : ∀ x ∈ Set.Ico a c, g x = g₁ x)
    (hg₂_cont : ContinuousOn g₂ (Set.Icc c b)) (hg'₂_cont : ContinuousOn g'₂ (Set.Icc c b))
    (hftc₂ : ∀ x ∈ Set.Icc c b, g₂ x - g₂ c = ∫ t in c..x, g'₂ t)
    (hg_eq₂ : ∀ x ∈ Set.Icc c b, g x = g₂ x) :
    BoundedVariationOn g (Set.Icc a b) ∧
      chebyshevTVar a b g =
        ENNReal.ofReal ((2 / (b - a)) * (Real.sqrt (1 - (affineInv a b c) ^ 2))⁻¹ *
          |g₂ c - g₁ c| +
          ((∫ θ in (0 : ℝ)..(Real.arccos (affineInv a b c)), |g'₂ (affineMap a b (Real.cos θ))|) +
            ∫ θ in (Real.arccos (affineInv a b c))..Real.pi,
              |g'₁ (affineMap a b (Real.cos θ))|)) := by
  have hab : a < b := hac.trans hcb
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hg₁_ftc_bv := boundedVariationOn_of_ftc hac.le hg'₁_cont hftc₁
  have hg₂_ftc_bv := boundedVariationOn_of_ftc hcb.le hg'₂_cont hftc₂
  have hg₁_bv : BoundedVariationOn g (Set.Icc a c) := by
    let corr : ℝ → ℝ := fun x ↦ if x = c then g₂ c - g₁ c else 0
    have hcorr_bv : BoundedVariationOn corr (Set.Icc a c) := by
      rcases le_total 0 (g₂ c - g₁ c) with hnn | hnp
      · have hmono : MonotoneOn corr (Set.Icc a c) := fun x _ y hy _ ↦ by
          dsimp only [corr]; split_ifs with h1 h2 h3
          · exact le_rfl
          · exfalso; apply h2; linarith [hy.2]
          · exact hnn
          · exact le_rfl
        exact MonotoneOn.boundedVariationOn hmono (C := |g₂ c - g₁ c|) fun x _ ↦ by
          dsimp only [corr]; split_ifs <;> simp
      · have hanti : AntitoneOn corr (Set.Icc a c) := fun x hx y hy hxy ↦ by
          dsimp only [corr]; split_ifs with h1 h2 h3
          · exact le_rfl
          · exact hnp
          · exact absurd (le_antisymm hy.2 (h3 ▸ hxy)) h1
          · exact le_rfl
        refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := |g₂ c - g₁ c|)) ?_
        refine iSup_le fun ⟨n, f, hf_mono, hf_mem⟩ ↦ ?_
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have h_tel : ∀ m : ℕ, ∑ i ∈ Finset.range m, edist (corr (f (i + 1))) (corr (f i)) =
              ENNReal.ofReal (corr (f 0) - corr (f m)) := fun m ↦ by
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, ihm, edist_dist, Real.dist_eq,
                abs_of_nonpos (sub_nonpos.mpr (hanti (hf_mem m) (hf_mem (m + 1))
                  (hf_mono (Nat.le_succ m)))),
                ← ENNReal.ofReal_add (sub_nonneg.mpr (hanti (hf_mem 0) (hf_mem m)
                  (hf_mono (Nat.zero_le m))))
                  (neg_nonneg.mpr (sub_nonpos.mpr (hanti (hf_mem m) (hf_mem (m + 1))
                    (hf_mono (Nat.le_succ m)))))]
              congr 1; ring
          rw [h_tel n]
          apply ENNReal.ofReal_le_ofReal
          have h1 : corr (f 0) ≤ corr a := hanti ⟨le_rfl, hac.le⟩ (hf_mem 0) (hf_mem 0).1
          have h2 : corr c ≤ corr (f n) := hanti (hf_mem n) ⟨hac.le, le_rfl⟩ (hf_mem n).2
          dsimp only [corr] at h1 h2
          rw [ite_eq_right (fun h ↦ absurd h hac.ne)] at h1
          simp only [↓reduceIte] at h2
          linarith [neg_abs_le (g₂ c - g₁ c)]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hg₁_ftc_bv, hcorr_bv⟩) ?_
    have h_eq_sum : Set.EqOn g (fun x ↦ g₁ x + corr x) (Set.Icc a c) := fun x hx ↦ by
      rcases hx.2.eq_or_lt with hxc | hlt
      · rw [hxc]; simp only [corr, ↓reduceIte, hg_eq₂ c ⟨le_rfl, hcb.le⟩]; ring
      · simp [corr, hlt.ne, hg_eq₁ x ⟨hx.1, hlt⟩]
    rw [eVariationOn.congr h_eq_sum]
    refine iSup_le fun ⟨n, f, hf_mono, hf_mem⟩ ↦ ?_
    have hstep : ∀ i ∈ Finset.range n,
        edist (g₁ (f (i + 1)) + corr (f (i + 1))) (g₁ (f i) + corr (f i)) ≤
          edist (g₁ (f (i + 1))) (g₁ (f i)) + edist (corr (f (i + 1))) (corr (f i)) := fun i _ ↦ by
      simp only [edist_dist, Real.dist_eq]
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc |(g₁ (f (i + 1)) + corr (f (i + 1))) - (g₁ (f i) + corr (f i))|
          = |(g₁ (f (i + 1)) - g₁ (f i)) + (corr (f (i + 1)) - corr (f i))| :=
            congr_arg abs (by ring)
        _ ≤ |g₁ (f (i + 1)) - g₁ (f i)| + |corr (f (i + 1)) - corr (f i)| := abs_add_le _ _
    exact (Finset.sum_le_sum hstep).trans (by
      rw [Finset.sum_add_distrib]
      exact add_le_add
        (le_iSup (fun (p : ℕ × { w : ℕ → ℝ // Monotone w ∧ ∀ i, w i ∈ Set.Icc a c }) ↦
          ∑ i ∈ Finset.range p.1, edist (g₁ (p.2.1 (i + 1))) (g₁ (p.2.1 i)))
          ⟨n, f, hf_mono, hf_mem⟩)
        (le_iSup (fun (p : ℕ × { w : ℕ → ℝ // Monotone w ∧ ∀ i, w i ∈ Set.Icc a c }) ↦
          ∑ i ∈ Finset.range p.1, edist (corr (p.2.1 (i + 1))) (corr (p.2.1 i)))
          ⟨n, f, hf_mono, hf_mem⟩))
  have hg₂_bv : BoundedVariationOn g (Set.Icc c b) := by
    unfold BoundedVariationOn
    rw [eVariationOn.congr fun x hx ↦ hg_eq₂ x hx]
    exact hg₂_ftc_bv
  have hg_bv : BoundedVariationOn g (Set.Icc a b) := by
    unfold BoundedVariationOn
    rw [← Set.Icc_union_Icc_eq_Icc hac.le hcb.le,
      eVariationOn.union g (isGreatest_Icc hac.le) (isLeast_Icc hcb.le)]
    exact ENNReal.add_ne_top.mpr ⟨hg₁_bv, hg₂_bv⟩
  refine ⟨hg_bv, ?_⟩
  have hg_univ := boundedVariationOn_clampIcc hab.le hg_bv
  have hg₁_univ := boundedVariationOn_clampIcc hac.le hg₁_ftc_bv
  rw [chebyshevTVar_of_boundedVariationOn hab hg_univ]
  have h_split_Ioo : Set.Ioo a b = Set.Ioo a c ∪ ({c} ∪ Set.Ioo c b) := by
    ext x
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases lt_trichotomy x c with h1 | rfl | h2
      · exact Or.inl ⟨hx.1, h1⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h2, hx.2⟩)
    · rintro (⟨h1, h2⟩ | rfl | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hcb⟩
      · exact ⟨hac, hcb⟩
      · exact ⟨hac.trans h1, h2⟩
  have hd1 : Disjoint (Set.Ioo a c) ({c} ∪ Set.Ioo c b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h2 with h2 | h2
      · rw [Set.mem_singleton_iff] at h2; subst h2; exact lt_irrefl _ h1.2
      · linarith [h1.2, h2.1]
  have hd2 : Disjoint ({c} : Set ℝ) (Set.Ioo c b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rw [Set.mem_singleton_iff] at h1; subst h1; exact lt_irrefl _ h2.1
  rw [h_split_Ioo,
    lintegral_union (measurableSet_singleton c |>.union measurableSet_Ioo) hd1,
    lintegral_union measurableSet_Ioo hd2, mul_add, mul_add]
  have h_eqOn_ac : Set.EqOn (clampIcc a b g) (clampIcc a c g₁) (Set.Ioo a c) := fun x hx ↦ by
    rw [clampIcc_of_mem_Icc g ⟨hx.1.le, hx.2.le.trans hcb.le⟩,
      clampIcc_of_mem_Icc g₁ ⟨hx.1.le, hx.2.le⟩,
      hg_eq₁ x ⟨hx.1.le, hx.2⟩]
  have h_part1 :
      ENNReal.ofReal (2 / (b - a)) *
          ∫⁻ x in Set.Ioo a c,
            ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
              ∂hg_univ.vectorMeasure.variation =
        ∫⁻ θ in Set.Ioo (Real.arccos (affineInv a b c)) (Real.arccos (affineInv a b a)),
          ENNReal.ofReal |g'₁ (affineMap a b (Real.cos θ))| := by
    have h_meas_w : Measurable fun x ↦
        ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹) :=
      ENNReal.measurable_ofReal.comp
        ((Real.continuous_sqrt.comp (continuous_const.sub
          ((continuous_affineInv a b).pow 2))).measurable.inv)
    let g'_ext : ℝ → ℝ := Set.piecewise (Set.Icc a c) g'₁ 0
    have hg'_ext_meas : Measurable g'_ext :=
      hg'₁_cont.measurable_piecewise continuous_zero.continuousOn measurableSet_Icc
    have h_ae_g' : (fun t ↦ ENNReal.ofReal |g'₁ t|) =ᵐ[volume.restrict (Set.Ioo a c)]
        fun t ↦ ENNReal.ofReal |g'_ext t| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hx_icc : t ∈ Set.Icc a c := Set.Ioo_subset_Icc_self ht
      dsimp only [g'_ext]
      rw [Set.piecewise_eq_of_mem _ _ _ hx_icc]
    have h_dens := variation_restrict_Ioo_eq_withDensity le_rfl hac le_rfl hg₁_univ
      hg₁_cont hg'₁_cont hftc₁
    rw [variation_restrict_Ioo_eq_of_eqOn hg_univ hg₁_univ h_eqOn_ac, h_dens,
      withDensity_congr_ae h_ae_g',
      lintegral_withDensity_eq_lintegral_mul (μ := volume.restrict (Set.Ioo a c))
        (f := fun t ↦ ENNReal.ofReal |g'_ext t|)
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hg'_ext_meas)) h_meas_w]
    have h_lint :
        ∫⁻ x in Set.Ioo a c,
          ENNReal.ofReal |g'_ext x| *
            ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹) =
        ∫⁻ x in Set.Ioo a c,
          ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹ * |g'₁ x|) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp only [g'_ext]
      rw [Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self hx), mul_comm,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    simpa only [Pi.mul_apply] using
      (congr_arg (ENNReal.ofReal (2 / (b - a)) * ·) h_lint).trans
        (two_div_mul_lintegral_inv_sqrt_mul_abs_eq le_rfl hac hcb.le g'₁)
  have h_part2 :
      ENNReal.ofReal (2 / (b - a)) *
          ∫⁻ x in ({c} : Set ℝ),
            ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
              ∂hg_univ.vectorMeasure.variation =
        ENNReal.ofReal ((2 / (b - a)) *
          (Real.sqrt (1 - (affineInv a b c) ^ 2))⁻¹ * |g₂ c - g₁ c|) := by
    have h_rl : (clampIcc a b g).rightLim c = g₂ c := by
      have h_ev : clampIcc a b g =ᶠ[𝓝[>] c] g₂ := by
        filter_upwards [Ioo_mem_nhdsGT hcb] with y hy
        rw [clampIcc_of_mem_Icc g ⟨hac.le.trans hy.1.le, hy.2.le⟩,
          hg_eq₂ y ⟨hy.1.le, hy.2.le⟩]
      have h_mem : ∀ᶠ y in 𝓝[>] c, y ∈ Set.Icc c b := by
        filter_upwards [Ioo_mem_nhdsGT hcb] with y hy
        exact ⟨hy.1.le, hy.2.le⟩
      have ht_id : Tendsto id (𝓝[>] c) (𝓝[Set.Icc c b] c) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
          (tendsto_id.mono_left nhdsWithin_le_nhds) h_mem
      have ht : Tendsto g₂ (𝓝[>] c) (𝓝 (g₂ c)) :=
        (hg₂_cont c ⟨le_rfl, hcb.le⟩).tendsto.comp ht_id
      have _ : (𝓝[>] c).NeBot := nhdsWithin_Ioi_neBot le_rfl
      exact rightLim_eq_of_tendsto (ht.congr' h_ev.symm)
    have h_ll : (clampIcc a b g).leftLim c = g₁ c := by
      have h_ev : clampIcc a b g =ᶠ[𝓝[<] c] g₁ := by
        filter_upwards [Ioo_mem_nhdsLT hac] with y hy
        rw [clampIcc_of_mem_Icc g ⟨hy.1.le, hy.2.le.trans hcb.le⟩,
          hg_eq₁ y ⟨hy.1.le, hy.2⟩]
      have h_mem : ∀ᶠ y in 𝓝[<] c, y ∈ Set.Icc a c := by
        filter_upwards [Ioo_mem_nhdsLT hac] with y hy
        exact ⟨hy.1.le, hy.2.le⟩
      have ht_id : Tendsto id (𝓝[<] c) (𝓝[Set.Icc a c] c) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
          (tendsto_id.mono_left nhdsWithin_le_nhds) h_mem
      have ht : Tendsto g₁ (𝓝[<] c) (𝓝 (g₁ c)) :=
        (hg₁_cont c ⟨hac.le, le_rfl⟩).tendsto.comp ht_id
      have hnb : (𝓝[<] c).NeBot := nhdsWithin_Iio_neBot le_rfl
      exact leftLim_eq_of_tendsto (ht.congr' h_ev.symm)
    have h_sing : hg_univ.vectorMeasure.variation {c} = ENNReal.ofReal |g₂ c - g₁ c| := by
      rw [hg_univ.variation_vectorMeasure_singleton, h_rl, h_ll, Real.eNorm_eq_ofReal_abs]
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
      mul_comm, h_sing, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have h_part3 :
      ENNReal.ofReal (2 / (b - a)) *
          ∫⁻ x in Set.Ioo c b,
            ENNReal.ofReal ((Real.sqrt (1 - (affineInv a b x) ^ 2))⁻¹)
              ∂hg_univ.vectorMeasure.variation =
        ∫⁻ θ in Set.Ioo (Real.arccos (affineInv a b b)) (Real.arccos (affineInv a b c)),
          ENNReal.ofReal |g'₂ (affineMap a b (Real.cos θ))| :=
    setLIntegral_variation_Ioo_eq_angular hac.le hcb le_rfl hg_univ
      (hg₂_cont.congr fun x hx ↦ hg_eq₂ x hx) hg'₂_cont
      (fun x hx ↦ by rw [hg_eq₂ x hx, hg_eq₂ c ⟨le_rfl, hcb.le⟩]; exact hftc₂ x hx)
  rw [h_part1, h_part2, h_part3]
  have hint1 := integral_abs_comp_affineMap_cos_integrable hab le_rfl hac.le hcb.le hg'₁_cont
  have hint2 := integral_abs_comp_affineMap_cos_integrable hab hac.le hcb.le le_rfl hg'₂_cont
  have hθc_bounds : 0 ≤ Real.arccos (affineInv a b c) ∧
      Real.arccos (affineInv a b c) ≤ Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  rw [affineInv_right_eq_one hab, Real.arccos_one] at hint2 ⊢
  rw [affineInv_left_eq_neg_one hab, Real.arccos_neg_one] at hint1 ⊢
  rw [setLIntegral_ofReal_abs_eq_ofReal_integral hθc_bounds.2 hint1,
    setLIntegral_ofReal_abs_eq_ofReal_integral hθc_bounds.1 hint2,
    ← ENNReal.ofReal_add (by positivity)
      (intervalIntegral.integral_nonneg hθc_bounds.1 (fun _ _ ↦ abs_nonneg _)),
    ← ENNReal.ofReal_add
      (intervalIntegral.integral_nonneg hθc_bounds.2 (fun _ _ ↦ abs_nonneg _))
      (add_nonneg (by positivity)
        (intervalIntegral.integral_nonneg hθc_bounds.1 (fun _ _ ↦ abs_nonneg _)))]
  congr 1; ring

/-- Exact evaluation of `chebyshevTVar` for a piecewise-FTC function on $[a, b]$ with a single
interior jump at $c \in (a, b)$ ($g(c^-) = g_1(c)$, $g(c^+) = g(c) = g_2(c)$):
$\mathcal{V}_T(a, b; g) = \mathrm{ENNReal.ofReal}\left(\frac{2}{b - a}
(1 - (\mathsf{G}^{-1}(c))^2)^{-1/2}|g_2(c) - g_1(c)| +
\int_0^\pi |g'(\mathsf{G}(\cos \theta))|\,\mathrm{d}\theta\right)$. -/
theorem chebyshevTVar_piecewise_jump_eq {a b c : ℝ} (hac : a < c) (hcb : c < b)
    {g g₁ g₂ g' : ℝ → ℝ}
    (hg₁_cont : ContinuousOn g₁ (Set.Icc a c)) (hg'₁_cont : ContinuousOn g' (Set.Icc a c))
    (hftc₁ : ∀ x ∈ Set.Icc a c, g₁ x - g₁ a = ∫ t in a..x, g' t)
    (hg_eq₁ : ∀ x ∈ Set.Ico a c, g x = g₁ x)
    (hg₂_cont : ContinuousOn g₂ (Set.Icc c b)) (hg'₂_cont : ContinuousOn g' (Set.Icc c b))
    (hftc₂ : ∀ x ∈ Set.Icc c b, g₂ x - g₂ c = ∫ t in c..x, g' t)
    (hg_eq₂ : ∀ x ∈ Set.Icc c b, g x = g₂ x) :
    BoundedVariationOn g (Set.Icc a b) ∧
      chebyshevTVar a b g =
        ENNReal.ofReal ((2 / (b - a)) * (Real.sqrt (1 - (affineInv a b c) ^ 2))⁻¹ *
          |g₂ c - g₁ c| +
          ∫ θ in (0 : ℝ)..Real.pi, |g' (affineMap a b (Real.cos θ))|) := by
  have hab : a < b := hac.trans hcb
  obtain ⟨hbv, heq⟩ := chebyshevTVar_piecewise_jump_eq' hac hcb
    hg₁_cont hg'₁_cont hftc₁ hg_eq₁ hg₂_cont hg'₂_cont hftc₂ hg_eq₂
  refine ⟨hbv, heq.trans ?_⟩
  have hint1 := integral_abs_comp_affineMap_cos_integrable hab le_rfl hac.le hcb.le hg'₁_cont
  have hint2 := integral_abs_comp_affineMap_cos_integrable hab hac.le hcb.le le_rfl hg'₂_cont
  rw [affineInv_right_eq_one hab, Real.arccos_one] at hint2
  rw [affineInv_left_eq_neg_one hab, Real.arccos_neg_one] at hint1
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint2 hint1
  congr 1
  linarith

/-- **Remark 3.1 separation witness**: for $g(x) = x$ on $[-1, 1]$,
$\mathcal{V}_T(-1, 1; \mathrm{id}) = \mathrm{ENNReal.ofReal}\ \pi$ whereas
$\mathrm{Var}_{[-1, 1]}(\mathrm{id}) = \mathrm{ENNReal.ofReal}\ 2$, showing that the Chebyshev
$T$-variation strictly exceeds the ordinary Jordan total variation in general. -/
theorem chebyshevTVar_id_neg_one_one_ne_eVariationOn :
    chebyshevTVar (-1) 1 (id : ℝ → ℝ) = ENNReal.ofReal Real.pi ∧
      eVariationOn (id : ℝ → ℝ) (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 ∧
      chebyshevTVar (-1) 1 (id : ℝ → ℝ) ≠ eVariationOn (id : ℝ → ℝ) (Set.Icc (-1 : ℝ) 1) := by
  have h_tvar : chebyshevTVar (-1) 1 (id : ℝ → ℝ) = ENNReal.ofReal Real.pi := by
    rw [chebyshevTVar_eq_ofReal_integral_abs_deriv (g' := fun _ ↦ 1) (by norm_num)
      continuous_id.continuousOn continuous_const.continuousOn
      (fun x _ ↦ by simp [intervalIntegral.integral_const, smul_eq_mul])]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  have h_evar : eVariationOn (id : ℝ → ℝ) (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
    refine le_antisymm ?_ ?_
    · unfold eVariationOn
      refine iSup_le fun ⟨n, f, hf_mono, hf_mem⟩ ↦ ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have h_tel : ∀ m : ℕ, ∑ i ∈ Finset.range m, edist (f (i + 1)) (f i) =
            ENNReal.ofReal (f m - f 0) := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, edist_dist, Real.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr (hf_mono (Nat.le_succ m))),
              ← ENNReal.ofReal_add (sub_nonneg.mpr (hf_mono (Nat.zero_le m)))
                (sub_nonneg.mpr (hf_mono (Nat.le_succ m)))]
            congr 1; ring
        simp only [id_eq]
        rw [h_tel n]
        apply ENNReal.ofReal_le_ofReal
        linarith [(hf_mem 0).1, (hf_mem n).2]
    · let f2 : ℕ → ℝ := fun i ↦ if i = 0 then -1 else 1
      have h2 : ∑ i ∈ Finset.range 1, edist (f2 (i + 1)) (f2 i) = ENNReal.ofReal 2 := by
        simp only [Finset.range_one, Finset.sum_singleton, f2, ↓reduceIte,
          edist_dist, Real.dist_eq]
        norm_num
      rw [← h2]
      unfold eVariationOn
      refine le_iSup (fun (p : ℕ × { f : ℕ → ℝ // Monotone f ∧ ∀ i, f i ∈ Set.Icc (-1 : ℝ) 1 }) ↦
        ∑ i ∈ Finset.range p.1, edist (p.2.1 (i + 1)) (p.2.1 i)) ⟨1, f2, ?_, ?_⟩
      · intro i j hij
        dsimp only [f2]
        split_ifs with h1 h2 h3
        · exact le_rfl
        · norm_num
        · omega
        · exact le_rfl
      · intro i
        dsimp only [f2]
        split_ifs <;> simp
  refine ⟨h_tvar, h_evar, ?_⟩
  rw [h_tvar, h_evar, ne_eq, ENNReal.ofReal_eq_ofReal_iff Real.pi_pos.le (by norm_num)]
  have hpi3 : (3 : ℝ) ≤ Real.pi := by
    have h1 := Real.sin_le (by positivity : (0 : ℝ) ≤ Real.pi / 6)
    rw [Real.sin_pi_div_six] at h1
    linarith
  linarith

end Papers.arxiv_2404_18723

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helder Rojas, Nilton Rojas, Espinoza J. B.,
   Luis Huamanchumo, "A simple algorithm for output range analysis for deep neural networks",
   arXiv:2407.02700 (v1), https://arxiv.org/abs/2407.02700. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_02700.BoxDomain
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Cyclic Reflection and Folded-Gaussian Generating Distribution

This module formalizes the cyclic reflection boundary mechanism and isotropic Gaussian proposal
generating distribution on hypercube domains `BoxState l u` under standard Lean axioms:

1. **Cyclic reflection**: the one-dimensional cyclic reflection `reflect1D` and its coordinatewise
   extension `reflectBox` mapping `EuclideanSpace ℝ (Fin d)` into `BoxState l u`, together with
   measurability, range enclosure, and fixed-point behavior on `[l, u)`.
2. **Isotropic Gaussian proposal and generating distribution**: the Euclidean Gaussian proposal
   density `gaussianProposalDensity`, proposal measure `gaussianProposalMeasure`, density
   identification `gaussianProposalMeasure_eq_withDensity`, and reflected generating distribution
   `reflectedGaussianMeasure` satisfying the defining integral identity.
3. **Explicit folded-Gaussian density and uniform bounds**: the periodized-reflected density
   `foldedGaussianDensity1D` and product density `foldedGaussianDensity`, together with symmetry
   `foldedGaussianDensity_symm`, joint measurability, exact Radon–Nikodym identification
   `reflectedGaussianMeasure_eq_withDensity` against `volumeBox l u`, total mass one, and uniform
   positive lower and upper bounds on `BoxState l u`.

## Main declarations

* `Papers.«arxiv-2407.02700».rmod`, `Papers.«arxiv-2407.02700».reflect1D`,
  `Papers.«arxiv-2407.02700».reflectBox`, `Papers.«arxiv-2407.02700».measurable_reflect1D`,
  `Papers.«arxiv-2407.02700».mem_Icc_reflect1D`, `Papers.«arxiv-2407.02700».reflect1D_eq_self`,
  `Papers.«arxiv-2407.02700».measurable_reflectBox`.
* `Papers.«arxiv-2407.02700».gaussianProposalDensity`,
  `Papers.«arxiv-2407.02700».gaussianProposalDensity_eq_prod_gaussianPDFReal`,
  `Papers.«arxiv-2407.02700».gaussianProposalMeasure`,
  `Papers.«arxiv-2407.02700».gaussianProposalMeasure_eq_withDensity`,
  `Papers.«arxiv-2407.02700».reflectedGaussianMeasure`,
  `Papers.«arxiv-2407.02700».reflectedGaussianMeasure_apply`.
* `Papers.«arxiv-2407.02700».foldedGaussianDensity1D`,
  `Papers.«arxiv-2407.02700».foldedGaussianDensity`,
  `Papers.«arxiv-2407.02700».foldedGaussianDensity1D_symm`,
  `Papers.«arxiv-2407.02700».foldedGaussianDensity_symm`,
  `Papers.«arxiv-2407.02700».measurable_uncurry_foldedGaussianDensity`,
  `Papers.«arxiv-2407.02700».reflectedGaussianMeasure_eq_withDensity`,
  `Papers.«arxiv-2407.02700».lintegral_foldedGaussianDensity_eq_one`,
  `Papers.«arxiv-2407.02700».exists_pos_le_foldedGaussianDensity`,
  `Papers.«arxiv-2407.02700».exists_foldedGaussianDensity_le`.

## Source correspondence

* `arXiv:2407.02700v1` (`main__1_.tex`), Section `\label{SA}`:
  * Definition of Cyclic Reflection $\mathcal{R}$: `reflect1D`, `reflectBox`,
    `mem_Icc_reflect1D`, `reflect1D_eq_self`.
  * Definition `\label{Q}` (Generating Distribution $Q(x, B)$ and Gaussian density $\rho(x, y)$):
    `gaussianProposalDensity`, `gaussianProposalMeasure`, `reflectedGaussianMeasure`,
    `reflectedGaussianMeasure_apply`.
  * Proof of Theorem `\ref{mainresult}` (symmetry of the generating distribution $Q$):
    `foldedGaussianDensity1D`, `foldedGaussianDensity`, `foldedGaussianDensity_symm`,
    `reflectedGaussianMeasure_eq_withDensity`, together with uniform positive lower and upper
    density bounds `exists_pos_le_foldedGaussianDensity` and `exists_foldedGaussianDensity_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_02700

/-! ### 1. Cyclic Reflection on Bounded Intervals and Boxes -/

section CyclicReflection

/-- Real remainder modulo `p`, defined by `a - p * ⌊a / p⌋`. -/
noncomputable def rmod (a p : ℝ) : ℝ :=
  a - p * ⌊a / p⌋

/-- Definitional unfolding of `rmod`. -/
theorem rmod_def (a p : ℝ) : rmod a p = a - p * ⌊a / p⌋ :=
  rfl

/-- For `p > 0`, `rmod a p` is nonnegative. -/
theorem rmod_nonneg (a : ℝ) {p : ℝ} (hp : 0 < p) : 0 ≤ rmod a p := by
  rw [rmod_def, sub_nonneg]
  have hle : p * (⌊a / p⌋ : ℝ) ≤ p * (a / p) :=
    mul_le_mul_of_nonneg_left (Int.floor_le (a / p)) hp.le
  rwa [mul_div_cancel₀ _ hp.ne'] at hle

/-- For `p > 0`, `rmod a p` is strictly less than `p`. -/
theorem rmod_lt (a : ℝ) {p : ℝ} (hp : 0 < p) : rmod a p < p := by
  rw [rmod_def]
  have hlt : p * (a / p) < p * ((⌊a / p⌋ : ℝ) + 1) :=
    mul_lt_mul_of_pos_left (Int.lt_floor_add_one (a / p)) hp
  rw [mul_div_cancel₀ _ hp.ne'] at hlt
  linarith

/-- On `[0, p)`, `rmod a p` equals `a`. -/
theorem rmod_eq_self {a p : ℝ} (ha0 : 0 ≤ a) (hap : a < p) : rmod a p = a := by
  have hp : 0 < p := ha0.trans_lt hap
  have hfl : ⌊a / p⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg ha0 hp.le, (div_lt_one hp).mpr hap⟩
  simp [rmod_def, hfl]

/-- Measurability of `rmod (·) p` for any fixed modulus `p : ℝ`. -/
@[fun_prop]
theorem measurable_rmod (p : ℝ) : Measurable (fun a ↦ rmod a p) := by
  simp only [rmod_def]
  fun_prop

/-- One-dimensional cyclic reflection mapping `y : ℝ` into `[l, u]` across the half-period
`L = u - l`. -/
noncomputable def reflect1D (l u y : ℝ) : ℝ :=
  let L := u - l
  let r2 := rmod (y - l) (2 * L)
  let r1 := rmod (y - l) L
  if r2 ≤ L then l + r1 else u - r1

/-- Definitional unfolding of `reflect1D`. -/
theorem reflect1D_def (l u y : ℝ) :
    reflect1D l u y =
      let L := u - l
      let r2 := rmod (y - l) (2 * L)
      let r1 := rmod (y - l) L
      if r2 ≤ L then l + r1 else u - r1 :=
  rfl

/-- Measurability of the one-dimensional cyclic reflection `reflect1D l u`. -/
@[fun_prop]
theorem measurable_reflect1D (l u : ℝ) : Measurable (reflect1D l u) := by
  change Measurable fun y ↦
    if rmod (y - l) (2 * (u - l)) ≤ u - l then l + rmod (y - l) (u - l)
    else u - rmod (y - l) (u - l)
  refine Measurable.ite ?_ (by fun_prop) (by fun_prop)
  exact measurableSet_le (by fun_prop) measurable_const

/-- Whenever `l < u`, `reflect1D l u y` lies in the closed interval `[l, u]`. -/
theorem mem_Icc_reflect1D {l u : ℝ} (hlu : l < u) (y : ℝ) : reflect1D l u y ∈ Icc l u := by
  have hL : 0 < u - l := sub_pos.mpr hlu
  have hr0 : 0 ≤ rmod (y - l) (u - l) := rmod_nonneg (y - l) hL
  have hrL : rmod (y - l) (u - l) < u - l := rmod_lt (y - l) hL
  dsimp only [reflect1D]
  split_ifs
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- On the half-open interval `[l, u)`, `reflect1D l u` acts as the identity. -/
theorem reflect1D_eq_self {l u y : ℝ} (hy : y ∈ Ico l u) : reflect1D l u y = y := by
  have hL : 0 < u - l := sub_pos.mpr (hy.1.trans_lt hy.2)
  have h0 : 0 ≤ y - l := sub_nonneg.mpr hy.1
  have h1 : y - l < u - l := sub_lt_sub_right hy.2 l
  have h2 : y - l < 2 * (u - l) := by linarith
  have hr1 : rmod (y - l) (u - l) = y - l := rmod_eq_self h0 h1
  have hr2 : rmod (y - l) (2 * (u - l)) = y - l := rmod_eq_self h0 h2
  dsimp only [reflect1D]
  rw [hr1, hr2]
  split_ifs with h
  · ring
  · exact absurd h1.le h

private theorem reflect1D_of_mem_even_Ioo {l u y : ℝ} (hlu : l < u) (k : ℤ)
    (hy : y ∈ Ioo (l + k • (2 * (u - l))) (l + k • (2 * (u - l)) + (u - l))) :
    reflect1D l u y = y - k • (2 * (u - l)) := by
  set L : ℝ := u - l
  have hL : 0 < L := sub_pos.mpr hlu
  have h2L : 0 < 2 * L := by positivity
  set t : ℝ := y - (l + k • (2 * L))
  have ht0 : 0 < t := sub_pos.mpr hy.1
  have htL : t < L := by linarith [hy.2]
  have hyl : y - l = t + (k : ℝ) * (2 * L) := by simp [t, zsmul_eq_mul]; ring
  have hdiv2 : (y - l) / (2 * L) = t / (2 * L) + (k : ℝ) := by
    rw [hyl, add_div, mul_div_cancel_right₀ _ h2L.ne']
  have hfl2 : ⌊(y - l) / (2 * L)⌋ = k := by
    rw [hdiv2, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht0.le h2L.le, (div_lt_one h2L).mpr (by linarith)⟩,
      zero_add]
  have hr2 : rmod (y - l) (2 * L) = t := by
    rw [rmod_def, hfl2, hyl]
    ring
  have hdiv1 : (y - l) / L = t / L + ((2 * k : ℤ) : ℝ) := by
    rw [hyl]
    push_cast
    field_simp [hL.ne']
  have hfl1 : ⌊(y - l) / L⌋ = 2 * k := by
    rw [hdiv1, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg ht0.le hL.le, (div_lt_one hL).mpr htL⟩, zero_add]
  have hr1 : rmod (y - l) L = t := by
    rw [rmod_def, hfl1, hyl]
    push_cast
    ring
  dsimp only [reflect1D]
  rw [hr2, hr1]
  split_ifs with h
  · simp [t, zsmul_eq_mul]
    ring
  · exact absurd htL.le h

private theorem reflect1D_of_mem_odd_Ioo {l u y : ℝ} (hlu : l < u) (k : ℤ)
    (hy : y ∈ Ioo (l + k • (2 * (u - l)) + (u - l)) (l + (k + 1) • (2 * (u - l)))) :
    reflect1D l u y = 2 * u - y + k • (2 * (u - l)) := by
  set L : ℝ := u - l
  have hL : 0 < L := sub_pos.mpr hlu
  have h2L : 0 < 2 * L := by positivity
  set w : ℝ := y - (l + k • (2 * L) + L)
  have hw0 : 0 < w := sub_pos.mpr hy.1
  have hw_eq : w = y - (l + (k : ℝ) * (2 * L) + L) := by simp [w, zsmul_eq_mul]
  have hwL : w < L := by
    have h2' := hy.2
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one] at h2'
    linarith [hw_eq, h2']
  have hyl : y - l = (L + w) + (k : ℝ) * (2 * L) := by simp [w, zsmul_eq_mul]; ring
  have hdiv2 : (y - l) / (2 * L) = (L + w) / (2 * L) + (k : ℝ) := by
    rw [hyl, add_div, mul_div_cancel_right₀ _ h2L.ne']
  have hfl2 : ⌊(y - l) / (2 * L)⌋ = k := by
    rw [hdiv2, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg (by linarith) h2L.le,
        (div_lt_one h2L).mpr (by linarith)⟩, zero_add]
  have hr2 : rmod (y - l) (2 * L) = L + w := by
    rw [rmod_def, hfl2, hyl]
    ring
  have hdiv1 : (y - l) / L = w / L + ((2 * k + 1 : ℤ) : ℝ) := by
    rw [hyl]
    push_cast
    field_simp [hL.ne']
    ring
  have hfl1 : ⌊(y - l) / L⌋ = 2 * k + 1 := by
    rw [hdiv1, Int.floor_add_intCast,
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg hw0.le hL.le, (div_lt_one hL).mpr hwL⟩, zero_add]
  have hr1 : rmod (y - l) L = w := by
    rw [rmod_def, hfl1, hyl]
    push_cast
    ring
  dsimp only [reflect1D]
  rw [hr2, hr1]
  split_ifs
  · linarith
  simp only [w, L, zsmul_eq_mul]
  ring

/-- Multidimensional cyclic reflection `reflectBox hlu : EuclideanSpace ℝ (Fin d) → BoxState l u`,
acting coordinatewise via `reflect1D`. -/
noncomputable def reflectBox {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    (y : EuclideanSpace ℝ (Fin d)) : BoxState l u :=
  ⟨WithLp.toLp 2 (fun j ↦ reflect1D (l j) (u j) (y j)),
    fun j ↦ mem_Icc_reflect1D (hlu j) (y j)⟩

/-- Definitional unfolding of `reflectBox`. -/
theorem reflectBox_def {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    (y : EuclideanSpace ℝ (Fin d)) :
    reflectBox hlu y =
      ⟨WithLp.toLp 2 (fun j ↦ reflect1D (l j) (u j) (y j)),
        fun j ↦ mem_Icc_reflect1D (hlu j) (y j)⟩ :=
  rfl

/-- Coordinatewise evaluation of `reflectBox`. -/
@[simp, grind =]
theorem reflectBox_apply {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    (y : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (reflectBox hlu y).1 j = reflect1D (l j) (u j) (y j) :=
  rfl

/-- Measurability of `reflectBox hlu : EuclideanSpace ℝ (Fin d) → BoxState l u`. -/
@[fun_prop]
theorem measurable_reflectBox {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j) :
    Measurable (reflectBox hlu) := by
  refine Measurable.subtype_mk ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp ?_
  refine measurable_pi_iff.mpr fun j ↦ ?_
  exact (measurable_reflect1D (l j) (u j)).comp (PiLp.continuous_apply 2 _ j).measurable

end CyclicReflection

/-! ### 2. Isotropic Gaussian Proposal and Generating Distribution -/

section GeneratingDistribution

/-- Isotropic Gaussian proposal density
`\rho(x, y) = (2\pi\sigma)^{-d/2} \exp(-\|x - y\|^2 / (2\sigma))` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianProposalDensity (σ : ℝ≥0) {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σ) ^ d) * Real.exp (-‖x - y‖ ^ 2 / (2 * σ))

/-- Definitional unfolding of `gaussianProposalDensity`. -/
theorem gaussianProposalDensity_def (σ : ℝ≥0) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianProposalDensity σ x y =
      (1 / Real.sqrt (2 * Real.pi * σ) ^ d) * Real.exp (-‖x - y‖ ^ 2 / (2 * σ)) :=
  rfl

/-- Nonnegativity of `gaussianProposalDensity`. -/
theorem gaussianProposalDensity_nonneg (σ : ℝ≥0) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ gaussianProposalDensity σ x y := by
  rw [gaussianProposalDensity_def]
  positivity

/-- Symmetry of `gaussianProposalDensity` in `(x, y)`. -/
theorem gaussianProposalDensity_symm (σ : ℝ≥0) {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianProposalDensity σ x y = gaussianProposalDensity σ y x := by
  simp only [gaussianProposalDensity_def, norm_sub_rev]

/-- Factorization of the isotropic `d`-dimensional Gaussian density into the product of
coordinatewise one-dimensional `gaussianPDFReal` densities. -/
theorem gaussianProposalDensity_eq_prod_gaussianPDFReal (σ : ℝ≥0) {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    gaussianProposalDensity σ x y = ∏ j : Fin d, gaussianPDFReal (x j) σ (y j) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [gaussianProposalDensity_def]
    · simp [gaussianProposalDensity_def, hd.ne', gaussianPDFReal_zero_var]
  have hnorm : ‖x - y‖ ^ 2 = ∑ j : Fin d, (y j - x j) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sub_sq_comm]
  have hexp :
      Real.exp (-‖x - y‖ ^ 2 / (2 * (σ : ℝ))) =
        ∏ j : Fin d, Real.exp (-(y j - x j) ^ 2 / (2 * (σ : ℝ))) := by
    rw [← Real.exp_sum, hnorm]
    congr 1
    simp only [Finset.sum_neg_distrib, Finset.sum_div, neg_div]
  simp only [gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [gaussianProposalDensity_def, hexp, one_div, inv_pow]

/-- Measurability of `gaussianProposalDensity σ x`. -/
@[fun_prop]
theorem measurable_gaussianProposalDensity (σ : ℝ≥0) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (gaussianProposalDensity σ x) := by
  change Measurable fun y ↦
    (1 / Real.sqrt (2 * Real.pi * σ) ^ d) * Real.exp (-‖x - y‖ ^ 2 / (2 * σ))
  fun_prop

/-- Isotropic Gaussian proposal distribution on `EuclideanSpace ℝ (Fin d)` centered at `x` with
coordinate variance `σ`. -/
noncomputable def gaussianProposalMeasure {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun j ↦ gaussianReal (x j) σ).map (WithLp.toLp 2)

/-- Definitional unfolding of `gaussianProposalMeasure`. -/
theorem gaussianProposalMeasure_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ≥0) :
    gaussianProposalMeasure x σ = (Measure.pi fun j ↦ gaussianReal (x j) σ).map (WithLp.toLp 2) :=
  rfl

/-- `gaussianProposalMeasure x σ` is a probability measure for every center `x` and variance
parameter `σ`. -/
instance instIsProbabilityMeasureGaussianProposalMeasure {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (σ : ℝ≥0) :
    IsProbabilityMeasure (gaussianProposalMeasure x σ) := by
  rw [gaussianProposalMeasure_def]
  infer_instance

/-- At positive variance `σ ≠ 0`, `gaussianProposalMeasure x σ` has density
`gaussianProposalDensity σ x` with respect to Lebesgue measure `volume` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem gaussianProposalMeasure_eq_withDensity {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    {σ : ℝ≥0} (hσ : σ ≠ 0) :
    gaussianProposalMeasure x σ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianProposalDensity σ x y)) := by
  have hpi :
      Measure.pi (fun j : Fin d ↦ gaussianReal (x j) σ) =
        (volume : Measure (Fin d → ℝ)).withDensity
          (fun z ↦ ENNReal.ofReal (∏ j : Fin d, gaussianPDFReal (x j) σ (z j))) := by
    have hfac : ∀ j : Fin d,
        gaussianReal (x j) σ =
          (volume : Measure ℝ).withDensity (fun t ↦ ENNReal.ofReal (gaussianPDFReal (x j) σ t)) :=
      fun j ↦ by rw [gaussianReal_of_var_ne_zero (x j) hσ, gaussianPDF_def]
    have hsf : ∀ j : Fin d, SigmaFinite ((volume : Measure ℝ).withDensity
        (fun t ↦ ENNReal.ofReal (gaussianPDFReal (x j) σ t))) := fun j ↦ by
      rw [← hfac j]
      infer_instance
    conv_lhs =>
      arg 1
      ext j
      rw [hfac j]
    rw [TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ))
      fun j ↦ (measurable_gaussianPDFReal (x j) σ).ennreal_ofReal, ← volume_pi]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦ gaussianPDFReal_nonneg (x j) σ (z j)).symm
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have he_coe : (e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 := rfl
  rw [gaussianProposalMeasure_def, ← he_coe, hpi, MeasurableEquiv.map_withDensity,
    he_coe, (PiLp.volume_preserving_toLp (Fin d)).map_eq]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hy_coe : e.symm y = WithLp.ofLp y := rfl
  rw [hy_coe, gaussianProposalDensity_eq_prod_gaussianPDFReal]

/-- Generating distribution `Q(x, ·)` on `BoxState l u`, obtained by pushing forward the
isotropic Gaussian proposal `gaussianProposalMeasure x.1 σ` along `reflectBox hlu`. -/
noncomputable def reflectedGaussianMeasure {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    (σ : ℝ≥0) (x : BoxState l u) : Measure (BoxState l u) :=
  (gaussianProposalMeasure x.1 σ).map (reflectBox hlu)

/-- Definitional unfolding of `reflectedGaussianMeasure`. -/
theorem reflectedGaussianMeasure_def {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    (σ : ℝ≥0) (x : BoxState l u) :
    reflectedGaussianMeasure hlu σ x = (gaussianProposalMeasure x.1 σ).map (reflectBox hlu) :=
  rfl

/-- `reflectedGaussianMeasure hlu σ x` is a probability measure on `BoxState l u`. -/
instance instIsProbabilityMeasureReflectedGaussianMeasure {d : ℕ} {l u : Fin d → ℝ}
    (hlu : ∀ j, l j < u j) (σ : ℝ≥0) (x : BoxState l u) :
    IsProbabilityMeasure (reflectedGaussianMeasure hlu σ x) := by
  rw [reflectedGaussianMeasure_def]
  infer_instance

/-- Integral representation of the generating distribution `Q(x, B)` against the Euclidean
Gaussian proposal density `gaussianProposalDensity`. -/
theorem reflectedGaussianMeasure_apply {d : ℕ} {l u : Fin d → ℝ} (hlu : ∀ j, l j < u j)
    {σ : ℝ≥0} (hσ : σ ≠ 0) (x : BoxState l u) {B : Set (BoxState l u)} (hB : MeasurableSet B) :
    reflectedGaussianMeasure hlu σ x B =
      ∫⁻ y in {y | reflectBox hlu y ∈ B}, ENNReal.ofReal (gaussianProposalDensity σ x.1 y)
        ∂volume := by
  rw [reflectedGaussianMeasure_def, Measure.map_apply (measurable_reflectBox hlu) hB,
    gaussianProposalMeasure_eq_withDensity x.1 hσ, withDensity_apply']
  rfl

end GeneratingDistribution

/-! ### 3. Explicit Folded-Gaussian Density, Symmetry, and Uniform Bounds -/

section FoldedGaussianDensity

/-- One-dimensional folded-Gaussian density on `[l, u]` obtained by summing both direct
`2(u - l)`-period translates and reflected translates of `gaussianPDFReal x σ`. -/
noncomputable def foldedGaussianDensity1D (l u : ℝ) (σ : ℝ≥0) (x z : ℝ) : ℝ :=
  (∑' k : ℤ, gaussianPDFReal x σ (z + k • (2 * (u - l)))) +
    ∑' k : ℤ, gaussianPDFReal x σ ((2 * u - z) + k • (2 * (u - l)))

/-- Definitional unfolding of `foldedGaussianDensity1D`. -/
theorem foldedGaussianDensity1D_def (l u : ℝ) (σ : ℝ≥0) (x z : ℝ) :
    foldedGaussianDensity1D l u σ x z =
      (∑' k : ℤ, gaussianPDFReal x σ (z + k • (2 * (u - l)))) +
        ∑' k : ℤ, gaussianPDFReal x σ ((2 * u - z) + k • (2 * (u - l))) :=
  rfl

/-- Nonnegativity of `foldedGaussianDensity1D`. -/
theorem foldedGaussianDensity1D_nonneg (l u : ℝ) (σ : ℝ≥0) (x z : ℝ) :
    0 ≤ foldedGaussianDensity1D l u σ x z :=
  add_nonneg (tsum_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)
    (tsum_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _)

/-- Symmetry of the one-dimensional folded-Gaussian density: `q(x, z) = q(z, x)`. -/
theorem foldedGaussianDensity1D_symm (l u : ℝ) (σ : ℝ≥0) (x z : ℝ) :
    foldedGaussianDensity1D l u σ x z = foldedGaussianDensity1D l u σ z x := by
  rw [foldedGaussianDensity1D_def, foldedGaussianDensity1D_def]
  congr 1
  · rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, neg_zsmul, gaussianPDFReal]
    congr 2
    rw [show (z + -(k • (2 * (u - l))) - x) ^ 2 = (x + k • (2 * (u - l)) - z) ^ 2 by ring]
  · refine tsum_congr fun k ↦ ?_
    simp only [gaussianPDFReal]
    congr 2
    rw [show (2 * u - z + k • (2 * (u - l)) - x) ^ 2 =
      (2 * u - x + k • (2 * (u - l)) - z) ^ 2 by ring]

/-- Joint measurability of `foldedGaussianDensity1D l u σ` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_foldedGaussianDensity1D (l u : ℝ) (σ : ℝ≥0) :
    Measurable (fun p : ℝ × ℝ ↦ foldedGaussianDensity1D l u σ p.1 p.2) := by
  simp only [foldedGaussianDensity1D_def]
  refine Measurable.add (Measurable.tsum fun k ↦ ?_) (Measurable.tsum fun k ↦ ?_)
  · exact measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk (by fun_prop)))
  · exact measurable_uncurry_gaussianPDFReal.comp
      (measurable_fst.prodMk (measurable_const.prodMk (by fun_prop)))

/-- Explicit folded-Gaussian density `q(x, z)` on `BoxState l u` relative to `volumeBox l u`. -/
noncomputable def foldedGaussianDensity {d : ℕ} (l u : Fin d → ℝ) (σ : ℝ≥0)
    (x z : BoxState l u) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ j : Fin d, foldedGaussianDensity1D (l j) (u j) σ (x.1 j) (z.1 j))

/-- Definitional unfolding of `foldedGaussianDensity`. -/
theorem foldedGaussianDensity_def {d : ℕ} (l u : Fin d → ℝ) (σ : ℝ≥0) (x z : BoxState l u) :
    foldedGaussianDensity l u σ x z =
      ENNReal.ofReal (∏ j : Fin d, foldedGaussianDensity1D (l j) (u j) σ (x.1 j) (z.1 j)) :=
  rfl

/-- Symmetry of the folded-Gaussian density: `foldedGaussianDensity l u σ x z` equals
`foldedGaussianDensity l u σ z x`. -/
theorem foldedGaussianDensity_symm {d : ℕ} (l u : Fin d → ℝ) (σ : ℝ≥0) (x z : BoxState l u) :
    foldedGaussianDensity l u σ x z = foldedGaussianDensity l u σ z x := by
  rw [foldedGaussianDensity_def, foldedGaussianDensity_def]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ foldedGaussianDensity1D_symm (l j) (u j) σ _ _

/-- Finiteness of `foldedGaussianDensity`. -/
theorem foldedGaussianDensity_ne_top {d : ℕ} (l u : Fin d → ℝ) (σ : ℝ≥0) (x z : BoxState l u) :
    foldedGaussianDensity l u σ x z ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Joint measurability of `Function.uncurry (foldedGaussianDensity l u σ)` on
`BoxState l u × BoxState l u`. -/
theorem measurable_uncurry_foldedGaussianDensity {d : ℕ} (l u : Fin d → ℝ) (σ : ℝ≥0) :
    Measurable (Function.uncurry (foldedGaussianDensity l u σ)) := by
  have h1 : ∀ j : Fin d,
      Measurable (fun p : BoxState l u × BoxState l u ↦ p.1.1 j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
      (measurable_subtype_coe.comp measurable_fst)
  have h2 : ∀ j : Fin d,
      Measurable (fun p : BoxState l u × BoxState l u ↦ p.2.1 j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp
      (measurable_subtype_coe.comp measurable_snd)
  have h3 (j : Fin d) :=
    (measurable_uncurry_foldedGaussianDensity1D (l j) (u j) σ).comp ((h1 j).prodMk (h2 j))
  have h4 := (Finset.measurable_prod Finset.univ fun j _ ↦ h3 j).ennreal_ofReal
  have heq : Function.uncurry (foldedGaussianDensity l u σ) =
      fun a : BoxState l u × BoxState l u ↦
        ENNReal.ofReal (∏ j ∈ Finset.univ,
          ((fun p : ℝ × ℝ ↦ foldedGaussianDensity1D (l j) (u j) σ p.1 p.2) ∘
            fun a ↦ (a.1.1 j, a.2.1 j)) a) := by
    ext p
    rw [Function.uncurry_apply_pair, foldedGaussianDensity_def]
    rfl
  exact heq ▸ h4

/-- Measurability of `foldedGaussianDensity l u σ x` for a fixed base point `x`. -/
theorem measurable_foldedGaussianDensity {d : ℕ} (l u : Fin d → ℝ) (σ : ℝ≥0)
    (x : BoxState l u) : Measurable (foldedGaussianDensity l u σ x) := by
  have h := (measurable_uncurry_foldedGaussianDensity l u σ).comp (measurable_prodMk_left (x := x))
  have heq : Function.uncurry (foldedGaussianDensity l u σ) ∘ Prod.mk x =
      foldedGaussianDensity l u σ x := by
    ext z
    simp
  exact heq ▸ h

private noncomputable def intervalPiece (l u : ℝ) (n : ℤ) : Set ℝ :=
  Ioo (l + (n : ℝ) * (u - l)) (l + ((n : ℝ) + 1) * (u - l))

private theorem pairwise_disjoint_intervalPiece {l u : ℝ} (hlu : l < u) :
    Pairwise (fun m n ↦ Disjoint (intervalPiece l u m) (intervalPiece l u n)) := by
  have hL : 0 < u - l := sub_pos.mpr hlu
  intro m n hmn
  wlog hlt : m < n generalizing m n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  rw [Set.disjoint_left]
  intro y hym hyn
  have hmn1 : ((m : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
  have hle : l + ((m : ℝ) + 1) * (u - l) ≤ l + (n : ℝ) * (u - l) := by nlinarith
  linarith [hym.2, hyn.1]

private theorem iUnion_intervalPiece_union_range {l u : ℝ} (hlu : l < u) :
    (⋃ n : ℤ, intervalPiece l u n) ∪ Set.range (fun n : ℤ ↦ l + (n : ℝ) * (u - l)) = univ := by
  have hL : 0 < u - l := sub_pos.mpr hlu
  ext y
  simp only [mem_union, mem_iUnion, mem_range, mem_univ, iff_true]
  set n : ℤ := ⌊(y - l) / (u - l)⌋
  have hle : l + (n : ℝ) * (u - l) ≤ y := by
    have hmul := mul_le_mul_of_nonneg_left (Int.floor_le ((y - l) / (u - l))) hL.le
    rw [mul_div_cancel₀ _ hL.ne'] at hmul
    linarith
  have hlt : y < l + ((n : ℝ) + 1) * (u - l) := by
    have hmul := mul_lt_mul_of_pos_left (Int.lt_floor_add_one ((y - l) / (u - l))) hL
    rw [mul_div_cancel₀ _ hL.ne'] at hmul
    linarith
  rcases eq_or_lt_of_le hle with heq | hgt
  · exact Or.inr ⟨n, heq⟩
  · exact Or.inl ⟨n, hgt, hlt⟩

private theorem intervalPiece_even_eq {l u : ℝ} (k : ℤ) :
    intervalPiece l u (2 * k) =
      Ioo (l + k • (2 * (u - l))) (l + k • (2 * (u - l)) + (u - l)) := by
  simp only [intervalPiece, zsmul_eq_mul]
  push_cast
  congr 1 <;> ring

private theorem intervalPiece_odd_eq {l u : ℝ} (k : ℤ) :
    intervalPiece l u (2 * k + 1) =
      Ioo (l + k • (2 * (u - l)) + (u - l)) (l + (k + 1) • (2 * (u - l))) := by
  simp only [intervalPiece, zsmul_eq_mul]
  push_cast
  congr 1 <;> ring

private theorem summable_gaussianPDFReal_add_zsmul (μ : ℝ) (v : ℝ≥0) {T : ℝ} (hT : T ≠ 0)
    (z : ℝ) : Summable fun k : ℤ ↦ gaussianPDFReal μ v (z + k • T) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var, summable_zero]
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set c : ℝ := z - μ
  set a : ℝ := T ^ 2 / (4 * (v : ℝ))
  have ha_pos : 0 < a := by positivity
  set r : ℝ := Real.exp (-a)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos)
  set C : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp (c ^ 2 / (2 * (v : ℝ)))
  have hC_nn : 0 ≤ C := by positivity
  let e : ℤ ≃ ℕ :=
    { toFun := fun k ↦ if 0 ≤ k then 2 * k.toNat else 2 * (-k - 1).toNat + 1
      invFun := fun n ↦ if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 : ℕ) : ℤ) - 1
      left_inv := fun k ↦ by dsimp only; split_ifs <;> omega
      right_inv := fun n ↦ by dsimp only; split_ifs <;> omega }
  rw [← e.symm.summable_iff]
  have hsr_pos : 0 < √r := Real.sqrt_pos.mpr hr_pos
  have hsr_lt : √r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hr_lt)
  have hmaj : Summable fun n : ℕ ↦ (C * (√r)⁻¹) * (√r) ^ n :=
    (summable_geometric_of_lt_one hsr_pos.le hsr_lt).mul_left (C * (√r)⁻¹)
  refine Summable.of_nonneg_of_le (fun _ ↦ gaussianPDFReal_nonneg _ _ _) (fun n ↦ ?_) hmaj
  set k : ℤ := e.symm n
  have hnk : n / 2 ≤ k.natAbs := by
    dsimp only [k, e, Equiv.coe_fn_symm_mk]
    split_ifs <;> omega
  have hk_sq : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
    rcases eq_or_ne k.natAbs 0 with h0 | hne
    · simp [h0, sq_nonneg]
    · have h1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      calc (k.natAbs : ℝ)
        _ ≤ (k.natAbs : ℝ) * (k.natAbs : ℝ) := le_mul_of_one_le_right (by positivity) h1
        _ = (k : ℝ) ^ 2 := by
          rw [← sq]
          cases k with
          | ofNat m => simp
          | negSucc m => simp; ring
  have hsq_bound : ((k : ℝ) * T) ^ 2 / 2 - c ^ 2 ≤ ((k : ℝ) * T + c) ^ 2 := by
    nlinarith [sq_nonneg ((k : ℝ) * T + 2 * c)]
  have hexp_bound : gaussianPDFReal μ v (z + k • T) ≤ C * r ^ k.natAbs := by
    rw [gaussianPDFReal]
    have harg : -(z + k • T - μ) ^ 2 / (2 * (v : ℝ)) ≤
        c ^ 2 / (2 * (v : ℝ)) + (k.natAbs : ℝ) * (-a) := by
      have h1 : z + k • T - μ = (k : ℝ) * T + c := by simp [c, zsmul_eq_mul]; ring
      rw [h1]
      have h2 : -((k : ℝ) * T + c) ^ 2 ≤ -(((k : ℝ) * T) ^ 2 / 2 - c ^ 2) :=
        neg_le_neg hsq_bound
      have h3 : -a * (k : ℝ) ^ 2 ≤ -a * (k.natAbs : ℝ) :=
        mul_le_mul_of_nonpos_left hk_sq (neg_nonpos.mpr ha_pos.le)
      calc -((k : ℝ) * T + c) ^ 2 / (2 * (v : ℝ))
        _ ≤ -(((k : ℝ) * T) ^ 2 / 2 - c ^ 2) / (2 * (v : ℝ)) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = c ^ 2 / (2 * (v : ℝ)) + (-a * (k : ℝ) ^ 2) := by
            dsimp only [a]; ring
        _ ≤ c ^ 2 / (2 * (v : ℝ)) + (-a * (k.natAbs : ℝ)) := add_le_add le_rfl h3
        _ = c ^ 2 / (2 * (v : ℝ)) + (k.natAbs : ℝ) * (-a) := by ring
    calc (√(2 * Real.pi * v))⁻¹ * Real.exp (-(z + k • T - μ) ^ 2 / (2 * (v : ℝ)))
      _ ≤ (√(2 * Real.pi * v))⁻¹ *
            Real.exp (c ^ 2 / (2 * (v : ℝ)) + (k.natAbs : ℝ) * (-a)) := by gcongr
      _ = C * r ^ k.natAbs := by
          rw [Real.exp_add, Real.exp_nat_mul, ← mul_assoc]
  have hpow_anti : ∀ {x : ℝ} {m n : ℕ}, 0 ≤ x → x ≤ 1 → m ≤ n → x ^ n ≤ x ^ m := by
    intro x m n hx0 hx1 hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, pow_succ]
      exact (mul_le_of_le_one_right (pow_nonneg hx0 _) hx1).trans (ih (by omega))
  have hr_pow : r ^ k.natAbs ≤ (√r)⁻¹ * (√r) ^ n := by
    have h1 : r ^ k.natAbs ≤ r ^ (n / 2) := hpow_anti hr_pos.le hr_lt.le hnk
    have h2 : r ^ (n / 2) * √r = (√r) ^ (2 * (n / 2) + 1) := by
      rw [pow_succ, pow_mul, Real.sq_sqrt hr_pos.le]
    have h3 : (√r) ^ (2 * (n / 2) + 1) ≤ (√r) ^ n :=
      hpow_anti hsr_pos.le hsr_lt.le (by omega)
    have h4 : r ^ (n / 2) * √r ≤ (√r) ^ n := h2 ▸ h3
    calc r ^ k.natAbs
      _ ≤ r ^ (n / 2) := h1
      _ ≤ (√r) ^ n * (√r)⁻¹ := ((le_div_iff₀ hsr_pos).mpr h4).trans_eq (div_eq_mul_inv _ _)
      _ = (√r)⁻¹ * (√r) ^ n := mul_comm _ _
  calc gaussianPDFReal μ v (z + k • T)
    _ ≤ C * r ^ k.natAbs := hexp_bound
    _ ≤ C * ((√r)⁻¹ * (√r) ^ n) := mul_le_mul_of_nonneg_left hr_pow hC_nn
    _ = (C * (√r)⁻¹) * (√r) ^ n := by ring

private theorem map_reflect1D_gaussianReal_eq_withDensity {l u : ℝ} (hlu : l < u) (m : ℝ)
    {σ : ℝ≥0} (hσ : σ ≠ 0) :
    (gaussianReal m σ).map (reflect1D l u) =
      (volume.restrict (Icc l u)).withDensity
        (fun z ↦ ENNReal.ofReal (foldedGaussianDensity1D l u σ m z)) := by
  have hL : 0 < u - l := sub_pos.mpr hlu
  set T : ℝ := 2 * (u - l)
  let μ : Measure ℝ := gaussianReal m σ
  have hnull : NullSingletonClass μ := nullSingletonClass_gaussianReal hσ
  have hB : μ (Set.range fun n : ℤ ↦ l + (n : ℝ) * (u - l)) = 0 :=
    (Set.countable_range _).measure_zero μ
  have hcov : univ = (⋃ n : ℤ, intervalPiece l u n) ∪
      Set.range (fun n : ℤ ↦ l + (n : ℝ) * (u - l)) :=
    (iUnion_intervalPiece_union_range hlu).symm
  have hpart : ∀ s : Set ℝ, MeasurableSet s →
      μ s = ∑' n : ℤ, μ (s ∩ intervalPiece l u n) := by
    intro s hs
    have h1 : μ s = μ (s ∩ ⋃ n : ℤ, intervalPiece l u n) := by
      have hsub : s \ (s ∩ ⋃ n : ℤ, intervalPiece l u n) ⊆
          Set.range (fun n : ℤ ↦ l + (n : ℝ) * (u - l)) := by
        intro y hy
        have huniv : y ∈ (⋃ n : ℤ, intervalPiece l u n) ∪
            Set.range (fun n : ℤ ↦ l + (n : ℝ) * (u - l)) := hcov ▸ mem_univ y
        rcases huniv with hmem | hmem
        · exact absurd ⟨hy.1, hmem⟩ hy.2
        · exact hmem
      have hdiff0 : μ (s \ (s ∩ ⋃ n : ℤ, intervalPiece l u n)) = 0 :=
        measure_mono_null hsub hB
      have hss : s = (s ∩ ⋃ n : ℤ, intervalPiece l u n) ∪
          (s \ (s ∩ ⋃ n : ℤ, intervalPiece l u n)) := by
        ext y
        simp only [mem_union, mem_inter_iff, mem_sdiff]
        tauto
      have hmeas_int : MeasurableSet (s ∩ ⋃ n : ℤ, intervalPiece l u n) :=
        hs.inter (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)
      calc μ s = μ ((s ∩ ⋃ n : ℤ, intervalPiece l u n) ∪
            (s \ (s ∩ ⋃ n : ℤ, intervalPiece l u n))) := by rw [← hss]
        _ = μ (s ∩ ⋃ n : ℤ, intervalPiece l u n) +
            μ (s \ (s ∩ ⋃ n : ℤ, intervalPiece l u n)) :=
          measure_union disjoint_sdiff_self_right (hs.diff hmeas_int)
        _ = μ (s ∩ ⋃ n : ℤ, intervalPiece l u n) + 0 := by rw [hdiff0]
        _ = μ (s ∩ ⋃ n : ℤ, intervalPiece l u n) := add_zero _
    rw [h1, Set.inter_iUnion, measure_iUnion]
    · intro i j hij
      exact (pairwise_disjoint_intervalPiece hlu hij).mono inter_subset_right inter_subset_right
    · intro i
      exact hs.inter measurableSet_Ioo
  have h_even : ∀ (k : ℤ) {A : Set ℝ}, MeasurableSet A →
      μ (reflect1D l u ⁻¹' A ∩ intervalPiece l u (2 * k)) =
        ∫⁻ z in A, ENNReal.ofReal (gaussianPDFReal m σ (z + k • T))
          ∂(volume.restrict (Ioo l u)) := by
    intro k A hA
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (-(k • T))
    have he_map : (volume : Measure ℝ).map e = volume := by
      simpa [e] using MeasureTheory.map_add_right_eq_self (volume : Measure ℝ) (-(k • T))
    have he_pre : e ⁻¹' Ioo l u = intervalPiece l u (2 * k) := by
      rw [intervalPiece_even_eq]
      ext y
      simp only [e, mem_preimage, MeasurableEquiv.coe_addRight, mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hcongr : (μ.restrict (intervalPiece l u (2 * k))).map (reflect1D l u) =
        (μ.restrict (intervalPiece l u (2 * k))).map e := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [intervalPiece_even_eq] at hy
      rw [reflect1D_of_mem_even_Ioo hlu k hy]
      simp [e, sub_eq_add_neg, T]
    have hrhs : (μ.restrict (intervalPiece l u (2 * k))).map e =
        (volume.restrict (Ioo l u)).withDensity
          (fun z ↦ ENNReal.ofReal (gaussianPDFReal m σ (z + k • T))) := by
      have hμ_eq : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal m σ y)) := by
        rw [show μ = gaussianReal m σ from rfl, gaussianReal_of_var_ne_zero m hσ, gaussianPDF_def]
      rw [hμ_eq, ← he_pre, restrict_withDensity (e.measurable measurableSet_Ioo),
        MeasurableEquiv.map_withDensity, ← Measure.restrict_map e.measurable measurableSet_Ioo,
        he_map]
      congr 1
      ext z
      simp [e, MeasurableEquiv.symm_addRight]
    calc μ (reflect1D l u ⁻¹' A ∩ intervalPiece l u (2 * k))
        = (μ.restrict (intervalPiece l u (2 * k))) (reflect1D l u ⁻¹' A) := by
          rw [Measure.restrict_apply (measurable_reflect1D l u hA)]
      _ = ((μ.restrict (intervalPiece l u (2 * k))).map (reflect1D l u)) A := by
          rw [Measure.map_apply (measurable_reflect1D l u) hA]
      _ = ((volume.restrict (Ioo l u)).withDensity
            (fun z ↦ ENNReal.ofReal (gaussianPDFReal m σ (z + k • T)))) A := by
          rw [hcongr, hrhs]
      _ = ∫⁻ z in A, ENNReal.ofReal (gaussianPDFReal m σ (z + k • T))
            ∂(volume.restrict (Ioo l u)) := by
          rw [withDensity_apply _ hA]
  have h_odd : ∀ (k : ℤ) {A : Set ℝ}, MeasurableSet A →
      μ (reflect1D l u ⁻¹' A ∩ intervalPiece l u (2 * k + 1)) =
        ∫⁻ z in A, ENNReal.ofReal (gaussianPDFReal m σ ((2 * u - z) + k • T))
          ∂(volume.restrict (Ioo l u)) := by
    intro k A hA
    let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addRight (2 * u + k • T))
    have he_map : (volume : Measure ℝ).map e = volume := by
      have hneg : (volume : Measure ℝ).map (MeasurableEquiv.neg ℝ) = volume :=
        Measure.map_neg_eq_self volume
      rw [show (e : ℝ → ℝ) = (MeasurableEquiv.addRight (2 * u + k • T)) ∘
        (MeasurableEquiv.neg ℝ) from rfl, ← Measure.map_map (by fun_prop) (by fun_prop), hneg]
      exact MeasureTheory.map_add_right_eq_self volume (2 * u + k • T)
    have he_pre : e ⁻¹' Ioo l u = intervalPiece l u (2 * k + 1) := by
      rw [intervalPiece_odd_eq]
      ext y
      simp only [e, mem_preimage, MeasurableEquiv.coe_trans, Function.comp_apply,
        MeasurableEquiv.coe_addRight, MeasurableEquiv.neg_apply, mem_Ioo, T, zsmul_eq_mul,
        Int.cast_add, Int.cast_one]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hcongr : (μ.restrict (intervalPiece l u (2 * k + 1))).map (reflect1D l u) =
        (μ.restrict (intervalPiece l u (2 * k + 1))).map e := by
      refine Measure.map_congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      rw [intervalPiece_odd_eq] at hy
      rw [reflect1D_of_mem_odd_Ioo hlu k hy]
      simp only [e, MeasurableEquiv.coe_trans, Function.comp_apply, MeasurableEquiv.coe_addRight,
        MeasurableEquiv.neg_apply, T]
      ring
    have hrhs : (μ.restrict (intervalPiece l u (2 * k + 1))).map e =
        (volume.restrict (Ioo l u)).withDensity
          (fun z ↦ ENNReal.ofReal (gaussianPDFReal m σ ((2 * u - z) + k • T))) := by
      have hμ_eq : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (gaussianPDFReal m σ y)) := by
        rw [show μ = gaussianReal m σ from rfl, gaussianReal_of_var_ne_zero m hσ, gaussianPDF_def]
      rw [hμ_eq, ← he_pre, restrict_withDensity (e.measurable measurableSet_Ioo),
        MeasurableEquiv.map_withDensity, ← Measure.restrict_map e.measurable measurableSet_Ioo,
        he_map]
      congr 1
      ext z
      have hz : e.symm z = 2 * u - z + k • T := by
        rw [e.symm_apply_eq]
        simp only [e, MeasurableEquiv.coe_trans, Function.comp_apply,
          MeasurableEquiv.coe_addRight, MeasurableEquiv.neg_apply]
        ring
      rw [hz]
    calc μ (reflect1D l u ⁻¹' A ∩ intervalPiece l u (2 * k + 1))
        = (μ.restrict (intervalPiece l u (2 * k + 1))) (reflect1D l u ⁻¹' A) := by
          rw [Measure.restrict_apply (measurable_reflect1D l u hA)]
      _ = ((μ.restrict (intervalPiece l u (2 * k + 1))).map (reflect1D l u)) A := by
          rw [Measure.map_apply (measurable_reflect1D l u) hA]
      _ = ((volume.restrict (Ioo l u)).withDensity
            (fun z ↦ ENNReal.ofReal (gaussianPDFReal m σ ((2 * u - z) + k • T)))) A := by
          rw [hcongr, hrhs]
      _ = ∫⁻ z in A, ENNReal.ofReal (gaussianPDFReal m σ ((2 * u - z) + k • T))
            ∂(volume.restrict (Ioo l u)) := by
          rw [withDensity_apply _ hA]
  let splitEquiv : ℤ ⊕ ℤ ≃ ℤ :=
    { toFun := Sum.elim (fun k ↦ 2 * k) (fun k ↦ 2 * k + 1)
      invFun := fun n ↦ if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
      left_inv := by
        rintro (k | k)
        · simp
        · have hmod : (2 * k + 1) % 2 = 1 := by omega
          simp [hmod]
      right_inv := by
        intro n
        by_cases h : n % 2 = 0
        · simp [h]; omega
        · simp [h]; omega }
  ext A hA
  rw [Measure.map_apply (measurable_reflect1D l u) hA,
    hpart (reflect1D l u ⁻¹' A) (measurable_reflect1D l u hA),
    ← splitEquiv.tsum_eq, CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  simp only [splitEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  have hev_sum :
      (∑' k : ℤ, μ (reflect1D l u ⁻¹' A ∩ intervalPiece l u (2 * k))) =
        ∫⁻ z in A, ∑' k : ℤ, ENNReal.ofReal (gaussianPDFReal m σ (z + k • T))
          ∂(volume.restrict (Ioo l u)) := by
    simp_rw [h_even _ hA]
    rw [← lintegral_tsum fun k ↦ (by fun_prop :
      Measurable fun z ↦ ENNReal.ofReal (gaussianPDFReal m σ (z + k • T))).aemeasurable]
  have hodd_sum :
      (∑' k : ℤ, μ (reflect1D l u ⁻¹' A ∩ intervalPiece l u (2 * k + 1))) =
        ∫⁻ z in A, ∑' k : ℤ, ENNReal.ofReal (gaussianPDFReal m σ ((2 * u - z) + k • T))
          ∂(volume.restrict (Ioo l u)) := by
    simp_rw [h_odd _ hA]
    rw [← lintegral_tsum fun k ↦ (by fun_prop :
      Measurable fun z ↦ ENNReal.ofReal (gaussianPDFReal m σ ((2 * u - z) + k • T))).aemeasurable]
  rw [hev_sum, hodd_sum, ← lintegral_add_left (Measurable.tsum fun k ↦ by fun_prop)]
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := l) (b := u)), withDensity_apply _ hA]
  refine setLIntegral_congr_fun hA fun z _ ↦ ?_
  have hTne : T ≠ 0 := by positivity
  have hs1 : Summable fun k : ℤ ↦ gaussianPDFReal m σ (z + k • T) :=
    summable_gaussianPDFReal_add_zsmul m σ hTne z
  have hs2 : Summable fun k : ℤ ↦ gaussianPDFReal m σ ((2 * u - z) + k • T) :=
    summable_gaussianPDFReal_add_zsmul m σ hTne (2 * u - z)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ gaussianPDFReal_nonneg _ _ _) hs1,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ gaussianPDFReal_nonneg _ _ _) hs2,
    ← ENNReal.ofReal_add (tsum_nonneg fun k ↦ gaussianPDFReal_nonneg _ _ _)
      (tsum_nonneg fun k ↦ gaussianPDFReal_nonneg _ _ _),
    foldedGaussianDensity1D_def]

/-- Exact Radon–Nikodym density identification: at positive variance `σ ≠ 0`, the generating
distribution `reflectedGaussianMeasure hlu σ x` equals `(volumeBox l u).withDensity
(foldedGaussianDensity l u σ x)`. -/
theorem reflectedGaussianMeasure_eq_withDensity {d : ℕ} {l u : Fin d → ℝ}
    (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) (x : BoxState l u) :
    reflectedGaussianMeasure hlu σ x =
      (volumeBox l u).withDensity (foldedGaussianDensity l u σ x) := by
  have hsub_emb : MeasurableEmbedding (Subtype.val : BoxState l u → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEmbedding.subtype_coe (measurableSet_boxSet l u)
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  refine hsub_emb.map_injective (e.measurableEmbedding.map_injective ?_)
  have hmap_lhs :
      ((reflectedGaussianMeasure hlu σ x).map Subtype.val).map e =
        Measure.pi fun j : Fin d ↦ (gaussianReal (x.1 j) σ).map (reflect1D (l j) (u j)) := by
    have hcomp :
        ((⇑e ∘ Subtype.val) ∘ reflectBox hlu) ∘ WithLp.toLp 2 =
          fun (y : Fin d → ℝ) j ↦ reflect1D (l j) (u j) (y j) := by
      ext y j
      rfl
    rw [reflectedGaussianMeasure_def, gaussianProposalMeasure_def,
      Measure.map_map e.measurable hsub_emb.measurable,
      Measure.map_map (e.measurable.comp hsub_emb.measurable) (measurable_reflectBox hlu),
      Measure.map_map ((e.measurable.comp hsub_emb.measurable).comp (measurable_reflectBox hlu))
        (PiLp.continuous_toLp 2 _).measurable, hcomp,
      Measure.pi_map_pi fun j ↦ (measurable_reflect1D (l j) (u j)).aemeasurable]
  have hmap_pi :
      (Measure.pi fun j : Fin d ↦ (gaussianReal (x.1 j) σ).map (reflect1D (l j) (u j))) =
        ((volume : Measure (Fin d → ℝ)).restrict (Icc l u)).withDensity
          (fun z ↦ ENNReal.ofReal (∏ j : Fin d, foldedGaussianDensity1D (l j) (u j) σ
            (x.1 j) (z j))) := by
    have h1d : ∀ j : Fin d,
        (gaussianReal (x.1 j) σ).map (reflect1D (l j) (u j)) =
          ((volume : Measure ℝ).restrict (Icc (l j) (u j))).withDensity
            (fun t ↦ ENNReal.ofReal (foldedGaussianDensity1D (l j) (u j) σ (x.1 j) t)) :=
      fun j ↦ map_reflect1D_gaussianReal_eq_withDensity (hlu j) (x.1 j) hσ
    have hsf : ∀ j : Fin d,
        SigmaFinite (((volume : Measure ℝ).restrict (Icc (l j) (u j))).withDensity
          (fun t ↦ ENNReal.ofReal (foldedGaussianDensity1D (l j) (u j) σ (x.1 j) t))) :=
      fun j ↦ by rw [← h1d j]; infer_instance
    have hf_meas : ∀ j : Fin d, Measurable
        (fun t ↦ ENNReal.ofReal (foldedGaussianDensity1D (l j) (u j) σ (x.1 j) t)) :=
      fun j ↦ ((measurable_uncurry_foldedGaussianDensity1D (l j) (u j) σ).comp
        (measurable_const.prodMk measurable_id)).ennreal_ofReal
    simp_rw [h1d]
    rw [TauCeti.pi_withDensity (fun j ↦ (volume : Measure ℝ).restrict (Icc (l j) (u j))) hf_meas,
      ← Measure.restrict_pi_pi, Set.pi_univ_Icc, ← volume_pi]
    refine withDensity_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    exact (ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      foldedGaussianDensity1D_nonneg (l j) (u j) σ (x.1 j) (z j)).symm
  let gtilde : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal (∏ j : Fin d, foldedGaussianDensity1D (l j) (u j) σ (x.1 j) (y j))
  have hgtilde_comp : foldedGaussianDensity l u σ x = gtilde ∘ Subtype.val := rfl
  have hmap_rhs :
      (((volumeBox l u).withDensity (foldedGaussianDensity l u σ x)).map Subtype.val).map e =
        ((volume : Measure (Fin d → ℝ)).restrict (Icc l u)).withDensity
          (fun z ↦ ENNReal.ofReal (∏ j : Fin d, foldedGaussianDensity1D (l j) (u j) σ
            (x.1 j) (z j))) := by
    have hvol_map : ((volumeBox l u).map Subtype.val).map e =
        (volume : Measure (Fin d → ℝ)).restrict (Icc l u) := by
      have he_pre : e ⁻¹' Icc l u = boxSet l u := (boxSet_eq_preimage_Icc l u).symm
      rw [volumeBox_def, hsub_emb.map_comap, Subtype.range_val, ← he_pre,
        ← Measure.restrict_map e.measurable measurableSet_Icc,
        show (e : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) = WithLp.ofLp from rfl,
        (PiLp.volume_preserving_ofLp (Fin d)).map_eq]
    rw [hgtilde_comp, hsub_emb.map_withDensity_comp gtilde, MeasurableEquiv.map_withDensity,
      hvol_map]
    rfl
  rw [hmap_lhs, hmap_pi, hmap_rhs]

/-- For every `x : BoxState l u`, the folded-Gaussian density integrates to `1` against
`volumeBox l u` when `l < u` coordinatewise and `σ ≠ 0`. -/
theorem lintegral_foldedGaussianDensity_eq_one {d : ℕ} {l u : Fin d → ℝ}
    (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) (x : BoxState l u) :
    ∫⁻ z, foldedGaussianDensity l u σ x z ∂(volumeBox l u) = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← reflectedGaussianMeasure_eq_withDensity hlu hσ x, measure_univ]

/-- Uniform positive lower bound on the folded-Gaussian density `foldedGaussianDensity l u σ x z`
for all `x, z : BoxState l u`, whenever `l < u` coordinatewise and `σ ≠ 0`. -/
theorem exists_pos_le_foldedGaussianDensity {d : ℕ} {l u : Fin d → ℝ}
    (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ x z : BoxState l u, ENNReal.ofReal c₀ ≤ foldedGaussianDensity l u σ x z := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  let c₁ : Fin d → ℝ :=
    fun j ↦ (√(2 * Real.pi * σ))⁻¹ * Real.exp (-(u j - l j) ^ 2 / (2 * (σ : ℝ)))
  have hc₁_pos : ∀ j : Fin d, 0 < c₁ j := fun j ↦ by
    dsimp only [c₁]
    positivity
  refine ⟨∏ j : Fin d, c₁ j, Finset.prod_pos fun j _ ↦ hc₁_pos j, fun x z ↦ ?_⟩
  rw [foldedGaussianDensity_def]
  refine ENNReal.ofReal_le_ofReal ?_
  refine Finset.prod_le_prod₀ (fun j _ ↦ (hc₁_pos j).le) fun j _ ↦ ?_
  have hTne : 2 * (u j - l j) ≠ 0 := by linarith [hlu j]
  have hs1 : Summable fun k : ℤ ↦ gaussianPDFReal (x.1 j) σ (z.1 j + k • (2 * (u j - l j))) :=
    summable_gaussianPDFReal_add_zsmul (x.1 j) σ hTne (z.1 j)
  have hk0 : gaussianPDFReal (x.1 j) σ (z.1 j) ≤
      ∑' k : ℤ, gaussianPDFReal (x.1 j) σ (z.1 j + k • (2 * (u j - l j))) := by
    have h0 := hs1.le_tsum 0 fun k _ ↦ gaussianPDFReal_nonneg _ _ _
    simpa only [zero_zsmul, add_zero] using h0
  have hnonneg2 :
      0 ≤ ∑' k : ℤ, gaussianPDFReal (x.1 j) σ ((2 * u j - z.1 j) + k • (2 * (u j - l j))) :=
    tsum_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _
  have hzx_sq : (z.1 j - x.1 j) ^ 2 ≤ (u j - l j) ^ 2 := by
    have hxj := x.2 j
    have hzj := z.2 j
    have habs : |z.1 j - x.1 j| ≤ u j - l j :=
      abs_le.mpr ⟨by linarith [hxj.2, hzj.1], by linarith [hxj.1, hzj.2]⟩
    rw [← sq_abs (z.1 j - x.1 j)]
    exact sq_le_sq' (by linarith [abs_nonneg (z.1 j - x.1 j)]) habs
  have hc₁_le : c₁ j ≤ gaussianPDFReal (x.1 j) σ (z.1 j) := by
    dsimp only [c₁]
    rw [gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact div_le_div_of_nonneg_right (neg_le_neg hzx_sq) (by positivity)
  rw [foldedGaussianDensity1D_def]
  linarith

private theorem sq_zsmul_le_sq_add_two_zsmul {a L : ℝ} (hL : 0 ≤ L) (ha : a ∈ Icc (-L) L)
    (k : ℤ) : (k • L) ^ 2 ≤ (a + k • (2 * L)) ^ 2 := by
  simp only [zsmul_eq_mul]
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    have hle : a + (k : ℝ) * (2 * L) ≤ (k : ℝ) * L := by nlinarith [ha.2]
    have hneg_nonneg : 0 ≤ -((k : ℝ) * L) := by nlinarith
    have hneg_le : -((k : ℝ) * L) ≤ -(a + (k : ℝ) * (2 * L)) := by linarith
    calc ((k : ℝ) * L) ^ 2 = (-((k : ℝ) * L)) ^ 2 := by ring
      _ ≤ (-(a + (k : ℝ) * (2 * L))) ^ 2 := sq_le_sq' (by linarith) hneg_le
      _ = (a + (k : ℝ) * (2 * L)) ^ 2 := by ring
  · simp [sq_nonneg a]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hge : (k : ℝ) * L ≤ a + (k : ℝ) * (2 * L) := by nlinarith [ha.1]
    have hkL_nonneg : 0 ≤ (k : ℝ) * L := by nlinarith
    exact sq_le_sq' (by linarith) hge

private theorem tsum_gaussianPDFReal_shift_le {L a : ℝ} (hL : 0 < L) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (ha : a ∈ Icc (-L) L) :
    ∑' k : ℤ, gaussianPDFReal 0 σ (a + k • (2 * L)) ≤
      ∑' m : ℤ, gaussianPDFReal 0 σ (m • L) := by
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  have hs1 : Summable fun k : ℤ ↦ gaussianPDFReal 0 σ (a + k • (2 * L)) :=
    summable_gaussianPDFReal_add_zsmul 0 σ (by positivity) a
  have hs2 : Summable fun m : ℤ ↦ gaussianPDFReal 0 σ (m • L) := by
    simpa only [zero_add] using
      summable_gaussianPDFReal_add_zsmul 0 σ hL.ne' 0
  refine hs1.tsum_le_tsum (fun k ↦ ?_) hs2
  simp only [gaussianPDFReal, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  exact div_le_div_of_nonneg_right (neg_le_neg (sq_zsmul_le_sq_add_two_zsmul hL.le ha k))
    (by positivity)

/-- Uniform positive upper bound on the folded-Gaussian density `foldedGaussianDensity l u σ x z`
for all `x, z : BoxState l u`, whenever `l < u` coordinatewise and `σ ≠ 0`. -/
theorem exists_foldedGaussianDensity_le {d : ℕ} {l u : Fin d → ℝ}
    (hlu : ∀ j, l j < u j) {σ : ℝ≥0} (hσ : σ ≠ 0) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ x z : BoxState l u, foldedGaussianDensity l u σ x z ≤ ENNReal.ofReal C₀ := by
  let S : Fin d → ℝ := fun j ↦ ∑' m : ℤ, gaussianPDFReal 0 σ (m • (u j - l j))
  have hS_pos : ∀ j : Fin d, 0 < S j := fun j ↦ by
    have hL : 0 < u j - l j := sub_pos.mpr (hlu j)
    have hs : Summable fun m : ℤ ↦ gaussianPDFReal 0 σ (0 + m • (u j - l j)) :=
      summable_gaussianPDFReal_add_zsmul 0 σ hL.ne' 0
    have hs' : Summable fun m : ℤ ↦ gaussianPDFReal 0 σ (m • (u j - l j)) := by
      simpa only [zero_add] using hs
    have h0 : gaussianPDFReal 0 σ 0 ≤ S j := by
      have := hs'.le_tsum 0 fun _ _ ↦ gaussianPDFReal_nonneg _ _ _
      simpa only [zero_zsmul] using this
    exact (gaussianPDFReal_pos 0 σ 0 hσ).trans_le h0
  let C₁ : Fin d → ℝ := fun j ↦ 2 * S j
  have hC₁_pos : ∀ j : Fin d, 0 < C₁ j := fun j ↦ mul_pos two_pos (hS_pos j)
  refine ⟨∏ j : Fin d, C₁ j, Finset.prod_pos fun j _ ↦ hC₁_pos j, fun x z ↦ ?_⟩
  rw [foldedGaussianDensity_def]
  refine ENNReal.ofReal_le_ofReal ?_
  refine Finset.prod_le_prod₀ (fun j _ ↦ foldedGaussianDensity1D_nonneg (l j) (u j) σ _ _)
    fun j _ ↦ ?_
  set L : ℝ := u j - l j
  have hL : 0 < L := sub_pos.mpr (hlu j)
  have hxj := x.2 j
  have hzj := z.2 j
  have h1 :
      ∑' k : ℤ, gaussianPDFReal (x.1 j) σ (z.1 j + k • (2 * L)) ≤ S j := by
    have heq :
        (fun k : ℤ ↦ gaussianPDFReal (x.1 j) σ (z.1 j + k • (2 * L))) =
          fun k : ℤ ↦ gaussianPDFReal 0 σ ((z.1 j - x.1 j) + k • (2 * L)) := by
      ext k
      simp only [gaussianPDFReal, sub_zero]
      congr 3
      ring
    rw [heq]
    exact tsum_gaussianPDFReal_shift_le hL hσ
      ⟨by linarith [hxj.2, hzj.1], by linarith [hxj.1, hzj.2]⟩
  have h2 :
      ∑' k : ℤ, gaussianPDFReal (x.1 j) σ ((2 * u j - z.1 j) + k • (2 * L)) ≤ S j := by
    by_cases hle : (2 * u j - z.1 j - x.1 j) ≤ L
    · have heq :
          (fun k : ℤ ↦ gaussianPDFReal (x.1 j) σ ((2 * u j - z.1 j) + k • (2 * L))) =
            fun k : ℤ ↦ gaussianPDFReal 0 σ ((2 * u j - z.1 j - x.1 j) + k • (2 * L)) := by
        ext k
        simp only [gaussianPDFReal, sub_zero]
        congr 3
        ring
      rw [heq]
      exact tsum_gaussianPDFReal_shift_le hL hσ
        ⟨by linarith [hxj.2, hzj.2], hle⟩
    · have hgt : L < 2 * u j - z.1 j - x.1 j := not_le.mp hle
      rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
      simp only [Equiv.subRight_apply]
      have heq :
          (fun k : ℤ ↦
              gaussianPDFReal (x.1 j) σ ((2 * u j - z.1 j) + (k - 1) • (2 * L))) =
            fun k : ℤ ↦
              gaussianPDFReal 0 σ ((2 * u j - z.1 j - x.1 j - 2 * L) + k • (2 * L)) := by
        ext k
        simp only [gaussianPDFReal, sub_zero, zsmul_eq_mul, Int.cast_sub, Int.cast_one]
        congr 3
        ring
      rw [heq]
      exact tsum_gaussianPDFReal_shift_le hL hσ
        ⟨by linarith, by linarith [hxj.1, hzj.1]⟩
  rw [foldedGaussianDensity1D_def]
  change (∑' k : ℤ, gaussianPDFReal (x.1 j) σ (z.1 j + k • (2 * L))) +
      ∑' k : ℤ, gaussianPDFReal (x.1 j) σ ((2 * u j - z.1 j) + k • (2 * L)) ≤ 2 * S j
  linarith

end FoldedGaussianDensity

end Papers.arxiv_2407_02700

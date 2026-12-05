module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Clemens Kirisits, Noemi Naujoks, and Otmar
Scherzer, "Diffraction Tomography for a Generalized Incident Field", arXiv:2403.16835 (v1),
https://arxiv.org/abs/2403.16835. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2403_16835/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2403_16835.FrequencyGeometry
public import Papers.arxiv_2403_16835.RotatedScattering

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Discretization Grids, Simulated Data, Discrete Backpropagation, and Counterexamples

Formalizes the numerical discretization framework, simulated measurements, discrete truncated
singular value decomposition, discrete backpropagation reconstruction, peak signal-to-noise ratio,
and discrete trigonometric recovery in Kirisits, Naujoks, and Scherzer, *Diffraction Tomography for
a Generalized Incident Field* (`arXiv:2403.16835v1`), together with explicit counterexamples for the
two sign/conjugation errata in the source text:

* Centered integer grid `indexGrid`, spatial object grid `objectGrid`, angular quadrature grid
  `angleGrid`, horizontal frequency grid `freqGrid`, frequency-angle grid `freqAngleGrid`, and
  planar `k`-space sampling set `kSpaceGrid`.
* Quadrature forward operator `discreteMeasFromFourier`, two-dimensional nonuniform discrete Fourier
  transform `ndft2D`, and synthetic measurement formula `simulatedMeasurement`, together with the
  exact `2π` normalization factor relating `simulatedMeasurement` to `discreteMeasFromFourier`
  composed with `ndft2D`.
* Consistent quadrature Fourier coefficients `discreteBeamCoeff` and `discreteMeasCoeff`, literal
  displayed formulas `rawDiscreteBeamCoeff`, `rawDiscreteMeasCoeff`, and `rawDiscreteTsvd`, discrete
  TSVD `discreteTsvd`, and discrete backpropagation `discreteBackprop`.
* Discrete Fourier orthogonality `sum_angleGrid_fourierModeFun_mul_conj`, discrete periodic shift
  invariance `sum_angleGrid_periodic_sub_grid`, discrete convolution diagonalization, and exact
  noiseless trigonometric polynomial recovery `discreteTsvd_exact_recovery` whenever `2 * N < D`.
* Peak signal-to-noise ratio `psnr` on `objectGrid` with positivity and monotonicity under reduced
  mean squared error.
* Compiling counterexamples `exists_rotatedIncident_ne_generalizedIncident_rotatedBeamProfile` and
  `rawDiscreteTsvd_counterexample` witnessing the rotation transpose sign in the rotated incident
  field display and the swapped complex conjugation in the discrete Fourier coefficient displays.

## Main declarations

* `Papers.arxiv_2403_16835.indexGrid`, `Papers.arxiv_2403_16835.objectGrid`,
  `Papers.arxiv_2403_16835.angleGrid`, `Papers.arxiv_2403_16835.freqGrid`,
  `Papers.arxiv_2403_16835.freqAngleGrid`, `Papers.arxiv_2403_16835.kSpaceGrid`
* `Papers.arxiv_2403_16835.discreteMeasFromFourier`, `Papers.arxiv_2403_16835.ndft2D`,
  `Papers.arxiv_2403_16835.ndft2D_eq_sum_objectGrid`,
  `Papers.arxiv_2403_16835.simulatedMeasurement`,
  `Papers.arxiv_2403_16835.simulatedMeasurement_eq_two_pi_mul_discreteMeasFromFourier_ndft2D`
* `Papers.arxiv_2403_16835.discreteBeamCoeff`, `Papers.arxiv_2403_16835.discreteMeasCoeff`,
  `Papers.arxiv_2403_16835.rawDiscreteBeamCoeff`,
  `Papers.arxiv_2403_16835.rawDiscreteMeasCoeff`, `Papers.arxiv_2403_16835.discreteTsvd`,
  `Papers.arxiv_2403_16835.rawDiscreteTsvd`, `Papers.arxiv_2403_16835.discreteBackprop`
* `Papers.arxiv_2403_16835.sum_angleGrid_fourierModeFun_mul_conj`,
  `Papers.arxiv_2403_16835.sum_angleGrid_periodic_sub_grid`,
  `Papers.arxiv_2403_16835.discreteConv_fourierModeFun_eq`,
  `Papers.arxiv_2403_16835.discreteTsvd_exact_recovery`
* `Papers.arxiv_2403_16835.psnr`, `Papers.arxiv_2403_16835.psnr_le_psnr_of_mse_le`
* `Papers.arxiv_2403_16835.exists_rotatedIncident_ne_generalizedIncident_rotatedBeamProfile`,
  `Papers.arxiv_2403_16835.rawDiscreteTsvd_counterexample`

## Source correspondence

* `arXiv:2403.16835v1`, Section 4 (`\label{sec:numerics}`, `experiments.tex:4-73`) and Section 5
  (`experiments.tex:103-111`):
  * Discretization grids (`experiments.tex:4-21`): `indexGrid`, `objectGrid`, `angleGrid`,
    `freqGrid`, `freqAngleGrid`, `kSpaceGrid`, and their cardinality/interval lemmas.
  * `\eqref{eq:discr_meas1}`, `\eqref{eq:ndft}`, `\eqref{eq:discr_meas}` (`experiments.tex:25-35`):
    `discreteMeasFromFourier`, `ndft2D`, `ndft2D_eq_sum_objectGrid`, `simulatedMeasurement`,
    `simulatedMeasurement_eq_two_pi_mul_discreteMeasFromFourier_ndft2D`.
  * `\label{subsec:discrsvd}`, `\eqref{eq:disca}`, `\eqref{eq:discm}`, `\eqref{eq:discr_pseudo}`,
    `\eqref{eq:discrbp}`, `\label{alg:full}` (`experiments.tex:42-73`): `discreteBeamCoeff`,
    `discreteMeasCoeff`, `rawDiscreteBeamCoeff`, `rawDiscreteMeasCoeff`, `discreteTsvd`,
    `rawDiscreteTsvd`, `rawDiscreteTsvd_eq_discreteTsvd_neg_angle`, `discreteBackprop`,
    `discreteTsvd_exact_recovery`.
  * Peak signal-to-noise ratio (`experiments.tex:104-106`) and `\eqref{eq:tsvd_discr}`
    (`experiments.tex:109-111`): `gridPeakSq`, `gridMse`, `psnr`, `psnr_pos`,
    `psnr_le_psnr_of_mse_le`.

## Formalization Notes

* See `README.md#formalization-notes` §1 (`forward_model.tex:187`) and §2
  (`experiments.tex:34, 45, 49, 110`):
  * `exists_rotatedIncident_ne_generalizedIncident_rotatedBeamProfile` refutes the literal
    rotation-transpose display in `forward_model.tex:187` on a concrete smooth $L^2(\mathbb{S}^1)$
    beam profile under standard Lean axioms.
  * `rawDiscreteTsvd_counterexample` refutes exact recovery for the swapped conjugation convention
    of `\eqref{eq:disca}`/`\eqref{eq:discm}`, while `discreteTsvd_exact_recovery` proves exact
    band-limited recovery for the consistent repaired coefficients (`discreteBeamCoeff`,
    `discreteMeasCoeff`, `discreteTsvd`), while
    `simulatedMeasurement_eq_two_pi_mul_discreteMeasFromFourier_ndft2D`
    records the exact $2\pi$ factor between `\eqref{eq:ndft}` + `\eqref{eq:discr_meas1}` and
    `\eqref{eq:discr_meas}`.
-/

public section
noncomputable section
namespace Papers.arxiv_2403_16835

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BigOperators ComplexConjugate ENNReal Real RealInnerProductSpace

/-! ### 1. Discretization Grids -/

section Grids

/-- Centered integer index grid `ℐ_M = {-⌊M / 2⌋ + j : j = 0, ..., M - 1}` of cardinality `M`. -/
def indexGrid (M : ℕ) : Finset ℤ :=
  (Finset.range M).image (fun j : ℕ ↦ -((M / 2 : ℕ) : ℤ) + (j : ℤ))

lemma indexGrid_def (M : ℕ) :
    indexGrid M = (Finset.range M).image (fun j : ℕ ↦ -((M / 2 : ℕ) : ℤ) + (j : ℤ)) := by rfl

private lemma indexGrid_map_injective (M : ℕ) :
    Function.Injective (fun j : ℕ ↦ -((M / 2 : ℕ) : ℤ) + (j : ℤ)) := by
  intro j₁ j₂ h; dsimp only at h; omega

/-- The centered integer grid `indexGrid M` has exact cardinality `M`. -/
@[simp, grind =]
theorem card_indexGrid (M : ℕ) : (indexGrid M).card = M := by
  rw [indexGrid_def, Finset.card_image_of_injective _ (indexGrid_map_injective M),
    Finset.card_range]

/-- An integer grid `indexGrid M` is nonempty whenever `0 < M`. -/
theorem indexGrid_nonempty {M : ℕ} (hM : 0 < M) : (indexGrid M).Nonempty := by
  rw [← Finset.card_pos, card_indexGrid]; exact hM

/-- Membership characterization for `indexGrid M` in terms of `⌊M / 2⌋`. -/
theorem mem_indexGrid_iff {M : ℕ} {z : ℤ} :
    z ∈ indexGrid M ↔ -((M / 2 : ℕ) : ℤ) ≤ z ∧ z < (M : ℤ) - ((M / 2 : ℕ) : ℤ) := by
  rw [indexGrid_def, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨(z + ((M / 2 : ℕ) : ℤ)).toNat, ?_, ?_⟩
    · rw [Finset.mem_range]; omega
    · omega

/-- For an even resolution `M = 2 * m`, `z ∈ indexGrid (2 * m)` iff `-m ≤ z < m`. -/
@[simp, grind =]
theorem mem_indexGrid_two_mul_iff {m : ℕ} {z : ℤ} :
    z ∈ indexGrid (2 * m) ↔ -(m : ℤ) ≤ z ∧ z < (m : ℤ) := by
  have hdiv : (2 * m) / 2 = m := by omega
  rw [mem_indexGrid_iff, hdiv]
  push_cast
  omega

/-- Spatial grid point `(2 r_s / M) (j₁, j₂) ∈ ℝ²` associated with integer pair `j ∈ ℤ × ℤ`. -/
def objectGridPt (r_s : ℝ) (M : ℕ) (j : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  planarPt ((2 * r_s / (M : ℝ)) * (j.1 : ℝ)) ((2 * r_s / (M : ℝ)) * (j.2 : ℝ))

lemma objectGridPt_def (r_s : ℝ) (M : ℕ) (j : ℤ × ℤ) :
    objectGridPt r_s M j =
      planarPt ((2 * r_s / (M : ℝ)) * (j.1 : ℝ)) ((2 * r_s / (M : ℝ)) * (j.2 : ℝ)) := by rfl

@[simp, grind =]
theorem objectGridPt_zero_apply (r_s : ℝ) (M : ℕ) (j : ℤ × ℤ) :
    objectGridPt r_s M j 0 = (2 * r_s / (M : ℝ)) * (j.1 : ℝ) := by simp [objectGridPt_def]

@[simp, grind =]
theorem objectGridPt_one_apply (r_s : ℝ) (M : ℕ) (j : ℤ × ℤ) :
    objectGridPt r_s M j 1 = (2 * r_s / (M : ℝ)) * (j.2 : ℝ) := by simp [objectGridPt_def]

private lemma objectGridPt_injective {r_s : ℝ} {M : ℕ} (hrs : r_s ≠ 0) (hM : 0 < M) :
    Function.Injective (objectGridPt r_s M) := by
  intro j₁ j₂ h
  have hstep : (2 * r_s / (M : ℝ)) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hrs) (Nat.cast_ne_zero.mpr hM.ne')
  have h0 := congr_arg (fun r : EuclideanSpace ℝ (Fin 2) ↦ r 0) h
  have h1 := congr_arg (fun r : EuclideanSpace ℝ (Fin 2) ↦ r 1) h
  simp only [objectGridPt_zero_apply, objectGridPt_one_apply] at h0 h1
  ext
  · exact Int.cast_injective (mul_left_cancel₀ hstep h0)
  · exact Int.cast_injective (mul_left_cancel₀ hstep h1)

/-- Spatial object-domain discretization grid `ℛ_M = (2 r_s / M) ℐ_M² ⊂ ℝ²`. -/
def objectGrid (r_s : ℝ) (M : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (indexGrid M ×ˢ indexGrid M).image (objectGridPt r_s M)

lemma objectGrid_def (r_s : ℝ) (M : ℕ) :
    objectGrid r_s M = (indexGrid M ×ˢ indexGrid M).image (objectGridPt r_s M) := by rfl

/-- Exact cardinality `(objectGrid r_s M).card = M ^ 2` when `r_s ≠ 0` and `0 < M`. -/
theorem card_objectGrid {r_s : ℝ} {M : ℕ} (hrs : r_s ≠ 0) (hM : 0 < M) :
    (objectGrid r_s M).card = M ^ 2 := by
  rw [objectGrid_def, Finset.card_image_of_injective _ (objectGridPt_injective hrs hM),
    Finset.card_product, card_indexGrid, sq]

/-- `objectGrid r_s M` is nonempty whenever `0 < M`. -/
theorem objectGrid_nonempty (r_s : ℝ) {M : ℕ} (hM : 0 < M) : (objectGrid r_s M).Nonempty := by
  rw [objectGrid_def]
  exact ((indexGrid_nonempty hM).product (indexGrid_nonempty hM)).image _

/-- For `0 ≤ r_s` and positive even `M`, every point of `objectGrid r_s M` lies in the square
`[-r_s, r_s]²`. -/
theorem objectGrid_subset_Icc {r_s : ℝ} {M : ℕ} (hrs : 0 ≤ r_s) (hEven : Even M) (hM : 0 < M) :
    (objectGrid r_s M : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {r | r 0 ∈ Set.Icc (-r_s) r_s ∧ r 1 ∈ Set.Icc (-r_s) r_s} := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hEven
  have hm : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hstep : 2 * r_s / ((2 * m : ℕ) : ℝ) = r_s / (m : ℝ) := by
    push_cast; field_simp [hmR.ne']
  have hcoord : ∀ z ∈ indexGrid (2 * m),
      (2 * r_s / ((2 * m : ℕ) : ℝ)) * (z : ℝ) ∈ Set.Icc (-r_s) r_s := by
    intro z hz
    rw [mem_indexGrid_two_mul_iff] at hz
    have hlo : -(m : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz.1
    have hhi : (z : ℝ) ≤ (m : ℝ) := le_of_lt (by exact_mod_cast hz.2)
    rw [hstep, Set.mem_Icc]
    have hdiv_nn : 0 ≤ r_s / (m : ℝ) := div_nonneg hrs hmR.le
    constructor
    · calc -r_s = (r_s / (m : ℝ)) * (-(m : ℝ)) := by field_simp [hmR.ne']
        _ ≤ (r_s / (m : ℝ)) * (z : ℝ) := mul_le_mul_of_nonneg_left hlo hdiv_nn
    · calc (r_s / (m : ℝ)) * (z : ℝ) ≤ (r_s / (m : ℝ)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hhi hdiv_nn
        _ = r_s := div_mul_cancel₀ r_s hmR.ne'
  rintro r hr
  rw [Finset.mem_coe, objectGrid_def, Finset.mem_image] at hr
  rcases hr with ⟨⟨j₁, j₂⟩, hj, rfl⟩
  rw [Finset.mem_product] at hj
  exact ⟨by simpa using hcoord j₁ hj.1, by simpa using hcoord j₂ hj.2⟩

/-- Uniform angular quadrature grid `S_D = (2π / D) ℐ_D`. -/
def angleGrid (D : ℕ) : Finset ℝ :=
  (indexGrid D).image (fun j : ℤ ↦ (2 * Real.pi / (D : ℝ)) * (j : ℝ))

lemma angleGrid_def (D : ℕ) :
    angleGrid D = (indexGrid D).image (fun j : ℤ ↦ (2 * Real.pi / (D : ℝ)) * (j : ℝ)) := by rfl

private lemma angleGrid_scale_injective {D : ℕ} (hD : 0 < D) :
    Function.Injective (fun j : ℤ ↦ (2 * Real.pi / (D : ℝ)) * (j : ℝ)) := by
  intro j₁ j₂ h
  have hstep : (2 * Real.pi / (D : ℝ)) ≠ 0 :=
    div_ne_zero Real.two_pi_pos.ne' (Nat.cast_ne_zero.mpr hD.ne')
  exact Int.cast_injective (mul_left_cancel₀ hstep h)

/-- Exact cardinality `(angleGrid D).card = D` for `0 < D`. -/
@[simp, grind =]
theorem card_angleGrid {D : ℕ} (hD : 0 < D) : (angleGrid D).card = D := by
  rw [angleGrid_def, Finset.card_image_of_injective _ (angleGrid_scale_injective hD),
    card_indexGrid]

/-- For positive even `D = 2 * d`, every angle in `angleGrid (2 * d)` lies in `[-π, π)`. -/
theorem mem_Ico_of_mem_angleGrid_two_mul {d : ℕ} (hd : 0 < d) {φ : ℝ}
    (hφ : φ ∈ angleGrid (2 * d)) : φ ∈ Set.Ico (-Real.pi) Real.pi := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [angleGrid_def, Finset.mem_image] at hφ
  rcases hφ with ⟨j, hj, rfl⟩
  rw [mem_indexGrid_two_mul_iff] at hj
  have hlo : -(d : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hhi : (j : ℝ) < (d : ℝ) := by exact_mod_cast hj.2
  have hstep : 2 * Real.pi / ((2 * d : ℕ) : ℝ) = Real.pi / (d : ℝ) := by
    push_cast; field_simp [hdR.ne']
  have hpos : 0 < Real.pi / (d : ℝ) := div_pos Real.pi_pos hdR
  rw [hstep, Set.mem_Ico]
  constructor
  · calc -Real.pi = (Real.pi / (d : ℝ)) * (-(d : ℝ)) := by field_simp [hdR.ne']
      _ ≤ (Real.pi / (d : ℝ)) * (j : ℝ) := mul_le_mul_of_nonneg_left hlo hpos.le
  · calc (Real.pi / (d : ℝ)) * (j : ℝ) < (Real.pi / (d : ℝ)) * (d : ℝ) :=
        mul_lt_mul_of_pos_left hhi hpos
      _ = Real.pi := div_mul_cancel₀ Real.pi hdR.ne'

/-- Horizontal spatial frequency grid `{k ∈ (2 k₀ / M) ℐ_M : k < k₀}`. -/
def freqGrid (k₀ : ℝ) (M : ℕ) : Finset ℝ :=
  ((indexGrid M).image (fun j : ℤ ↦ (2 * k₀ / (M : ℝ)) * (j : ℝ))).filter (· < k₀)

lemma freqGrid_def (k₀ : ℝ) (M : ℕ) :
    freqGrid k₀ M =
      ((indexGrid M).image (fun j : ℤ ↦ (2 * k₀ / (M : ℝ)) * (j : ℝ))).filter (· < k₀) := by rfl

/-- For `0 < k₀` and `0 < m`, every point of `(2 k₀ / (2 m)) ℐ_{2 m}` already satisfies `k < k₀`,
so the filter in `freqGrid k₀ (2 * m)` is redundant. -/
theorem freqGrid_two_mul_eq_image {k₀ : ℝ} {m : ℕ} (hk₀ : 0 < k₀) (hm : 0 < m) :
    freqGrid k₀ (2 * m) =
      (indexGrid (2 * m)).image (fun j : ℤ ↦ (2 * k₀ / ((2 * m : ℕ) : ℝ)) * (j : ℝ)) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [freqGrid_def, Finset.filter_true_of_mem]
  intro k hk
  rw [Finset.mem_image] at hk
  rcases hk with ⟨j, hj, rfl⟩
  rw [mem_indexGrid_two_mul_iff] at hj
  have hhi : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj.2
  have hstep : 2 * k₀ / ((2 * m : ℕ) : ℝ) = k₀ / (m : ℝ) := by
    push_cast; field_simp [hmR.ne']
  rw [hstep]
  calc (k₀ / (m : ℝ)) * (j : ℝ) < (k₀ / (m : ℝ)) * (m : ℝ) :=
      mul_lt_mul_of_pos_left hhi (div_pos hk₀ hmR)
    _ = k₀ := div_mul_cancel₀ k₀ hmR.ne'

/-- For `0 < k₀` and `0 < m`, `freqGrid k₀ (2 * m)` has cardinality `2 * m` and lies in
`[-k₀, k₀)`. -/
theorem card_freqGrid_two_mul {k₀ : ℝ} {m : ℕ} (hk₀ : 0 < k₀) (hm : 0 < m) :
    (freqGrid k₀ (2 * m)).card = 2 * m := by
  have hM : 0 < 2 * m := by omega
  have hinj : Function.Injective (fun j : ℤ ↦ (2 * k₀ / ((2 * m : ℕ) : ℝ)) * (j : ℝ)) := by
    intro j₁ j₂ h
    have hstep : (2 * k₀ / ((2 * m : ℕ) : ℝ)) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hk₀.ne') (Nat.cast_ne_zero.mpr hM.ne')
    exact Int.cast_injective (mul_left_cancel₀ hstep h)
  rw [freqGrid_two_mul_eq_image hk₀ hm, Finset.card_image_of_injective _ hinj, card_indexGrid]

/-- For `0 < k₀` and `0 < m`, every `k ∈ freqGrid k₀ (2 * m)` satisfies `k ∈ [-k₀, k₀)`. -/
theorem mem_Ico_of_mem_freqGrid_two_mul {k₀ : ℝ} {m : ℕ} (hk₀ : 0 < k₀) (hm : 0 < m) {k : ℝ}
    (hk : k ∈ freqGrid k₀ (2 * m)) : k ∈ Set.Ico (-k₀) k₀ := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [freqGrid_two_mul_eq_image hk₀ hm, Finset.mem_image] at hk
  rcases hk with ⟨j, hj, rfl⟩
  rw [mem_indexGrid_two_mul_iff] at hj
  have hlo : -(m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
  have hhi : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj.2
  have hstep : 2 * k₀ / ((2 * m : ℕ) : ℝ) = k₀ / (m : ℝ) := by
    push_cast; field_simp [hmR.ne']
  have hpos : 0 < k₀ / (m : ℝ) := div_pos hk₀ hmR
  rw [hstep, Set.mem_Ico]
  constructor
  · calc -k₀ = (k₀ / (m : ℝ)) * (-(m : ℝ)) := by field_simp [hmR.ne']
      _ ≤ (k₀ / (m : ℝ)) * (j : ℝ) := mul_le_mul_of_nonneg_left hlo hpos.le
  · calc (k₀ / (m : ℝ)) * (j : ℝ) < (k₀ / (m : ℝ)) * (m : ℝ) :=
        mul_lt_mul_of_pos_left hhi hpos
      _ = k₀ := div_mul_cancel₀ k₀ hmR.ne'

/-- Joint frequency-angle sampling grid `𝒰_{M, D} = freqGrid k₀ M ×ˢ angleGrid D`. -/
def freqAngleGrid (k₀ : ℝ) (M D : ℕ) : Finset (ℝ × ℝ) :=
  freqGrid k₀ M ×ˢ angleGrid D

lemma freqAngleGrid_def (k₀ : ℝ) (M D : ℕ) :
    freqAngleGrid k₀ M D = freqGrid k₀ M ×ˢ angleGrid D := by rfl

/-- Planar `k`-space sampling set `𝒴_{M, D} = T(𝒰_{M, D})`. -/
def kSpaceGrid (k₀ : ℝ) (M D : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.image _ _ (Classical.decEq (EuclideanSpace ℝ (Fin 2)))
    (freqCoverageMap k₀) (freqAngleGrid k₀ M D)

lemma kSpaceGrid_def (k₀ : ℝ) (M D : ℕ) [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    kSpaceGrid k₀ M D = (freqAngleGrid k₀ M D).image (freqCoverageMap k₀) := by
  unfold kSpaceGrid; congr!

end Grids

/-! ### 2. Simulated Measurements and Nonuniform Discrete Fourier Transform -/

section SimulatedMeasurements

/-- Quadrature approximation `(2π / D) ∑_{φ ∈ S_D} a(φ - θ) F(T(k, φ))` of the `k`-space
measurement operator applied to a planar Fourier transform `F`. -/
def discreteMeasFromFourier (D : ℕ) (a : ℝ → ℂ) (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (k₀ k θ : ℝ) : ℂ :=
  ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) *
    ∑ φ ∈ angleGrid D, a (φ - θ) * F (freqCoverageMap k₀ (k, φ))

lemma discreteMeasFromFourier_def (D : ℕ) (a : ℝ → ℂ) (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (k₀ k θ : ℝ) :
    discreteMeasFromFourier D a F k₀ k θ =
      ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) *
        ∑ φ ∈ angleGrid D, a (φ - θ) * F (freqCoverageMap k₀ (k, φ)) := by rfl

/-- Two-dimensional nonuniform discrete Fourier transform (NDFT)
`(2π)⁻¹ (2 r_s / M)² ∑_{j ∈ ℐ_M²} f((2 r_s / M) j) exp(-i ⟨(2 r_s / M) j, y⟩)` on `ℝ²`. -/
def ndft2D (r_s : ℝ) (M : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (y : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (((2 * r_s / (M : ℝ)) ^ 2 : ℝ) : ℂ) *
    ∑ j ∈ indexGrid M ×ˢ indexGrid M,
      f (objectGridPt r_s M j) * Complex.exp (-Complex.I * (⟪objectGridPt r_s M j, y⟫_ℝ : ℂ))

lemma ndft2D_def (r_s : ℝ) (M : ℕ) (f : EuclideanSpace ℝ (Fin 2) → ℂ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ndft2D r_s M f y =
      (2 * Real.pi : ℂ)⁻¹ * (((2 * r_s / (M : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ j ∈ indexGrid M ×ˢ indexGrid M,
          f (objectGridPt r_s M j) *
            Complex.exp (-Complex.I * (⟪objectGridPt r_s M j, y⟫_ℝ : ℂ)) := by rfl

/-- Equivalence between the index-sum and `objectGrid`-sum presentations of `ndft2D` when `r_s ≠ 0`
and `0 < M`. -/
theorem ndft2D_eq_sum_objectGrid {r_s : ℝ} {M : ℕ} (hrs : r_s ≠ 0) (hM : 0 < M)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (y : EuclideanSpace ℝ (Fin 2)) :
    ndft2D r_s M f y =
      (2 * Real.pi : ℂ)⁻¹ * (((2 * r_s / (M : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ r ∈ objectGrid r_s M, f r * Complex.exp (-Complex.I * (⟪r, y⟫_ℝ : ℂ)) := by
  rw [ndft2D_def, objectGrid_def,
    Finset.sum_image (fun _ _ _ _ h ↦ objectGridPt_injective hrs hM h)]

/-- Simulated measurement data
`m(k, θ) = (2π / D) (2 r_s / M)² ∑_{φ ∈ S_D} a(φ - θ) ∑_{j ∈ ℐ_M²} f(r_j) exp(-i ⟨r_j, T(k, φ)⟩)`
used to generate synthetic data in the numerical experiments. -/
def simulatedMeasurement (r_s : ℝ) (M D : ℕ) (k₀ : ℝ) (a : ℝ → ℂ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (k θ : ℝ) : ℂ :=
  ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * (((2 * r_s / (M : ℝ)) ^ 2 : ℝ) : ℂ) *
    ∑ φ ∈ angleGrid D, a (φ - θ) *
      ∑ j ∈ indexGrid M ×ˢ indexGrid M,
        f (objectGridPt r_s M j) *
          Complex.exp (-Complex.I * (⟪objectGridPt r_s M j, freqCoverageMap k₀ (k, φ)⟫_ℝ : ℂ))

lemma simulatedMeasurement_def (r_s : ℝ) (M D : ℕ) (k₀ : ℝ) (a : ℝ → ℂ)
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (k θ : ℝ) :
    simulatedMeasurement r_s M D k₀ a f k θ =
      ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * (((2 * r_s / (M : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ φ ∈ angleGrid D, a (φ - θ) *
          ∑ j ∈ indexGrid M ×ˢ indexGrid M,
            f (objectGridPt r_s M j) *
              Complex.exp (-Complex.I *
                (⟪objectGridPt r_s M j, freqCoverageMap k₀ (k, φ)⟫_ℝ : ℂ)) := by rfl

/-- Exact normalization bridge between `simulatedMeasurement` and substituting `ndft2D` into
`discreteMeasFromFourier`: `simulatedMeasurement` equals `2π` times
`discreteMeasFromFourier D a (ndft2D r_s M f) k₀ k θ` (accounting for the `(2π)⁻¹` factor in
`ndft2D`). -/
theorem simulatedMeasurement_eq_two_pi_mul_discreteMeasFromFourier_ndft2D
    (r_s : ℝ) (M D : ℕ) (k₀ : ℝ) (a : ℝ → ℂ) (f : EuclideanSpace ℝ (Fin 2) → ℂ) (k θ : ℝ) :
    simulatedMeasurement r_s M D k₀ a f k θ =
      (2 * Real.pi : ℂ) * discreteMeasFromFourier D a (ndft2D r_s M f) k₀ k θ := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [simulatedMeasurement_def, discreteMeasFromFourier_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [ndft2D_def]
  set S : ℂ := ∑ j ∈ indexGrid M ×ˢ indexGrid M,
    f (objectGridPt r_s M j) *
      Complex.exp (-Complex.I * (⟪objectGridPt r_s M j, freqCoverageMap k₀ (k, φ)⟫_ℝ : ℂ))
  calc ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * (((2 * r_s / (M : ℝ)) ^ 2 : ℝ) : ℂ) * (a (φ - θ) * S)
      = ((2 * Real.pi : ℂ) * (2 * Real.pi : ℂ)⁻¹) *
          (((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * (((2 * r_s / (M : ℝ)) ^ 2 : ℝ) : ℂ) *
            (a (φ - θ) * S)) := by rw [mul_inv_cancel₀ h2pi, one_mul]
    _ = (2 * Real.pi : ℂ) * (((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) *
          (a (φ - θ) * ((2 * Real.pi : ℂ)⁻¹ * (((2 * r_s / (M : ℝ)) ^ 2 : ℝ) : ℂ) * S))) := by
        ring

end SimulatedMeasurements

/-! ### 3. Discrete Backpropagation, Discrete Orthogonality, and Exact TSVD Recovery -/

section DiscreteBackpropagation

/-- Consistent quadrature beam Fourier coefficient
`a_n^{\mathrm{disc}} = (2π / D) ∑_{φ ∈ S_D} a(φ) e_n(φ)` (discretizing `∫_{-π}^π a(φ) e_n(φ) dφ`,
where `e_n(φ) = exp(-i n φ)`). -/
def discreteBeamCoeff (D : ℕ) (a : ℝ → ℂ) (n : ℤ) : ℂ :=
  ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * ∑ φ ∈ angleGrid D, a φ * fourierModeFun n φ

lemma discreteBeamCoeff_def (D : ℕ) (a : ℝ → ℂ) (n : ℤ) :
    discreteBeamCoeff D a n =
      ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * ∑ φ ∈ angleGrid D, a φ * fourierModeFun n φ := by rfl

/-- Consistent quadrature measurement Fourier coefficient
`m_n^{\mathrm{disc}}(k) = (2π / D) ∑_{θ ∈ S_D} m(k, θ) conj(e_n(θ))` (discretizing
`∫_{-π}^π m(k, θ) conj(e_n(θ)) dθ`). -/
def discreteMeasCoeff (D : ℕ) (m : ℝ × ℝ → ℂ) (k : ℝ) (n : ℤ) : ℂ :=
  ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) *
    ∑ θ ∈ angleGrid D, m (k, θ) * starRingEnd ℂ (fourierModeFun n θ)

lemma discreteMeasCoeff_def (D : ℕ) (m : ℝ × ℝ → ℂ) (k : ℝ) (n : ℤ) :
    discreteMeasCoeff D m k n =
      ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) *
        ∑ θ ∈ angleGrid D, m (k, θ) * starRingEnd ℂ (fourierModeFun n θ) := by rfl

/-- Literal displayed beam-coefficient formula `(2π / D) ∑_{φ ∈ S_D} a(φ) conj(e_n(φ))` with
negated mode index `discreteBeamCoeff D a (-n)`. -/
def rawDiscreteBeamCoeff (D : ℕ) (a : ℝ → ℂ) (n : ℤ) : ℂ :=
  ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) *
    ∑ φ ∈ angleGrid D, a φ * starRingEnd ℂ (fourierModeFun n φ)

lemma rawDiscreteBeamCoeff_def (D : ℕ) (a : ℝ → ℂ) (n : ℤ) :
    rawDiscreteBeamCoeff D a n =
      ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) *
        ∑ φ ∈ angleGrid D, a φ * starRingEnd ℂ (fourierModeFun n φ) := by rfl

/-- `rawDiscreteBeamCoeff` equals `discreteBeamCoeff` at the negated mode `-n`. -/
theorem rawDiscreteBeamCoeff_eq_discreteBeamCoeff_neg (D : ℕ) (a : ℝ → ℂ) (n : ℤ) :
    rawDiscreteBeamCoeff D a n = discreteBeamCoeff D a (-n) := by
  simp only [rawDiscreteBeamCoeff_def, discreteBeamCoeff_def, fourierModeFun_neg]

/-- Literal displayed measurement-coefficient formula `(2π / D) ∑_{θ ∈ S_D} m(k, θ) e_n(θ)` with
negated mode index `discreteMeasCoeff D m k (-n)`. -/
def rawDiscreteMeasCoeff (D : ℕ) (m : ℝ × ℝ → ℂ) (k : ℝ) (n : ℤ) : ℂ :=
  ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * ∑ θ ∈ angleGrid D, m (k, θ) * fourierModeFun n θ

lemma rawDiscreteMeasCoeff_def (D : ℕ) (m : ℝ × ℝ → ℂ) (k : ℝ) (n : ℤ) :
    rawDiscreteMeasCoeff D m k n =
      ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * ∑ θ ∈ angleGrid D, m (k, θ) * fourierModeFun n θ := by
  rfl

/-- `rawDiscreteMeasCoeff` equals `discreteMeasCoeff` at the negated mode `-n`. -/
theorem rawDiscreteMeasCoeff_eq_discreteMeasCoeff_neg (D : ℕ) (m : ℝ × ℝ → ℂ) (k : ℝ) (n : ℤ) :
    rawDiscreteMeasCoeff D m k n = discreteMeasCoeff D m k (-n) := by
  simp only [rawDiscreteMeasCoeff_def, discreteMeasCoeff_def, fourierModeFun_neg,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Discrete truncated SVD estimator
`g_N(k, φ) = (2π)⁻¹ ∑_{n = -N}^N (m_n^{\mathrm{disc}}(k) / a_n^{\mathrm{disc}}) e_n(φ)`. -/
def discreteTsvd (D N : ℕ) (a : ℝ → ℂ) (m : ℝ × ℝ → ℂ) (k φ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (discreteMeasCoeff D m k n / discreteBeamCoeff D a n) * fourierModeFun n φ

lemma discreteTsvd_def (D N : ℕ) (a : ℝ → ℂ) (m : ℝ × ℝ → ℂ) (k φ : ℝ) :
    discreteTsvd D N a m k φ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (discreteMeasCoeff D m k n / discreteBeamCoeff D a n) * fourierModeFun n φ := by rfl

/-- Literal displayed discrete TSVD sum built from `rawDiscreteMeasCoeff` and
`rawDiscreteBeamCoeff`; equals `discreteTsvd D N a m k (-φ)` by reindexing `n ↦ -n`. -/
def rawDiscreteTsvd (D N : ℕ) (a : ℝ → ℂ) (m : ℝ × ℝ → ℂ) (k φ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (rawDiscreteMeasCoeff D m k n / rawDiscreteBeamCoeff D a n) * fourierModeFun n φ

lemma rawDiscreteTsvd_def (D N : ℕ) (a : ℝ → ℂ) (m : ℝ × ℝ → ℂ) (k φ : ℝ) :
    rawDiscreteTsvd D N a m k φ =
      (2 * Real.pi : ℂ)⁻¹ *
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (rawDiscreteMeasCoeff D m k n / rawDiscreteBeamCoeff D a n) * fourierModeFun n φ := by
  rfl

/-- Substituting the literal conjugated discrete coefficients flips the reconstructed angle `φ` to
`-φ`: `rawDiscreteTsvd D N a m k φ = discreteTsvd D N a m k (-φ)`. -/
theorem rawDiscreteTsvd_eq_discreteTsvd_neg_angle (D N : ℕ) (a : ℝ → ℂ) (m : ℝ × ℝ → ℂ)
    (k φ : ℝ) :
    rawDiscreteTsvd D N a m k φ = discreteTsvd D N a m k (-φ) := by
  rw [rawDiscreteTsvd_def, discreteTsvd_def]
  congr 1
  refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun n hn ↦ ⟨-n, ?_, neg_neg n⟩) (fun n _ ↦ ?_)
  · rw [Finset.mem_Icc] at hn ⊢; omega
  · rw [Finset.mem_Icc] at hn ⊢; omega
  · rw [rawDiscreteMeasCoeff_eq_discreteMeasCoeff_neg,
      rawDiscreteBeamCoeff_eq_discreteBeamCoeff_neg]
    congr 1
    rw [fourierModeFun_apply, fourierModeFun_apply]
    congr 1; push_cast; ring

/-- Discrete two-step backpropagation estimator
`f_N^{\mathrm{bp}}(r) = (2 k₀ / (M D)) ∑_{(k, φ) ∈ 𝒰_{M, D}} g_N(k, φ) e^{i ⟨T(k, φ), r⟩}
  (|det(∇ T(k, φ))| / Card(T⁻¹(T(k, φ))))`. -/
def discreteBackprop (k₀ : ℝ) (M D N : ℕ) (a : ℝ → ℂ) (m : ℝ × ℝ → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((2 * k₀ / ((M : ℝ) * (D : ℝ)) : ℝ) : ℂ) *
    ∑ p ∈ freqAngleGrid k₀ M D,
      discreteTsvd D N a m p.1 p.2 *
        Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
        ((|jacobianDetFreqCoverage k₀ p| /
          ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ) : ℝ) : ℂ)

lemma discreteBackprop_def (k₀ : ℝ) (M D N : ℕ) (a : ℝ → ℂ) (m : ℝ × ℝ → ℂ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    discreteBackprop k₀ M D N a m r =
      ((2 * k₀ / ((M : ℝ) * (D : ℝ)) : ℝ) : ℂ) *
        ∑ p ∈ freqAngleGrid k₀ M D,
          discreteTsvd D N a m p.1 p.2 *
            Complex.exp (Complex.I * (⟪freqCoverageMap k₀ p, r⟫_ℝ : ℂ)) *
            ((|jacobianDetFreqCoverage k₀ p| /
              ((banachIndicatrix k₀ (freqCoverageMap k₀ p)).toNat : ℝ) : ℝ) : ℂ) := by rfl

/-- **Discrete orthogonality of Fourier modes on `angleGrid D`**: for `0 < D` and integers `l, n`
with `|n - l| < D`,
`∑_{φ ∈ S_D} e_l(φ) conj(e_n(φ)) = D` if `l = n` and `0` otherwise. -/
theorem sum_angleGrid_fourierModeFun_mul_conj {D : ℕ} (hD : 0 < D) {l n : ℤ}
    (hdiff : |n - l| < (D : ℤ)) :
    (∑ φ ∈ angleGrid D, fourierModeFun l φ * starRingEnd ℂ (fourierModeFun n φ)) =
      if l = n then (D : ℂ) else 0 := by
  rw [angleGrid_def, Finset.sum_image (fun _ _ _ _ h ↦ angleGrid_scale_injective hD h),
    indexGrid_def, Finset.sum_image (fun _ _ _ _ h ↦ indexGrid_map_injective D h)]
  by_cases hln : l = n
  · subst hln
    simp only [↓reduceIte]
    have hunit : ∀ j ∈ Finset.range D,
        (fun j : ℕ ↦
          fourierModeFun l (2 * Real.pi / (D : ℝ) * ((-((D / 2 : ℕ) : ℤ) + (j : ℤ) : ℤ) : ℝ)) *
            starRingEnd ℂ (fourierModeFun l
              (2 * Real.pi / (D : ℝ) * ((-((D / 2 : ℕ) : ℤ) + (j : ℤ) : ℤ) : ℝ)))) j = 1 :=
      fun j _ ↦ by
        dsimp only
        rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          norm_fourierModeFun, one_pow, Complex.ofReal_one]
    rw [Finset.sum_congr rfl hunit, Finset.sum_const, Finset.card_range, nsmul_one]
  · simp only [hln, ↓reduceIte]
    set k : ℤ := n - l
    have hk_ne : k ≠ 0 := sub_ne_zero.mpr (Ne.symm hln)
    have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    let d₂ : ℕ := D / 2
    let ζ : ℂ := Complex.exp ((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) * Complex.I)
    let c₀ : ℂ := Complex.exp ((-2 * Real.pi * (k : ℝ) * (d₂ : ℝ) / (D : ℝ) : ℝ) * Complex.I)
    have hterm : ∀ j ∈ Finset.range D,
        (fun j : ℕ ↦
          fourierModeFun l (2 * Real.pi / (D : ℝ) * ((-((D / 2 : ℕ) : ℤ) + (j : ℤ) : ℤ) : ℝ)) *
            starRingEnd ℂ (fourierModeFun n
              (2 * Real.pi / (D : ℝ) * ((-((D / 2 : ℕ) : ℤ) + (j : ℤ) : ℤ) : ℝ)))) j =
          c₀ * ζ ^ j := fun j _ ↦ by
      dsimp only
      change fourierModeFun l (2 * Real.pi / (D : ℝ) * ((-(d₂ : ℤ) + (j : ℤ) : ℤ) : ℝ)) *
        starRingEnd ℂ
          (fourierModeFun n (2 * Real.pi / (D : ℝ) * ((-(d₂ : ℤ) + (j : ℤ) : ℤ) : ℝ))) =
        c₀ * ζ ^ j
      rw [← fourierModeFun_neg, fourierModeFun_apply, fourierModeFun_apply, ← Complex.exp_add]
      dsimp only [c₀, ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hk_cast : (k : ℂ) = (n : ℂ) - (l : ℂ) := by simp [k]
      push_cast
      rw [hk_cast]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hζ_pow : ζ ^ D = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, show (D : ℂ) * (((2 * Real.pi * (k : ℝ) / (D : ℝ) : ℝ) : ℂ) *
          Complex.I) = (k : ℤ) * (2 * ↑Real.pi * Complex.I) by
        push_cast; field_simp [hDC]]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have him := congr_arg Complex.im hm
      simp only [Complex.mul_I_im, Complex.ofReal_re] at him
      have him' : (2 * Real.pi * (k : ℝ) / (D : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
        have h2 : ((m : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
          have : (m : ℂ) * (2 * ↑Real.pi * Complex.I) =
              (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_im, Complex.ofReal_re]
        exact him.trans h2
      have hkm : (k : ℝ) = (m : ℝ) * (D : ℝ) := by
        have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
        have heq_mul : (2 * Real.pi) * ((k : ℝ) / (D : ℝ)) = (2 * Real.pi) * (m : ℝ) := by
          calc (2 * Real.pi) * ((k : ℝ) / (D : ℝ))
              = 2 * Real.pi * (k : ℝ) / (D : ℝ) := (mul_div_assoc _ _ _).symm
            _ = (m : ℝ) * (2 * Real.pi) := him'
            _ = (2 * Real.pi) * (m : ℝ) := mul_comm _ _
        exact (div_eq_iff hDR.ne').mp (mul_left_cancel₀ hpi heq_mul)
      have hkmZ : k = m * (D : ℤ) := by exact_mod_cast hkm
      have hm_ne : m ≠ 0 := by
        intro hm0; subst hm0; rw [zero_mul] at hkmZ; exact hk_ne hkmZ
      have habs : (D : ℤ) ≤ |k| := by
        rw [hkmZ, abs_mul, abs_of_nonneg (a := (D : ℤ)) (Nat.cast_nonneg D)]
        exact le_mul_of_one_le_left (Nat.cast_nonneg D) (Int.one_le_abs hm_ne)
      exact not_lt_of_ge habs hdiff
    have hgeom : (∑ j ∈ Finset.range D, ζ ^ j) = 0 := by
      have h := geom_sum_mul ζ D
      rw [hζ_pow, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [hgeom, mul_zero]

/-- **Discrete shift invariance on `angleGrid D`**: for `0 < D`, any `2π`-periodic function
`F : ℝ → ℂ`, and any integer shift `j₀ : ℤ`, shifting by `(2π / D) j₀` permutes `angleGrid D`
modulo `2π` and preserves the quadrature sum. -/
theorem sum_angleGrid_periodic_sub_grid {D : ℕ} (hD : 0 < D) {F : ℝ → ℂ}
    (hper : Function.Periodic F (2 * Real.pi)) (j₀ : ℤ) :
    (∑ φ ∈ angleGrid D, F (φ - (2 * Real.pi / (D : ℝ)) * (j₀ : ℝ))) =
      ∑ ψ ∈ angleGrid D, F ψ := by
  have hDZ : (0 : ℤ) < (D : ℤ) := Nat.cast_pos.mpr hD
  have hDC : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [angleGrid_def, Finset.sum_image (fun _ _ _ _ h ↦ angleGrid_scale_injective hD h),
    Finset.sum_image (fun _ _ _ _ h ↦ angleGrid_scale_injective hD h)]
  let shiftMod : ℤ → ℤ := fun j ↦
    -((D / 2 : ℕ) : ℤ) + (j - j₀ + ((D / 2 : ℕ) : ℤ)) % (D : ℤ)
  refine Finset.sum_bij (fun j _ ↦ shiftMod j)
    (fun j _ ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_)
  · rw [mem_indexGrid_iff]
    have h0 := Int.emod_nonneg (j - j₀ + ((D / 2 : ℕ) : ℤ)) hDZ.ne'
    have h1 := Int.emod_lt_of_pos (j - j₀ + ((D / 2 : ℕ) : ℤ)) hDZ
    dsimp only [shiftMod]; omega
  · rw [mem_indexGrid_iff] at hj₁ hj₂
    dsimp only [shiftMod] at heq
    have hmod : (j₁ - j₀ + ((D / 2 : ℕ) : ℤ)) % (D : ℤ) =
        (j₂ - j₀ + ((D / 2 : ℕ) : ℤ)) % (D : ℤ) := by omega
    have hdvd : (D : ℤ) ∣ (j₁ - j₂) := by
      have hsub := Int.ModEq.dvd (Int.ModEq.symm hmod)
      have heq_sub : (j₁ - j₀ + ((D / 2 : ℕ) : ℤ)) - (j₂ - j₀ + ((D / 2 : ℕ) : ℤ)) = j₁ - j₂ := by
        ring
      rwa [heq_sub] at hsub
    rcases hdvd with ⟨q, hq⟩
    have hlt1 : j₁ - j₂ < (D : ℤ) := by omega
    have hlt2 : -(D : ℤ) < j₁ - j₂ := by omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  · rw [mem_indexGrid_iff] at hk
    let j_cand : ℤ := -((D / 2 : ℕ) : ℤ) + (k + j₀ + ((D / 2 : ℕ) : ℤ)) % (D : ℤ)
    refine ⟨j_cand, ?_, ?_⟩
    · rw [mem_indexGrid_iff]
      have h0 := Int.emod_nonneg (k + j₀ + ((D / 2 : ℕ) : ℤ)) hDZ.ne'
      have h1 := Int.emod_lt_of_pos (k + j₀ + ((D / 2 : ℕ) : ℤ)) hDZ
      dsimp only [j_cand]; omega
    · dsimp only [shiftMod, j_cand]
      have hmod_eq : (-((D / 2 : ℕ) : ℤ) + (k + j₀ + ((D / 2 : ℕ) : ℤ)) % (D : ℤ) - j₀ +
            ((D / 2 : ℕ) : ℤ)) % (D : ℤ) =
          (k + ((D / 2 : ℕ) : ℤ)) % (D : ℤ) := by
        have hring : -((D / 2 : ℕ) : ℤ) + (k + j₀ + ((D / 2 : ℕ) : ℤ)) % (D : ℤ) - j₀ +
            ((D / 2 : ℕ) : ℤ) =
            (k + j₀ + ((D / 2 : ℕ) : ℤ)) % (D : ℤ) + (-j₀) := by ring
        rw [hring, Int.emod_add_emod, show k + j₀ + ((D / 2 : ℕ) : ℤ) + -j₀ =
          k + ((D / 2 : ℕ) : ℤ) by ring]
      rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
      ring
  · dsimp only [shiftMod]
    set X : ℤ := j - j₀ + ((D / 2 : ℕ) : ℤ)
    let q : ℤ := X / (D : ℤ)
    have hdiv : X % (D : ℤ) + (D : ℤ) * q = X := by
      linarith [Int.emod_add_mul_ediv X (D : ℤ)]
    have hj_rel : (j : ℤ) - j₀ = (-((D / 2 : ℕ) : ℤ) + X % (D : ℤ)) + q * (D : ℤ) := by
      linarith
    have harg : (2 * Real.pi / (D : ℝ)) * (j : ℝ) - (2 * Real.pi / (D : ℝ)) * (j₀ : ℝ) =
        (2 * Real.pi / (D : ℝ)) * ((-((D / 2 : ℕ) : ℤ) + X % (D : ℤ) : ℤ) : ℝ) +
          (q : ℝ) * (2 * Real.pi) := by
      have hj_cast : (j : ℝ) - (j₀ : ℝ) =
          ((-((D / 2 : ℕ) : ℤ) + X % (D : ℤ) : ℤ) : ℝ) + (q : ℝ) * (D : ℝ) := by
        exact_mod_cast hj_rel
      calc (2 * Real.pi / (D : ℝ)) * (j : ℝ) - (2 * Real.pi / (D : ℝ)) * (j₀ : ℝ)
          = (2 * Real.pi / (D : ℝ)) * ((j : ℝ) - (j₀ : ℝ)) := by ring
        _ = (2 * Real.pi / (D : ℝ)) *
              (((-((D / 2 : ℕ) : ℤ) + X % (D : ℤ) : ℤ) : ℝ) + (q : ℝ) * (D : ℝ)) := by
            rw [hj_cast]
        _ = (2 * Real.pi / (D : ℝ)) * ((-((D / 2 : ℕ) : ℤ) + X % (D : ℤ) : ℤ) : ℝ) +
              (q : ℝ) * (2 * Real.pi) := by field_simp [hDC]
    rw [harg]
    simpa using hper.int_mul q
      ((2 * Real.pi / (D : ℝ)) * ((-((D / 2 : ℕ) : ℤ) + X % (D : ℤ) : ℤ) : ℝ))

/-- **Discrete convolution diagonalization**: for `0 < D`, any `2π`-periodic beam profile `a`, any
mode `l : ℤ`, and any rotation angle `θ ∈ angleGrid D`,
`(2π / D) ∑_{φ ∈ S_D} a(φ - θ) e_l(φ) = discreteBeamCoeff D a l * e_l(θ)`. -/
theorem discreteConv_fourierModeFun_eq {D : ℕ} (hD : 0 < D) {a : ℝ → ℂ}
    (ha_per : Function.Periodic a (2 * Real.pi)) (l : ℤ) {θ : ℝ} (hθ : θ ∈ angleGrid D) :
    ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * (∑ φ ∈ angleGrid D, a (φ - θ) * fourierModeFun l φ) =
      discreteBeamCoeff D a l * fourierModeFun l θ := by
  have hθ_mem := hθ
  rw [angleGrid_def, Finset.mem_image] at hθ_mem
  rcases hθ_mem with ⟨j₀, -, rfl⟩
  set θ₀ : ℝ := (2 * Real.pi / (D : ℝ)) * (j₀ : ℝ)
  have hsplit : ∀ φ : ℝ, a (φ - θ₀) * fourierModeFun l φ =
      (a (φ - θ₀) * fourierModeFun l (φ - θ₀)) * fourierModeFun l θ₀ := fun φ ↦ by
    rw [fourierModeFun_sub]
    have hunit : starRingEnd ℂ (fourierModeFun l θ₀) * fourierModeFun l θ₀ = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_fourierModeFun,
        one_pow, Complex.ofReal_one]
    calc a (φ - θ₀) * fourierModeFun l φ
        = a (φ - θ₀) * fourierModeFun l φ *
            (starRingEnd ℂ (fourierModeFun l θ₀) * fourierModeFun l θ₀) := by rw [hunit, mul_one]
      _ = (a (φ - θ₀) * (fourierModeFun l φ * starRingEnd ℂ (fourierModeFun l θ₀))) *
            fourierModeFun l θ₀ := by ring
  simp_rw [hsplit, ← Finset.sum_mul]
  have hper_prod : Function.Periodic (fun ψ : ℝ ↦ a ψ * fourierModeFun l ψ) (2 * Real.pi) :=
    fun ψ ↦ by dsimp only; rw [ha_per ψ, periodic_fourierModeFun l ψ]
  rw [sum_angleGrid_periodic_sub_grid hD hper_prod j₀, discreteBeamCoeff_def]
  ring

/-- **Exact discrete TSVD recovery for bandlimited trigonometric polynomials**: if `0 < D`,
`2 * N < D` (Nyquist anti-aliasing condition on `[-N, N]`), `a` is `2π`-periodic with
`discreteBeamCoeff D a n ≠ 0` for all `n ∈ [-N, N]`,
`g(φ) = ∑_{n = -N}^N c_n e_n(φ)`, and `m(k, θ) = (2π / D) ∑_{φ ∈ S_D} a(φ - θ) g(φ)` for every
`θ ∈ angleGrid D`, then `discreteTsvd D N a m k φ = g φ` for every `φ ∈ ℝ`. -/
theorem discreteTsvd_exact_recovery {D N : ℕ} (hD : 0 < D) (hNyq : 2 * N < D)
    {a : ℝ → ℂ} (ha_per : Function.Periodic a (2 * Real.pi))
    (ha_nz : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), discreteBeamCoeff D a n ≠ 0)
    (c : ℤ → ℂ) {g : ℝ → ℂ}
    (hg : ∀ φ : ℝ, g φ = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c n * fourierModeFun n φ)
    {m : ℝ × ℝ → ℂ} {k : ℝ}
    (hm : ∀ θ ∈ angleGrid D,
      m (k, θ) = ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) * ∑ φ ∈ angleGrid D, a (φ - θ) * g φ)
    (φ : ℝ) :
    discreteTsvd D N a m k φ = g φ := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hm_diag : ∀ θ ∈ angleGrid D,
      m (k, θ) = ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        c l * discreteBeamCoeff D a l * fourierModeFun l θ := by
    intro θ hθ
    rw [hm θ hθ]
    have hsum_in : (∑ ψ ∈ angleGrid D, a (ψ - θ) * g ψ) =
        ∑ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          c l * ∑ ψ ∈ angleGrid D, a (ψ - θ) * fourierModeFun l ψ := by
      simp_rw [hg, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_in, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    calc ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) *
          (c l * ∑ ψ ∈ angleGrid D, a (ψ - θ) * fourierModeFun l ψ)
        = c l * (((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) *
            ∑ ψ ∈ angleGrid D, a (ψ - θ) * fourierModeFun l ψ) := by ring
      _ = c l * (discreteBeamCoeff D a l * fourierModeFun l θ) := by
          rw [discreteConv_fourierModeFun_eq hD ha_per l hθ]
      _ = c l * discreteBeamCoeff D a l * fourierModeFun l θ := by ring
  have hcoeff : ∀ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      discreteMeasCoeff D m k n = (2 * Real.pi : ℂ) * c n * discreteBeamCoeff D a n := by
    intro n hn
    rw [discreteMeasCoeff_def,
      Finset.sum_congr rfl (fun θ hθ ↦ by rw [hm_diag θ hθ])]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have horth : ∀ l ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (∑ θ ∈ angleGrid D,
          c l * discreteBeamCoeff D a l * fourierModeFun l θ *
            starRingEnd ℂ (fourierModeFun n θ)) =
          if l = n then c n * discreteBeamCoeff D a n * (D : ℂ) else 0 := by
      intro l hl
      have hdiff : |n - l| < (D : ℤ) := by
        rw [Finset.mem_Icc] at hn hl
        rw [abs_lt]; omega
      have hfactor : (∑ θ ∈ angleGrid D,
          c l * discreteBeamCoeff D a l * fourierModeFun l θ *
            starRingEnd ℂ (fourierModeFun n θ)) =
          (c l * discreteBeamCoeff D a l) *
            ∑ θ ∈ angleGrid D, fourierModeFun l θ * starRingEnd ℂ (fourierModeFun n θ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfactor, sum_angleGrid_fourierModeFun_mul_conj hD hdiff]
      split_ifs with hln
      · subst hln; rfl
      · simp
    rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq' _ n]
    simp only [hn, ↓reduceIte]
    have hcast : ((2 * Real.pi / (D : ℝ) : ℝ) : ℂ) =
        (2 * Real.pi : ℂ) / (D : ℂ) := by push_cast; rfl
    rw [hcast]
    field_simp [hDC]
  rw [discreteTsvd_def, hg φ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have han : discreteBeamCoeff D a n ≠ 0 := ha_nz n hn
  rw [hcoeff n hn]
  field_simp [h2pi, han]

end DiscreteBackpropagation

/-! ### 4. Peak Signal-to-Noise Ratio (PSNR) -/

section PSNR

/-- Peak squared amplitude `max_{r ∈ objectGrid r_s M} ‖u(r)‖²` on the object grid. -/
def gridPeakSq (r_s : ℝ) (M : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hne : (objectGrid r_s M).Nonempty) : ℝ :=
  (objectGrid r_s M).sup' hne (fun r ↦ ‖u r‖ ^ 2)

lemma gridPeakSq_def (r_s : ℝ) (M : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hne : (objectGrid r_s M).Nonempty) :
    gridPeakSq r_s M u hne = (objectGrid r_s M).sup' hne (fun r ↦ ‖u r‖ ^ 2) := by rfl

/-- Mean squared error `M⁻² ∑_{r ∈ objectGrid r_s M} ‖u(r) - v(r)‖²` on the object grid. -/
def gridMse (r_s : ℝ) (M : ℕ) (u v : EuclideanSpace ℝ (Fin 2) → ℂ) : ℝ :=
  ((M : ℝ) ^ 2)⁻¹ * ∑ r ∈ objectGrid r_s M, ‖u r - v r‖ ^ 2

lemma gridMse_def (r_s : ℝ) (M : ℕ) (u v : EuclideanSpace ℝ (Fin 2) → ℂ) :
    gridMse r_s M u v = ((M : ℝ) ^ 2)⁻¹ * ∑ r ∈ objectGrid r_s M, ‖u r - v r‖ ^ 2 := by rfl

theorem gridMse_nonneg (r_s : ℝ) (M : ℕ) (u v : EuclideanSpace ℝ (Fin 2) → ℂ) :
    0 ≤ gridMse r_s M u v :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Peak signal-to-noise ratio
`PSNR(u, v) = 10 log₁₀ ((max_{r ∈ ℛ_M} ‖u(r)‖²) / (M⁻² ∑_{r ∈ ℛ_M} ‖u(r) - v(r)‖²))`
comparing a reconstruction `v` against a ground truth `u` on `objectGrid r_s M`. -/
def psnr (r_s : ℝ) (M : ℕ) (u v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hne : (objectGrid r_s M).Nonempty) : ℝ :=
  10 * Real.logb 10
    (((objectGrid r_s M).sup' hne (fun r ↦ ‖u r‖ ^ 2)) /
      (((M : ℝ) ^ 2)⁻¹ * ∑ r ∈ objectGrid r_s M, ‖u r - v r‖ ^ 2))

lemma psnr_def (r_s : ℝ) (M : ℕ) (u v : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hne : (objectGrid r_s M).Nonempty) :
    psnr r_s M u v hne =
      10 * Real.logb 10 (gridPeakSq r_s M u hne / gridMse r_s M u v) := by rfl

/-- `psnr` is strictly positive whenever `0 < gridMse r_s M u v < gridPeakSq r_s M u hne`. -/
theorem psnr_pos {r_s : ℝ} {M : ℕ} {u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    {hne : (objectGrid r_s M).Nonempty} (hmse_pos : 0 < gridMse r_s M u v)
    (hlt : gridMse r_s M u v < gridPeakSq r_s M u hne) :
    0 < psnr r_s M u v hne := by
  rw [psnr_def]
  exact mul_pos (by norm_num)
    (Real.logb_pos (b := 10) (by norm_num) ((one_lt_div hmse_pos).mpr hlt))

/-- Monotonicity of `psnr`: for positive peak signal power and positive mean squared errors, a
smaller mean squared error produces a larger or equal `psnr`. -/
theorem psnr_le_psnr_of_mse_le {r_s : ℝ} {M : ℕ} {u v₁ v₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    {hne : (objectGrid r_s M).Nonempty} (hpeak : 0 < gridPeakSq r_s M u hne)
    (hmse₂ : 0 < gridMse r_s M u v₂) (hle : gridMse r_s M u v₂ ≤ gridMse r_s M u v₁) :
    psnr r_s M u v₁ hne ≤ psnr r_s M u v₂ hne := by
  have hmse₁ : 0 < gridMse r_s M u v₁ := hmse₂.trans_le hle
  rw [psnr_def, psnr_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Real.logb_le_logb_of_le (b := 10) (by norm_num) (div_pos hpeak hmse₁)
    (div_le_div_of_nonneg_left hpeak.le hmse₂ hle)

end PSNR

/-! ### 5. Explicit Counterexamples for Source Discrepancies -/

section Counterexamples

/-- **Counterexample to the rotated incident field display without transpose**: there exist
`k₀ > 0`, `θ ∈ [-π, π]`, `a ∈ L²(𝕊¹)`, and `r ∈ ℝ²` such that
`u^{\mathrm{inc}}(R_θ r) ≠ ∫_{𝕊¹} a(R_θ^⊤ s) e^{i k₀ ⟨r, s⟩} ds`
(specifically `k₀ = 1`, `θ = π / 2`, `a(s) = s₁`, `r = (0, 1)`). -/
theorem exists_rotatedIncident_ne_generalizedIncident_rotatedBeamProfile :
    ∃ (k₀ : ℝ) (θ : ℝ) (a : UnitCircle2D → ℂ) (r : EuclideanSpace ℝ (Fin 2)),
      0 < k₀ ∧ θ ∈ Set.Icc (-Real.pi) Real.pi ∧ MemLp a 2 sphereArcMeasure ∧
        rotatedIncident k₀ a θ r ≠ generalizedIncident k₀ (rotatedBeamProfile θ a) r := by
  let a : UnitCircle2D → ℂ := fun s ↦ (s.1 0 : ℂ)
  have ha_cont : Continuous a :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
  have ha_lp : MemLp a 2 sphereArcMeasure := by
    refine MemLp.of_bound ha_cont.aestronglyMeasurable 1 (.of_forall fun s ↦ ?_)
    simpa [a, Complex.norm_real, Real.norm_eq_abs] using abs_coord_unitCircle2D_le_one s 0
  refine ⟨1, Real.pi / 2, a, planarPt 0 1, zero_lt_one,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ha_lp, ?_⟩
  intro heq
  have him_eq := congr_arg Complex.im heq
  have hrot_pt : rotation2D (Real.pi / 2) (planarPt 0 1) = planarPt (-1) 0 :=
    euclideanFinTwo_ext (by simp) (by simp)
  have hpw_cont : ∀ p : EuclideanSpace ℝ (Fin 2),
      Continuous (fun φ : ℝ ↦ planeWaveIncident 1 (unitCircleParam φ) p) := fun p ↦ by
    have heq_pw : (fun φ : ℝ ↦ planeWaveIncident 1 (unitCircleParam φ) p) =
        Complex.exp ∘ fun φ : ℝ ↦
          (Complex.I * ((1 : ℝ) : ℂ)) * (⟪p, (unitCircleParam φ).1⟫_ℝ : ℂ) :=
      funext fun φ ↦ by rw [Function.comp_apply, planeWaveIncident_def]
    rw [heq_pw]
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner (continuous_subtype_val.comp continuous_unitCircleParam))))
  have hlhs_im : (rotatedIncident 1 a (Real.pi / 2) (planarPt 0 1)).im =
      -(∫ φ in (-Real.pi)..Real.pi, Real.cos φ * Real.sin (Real.cos φ)) := by
    rw [rotatedIncident_def, hrot_pt, generalizedIncident_eq_intervalIntegral]
    have hcont_lhs : Continuous
        (fun φ : ℝ ↦ a (unitCircleParam φ) * planeWaveIncident 1 (unitCircleParam φ)
          (planarPt (-1) 0)) :=
      (ha_cont.comp continuous_unitCircleParam).mul (hpw_cont (planarPt (-1) 0))
    rw [← RCLike.im_eq_complex_im,
      ← intervalIntegral.intervalIntegral_im (hcont_lhs.intervalIntegrable _ _)]
    have him_pt : ∀ φ : ℝ,
        (a (unitCircleParam φ) *
          planeWaveIncident 1 (unitCircleParam φ) (planarPt (-1) 0)).im =
          -(Real.cos φ * Real.sin (Real.cos φ)) := fun φ ↦ by
      have hinner : ⟪planarPt (-1) 0, (unitCircleParam φ).1⟫_ℝ = -Real.cos φ := by
        rw [← eta_planarPt (unitCircleParam φ).1, inner_planarPt,
          unitCircleParam_zero_apply, unitCircleParam_one_apply]; ring
      have ha_val : a (unitCircleParam φ) = (Real.cos φ : ℂ) := by
        simp only [a, unitCircleParam_zero_apply]
      have hexp : planeWaveIncident 1 (unitCircleParam φ) (planarPt (-1) 0) =
          Complex.exp (((-Real.cos φ : ℝ) : ℂ) * Complex.I) := by
        rw [planeWaveIncident_def, hinner]
        congr 1; push_cast; ring
      rw [ha_val, hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero, Real.sin_neg, mul_neg]
    simp_rw [RCLike.im_eq_complex_im, him_pt, intervalIntegral.integral_neg]
  have hrhs_im : (generalizedIncident 1 (rotatedBeamProfile (Real.pi / 2) a) (planarPt 0 1)).im =
      ∫ φ in (-Real.pi)..Real.pi, Real.sin φ * Real.sin (Real.sin φ) := by
    rw [generalizedIncident_eq_intervalIntegral]
    have hcont_rhs : Continuous (fun φ : ℝ ↦
        rotatedBeamProfile (Real.pi / 2) a (unitCircleParam φ) *
          planeWaveIncident 1 (unitCircleParam φ) (planarPt 0 1)) := by
      have h1 : Continuous (fun φ : ℝ ↦
          rotatedBeamProfile (Real.pi / 2) a (unitCircleParam φ)) := by
        have heq1 : (fun φ : ℝ ↦ rotatedBeamProfile (Real.pi / 2) a (unitCircleParam φ)) =
            fun φ : ℝ ↦ a (unitCircleParam (φ - Real.pi / 2)) :=
          funext (rotatedBeamProfile_unitCircleParam (Real.pi / 2) a)
        rw [heq1]
        exact ha_cont.comp (continuous_unitCircleParam.comp (continuous_id.sub continuous_const))
      exact h1.mul (hpw_cont (planarPt 0 1))
    rw [← RCLike.im_eq_complex_im,
      ← intervalIntegral.intervalIntegral_im (hcont_rhs.intervalIntegrable _ _)]
    have him_pt : ∀ φ : ℝ,
        (rotatedBeamProfile (Real.pi / 2) a (unitCircleParam φ) *
          planeWaveIncident 1 (unitCircleParam φ) (planarPt 0 1)).im =
          Real.sin φ * Real.sin (Real.sin φ) := fun φ ↦ by
      have hinner : ⟪planarPt 0 1, (unitCircleParam φ).1⟫_ℝ = Real.sin φ := by
        rw [← eta_planarPt (unitCircleParam φ).1, inner_planarPt,
          unitCircleParam_zero_apply, unitCircleParam_one_apply]; ring
      have hbeam : rotatedBeamProfile (Real.pi / 2) a (unitCircleParam φ) = (Real.sin φ : ℂ) := by
        rw [rotatedBeamProfile_unitCircleParam]
        simp only [a, unitCircleParam_zero_apply, Real.cos_sub, Real.cos_pi_div_two,
          Real.sin_pi_div_two, mul_zero, mul_one, zero_add]
      have hexp : planeWaveIncident 1 (unitCircleParam φ) (planarPt 0 1) =
          Complex.exp ((Real.sin φ : ℂ) * Complex.I) := by
        rw [planeWaveIncident_def, hinner]
        congr 1; push_cast; ring
      rw [hbeam, hexp, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    simp_rw [RCLike.im_eq_complex_im, him_pt]
  have hx_mul_sin_nonneg : ∀ x : ℝ, |x| ≤ 1 → 0 ≤ x * Real.sin x := by
    intro x hx
    have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    rcases le_total 0 x with hx0 | hx0
    · have hx1 : x ≤ 1 := (abs_le.mp hx).2
      exact mul_nonneg hx0 (Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith))
    · have hx1 : -1 ≤ x := (abs_le.mp hx).1
      have hnx0 : 0 ≤ -x := neg_nonneg.mpr hx0
      have hsin : 0 ≤ Real.sin (-x) := Real.sin_nonneg_of_nonneg_of_le_pi hnx0 (by linarith)
      rw [Real.sin_neg] at hsin
      nlinarith
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  have hpos1 : 0 < ∫ φ in (-Real.pi)..Real.pi, Real.cos φ * Real.sin (Real.cos φ) := by
    refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) (by fun_prop)
      (fun φ _ ↦ hx_mul_sin_nonneg (Real.cos φ) (Real.abs_cos_le_one φ))
      ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simpa using hsin1_pos
  have hpos2 : 0 < ∫ φ in (-Real.pi)..Real.pi, Real.sin φ * Real.sin (Real.sin φ) := by
    refine intervalIntegral.integral_pos (by linarith [Real.pi_pos]) (by fun_prop)
      (fun φ _ ↦ hx_mul_sin_nonneg (Real.sin φ) (Real.abs_sin_le_one φ))
      ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simpa using hsin1_pos
  linarith [him_eq, hlhs_im, hrhs_im]

/-- **Counterexample to the literal conjugated discrete TSVD formulas**: for `D = 4`, `N = 1`
(satisfying `2 * N < D`), the smooth `2π`-periodic beam profile
`a(ψ) = e_{-1}(ψ) + (1 / 2) e_0(ψ) + (1 / 2) e_1(ψ)`, the single-mode target `g(φ) = e_1(φ)`, and
exact noiseless quadrature data `m(k, θ) = (2π / 4) ∑_{φ ∈ S_4} a(φ - θ) g(φ)`:
1. both `discreteBeamCoeff 4 a n` and `rawDiscreteBeamCoeff 4 a n` are nonzero for every
   `n ∈ {-1, 0, 1}` (so neither formula encounters division by zero);
2. `discreteTsvd 4 1 a m 0 (π / 2) = g (π / 2) = -i`;
3. `rawDiscreteTsvd 4 1 a m 0 (π / 2) = i ≠ g (π / 2)`. -/
theorem rawDiscreteTsvd_counterexample :
    let a : ℝ → ℂ := fun ψ ↦
      fourierModeFun (-1) ψ + (1 / 2 : ℂ) * fourierModeFun 0 ψ + (1 / 2 : ℂ) * fourierModeFun 1 ψ
    let g : ℝ → ℂ := fourierModeFun 1
    let m : ℝ × ℝ → ℂ := fun p ↦
      ((2 * Real.pi / (4 : ℝ) : ℝ) : ℂ) * ∑ φ ∈ angleGrid 4, a (φ - p.2) * g φ
    (∀ n ∈ Finset.Icc (-1 : ℤ) 1, discreteBeamCoeff 4 a n ≠ 0) ∧
      (∀ n ∈ Finset.Icc (-1 : ℤ) 1, rawDiscreteBeamCoeff 4 a n ≠ 0) ∧
      discreteTsvd 4 1 a m 0 (Real.pi / 2) = g (Real.pi / 2) ∧
      rawDiscreteTsvd 4 1 a m 0 (Real.pi / 2) ≠ g (Real.pi / 2) := by
  intro a g m
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ha_per : Function.Periodic a (2 * Real.pi) := fun ψ ↦ by
    dsimp only [a]
    rw [periodic_fourierModeFun (-1) ψ, periodic_fourierModeFun 0 ψ, periodic_fourierModeFun 1 ψ]
  have hbeam_val : ∀ n ∈ Finset.Icc (-1 : ℤ) 1,
      discreteBeamCoeff 4 a n =
        if n = 1 then (2 * Real.pi : ℂ) else (Real.pi : ℂ) := by
    intro n hn
    have hconj_eq : ∀ φ : ℝ, a φ * fourierModeFun n φ =
        (fourierModeFun (-1) φ * starRingEnd ℂ (fourierModeFun (-n) φ)) +
          (1 / 2 : ℂ) * (fourierModeFun 0 φ * starRingEnd ℂ (fourierModeFun (-n) φ)) +
          (1 / 2 : ℂ) * (fourierModeFun 1 φ * starRingEnd ℂ (fourierModeFun (-n) φ)) := fun φ ↦ by
      have hfn : fourierModeFun n φ = starRingEnd ℂ (fourierModeFun (-n) φ) := by
        rw [fourierModeFun_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
      dsimp only [a]
      rw [hfn]
      ring
    rw [discreteBeamCoeff_def, Finset.sum_congr rfl (fun φ _ ↦ hconj_eq φ)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.mem_Icc] at hn
    have hd1 : |(-n) - (-1)| < (4 : ℤ) := by rw [abs_lt]; omega
    have hd0 : |(-n) - 0| < (4 : ℤ) := by rw [abs_lt]; omega
    have hd2 : |(-n) - 1| < (4 : ℤ) := by rw [abs_lt]; omega
    rw [sum_angleGrid_fourierModeFun_mul_conj (by decide : 0 < 4) hd1,
      sum_angleGrid_fourierModeFun_mul_conj (by decide : 0 < 4) hd0,
      sum_angleGrid_fourierModeFun_mul_conj (by decide : 0 < 4) hd2]
    rcases (by omega : n = -1 ∨ n = 0 ∨ n = 1) with rfl | rfl | rfl
    · push_cast; ring
    · push_cast; ring
    · push_cast; ring
  have ha_nz : ∀ n ∈ Finset.Icc (-1 : ℤ) 1, discreteBeamCoeff 4 a n ≠ 0 := by
    intro n hn
    rw [hbeam_val n hn]
    split_ifs
    · exact mul_ne_zero two_ne_zero hpi
    · exact hpi
  have hraw_nz : ∀ n ∈ Finset.Icc (-1 : ℤ) 1, rawDiscreteBeamCoeff 4 a n ≠ 0 := by
    intro n hn
    rw [rawDiscreteBeamCoeff_eq_discreteBeamCoeff_neg]
    exact ha_nz (-n) (by rw [Finset.mem_Icc] at hn ⊢; omega)
  let c : ℤ → ℂ := fun n ↦ if n = 1 then 1 else 0
  have hg_sum : ∀ φ : ℝ, g φ = ∑ n ∈ Finset.Icc (-1 : ℤ) 1, c n * fourierModeFun n φ := by
    intro φ
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {(-1 : ℤ), 0, 1} := by decide
    rw [hIcc]
    simp [c, g]
  have hrec_pos : discreteTsvd 4 1 a m 0 (Real.pi / 2) = g (Real.pi / 2) :=
    discreteTsvd_exact_recovery (by decide : 0 < 4) (by decide : 2 * 1 < 4) ha_per ha_nz c hg_sum
      (fun θ _ ↦ rfl) (Real.pi / 2)
  have hrec_neg : discreteTsvd 4 1 a m 0 (-(Real.pi / 2)) = g (-(Real.pi / 2)) :=
    discreteTsvd_exact_recovery (by decide : 0 < 4) (by decide : 2 * 1 < 4) ha_per ha_nz c hg_sum
      (fun θ _ ↦ rfl) (-(Real.pi / 2))
  have hg_pos : g (Real.pi / 2) = -Complex.I := by
    dsimp only [g]
    rw [fourierModeFun_apply, show -Complex.I * ((1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
      (-(Real.pi / 2) : ℝ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp
  have hg_neg : g (-(Real.pi / 2)) = Complex.I := by
    dsimp only [g]
    rw [fourierModeFun_apply, show -Complex.I * ((1 : ℤ) : ℂ) * ((-(Real.pi / 2) : ℝ) : ℂ) =
      (Real.pi / 2 : ℝ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I]
    simp
  refine ⟨ha_nz, hraw_nz, hrec_pos, ?_⟩
  rw [rawDiscreteTsvd_eq_discreteTsvd_neg_angle, hrec_neg, hg_neg, hg_pos]
  intro hI
  have h1 := congr_arg Complex.im hI
  simp at h1
  linarith

end Counterexamples

end Papers.arxiv_2403_16835

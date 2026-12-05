module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15311.KuramotoGraph
public import Papers.arxiv_2402_15311.RadialCalculus
public import Papers.arxiv_2402_15311.TorusLift

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Random Geometric Graph Definitions on the Flat Torus

Formalizes the uniform probability measure `uniformTorusBoxMeasure` on $\Lambda_d = [0, 2\pi]^d$,
the torus random geometric graph neighborhood `rggNeighbors`, vertex degree `rggDegree`, kernel
edge weights `rggWeight`, the pseudo-periodic lattice extension `extendToLattice`, exact torus
ball probability under `uniformTorusBoxMeasure d`, and the conditional ball integral identity.

## Main declarations

- `uniformTorusBoxMeasure`, `volume_torusBox`, `isProbabilityMeasure_uniformTorusBoxMeasure`:
  uniform probability measure on $\Lambda_d = [0, 2\pi]^d$.
- `rggNeighbors`, `rggDegree`, `rggWeight`, `kuramotoField_rggWeight_eq`, `extendToLattice`,
  `eq_closestCopy_and_sin_extendToLattice`: random geometric graph neighborhoods, degrees,
  Kuramoto weights, and lattice extension identity.
- `torusBall`, `uniformTorusBoxMeasure_real_torusBall`,
  `setIntegral_torusBall_closestCopy`: exact torus ball probability and conditional ball integral
  change-of-variables over $\Lambda_d$.

## Source correspondence (`main_black.tex`)

- Lines 267--335: `uniformTorusBoxMeasure`, `rggNeighbors`,
  `rggDegree`, `rggWeight`, `kuramotoField_rggWeight_eq`, `extendToLattice`,
  `eq_closestCopy_and_sin_extendToLattice`.
- Lines 460--464: `torusBall`, `uniformTorusBoxMeasure_real_torusBall`.
- Lines 1025--1038: `setIntegral_torusBall_closestCopy`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2402_15311

/-! ### Uniform probability measure on $\Lambda_d = [0, 2\pi]^d$ -/

section UniformMeasure

/-- Uniform probability measure on the fundamental box $\Lambda_d = [0, 2\pi]^d$. -/
noncomputable def uniformTorusBoxMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ • MeasureTheory.volume.restrict (torusBox d)

/-- Definitional expansion of `uniformTorusBoxMeasure`. -/
theorem uniformTorusBoxMeasure_def (d : ℕ) :
    uniformTorusBoxMeasure d =
      (ENNReal.ofReal ((2 * Real.pi) ^ d))⁻¹ • MeasureTheory.volume.restrict (torusBox d) :=
  rfl

/-- The Borel measurable set $\Lambda_d = [0, 2\pi]^d$ is Borel measurable. -/
theorem measurableSet_torusBox (d : ℕ) : MeasurableSet (torusBox d) :=
  (isCompact_torusBox d).measurableSet

/-- Lebesgue volume of $\Lambda_d = [0, 2\pi]^d$ equals `ENNReal.ofReal ((2 * π) ^ d)`. -/
theorem volume_torusBox (d : ℕ) :
    MeasureTheory.volume (torusBox d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hem : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have himg : e ⁻¹' Set.Icc (0 : Fin d → ℝ) (fun _ ↦ 2 * Real.pi) = torusBox d := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply, mem_torusBox_iff]
    exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  rw [← himg, hem.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_fin]
  have hnn : 0 ≤ (2 * Real.pi) := Real.two_pi_pos.le
  clear himg hem e
  induction d with
  | zero => rw [pow_zero, pow_zero, ENNReal.ofReal_one]
  | succ k ih => rw [pow_succ, pow_succ, ih, ENNReal.ofReal_mul (pow_nonneg hnn k)]

/-- `uniformTorusBoxMeasure d` is a probability measure for every dimension `d : ℕ`. -/
theorem isProbabilityMeasure_uniformTorusBoxMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformTorusBoxMeasure d) := by
  refine ⟨?_⟩
  rw [uniformTorusBoxMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    volume_torusBox]
  have hpos : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top

end UniformMeasure

/-! ### Random geometric graph on the flat torus and lattice extension -/

section RandomGeometricGraph

/-- Neighborhood $\mathcal{N}(i) = \{j \neq i : d_{\mathbb{T}^d}(q(x_i), q(x_j)) < \varepsilon\}$
in the torus random geometric graph. -/
noncomputable def rggNeighbors {n d : ℕ} (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : Finset (Fin n) :=
  let _ : DecidablePred (fun j : Fin n ↦
      j ≠ i ∧ dist (torusQuot d (x i)) (torusQuot d (x j)) < ε) :=
    Classical.decPred _
  Finset.univ.filter fun j ↦ j ≠ i ∧ dist (torusQuot d (x i)) (torusQuot d (x j)) < ε

/-- Definitional expansion of `rggNeighbors`. -/
theorem rggNeighbors_def {n d : ℕ} (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) :
    rggNeighbors ε x i =
      @Finset.filter (Fin n) (fun j ↦ j ≠ i ∧ dist (torusQuot d (x i)) (torusQuot d (x j)) < ε)
        (Classical.decPred _) Finset.univ :=
  rfl

@[simp]
theorem mem_rggNeighbors_iff {n d : ℕ} {ε : ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    {i j : Fin n} :
    j ∈ rggNeighbors ε x i ↔ j ≠ i ∧ dist (torusQuot d (x i)) (torusQuot d (x j)) < ε := by
  simp [rggNeighbors]

/-- Degree $N_i = |\mathcal{N}(i)|$ of vertex `i` in the torus random geometric graph. -/
noncomputable def rggDegree {n d : ℕ} (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) : ℕ :=
  (rggNeighbors ε x i).card

/-- Definitional expansion of `rggDegree`. -/
theorem rggDegree_def {n d : ℕ} (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    rggDegree ε x i = (rggNeighbors ε x i).card :=
  rfl

/-- Normalized Kuramoto edge weight $(\varepsilon^2 N_i)^{-1} K(\varepsilon^{-1}(x^i_j - x_i))$
(set to `0` on the diagonal `j = i` or when `N_i = 0`). -/
noncomputable def rggWeight {n d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) : ℝ :=
  if j = i ∨ rggDegree ε x i = 0 then 0
  else (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ * K (ε⁻¹ • (closestCopy (x i) (x j) - x i))

/-- Definitional expansion of `rggWeight`. -/
theorem rggWeight_def {n d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    rggWeight K ε x i j =
      if j = i ∨ rggDegree ε x i = 0 then 0
      else (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ * K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) :=
  rfl

/-- Evaluating `kuramotoField` at `rggWeight K ε x` reduces to a sum over `rggNeighbors ε x i`
whenever every point `x j` avoids the exact boundary sphere `dist (torusQuot d (x i)) · = ε`. -/
theorem kuramotoField_rggWeight_eq_of_dist_ne {n d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : Fin n → ℝ) (i : Fin n)
    (h_ne : ∀ j : Fin n, dist (torusQuot d (x i)) (torusQuot d (x j)) ≠ ε) :
    kuramotoField (rggWeight K ε x) u i =
      (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ *
        ∑ j ∈ rggNeighbors ε x i,
          Real.sin (u j - u i) * K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) := by
  rw [kuramotoField_apply, Finset.mul_sum]
  by_cases hdeg : rggDegree ε x i = 0
  · have hempty : rggNeighbors ε x i = ∅ := Finset.card_eq_zero.mp hdeg
    rw [hempty, Finset.sum_empty]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [rggWeight_def, hdeg]
  · rw [← Finset.sum_subset (Finset.subset_univ (rggNeighbors ε x i))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (mem_rggNeighbors_iff.mp hj).1
      rw [rggWeight_def, ite_eq_right_iff.mpr]
      · ring
      · intro hor; exact absurd hor (not_or.mpr ⟨hne, hdeg⟩)
    · intro j _ hj_not
      by_cases hji : j = i
      · simp [rggWeight_def, hji]
      · have hgt : ε < dist (torusQuot d (x i)) (torusQuot d (x j)) := by
          have hle : ε ≤ dist (torusQuot d (x i)) (torusQuot d (x j)) := by
            by_contra hlt
            exact hj_not (mem_rggNeighbors_iff.mpr ⟨hji, not_le.mp hlt⟩)
          exact lt_of_le_of_ne hle (h_ne j).symm
        have hnorm : 1 < ‖ε⁻¹ • (closestCopy (x i) (x j) - x i)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), norm_sub_rev,
            norm_sub_closestCopy_eq_dist]
          exact (one_lt_inv_mul₀ hε).mpr (by simpa using hgt)
        have hW0 : rggWeight K ε x i j = 0 := by
          rw [rggWeight_def, ite_eq_left_iff]
          intro _
          rw [hK.eq_zero_of_one_lt_norm hnorm, mul_zero]
        rw [hW0, zero_mul]

/-- Evaluating `kuramotoField` at `rggWeight K ε x` restricts to the neighbor set
`rggNeighbors ε x i` whenever `K` vanishes on the unit sphere `‖z‖ = 1`. -/
theorem kuramotoField_rggWeight_eq {n d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    (h_sphere : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ = 1 → K z = 0)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (u : Fin n → ℝ) (i : Fin n) :
    kuramotoField (rggWeight K ε x) u i =
      (ε ^ 2 * (rggDegree ε x i : ℝ))⁻¹ *
        ∑ j ∈ rggNeighbors ε x i,
          Real.sin (u j - u i) * K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) := by
  rw [kuramotoField_apply, Finset.mul_sum]
  by_cases hdeg : rggDegree ε x i = 0
  · have hempty : rggNeighbors ε x i = ∅ := Finset.card_eq_zero.mp hdeg
    rw [hempty, Finset.sum_empty]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [rggWeight_def, hdeg]
  · rw [← Finset.sum_subset (Finset.subset_univ (rggNeighbors ε x i))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (mem_rggNeighbors_iff.mp hj).1
      rw [rggWeight_def, ite_eq_right_iff.mpr]
      · ring
      · intro hor; exact absurd hor (not_or.mpr ⟨hne, hdeg⟩)
    · intro j _ hj_not
      by_cases hji : j = i
      · simp [rggWeight_def, hji]
      · have hge : ε ≤ dist (torusQuot d (x i)) (torusQuot d (x j)) := by
          by_contra hlt
          exact hj_not (mem_rggNeighbors_iff.mpr ⟨hji, not_le.mp hlt⟩)
        have hnorm : 1 ≤ ‖ε⁻¹ • (closestCopy (x i) (x j) - x i)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), norm_sub_rev,
            norm_sub_closestCopy_eq_dist]
          exact (one_le_inv_mul₀ hε).mpr hge
        have hK0 : K (ε⁻¹ • (closestCopy (x i) (x j) - x i)) = 0 := by
          rcases hnorm.eq_or_lt with h1 | h1
          · exact h_sphere _ h1.symm
          · exact hK.eq_zero_of_one_lt_norm h1
        have hW0 : rggWeight K ε x i j = 0 := by
          rw [rggWeight_def, ite_eq_left_iff]
          intro _
          rw [hK0, mul_zero]
        rw [hW0, zero_mul]

/-- Pseudo-periodic lattice extension of node values `u : Fin n → ℝ` with winding vector
`k : Fin d → ℤ` to periodic copies indexed by `(j, m) : Fin n × (Fin d → ℤ)`
(`rmk:km-extension`). -/
noncomputable def extendToLattice {n d : ℕ} (u : Fin n → ℝ) (k : Fin d → ℤ) (j : Fin n)
    (m : Fin d → ℤ) : ℝ :=
  u j + 2 * Real.pi * ∑ ℓ : Fin d, (k ℓ : ℝ) * (m ℓ : ℝ)

/-- Definitional expansion of `extendToLattice`. -/
theorem extendToLattice_def {n d : ℕ} (u : Fin n → ℝ) (k : Fin d → ℤ) (j : Fin n)
    (m : Fin d → ℤ) :
    extendToLattice u k j m = u j + 2 * Real.pi * ∑ ℓ : Fin d, (k ℓ : ℝ) * (m ℓ : ℝ) :=
  rfl

@[simp]
theorem extendToLattice_zero {n d : ℕ} (u : Fin n → ℝ) (k : Fin d → ℤ) (j : Fin n) :
    extendToLattice u k j 0 = u j := by
  simp [extendToLattice_def]

/-- Lattice-extension identity (`rmk:km-extension`): for any `0 < ε < 1`,
if a periodic copy `y = x j + periodShift m` satisfies `‖y - x i‖ < ε`, then `y` is the unique
closest periodic copy `closestCopy (x i) (x j)` and
`Real.sin (extendToLattice u k j m - u i) = Real.sin (u j - u i)`. -/
theorem eq_closestCopy_and_sin_extendToLattice {n d : ℕ} {ε : ℝ} (_hε : 0 < ε) (hε1 : ε < 1)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (u : Fin n → ℝ) (k : Fin d → ℤ)
    {i j : Fin n} {m : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)}
    (hy : y = x j + periodShift m) (hdist : ‖y - x i‖ < ε) :
    y = closestCopy (x i) (x j) ∧
      Real.sin (extendToLattice u k j m - u i) = Real.sin (u j - u i) := by
  have hpi : ‖x j + periodShift m - x i‖ < Real.pi := by
    have hlt_pi : ε < Real.pi := hε1.trans (by linarith [Real.two_le_pi])
    exact (hy ▸ hdist).trans hlt_pi
  refine ⟨hy.trans (closestCopy_unique_of_lt_pi hpi), ?_⟩
  have hdiff : extendToLattice u k j m - u i =
      (u j - u i) + ((∑ ℓ : Fin d, k ℓ * m ℓ : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [extendToLattice_def, Int.cast_sum, Int.cast_mul]
    ring
  rw [hdiff, Real.sin_add_int_mul_two_pi]

end RandomGeometricGraph

/-! ### Exact torus ball probability and conditional ball integral identity -/

section TorusBallMeasure

/-- The torus $\varepsilon$-ball around $x_0 \in \mathbb{R}^d$:
`{y : EuclideanSpace ℝ (Fin d) | dist (torusQuot d x₀) (torusQuot d y) < ε}`. -/
def torusBall (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | dist (torusQuot d x₀) (torusQuot d y) < ε}

/-- Definitional expansion of `torusBall`. -/
theorem torusBall_def (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    torusBall d x₀ ε = {y | dist (torusQuot d x₀) (torusQuot d y) < ε} :=
  rfl

/-- `torusBall d x₀ ε` is open (hence Borel measurable) in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_torusBall (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    IsOpen (torusBall d x₀ ε) := by
  have hpre : torusBall d x₀ ε = torusQuot d ⁻¹' Metric.ball (torusQuot d x₀) ε := by
    ext y
    simp only [torusBall_def, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_comm]
  rw [hpre]
  exact Metric.isOpen_ball.preimage (continuous_torusQuot d)

/-- `torusBall d x₀ ε` is Borel measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_torusBall (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    MeasurableSet (torusBall d x₀ ε) :=
  (isOpen_torusBall d x₀ ε).measurableSet

private noncomputable def smallShifts (d : ℕ) : Finset (Fin d → ℤ) :=
  let _ : Fintype ({-1, 0, 1} : Finset ℤ) := inferInstance
  (Fintype.piFinset fun _ : Fin d ↦ ({-1, 0, 1} : Finset ℤ))

private lemma mem_smallShifts_iff {d : ℕ} {m : Fin d → ℤ} :
    m ∈ smallShifts d ↔ ∀ ℓ : Fin d, m ℓ = -1 ∨ m ℓ = 0 ∨ m ℓ = 1 := by
  simp [smallShifts, Fintype.mem_piFinset]

private lemma shift_mem_smallShifts_of_ball {d : ℕ} {x₀ y : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ torusBox d) (hy : y ∈ torusBox d) {ε : ℝ} (hε1 : ε < 1) {m : Fin d → ℤ}
    (hm : y + periodShift m ∈ Metric.ball x₀ ε) : m ∈ smallShifts d := by
  rw [Metric.mem_ball, dist_eq_norm] at hm
  rw [mem_smallShifts_iff]
  intro ℓ
  have hcoord : |y ℓ + 2 * Real.pi * (m ℓ : ℝ) - x₀ ℓ| < ε := by
    have hc := PiLp.norm_apply_le (y + periodShift m - x₀) ℓ
    rw [PiLp.sub_apply, PiLp.add_apply, periodShift_apply, Real.norm_eq_abs] at hc
    exact hc.trans_lt hm
  have hx₀ℓ := (mem_torusBox_iff.mp hx₀) ℓ
  have hyℓ := (mem_torusBox_iff.mp hy) ℓ
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hlt1 : ε < 2 * Real.pi := by linarith
  have hlow : (-2 : ℝ) < m ℓ := by
    by_contra hle
    push Not at hle
    have : 2 * Real.pi * (m ℓ : ℝ) ≤ -(4 * Real.pi) := by nlinarith
    rw [abs_lt] at hcoord
    linarith
  have hhigh : (m ℓ : ℝ) < 2 := by
    by_contra hge
    push Not at hge
    have : 4 * Real.pi ≤ 2 * Real.pi * (m ℓ : ℝ) := by nlinarith
    rw [abs_lt] at hcoord
    linarith
  have hm_lt : m ℓ < 2 := by exact_mod_cast hhigh
  have hm_gt : -2 < m ℓ := by exact_mod_cast hlow
  omega

private lemma torusBox_inter_torusBall_eq_biUnion {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ torusBox d) {ε : ℝ} (_hε : 0 < ε) (hε1 : ε < 1) :
    torusBox d ∩ torusBall d x₀ ε =
      ⋃ m ∈ smallShifts d,
        {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} := by
  ext y
  simp only [mem_inter_iff, torusBall_def, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hy_box, hdist⟩
    have hcopy_ball : closestCopy x₀ y ∈ Metric.ball x₀ ε := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, norm_sub_closestCopy_eq_dist]
      exact hdist
    obtain ⟨m, hm⟩ := closestCopy_sub_eq_periodShift x₀ y
    have hcopy_eq : y + periodShift m = closestCopy x₀ y := by rw [← hm, add_sub_cancel]
    have hball : y + periodShift m ∈ Metric.ball x₀ ε := hcopy_eq ▸ hcopy_ball
    exact ⟨m, shift_mem_smallShifts_of_ball hx₀ hy_box hε1 hball, hy_box, hball⟩
  · rintro ⟨m, _, hy_box, hball⟩
    refine ⟨hy_box, ?_⟩
    have hle := dist_torusQuot_le_norm_sub d x₀ (y + periodShift m)
    rw [torusQuot_add_period] at hle
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hball
    exact hle.trans_lt hball

private lemma pairwiseDisjoint_shift_ball {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε1 : ε < 1) :
    Set.Pairwise (smallShifts d : Set (Fin d → ℤ))
      (Disjoint on fun m ↦ {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε}) := by
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, Set.disjoint_iff]
  rintro y ⟨⟨_, hy₁⟩, ⟨_, hy₂⟩⟩
  have hpi : ε ≤ Real.pi := hε1.le.trans (by linarith [Real.two_le_pi])
  exact hne (periodShift_eq_of_mem_ball hpi hy₁ hy₂)

private lemma biUnion_shift_torusBox_eq_ball {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ torusBox d) {ε : ℝ} (hε1 : ε < 1) :
    (⋃ m ∈ smallShifts d, (fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) =
      Metric.ball x₀ ε := by
  refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ inter_subset_right) ?_
  intro z hz
  have hz_ball : ‖z - x₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have hz_enlarged : ∀ ℓ : Fin d, z ℓ ∈ Set.Ioo (-1 : ℝ) (2 * Real.pi + 1) := fun ℓ ↦ by
    have hcoord : |z ℓ - x₀ ℓ| < ε := by
      have hc := PiLp.norm_apply_le (z - x₀) ℓ
      rw [PiLp.sub_apply, Real.norm_eq_abs] at hc
      exact hc.trans_lt hz_ball
    have hx₀ℓ := (mem_torusBox_iff.mp hx₀) ℓ
    rw [abs_lt] at hcoord
    exact ⟨by linarith, by linarith⟩
  let m : Fin d → ℤ := fun ℓ ↦
    if z ℓ < 0 then -1 else if 2 * Real.pi < z ℓ then 1 else 0
  have hm_small : m ∈ smallShifts d := by
    rw [mem_smallShifts_iff]
    intro ℓ
    dsimp [m]
    split_ifs <;> simp
  have hz_box : z - periodShift m ∈ torusBox d := by
    rw [mem_torusBox_iff]
    intro ℓ
    have hzℓ := hz_enlarged ℓ
    simp only [PiLp.sub_apply, periodShift_apply, m]
    split_ifs with hlt hgt
    · have h1 : z ℓ - 2 * Real.pi * ((-1 : ℤ) : ℝ) = z ℓ + 2 * Real.pi := by push_cast; ring
      rw [h1]
      constructor <;> linarith [Real.two_pi_pos, Real.two_le_pi, hzℓ.1]
    · have h1 : z ℓ - 2 * Real.pi * ((1 : ℤ) : ℝ) = z ℓ - 2 * Real.pi := by push_cast; ring
      rw [h1]
      constructor <;> linarith [Real.two_pi_pos, Real.two_le_pi, hzℓ.2]
    · push Not at hlt hgt
      have h1 : z ℓ - 2 * Real.pi * ((0 : ℤ) : ℝ) = z ℓ := by push_cast; ring
      rw [h1]
      exact ⟨hlt, hgt⟩
  exact mem_iUnion₂.mpr ⟨m, hm_small, hz_box, hz⟩

private lemma measure_coord_eq_zero {d : ℕ} (ℓ : Fin d) (c : ℝ) :
    MeasureTheory.volume {z : EuclideanSpace ℝ (Fin d) | z ℓ = c} = 0 := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hem : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : {z : EuclideanSpace ℝ (Fin d) | z ℓ = c} =
      e ⁻¹' {w : Fin d → ℝ | w ℓ = c} := rfl
  have hmeas : MeasurableSet {w : Fin d → ℝ | w ℓ = c} :=
    (MeasurableSet.singleton c).preimage (measurable_pi_apply ℓ)
  rw [hpre, hem.measure_preimage hmeas.nullMeasurableSet]
  exact Measure.pi_hyperplane (fun _ : Fin d ↦ (volume : Measure ℝ)) ℓ c

private lemma aedisjoint_preimage_torusBox {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Set.Pairwise (smallShifts d : Set (Fin d → ℤ))
      (AEDisjoint volume on
        fun m ↦ (fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) := by
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, AEDisjoint]
  have hex : ∃ ℓ : Fin d, m₁ ℓ ≠ m₂ ℓ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨ℓ, hℓ⟩
  have hsub : ((fun z ↦ z - periodShift m₁) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) ∩
      ((fun z ↦ z - periodShift m₂) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) ⊆
      ⋃ k ∈ ({m₁ ℓ, m₂ ℓ, m₁ ℓ + 1, m₂ ℓ + 1} : Finset ℤ),
        {z : EuclideanSpace ℝ (Fin d) | z ℓ = 2 * Real.pi * (k : ℝ)} := by
    rintro z ⟨⟨hz₁, _⟩, ⟨hz₂, _⟩⟩
    have hb₁ := (mem_torusBox_iff.mp hz₁) ℓ
    have hb₂ := (mem_torusBox_iff.mp hz₂) ℓ
    simp only [PiLp.sub_apply, periodShift_apply] at hb₁ hb₂
    have hm_ord : m₁ ℓ + 1 ≤ m₂ ℓ ∨ m₂ ℓ + 1 ≤ m₁ ℓ := by omega
    rw [mem_iUnion₂]
    rcases hm_ord with h12 | h21
    · have hge : (m₁ ℓ + 1 : ℝ) ≤ (m₂ ℓ : ℝ) := by exact_mod_cast h12
      have hmul : 2 * Real.pi * ((m₁ ℓ + 1 : ℤ) : ℝ) ≤ 2 * Real.pi * (m₂ ℓ : ℝ) := by
        push_cast; nlinarith [Real.two_pi_pos]
      have hz_eq : z ℓ = 2 * Real.pi * ((m₁ ℓ + 1 : ℤ) : ℝ) := by
        push_cast at hmul ⊢; linarith
      exact ⟨m₁ ℓ + 1, by simp, hz_eq⟩
    · have hge : (m₂ ℓ + 1 : ℝ) ≤ (m₁ ℓ : ℝ) := by exact_mod_cast h21
      have hmul : 2 * Real.pi * ((m₂ ℓ + 1 : ℤ) : ℝ) ≤ 2 * Real.pi * (m₁ ℓ : ℝ) := by
        push_cast; nlinarith [Real.two_pi_pos]
      have hz_eq : z ℓ = 2 * Real.pi * ((m₂ ℓ + 1 : ℤ) : ℝ) := by
        push_cast at hmul ⊢; linarith
      exact ⟨m₂ ℓ + 1, by simp, hz_eq⟩
  refine measure_mono_null hsub ?_
  have hfin : (⋃ k ∈ ({m₁ ℓ, m₂ ℓ, m₁ ℓ + 1, m₂ ℓ + 1} : Finset ℤ),
      {z : EuclideanSpace ℝ (Fin d) | z ℓ = 2 * Real.pi * (k : ℝ)}) =
      ⋃ k : ({m₁ ℓ, m₂ ℓ, m₁ ℓ + 1, m₂ ℓ + 1} : Finset ℤ),
        {z : EuclideanSpace ℝ (Fin d) | z ℓ = 2 * Real.pi * (k.1 : ℝ)} := by
    ext z; simp
  rw [hfin]
  exact measure_iUnion_null fun k ↦ measure_coord_eq_zero ℓ (2 * Real.pi * (k.1 : ℝ))

private lemma measurableSet_preimage_torusBox_ball {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (m : Fin d → ℤ) :
    MeasurableSet ((fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) :=
  ((measurableSet_torusBox d).preimage (measurable_id.sub_const _)).inter measurableSet_ball

private lemma measurableSet_shift_piece {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (m : Fin d → ℤ) :
    MeasurableSet {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} := by
  have heq : {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} =
      torusBox d ∩ (fun y ↦ y + periodShift m) ⁻¹' Metric.ball x₀ ε := by
    ext y; rfl
  rw [heq]
  exact (measurableSet_torusBox d).inter (measurableSet_ball.preimage (measurable_id.add_const _))

/-- Exact Lebesgue volume of `torusBox d ∩ torusBall d x₀ ε` equals `volume (Metric.ball x₀ ε)`
when `x₀ ∈ torusBox d` and `0 < ε < 1`. -/
theorem volume_torusBox_inter_torusBall {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ torusBox d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    MeasureTheory.volume (torusBox d ∩ torusBall d x₀ ε) =
      MeasureTheory.volume (Metric.ball x₀ ε) := by
  rw [torusBox_inter_torusBall_eq_biUnion hx₀ hε hε1]
  have hmeas₁ : ∀ m ∈ smallShifts d,
      MeasurableSet {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} := fun m _ ↦
    measurableSet_shift_piece x₀ ε m
  rw [measure_biUnion_finset (pairwiseDisjoint_shift_ball x₀ hε1) hmeas₁]
  have hterm : ∀ m : Fin d → ℤ,
      volume {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} =
        volume ((fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) := by
    intro m
    have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y + periodShift m)
        volume volume := measurePreserving_add_right volume (periodShift m)
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ y + periodShift m) ⁻¹'
          ((fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) =
        {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} := by
      ext y; simp [mem_inter_iff]
    rw [← hpre, hmp.measure_preimage
      (measurableSet_preimage_torusBox_ball x₀ ε m).nullMeasurableSet]
  simp_rw [hterm]
  have hbi : (⋃ m ∈ smallShifts d,
      (fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) = Metric.ball x₀ ε :=
    biUnion_shift_torusBox_eq_ball hx₀ hε1
  rw [← measure_biUnion_finset₀ (aedisjoint_preimage_torusBox x₀ ε)
    (fun m _ ↦ (measurableSet_preimage_torusBox_ball x₀ ε m).nullMeasurableSet)]
  exact congrArg volume hbi

/-- Exact probability of the torus $\varepsilon$-ball around $x_0 \in \Lambda_d$ under
`uniformTorusBoxMeasure d` for `0 < ε < 1`:
`(uniformTorusBoxMeasure d).real (torusBall d x₀ ε) = unitBallVolume d * ε ^ d / (2 * π) ^ d`. -/
theorem uniformTorusBoxMeasure_real_torusBall {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ torusBox d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (uniformTorusBoxMeasure d).real (torusBall d x₀ ε) =
      unitBallVolume d * ε ^ d / (2 * Real.pi) ^ d := by
  rw [uniformTorusBoxMeasure_def, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply (measurableSet_torusBall d x₀ ε), inter_comm,
    measureReal_def, volume_torusBox_inter_torusBall hx₀ hε hε1, ← measureReal_def,
    volumeReal_ball x₀ hε]
  have hpos : 0 < (2 * Real.pi) ^ d := pow_pos Real.two_pi_pos d
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le]
  ring

/-- Conditional ball integral identity: for `x₀ ∈ torusBox d`, `0 < ε < 1`, and any bounded
measurable `f : EuclideanSpace ℝ (Fin d) → ℝ`,
`∫ y in torusBox d ∩ torusBall d x₀ ε, f (closestCopy x₀ y) = ∫ z in Metric.ball x₀ ε, f z`. -/
theorem setIntegral_torusBall_closestCopy {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ torusBox d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {M : ℝ} (hf_bdd : ∀ z ∈ Metric.ball x₀ ε, |f z| ≤ M) :
    (∫ y in torusBox d ∩ torusBall d x₀ ε, f (closestCopy x₀ y)) =
      ∫ z in Metric.ball x₀ ε, f z := by
  have hpi : ε < Real.pi := hε1.trans (by linarith [Real.two_le_pi])
  have hf_int_ball : IntegrableOn f (Metric.ball x₀ ε) volume := by
    refine IntegrableOn.of_bound measure_ball_lt_top hf_meas.aestronglyMeasurable M ?_
    exact (ae_restrict_mem measurableSet_ball).mono fun z hz ↦ by
      rw [Real.norm_eq_abs]; exact hf_bdd z hz
  have hf_int_piece : ∀ m ∈ smallShifts d,
      IntegrableOn f ((fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) volume :=
    fun m _ ↦ hf_int_ball.mono_set inter_subset_right
  have hf_int_shift : ∀ m ∈ smallShifts d,
      IntegrableOn (fun y ↦ f (closestCopy x₀ y))
        {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} volume := by
    intro m hm
    have heq : EqOn (fun y ↦ f (closestCopy x₀ y)) (fun y ↦ f (y + periodShift m))
        {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} := fun y hy ↦ by
      have hball : ‖y + periodShift m - x₀‖ < Real.pi := by
        have hlt : ‖y + periodShift m - x₀‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy.2
        exact hlt.trans hpi
      dsimp only
      rw [closestCopy_unique_of_lt_pi hball]
    have hmeas_piece := measurableSet_shift_piece x₀ ε m
    refine (IntegrableOn.congr_fun ?_ heq.symm hmeas_piece)
    have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y + periodShift m)
        volume volume := measurePreserving_add_right volume (periodShift m)
    let e_shift : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
      Homeomorph.toMeasurableEquiv (Homeomorph.addRight (periodShift m))
    have he_mp : MeasurePreserving e_shift volume volume := hmp
    have hpre : e_shift ⁻¹' ((fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) =
        {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} := by
      ext y; simp [e_shift, mem_inter_iff]
    rw [← hpre]
    exact (he_mp.integrableOn_comp_preimage e_shift.measurableEmbedding).mpr (hf_int_piece m hm)
  rw [torusBox_inter_torusBall_eq_biUnion hx₀ hε hε1]
  rw [integral_biUnion_finset (smallShifts d)
    (fun m _ ↦ measurableSet_shift_piece x₀ ε m)
    (pairwiseDisjoint_shift_ball x₀ hε1) hf_int_shift]
  have hpiece : ∀ m ∈ smallShifts d,
      (∫ y in {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε}, f (closestCopy x₀ y)) =
        ∫ z in (fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε, f z := by
    intro m _
    have hmeas_piece := measurableSet_shift_piece x₀ ε m
    have heq : EqOn (fun y ↦ f (closestCopy x₀ y)) (fun y ↦ f (y + periodShift m))
        {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} := fun y hy ↦ by
      have hball : ‖y + periodShift m - x₀‖ < Real.pi := by
        have hlt : ‖y + periodShift m - x₀‖ < ε := by
          simpa [Metric.mem_ball, dist_eq_norm] using hy.2
        exact hlt.trans hpi
      dsimp only
      rw [closestCopy_unique_of_lt_pi hball]
    rw [setIntegral_congr_fun hmeas_piece heq]
    have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ y + periodShift m)
        volume volume := measurePreserving_add_right volume (periodShift m)
    let e_shift : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
      Homeomorph.toMeasurableEquiv (Homeomorph.addRight (periodShift m))
    have he_mp : MeasurePreserving e_shift volume volume := hmp
    have he_pre : e_shift ⁻¹' ((fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) =
        {y ∈ torusBox d | y + periodShift m ∈ Metric.ball x₀ ε} := by
      ext y; simp [e_shift, mem_inter_iff]
    rw [← he_pre]
    have hmap : ∫ z in (fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε, f z =
        ∫ y in e_shift ⁻¹' ((fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε),
          f (e_shift y) := by
      rw [← setIntegral_map_equiv e_shift f, he_mp.map_eq]
    exact hmap.symm
  rw [Finset.sum_congr rfl hpiece]
  have hbi : (⋃ m ∈ smallShifts d,
      (fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) = Metric.ball x₀ ε :=
    biUnion_shift_torusBox_eq_ball hx₀ hε1
  have hf_int_union : IntegrableOn f (⋃ m ∈ smallShifts d,
      (fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε) volume := by
    rw [hbi]
    exact hf_int_ball
  have hsum_int :
      (∑ m ∈ smallShifts d,
          ∫ z in (fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε, f z) =
        ∫ z in ⋃ m ∈ smallShifts d,
          (fun z ↦ z - periodShift m) ⁻¹' torusBox d ∩ Metric.ball x₀ ε, f z := by
    symm
    exact TauCeti.MeasureTheory.integral_biUnion_finset₀ (smallShifts d)
      (aedisjoint_preimage_torusBox x₀ ε)
      (fun m _ ↦ (measurableSet_preimage_torusBox_ball x₀ ε m).nullMeasurableSet)
      hf_int_union
  rw [hsum_int, hbi]

end TorusBallMeasure

end Papers.arxiv_2402_15311


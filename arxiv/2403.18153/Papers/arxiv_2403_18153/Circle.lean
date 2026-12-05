/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Aldous, Madelyn Cruz, Shi Feng,
   "Markov chains and mappings of distributions on compact spaces II: Numerics and Conjectures",
   arXiv:2403.18153, https://arxiv.org/abs/2403.18153. Copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2403_18153.SymmetryFixedPoints

import Mathlib.MeasureTheory.Group.AddCircle

/-!
# Unit Circle Fixed Points, Rotational Symmetry, and Slant Density

Formalizes the unit-circle distributions and symmetry properties for the $j$-th nearest sample
stationary map `Papers.arxiv_2403_18153.nearestStationary` on `AddCircle (1 : ℝ)`. All results
are proved under the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_18153.circleUniformProb`,
  `Papers.arxiv_2403_18153.nearestStationary_circleUniformProb`: the uniform (Haar) probability
  measure on `AddCircle (1 : ℝ)` and its invariance under $\pi_{j,k}$.
* `Papers.arxiv_2403_18153.circlePolygonProb`,
  `Papers.arxiv_2403_18153.isProbabilityMeasure_circlePolygonProb`,
  `Papers.arxiv_2403_18153.circlePolygonProb_map_rot`,
  `Papers.arxiv_2403_18153.nearestStationary_circlePolygonProb`: the uniform distribution on
  $\nu$ equally spaced points on `AddCircle (1 : ℝ)`, its invariance under $1/\nu$ rotation, and
  its invariance under $\pi_{j,k}$.
* `Papers.arxiv_2403_18153.iterate_circle_rotation_symm`,
  `Papers.arxiv_2403_18153.tendsto_circle_rotation_symm`: persistence of $1/\nu$ rotational
  symmetry along iterates of `nearestStationary` and in any weak limit.
* `Papers.arxiv_2403_18153.circleSlantDensity`,
  `Papers.arxiv_2403_18153.circleSlantProb`,
  `Papers.arxiv_2403_18153.circleSlantProb_ne_circleUniformProb`: the discontinuous initial
  density $f(t) = t + 1/2$ on $[0, 1)$, its induced probability measure on `AddCircle (1 : ℝ)`,
  and its non-equality with `circleUniformProb`.

## Source correspondence

* `mappings_long.tex` (`arXiv:2403.18153`), Section 8
  (`\label{sec:circle}`, lines 1188–1261), eq. `\label{disc-density}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18153

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

section CircleUniformAndPolygon

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (t : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ t, μ i) A = ∑ i ∈ t, μ i A := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih => simp [Finset.sum_insert has, ih]

/-- The uniform (Haar) probability measure on the unit circle `AddCircle (1 : ℝ)`. -/
def circleUniformProb : ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  ⟨AddCircle.haarAddCircle, inferInstance⟩

/-- Definitional unfolding of `circleUniformProb`. -/
theorem circleUniformProb_def :
    circleUniformProb = ⟨AddCircle.haarAddCircle, inferInstance⟩ := by rfl

/-- Underlying measure of `circleUniformProb`. -/
@[simp]
theorem coe_circleUniformProb :
    (circleUniformProb : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by rfl

/-- The uniform probability measure on `AddCircle (1 : ℝ)` is a fixed point of $\pi_{j,k}$. -/
theorem nearestStationary_circleUniformProb (j k : ℕ) :
    nearestStationary circleUniformProb j k = circleUniformProb := by
  have : Measure.IsAddHaarMeasure (circleUniformProb : Measure (AddCircle (1 : ℝ))) := by
    rw [coe_circleUniformProb]
    infer_instance
  exact nearestStationary_addHaar (fun g ↦ isometry_add_left g) circleUniformProb j k

private lemma circlePolygonPoints_inj {ν : ℕ} (hν : 0 < ν) :
    Function.Injective fun m : Fin ν ↦ (((m : ℝ) / ν : ℝ) : AddCircle (1 : ℝ)) := by
  intro m₁ m₂ hm
  have hνr : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
  have hm₁ : ((m₁ : ℝ) / ν) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hνr]; exact_mod_cast m₁.isLt⟩
  have hm₂ : ((m₂ : ℝ) / ν) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hνr]; exact_mod_cast m₂.isLt⟩
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico hm₁ hm₂, div_left_inj₀ hνr.ne', Nat.cast_inj] at hm
  exact Fin.ext hm

/-- The normalized uniform counting measure on the $\nu$ equally spaced points
`((m : ℝ) / ν : ℝ)` on `AddCircle (1 : ℝ)` is a probability measure for `0 < ν`. -/
theorem isProbabilityMeasure_circlePolygonProb (ν : ℕ) (hν : 0 < ν) :
    IsProbabilityMeasure
      ((ν : ℝ≥0∞)⁻¹ • ∑ m : Fin ν, Measure.dirac (((m : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))) := ⟨by
  have hsum : (∑ m : Fin ν, (Measure.dirac (((m : ℝ) / ν : ℝ) : AddCircle (1 : ℝ)))) univ =
      (ν : ℝ≥0∞) := by
    rw [measure_finset_sum_apply]
    simp
  rw [smul_apply, smul_eq_mul, hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hν.ne') (ENNReal.natCast_ne_top ν)⟩

/-- The uniform probability distribution on $\nu$ equally spaced points around
`AddCircle (1 : ℝ)`. -/
def circlePolygonProb (ν : ℕ) (hν : 0 < ν) : ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  ⟨(ν : ℝ≥0∞)⁻¹ • ∑ m : Fin ν, Measure.dirac (((m : ℝ) / ν : ℝ) : AddCircle (1 : ℝ)),
    isProbabilityMeasure_circlePolygonProb ν hν⟩

/-- Definitional unfolding of `circlePolygonProb`. -/
theorem circlePolygonProb_def (ν : ℕ) (hν : 0 < ν) :
    circlePolygonProb ν hν =
      ⟨(ν : ℝ≥0∞)⁻¹ • ∑ m : Fin ν, Measure.dirac (((m : ℝ) / ν : ℝ) : AddCircle (1 : ℝ)),
        isProbabilityMeasure_circlePolygonProb ν hν⟩ := by rfl

/-- Underlying measure of `circlePolygonProb ν hν`. -/
@[simp]
theorem coe_circlePolygonProb (ν : ℕ) (hν : 0 < ν) :
    (circlePolygonProb ν hν : Measure (AddCircle (1 : ℝ))) =
      (ν : ℝ≥0∞)⁻¹ • ∑ m : Fin ν, Measure.dirac (((m : ℝ) / ν : ℝ) : AddCircle (1 : ℝ)) := by rfl

private lemma circlePolygonPoint_add_step {ν : ℕ} [NeZero ν] (m : Fin ν) :
    (((m : ℝ) / ν : ℝ) : AddCircle (1 : ℝ)) + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ)) =
      ((((m + 1 : Fin ν).1 : ℝ) / (ν : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_add]
  by_cases hlt : m.1 + 1 < ν
  · have hval : (m + 1 : Fin ν).1 = m.1 + 1 := by
      simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
    congr 1
    rw [hval, Nat.cast_add, Nat.cast_one, add_div]
  · have heq : m.1 + 1 = ν := le_antisymm m.isLt (not_lt.mp hlt)
    have hzero : m + 1 = 0 := by
      ext
      simp [Fin.val_add, heq]
    have hνr : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ν)
    have hsum1 : (m : ℝ) / ν + 1 / ν = 1 := by
      rw [← add_div, show (m : ℝ) + 1 = ν by exact_mod_cast heq, div_self hνr]
    rw [hsum1, show ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 from AddCircle.coe_period (1 : ℝ), hzero,
      Fin.val_zero, Nat.cast_zero, zero_div, AddCircle.coe_zero]

/-- `circlePolygonProb ν hν` is invariant under rotation by `1 / ν`. -/
theorem circlePolygonProb_map_rot (ν : ℕ) (hν : 0 < ν) :
    (circlePolygonProb ν hν).map (fun x ↦ x + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))) =
      circlePolygonProb ν hν := by
  classical
  let _ : NeZero ν := ⟨hν.ne'⟩
  let rot : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
    fun x ↦ x + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))
  have hrot_meas : Measurable rot := (continuous_id.add continuous_const).measurable
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_circlePolygonProb]
  ext A hA
  rw [Measure.map_apply hrot_meas hA, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_finset_sum_apply, measure_finset_sum_apply]
  congr 1
  have hterm : ∀ m : Fin ν,
      Measure.dirac (((m : ℝ) / ν : ℝ) : AddCircle (1 : ℝ)) (rot ⁻¹' A) =
        Measure.dirac ((((m + 1 : Fin ν).1 : ℝ) / (ν : ℝ) : ℝ) : AddCircle (1 : ℝ)) A := by
    intro m
    rw [Measure.dirac_apply' _ (hrot_meas hA), Measure.dirac_apply' _ hA,
      Set.indicator_apply, Set.indicator_apply, Set.mem_preimage]
    simp only [rot, circlePolygonPoint_add_step m, Pi.one_apply]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addRight (1 : Fin ν)) _ _ (fun _ ↦ rfl)

/-- The uniform distribution on $\nu$ equally spaced points on `AddCircle (1 : ℝ)` is a fixed
point of $\pi_{j,k}$ for all `j` and `k`. -/
theorem nearestStationary_circlePolygonProb (ν : ℕ) (hν : 0 < ν) (j k : ℕ) :
    nearestStationary (circlePolygonProb ν hν) j k = circlePolygonProb ν hν := by
  classical
  let θ := circlePolygonProb ν hν
  let π := nearestStationary θ j k
  let p : Fin ν → AddCircle (1 : ℝ) := fun m ↦ (((m : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))
  let rot : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) :=
    fun x ↦ x + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))
  have hrot_iso : Isometry rot := by
    simpa only [rot, add_comm] using isometry_add_left (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))
  have hπ_rot : π.map rot = π :=
    nearestStationary_map_of_isometry hrot_iso (circlePolygonProb_map_rot ν hν) j k
  have hrot_iter : ∀ n : ℕ, (π : Measure (AddCircle (1 : ℝ))).map (rot^[n]) =
      (π : Measure (AddCircle (1 : ℝ))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ', ← Measure.map_map hrot_iso.continuous.measurable
        (hrot_iso.continuous.iterate n).measurable, ih, ← ProbabilityMeasure.toMeasure_map,
        hπ_rot]
  have hrot_val : ∀ n : ℕ, ∀ x : AddCircle (1 : ℝ),
      rot^[n] x = x + (((n : ℝ) / ν : ℝ) : AddCircle (1 : ℝ)) := by
    intro n x
    induction n with
    | zero => simp [rot]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp [rot]
      rw [add_assoc, ← AddCircle.coe_add, Nat.cast_add, Nat.cast_one, add_div]
  have hp_mass : ∀ m : Fin ν,
      (π : Measure (AddCircle (1 : ℝ))) {p m} = (π : Measure (AddCircle (1 : ℝ))) {0} := by
    intro m
    have hmap := hrot_iter m.1
    have hmeas : Measurable (rot^[m.1]) := (hrot_iso.continuous.iterate m.1).measurable
    have hpre : (rot^[m.1]) ⁻¹' {p m} = {0} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hrot_val m.1 x, p]
      exact add_eq_right
    calc
      (π : Measure (AddCircle (1 : ℝ))) {p m}
        = ((π : Measure (AddCircle (1 : ℝ))).map (rot^[m.1])) {p m} := by rw [hmap]
      _ = (π : Measure (AddCircle (1 : ℝ))) ((rot^[m.1]) ⁻¹' {p m}) :=
          Measure.map_apply hmeas (measurableSet_singleton (p m))
      _ = (π : Measure (AddCircle (1 : ℝ))) {0} := by rw [hpre]
  let Sν : Set (AddCircle (1 : ℝ)) := Set.range p
  have hSν_fin : Sν.Finite := Set.finite_range p
  have hSν_meas : MeasurableSet Sν := hSν_fin.measurableSet
  have hθ_compl : (θ : Measure (AddCircle (1 : ℝ))) Sνᶜ = 0 := by
    rw [coe_circlePolygonProb, smul_apply, smul_eq_mul, measure_finset_sum_apply]
    change (ν : ℝ≥0∞)⁻¹ * ∑ m : Fin ν, Measure.dirac (p m) Sνᶜ = 0
    have hzero : ∀ m : Fin ν, Measure.dirac (p m) Sνᶜ = 0 := fun m ↦ by
      rw [Measure.dirac_apply' _ hSν_meas.compl]
      exact Set.indicator_of_notMem (by simp [Sν] : p m ∉ Sνᶜ) 1
    simp_rw [hzero]
    simp
  have hπ_compl : (π : Measure (AddCircle (1 : ℝ))) Sνᶜ = 0 :=
    nearestStationary_absolutelyContinuous θ j k hθ_compl
  have hdisj : Pairwise fun m₁ m₂ : Fin ν ↦
      Disjoint ({p m₁} : Set (AddCircle (1 : ℝ))) {p m₂} := by
    intro m₁ m₂ hne
    exact Set.disjoint_singleton.mpr (fun heq ↦ hne (circlePolygonPoints_inj hν heq))
  have hSν_eq : Sν = ⋃ m ∈ (Finset.univ : Finset (Fin ν)), {p m} := by
    ext x
    simp [Sν]
  have hπ_Sν : (π : Measure (AddCircle (1 : ℝ))) Sν = 1 := by
    have hadd := measure_add_measure_compl (μ := (π : Measure (AddCircle (1 : ℝ)))) hSν_meas
    rw [hπ_compl, add_zero, measure_univ] at hadd
    exact hadd
  have huniv_mul : (ν : ℝ≥0∞) * (π : Measure (AddCircle (1 : ℝ))) {0} = 1 := by
    calc
      (ν : ℝ≥0∞) * (π : Measure (AddCircle (1 : ℝ))) {0}
        = ∑ _m : Fin ν, (π : Measure (AddCircle (1 : ℝ))) {0} := by simp
      _ = ∑ m : Fin ν, (π : Measure (AddCircle (1 : ℝ))) {p m} :=
          Finset.sum_congr rfl fun m _ ↦ (hp_mass m).symm
      _ = (π : Measure (AddCircle (1 : ℝ))) (⋃ m ∈ (Finset.univ : Finset (Fin ν)), {p m}) :=
          (measure_biUnion_finset (fun m₁ _ m₂ _ hne ↦ hdisj hne)
            (fun m _ ↦ measurableSet_singleton (p m))).symm
      _ = (π : Measure (AddCircle (1 : ℝ))) Sν := by rw [← hSν_eq]
      _ = 1 := hπ_Sν
  have h0_val : (π : Measure (AddCircle (1 : ℝ))) {0} = (ν : ℝ≥0∞)⁻¹ := by
    calc
      (π : Measure (AddCircle (1 : ℝ))) {0}
        = (ν : ℝ≥0∞)⁻¹ * ((ν : ℝ≥0∞) * (π : Measure (AddCircle (1 : ℝ))) {0}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hν.ne')
            (ENNReal.natCast_ne_top ν), one_mul]
      _ = (ν : ℝ≥0∞)⁻¹ := by rw [huniv_mul, mul_one]
  apply ProbabilityMeasure.toMeasure_injective
  ext A hA
  have hA_split : (π : Measure (AddCircle (1 : ℝ))) A =
      (π : Measure (AddCircle (1 : ℝ))) (A ∩ Sν) := by
    have h := measure_inter_add_sdiff A hSν_meas (μ := (π : Measure (AddCircle (1 : ℝ))))
    have hdiff : (π : Measure (AddCircle (1 : ℝ))) (A \ Sν) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hπ_compl
    rw [← h, hdiff, add_zero]
  have hASν : A ∩ Sν = ⋃ m ∈ (Finset.univ : Finset (Fin ν)), (A ∩ {p m}) := by
    rw [hSν_eq, Set.inter_iUnion₂]
  have hASν_disj :
      ((Finset.univ : Finset (Fin ν)) : Set (Fin ν)).Pairwise fun m₁ m₂ ↦
        Disjoint (A ∩ {p m₁}) (A ∩ {p m₂}) := fun m₁ _ m₂ _ hne ↦
    (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right
  have hπ_A : (π : Measure (AddCircle (1 : ℝ))) A =
      ∑ m : Fin ν, (ν : ℝ≥0∞)⁻¹ * A.indicator 1 (p m) := by
    rw [hA_split, hASν, measure_biUnion_finset hASν_disj
      (fun m _ ↦ hA.inter (measurableSet_singleton (p m)))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : p m ∈ A
    · simp [hp_mass m, h0_val, hm]
    · simp [show A ∩ {p m} = ∅ by simp [hm], hm]
  have hθ_A : (θ : Measure (AddCircle (1 : ℝ))) A =
      ∑ m : Fin ν, (ν : ℝ≥0∞)⁻¹ * A.indicator 1 (p m) := by
    rw [coe_circlePolygonProb, smul_apply, smul_eq_mul, measure_finset_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Measure.dirac_apply' _ hA]
  exact hπ_A.trans hθ_A.symm

/-- Every iterate `(nearestStationary · j k)^[n] θ` preserves invariance under `1 / ν`
rotation. -/
theorem iterate_circle_rotation_symm (θ : ProbabilityMeasure (AddCircle (1 : ℝ))) (ν : ℕ)
    (hθ : θ.map (fun x ↦ x + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))) = θ) (j k n : ℕ) :
    ((fun μ ↦ nearestStationary μ j k)^[n] θ).map
        (fun x ↦ x + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))) =
      (fun μ ↦ nearestStationary μ j k)^[n] θ := by
  have hrot : Isometry
      (fun x : AddCircle (1 : ℝ) ↦ x + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))) := by
    simpa only [add_comm] using isometry_add_left (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))
  exact iterate_nearestStationary_map_of_isometry hrot hθ j k n

/-- Any weak limit of iterates `(nearestStationary · j k)^[n] θ` inherits invariance under `1 / ν`
rotation. -/
theorem tendsto_circle_rotation_symm {θ φ : ProbabilityMeasure (AddCircle (1 : ℝ))} (ν : ℕ)
    (hθ : θ.map (fun x ↦ x + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))) = θ) {j k : ℕ}
    (htend : Tendsto (fun n ↦ (fun μ ↦ nearestStationary μ j k)^[n] θ) atTop (𝓝 φ)) :
    φ.map (fun x ↦ x + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))) = φ := by
  have hrot : Isometry
      (fun x : AddCircle (1 : ℝ) ↦ x + (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))) := by
    simpa only [add_comm] using isometry_add_left (((1 : ℝ) / ν : ℝ) : AddCircle (1 : ℝ))
  exact tendsto_nearestStationary_iterate_map_of_isometry hrot hθ htend

end CircleUniformAndPolygon

section CircleSlantDensity

/-- The discontinuous initial density `f(t) = t + 1 / 2` on `[0, 1]` (representing `[0, 1)`
modulo the endpoints). -/
def circleSlantDensity (t : unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal ((t : ℝ) + 1 / 2)

/-- Definitional unfolding of `circleSlantDensity`. -/
theorem circleSlantDensity_def :
    circleSlantDensity = fun t : unitInterval ↦ ENNReal.ofReal ((t : ℝ) + 1 / 2) := by rfl

/-- Evaluation of `circleSlantDensity` at `t`. -/
@[simp, grind =]
theorem circleSlantDensity_apply (t : unitInterval) :
    circleSlantDensity t = ENNReal.ofReal ((t : ℝ) + 1 / 2) := by rfl

/-- The measure `volume.withDensity circleSlantDensity` on `unitInterval` is a probability
measure. -/
theorem isProbabilityMeasure_circleSlantInterval :
    IsProbabilityMeasure (volume.withDensity circleSlantDensity) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hmp := unitInterval.measurePreserving_coe
  have hmap : ∫⁻ t : unitInterval, circleSlantDensity t ∂volume =
      ∫⁻ x in (unitInterval : Set ℝ), ENNReal.ofReal (x + 1 / 2) ∂volume := by
    rw [← hmp.map_eq]
    exact (lintegral_map (continuous_id.add continuous_const).measurable.ennreal_ofReal
      measurable_subtype_coe).symm
  rw [hmap]
  have hint : IntegrableOn (fun x : ℝ ↦ x + 1 / 2) (Set.Icc (0 : ℝ) 1) volume :=
    (continuous_id.add continuous_const).continuousOn.integrableOn_Icc
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ x + 1 / 2 :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by linarith [hx.1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have heval : ∫ x in (0 : ℝ)..1, (x + 1 / 2) = 1 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t * t / 2 + t / 2) (x + 1 / 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * t / 2) x x := by
        simpa [two_mul] using (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x :=
        (hasDerivAt_id x).div_const 2
      exact h1.add h2
    have hi : IntervalIntegrable (fun x : ℝ ↦ x + 1 / 2) volume 0 1 :=
      (continuous_id.add continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
    norm_num
  rw [heval, ENNReal.ofReal_one]⟩

/-- Pushing forward `volume.withDensity circleSlantDensity` from `unitInterval` to
`AddCircle (1 : ℝ)` yields a probability measure. -/
theorem isProbabilityMeasure_circleSlantProb :
    IsProbabilityMeasure ((volume.withDensity circleSlantDensity).map
      (fun t : unitInterval ↦ ((t : ℝ) : AddCircle (1 : ℝ)))) := by
  have : IsProbabilityMeasure (volume.withDensity circleSlantDensity) :=
    isProbabilityMeasure_circleSlantInterval
  exact (Measure.isProbabilityMeasure_map_iff
    ((AddCircle.continuous_mk' 1).comp
      continuous_subtype_val).measurable.aemeasurable).mpr this

/-- The probability measure on `AddCircle (1 : ℝ)` induced by the slant density
`f(t) = t + 1 / 2` on `[0, 1)`. -/
def circleSlantProb : ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  ⟨(volume.withDensity circleSlantDensity).map
      (fun t : unitInterval ↦ ((t : ℝ) : AddCircle (1 : ℝ))),
    isProbabilityMeasure_circleSlantProb⟩

/-- Definitional unfolding of `circleSlantProb`. -/
theorem circleSlantProb_def :
    circleSlantProb =
      ⟨(volume.withDensity circleSlantDensity).map
          (fun t : unitInterval ↦ ((t : ℝ) : AddCircle (1 : ℝ))),
        isProbabilityMeasure_circleSlantProb⟩ := by rfl

/-- Underlying measure of `circleSlantProb`. -/
@[simp]
theorem coe_circleSlantProb :
    (circleSlantProb : Measure (AddCircle (1 : ℝ))) =
      (volume.withDensity circleSlantDensity).map
        (fun t : unitInterval ↦ ((t : ℝ) : AddCircle (1 : ℝ))) := by rfl

/-- `circleSlantProb` is distinct from the uniform circle distribution `circleUniformProb`. -/
theorem circleSlantProb_ne_circleUniformProb : circleSlantProb ≠ circleUniformProb := by
  intro heq
  let B : Set (AddCircle (1 : ℝ)) :=
    Metric.closedBall (↑(3 / 4 : ℝ) : AddCircle (1 : ℝ)) (1 / 8)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hunif_B : (circleUniformProb : Measure (AddCircle (1 : ℝ))) B =
      ENNReal.ofReal (1 / 4) := by
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    rw [coe_circleUniformProb, ← hvol, AddCircle.volume_closedBall]
    norm_num
  let q : unitInterval → AddCircle (1 : ℝ) := fun t ↦ ((t : ℝ) : AddCircle (1 : ℝ))
  have hq_meas : Measurable q :=
    ((AddCircle.continuous_mk' 1).comp continuous_subtype_val).measurable
  let a : unitInterval := ⟨5 / 8, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
  have hIcc_sub : Set.Icc a b ⊆ q ⁻¹' B := by
    intro t ht
    rw [Set.mem_preimage]
    change dist (q t) (↑(3 / 4 : ℝ) : AddCircle (1 : ℝ)) ≤ 1 / 8
    rw [dist_eq_norm, ← AddCircle.coe_sub,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).mpr]
    · have ht1 : (5 / 8 : ℝ) ≤ t := ht.1
      have ht2 : (t : ℝ) ≤ 7 / 8 := ht.2
      rw [abs_le]
      constructor <;> linarith
    · have ht1 : (5 / 8 : ℝ) ≤ t := ht.1
      have ht2 : (t : ℝ) ≤ 7 / 8 := ht.2
      norm_num [abs_le]
      constructor <;> linarith
  have hsl_B_ge : ENNReal.ofReal (9 / 32) ≤
      (circleSlantProb : Measure (AddCircle (1 : ℝ))) B := by
    rw [coe_circleSlantProb, Measure.map_apply hq_meas hB_meas,
      withDensity_apply _ (hq_meas hB_meas)]
    calc
      ENNReal.ofReal (9 / 32)
        = ENNReal.ofReal (9 / 8) * ENNReal.ofReal (1 / 4) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ = ENNReal.ofReal (9 / 8) * (volume : Measure unitInterval) (Set.Icc a b) := by
          rw [unitInterval.volume_Icc]
          norm_num [a, b]
      _ = ∫⁻ _ in Set.Icc a b, ENNReal.ofReal (9 / 8) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ t in Set.Icc a b, circleSlantDensity t ∂volume := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
          rw [circleSlantDensity_apply]
          apply ENNReal.ofReal_le_ofReal
          have ht1 : (5 / 8 : ℝ) ≤ t := ht.1
          linarith
      _ ≤ ∫⁻ t in q ⁻¹' B, circleSlantDensity t ∂volume :=
          lintegral_mono_set hIcc_sub
  have hval :=
    congrArg (fun μ : ProbabilityMeasure (AddCircle (1 : ℝ)) ↦ (μ : Measure _) B) heq
  rw [hunif_B] at hval
  rw [hval] at hsl_B_ge
  have hlt : ENNReal.ofReal (1 / 4) < ENNReal.ofReal (9 / 32) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact hlt.not_ge hsl_B_ge

end CircleSlantDensity

end Papers.arxiv_2403_18153

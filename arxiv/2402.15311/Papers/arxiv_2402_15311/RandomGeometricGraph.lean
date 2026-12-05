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

public import Papers.arxiv_2402_15311.RandomGeometricGraphDefs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Bernstein Degree Bounds and i.i.d. Torus Setup on the Random Geometric Graph

Formalizes the probabilistic setup and degree concentration bounds on the torus random geometric
graph with i.i.d. uniform vertices `X : Fin n → Ω → EuclideanSpace ℝ (Fin d)` distributed
according to `uniformTorusBoxMeasure d`:
- almost-everywhere equality of `kuramotoField (rggWeight K ε (X · ω))` with the neighbor sum,
- two-sided Bernstein degree concentration and lower-tail union bound,
- coordinate-splitting measurable equivalences `piSplitAtEquiv` and neighbor set decomposition
  `rggNeighbors_piSplitAt_symm`.

## Main declarations

- `kuramotoField_rggWeight_ae_eq`: almost-sure identity equating `kuramotoField (rggWeight ...)`
  to the `rggNeighbors` sum for general interaction kernels `IsInteractionKernel K`.
- `rggDegree_bernstein_bound`, `rggDegree_lower_tail_bound`: two-sided Bernstein bound with
  classical denominator `2 * (v + lam / 3)` and lower-tail union bound.
- `piSplitAtEquiv`, `piSplitAtEquiv_symm_self`, `piSplitAtEquiv_symm_ne`,
  `measurePreserving_piSplitAtEquiv`, `rggNeighbors_piSplitAt_symm`: measurable coordinate
  splitting at vertex `i` and neighborhood identification.

## Source correspondence (`main_black.tex`)

- Lines 318--335: `kuramotoField_rggWeight_ae_eq`.
- Lines 460--464: `rggDegree_bernstein_bound`,
  `rggDegree_lower_tail_bound`.

## Formalization Notes

- Line 462: source writes `-2 * lam^2 / (v + lam / 3)` instead of the
  valid classical Bernstein exponent `-lam^2 / (2 * (v + lam / 3))` proved in
  `rggDegree_bernstein_bound`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2402_15311

/-! ### Measurability, i.i.d. product law, and almost-sure boundary avoidance -/

section IIDTorusSetup

/-- Any random variable pushing forward a probability measure `P` to `uniformTorusBoxMeasure d`
is `P`-almost-everywhere measurable. -/
theorem aemeasurable_of_map_eq_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : Measure.map Y P = uniformTorusBoxMeasure d) : AEMeasurable Y P := by
  by_cases hd : d = 0
  · subst hd
    have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := by
      refine ⟨fun x y ↦ ?_⟩
      ext i
      exact Fin.elim0 i
    have hconst : Y = fun _ ↦ 0 := funext fun ω ↦ Subsingleton.elim _ _
    rw [hconst]
    exact measurable_const.aemeasurable
  · by_contra hnot
    have hP0 : P ≠ 0 := IsProbabilityMeasure.ne_zero P
    have hdir : Measure.map Y P = Measure.dirac Classical.ofNonempty :=
      Measure.map_of_not_aemeasurable_of_ne_zero hnot hP0
    have h0_uni : uniformTorusBoxMeasure d {Classical.ofNonempty} = 0 := by
      have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
        rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
        omega
      rw [uniformTorusBoxMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton _)]
      have hvol : MeasureTheory.volume
          ({(Classical.ofNonempty : EuclideanSpace ℝ (Fin d))} ∩ torusBox d) = 0 :=
        measure_mono_null Set.inter_subset_left
          (measure_singleton (Classical.ofNonempty : EuclideanSpace ℝ (Fin d)))
      rw [hvol, mul_zero]
    have hdir_val : (Measure.dirac (Classical.ofNonempty : EuclideanSpace ℝ (Fin d)))
        {Classical.ofNonempty} = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_singleton _)
    have heq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦
      μ {Classical.ofNonempty}) (hdir.symm.trans hY)
    rw [hdir_val, h0_uni] at heq
    exact one_ne_zero heq

/-- Points distributed according to `uniformTorusBoxMeasure d` lie in `torusBox d` almost surely. -/
theorem uniformTorusBoxMeasure_ae_mem_torusBox (d : ℕ) :
    ∀ᵐ x ∂(uniformTorusBoxMeasure d), x ∈ torusBox d := by
  rw [ae_iff, uniformTorusBoxMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_torusBox d)]
  have hempty : {x | x ∉ torusBox d} ∩ torusBox d = ∅ := by
    ext x; simp [mem_inter_iff]
  rw [hempty, measure_empty, mul_zero]

/-- The joint distribution of independent random variables
`X : Fin n → Ω → EuclideanSpace ℝ (Fin d)` each having law `uniformTorusBoxMeasure d` equals
the product measure. -/
theorem map_iid_uniform {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin n, Measure.map (X i) P = uniformTorusBoxMeasure d) :
    Measure.map (fun ω j ↦ X j ω) P =
      Measure.pi fun _ : Fin n ↦ uniformTorusBoxMeasure d := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (uniformTorusBoxMeasure d) :=
    isProbabilityMeasure_uniformTorusBoxMeasure d
  have hX_meas : ∀ i : Fin n, AEMeasurable (X i) P :=
    fun i ↦ aemeasurable_of_map_eq_uniform (h_law i)
  rw [h_indep.map_fun_eq_pi_map hX_meas]
  exact Measure.pi_eq fun s _ ↦ by
    rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [h_law i]

/-- In dimension `d ≥ 1`, any torus sphere `{y | dist (torusQuot d x₀) (torusQuot d y) = ε}` has
zero measure under `uniformTorusBoxMeasure d`. -/
theorem uniformTorusBoxMeasure_torusSphere_eq_zero {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    (uniformTorusBoxMeasure d) {y | dist (torusQuot d x₀) (torusQuot d y) = ε} = 0 := by
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace_fin]
    omega
  rw [uniformTorusBoxMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' (measurableSet_torusBox d)]
  have hsub : {y : EuclideanSpace ℝ (Fin d) | dist (torusQuot d x₀) (torusQuot d y) = ε} ⊆
      ⋃ m : Fin d → ℤ, Metric.sphere (x₀ - periodShift m) ε := by
    intro y hy
    rcases closestCopy_sub_eq_periodShift x₀ y with ⟨m, hm⟩
    have hcopy : closestCopy x₀ y = y + periodShift m := by rw [← hm, add_sub_cancel]
    have hdist : dist y (x₀ - periodShift m) = ε := by
      have hsub_eq : y - (x₀ - periodShift m) = closestCopy x₀ y - x₀ := by
        rw [hcopy]; abel
      rw [dist_eq_norm, hsub_eq, norm_sub_rev, norm_sub_closestCopy_eq_dist]
      exact hy
    exact Set.mem_iUnion.mpr ⟨m, Metric.mem_sphere.mpr hdist⟩
  have hvol0 : MeasureTheory.volume
      ({y : EuclideanSpace ℝ (Fin d) | dist (torusQuot d x₀) (torusQuot d y) = ε} ∩
        torusBox d) = 0 := by
    refine measure_mono_null (Set.inter_subset_left.trans hsub) ?_
    exact measure_iUnion_null fun m ↦ Measure.addHaar_sphere volume (x₀ - periodShift m) ε
  rw [hvol0, mul_zero]

/-- For `d ≥ 1` and `ε > 0`, i.i.d. uniform torus points `X` almost surely have pairwise torus
distances distinct from `ε`. -/
theorem ae_dist_torusQuot_ne {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun X P)
    (h_law : ∀ j : Fin n, Measure.map (X j) P = uniformTorusBoxMeasure d) :
    ∀ᵐ ω ∂P, ∀ i j : Fin n, dist (torusQuot d (X i ω)) (torusQuot d (X j ω)) ≠ ε := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (uniformTorusBoxMeasure d) :=
    isProbabilityMeasure_uniformTorusBoxMeasure d
  have hX_meas : ∀ k : Fin n, AEMeasurable (X k) P :=
    fun k ↦ aemeasurable_of_map_eq_uniform (h_law k)
  have hpi := map_iid_uniform h_indep h_law
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hji : j = i
  · refine Eventually.of_forall fun ω ↦ ?_
    rw [hji, dist_self]
    exact hε.ne
  · let e₂ : (Fin n → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun x ↦ (x i, x j)
    have he₂ : MeasurePreserving e₂
        (Measure.pi fun _ : Fin n ↦ uniformTorusBoxMeasure d)
        ((uniformTorusBoxMeasure d).prod (uniformTorusBoxMeasure d)) :=
      TauCeti.measurePreserving_eval_pair
        (fun _ : Fin n ↦ uniformTorusBoxMeasure d) (Ne.symm hji)
    let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      {p | dist (torusQuot d p.1) (torusQuot d p.2) = ε}
    have hcont : Continuous
        fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          dist (torusQuot d p.1) (torusQuot d p.2) :=
      ((continuous_torusQuot d).comp continuous_fst).dist
        ((continuous_torusQuot d).comp continuous_snd)
    have hS_meas : MeasurableSet S := measurableSet_eq_fun hcont.measurable measurable_const
    have hS_zero : ((uniformTorusBoxMeasure d).prod (uniformTorusBoxMeasure d)) S = 0 := by
      rw [Measure.prod_apply hS_meas]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x₀ ↦ ?_)
      exact uniformTorusBoxMeasure_torusSphere_eq_zero hd x₀ ε
    have hP_zero : P {ω | dist (torusQuot d (X i ω)) (torusQuot d (X j ω)) = ε} = 0 := by
      have hpre : (fun ω j ↦ X j ω) ⁻¹' (e₂ ⁻¹' S) =
          {ω | dist (torusQuot d (X i ω)) (torusQuot d (X j ω)) = ε} := rfl
      rw [← hpre, ← Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.mpr hX_meas)
        (hS_meas.preimage he₂.measurable), hpi,
        he₂.measure_preimage hS_meas.nullMeasurableSet, hS_zero]
    exact ae_iff.mpr (by simpa [ne_eq] using hP_zero)

private lemma measurable_rggNeighbors_aux {n d : ℕ} (ε : ℝ) (i : Fin n) :
    Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ rggNeighbors ε x i := by
  classical
  refine measurable_to_countable' fun S ↦ ?_
  have hpre : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ rggNeighbors ε x i) ⁻¹' {S} =
      (⋂ j ∈ S, {x | j ≠ i ∧ dist (torusQuot d (x i)) (torusQuot d (x j)) < ε}) ∩
      (⋂ j ∈ Sᶜ, {x | ¬(j ≠ i ∧ dist (torusQuot d (x i)) (torusQuot d (x j)) < ε)}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.ext_iff, mem_rggNeighbors_iff]
    constructor
    · intro hx
      refine ⟨fun j hj ↦ (hx j).mpr hj, fun j hj hmem ↦ ?_⟩
      exact (Finset.mem_compl.mp hj) ((hx j).mp hmem)
    · rintro ⟨h1, h2⟩ j
      refine ⟨fun hmem ↦ ?_, fun hj ↦ h1 j hj⟩
      by_contra hnot
      exact h2 j (Finset.mem_compl.mpr hnot) hmem
  rw [hpre]
  have hmeas_cond : ∀ j : Fin n, MeasurableSet
      {x : Fin n → EuclideanSpace ℝ (Fin d) |
        j ≠ i ∧ dist (torusQuot d (x i)) (torusQuot d (x j)) < ε} := fun j ↦ by
    by_cases hji : j = i
    · simp [hji]
    · have hcont : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          dist (torusQuot d (x i)) (torusQuot d (x j)) :=
        ((continuous_torusQuot d).comp (continuous_apply i)).dist
          ((continuous_torusQuot d).comp (continuous_apply j))
      simpa [hji] using measurableSet_lt hcont.measurable measurable_const
  exact (MeasurableSet.biInter (Finset.countable_toSet S) fun j _ ↦ hmeas_cond j).inter
    (MeasurableSet.biInter (Finset.countable_toSet Sᶜ) fun j _ ↦ (hmeas_cond j).compl)

/-- Vertex degree `rggDegree ε x i` is Borel measurable in `x`. -/
theorem measurable_rggDegree {n d : ℕ} (ε : ℝ) (i : Fin n) :
    Measurable fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ rggDegree ε x i :=
  Measurable.of_discrete.comp (measurable_rggNeighbors_aux ε i)

private lemma card_subtype_ne {n : ℕ} (i : Fin n) :
    Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

/-- The closest periodic copy `closestCopy p.1 p.2` is jointly Borel measurable. -/
theorem measurable_closestCopy {d : ℕ} :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      closestCopy p.1 p.2 := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun ℓ ↦ ?_)
  have h1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 ℓ :=
    ((PiLp.continuous_apply 2 _ ℓ).comp continuous_fst).measurable
  have h2 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 ℓ :=
    ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd).measurable
  have hround : Measurable (round : ℝ → ℤ) := by
    have hfun : (round : ℝ → ℤ) = fun r ↦ ⌊r + 1 / 2⌋ := funext round_eq
    rw [hfun]
    exact (Monotone.measurable fun _ _ h ↦ Int.floor_mono h).comp (measurable_id.add_const _)
  have hcast : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (round ((p.1 ℓ - p.2 ℓ) / (2 * Real.pi)) : ℝ) :=
    measurable_from_top.comp (hround.comp ((h1.sub h2).div_const _))
  exact h2.add (measurable_const.mul hcast)

/-- Almost-sure reduction of `kuramotoField (rggWeight K ε (fun j ↦ X j ω)) u i` to the
neighbor sum over `rggNeighbors ε (fun j ↦ X j ω) i` for i.i.d. uniform torus points `X`
without needing `K` to vanish on the unit sphere `‖z‖ = 1`. -/
theorem kuramotoField_rggWeight_ae_eq {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : IsInteractionKernel K)
    {ε : ℝ} (hε : 0 < ε) (_hε1 : ε < 1)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)}
    (h_indep : iIndepFun X P)
    (h_law : ∀ j : Fin n, Measure.map (X j) P = uniformTorusBoxMeasure d)
    (u : Ω → Fin n → ℝ) (i : Fin n) :
    ∀ᵐ ω ∂P,
      kuramotoField (rggWeight K ε fun j ↦ X j ω) (u ω) i =
        (ε ^ 2 * (rggDegree ε (fun j ↦ X j ω) i : ℝ))⁻¹ *
          ∑ j ∈ rggNeighbors ε (fun j ↦ X j ω) i,
            Real.sin (u ω j - u ω i) *
              K (ε⁻¹ • (closestCopy (X i ω) (X j ω) - X i ω)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine Eventually.of_forall fun ω ↦ kuramotoField_rggWeight_eq_of_dist_ne hK hε _ (u ω) i ?_
    intro j
    have h0 : dist (torusQuot 0 (X i ω)) (torusQuot 0 (X j ω)) = 0 := by
      simp [flatTorus_dist_eq]
    rw [h0]
    exact hε.ne
  · filter_upwards [ae_dist_torusQuot_ne hd hε h_indep h_law] with ω hω
    exact kuramotoField_rggWeight_eq_of_dist_ne hK hε _ (u ω) i (hω i)

end IIDTorusSetup

/-! ### Degree concentration (`bernstein`) -/

section DegreeConcentration

/-- Measurable equivalence splitting a `Fin n`-indexed torus configuration at coordinate `i`
into `(x i, fun j : {j // j ≠ i} ↦ x j)`. -/
noncomputable def piSplitAtEquiv {n d : ℕ} (i : Fin n) :
    (Fin n → EuclideanSpace ℝ (Fin d)) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d)) where
  toEquiv := Equiv.piSplitAt i (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))
  measurable_toFun := Measurable.prodMk (measurable_pi_apply i)
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      have hfun : (fun p : EuclideanSpace ℝ (Fin d) ×
          ({k : Fin n // k ≠ j} → EuclideanSpace ℝ (Fin d)) ↦
          (Equiv.piSplitAt j (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).symm p j) =
          Prod.fst := by
        ext p; simp [Equiv.piSplitAt_symm_apply]
      rw [hfun]; exact measurable_fst
    · have hfun : (fun p : EuclideanSpace ℝ (Fin d) ×
          ({k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d)) ↦
          (Equiv.piSplitAt i (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).symm p j) =
          fun p ↦ p.2 ⟨j, hj⟩ := by
        ext p; simp [Equiv.piSplitAt_symm_apply, hj]
      rw [hfun]; exact (measurable_pi_apply (⟨j, hj⟩ : {k : Fin n // k ≠ i})).comp measurable_snd

/-- Evaluating `(piSplitAtEquiv i).symm (x₀, w)` at the split index `i` returns `x₀`. -/
theorem piSplitAtEquiv_symm_self {n d : ℕ} (i : Fin n)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : {j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d)) :
    (piSplitAtEquiv i).symm (x₀, w) i = x₀ := by
  change (Equiv.piSplitAt i (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).symm (x₀, w) i = x₀
  simp [Equiv.piSplitAt_symm_apply]

/-- Evaluating `(piSplitAtEquiv i).symm (x₀, w)` at any index `j ≠ i` returns `w ⟨j, hj⟩`. -/
theorem piSplitAtEquiv_symm_ne {n d : ℕ} (i : Fin n)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : {j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d))
    {j : Fin n} (hj : j ≠ i) :
    (piSplitAtEquiv i).symm (x₀, w) j = w ⟨j, hj⟩ := by
  change (Equiv.piSplitAt i (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d))).symm (x₀, w) j =
    w ⟨j, hj⟩
  simp [Equiv.piSplitAt_symm_apply, hj]

/-- `piSplitAtEquiv i` preserves the i.i.d. product of `uniformTorusBoxMeasure d`. -/
theorem measurePreserving_piSplitAtEquiv {n d : ℕ} (i : Fin n) :
    MeasurePreserving (piSplitAtEquiv (d := d) i)
      (Measure.pi fun _ : Fin n ↦ uniformTorusBoxMeasure d)
      ((uniformTorusBoxMeasure d).prod
        (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d)) := by
  have : IsProbabilityMeasure (uniformTorusBoxMeasure d) :=
    isProbabilityMeasure_uniformTorusBoxMeasure d
  exact TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ uniformTorusBoxMeasure d) i

/-- Splitting a point configuration at vertex `i` identifies
`rggNeighbors ε ((piSplitAtEquiv i).symm (x₀, w)) i` with the subtype image of
`{j ≠ i : dist (torusQuot d x₀) (torusQuot d (w j)) < ε}`. -/
theorem rggNeighbors_piSplitAt_symm {n d : ℕ} (ε : ℝ) (i : Fin n)
    (x₀ : EuclideanSpace ℝ (Fin d)) (w : {j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d))
    [DecidablePred fun j : {k : Fin n // k ≠ i} ↦
      dist (torusQuot d x₀) (torusQuot d (w j)) < ε] :
    rggNeighbors ε ((piSplitAtEquiv i).symm (x₀, w)) i =
      (Finset.univ.filter fun j : {k : Fin n // k ≠ i} ↦
        dist (torusQuot d x₀) (torusQuot d (w j)) < ε).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext j
  simp only [mem_rggNeighbors_iff, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨hj, hdist⟩
    rw [piSplitAtEquiv_symm_self, piSplitAtEquiv_symm_ne i x₀ w hj] at hdist
    exact ⟨⟨j, hj⟩, hdist, rfl⟩
  · rintro ⟨⟨k, hk⟩, hdist, rfl⟩
    rw [piSplitAtEquiv_symm_self, piSplitAtEquiv_symm_ne i x₀ w hk]
    exact ⟨hk, hdist⟩

private lemma bernstein_bernoulli_cond_bound {n d : ℕ} {ε lam : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hlam : 0 < lam) (hn : 2 ≤ n) (i : Fin n) :
    let p : ℝ := unitBallVolume d * ε ^ d / (2 * Real.pi) ^ d
    (Measure.pi fun _ : Fin n ↦ uniformTorusBoxMeasure d).real
        {x | lam ≤ |(rggDegree ε x i : ℝ) - ((n - 1 : ℕ) : ℝ) * p|} ≤
      2 * Real.exp (-lam ^ 2 / (2 * (((n - 1 : ℕ) : ℝ) * p + lam / 3))) := by
  intro p
  have : IsProbabilityMeasure (uniformTorusBoxMeasure d) :=
    isProbabilityMeasure_uniformTorusBoxMeasure d
  let μpi := Measure.pi fun _ : Fin n ↦ uniformTorusBoxMeasure d
  let P_split := (uniformTorusBoxMeasure d).prod
    (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d)
  let meqv := piSplitAtEquiv (d := d) i
  have hmeqv_mp : MeasurePreserving meqv μpi P_split := measurePreserving_piSplitAtEquiv i
  let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | lam ≤ |(rggDegree ε x i : ℝ) - ((n - 1 : ℕ) : ℝ) * p|}
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp
        ((measurable_from_top.comp (measurable_rggDegree ε i)).sub_const _))
  let E' : Set (EuclideanSpace ℝ (Fin d) × ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d))) :=
    meqv.symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := hE_meas.preimage meqv.symm.measurable
  have hE_eq : μpi.real E = P_split.real E' := by
    have hpre : meqv ⁻¹' E' = E := by ext x; simp [E']
    rw [← hpre, measureReal_def, hmeqv_mp.measure_preimage hE'_meas.nullMeasurableSet,
      ← measureReal_def]
  have hcard_ne : Fintype.card {j : Fin n // j ≠ i} = n - 1 := card_subtype_ne i
  have hslice_bound : ∀ x₀ ∈ torusBox d,
      (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d).real
        {w | (x₀, w) ∈ E'} ≤
      2 * Real.exp (-lam ^ 2 / (2 * (((n - 1 : ℕ) : ℝ) * p + lam / 3))) := by
    intro x₀ hx₀
    let ν := Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d
    let Y : {j : Fin n // j ≠ i} →
        ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun j w ↦ if dist (torusQuot d x₀) (torusQuot d (w j)) < ε then 1 else 0
    have hY_meas1 : ∀ j : {j : Fin n // j ≠ i},
        Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
          if dist (torusQuot d x₀) (torusQuot d z) < ε then (1 : ℝ) else 0 := fun _ ↦
      Measurable.ite (measurableSet_torusBall d x₀ ε) measurable_const measurable_const
    have hY_indep : iIndepFun Y ν :=
      iIndepFun_pi fun j ↦ (hY_meas1 j).aemeasurable
    have hY_meas : ∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}), AEMeasurable (Y j) ν :=
      fun j _ ↦ ((hY_meas1 j).comp (measurable_pi_apply j)).aemeasurable
    have hY_bool : ∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}),
        ∀ᵐ w ∂ν, Y j w = 0 ∨ Y j w = 1 := fun j _ ↦
      Eventually.of_forall fun w ↦ by
        dsimp only [Y]; split_ifs <;> simp
    have hY_prob : ∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}),
        ν.real {w | Y j w = 1} = p := by
      intro j _
      have hev : {w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) | Y j w = 1} =
          (fun w ↦ w j) ⁻¹' torusBall d x₀ ε := by
        ext w; simp [Y, torusBall_def]
      rw [hev]
      have hmp_j : MeasurePreserving (fun w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) ↦
          w j) ν (uniformTorusBoxMeasure d) :=
        measurePreserving_eval (fun _ ↦ uniformTorusBoxMeasure d) j
      rw [measureReal_def,
        hmp_j.measure_preimage (measurableSet_torusBall d x₀ ε).nullMeasurableSet,
        ← measureReal_def]
      exact uniformTorusBoxMeasure_real_torusBall hx₀ hε hε1
    have hs_ne : (Finset.univ : Finset {j : Fin n // j ≠ i}).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hcard_ne]; omega)
    have hbern := bernstein_bernoulli_bound_of_measureReal_eq hY_indep hs_ne hY_meas hY_bool
      hY_prob hlam
    have hdeg_eq : ∀ w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d),
        (rggDegree ε (meqv.symm (x₀, w)) i : ℝ) = ∑ j : {k : Fin n // k ≠ i}, Y j w := by
      intro w
      classical
      rw [rggDegree_def, rggNeighbors_piSplitAt_symm, Finset.card_map, Finset.card_filter,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Y]; split_ifs <;> simp
    have hset_eq : {w | (x₀, w) ∈ E'} =
        {w | lam ≤ |∑ j : {k : Fin n // k ≠ i}, (Y j w - p)|} := by
      ext w
      simp only [E', E, Set.mem_preimage, Set.mem_ofPred_eq, hdeg_eq w, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, hcard_ne, nsmul_eq_mul]
    change ν.real {w | (x₀, w) ∈ E'} ≤ _
    rw [hset_eq]
    refine hbern.trans_eq ?_
    simp [Finset.card_univ, hcard_ne]
  rw [hE_eq, measureReal_def, Measure.prod_apply hE'_meas]
  have hle_lint : ∫⁻ x₀, (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d)
        (Prod.mk x₀ ⁻¹' E') ∂(uniformTorusBoxMeasure d) ≤
      ENNReal.ofReal (2 * Real.exp (-lam ^ 2 / (2 * (((n - 1 : ℕ) : ℝ) * p + lam / 3)))) := by
    have hae : ∀ᵐ x₀ ∂(uniformTorusBoxMeasure d),
        (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d)
          (Prod.mk x₀ ⁻¹' E') ≤
        ENNReal.ofReal (2 * Real.exp (-lam ^ 2 / (2 * (((n - 1 : ℕ) : ℝ) * p + lam / 3)))) := by
      filter_upwards [uniformTorusBoxMeasure_ae_mem_torusBox d] with x₀ hx₀
      have heq_pre : Prod.mk x₀ ⁻¹' E' = {w | (x₀, w) ∈ E'} := rfl
      rw [heq_pre, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hslice_bound x₀ hx₀)
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_lint

private lemma bernstein_bernoulli_cond_lower_bound {n d : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hn : 2 ≤ n) (i : Fin n) :
    let p : ℝ := unitBallVolume d * ε ^ d / (2 * Real.pi) ^ d
    (Measure.pi fun _ : Fin n ↦ uniformTorusBoxMeasure d).real
        {x | (rggDegree ε x i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p / 2} ≤
      Real.exp (-(3 / 28 : ℝ) * ((n - 1 : ℕ) : ℝ) * p) := by
  intro p
  have : IsProbabilityMeasure (uniformTorusBoxMeasure d) :=
    isProbabilityMeasure_uniformTorusBoxMeasure d
  let μpi := Measure.pi fun _ : Fin n ↦ uniformTorusBoxMeasure d
  let P_split := (uniformTorusBoxMeasure d).prod
    (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d)
  let meqv := piSplitAtEquiv (d := d) i
  have hmeqv_mp : MeasurePreserving meqv μpi P_split := measurePreserving_piSplitAtEquiv i
  let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {x | (rggDegree ε x i : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p / 2}
  have hE_meas : MeasurableSet E :=
    measurableSet_le (measurable_from_top.comp (measurable_rggDegree ε i)) measurable_const
  let E' : Set (EuclideanSpace ℝ (Fin d) × ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d))) :=
    meqv.symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := hE_meas.preimage meqv.symm.measurable
  have hE_eq : μpi.real E = P_split.real E' := by
    have hpre : meqv ⁻¹' E' = E := by ext x; simp [E']
    rw [← hpre, measureReal_def, hmeqv_mp.measure_preimage hE'_meas.nullMeasurableSet,
      ← measureReal_def]
  have hp_pos : 0 < p :=
    div_pos (mul_pos (unitBallVolume_pos d) (pow_pos hε d)) (pow_pos Real.two_pi_pos d)
  have hcard_ne : Fintype.card {j : Fin n // j ≠ i} = n - 1 := card_subtype_ne i
  have hslice_bound : ∀ x₀ ∈ torusBox d,
      (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d).real
        {w | (x₀, w) ∈ E'} ≤
      Real.exp (-(3 / 28 : ℝ) * ((n - 1 : ℕ) : ℝ) * p) := by
    intro x₀ hx₀
    let ν := Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d
    let Y : {j : Fin n // j ≠ i} →
        ({j : Fin n // j ≠ i} → EuclideanSpace ℝ (Fin d)) → ℝ :=
      fun j w ↦ if dist (torusQuot d x₀) (torusQuot d (w j)) < ε then 1 else 0
    have hY_meas1 : ∀ j : {j : Fin n // j ≠ i},
        Measurable fun z : EuclideanSpace ℝ (Fin d) ↦
          if dist (torusQuot d x₀) (torusQuot d z) < ε then (1 : ℝ) else 0 := fun _ ↦
      Measurable.ite (measurableSet_torusBall d x₀ ε) measurable_const measurable_const
    have hY_indep : iIndepFun Y ν := iIndepFun_pi fun j ↦ (hY_meas1 j).aemeasurable
    have hY_meas : ∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}), AEMeasurable (Y j) ν :=
      fun j _ ↦ ((hY_meas1 j).comp (measurable_pi_apply j)).aemeasurable
    have hY_bool : ∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}),
        ∀ᵐ w ∂ν, Y j w = 0 ∨ Y j w = 1 := fun j _ ↦
      Eventually.of_forall fun w ↦ by dsimp only [Y]; split_ifs <;> simp
    have hY_mean : ∀ j ∈ (Finset.univ : Finset {j : Fin n // j ≠ i}),
        ∫ w, Y j w ∂ν = p := by
      intro j _
      rw [integral_eq_measureReal_one_of_ae_zero_or_one (hY_meas j (Finset.mem_univ j))
        (hY_bool j (Finset.mem_univ j))]
      have hev : {w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) | Y j w = 1} =
          (fun w ↦ w j) ⁻¹' torusBall d x₀ ε := by
        ext w; simp [Y, torusBall_def]
      rw [hev]
      have hmp_j : MeasurePreserving (fun w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d) ↦
          w j) ν (uniformTorusBoxMeasure d) :=
        measurePreserving_eval (fun _ ↦ uniformTorusBoxMeasure d) j
      rw [measureReal_def,
        hmp_j.measure_preimage (measurableSet_torusBall d x₀ ε).nullMeasurableSet,
        ← measureReal_def]
      exact uniformTorusBoxMeasure_real_torusBall hx₀ hε hε1
    have hs_ne : (Finset.univ : Finset {j : Fin n // j ≠ i}).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ, hcard_ne]; omega)
    have hbern := bernstein_bernoulli_lower_tail hY_indep hs_ne hY_meas hY_bool hY_mean hp_pos
    have hdeg_eq : ∀ w : {k : Fin n // k ≠ i} → EuclideanSpace ℝ (Fin d),
        (rggDegree ε (meqv.symm (x₀, w)) i : ℝ) = ∑ j : {k : Fin n // k ≠ i}, Y j w := by
      intro w
      classical
      rw [rggDegree_def, rggNeighbors_piSplitAt_symm, Finset.card_map, Finset.card_filter,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Y]; split_ifs <;> simp
    have hset_eq : {w | (x₀, w) ∈ E'} =
        {w | ∑ j : {k : Fin n // k ≠ i}, Y j w ≤ ((n - 1 : ℕ) : ℝ) * p / 2} := by
      ext w
      simp only [E', E, Set.mem_preimage, Set.mem_ofPred_eq, hdeg_eq w]
    change ν.real {w | (x₀, w) ∈ E'} ≤ _
    rw [hset_eq]
    have hcard_univ : (Finset.univ : Finset {j : Fin n // j ≠ i}).card = n - 1 := by
      rw [Finset.card_univ, hcard_ne]
    simpa only [hcard_univ] using hbern
  rw [hE_eq, measureReal_def, Measure.prod_apply hE'_meas]
  have hle_lint : ∫⁻ x₀, (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d)
        (Prod.mk x₀ ⁻¹' E') ∂(uniformTorusBoxMeasure d) ≤
      ENNReal.ofReal (Real.exp (-(3 / 28 : ℝ) * ((n - 1 : ℕ) : ℝ) * p)) := by
    have hae : ∀ᵐ x₀ ∂(uniformTorusBoxMeasure d),
        (Measure.pi fun _ : {j : Fin n // j ≠ i} ↦ uniformTorusBoxMeasure d)
          (Prod.mk x₀ ⁻¹' E') ≤
        ENNReal.ofReal (Real.exp (-(3 / 28 : ℝ) * ((n - 1 : ℕ) : ℝ) * p)) := by
      filter_upwards [uniformTorusBoxMeasure_ae_mem_torusBox d] with x₀ hx₀
      have heq_pre : Prod.mk x₀ ⁻¹' E' = {w | (x₀, w) ∈ E'} := rfl
      rw [heq_pre, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hslice_bound x₀ hx₀)
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_lint

/-- **Two-sided Bernstein degree tail bound**: for `n ≥ 2` i.i.d. uniform
points `X : Fin n → Ω → EuclideanSpace ℝ (Fin d)` on `(Ω, P)`, `0 < ε < 1`, and `0 < lam`,
`P.real {ω | ∃ i : Fin n, lam ≤ |N_i(ω) - (n - 1) * (σ_d ε^d / (2π)^d)|} ≤
2 * n * exp (-lam ^ 2 / (2 * (v + lam / 3)))`. -/
theorem rggDegree_bernstein_bound {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 2 ≤ n) {ε lam : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hlam : 0 < lam)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin n, Measure.map (X i) P = uniformTorusBoxMeasure d) :
    let v : ℝ := ((n - 1 : ℕ) : ℝ) * (unitBallVolume d * ε ^ d / (2 * Real.pi) ^ d)
    P.real {ω | ∃ i : Fin n,
        lam ≤ |(rggDegree ε (fun j ↦ X j ω) i : ℝ) - v|} ≤
      2 * (n : ℝ) * Real.exp (-lam ^ 2 / (2 * (v + lam / 3))) := by
  intro v
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hX_meas : ∀ j : Fin n, AEMeasurable (X j) P :=
    fun j ↦ aemeasurable_of_map_eq_uniform (h_law j)
  have hpi := map_iid_uniform h_indep h_law
  have hunion : {ω | ∃ i : Fin n, lam ≤ |(rggDegree ε (fun j ↦ X j ω) i : ℝ) - v|} =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)),
        {ω | lam ≤ |(rggDegree ε (fun j ↦ X j ω) i : ℝ) - v|} := by
    ext ω; simp
  rw [hunion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ i : Fin n,
      P.real {ω | lam ≤ |(rggDegree ε (fun j ↦ X j ω) i : ℝ) - v|} ≤
        2 * Real.exp (-lam ^ 2 / (2 * (v + lam / 3))) := by
    intro i
    let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
      {x | lam ≤ |(rggDegree ε x i : ℝ) - v|}
    have hE_meas : MeasurableSet E :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          ((measurable_from_top.comp (measurable_rggDegree ε i)).sub_const _))
    have hpre : (fun ω j ↦ X j ω) ⁻¹' E =
        {ω | lam ≤ |(rggDegree ε (fun j ↦ X j ω) i : ℝ) - v|} := rfl
    rw [← hpre, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.mpr hX_meas) hE_meas,
      hpi, ← measureReal_def]
    exact bernstein_bernoulli_cond_bound hε hε1 hlam hn i
  calc
    ∑ i ∈ (Finset.univ : Finset (Fin n)),
        P.real {ω | lam ≤ |(rggDegree ε (fun j ↦ X j ω) i : ℝ) - v|}
      ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)),
          (2 * Real.exp (-lam ^ 2 / (2 * (v + lam / 3)))) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * (n : ℝ) * Real.exp (-lam ^ 2 / (2 * (v + lam / 3))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Lower-tail Bernstein degree union bound**: for `n ≥ 2` i.i.d. uniform torus points `X`
and `0 < ε < 1`,
`P.real {ω | ∃ i : Fin n, (rggDegree ε (fun j ↦ X j ω) i : ℝ) ≤ v / 2} ≤
n * Real.exp (-(3 / 28 : ℝ) * v)`, where `v = (n - 1) * (σ_d ε^d / (2π)^d)`. -/
theorem rggDegree_lower_tail_bound {n d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (h_indep : iIndepFun X P)
    (h_law : ∀ i : Fin n, Measure.map (X i) P = uniformTorusBoxMeasure d) :
    let v : ℝ := ((n - 1 : ℕ) : ℝ) * (unitBallVolume d * ε ^ d / (2 * Real.pi) ^ d)
    P.real {ω | ∃ i : Fin n, (rggDegree ε (fun j ↦ X j ω) i : ℝ) ≤ v / 2} ≤
      (n : ℝ) * Real.exp (-(3 / 28 : ℝ) * v) := by
  intro v
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  have hX_meas : ∀ j : Fin n, AEMeasurable (X j) P :=
    fun j ↦ aemeasurable_of_map_eq_uniform (h_law j)
  have hpi := map_iid_uniform h_indep h_law
  have hunion : {ω | ∃ i : Fin n, (rggDegree ε (fun j ↦ X j ω) i : ℝ) ≤ v / 2} =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)),
        {ω | (rggDegree ε (fun j ↦ X j ω) i : ℝ) ≤ v / 2} := by
    ext ω; simp
  rw [hunion]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ i : Fin n,
      P.real {ω | (rggDegree ε (fun j ↦ X j ω) i : ℝ) ≤ v / 2} ≤
        Real.exp (-(3 / 28 : ℝ) * v) := by
    intro i
    let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
      {x | (rggDegree ε x i : ℝ) ≤ v / 2}
    have hE_meas : MeasurableSet E :=
      measurableSet_le (measurable_from_top.comp (measurable_rggDegree ε i)) measurable_const
    have hpre : (fun ω j ↦ X j ω) ⁻¹' E =
        {ω | (rggDegree ε (fun j ↦ X j ω) i : ℝ) ≤ v / 2} := rfl
    rw [← hpre, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (aemeasurable_pi_iff.mpr hX_meas) hE_meas,
      hpi, ← measureReal_def]
    simpa [v, mul_assoc] using bernstein_bernoulli_cond_lower_bound hε hε1 hn i
  calc
    ∑ i ∈ (Finset.univ : Finset (Fin n)),
        P.real {ω | (rggDegree ε (fun j ↦ X j ω) i : ℝ) ≤ v / 2}
      ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)), Real.exp (-(3 / 28 : ℝ) * v) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * Real.exp (-(3 / 28 : ℝ) * v) := by
        simp [Finset.sum_const, nsmul_eq_mul]

end DegreeConcentration

end Papers.arxiv_2402_15311

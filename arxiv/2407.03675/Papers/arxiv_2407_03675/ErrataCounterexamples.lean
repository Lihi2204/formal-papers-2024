module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "Characterization of weakly
   porous sets via dyadic coverings", arXiv:2407.03675v2, https://arxiv.org/abs/2407.03675.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03675.DyadicCube
public import Papers.arxiv_2407_03675.SummationAndEntropy
public import PaperLib.Topology.MetricSpace.UniformPorosity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counterexamples for Source Discrepancies (`EuclideanSpace ℝ (Fin 1)` and `Fin 5`)

Formal `sorry`-free counterexamples proved under standard Lean axioms, witnessing the errata items
in `README.md#formalization-notes` for `main.tex`
(`arXiv:2407.03675v2`):

1. **Omitted $R \cap E \neq \emptyset$ hypothesis**: `singletonZero = {0}` with `farUnitCube`,
   `farDyadicCube`, and `farBigCube` refutes the unguarded Proposition 2 estimates and the
   unguarded forward directions of Theorem 6(i) and Theorem 7(i).
2. **Infinite entropy**: `infiniteEntropySet` on `Cube.unit 1` gives `¬ IntegrableOn`,
   `¬ Summable`, and both extended-real quantities equal `⊤` (`+∞ - +∞` indeterminate in the
   finite real inequality of Proposition 2, Equation (5)).
3. **Remark 1 distribution formula edge cases**: disjointness on `shiftedCube 2 (1 / 2)`,
   `diam(R) > 1` on `[0, 4/5)^5` despite $\ell(R) < 1$ and $R \cap E \neq \emptyset$, and
   divergence to `+∞` on `halfUnitCube` (`[0, 1/2)`) when interpreted as a finite real integral.

The fat Cantor counterexample (`svcSet`) for $|\overline{E}| = 0$ lives in
`Papers/arxiv-2407.03675/ErrataCounterexamplesSVC.lean`.

## Source correspondence

- `main.tex` (`arXiv:2407.03675v2`, Remark 1, Proposition 2 /
  `p_en`, Theorem 6 / `t_main`, and Theorem 7 / `cor3`); see `README.md#formalization-notes`.

## Formalization notes

Formal counterexamples for items 1, 2, and 4 of `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2407_03675

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-! ### 1D Coordinate Isometry and Measure Utilities -/

section Coord1D

/-- Canonical embedding of a real number into `EuclideanSpace ℝ (Fin 1)`. -/
def pt1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ t)
@[simp] lemma pt1_apply (t : ℝ) (i : Fin 1) : pt1 t i = t := rfl
@[simp] lemma pt1_zero : pt1 0 = 0 := by ext i; simp
@[simp] lemma pt1_coord0 (x : EuclideanSpace ℝ (Fin 1)) : pt1 (x 0) = x := by
  ext i; fin_cases i; rfl
lemma dist_eq_abs_coord0 (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]
private lemma continuous_coord0 : Continuous (fun x : E1 ↦ x 0) :=
  (Isometry.of_dist_eq fun x y ↦ by rw [dist_eq_abs_coord0, Real.dist_eq]).continuous
private lemma coord0_measurePreserving : MeasurePreserving (fun x : E1 ↦ x 0) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
lemma cube1_coe_eq (Q : Cube 1) :
    (Q : Set (EuclideanSpace ℝ (Fin 1))) =
      {x | x 0 ∈ Ico (Q.origin 0) (Q.origin 0 + Q.side)} := by
  ext x; simp only [Cube.mem_coe_iff, mem_ofPred_eq, mem_Ico]
  exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
@[simp] lemma cube1_vol_eq (Q : Cube 1) : Q.vol = Q.side := by rw [Cube.vol_def, pow_one]
lemma isClosed_preimage_coord0 {S : Set ℝ} (hS : IsClosed S) :
    IsClosed {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ S} := hS.preimage continuous_coord0
lemma interior_preimage_coord0_empty {S : Set ℝ} (hS : interior S = ∅) :
    interior {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ S} = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hx0 := mem_interior.mpr ⟨Metric.ball (x 0) r, fun t ht ↦ by
    have hm : pt1 t ∈ interior {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ S} := hball <| by
      rw [Metric.mem_ball, dist_eq_abs_coord0, pt1_apply]
      simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    simpa [pt1_apply] using interior_subset hm, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  rw [hS] at hx0; exact hx0
lemma volume_preimage_coord0 {S : Set ℝ} (hS : MeasurableSet S) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ S} = volume S :=
  coord0_measurePreserving.measure_preimage hS.nullMeasurableSet
private lemma ennreal_eq_top_of_forall_ofReal_le {X : ℝ≥0∞}
    (hall : ∀ B : ℝ, ENNReal.ofReal B ≤ X) : X = ⊤ := by
  by_contra htop; have := (ENNReal.ofReal_le_iff_le_toReal htop).mp (hall (X.toReal + 1)); linarith

end Coord1D

/-! ### Counterexample 1: Omitted $R \cap E \neq \emptyset$ Hypothesis -/

section CounterexampleEmptyIntersection

/-- The singleton `{0}` in `EuclideanSpace ℝ (Fin 1)`. -/
def singletonZero : Set (EuclideanSpace ℝ (Fin 1)) := {0}
lemma singletonZero_nonempty : singletonZero.Nonempty := ⟨0, rfl⟩
lemma isClosed_singletonZero : IsClosed singletonZero := isClosed_singleton
lemma volume_closure_singletonZero : volume (closure singletonZero) = 0 := by
  rw [isClosed_singletonZero.closure_eq, singletonZero, measure_singleton]
lemma isUniformlyPorous_singletonZero : Metric.IsUniformlyPorous singletonZero :=
  Metric.isUniformlyPorous_singleton 0

/-- Every cube in `EuclideanSpace ℝ (Fin 1)` admits a largest `singletonZero`-free dyadic subcube
covering at least half its volume. -/
theorem largestFreeCube_vol_singletonZero (R : Cube 1) :
    ∃ M : Cube 1, R.IsLargestFreeCube singletonZero M ∧ R.vol ≤ 2 * M.vol := by
  obtain ⟨M, hM⟩ := R.isLargestFreeCube_of_volume_closure_eq_zero volume_closure_singletonZero
  refine ⟨M, hM, ?_⟩; rw [cube1_vol_eq, cube1_vol_eq]
  by_cases hhit : ((R : Set E1) ∩ singletonZero).Nonempty
  · let Q₀ := R.subcube 1 (fun _ ↦ 0); let Q₁ := R.subcube 1 (fun _ ↦ 1)
    have hdisj : Disjoint (Q₀ : Set E1) Q₁ :=
      R.disjoint_subcube_of_ne 1 (fun h ↦ by have h0 := congrFun h 0; norm_num at h0)
    by_cases h0 : (0 : E1) ∈ (Q₀ : Set E1)
    · have := hM.2.2 Q₁ (R.subcube_mem_dyadicDecomp 1 _)
        (Set.disjoint_singleton_right.mpr fun h1 ↦ Set.disjoint_left.mp hdisj h0 h1)
      simp only [Q₁, Cube.subcube_side] at this; linarith
    · have := hM.2.2 Q₀ (R.subcube_mem_dyadicDecomp 1 _) (Set.disjoint_singleton_right.mpr h0)
      simp only [Q₀, Cube.subcube_side] at this; linarith
  · have := hM.2.2 R R.self_mem_dyadicDecomp
      (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hhit))
    linarith [R.side_pos]

/-- Half-open 1D cube `[a, a + s)` in `EuclideanSpace ℝ (Fin 1)`. -/
def shiftedCube (a s : ℝ) (hs : 0 < s) : Cube 1 where origin _ := a; side := s; side_pos := hs
@[simp] lemma shiftedCube_origin (a s : ℝ) (hs : 0 < s) (i : Fin 1) :
    (shiftedCube a s hs).origin i = a := rfl
@[simp] lemma shiftedCube_side (a s : ℝ) (hs : 0 < s) : (shiftedCube a s hs).side = s := rfl
lemma shiftedCube_vol (a s : ℝ) (hs : 0 < s) : (shiftedCube a s hs).vol = s := by
  rw [Cube.vol_def, pow_one]; rfl
lemma disjoint_shiftedCube_singletonZero {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Disjoint (shiftedCube a s hs : Set (EuclideanSpace ℝ (Fin 1))) singletonZero := by
  rw [singletonZero, Set.disjoint_singleton_right, Cube.mem_coe_iff]
  intro h; have h0 := (h 0).1; simp only [shiftedCube_origin, PiLp.zero_apply] at h0; linarith
lemma maximalFree_shiftedCube_singletonZero {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (shiftedCube a s hs).maximalFree singletonZero = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun Q' ⟨_, _, _, ⟨_y, hypar, hyE⟩⟩ ↦
    Set.disjoint_left.mp (disjoint_shiftedCube_singletonZero ha hs)
      (Cube.subset_of_mem_dyadicDecomp
          ((shiftedCube a s hs).dyadicParent_mem_dyadicDecomp Q') hypar)
      hyE
lemma isLargestFreeCube_shiftedCube_singletonZero {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (shiftedCube a s hs).IsLargestFreeCube singletonZero (shiftedCube a s hs) :=
  ⟨Cube.self_mem_dyadicDecomp _, disjoint_shiftedCube_singletonZero ha hs, fun _ hQD _ ↦ by
    rw [Cube.side_eq_of_mem_dyadicDecomp hQD]
    exact div_le_self (shiftedCube a s hs).side_pos.le (one_le_pow₀ one_le_two)⟩
lemma infDist_singletonZero (x : EuclideanSpace ℝ (Fin 1)) :
    Metric.infDist x singletonZero = |x 0| := by
  rw [singletonZero, Metric.infDist_singleton, dist_eq_abs_coord0, PiLp.zero_apply, sub_zero]
private noncomputable abbrev logInf0 (x : E1) : ℝ :=
  Real.logb 2 (1 / Metric.infDist x singletonZero)
private lemma logb_infDist_shiftedCube_bounds {a s : ℝ} (ha : 0 < a) (hs : 0 < s) {x : E1}
    (hx : x ∈ (shiftedCube a s hs : Set E1)) :
    Real.logb 2 (1 / (a + s)) ≤ logInf0 x ∧ logInf0 x ≤ Real.logb 2 (1 / a) := by
  have hx0 := Cube.mem_coe_iff.mp hx 0; simp only [shiftedCube_origin, shiftedCube_side] at hx0
  rw [logInf0, infDist_singletonZero, abs_of_pos (ha.trans_le hx0.1)]
  exact ⟨Real.logb_le_logb_of_le one_lt_two (by positivity)
      (one_div_le_one_div_of_le (ha.trans_le hx0.1) hx0.2.le),
    Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr (ha.trans_le hx0.1))
      (one_div_le_one_div_of_le ha hx0.1)⟩
private lemma integral_logb_infDist_shiftedCube_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ x in (shiftedCube a s hs : Set E1), logInf0 x ≤
      Real.logb 2 (1 / a) * (shiftedCube a s hs).vol := by
  let R := shiftedCube a s hs
  have _ : IsFiniteMeasure (volume.restrict (R : Set E1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact R.volume_ne_top.lt_top⟩
  have hm : Measurable logInf0 :=
    ((measurable_const.div
      (Metric.continuous_infDist_pt singletonZero).measurable).log).div measurable_const
  have hint : IntegrableOn logInf0 (R : Set E1) volume := by
    refine Integrable.of_bound hm.aestronglyMeasurable
      (max |Real.logb 2 (1 / (a + s))| |Real.logb 2 (1 / a)|) ?_
    filter_upwards [ae_restrict_mem R.measurableSet] with x hxR
    obtain ⟨hlo, hhi⟩ := logb_infDist_shiftedCube_bounds ha hs hxR; rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (Real.logb 2 (1 / (a + s))),
        le_max_left |Real.logb 2 (1 / (a + s))| |Real.logb 2 (1 / a)|],
      by linarith [le_abs_self (Real.logb 2 (1 / a)),
        le_max_right |Real.logb 2 (1 / (a + s))| |Real.logb 2 (1 / a)|]⟩
  exact (setIntegral_mono_on hint (integrableOn_const R.volume_ne_top) R.measurableSet
    fun _ hx ↦ (logb_infDist_shiftedCube_bounds ha hs hx).2).trans_eq (by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, R.toReal_volume_eq, mul_comm])
private lemma essInf_logb_infDist_shiftedCube_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    essInf logInf0 (volume.restrict (shiftedCube a s hs : Set E1)) ≤ Real.logb 2 (1 / a) := by
  let R := shiftedCube a s hs
  have _ : (ae (volume.restrict (R : Set E1))).NeBot := ae_neBot.mpr fun h0 ↦
    R.volume_pos.ne' (by simpa using congrArg (fun m ↦ m (R : Set _)) h0)
  have hae : logInf0 ≤ᵐ[volume.restrict (R : Set E1)] fun _ ↦ Real.logb 2 (1 / a) := by
    filter_upwards [ae_restrict_mem R.measurableSet] with x hxR
    exact (logb_infDist_shiftedCube_bounds ha hs hxR).2
  have hbdd : IsBoundedUnder (· ≥ ·) (ae (volume.restrict (R : Set E1))) logInf0 := by
    refine ⟨Real.logb 2 (1 / (a + s)), ?_⟩; rw [eventually_map]
    filter_upwards [ae_restrict_mem R.measurableSet] with x hxR
    exact (logb_infDist_shiftedCube_bounds ha hs hxR).1
  exact Filter.liminf_le_of_frequently_le hae.frequently hbdd
private lemma sInf_logb_infDist_shiftedCube_le {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    sInf (logInf0 '' (shiftedCube a s hs : Set E1)) ≤ Real.logb 2 (1 / a) := by
  have hbdd : BddBelow (logInf0 '' (shiftedCube a s hs : Set E1)) :=
    ⟨Real.logb 2 (1 / (a + s)), fun _ ⟨_, hxR, heq⟩ ↦
      heq ▸ (logb_infDist_shiftedCube_bounds ha hs hxR).1⟩
  exact (csInf_le hbdd ⟨(shiftedCube a s hs).center, (shiftedCube a s hs).center_mem, rfl⟩).trans
    (logb_infDist_shiftedCube_bounds ha hs (shiftedCube a s hs).center_mem).2
private lemma tsum_maximalFree_shiftedCube_singletonZero {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (∑' Q' : (shiftedCube a s hs).maximalFree singletonZero,
      Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) = 0 := by
  let _ : IsEmpty ((shiftedCube a s hs).maximalFree singletonZero) := by
    rw [maximalFree_shiftedCube_singletonZero ha hs]; infer_instance
  exact tsum_empty
private lemma logb_inv_two_pow (k : ℕ) : Real.logb 2 (1 / (2 : ℝ) ^ k) = -(k : ℝ) := by
  rw [one_div, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- Unit cube `[2^N, 2^N + 1)` disjoint from `singletonZero`. -/
def farUnitCube (N : ℕ) : Cube 1 := shiftedCube ((2 : ℝ) ^ N) 1 zero_lt_one
/-- Dyadic-scale cube `[2^N, 2^(N+1))` disjoint from `singletonZero`. -/
def farDyadicCube (N : ℕ) : Cube 1 :=
    shiftedCube ((2 : ℝ) ^ N) ((2 : ℝ) ^ N) (pow_pos zero_lt_two N)
/-- Distant dyadic-scale cube `[2^(2N), 2^(2N) + 2^N)` disjoint from `singletonZero`. -/
def farBigCube (N : ℕ) : Cube 1 :=
  shiftedCube ((2 : ℝ) ^ (2 * N)) ((2 : ℝ) ^ N) (pow_pos zero_lt_two N)

/-- Counterexample showing the unguarded entropy-integral approximation fails on `singletonZero`
when the cube is disjoint from `singletonZero`. -/
theorem entropy_sum_dist_counterexample_singletonZero (C : ℝ) :
    ∃ R : Cube 1, R.vol = 1 ∧ Disjoint (R : Set (EuclideanSpace ℝ (Fin 1))) singletonZero ∧
      R.maximalFree singletonZero = ∅ ∧
      (∑' Q' : R.maximalFree singletonZero, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) = 0 ∧
      C * R.vol < |(∑' Q' : R.maximalFree singletonZero, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) -
        ∫ x in (R : Set (EuclideanSpace ℝ (Fin 1))),
          Real.logb 2 (1 / Metric.infDist x singletonZero)| := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos zero_lt_two N
  have htsum := tsum_maximalFree_shiftedCube_singletonZero h2N zero_lt_one
  have hint := integral_logb_infDist_shiftedCube_le h2N zero_lt_one
  rw [logb_inv_two_pow, shiftedCube_vol, mul_one] at hint
  refine ⟨farUnitCube N, by simp [farUnitCube], disjoint_shiftedCube_singletonZero h2N zero_lt_one,
    maximalFree_shiftedCube_singletonZero h2N zero_lt_one, htsum, ?_⟩
  dsimp only [farUnitCube]; rw [htsum, zero_sub, abs_neg, shiftedCube_vol, mul_one]
  exact ((le_max_left C 0).trans_lt hN).trans_le (le_trans (by linarith) (neg_le_abs _))

/-- Counterexample showing the unguarded pointwise-infimum estimate fails on `singletonZero` when
the cube is disjoint from `singletonZero`. -/
theorem largestFree_sInf_counterexample_singletonZero (C : ℝ) :
    ∃ R M : Cube 1, R.IsLargestFreeCube singletonZero M ∧
      C < |Real.logb 2 (1 / M.side) -
        sInf ((fun x ↦ Real.logb 2 (1 / Metric.infDist x singletonZero)) ''
          (R : Set (EuclideanSpace ℝ (Fin 1))))| := by
  obtain ⟨N, hN⟩ := exists_nat_gt C; have h2N : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos zero_lt_two N
  have hsInf := sInf_logb_infDist_shiftedCube_le h2N zero_lt_one; rw [logb_inv_two_pow] at hsInf
  refine ⟨farUnitCube N, farUnitCube N,
    isLargestFreeCube_shiftedCube_singletonZero h2N zero_lt_one, ?_⟩
  change C < |Real.logb 2 (1 / (farUnitCube N).side) - sInf (logInf0 '' _)|
  dsimp only [farUnitCube]; rw [shiftedCube_side, div_one, Real.logb_one, zero_sub, abs_neg]
  exact hN.trans_le (le_trans (by linarith) (neg_le_abs _))

/-- Simultaneous counterexample using `farBigCube N` (`[2^(2N), 2^(2N) + 2^N)`). -/
theorem farBigCube_simultaneous_counterexample (C : ℝ) :
    ∃ R M : Cube 1, R.IsLargestFreeCube singletonZero M ∧
      Disjoint (R : Set (EuclideanSpace ℝ (Fin 1))) singletonZero ∧
      C * R.vol < |(∑' Q' : R.maximalFree singletonZero, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) -
        ∫ x in (R : Set (EuclideanSpace ℝ (Fin 1))),
           Real.logb 2 (1 / Metric.infDist x singletonZero)| ∧
      C < |Real.logb 2 (1 / M.side) -
        essInf (fun x ↦ Real.logb 2 (1 / Metric.infDist x singletonZero))
          (volume.restrict (R : Set (EuclideanSpace ℝ (Fin 1))))| ∧
      (Real.logb 2 (1 / R.side) + C) * R.vol <
        (∑' Q' : R.maximalFree singletonZero, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
      (Real.logb 2 (1 / M.side) + C) * R.vol <
        (∑' Q' : R.maximalFree singletonZero, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0)
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos zero_lt_two N
  have h22N : (0 : ℝ) < (2 : ℝ) ^ (2 * N) := pow_pos zero_lt_two (2 * N)
  have htsum := tsum_maximalFree_shiftedCube_singletonZero h22N h2N
  have hlog_orig : Real.logb 2 (1 / (2 : ℝ) ^ (2 * N)) = -(2 * (N : ℝ)) := by
    rw [logb_inv_two_pow]; push_cast; ring
  have hlog_side : Real.logb 2 (1 / (farBigCube N).side) = -(N : ℝ) := logb_inv_two_pow N
  have hint_le := integral_logb_infDist_shiftedCube_le h22N h2N; rw [hlog_orig] at hint_le
  have hess_le := essInf_logb_infDist_shiftedCube_le h22N h2N; rw [hlog_orig] at hess_le
  have hC_lt_N : C < (N : ℝ) := (le_max_left C 0).trans_lt hN
  refine ⟨farBigCube N, farBigCube N, isLargestFreeCube_shiftedCube_singletonZero h22N h2N,
    disjoint_shiftedCube_singletonZero h22N h2N, ?_, ?_, ?_, ?_⟩
  · change C * (farBigCube N).vol < |∑' Q' : _, _ - ∫ x in _, logInf0 x|
    dsimp only [farBigCube] at hint_le ⊢; rw [htsum, zero_sub, abs_neg]
    have h1 : C * (shiftedCube ((2 : ℝ) ^ (2 * N)) ((2 : ℝ) ^ N) h2N).vol <
        (2 * (N : ℝ)) * (shiftedCube ((2 : ℝ) ^ (2 * N)) ((2 : ℝ) ^ N) h2N).vol :=
      mul_lt_mul_of_pos_right (by linarith) (farBigCube N).vol_pos
    exact (h1.trans_le (by linarith [hint_le])).trans_le (neg_le_abs _)
  · change C < |Real.logb 2 (1 / (farBigCube N).side) - essInf logInf0 _|
    dsimp only [farBigCube] at hlog_side ⊢; rw [hlog_side, abs_sub_comm]
    exact (hC_lt_N.trans_le (by linarith [hess_le])).trans_le (neg_le_abs _)
  · dsimp only [farBigCube] at hlog_side ⊢; rw [htsum, hlog_side]
    exact mul_neg_of_neg_of_pos (by linarith) (farBigCube N).vol_pos
  · dsimp only [farBigCube] at hlog_side ⊢; rw [htsum, hlog_side]
    exact mul_neg_of_neg_of_pos (by linarith) (farBigCube N).vol_pos

/-- Counterexample showing the unguarded essential-infimum estimate fails on `singletonZero`. -/
theorem largestFree_essInf_counterexample_singletonZero (C : ℝ) :
    ∃ R M : Cube 1, R.IsLargestFreeCube singletonZero M ∧
      C < |Real.logb 2 (1 / M.side) -
        essInf (fun x ↦ Real.logb 2 (1 / Metric.infDist x singletonZero))
          (volume.restrict (R : Set (EuclideanSpace ℝ (Fin 1))))| :=
  let ⟨R, M, hM, _, _, h, _, _⟩ := farBigCube_simultaneous_counterexample C; ⟨R, M, hM, h⟩

/-- Counterexample showing the unguarded forward dyadic entropy inequalities fail on
`singletonZero`. -/
theorem dyadic_entropy_forward_counterexample_singletonZero (C : ℝ) :
    ∃ R M : Cube 1, R.IsLargestFreeCube singletonZero M ∧
      (Real.logb 2 (1 / R.side) + C) * R.vol <
        (∑' Q' : R.maximalFree singletonZero, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
      (Real.logb 2 (1 / M.side) + C) * R.vol <
        (∑' Q' : R.maximalFree singletonZero, Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) :=
  let ⟨R, M, hM, _, _, _, h1, h2⟩ := farBigCube_simultaneous_counterexample C; ⟨R, M, hM, h1, h2⟩

end CounterexampleEmptyIntersection

/-! ### Counterexample 2: Infinite Entropy and Vacuous Real Difference Collapse -/

section CounterexampleInfiniteEntropy

/-- Sequence `1 / Real.log (n + 4)` strictly decreasing to `0` inside `(0, 1)`. -/
noncomputable def seqInf (n : ℕ) : ℝ := 1 / Real.log ((n : ℝ) + 4)
/-- Gap length `seqInf n - seqInf (n + 1)` between consecutive points of `seqInf`. -/
noncomputable def gapInf (n : ℕ) : ℝ := seqInf n - seqInf (n + 1)
/-- 1D countable closed null set `{0} ∪ {seqInf n | n : ℕ}` in `[0, 1)` with infinite entropy. -/
noncomputable def infiniteEntropy1D : Set ℝ := {0} ∪ Set.range seqInf
/-- Countable closed null subset of `Cube.unit 1` with infinite distance entropy. -/
noncomputable def infiniteEntropySet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ infiniteEntropy1D}
/-- Open gap interval `(seqInf (n + 1), seqInf n)` inside `Cube.unit 1`. -/
noncomputable def openGapInf (n : ℕ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Ioo (seqInf (n + 1)) (seqInf n)}

private lemma one_lt_log_add_four (n : ℕ) : (1 : ℝ) < Real.log ((n : ℝ) + 4) :=
  ((Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1)
    (Real.exp_one_lt_d9.trans (by norm_num)))).trans_le
    (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ (n : ℝ) + 4))
private lemma log_add_four_pos (n : ℕ) : 0 < Real.log ((n : ℝ) + 4) :=
  zero_lt_one.trans (one_lt_log_add_four n)
lemma seqInf_pos (n : ℕ) : 0 < seqInf n := one_div_pos.mpr (log_add_four_pos n)
lemma seqInf_lt_one (n : ℕ) : seqInf n < 1 :=
  (div_lt_one (log_add_four_pos n)).mpr (one_lt_log_add_four n)
lemma strictAnti_seqInf : StrictAnti seqInf := strictAnti_nat_of_succ_lt fun n ↦ by
  rw [seqInf, seqInf, one_div_lt_one_div (log_add_four_pos (n + 1)) (log_add_four_pos n)]
  push_cast; exact Real.log_lt_log (by positivity) (by linarith)
lemma gapInf_pos (n : ℕ) : 0 < gapInf n := sub_pos.mpr (strictAnti_seqInf (Nat.lt_succ_self n))
lemma tendsto_seqInf_zero : Tendsto seqInf atTop (𝓝 0) := by
  have heq : seqInf = fun n : ℕ ↦ (Real.log ((n : ℝ) + 4))⁻¹ := by ext n; simp [seqInf]
  rw [heq]; exact (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).inv_tendsto_atTop
lemma isClosed_infiniteEntropy1D : IsClosed infiniteEntropy1D := by
  refine isSeqClosed_iff_isClosed.mp fun u L hu hu_lim ↦ ?_
  by_cases hL : L = 0; · exact .inl hL
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp tendsto_seqInf_zero) (|L| / 2) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu_lim) (|L| / 2) (by positivity)
  have hev : ∀ n ≥ N, u n ∈ ((Finset.range M).image seqInf : Set ℝ) := fun n hn ↦ by
    have hdist : |u n - L| < |L| / 2 := by simpa [Real.dist_eq] using hN n hn
    have hbig : |L| / 2 < |u n| := by
      have := abs_add_le (L - u n) (u n); rw [sub_add_cancel, abs_sub_comm] at this; linarith
    rcases hu n with h0 | ⟨k, hk⟩
    · exfalso; rw [h0, abs_zero] at hbig; linarith [abs_pos.mpr hL]
    · rw [← hk] at hbig ⊢; have hk_lt : k < M := by
        by_contra hk_ge; push Not at hk_ge; have hs := hM k hk_ge
        rw [Real.dist_eq, sub_zero, abs_of_pos (seqInf_pos k)] at hs
        rw [abs_of_pos (seqInf_pos k)] at hbig; linarith
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩)
  rcases Finset.mem_image.mp (Finset.mem_coe.mp
    (((Finset.range M).image seqInf).isClosed.mem_of_tendsto hu_lim
      (eventually_atTop.mpr ⟨N, hev⟩))) with ⟨k, _, hk⟩
  exact .inr ⟨k, hk⟩
lemma isClosed_infiniteEntropySet : IsClosed infiniteEntropySet :=
  isClosed_preimage_coord0 isClosed_infiniteEntropy1D
lemma countable_infiniteEntropySet : infiniteEntropySet.Countable := by
  have himg : infiniteEntropySet = pt1 '' infiniteEntropy1D := by
    ext x; exact ⟨fun hx ↦ ⟨x 0, hx, pt1_coord0 x⟩, fun ⟨_, ht, h⟩ ↦ h ▸ ht⟩
  rw [himg]; exact ((Set.countable_singleton 0).union (Set.countable_range seqInf)).image pt1
lemma volume_closure_infiniteEntropySet : volume (closure infiniteEntropySet) = 0 := by
  rw [isClosed_infiniteEntropySet.closure_eq]
  exact countable_infiniteEntropySet.measure_zero volume
lemma infiniteEntropySet_nonempty : infiniteEntropySet.Nonempty := ⟨0, Or.inl rfl⟩
lemma unit_inter_infiniteEntropySet_nonempty :
    ((Cube.unit 1 : Set (EuclideanSpace ℝ (Fin 1))) ∩ infiniteEntropySet).Nonempty :=
  ⟨0, fun _ ↦ by simp only [Cube.unit_origin, Pi.zero_apply, Cube.unit_side, zero_add]; norm_num,
    Or.inl rfl⟩
private lemma gInf_bd (n : ℕ) :
    1 / (((n : ℝ) + 5) * (Real.log ((n : ℝ) + 5)) ^ 2) ≤ gapInf n ∧
      gapInf n ≤ 1 / ((n : ℝ) + 4) := by
  have h4pos := log_add_four_pos n; have h4gt := one_lt_log_add_four n
  have h45 := Real.log_le_log (by positivity) (by linarith : (n : ℝ) + 4 ≤ n + 5)
  have h5pos : 0 < Real.log ((n : ℝ) + 5) := h4pos.trans_le h45
  have h5' : Real.log (((n + 1 : ℕ) : ℝ) + 4) = Real.log ((n : ℝ) + 5) := by
    congr 1; push_cast; ring
  have heq : gapInf n = Real.log (((n : ℝ) + 5) / ((n : ℝ) + 4)) /
      (Real.log ((n : ℝ) + 4) * Real.log ((n : ℝ) + 5)) := by
    rw [gapInf, seqInf, seqInf, h5', Real.log_div (by positivity) (by positivity)]
    field_simp [h4pos.ne', h5pos.ne']
  rw [heq]; constructor
  · have h1 := Real.one_sub_inv_le_log_of_pos (x := ((n : ℝ) + 5) / ((n : ℝ) + 4)) (by positivity)
    have hid : 1 - (((n : ℝ) + 5) / ((n : ℝ) + 4))⁻¹ = 1 / ((n : ℝ) + 5) := by field_simp; ring
    have h1' : 1 / ((n : ℝ) + 5) ≤ Real.log (((n : ℝ) + 5) / ((n : ℝ) + 4)) := by linarith
    have hsq : Real.log ((n : ℝ) + 4) * Real.log ((n : ℝ) + 5) ≤ (Real.log ((n : ℝ) + 5)) ^ 2 :=
      (sq (Real.log ((n : ℝ) + 5))).symm ▸ mul_le_mul_of_nonneg_right h45 h5pos.le
    have hA := div_le_div_of_nonneg_right h1' (sq_nonneg (Real.log ((n : ℝ) + 5)))
    have hnn : 0 ≤ Real.log (((n : ℝ) + 5) / ((n : ℝ) + 4)) :=
      Real.log_nonneg ((one_le_div (by positivity : (0 : ℝ) < (n : ℝ) + 4)).mpr (by linarith))
    have hB := div_le_div_of_nonneg_left hnn (mul_pos h4pos h5pos) hsq
    rw [div_div] at hA; exact hA.trans hB
  · have h1 := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 5) / ((n : ℝ) + 4)) (by positivity)
    have hid : ((n : ℝ) + 5) / ((n : ℝ) + 4) - 1 = 1 / ((n : ℝ) + 4) := by field_simp; ring
    have hge : 1 ≤ Real.log ((n : ℝ) + 4) * Real.log ((n : ℝ) + 5) := by
      nlinarith [h4gt.trans_le h45]
    have hnn := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith :
      1 ≤ ((n : ℝ) + 5) / ((n : ℝ) + 4))
    exact (div_le_div_of_nonneg_left hnn zero_lt_one hge).trans (by simpa using h1.trans_eq hid)
private lemma gInf_ent (n : ℕ) :
    (1 / (2 * Real.log 2)) * (1 / (((n : ℝ) + 5) * Real.log ((n : ℝ) + 5))) ≤
      gapInf n * Real.logb 2 (1 / gapInf n) := by
  obtain ⟨hge, hle⟩ := gInf_bd n; have hlog2 := Real.log_pos one_lt_two
  have h5pos : 0 < Real.log ((n : ℝ) + 5) :=
    (log_add_four_pos n).trans_le (Real.log_le_log (by positivity) (by linarith))
  have hlog5_le : Real.log ((n : ℝ) + 5) ≤ 2 * Real.log ((n : ℝ) + 4) := by
    have hsq : (n : ℝ) + 5 ≤ ((n : ℝ) + 4) ^ 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
    exact (Real.log_le_log (by positivity) hsq).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog_inv := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) + 4)
    ((le_one_div (by positivity : (0 : ℝ) < (n : ℝ) + 4) (gapInf_pos n)).mpr hle)
  have hlogb_ge : Real.log ((n : ℝ) + 5) / (2 * Real.log 2) ≤ Real.logb 2 (1 / gapInf n) := by
    rw [Real.logb, div_le_div_iff₀ (mul_pos zero_lt_two hlog2) hlog2]; nlinarith
  exact (by field_simp [h5pos.ne', hlog2.ne'] :
    (1 / (2 * Real.log 2)) * (1 / (((n : ℝ) + 5) * Real.log ((n : ℝ) + 5))) =
      (1 / (((n : ℝ) + 5) * (Real.log ((n : ℝ) + 5)) ^ 2)) *
        (Real.log ((n : ℝ) + 5) / (2 * Real.log 2))).le.trans
    (mul_le_mul hge hlogb_ge (div_nonneg h5pos.le (mul_nonneg zero_le_two hlog2.le))
        (gapInf_pos n).le)
private lemma sum_gInf_gt (B : ℝ) :
    ∃ N : ℕ, B < ∑ n ∈ Finset.range N, gapInf n * Real.logb 2 (1 / gapInf n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hloglog : Tendsto (fun N : ℕ ↦ Real.log (Real.log ((N : ℝ) + 5))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hloglog
    (2 * Real.log 2 * (max B 0 + 1) + Real.log (Real.log 5))
  refine ⟨N, ?_⟩
  have hN' : B < (1 / (2 * Real.log 2)) *
      (Real.log (Real.log ((N : ℝ) + 5)) - Real.log (Real.log 5)) := by
    have hmul : 2 * Real.log 2 * (max B 0 + 1) ≤
        Real.log (Real.log ((N : ℝ) + 5)) - Real.log (Real.log 5) := by linarith [hN N le_rfl]
    have hdiv := (le_div_iff₀' (by positivity : 0 < 2 * Real.log 2)).mpr hmul
    rw [one_div_mul_eq_div]; linarith [le_max_left B 0]
  have htele : Real.log (Real.log ((N : ℝ) + 5)) - Real.log (Real.log 5) ≤
      ∑ n ∈ Finset.range N, 1 / (((n : ℝ) + 5) * Real.log ((n : ℝ) + 5)) := by
    have hsum := Finset.sum_range_sub (fun k : ℕ ↦ Real.log (Real.log ((k : ℝ) + 5))) N
    simp only [Nat.cast_zero, zero_add] at hsum; rw [← hsum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hx5 : 1 < Real.log ((n : ℝ) + 5) :=
      (one_lt_log_add_four n).trans_le (Real.log_le_log (by positivity) (by linarith))
    have hx6 : 1 < Real.log ((n : ℝ) + 6) :=
        hx5.trans_le (Real.log_le_log (by positivity) (by linarith))
    have h1 := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 6) / ((n : ℝ) + 5)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (x := Real.log ((n : ℝ) + 6) / Real.log ((n : ℝ) + 5))
      (div_pos (by linarith) (by linarith))
    rw [Real.log_div (by linarith) (by linarith)] at h2
    have hid1 : ((n : ℝ) + 6) / ((n : ℝ) + 5) - 1 = 1 / ((n : ℝ) + 5) := by field_simp; ring
    have hid2 : Real.log ((n : ℝ) + 6) / Real.log ((n : ℝ) + 5) - 1 =
        (Real.log ((n : ℝ) + 6) - Real.log ((n : ℝ) + 5)) / Real.log ((n : ℝ) + 5) := by
      field_simp [(by linarith : Real.log ((n : ℝ) + 5) ≠ 0)]
    rw [show (((n + 1 : ℕ) : ℝ) + 5) = (n : ℝ) + 6 by push_cast; ring]
    exact (by linarith : Real.log (Real.log ((n : ℝ) + 6)) - Real.log (Real.log ((n : ℝ) + 5)) ≤
      (Real.log ((n : ℝ) + 6) - Real.log ((n : ℝ) + 5)) / Real.log ((n : ℝ) + 5)).trans
      ((div_le_div_of_nonneg_right (by linarith) (by linarith)).trans_eq (div_div ..))
  exact hN'.trans_le ((mul_le_mul_of_nonneg_left htele (by positivity)).trans
    ((Finset.mul_sum ..).le.trans (Finset.sum_le_sum fun n _ ↦ gInf_ent n)))
private lemma ogap_sub (n : ℕ) : openGapInf n ⊆ (Cube.unit 1 : Set E1) := fun _ hx ↦ by
  rw [cube1_coe_eq, mem_ofPred_eq, Cube.unit_origin, Pi.zero_apply, Cube.unit_side, zero_add]
  exact ⟨(seqInf_pos (n + 1)).le.trans hx.1.le, hx.2.trans (seqInf_lt_one n)⟩
private lemma ogap_meas (n : ℕ) : MeasurableSet (openGapInf n) :=
  measurableSet_Ioo.preimage continuous_coord0.measurable
private lemma ogap_disj : Set.PairwiseDisjoint (univ : Set ℕ) openGapInf := by
  rw [Set.PairwiseDisjoint, Set.Pairwise]; intro m _ n _ hmn; change Disjoint _ _
  rw [Set.disjoint_left]; intro _ hxm hxn; rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact (hxn.2.trans_le (strictAnti_seqInf.antitone (Nat.succ_le_of_lt hlt))).not_gt hxm.1
  · exact (hxm.2.trans_le (strictAnti_seqInf.antitone (Nat.succ_le_of_lt hgt))).not_gt hxn.1
private lemma ogap_vol (n : ℕ) : volume (openGapInf n) = ENNReal.ofReal (gapInf n) := by
  change volume {x : E1 | x 0 ∈ Ioo (seqInf (n + 1)) (seqInf n)} = _
  rw [volume_preimage_coord0 measurableSet_Ioo, Real.volume_Ioo]; rfl
private lemma not_mem_ie {n : ℕ} {t : ℝ} (ht : t ∈ Ioo (seqInf (n + 1)) (seqInf n)) :
    t ∉ infiniteEntropy1D := by
  rintro (rfl | ⟨k, hk⟩)
  · exact (seqInf_pos (n + 1)).not_gt ht.1
  · rw [← hk] at ht; rcases le_or_gt k n with hle | hgt
    · exact (strictAnti_seqInf.antitone hle).not_gt ht.2
    · exact (strictAnti_seqInf.antitone (Nat.succ_le_of_lt hgt)).not_gt ht.1
private lemma infDist_ie_bd {n : ℕ} {x : E1} (hx : x ∈ openGapInf n) :
    0 < Metric.infDist x infiniteEntropySet ∧ Metric.infDist x infiniteEntropySet ≤ gapInf n := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hcl := (Metric.mem_closure_iff_infDist_zero infiniteEntropySet_nonempty).mpr
      (le_antisymm hle Metric.infDist_nonneg)
    rw [isClosed_infiniteEntropySet.closure_eq] at hcl; exact not_mem_ie hx hcl
  · refine (Metric.infDist_le_dist_of_mem (x := x) (Or.inr ⟨n, rfl⟩ :
      pt1 (seqInf n) ∈ infiniteEntropySet)).trans ?_
    rw [dist_eq_abs_coord0, pt1_apply, abs_of_neg (sub_neg.mpr hx.2), neg_sub]
    exact sub_le_sub_left hx.1.le _

/-- The extended Lebesgue integral of `ENNReal.ofReal (Real.logb 2 (1 / Metric.infDist x E))`
over `Cube.unit 1` is `⊤` for `infiniteEntropySet`. -/
theorem lintegral_ofReal_logb_infDist_infiniteEntropySet :
    ∫⁻ x in (Cube.unit 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ENNReal.ofReal (Real.logb 2 (1 / Metric.infDist x infiniteEntropySet)) = ⊤ := by
  refine ennreal_eq_top_of_forall_ofReal_le fun B ↦ ?_; obtain ⟨N, hN⟩ := sum_gInf_gt B
  have h1 : ENNReal.ofReal B ≤ ∑ n ∈ Finset.range N,
    ENNReal.ofReal (gapInf n * Real.logb 2 (1 / gapInf n)) :=
    (ENNReal.ofReal_le_ofReal hN.le).trans_eq (ENNReal.ofReal_sum_of_nonneg fun n _ ↦
      mul_nonneg (gapInf_pos n).le (Real.logb_nonneg one_lt_two ((one_le_div (gapInf_pos n)).mpr
        ((gInf_bd n).2.trans (div_le_one_of_le₀ (by linarith) (by positivity))))))
  have h2 : ∑ n ∈ Finset.range N, ENNReal.ofReal (gapInf n * Real.logb 2 (1 / gapInf n)) =
      ∑ n ∈ Finset.range N, ENNReal.ofReal (Real.logb 2 (1 / gapInf n)) * volume (openGapInf n) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [ogap_vol, ENNReal.ofReal_mul (gapInf_pos n).le, mul_comm]
  have h3 : ∑ n ∈ Finset.range N,
    ENNReal.ofReal (Real.logb 2 (1 / gapInf n)) * volume (openGapInf n) ≤
      ∑ n ∈ Finset.range N, ∫⁻ x in openGapInf n,
        ENNReal.ofReal (Real.logb 2 (1 / Metric.infDist x infiniteEntropySet)) :=
    Finset.sum_le_sum fun n _ ↦ by
      rw [← setLIntegral_const (openGapInf n) (ENNReal.ofReal (Real.logb 2 (1 / gapInf n)))]
      refine setLIntegral_mono_ae' (ogap_meas n) (ae_of_all _ fun x hx ↦ ?_)
      obtain ⟨hpos, hle⟩ := infDist_ie_bd hx
      exact ENNReal.ofReal_le_ofReal (Real.logb_le_logb_of_le one_lt_two
        (one_div_pos.mpr (gapInf_pos n)) (one_div_le_one_div_of_le hpos hle))
  have hU : ∫⁻ x in ⋃ n ∈ Finset.range N, openGapInf n,
        ENNReal.ofReal (Real.logb 2 (1 / Metric.infDist x infiniteEntropySet)) =
      ∑ n ∈ Finset.range N, ∫⁻ x in openGapInf n,
        ENNReal.ofReal (Real.logb 2 (1 / Metric.infDist x infiniteEntropySet)) := by
    rw [lintegral_biUnion_finset (ogap_disj.subset (subset_univ (Finset.range N : Set ℕ)))
      fun n _ ↦ ogap_meas n]
  exact (h1.trans_eq h2).trans (h3.trans (hU.symm.le.trans
    (lintegral_mono_set (iUnion₂_subset fun n _ ↦ ogap_sub n))))

/-- On `Cube.unit 1`, `fun x ↦ Real.logb 2 (1 / Metric.infDist x infiniteEntropySet)` is not
Lebesgue integrable. -/
theorem not_integrableOn_logb_infDist_infiniteEntropySet :
    ¬ IntegrableOn (fun x ↦ Real.logb 2 (1 / Metric.infDist x infiniteEntropySet))
      (Cube.unit 1 : Set (EuclideanSpace ℝ (Fin 1))) volume := fun hint ↦ by
  have hle : ∫⁻ x in (Cube.unit 1 : Set E1),
        ENNReal.ofReal (Real.logb 2 (1 / Metric.infDist x infiniteEntropySet)) ≤
      ∫⁻ x in (Cube.unit 1 : Set E1), ‖Real.logb 2 (1 / Metric.infDist x infiniteEntropySet)‖ₑ :=
    setLIntegral_mono' (Cube.unit 1).measurableSet fun x _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  rw [lintegral_ofReal_logb_infDist_infiniteEntropySet, top_le_iff] at hle; exact hint.2.ne hle

/-- Because the distance-logarithm integrand is not integrable on `Cube.unit 1`, Lean's Bochner
set integral evaluates to `0`. -/
theorem bochner_integral_logb_infDist_infiniteEntropySet_eq_zero :
    ∫ x in (Cube.unit 1 : Set (EuclideanSpace ℝ (Fin 1))),
      Real.logb 2 (1 / Metric.infDist x infiniteEntropySet) = 0 :=
  integral_undef not_integrableOn_logb_infDist_infiniteEntropySet

private lemma sub_ogap_of_mf {n : ℕ} {Q' : Cube 1}
    (hQ' : Q' ∈ (Cube.unit 1).maximalFree infiniteEntropySet)
    (hne : ((Q' : Set E1) ∩ openGapInf n).Nonempty) : (Q' : Set E1) ⊆ openGapInf n := by
  obtain ⟨y, hyQ, hyG⟩ := hne; have hy0 := Cube.mem_coe_iff.mp hyQ 0
  have hu : seqInf (n + 1) < Q'.origin 0 := by
    by_contra hle; push Not at hle
    exact Set.disjoint_left.mp hQ'.2.2.1 (by
      rw [cube1_coe_eq, mem_ofPred_eq, pt1_apply]; exact ⟨hle, hyG.1.trans hy0.2⟩)
      (Or.inr ⟨n + 1, rfl⟩ : pt1 (seqInf (n + 1)) ∈ infiniteEntropySet)
  have hv : Q'.origin 0 + Q'.side ≤ seqInf n := by
    by_contra hlt; push Not at hlt
    exact Set.disjoint_left.mp hQ'.2.2.1 (by
      rw [cube1_coe_eq, mem_ofPred_eq, pt1_apply]; exact ⟨hy0.1.trans hyG.2.le, hlt⟩)
      (Or.inr ⟨n, rfl⟩ : pt1 (seqInf n) ∈ infiniteEntropySet)
  intro x hxQ; have hx0 := Cube.mem_coe_iff.mp hxQ 0; exact ⟨hu.trans_le hx0.1, hx0.2.trans_le hv⟩
private lemma exists_mf_gt (B : ℝ) :
    ∃ s : Finset ((Cube.unit 1).maximalFree infiniteEntropySet),
      B < ∑ Q' ∈ s, Q'.1.vol * Real.logb 2 (1 / Q'.1.side) := by
  classical
  obtain ⟨N, hN⟩ := sum_gInf_gt (2 * max B 0 + 1)
  let F := (Cube.unit 1).maximalFree infiniteEntropySet
  let F_n (n : ℕ) : Set F := {Q' | (Q'.1 : Set E1) ⊆ openGapInf n}
  have _ : Countable F := ((Cube.unit 1).countable_maximalFree infiniteEntropySet).to_subtype
  have hex_u : ∀ n : ℕ, ∃ u : Finset F, (∀ Q' ∈ u, Q' ∈ F_n n) ∧
      gapInf n / 2 < ∑ Q' ∈ u, Q'.1.vol := fun n ↦ by
    have _ : Countable (F_n n) := Subtype.countable
    have hcover : openGapInf n ⊆ ⋃ Q' ∈ F_n n, (Q'.1 : Set E1) := fun x hx ↦ by
      have hx_diff : x ∈ (Cube.unit 1 : Set E1) \ closure infiniteEntropySet := ⟨ogap_sub n hx,
        by rw [isClosed_infiniteEntropySet.closure_eq]; exact not_mem_ie hx⟩
      obtain ⟨Q', hQ'F, hxQ'⟩ := mem_iUnion₂.mp
        ((Cube.unit 1).sdiff_closure_subset_iUnion_maximalFree
          unit_inter_infiniteEntropySet_nonempty hx_diff)
      exact mem_iUnion₂.mpr ⟨⟨Q', hQ'F⟩, sub_ogap_of_mf hQ'F ⟨x, hxQ', hx⟩, hxQ'⟩
    have hvol_le : ENNReal.ofReal (gapInf n) ≤ ∑' Q' : F_n n, ENNReal.ofReal Q'.1.1.vol := by
      have hm := (measure_mono (μ := volume) fun x hx ↦
        let ⟨Q', hQ', hxQ'⟩ := mem_iUnion₂.mp (hcover hx); mem_iUnion.mpr ⟨⟨Q', hQ'⟩, hxQ'⟩).trans
        (measure_iUnion_le fun Q' : F_n n ↦ (Q'.1.1 : Set E1))
      rw [ogap_vol] at hm; simp_rw [Cube.volume_eq] at hm; exact hm
    have hlt_sup : ENNReal.ofReal (gapInf n / 2) <
        ⨆ u : Finset (F_n n), ∑ Q' ∈ u, ENNReal.ofReal Q'.1.1.vol := by
      rw [← tsum_eq_iSup_sum]
      exact ((ENNReal.ofReal_lt_ofReal_iff (gapInf_pos n)).mpr
        (half_lt_self (gapInf_pos n))).trans_le hvol_le
    obtain ⟨v, hv⟩ := lt_iSup_iff.mp hlt_sup
    refine ⟨v.image Subtype.val,
      fun _ hQ' ↦ let ⟨q, _, hq⟩ := Finset.mem_image.mp hQ'; hq ▸ q.2, ?_⟩
    rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.val_injective h)]
    have hreal : ENNReal.ofReal (gapInf n / 2) < ENNReal.ofReal (∑ q ∈ v, q.1.1.vol) := by
      rwa [ENNReal.ofReal_sum_of_nonneg fun q _ ↦ q.1.1.vol_pos.le]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos (gapInf_pos n)).le).mp hreal
  choose u hu_mem hu_vol using hex_u
  have hu_disj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) u := by
    rw [Set.PairwiseDisjoint, Set.Pairwise]; intro m _ n _ hmn; change Disjoint (u m) (u n)
    rw [Finset.disjoint_left]; intro Q' hQm hQn; obtain ⟨x, hx⟩ := Q'.1.nonempty
    exact Set.disjoint_left.mp (ogap_disj (mem_univ m) (mem_univ n) hmn)
      (hu_mem m Q' hQm hx) (hu_mem n Q' hQn hx)
  refine ⟨(Finset.range N).biUnion u, ?_⟩; rw [Finset.sum_biUnion hu_disj]
  have hstep : ∀ n : ℕ, (gapInf n * Real.logb 2 (1 / gapInf n)) / 2 ≤
      ∑ Q' ∈ u n, Q'.1.vol * Real.logb 2 (1 / Q'.1.side) := fun n ↦ by
    have hlog_nn := Real.logb_nonneg one_lt_two ((one_le_div (gapInf_pos n)).mpr
      ((gInf_bd n).2.trans (div_le_one_of_le₀ (by linarith) (by positivity))))
    have h1 := (mul_le_mul_of_nonneg_right (hu_vol n).le hlog_nn).trans_eq (Finset.sum_mul ..)
    exact (by ring : (gapInf n * Real.logb 2 (1 / gapInf n)) / 2 =
      (gapInf n / 2) * Real.logb 2 (1 / gapInf n)).le.trans (h1.trans
          (Finset.sum_le_sum fun Q' hQ' ↦
        mul_le_mul_of_nonneg_left (by
          have hvol := measure_mono (μ := volume) (hu_mem n Q' hQ')
          rw [Q'.1.volume_eq, cube1_vol_eq, ogap_vol] at hvol
          exact Real.logb_le_logb_of_le one_lt_two (one_div_pos.mpr (gapInf_pos n))
            (one_div_le_one_div_of_le Q'.1.side_pos
              ((ENNReal.ofReal_le_ofReal_iff (gapInf_pos n).le).mp hvol))) Q'.1.vol_pos.le))
  exact (by linarith [le_max_left B 0] :
    B < (∑ n ∈ Finset.range N, gapInf n * Real.logb 2 (1 / gapInf n)) / 2).trans_le
    ((Finset.sum_div ..).le.trans (Finset.sum_le_sum fun n _ ↦ hstep n))
private lemma mf_term_nn (Q' : (Cube.unit 1).maximalFree infiniteEntropySet) :
    0 ≤ Q'.1.vol * Real.logb 2 (1 / Q'.1.side) := by
  refine mul_nonneg Q'.1.vol_pos.le (Real.logb_nonneg one_lt_two
      ((one_le_div Q'.1.side_pos).mpr ?_))
  rw [Cube.side_eq_of_mem_dyadicDecomp Q'.2.1, Cube.unit_side]
  exact div_le_self zero_le_one (one_le_pow₀ one_le_two)

/-- The `ℝ≥0∞` maximal-free dyadic entropy series over `Cube.unit 1` diverges to `⊤`. -/
theorem tsum_ennreal_maximalFree_infiniteEntropySet :
    ∑' Q' : (Cube.unit 1).maximalFree infiniteEntropySet,
        ENNReal.ofReal (Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) = ⊤ := by
  refine ennreal_eq_top_of_forall_ofReal_le fun B ↦ ?_; obtain ⟨s, hs⟩ := exists_mf_gt B
  exact (ENNReal.ofReal_le_ofReal hs.le).trans_eq (ENNReal.ofReal_sum_of_nonneg fun Q' _ ↦
    mf_term_nn Q') |>.trans (sum_le_tsum s)

/-- The real maximal-free dyadic entropy series on `Cube.unit 1` is not summable. -/
theorem not_summable_maximalFree_infiniteEntropySet :
    ¬ Summable (fun Q' : (Cube.unit 1).maximalFree infiniteEntropySet ↦
      Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) := fun hsum ↦
  let ⟨s, hs⟩ := exists_mf_gt (∑' Q' : (Cube.unit 1).maximalFree infiniteEntropySet,
    Q'.1.vol * Real.logb 2 (1 / Q'.1.side))
  hs.not_ge (hsum.sum_le_tsum s fun Q' _ ↦ mf_term_nn Q')

/-- Lean's totalized real `tsum` collapses to `0` on `infiniteEntropySet`. -/
theorem tsum_maximalFree_infiniteEntropySet_eq_zero :
    (∑' Q' : (Cube.unit 1).maximalFree infiniteEntropySet,
      Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) = 0 :=
  tsum_eq_zero_of_not_summable not_summable_maximalFree_infiniteEntropySet

/-- Combined witness on `Cube.unit 1` for `infiniteEntropySet`. -/
theorem infiniteEntropy_real_collapse :
    infiniteEntropySet.Nonempty ∧ volume (closure infiniteEntropySet) = 0 ∧
      ((Cube.unit 1 : Set (EuclideanSpace ℝ (Fin 1))) ∩ infiniteEntropySet).Nonempty ∧
      ¬ IntegrableOn (fun x ↦ Real.logb 2 (1 / Metric.infDist x infiniteEntropySet))
        (Cube.unit 1 : Set (EuclideanSpace ℝ (Fin 1))) volume ∧
      ¬ Summable (fun Q' : (Cube.unit 1).maximalFree infiniteEntropySet ↦
        Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) ∧
      ∫⁻ x in (Cube.unit 1 : Set (EuclideanSpace ℝ (Fin 1))),
        ENNReal.ofReal (Real.logb 2 (1 / Metric.infDist x infiniteEntropySet)) = ⊤ ∧
      ∑' Q' : (Cube.unit 1).maximalFree infiniteEntropySet,
        ENNReal.ofReal (Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) = ⊤ ∧
      |(∑' Q' : (Cube.unit 1).maximalFree infiniteEntropySet,
          Q'.1.vol * Real.logb 2 (1 / Q'.1.side)) -
        ∫ x in (Cube.unit 1 : Set (EuclideanSpace ℝ (Fin 1))),
          Real.logb 2 (1 / Metric.infDist x infiniteEntropySet)| = 0 := by
  refine ⟨infiniteEntropySet_nonempty, volume_closure_infiniteEntropySet,
    unit_inter_infiniteEntropySet_nonempty, not_integrableOn_logb_infDist_infiniteEntropySet,
    not_summable_maximalFree_infiniteEntropySet, lintegral_ofReal_logb_infDist_infiniteEntropySet,
    tsum_ennreal_maximalFree_infiniteEntropySet, ?_⟩
  rw [tsum_maximalFree_infiniteEntropySet_eq_zero,
    bochner_integral_logb_infDist_infiniteEntropySet_eq_zero, sub_zero, abs_zero]

end CounterexampleInfiniteEntropy

/-! ### Counterexample 3: Omitted `dist ≤ 1` and Finite Entropy in Distribution Formula -/

section CounterexampleDistributionIntegral

/-- Half-unit cube `[0, 1/2)` in `EuclideanSpace ℝ (Fin 1)` with side length `1/2 < 1`. -/
noncomputable def halfUnitCube : Cube 1 := shiftedCube 0 (1 / 2) (by norm_num)

/-- Disjoint small cube `[2, 5/2)` in `EuclideanSpace ℝ (Fin 1)` with side length `1/2 < 1`. -/
noncomputable def disjointSmallCube : Cube 1 := shiftedCube 2 (1 / 2) (by norm_num)

/-- When a cube $R$ with $\ell(R) < 1$ is disjoint from $E$, the distribution-function integral on
$(0, 1)$ vanishes whereas $\int_R \ln(1/\mathrm{dist}(x, E))\,dx < 0$. -/
theorem distribution_integral_disjoint_cube_counterexample :
    disjointSmallCube.side < 1 ∧ IsClosed singletonZero ∧ volume singletonZero = 0 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1,
        (disjointSmallCube : Set (EuclideanSpace ℝ (Fin 1))) ∩
          {x | Metric.infDist x singletonZero < t} = ∅) ∧
      ∫ t in (0 : ℝ)..1,
        volume.real ((disjointSmallCube : Set (EuclideanSpace ℝ (Fin 1))) ∩
          {x | Metric.infDist x singletonZero < t}) / t = 0 ∧
      ∫ x in (disjointSmallCube : Set (EuclideanSpace ℝ (Fin 1))),
        Real.log (1 / Metric.infDist x singletonZero) < 0 := by
  have hempty : ∀ t ∈ Ioo (0 : ℝ) 1,
      (disjointSmallCube : Set E1) ∩ {x | Metric.infDist x singletonZero < t} = ∅ := by
    intro t ht; ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨hxR, hlt⟩
    have hx0 := (Cube.mem_coe_iff.mp hxR 0).1
    have h2 : (2 : ℝ) ≤ x 0 := by simpa [disjointSmallCube] using hx0
    rw [infDist_singletonZero, abs_of_nonneg (by linarith)] at hlt
    linarith [ht.2]
  have hL : ∫ t in (0 : ℝ)..1,
      volume.real ((disjointSmallCube : Set E1) ∩
        {x | Metric.infDist x singletonZero < t}) / t = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    rw [hempty t ht, measureReal_empty, zero_div]
  have hint_logb := integral_logb_infDist_shiftedCube_le (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog_neg : Real.logb 2 (1 / 2) * disjointSmallCube.vol < 0 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]; dsimp [disjointSmallCube]
    rw [shiftedCube_vol]; norm_num
  have hint_eq : ∫ x in (disjointSmallCube : Set E1),
        Real.log (1 / Metric.infDist x singletonZero) =
      Real.log 2 * ∫ x in (disjointSmallCube : Set E1), logInf0 x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun disjointSmallCube.measurableSet fun x _ ↦ ?_
    rw [logInf0, ← Real.log_div_log, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  have hR : ∫ x in (disjointSmallCube : Set E1),
      Real.log (1 / Metric.infDist x singletonZero) < 0 := by
    rw [hint_eq]
    exact mul_neg_of_pos_of_neg (Real.log_pos one_lt_two) (hint_logb.trans_lt hlog_neg)
  exact ⟨by norm_num [disjointSmallCube], isClosed_singletonZero, by simp [singletonZero],
    hempty, hL, hR⟩

private lemma two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  have h1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) h2

/-- Even when $\ell(R) < 1$ and $R \cap E \neq \emptyset$, in dimension $d = 5$ the cube
$[0, 4/5)^5$ meets $E = \{0\}$ yet has $\mathrm{diam}(R) > 1$, so the distribution-function
integral equals $\int_R \ln^+(1/\mathrm{dist}(x, E))\,dx$ and strictly exceeds
$\int_R \ln(1/\mathrm{dist}(x, E))\,dx$. -/
theorem distribution_integral_diam_gt_one_counterexample :
    let R : Cube 5 := { origin := 0, side := 4 / 5, side_pos := by norm_num }
    let E : Set (EuclideanSpace ℝ (Fin 5)) := {0}
    R.side < 1 ∧ IsClosed E ∧ volume E = 0 ∧
      ((R : Set (EuclideanSpace ℝ (Fin 5))) ∩ E).Nonempty ∧
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.log (1 / Metric.infDist x E))
        (R : Set (EuclideanSpace ℝ (Fin 5))) volume ∧
      ∫ t in (0 : ℝ)..1,
          volume.real ((R : Set (EuclideanSpace ℝ (Fin 5))) ∩ {x | Metric.infDist x E < t}) / t ≠
        ∫ x in (R : Set (EuclideanSpace ℝ (Fin 5))), Real.log (1 / Metric.infDist x E) := by
  let R : Cube 5 := { origin := 0, side := 4 / 5, side_pos := by norm_num }
  let E : Set (EuclideanSpace ℝ (Fin 5)) := {0}
  let B : Cube 5 := { origin := fun _ ↦ 1 / 2, side := 3 / 10, side_pos := by norm_num }
  have hRE : ((R : Set (EuclideanSpace ℝ (Fin 5))) ∩ E).Nonempty :=
    ⟨0, fun _ ↦ by dsimp [R]; constructor <;> norm_num, rfl⟩
  have hR_sub : (R : Set (EuclideanSpace ℝ (Fin 5))) ⊆ Metric.closedBall 0 2 := fun x hxR ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg x),
      EuclideanSpace.norm_sq_eq]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hsum : ∑ i : Fin 5, ‖x i‖ ^ 2 ≤ ∑ _ : Fin 5, (4 / 5 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        have hxi := Cube.mem_coe_iff.mp hxR i; dsimp [R] at hxi
        rw [Real.norm_of_nonneg hxi.1]; simpa using pow_le_pow_left₀ hxi.1 hxi.2.le 2
    exact hsum.trans (by norm_num)
  have hint_log : IntegrableOn
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ Real.log (1 / Metric.infDist x E))
      (R : Set (EuclideanSpace ℝ (Fin 5))) volume := by
    have hloc := (TauCeti.locallyIntegrable_log_norm (E := EuclideanSpace ℝ (Fin 5))
      (μ := volume)).integrableOn_isCompact (isCompact_closedBall 0 2)
    have hneg := (hloc.mono_set hR_sub).neg
    refine hneg.congr_fun (fun x _ ↦ ?_) R.measurableSet
    simp [E, Metric.infDist_singleton, dist_zero_right, one_div, Real.log_inv]
  have hBR : (B : Set (EuclideanSpace ℝ (Fin 5))) ⊆ R := fun x hxB i ↦ by
    have hxi := Cube.mem_coe_iff.mp hxB i; dsimp [B, R] at hxi ⊢
    exact ⟨by linarith, by linarith⟩
  let f : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ Real.log (1 / Metric.infDist x E)
  let c : ℝ := Real.log (1 / √(5 / 4))
  have hc_neg : c < 0 := Real.log_neg (by positivity)
    ((div_lt_one (Real.sqrt_pos.mpr (by norm_num))).mpr
      (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 5 / 4)))
  have hB_bound : ∀ x ∈ (B : Set (EuclideanSpace ℝ (Fin 5))), f x ≤ c := fun x hxB ↦ by
    have h54 : (5 / 4 : ℝ) ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc (5 / 4 : ℝ) = ∑ _ : Fin 5, (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ ∑ i : Fin 5, ‖x i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hxi := Cube.mem_coe_iff.mp hxB i; dsimp [B] at hxi
            rw [Real.norm_of_nonneg (by linarith)]; exact pow_le_pow_left₀ (by norm_num) hxi.1 2
    have hsqrt : √(5 / 4) ≤ Metric.infDist x E := by
      rw [show Metric.infDist x E = ‖x‖ by simp [E, Metric.infDist_singleton, dist_zero_right]]
      exact (Real.sqrt_le_sqrt h54).trans_eq (Real.sqrt_sq (norm_nonneg x))
    exact Real.log_le_log (one_div_pos.mpr ((Real.sqrt_pos.mpr (by norm_num)).trans_le hsqrt))
      (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsqrt)
  have hpos_int : IntegrableOn (fun x ↦ max (f x) 0) (R : Set (EuclideanSpace ℝ (Fin 5))) volume :=
    hint_log.pos_part
  have hgap : ∫ x in (R : Set (EuclideanSpace ℝ (Fin 5))), f x <
      ∫ x in (R : Set (EuclideanSpace ℝ (Fin 5))), max (f x) 0 := by
    have hdiff_int : IntegrableOn (fun x ↦ max (f x) 0 - f x)
        (R : Set (EuclideanSpace ℝ (Fin 5))) volume := hpos_int.sub hint_log
    have hmono1 : 0 < (-c) * B.vol := mul_pos (neg_pos.mpr hc_neg) B.vol_pos
    have hmono2 : (-c) * B.vol ≤
        ∫ x in (B : Set (EuclideanSpace ℝ (Fin 5))), (max (f x) 0 - f x) := by
      calc (-c) * B.vol = ∫ _ in (B : Set (EuclideanSpace ℝ (Fin 5))), (-c) := by
            rw [setIntegral_const, Measure.real_def, B.toReal_volume_eq, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in (B : Set (EuclideanSpace ℝ (Fin 5))), (max (f x) 0 - f x) :=
            setIntegral_mono_on (integrableOn_const B.volume_ne_top)
              (hdiff_int.mono_set hBR) B.measurableSet fun x hxB ↦ by
                have := hB_bound x hxB
                rw [max_eq_right (this.trans hc_neg.le)]; linarith
    have hmono3 : ∫ x in (B : Set (EuclideanSpace ℝ (Fin 5))), (max (f x) 0 - f x) ≤
        ∫ x in (R : Set (EuclideanSpace ℝ (Fin 5))), (max (f x) 0 - f x) :=
      setIntegral_mono_set hdiff_int (ae_of_all _ fun x ↦ sub_nonneg.mpr (le_max_left _ _))
        hBR.eventuallySubset
    rw [integral_sub hpos_int hint_log] at hmono3; linarith
  have hE_vol : volume (closure E) = 0 := by simp [E]
  have hdist_enn : ∫⁻ t in Ioo (0 : ℝ) 1,
        volume ((R : Set (EuclideanSpace ℝ (Fin 5))) ∩ {x | Metric.infDist x E < t}) /
          ENNReal.ofReal t ∂volume =
      ENNReal.ofReal (∫ x in (R : Set (EuclideanSpace ℝ (Fin 5))), max (f x) 0) := by
    rw [distribution_integral_ennreal R ⟨0, rfl⟩ hE_vol]
    rw [show ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin 5))),
          ENNReal.ofReal (Real.log (1 / Metric.infDist x E)) =
        ∫⁻ x in (R : Set (EuclideanSpace ℝ (Fin 5))), ENNReal.ofReal (max (f x) 0) from
      lintegral_congr fun x ↦ by simp [f]]
    exact (ofReal_integral_eq_lintegral_ofReal hpos_int
      (ae_of_all _ fun x ↦ le_max_right (f x) 0)).symm
  let μfun : ℝ → ℝ := fun t ↦
    volume.real ((R : Set (EuclideanSpace ℝ (Fin 5))) ∩ {x | Metric.infDist x E < t})
  have hmono : Monotone μfun := fun s t hst ↦ ENNReal.toReal_mono
    (ne_top_of_le_ne_top R.volume_ne_top (measure_mono inter_subset_left))
    (measure_mono (inter_subset_inter_right _ fun _ hx ↦ lt_of_lt_of_le hx hst))
  have hnn_Ioo : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ μfun t / t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦ div_nonneg ENNReal.toReal_nonneg ht.1.le
  have hlin_Ioo : ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (μfun t / t) ∂volume =
      ENNReal.ofReal (∫ x in (R : Set (EuclideanSpace ℝ (Fin 5))), max (f x) 0) := by
    rw [← hdist_enn]; refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hne : volume ((R : Set (EuclideanSpace ℝ (Fin 5))) ∩ {x | Metric.infDist x E < t}) ≠ ⊤ :=
      ne_top_of_le_ne_top R.volume_ne_top (measure_mono inter_subset_left)
    rw [ENNReal.ofReal_div_of_pos ht.1,
      show μfun t = (volume ((R : Set (EuclideanSpace ℝ (Fin 5))) ∩
        {x | Metric.infDist x E < t})).toReal from rfl,
      ENNReal.ofReal_toReal hne]
  have hint_Ioo : IntegrableOn (fun t ↦ μfun t / t) (Ioo (0 : ℝ) 1) volume := by
    refine ⟨(hmono.measurable.div measurable_id).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_congr_ae (hnn_Ioo.mono fun t ht ↦
      (Real.eNorm_eq_ofReal_abs _).trans (congrArg ENNReal.ofReal (abs_of_nonneg ht))), hlin_Ioo]
    exact ENNReal.ofReal_lt_top
  have hLHS_eq : ∫ t in (0 : ℝ)..1, μfun t / t =
      ∫ x in (R : Set (EuclideanSpace ℝ (Fin 5))), max (f x) 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_Ioo)
      (integral_nonneg_of_ae (ae_of_all _ fun x ↦ le_max_right (f x) 0))).mp (by
        rw [ofReal_integral_eq_lintegral_ofReal hint_Ioo hnn_Ioo, hlin_Ioo])
  exact ⟨by norm_num [R], isClosed_singleton, by simp, hRE, hint_log,
    fun h ↦ hgap.ne' (hLHS_eq.symm.trans h)⟩

/-- Even with $\ell(R) = 1/2 < 1$, $R \cap E \neq \emptyset$, and $\mathrm{dist}(x, E) \le 1$
on $R$, failure of finite entropy causes both sides of the distribution-function integral formula
to diverge (`⊤` in `ℝ≥0∞`, non-integrable in `ℝ`). -/
theorem distribution_integral_infinite_entropy_halfUnit_counterexample :
    halfUnitCube.side < 1 ∧ IsClosed infiniteEntropySet ∧ volume infiniteEntropySet = 0 ∧
      ((halfUnitCube : Set (EuclideanSpace ℝ (Fin 1))) ∩ infiniteEntropySet).Nonempty ∧
      (∀ x ∈ (halfUnitCube : Set (EuclideanSpace ℝ (Fin 1))),
        Metric.infDist x infiniteEntropySet ≤ 1) ∧
      ¬ IntegrableOn (fun x ↦ Real.log (1 / Metric.infDist x infiniteEntropySet))
        (halfUnitCube : Set (EuclideanSpace ℝ (Fin 1))) volume ∧
      ∫⁻ t in Ioo (0 : ℝ) 1,
        volume ((halfUnitCube : Set (EuclideanSpace ℝ (Fin 1))) ∩
          {x | Metric.infDist x infiniteEntropySet < t}) / ENNReal.ofReal t = ⊤ := by
  have hseq4 : seqInf 4 < 1 / 2 := by
    rw [seqInf, show ((4 : ℕ) : ℝ) + 4 = 8 by norm_num, one_div_lt (by positivity) (by norm_num)]
    linarith [two_lt_log_eight]
  have hogap_half : ∀ k : ℕ, openGapInf (k + 4) ⊆ (halfUnitCube : Set E1) := fun k x hx ↦ by
    rw [cube1_coe_eq, mem_ofPred_eq]; dsimp [halfUnitCube, shiftedCube]; rw [zero_add]
    exact ⟨(seqInf_pos (k + 5)).le.trans hx.1.le,
      hx.2.trans ((strictAnti_seqInf.antitone (by omega : 4 ≤ k + 4)).trans_lt hseq4)⟩
  have hlog_top : ∫⁻ x in (halfUnitCube : Set E1),
      ENNReal.ofReal (Real.log (1 / Metric.infDist x infiniteEntropySet)) = ⊤ := by
    refine ennreal_eq_top_of_forall_ofReal_le fun B ↦ ?_
    let S4 := ∑ k ∈ Finset.range 4, gapInf k * Real.logb 2 (1 / gapInf k)
    obtain ⟨N, hN⟩ := sum_gInf_gt (B / Real.log 2 + max S4 0)
    have hsum_tail : B < ∑ k ∈ Finset.range N,
        Real.log 2 * (gapInf (k + 4) * Real.logb 2 (1 / gapInf (k + 4))) := by
      have hN4 : (∑ n ∈ Finset.range N, gapInf n * Real.logb 2 (1 / gapInf n)) ≤
          ∑ n ∈ Finset.range (N + 4), gapInf n * Real.logb 2 (1 / gapInf n) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right N 4))
          fun n _ _ ↦ mul_nonneg (gapInf_pos n).le (Real.logb_nonneg one_lt_two
            ((one_le_div (gapInf_pos n)).mpr ((gInf_bd n).2.trans
              (div_le_one_of_le₀ (by linarith) (by positivity)))))
      have hsplit : ∑ n ∈ Finset.range (N + 4), gapInf n * Real.logb 2 (1 / gapInf n) =
          (∑ k ∈ Finset.range N, gapInf (k + 4) * Real.logb 2 (1 / gapInf (k + 4))) + S4 := by
        rw [add_comm N 4, Finset.sum_range_add, add_comm]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by ring_nf
      have htail : B / Real.log 2 <
          ∑ k ∈ Finset.range N, gapInf (k + 4) * Real.logb 2 (1 / gapInf (k + 4)) := by
        linarith [le_max_left S4 0]
      rw [← Finset.mul_sum]
      exact (div_lt_iff₀' (Real.log_pos one_lt_two)).mp htail
    have h1 : ENNReal.ofReal B ≤ ∑ k ∈ Finset.range N,
        ENNReal.ofReal (Real.log 2 * (gapInf (k + 4) * Real.logb 2 (1 / gapInf (k + 4)))) :=
      (ENNReal.ofReal_le_ofReal hsum_tail.le).trans_eq (ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (Real.log_pos one_lt_two).le (mul_nonneg (gapInf_pos (k + 4)).le
          (Real.logb_nonneg one_lt_two ((one_le_div (gapInf_pos (k + 4))).mpr
            ((gInf_bd (k + 4)).2.trans (div_le_one_of_le₀ (by linarith) (by positivity)))))))
    have h2 : ∑ k ∈ Finset.range N, ENNReal.ofReal (Real.log 2 *
          (gapInf (k + 4) * Real.logb 2 (1 / gapInf (k + 4)))) =
        ∑ k ∈ Finset.range N,
          ENNReal.ofReal (Real.log (1 / gapInf (k + 4))) * volume (openGapInf (k + 4)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ogap_vol, mul_left_comm, ← Real.log_div_log, mul_div_cancel₀ _
          (Real.log_pos one_lt_two).ne', ENNReal.ofReal_mul (gapInf_pos (k + 4)).le, mul_comm]
    have h3 : ∑ k ∈ Finset.range N, ENNReal.ofReal (Real.log (1 / gapInf (k + 4))) *
          volume (openGapInf (k + 4)) ≤
        ∑ k ∈ Finset.range N, ∫⁻ x in openGapInf (k + 4),
          ENNReal.ofReal (Real.log (1 / Metric.infDist x infiniteEntropySet)) :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [← setLIntegral_const (openGapInf (k + 4)) _]
        refine setLIntegral_mono_ae' (ogap_meas (k + 4)) (ae_of_all _ fun x hx ↦ ?_)
        obtain ⟨hpos, hle⟩ := infDist_ie_bd hx
        exact ENNReal.ofReal_le_ofReal (Real.log_le_log (one_div_pos.mpr (gapInf_pos (k + 4)))
          (one_div_le_one_div_of_le hpos hle))
    have hU : ∫⁻ x in ⋃ k ∈ Finset.range N, openGapInf (k + 4),
          ENNReal.ofReal (Real.log (1 / Metric.infDist x infiniteEntropySet)) =
        ∑ k ∈ Finset.range N, ∫⁻ x in openGapInf (k + 4),
          ENNReal.ofReal (Real.log (1 / Metric.infDist x infiniteEntropySet)) := by
      have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint (fun k ↦ openGapInf (k + 4)) :=
        fun a _ b _ hab ↦ ogap_disj (mem_univ _) (mem_univ _) (by omega)
      rw [lintegral_biUnion_finset hdisj fun k _ ↦ ogap_meas (k + 4)]
    exact (h1.trans_eq h2).trans (h3.trans (hU.symm.le.trans
      (lintegral_mono_set (iUnion₂_subset fun k _ ↦ hogap_half k))))
  have hnot_int : ¬ IntegrableOn (fun x ↦ Real.log (1 / Metric.infDist x infiniteEntropySet))
      (halfUnitCube : Set E1) volume := fun hint ↦ by
    have hle : ∫⁻ x in (halfUnitCube : Set E1),
          ENNReal.ofReal (Real.log (1 / Metric.infDist x infiniteEntropySet)) ≤
        ∫⁻ x in (halfUnitCube : Set E1),
          ‖Real.log (1 / Metric.infDist x infiniteEntropySet)‖ₑ :=
      setLIntegral_mono' halfUnitCube.measurableSet fun x _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [hlog_top, top_le_iff] at hle; exact hint.2.ne hle
  have hdist_top : ∫⁻ t in Ioo (0 : ℝ) 1,
      volume ((halfUnitCube : Set E1) ∩ {x | Metric.infDist x infiniteEntropySet < t}) /
        ENNReal.ofReal t = ⊤ := by
    rw [distribution_integral_ennreal halfUnitCube infiniteEntropySet_nonempty
      volume_closure_infiniteEntropySet, hlog_top]
  have h0_mem : (0 : E1) ∈ (halfUnitCube : Set E1) := fun i ↦ by
    fin_cases i; dsimp [halfUnitCube, shiftedCube]; norm_num
  have hdist_le : ∀ x ∈ (halfUnitCube : Set E1), Metric.infDist x infiniteEntropySet ≤ 1 :=
    fun x hx ↦ (Metric.infDist_le_dist_of_mem (Or.inl rfl : (0 : E1) ∈ infiniteEntropySet)).trans
      ((halfUnitCube.dist_lt_of_mem hx h0_mem).le.trans (by norm_num [halfUnitCube]))
  exact ⟨by norm_num [halfUnitCube], isClosed_infiniteEntropySet,
    isClosed_infiniteEntropySet.closure_eq ▸ volume_closure_infiniteEntropySet,
    ⟨0, h0_mem, Or.inl rfl⟩, hdist_le, hnot_int, hdist_top⟩

end CounterexampleDistributionIntegral

end Papers.arxiv_2407_03675


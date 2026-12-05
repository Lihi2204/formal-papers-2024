module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2405_05056.TracialObservables
import PaperLib.MeasureTheory.Integral.LogarithmicEnergy
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Discontinuous-Constituent Counterexample for Tracial Observable Convergence

Constructs a Case-1 counterexample showing that literal
`thm:convergence_of_tracial_observables` (`main.tex`, lines
503–519) fails when `constituents` are only assumed bounded and measurable without continuity:

1. Middle-thirds Cantor embedding `cantorPoint`, compact Lebesgue-null image `cantorSet`,
   and uniform Cantor probability measure `cantorProbMeasure`.
2. Prefix separation, ball measure decay, continuity of `cantorPotential`, and product
   integrability of `Real.log |x - y|`.
3. Multi-trace interaction `cantorMultiTraceU` (`β = 2, k = 2`, with Euler–Lagrange factor
   `2 * cantorPotential`) whose unique equilibrium measure is `cantorProbMeasure`.
4. `erratum_tracialObservable_discontinuous_constituent`: `f v = v 0`, `g _ = 1`, and
   `f₁ y = 1_{cantorSet}(y 0)` yield finite-`N` expectations `0` yet equilibrium value `1 ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## 1. Middle-Thirds Cantor Set, Lebesgue Nullity, and Cantor Measure -/

section CantorSetAndMeasure

private def cantorTerm (b : ℕ → Bool) (n : ℕ) : ℝ :=
  if b n then (2 : ℝ) / 3 ^ (n + 1) else 0

private lemma cantorTerm_nonneg (b : ℕ → Bool) (n : ℕ) : 0 ≤ cantorTerm b n := by
  dsimp [cantorTerm]; split_ifs <;> positivity

private lemma cantorTerm_le (b : ℕ → Bool) (n : ℕ) :
    cantorTerm b n ≤ (2 / 3 : ℝ) * (3⁻¹ : ℝ) ^ n := by
  dsimp [cantorTerm]; split_ifs
  · rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]; exact le_of_eq (by ring)
  · positivity

private lemma summable_cantorGeom :
    Summable (fun n : ℕ ↦ (2 / 3 : ℝ) * (3⁻¹ : ℝ) ^ n) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 / 3 : ℝ)

private lemma tsum_cantorGeom : (∑' n : ℕ, (2 / 3 : ℝ) * (3⁻¹ : ℝ) ^ n) = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma summable_cantorTerm (b : ℕ → Bool) : Summable (cantorTerm b) :=
  Summable.of_nonneg_of_le (cantorTerm_nonneg b) (cantorTerm_le b) summable_cantorGeom

/-- Middle-thirds Cantor embedding `(ℕ → Bool) → ℝ`. -/
def cantorPoint (b : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, if b n then (2 : ℝ) / 3 ^ (n + 1) else 0

/-- Unapplied definitional equation for `cantorPoint`. -/
theorem cantorPoint_def :
    cantorPoint = fun b : ℕ → Bool ↦ ∑' n : ℕ, if b n then (2 : ℝ) / 3 ^ (n + 1) else 0 := by
  rfl

@[simp]
theorem cantorPoint_apply (b : ℕ → Bool) :
    cantorPoint b = ∑' n : ℕ, if b n then (2 : ℝ) / 3 ^ (n + 1) else 0 := by
  rfl

theorem cantorPoint_mem_Icc (b : ℕ → Bool) : cantorPoint b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨tsum_nonneg (cantorTerm_nonneg b),
    ((summable_cantorTerm b).tsum_le_tsum (cantorTerm_le b) summable_cantorGeom).trans_eq
      tsum_cantorGeom⟩

theorem continuous_cantorPoint : Continuous cantorPoint := by
  simp only [cantorPoint_def]
  refine continuous_tsum (fun n ↦ ?_) summable_cantorGeom fun n b ↦ ?_
  · exact (continuous_of_discreteTopology :
      Continuous fun x : Bool ↦ if x then (2 : ℝ) / 3 ^ (n + 1) else 0).comp
        (continuous_apply n)
  · change ‖cantorTerm b n‖ ≤ _
    rw [Real.norm_of_nonneg (cantorTerm_nonneg b n)]; exact cantorTerm_le b n

/-- The middle-thirds Cantor set `Set.range cantorPoint`. -/
def cantorSet : Set ℝ := Set.range cantorPoint

/-- Definitional equation for `cantorSet`. -/
theorem cantorSet_def : cantorSet = Set.range cantorPoint := by rfl

theorem isCompact_cantorSet : IsCompact cantorSet := isCompact_range continuous_cantorPoint
theorem isClosed_cantorSet : IsClosed cantorSet := isCompact_cantorSet.isClosed
theorem measurableSet_cantorSet : MeasurableSet cantorSet := isClosed_cantorSet.measurableSet
theorem zero_mem_cantorSet : (0 : ℝ) ∈ cantorSet := ⟨fun _ ↦ false, by simp [cantorPoint]⟩

theorem cantorSet_subset_Icc : cantorSet ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro _ ⟨b, rfl⟩; exact cantorPoint_mem_Icc b

private lemma tsum_cantorTerm_tail (b : ℕ → Bool) (m : ℕ) :
    0 ≤ (∑' k : ℕ, cantorTerm b (k + m)) ∧
      (∑' k : ℕ, cantorTerm b (k + m)) ≤ (3⁻¹ : ℝ) ^ m := by
  have hs := (summable_nat_add_iff m).mpr (summable_cantorTerm b)
  refine ⟨tsum_nonneg fun k ↦ cantorTerm_nonneg b (k + m), ?_⟩
  have hle : ∀ k : ℕ,
      cantorTerm b (k + m) ≤ (3⁻¹ : ℝ) ^ m * ((2 / 3 : ℝ) * (3⁻¹ : ℝ) ^ k) :=
    fun k ↦ (cantorTerm_le b (k + m)).trans_eq (by rw [pow_add]; ring)
  calc (∑' k : ℕ, cantorTerm b (k + m))
      ≤ ∑' k : ℕ, (3⁻¹ : ℝ) ^ m * ((2 / 3 : ℝ) * (3⁻¹ : ℝ) ^ k) :=
        hs.tsum_le_tsum hle (summable_cantorGeom.mul_left _)
    _ = (3⁻¹ : ℝ) ^ m := by rw [tsum_mul_left, tsum_cantorGeom, mul_one]

/-- The middle-thirds Cantor set has Lebesgue measure zero. -/
theorem volume_cantorSet : volume cantorSet = 0 := by
  have hle : ∀ K : ℕ, volume cantorSet ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ K) := fun K ↦ by
    let p : (Fin K → Bool) → ℝ :=
      fun w ↦ ∑ i : Fin K, if w i then (2 : ℝ) / 3 ^ ((i : ℕ) + 1) else 0
    have hcov : cantorSet ⊆ ⋃ w : Fin K → Bool, Set.Icc (p w) (p w + (3⁻¹ : ℝ) ^ K) := by
      rintro _ ⟨b, rfl⟩; refine mem_iUnion.mpr ⟨fun i : Fin K ↦ b i, ?_⟩
      have hsplit := ((summable_cantorTerm b).sum_add_tsum_nat_add K).symm
      have hpref : ∑ i ∈ Finset.range K, cantorTerm b i = p (fun i : Fin K ↦ b i) := by
        simpa [p, cantorTerm] using (Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦ if b i then (2 : ℝ) / 3 ^ (i + 1) else 0) K).symm
      have htail := tsum_cantorTerm_tail b K
      change cantorPoint b = (∑ i ∈ Finset.range K, cantorTerm b i) +
        ∑' m : ℕ, cantorTerm b (m + K) at hsplit
      rw [hsplit, hpref]; exact ⟨by linarith [htail.1], by linarith [htail.2]⟩
    calc volume cantorSet
        ≤ volume (⋃ w : Fin K → Bool, Set.Icc (p w) (p w + (3⁻¹ : ℝ) ^ K)) :=
          measure_mono hcov
      _ ≤ ∑ w : Fin K → Bool, volume (Set.Icc (p w) (p w + (3⁻¹ : ℝ) ^ K)) :=
          measure_iUnion_fintype_le _ _
      _ = ((2 ^ K : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((3⁻¹ : ℝ) ^ K) := by
          simp [Real.volume_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
            nsmul_eq_mul]
      _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ K) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; rw [← mul_pow]; ring
  have htend : Tendsto (fun K : ℕ ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ K)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num))
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le

private def boolFairMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure boolFairMeasure :=
  ⟨by simp [boolFairMeasure, ENNReal.inv_two_add_inv_two]⟩

private def cantorSeqMeasure : ProbabilityMeasure (ℕ → Bool) :=
  ⟨Measure.infinitePi fun _ : ℕ ↦ boolFairMeasure, inferInstance⟩

/-- Uniform Bernoulli product pushforward probability measure on `cantorSet`. -/
def cantorProbMeasure : ProbabilityMeasure ℝ := cantorSeqMeasure.map cantorPoint

private lemma cantorProbMeasure_toMeasure :
    (cantorProbMeasure : Measure ℝ) = (cantorSeqMeasure : Measure (ℕ → Bool)).map cantorPoint := by
  dsimp only [cantorProbMeasure]
  exact ProbabilityMeasure.toMeasure_map cantorSeqMeasure

theorem cantorProbMeasure_toMeasure_cantorSet :
    (cantorProbMeasure : Measure ℝ) cantorSet = 1 := by
  rw [cantorProbMeasure_toMeasure,
    Measure.map_apply continuous_cantorPoint.measurable measurableSet_cantorSet]
  have hpre : cantorPoint ⁻¹' cantorSet = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun b ↦ ⟨b, rfl⟩
  rw [hpre, measure_univ]

@[simp]
theorem cantorProbMeasure_cantorSet : cantorProbMeasure cantorSet = 1 := by
  rw [← NNReal.coe_inj, ProbabilityMeasure.coeFn_def]
  simp [cantorProbMeasure_toMeasure_cantorSet]

theorem cantorProbMeasure_compl_cantorSet :
    (cantorProbMeasure : Measure ℝ) cantorSetᶜ = 0 := by
  rw [measure_compl measurableSet_cantorSet (measure_ne_top _ _), measure_univ,
    cantorProbMeasure_toMeasure_cantorSet, tsub_self]

end CantorSetAndMeasure

/-! ## 2. Prefix Separation, Ball Bounds, and Cantor Logarithmic Potential -/

section CantorPotential

private lemma cantorPoint_sub_ge_of_first_diff {b b' : ℕ → Bool} {i₀ : ℕ}
    (hprev : ∀ j < i₀, b j = b' j) (hb : b i₀ = true) (hb' : b' i₀ = false) :
    (3⁻¹ : ℝ) ^ (i₀ + 1) ≤ cantorPoint b - cantorPoint b' := by
  have h1 := ((summable_cantorTerm b).sum_add_tsum_nat_add (i₀ + 1)).symm
  have h2 := ((summable_cantorTerm b').sum_add_tsum_nat_add (i₀ + 1)).symm
  change cantorPoint b = (∑ j ∈ Finset.range (i₀ + 1), cantorTerm b j) +
    ∑' m : ℕ, cantorTerm b (m + (i₀ + 1)) at h1
  change cantorPoint b' = (∑ j ∈ Finset.range (i₀ + 1), cantorTerm b' j) +
    ∑' m : ℕ, cantorTerm b' (m + (i₀ + 1)) at h2
  have hsum_prev : ∑ j ∈ Finset.range i₀, cantorTerm b j =
      ∑ j ∈ Finset.range i₀, cantorTerm b' j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [cantorTerm, hprev j (Finset.mem_range.mp hj)]
  have hpref_diff : (∑ j ∈ Finset.range (i₀ + 1), cantorTerm b j) -
      (∑ j ∈ Finset.range (i₀ + 1), cantorTerm b' j) = 2 * (3⁻¹ : ℝ) ^ (i₀ + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsum_prev]
    simp only [cantorTerm, hb, hb', ↓reduceIte, Bool.false_eq_true]
    rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]; ring
  set S₁ := ∑ j ∈ Finset.range (i₀ + 1), cantorTerm b j
  set S₂ := ∑ j ∈ Finset.range (i₀ + 1), cantorTerm b' j
  set T₁ := ∑' m : ℕ, cantorTerm b (m + (i₀ + 1))
  set T₂ := ∑' m : ℕ, cantorTerm b' (m + (i₀ + 1))
  linarith [(tsum_cantorTerm_tail b (i₀ + 1)).1, (tsum_cantorTerm_tail b' (i₀ + 1)).2]

/-- Uniform prefix separation: distinct `K`-prefixes separate `cantorPoint` images. -/
theorem abs_cantorPoint_sub_ge {b b' : ℕ → Bool} {K : ℕ} (h : ∃ i < K, b i ≠ b' i) :
    (3⁻¹ : ℝ) ^ K ≤ |cantorPoint b - cantorPoint b'| := by
  classical
  let i₀ : ℕ := Nat.find h
  have hi₀_lt : i₀ < K := (Nat.find_spec h).1
  have hi₀_ne : b i₀ ≠ b' i₀ := (Nat.find_spec h).2
  have hprev : ∀ j < i₀, b j = b' j := fun j hj ↦ by
    by_contra hne; exact Nat.find_min h hj ⟨hj.trans hi₀_lt, hne⟩
  have hpow : (3⁻¹ : ℝ) ^ K ≤ (3⁻¹ : ℝ) ^ (i₀ + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hi₀_lt
  cases h1 : b i₀ <;> cases h2 : b' i₀
  · exact absurd (h1.trans h2.symm) hi₀_ne
  · rw [abs_sub_comm]; exact hpow.trans ((cantorPoint_sub_ge_of_first_diff
      (fun j hj ↦ (hprev j hj).symm) h2 h1).trans (le_abs_self _))
  · exact hpow.trans ((cantorPoint_sub_ge_of_first_diff hprev h1 h2).trans (le_abs_self _))
  · exact absurd (h1.trans h2.symm) hi₀_ne

theorem cantorProbMeasure_toMeasure_ball_le (x : ℝ) (K : ℕ) :
    (cantorProbMeasure : Measure ℝ) (Metric.ball x ((1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ K)) ≤
      (2⁻¹ : ℝ≥0∞) ^ K := by
  rw [cantorProbMeasure_toMeasure,
    Measure.map_apply continuous_cantorPoint.measurable Metric.isOpen_ball.measurableSet]
  by_cases hne : (cantorPoint ⁻¹' Metric.ball x ((1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ K)).Nonempty
  · obtain ⟨b₀, hb₀⟩ := hne
    have hsub : cantorPoint ⁻¹' Metric.ball x ((1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ K) ⊆
        Set.pi (Finset.range K : Set ℕ) (fun i ↦ ({b₀ i} : Set Bool)) := by
      intro b hb i hi
      simp only [Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff] at hi ⊢
      by_contra hdiff
      have hsep := abs_cantorPoint_sub_ge ⟨i, hi, hdiff⟩
      have hb1 : |cantorPoint b - x| < (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ K := by
        simpa [Real.dist_eq] using hb
      have hb2 : |cantorPoint b₀ - x| < (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ K := by
        simpa [Real.dist_eq] using hb₀
      have htri : |cantorPoint b - cantorPoint b₀| ≤
          |cantorPoint b - x| + |cantorPoint b₀ - x| := by
        calc |cantorPoint b - cantorPoint b₀| =
              |(cantorPoint b - x) - (cantorPoint b₀ - x)| := by ring_nf
          _ ≤ |cantorPoint b - x| + |cantorPoint b₀ - x| := abs_sub _ _
      linarith
    have hsing : ∀ b : Bool, boolFairMeasure {b} = (2⁻¹ : ℝ≥0∞) := fun b ↦ by
      cases b <;> simp [boolFairMeasure, one_div]
    calc (cantorSeqMeasure : Measure (ℕ → Bool))
          (cantorPoint ⁻¹' Metric.ball x ((1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ K))
        ≤ (cantorSeqMeasure : Measure (ℕ → Bool))
            (Set.pi (Finset.range K : Set ℕ) (fun i ↦ ({b₀ i} : Set Bool))) :=
          measure_mono hsub
      _ = ∏ i ∈ Finset.range K, boolFairMeasure ({b₀ i} : Set Bool) :=
          Measure.infinitePi_pi (μ := fun _ : ℕ ↦ boolFairMeasure) fun i _ ↦
            measurableSet_singleton (b₀ i)
      _ = (2⁻¹ : ℝ≥0∞) ^ K := by simp [hsing, Finset.prod_const, Finset.card_range]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le

/-- Ball measure decay `cantorProbMeasure (Metric.ball x ((1/2) * (3⁻¹)^K)) ≤ (2⁻¹)^K`. -/
theorem cantorProbMeasure_ball_le (x : ℝ) (K : ℕ) :
    (cantorProbMeasure (Metric.ball x ((1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ K)) : ℝ) ≤ (2⁻¹ : ℝ) ^ K := by
  have h := ENNReal.toReal_mono (by simp) (cantorProbMeasure_toMeasure_ball_le x K)
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] at h
  simpa [one_div] using h

theorem cantorProbMeasure_singleton (x : ℝ) : (cantorProbMeasure : Measure ℝ) {x} = 0 := by
  have hle : ∀ K : ℕ, (cantorProbMeasure : Measure ℝ) {x} ≤ (2⁻¹ : ℝ≥0∞) ^ K := fun K ↦
    (measure_mono (Set.singleton_subset_iff.mpr
      (Metric.mem_ball_self (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ K)))).trans
      (cantorProbMeasure_toMeasure_ball_le x K)
  have htend : Tendsto (fun K : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ K) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) zero_le

/-- Logarithmic potential `x ↦ ∫ y, -Real.log |x - y| ∂cantorProbMeasure`. -/
def cantorPotential (x : ℝ) : ℝ :=
  ∫ y : ℝ, -Real.log |x - y| ∂(cantorProbMeasure : Measure ℝ)

/-- Unapplied definitional equation for `cantorPotential`. -/
theorem cantorPotential_def :
    cantorPotential =
      fun x : ℝ ↦ ∫ y : ℝ, -Real.log |x - y| ∂(cantorProbMeasure : Measure ℝ) := by
  rfl

@[simp]
theorem cantorPotential_apply (x : ℝ) :
    cantorPotential x = ∫ y : ℝ, -Real.log |x - y| ∂(cantorProbMeasure : Measure ℝ) := by
  rfl

private def cantorRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) * (3⁻¹ : ℝ) ^ k
private lemma cantorRadius_pos (k : ℕ) : 0 < cantorRadius k := by
  dsimp [cantorRadius]; positivity

private lemma cantorRadius_eq_mul (K k : ℕ) :
    cantorRadius K = (3 : ℝ) ^ (k + 1) * cantorRadius (K + k + 1) := by
  dsimp [cantorRadius]
  rw [add_assoc, pow_add, pow_add, pow_one, inv_pow, inv_pow]; field_simp; ring

private lemma abs_log_max_le {r d M : ℝ} (hr : 0 < r) (hd : d ≤ M) :
    |-Real.log (max d r)| ≤ |Real.log r| + |Real.log (max M r)| := by
  have h1 := Real.log_le_log hr (le_max_right d r)
  have h2 := Real.log_le_log (lt_max_of_lt_right hr) (max_le_max_right r hd)
  rw [abs_neg, abs_le]
  exact ⟨by linarith [neg_le_abs (Real.log r), abs_nonneg (Real.log (max M r))],
    by linarith [le_abs_self (Real.log (max M r)), abs_nonneg (Real.log r)]⟩

private def cantorTruncPotential (K : ℕ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, -Real.log (max |x - y| (cantorRadius K)) ∂(cantorProbMeasure : Measure ℝ)

private lemma integrable_cantorTruncKernel (K : ℕ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ -Real.log (max |x - y| (cantorRadius K)))
      (cantorProbMeasure : Measure ℝ) := by
  have hcont : Continuous (fun y : ℝ ↦ -Real.log (max |x - y| (cantorRadius K))) :=
    (Continuous.log ((continuous_abs.comp (continuous_const.sub continuous_id)).max
      continuous_const) fun y ↦ (lt_max_of_lt_right (cantorRadius_pos K)).ne').neg
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (|Real.log (cantorRadius K)| + |Real.log (max (|x| + 1) (cantorRadius K))|) ?_
  filter_upwards [ae_iff.mpr cantorProbMeasure_compl_cantorSet] with y hy
  have hy_Icc := cantorSet_subset_Icc (by simpa using hy : y ∈ cantorSet)
  rw [Real.norm_eq_abs]
  exact abs_log_max_le (cantorRadius_pos K)
    ((abs_sub x y).trans (add_le_add_right (abs_le.mpr ⟨by linarith [hy_Icc.1], hy_Icc.2⟩) |x|))

private lemma continuous_cantorTruncPotential (K : ℕ) : Continuous (cantorTruncPotential K) := by
  rw [continuous_iff_continuousAt]; intro x₀
  refine continuousAt_of_dominated (Eventually.of_forall fun x ↦
    (integrable_cantorTruncKernel K x).aestronglyMeasurable) ?_
    (integrable_const (|Real.log (cantorRadius K)| +
      |Real.log (max (|x₀| + 2) (cantorRadius K))|)) ?_
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [ae_iff.mpr cantorProbMeasure_compl_cantorSet] with y hy
    have hy_Icc := cantorSet_subset_Icc (by simpa using hy : y ∈ cantorSet)
    have hxx₀ : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
    have habs_le : |x - y| ≤ |x₀| + 2 := by
      calc |x - y| = |(x - x₀) + (x₀ - y)| := by ring_nf
        _ ≤ |x - x₀| + |x₀ - y| := abs_add_le _ _
        _ ≤ 1 + (|x₀| + |y|) := add_le_add hxx₀.le (abs_sub x₀ y)
        _ ≤ |x₀| + 2 := by linarith [(abs_le.mpr ⟨by linarith [hy_Icc.1], hy_Icc.2⟩ : |y| ≤ 1)]
    rw [Real.norm_eq_abs]; exact abs_log_max_le (cantorRadius_pos K) habs_le
  · filter_upwards with y
    exact ((Continuous.log ((continuous_abs.comp (continuous_id.sub continuous_const)).max
      continuous_const) fun x ↦ (lt_max_of_lt_right (cantorRadius_pos K)).ne').neg).continuousAt

private lemma nat_succ_le_two_mul_three_halves_pow :
    ∀ k : ℕ, (k + 1 : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k
  | 0 => by norm_num
  | k + 1 => by
      have ih := nat_succ_le_two_mul_three_halves_pow k
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      calc ((k + 1 : ℕ) + 1 : ℝ) = (k + 1 : ℝ) + 1 := by push_cast; ring
        _ ≤ 2 * (3 / 2 : ℝ) ^ k + (3 / 2 : ℝ) ^ k := add_le_add ih h1
        _ = 2 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private def cantorShell (x : ℝ) (j : ℕ) : Set ℝ :=
  {y : ℝ | cantorRadius (j + 1) ≤ |x - y| ∧ |x - y| < cantorRadius j}

private lemma measurableSet_cantorShell (x : ℝ) (j : ℕ) : MeasurableSet (cantorShell x j) :=
  (measurableSet_le measurable_const
    (continuous_abs.comp (continuous_const.sub continuous_id)).measurable).inter
    (measurableSet_lt (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
      measurable_const)

private def shellWeight (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) * Real.log 3
private lemma shellWeight_nonneg (k : ℕ) : 0 ≤ shellWeight k :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))

private def cantorTailErr (K : ℕ) : ℝ := 8 * Real.log 3 * (2⁻¹ : ℝ) ^ K
private lemma cantorTailErr_nonneg (K : ℕ) : 0 ≤ cantorTailErr K := by
  have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); dsimp [cantorTailErr]; positivity
private lemma tendsto_cantorTailErr : Tendsto cantorTailErr atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
    (by norm_num) (by norm_num)).const_mul (8 * Real.log 3)
  rw [mul_zero] at h
  exact h

private lemma exists_shell_of_lt_cantorRadius {K : ℕ} {d : ℝ} (hd0 : 0 < d)
    (hdK : d < cantorRadius K) :
    ∃ k : ℕ, cantorRadius (K + k + 1) ≤ d ∧ d < cantorRadius (K + k) := by
  classical
  have hex : ∃ m : ℕ, cantorRadius (K + m) ≤ d := by
    have ht : Tendsto (fun m : ℕ ↦ cantorRadius (K + m)) atTop (𝓝 0) := by
      simp only [cantorRadius, pow_add]
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3⁻¹ : ℝ))
        (by norm_num) (by norm_num)).const_mul ((3⁻¹ : ℝ) ^ K)).const_mul (1 / 2 : ℝ)
    exact ((ht.eventually (gt_mem_nhds hd0)).mono fun _ hm ↦ hm.le).exists
  let m₀ : ℕ := Nat.find hex
  have hm₀_pos : m₀ ≠ 0 := fun h0 ↦ by
    have hf := Nat.find_spec hex; change cantorRadius (K + m₀) ≤ d at hf
    rw [h0, add_zero] at hf; exact not_le_of_gt hdK hf
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_pos
  refine ⟨k, ?_, ?_⟩
  · have hf := Nat.find_spec hex; change cantorRadius (K + m₀) ≤ d at hf; rwa [hk_eq] at hf
  · by_contra hle; push Not at hle; exact Nat.find_min hex (by omega : k < m₀) hle

private lemma tailGap_pointwise_le (K : ℕ) (x y : ℝ) :
    ENNReal.ofReal ((-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K)))) ≤
      ∑' k : ℕ, (cantorShell x (K + k)).indicator
        (fun _ ↦ ENNReal.ofReal (shellWeight k)) y := by
  by_cases hy0 : x - y = 0
  · have hrK_le : cantorRadius K ≤ 1 := by
      have hpow : (3⁻¹ : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp [cantorRadius]; linarith
    have hle0 : (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K))) ≤ 0 := by
      rw [hy0, abs_zero, Real.log_zero, neg_zero, zero_sub, neg_neg,
        max_eq_right (cantorRadius_pos K).le]
      exact Real.log_nonpos (cantorRadius_pos K).le hrK_le
    rw [ENNReal.ofReal_of_nonpos hle0]; exact zero_le
  · by_cases hyK : cantorRadius K ≤ |x - y|
    · rw [max_eq_left hyK, sub_self, ENNReal.ofReal_zero]; exact zero_le
    · push Not at hyK
      obtain ⟨k, hk_lo, hk_hi⟩ := exists_shell_of_lt_cantorRadius (abs_pos.mpr hy0) hyK
      have hlog_eq : Real.log (cantorRadius K) - Real.log (cantorRadius (K + k + 1)) =
          shellWeight k := by
        rw [cantorRadius_eq_mul K k, Real.log_mul (by positivity) (cantorRadius_pos _).ne',
          Real.log_pow]; dsimp [shellWeight]; ring
      have hlog_y : -Real.log |x - y| ≤ -Real.log (cantorRadius (K + k + 1)) :=
        neg_le_neg (Real.log_le_log (cantorRadius_pos _) hk_lo)
      have hgap_le : (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K))) ≤
          shellWeight k := by
        rw [max_eq_right hyK.le]; linarith
      refine (ENNReal.ofReal_le_ofReal hgap_le).trans ?_
      have hmem : y ∈ cantorShell x (K + k) := ⟨hk_lo, hk_hi⟩
      simpa [Set.indicator_of_mem hmem] using le_tsum
        (fun j ↦ (cantorShell x (K + j)).indicator (fun _ ↦ ENNReal.ofReal (shellWeight j)) y) k

private lemma integral_tailGap_of_measure (μ : Measure ℝ)
    (hball : ∀ x K, μ (Metric.ball x (cantorRadius K)) ≤ (2⁻¹ : ℝ≥0∞) ^ K)
    (hsing : ∀ x, μ {x} = 0) (K : ℕ) (x : ℝ) :
    Integrable
      (fun y : ℝ ↦ (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K)))) μ ∧
    0 ≤ ∫ y : ℝ,
      (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K))) ∂μ ∧
    ∫ y : ℝ, (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K))) ∂μ ≤
      cantorTailErr K := by
  have hs_geom : Summable (fun k : ℕ ↦ 2 * Real.log 3 * (2⁻¹ : ℝ) ^ K * (3 / 4 : ℝ) ^ k) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hterm : ∀ k : ℕ,
      shellWeight k * (2⁻¹ : ℝ) ^ (K + k) ≤
        2 * Real.log 3 * (2⁻¹ : ℝ) ^ K * (3 / 4 : ℝ) ^ k := fun k ↦ by
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hk := nat_succ_le_two_mul_three_halves_pow k
    calc shellWeight k * (2⁻¹ : ℝ) ^ (K + k)
        = Real.log 3 * (2⁻¹ : ℝ) ^ K * (((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ k) := by
          dsimp [shellWeight]; push_cast; rw [pow_add]; ring
      _ ≤ Real.log 3 * (2⁻¹ : ℝ) ^ K * ((2 * (3 / 2 : ℝ) ^ k) * (2⁻¹ : ℝ) ^ k) := by gcongr
      _ = 2 * Real.log 3 * (2⁻¹ : ℝ) ^ K * (3 / 4 : ℝ) ^ k := by
          rw [mul_assoc (2 : ℝ), ← mul_pow]; norm_num; ring
  have hs_lhs : Summable (fun k : ℕ ↦ shellWeight k * (2⁻¹ : ℝ) ^ (K + k)) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (shellWeight_nonneg k) (by positivity))
      hterm hs_geom
  have hsum_bound : (∑' k : ℕ, shellWeight k * (2⁻¹ : ℝ) ^ (K + k)) ≤ cantorTailErr K := by
    calc (∑' k : ℕ, shellWeight k * (2⁻¹ : ℝ) ^ (K + k))
        ≤ ∑' k : ℕ, 2 * Real.log 3 * (2⁻¹ : ℝ) ^ K * (3 / 4 : ℝ) ^ k :=
          hs_lhs.tsum_le_tsum hterm hs_geom
      _ = 2 * Real.log 3 * (2⁻¹ : ℝ) ^ K * ∑' k : ℕ, (3 / 4 : ℝ) ^ k := tsum_mul_left
      _ = cantorTailErr K := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; dsimp [cantorTailErr]; ring
  have htsum_eq :
      (∫⁻ y : ℝ, ∑' k : ℕ,
        (cantorShell x (K + k)).indicator (fun _ ↦ ENNReal.ofReal (shellWeight k)) y ∂μ) =
      ∑' k : ℕ, ENNReal.ofReal (shellWeight k) * μ (cantorShell x (K + k)) := by
    rw [lintegral_tsum (f := fun k y ↦
      (cantorShell x (K + k)).indicator (fun _ ↦ ENNReal.ofReal (shellWeight k)) y)
      (fun k ↦ aemeasurable_const.indicator (measurableSet_cantorShell x (K + k)))]
    exact tsum_congr fun k ↦ by
      rw [lintegral_indicator (measurableSet_cantorShell x (K + k)), setLIntegral_const]
  have hlint :
      ∫⁻ y : ℝ, ENNReal.ofReal
        ((-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K)))) ∂μ ≤
      ENNReal.ofReal (cantorTailErr K) := by
    calc ∫⁻ y : ℝ, ENNReal.ofReal
          ((-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K)))) ∂μ
        ≤ ∫⁻ y : ℝ, ∑' k : ℕ, (cantorShell x (K + k)).indicator
            (fun _ ↦ ENNReal.ofReal (shellWeight k)) y ∂μ :=
          lintegral_mono (tailGap_pointwise_le K x)
      _ = ∑' k : ℕ, ENNReal.ofReal (shellWeight k) * μ (cantorShell x (K + k)) := htsum_eq
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (shellWeight k * (2⁻¹ : ℝ) ^ (K + k)) := by
          refine tsum_le_tsum fun k ↦ ?_
          rw [ENNReal.ofReal_mul (shellWeight_nonneg k), ENNReal.ofReal_pow (by norm_num),
            show ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) from by
              rw [show (2⁻¹ : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
              norm_num]
          gcongr
          exact (measure_mono fun y hy ↦ by
            simpa [cantorShell, Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hy.2).trans
            (hball x (K + k))
      _ = ENNReal.ofReal (∑' k : ℕ, shellWeight k * (2⁻¹ : ℝ) ^ (K + k)) :=
          (ENNReal.ofReal_tsum_of_nonneg
            (fun k ↦ mul_nonneg (shellWeight_nonneg k) (by positivity)) hs_lhs).symm
      _ ≤ ENNReal.ofReal (cantorTailErr K) := ENNReal.ofReal_le_ofReal hsum_bound
  have hmeas_gap :
      Measurable (fun y : ℝ ↦ (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K)))) :=
    (Real.measurable_log.comp
      (continuous_abs.comp (continuous_const.sub continuous_id)).measurable).neg.sub
      (Real.measurable_log.comp
        ((continuous_abs.comp (continuous_const.sub continuous_id)).measurable.max
          measurable_const)).neg
  have hgap_nn :
      0 ≤ᵐ[μ] fun y : ℝ ↦ (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K))) :=
    (ae_iff.mpr (by simpa using hsing x)).mono fun y hy ↦ sub_nonneg.mpr
      (neg_le_neg (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy))) (le_max_left _ _)))
  have hint_gap :
      Integrable (fun y : ℝ ↦ (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K)))) μ :=
    ⟨hmeas_gap.stronglyMeasurable.aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr_ae (hgap_nn.mono fun y hy ↦ Real.eNorm_of_nonneg hy)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
  have hint_nn :
      0 ≤ ∫ y : ℝ, (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K))) ∂μ :=
    integral_nonneg_of_ae hgap_nn
  have hint_le :
      ∫ y : ℝ, (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K))) ∂μ ≤
        cantorTailErr K := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint
    rwa [← ofReal_integral_eq_lintegral_ofReal hint_gap hgap_nn,
      ENNReal.toReal_ofReal hint_nn, ENNReal.toReal_ofReal (cantorTailErr_nonneg K)] at h1
  exact ⟨hint_gap, hint_nn, hint_le⟩

private lemma integrable_neg_log_abs_cantorProbMeasure (x : ℝ) :
    Integrable (fun y : ℝ ↦ -Real.log |x - y|) (cantorProbMeasure : Measure ℝ) :=
  ((integrable_cantorTruncKernel 0 x).add
    (integral_tailGap_of_measure (cantorProbMeasure : Measure ℝ)
      cantorProbMeasure_toMeasure_ball_le cantorProbMeasure_singleton 0 x).1).congr
    (Eventually.of_forall fun y ↦ by dsimp; ring)

/-- Continuity of `cantorPotential` on `ℝ`. -/
theorem continuous_cantorPotential : Continuous cantorPotential := by
  have hunif : TendstoUniformly cantorTruncPotential cantorPotential atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (tendsto_cantorTailErr.eventually (gt_mem_nhds hε))
    refine eventually_atTop.mpr ⟨K₀, fun K hK x ↦ ?_⟩
    rcases integral_tailGap_of_measure (cantorProbMeasure : Measure ℝ)
      cantorProbMeasure_toMeasure_ball_le cantorProbMeasure_singleton K x with
      ⟨_, hint_nn, hint_le⟩
    have hdiff_eq : cantorPotential x - cantorTruncPotential K x =
        ∫ y, (-Real.log |x - y|) - (-Real.log (max |x - y| (cantorRadius K)))
          ∂(cantorProbMeasure : Measure ℝ) :=
      (integral_sub (integrable_neg_log_abs_cantorProbMeasure x)
        (integrable_cantorTruncKernel K x)).symm
    rw [Real.dist_eq, hdiff_eq, abs_of_nonneg hint_nn]; exact hint_le.trans_lt (hK₀ K hK)
  exact hunif.continuous (Eventually.of_forall continuous_cantorTruncPotential).frequently

/-- Product integrability of `Real.log |x - y|` under `cantorProbMeasure × cantorProbMeasure`. -/
theorem integrable_log_abs_sub_cantorProbMeasure :
    Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|)
      ((cantorProbMeasure : Measure ℝ).prod (cantorProbMeasure : Measure ℝ)) := by
  let μ : Measure ℝ := (cantorProbMeasure : Measure ℝ)
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) :=
    Real.measurable_log.comp
      (continuous_abs.measurable.comp (continuous_fst.sub continuous_snd).measurable)
  rw [integrable_prod_iff hmeas.stronglyMeasurable.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun x ↦
    by simpa using (integrable_neg_log_abs_cantorProbMeasure x).neg, ?_⟩
  obtain ⟨C, hC⟩ :=
    isCompact_cantorSet.exists_bound_of_continuousOn continuous_cantorPotential.continuousOn
  refine Integrable.of_bound
    hmeas.norm.stronglyMeasurable.aestronglyMeasurable.integral_prod_right' C ?_
  filter_upwards [ae_iff.mpr cantorProbMeasure_compl_cantorSet] with x hx
  have hx_Icc := cantorSet_subset_Icc (by simpa using hx : x ∈ cantorSet)
  have hcongr : (fun y : ℝ ↦ ‖Real.log |x - y|‖) =ᵐ[μ] fun y : ℝ ↦ -Real.log |x - y| := by
    filter_upwards [ae_iff.mpr cantorProbMeasure_compl_cantorSet] with y hy
    have hy_Icc := cantorSet_subset_Icc (by simpa using hy : y ∈ cantorSet)
    have hle1 : |x - y| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hx_Icc.1, hy_Icc.2], by linarith [hx_Icc.2, hy_Icc.1]⟩
    rw [Real.norm_eq_abs, abs_of_nonpos]
    by_cases hxy : x - y = 0
    · simp [hxy]
    · exact Real.log_nonpos (abs_pos.mpr hxy).le hle1
  rw [Real.norm_eq_abs, integral_congr_ae hcongr]; exact hC x (by simpa using hx)

end CantorPotential

/-! ## 3. Multi-Trace Interaction and Assumptions for `cantorProbMeasure` -/

section CantorMultiTraceAssumptions

private lemma cantorPotential_le_bound :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ z : ℝ, cantorPotential z ≤ M₀ := by
  refine ⟨Real.log 2 + cantorTailErr 0,
    add_nonneg (Real.log_nonneg (by norm_num)) (cantorTailErr_nonneg 0), fun z ↦ ?_⟩
  let μ : Measure ℝ := (cantorProbMeasure : Measure ℝ)
  rcases integral_tailGap_of_measure μ cantorProbMeasure_toMeasure_ball_le
    cantorProbMeasure_singleton 0 z with ⟨hint_gap, _, hgap_le⟩
  have htrunc_le : cantorTruncPotential 0 z ≤ Real.log 2 := by
    have hpt : ∀ y : ℝ, -Real.log (max |z - y| (cantorRadius 0)) ≤ Real.log 2 := fun y ↦ by
      have h1 : (1 / 2 : ℝ) ≤ max |z - y| (cantorRadius 0) := by simp [cantorRadius]
      have h2 := Real.log_le_log (by norm_num) h1; rw [one_div, Real.log_inv] at h2; linarith
    exact (integral_mono (integrable_cantorTruncKernel 0 z) (integrable_const _) hpt).trans_eq
      (by simp)
  have hsplit : cantorPotential z = cantorTruncPotential 0 z +
      ∫ y, (-Real.log |z - y|) - (-Real.log (max |z - y| (cantorRadius 0))) ∂μ := by
    change cantorPotential z = (∫ y, -Real.log (max |z - y| (cantorRadius 0)) ∂μ) + _
    rw [← integral_add (integrable_cantorTruncKernel 0 z) hint_gap]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp; ring)
  linarith

private def cantorPotBound : ℝ := Classical.choose cantorPotential_le_bound
private lemma cantorPotBound_spec :
    0 ≤ cantorPotBound ∧ ∀ z : ℝ, cantorPotential z ≤ cantorPotBound :=
  Classical.choose_spec cantorPotential_le_bound

private lemma neg_log_add_one_le_cantorPotential (z : ℝ) :
    -Real.log (|z| + 1) ≤ cantorPotential z := by
  have hsing : (cantorProbMeasure : Measure ℝ) {z}ᶜᶜ = 0 := by
    simpa using cantorProbMeasure_singleton z
  have hpt : (fun _ : ℝ ↦ -Real.log (|z| + 1)) ≤ᵐ[(cantorProbMeasure : Measure ℝ)]
      fun y : ℝ ↦ -Real.log |z - y| := by
    filter_upwards [ae_iff.mpr hsing,
      ae_iff.mpr cantorProbMeasure_compl_cantorSet] with y hy_ne hy_mem
    have hy_Icc := cantorSet_subset_Icc hy_mem
    have habs : |z - y| ≤ |z| + 1 :=
      (abs_sub z y).trans (add_le_add_right (abs_le.mpr ⟨by linarith [hy_Icc.1], hy_Icc.2⟩) |z|)
    exact neg_le_neg (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hy_ne))) habs)
  calc -Real.log (|z| + 1) =
        ∫ _ : ℝ, -Real.log (|z| + 1) ∂(cantorProbMeasure : Measure ℝ) := by simp
    _ ≤ cantorPotential z :=
        integral_mono_ae (integrable_const _) (integrable_neg_log_abs_cantorProbMeasure z) hpt

private lemma abs_sub_one_le_infDist (z : ℝ) : |z| - 1 ≤ Metric.infDist z cantorSet := by
  refine (Metric.le_infDist ⟨0, zero_mem_cantorSet⟩).mpr fun y hy ↦ ?_
  have hy_Icc := cantorSet_subset_Icc hy
  rw [Real.dist_eq]
  linarith [abs_sub_abs_le_abs_sub z y, (abs_le.mpr ⟨by linarith [hy_Icc.1], hy_Icc.2⟩ : |y| ≤ 1)]

private lemma infDist_le_abs (z : ℝ) : Metric.infDist z cantorSet ≤ |z| := by
  simpa [Real.dist_eq] using Metric.infDist_le_dist_of_mem zero_mem_cantorSet (x := z)

/-- Multi-trace interaction `U(x, y)` on `ℝ²` with Euler–Lagrange factor `2 * cantorPotential`. -/
def cantorMultiTraceU (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((Metric.infDist (x 0) cantorSet - 2 * cantorPotential (x 0)) +
      (Metric.infDist (x 1) cantorSet - 2 * cantorPotential (x 1)))

/-- Unapplied definitional equation for `cantorMultiTraceU`. -/
theorem cantorMultiTraceU_def :
    cantorMultiTraceU = fun x : Fin 2 → ℝ ↦
      (1 / 2 : ℝ) *
        ((Metric.infDist (x 0) cantorSet - 2 * cantorPotential (x 0)) +
          (Metric.infDist (x 1) cantorSet - 2 * cantorPotential (x 1))) := by
  rfl

@[simp]
theorem cantorMultiTraceU_apply (x : Fin 2 → ℝ) :
    cantorMultiTraceU x =
      (1 / 2 : ℝ) *
        ((Metric.infDist (x 0) cantorSet - 2 * cantorPotential (x 0)) +
          (Metric.infDist (x 1) cantorSet - 2 * cantorPotential (x 1))) := by
  rfl

private def cantorSinglePot (z : ℝ) : ℝ :=
  Metric.infDist z cantorSet - 2 * cantorPotential z

private lemma continuous_cantorSinglePot : Continuous cantorSinglePot :=
  (Metric.continuous_infDist_pt cantorSet).sub (continuous_const.mul continuous_cantorPotential)

private lemma log_one_add_sq_le_two_mul_abs (z : ℝ) : Real.log (1 + z ^ 2) ≤ 2 * |z| := by
  have h1 : 1 + z ^ 2 ≤ Real.exp (2 * |z|) := by
    calc 1 + z ^ 2 = |z| ^ 2 + 1 := by rw [sq_abs]; ring
      _ ≤ (|z| + 1) ^ 2 := by nlinarith [abs_nonneg z]
      _ ≤ (Real.exp |z|) ^ 2 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp |z|) 2
      _ = Real.exp (2 * |z|) := by rw [← Real.exp_nat_mul]; ring_nf
  simpa [Real.log_exp] using Real.log_le_log (by positivity) h1

private lemma log_one_add_sq_le_quarter_abs (z : ℝ) :
    Real.log (1 + z ^ 2) ≤ (1 / 4 : ℝ) * |z| + 600 := by
  by_cases hz : |z| ≤ 300
  · linarith [log_one_add_sq_le_two_mul_abs z, abs_nonneg z]
  · push Not at hz
    have h1 : 1 + z ^ 2 ≤ (1 + |z|) ^ 2 := by rw [← sq_abs z]; nlinarith [abs_nonneg z]
    have h2 : Real.log (1 + z ^ 2) ≤ 2 * Real.log (1 + |z|) :=
      (Real.log_le_log (by positivity) h1).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
    have h3 : Real.log (1 + |z|) ≤ 2 * Real.sqrt (1 + |z|) := by
      have hpow :=
        Real.log_le_rpow_div (by positivity : 0 ≤ 1 + |z|) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at hpow; linarith
    have hsq : Real.sqrt (1 + |z|) ≤ |z| / 16 := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    linarith

private lemma integral_symmPair_eq (V : ℝ → ℝ) (hV_cont : Continuous V) (M : ℝ) (hM : 0 ≤ M)
    (hV_ge : ∀ z : ℝ, -2 * M ≤ V z) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hU : Integrable (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (V (x 0) + V (x 1)))
      (Measure.pi fun _ : Fin 2 ↦ ρ)) :
    Integrable V ρ ∧
      ∫ x : Fin 2 → ℝ, (1 / 2 : ℝ) * (V (x 0) + V (x 1)) ∂(Measure.pi fun _ : Fin 2 ↦ ρ) =
        ∫ z : ℝ, V z ∂ρ := by
  let ρ2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ ρ
  have hdom : Integrable (fun x : Fin 2 → ℝ ↦ V (x 0)) ρ2 := by
    refine ((hU.norm.const_mul 2).add (integrable_const (4 * M))).mono'
      (hV_cont.comp (continuous_apply 0)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    have h0 := hV_ge (x 0); have h1 := hV_ge (x 1)
    have habs1 := neg_le_abs ((1 / 2 : ℝ) * (V (x 0) + V (x 1)))
    have habs2 := le_abs_self ((1 / 2 : ℝ) * (V (x 0) + V (x 1)))
    dsimp only [Pi.add_apply]
    simp only [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hmp0 := measurePreserving_eval (fun _ : Fin 2 ↦ ρ) 0
  have hV : Integrable V ρ := by
    rw [← hmp0.map_eq]
    exact (integrable_map_measure
      hV_cont.aestronglyMeasurable hmp0.measurable.aemeasurable).mpr hdom
  refine ⟨hV, ?_⟩
  have hi : ∀ j : Fin 2, Integrable (fun x : Fin 2 → ℝ ↦ V (x j)) ρ2 := fun j ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ ρ) j).integrable_comp_of_integrable hV
  have hev : ∀ j : Fin 2, ∫ x : Fin 2 → ℝ, V (x j) ∂ρ2 = ∫ z : ℝ, V z ∂ρ := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ ρ) j; conv_rhs => rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hV.aestronglyMeasurable)).symm
  rw [integral_const_mul, integral_add (hi 0) (hi 1), hev 0, hev 1]; ring

private def mkSymmPairAssumptions (V : ℝ → ℝ) (hV_cont : Continuous V) (M : ℝ) (hM : 0 ≤ M)
    (hV_ge : ∀ z : ℝ, -2 * M ≤ V z)
    (hV_growth : Tendsto (fun z : ℝ ↦ (1 / 2 : ℝ) * V z - M - 1 * Real.log (1 + z ^ 2))
      (cocompact ℝ) atTop) :
    MultiTraceInteractionAssumptions 2 2
      (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (V (x 0) + V (x 1))) :=
  { β_pos := by norm_num
    k_ge_two := le_rfl
    continuous_U := continuous_const.mul ((hV_cont.comp (continuous_apply 0)).add
      (hV_cont.comp (continuous_apply 1)))
    perm_invariant := fun σ x ↦ by
      simp only [Function.comp_apply]
      rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0 | h0 <;>
        rcases (by omega : σ 1 = 0 ∨ σ 1 = 1) with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · rw [h0, h1]
      · rw [h0, h1]; ring
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    u := fun z ↦ (1 / 2 : ℝ) * V z - M
    continuous_u := (continuous_const.mul hV_cont).sub continuous_const
    U_ge_u := fun i x ↦ by
      fin_cases i <;> dsimp <;> linarith [hV_ge (x 0), hV_ge (x 1)]
    tendsto_u_sub_log := by
      simpa [show max (2 : ℝ) 2 / 2 = 1 by norm_num] using hV_growth
    candidateSet := Set.univ
    minimizer_mem_candidateSet := fun _ _ ↦ trivial
    convex_integral_U := fun μ _ ν _ _ _ hU_int ↦ by
      refine ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hcomb : a * s₁ + b * s₂ ∈ Set.Icc (0 : ℝ) 1 := (convex_Icc 0 1) hs₁ hs₂ ha hb hab
      have h0 := integral_symmPair_eq V hV_cont M hM hV_ge (probMix μ ν 0 : Measure ℝ)
        (hU_int 0 ⟨le_rfl, zero_le_one⟩)
      have h1 := integral_symmPair_eq V hV_cont M hM hV_ge (probMix μ ν 1 : Measure ℝ)
        (hU_int 1 ⟨zero_le_one, le_rfl⟩)
      simp only [probMix_zero, probMix_one] at h0 h1
      rw [(integral_symmPair_eq V hV_cont M hM hV_ge _ (hU_int _ hcomb)).2,
        (integral_symmPair_eq V hV_cont M hM hV_ge _ (hU_int _ hs₁)).2,
        (integral_symmPair_eq V hV_cont M hM hV_ge _ (hU_int _ hs₂)).2,
        integral_probMix_of_mem μ ν hcomb h0.1 h1.1, integral_probMix_of_mem μ ν hs₁ h0.1 h1.1,
        integral_probMix_of_mem μ ν hs₂ h0.1 h1.1, show a = 1 - b by linarith]
      exact le_of_eq (by ring) }

/-- `cantorMultiTraceU` satisfies `MultiTraceInteractionAssumptions 2 2 cantorMultiTraceU`. -/
def cantorMultiTraceAssumptions : MultiTraceInteractionAssumptions 2 2 cantorMultiTraceU :=
  mkSymmPairAssumptions cantorSinglePot continuous_cantorSinglePot cantorPotBound
    cantorPotBound_spec.1
    (fun z ↦ by
      dsimp [cantorSinglePot]
      linarith [Metric.infDist_nonneg (x := z) (s := cantorSet), cantorPotBound_spec.2 z])
    (by
      rw [cocompact_eq_atBot_atTop, tendsto_sup]
      have hdom : ∀ z : ℝ, (1 / 4 : ℝ) * |z| - (601 + 2 * cantorPotBound) ≤
          (1 / 2 : ℝ) * cantorSinglePot z - cantorPotBound - 1 * Real.log (1 + z ^ 2) :=
        fun z ↦ by
          have hV : |z| - 1 - 2 * cantorPotBound ≤ cantorSinglePot z := by
            dsimp [cantorSinglePot]; linarith [abs_sub_one_le_infDist z, cantorPotBound_spec.2 z]
          linarith [log_one_add_sq_le_quarter_abs z]
      exact ⟨Filter.tendsto_atTop_mono hdom
          ((tendsto_abs_atBot_atTop.const_mul_atTop
            (by norm_num : (0 : ℝ) < 1 / 4)).atTop_add tendsto_const_nhds),
        Filter.tendsto_atTop_mono hdom
          ((tendsto_abs_atTop_atTop.const_mul_atTop
            (by norm_num : (0 : ℝ) < 1 / 4)).atTop_add tendsto_const_nhds)⟩)

end CantorMultiTraceAssumptions

/-! ## 4. Identification of the Equilibrium Measure with `cantorProbMeasure` -/

section EquilibriumIdentification

private lemma prod_diag_eq_zero_of_singleton_zero {μ : Measure ℝ} [SFinite μ]
    (hsing : ∀ x : ℝ, μ {x} = 0) : (μ.prod μ) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hd : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply_symm hd]
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_right hd).aemeasurable).mpr ?_
  refine Eventually.of_forall fun y ↦ ?_
  have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := by ext x; simp
  dsimp only; rw [hpre, hsing y]; rfl

private lemma quarter_abs_le_symmPair_energy (V : ℝ → ℝ) (M : ℝ)
    (hV_lo : ∀ z : ℝ, |z| - 1 - 2 * M ≤ V z) (x : Fin 2 → ℝ) (hx : x ∉ diagonalPairSet 2) :
    (1 / 8 : ℝ) * (|x 0| + |x 1|) - (601 + 2 * M) ≤
      (1 / 2 : ℝ) * (V (x 0) + V (x 1)) - permAvg 2 2 (uVdm 2) x := by
  have hperm := permAvg_uVdm_le_avg_log (by norm_num : (0 : ℝ) ≤ 2) le_rfl hx
  rw [Fin.sum_univ_two] at hperm
  have hperm' : permAvg 2 2 (uVdm 2) x ≤
      (1 / 2 : ℝ) * Real.log (1 + (x 0) ^ 2) + (1 / 2 : ℝ) * Real.log (1 + (x 1) ^ 2) := by
    refine hperm.trans_eq ?_
    norm_num; ring
  linarith [hV_lo (x 0), hV_lo (x 1), log_one_add_sq_le_quarter_abs (x 0),
    log_one_add_sq_le_quarter_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]

private lemma integrable_log_abs_of_permAvg_two {m : Measure ℝ} [IsProbabilityMeasure m]
    (hdiag_pi : Measure.pi (fun _ : Fin 2 ↦ m) (diagonalPairSet 2) = 0)
    (hperm : Integrable (permAvg 2 2 (uVdm 2)) (Measure.pi fun _ : Fin 2 ↦ m)) :
    Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (m.prod m) := by
  have hmp := measurePreserving_finTwoArrow m
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) :=
    Real.measurable_log.comp
      (continuous_abs.measurable.comp (continuous_fst.sub continuous_snd).measurable)
  rw [← hmp.map_eq, integrable_map_measure hmeas.stronglyMeasurable.aestronglyMeasurable
    hmp.measurable.aemeasurable]
  refine hperm.congr ?_
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin 2 ↦ m), x ∉ diagonalPairSet 2 := by
    refine ae_iff.mpr ?_
    rw [show {x : Fin 2 → ℝ | ¬x ∉ diagonalPairSet 2} = diagonalPairSet 2 from
      Set.ext fun _ ↦ not_not]
    exact hdiag_pi
  filter_upwards [hae] with x hx
  have hne : x 0 ≠ x 1 := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (not_mem_diagonalPairSet_iff_injective.mp hx h)
  rw [permAvg_two_apply]
  have hfilt :
      (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦ p.1 ≠ p.2) = {(0, 1), (1, 0)} := by
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp
  rw [hfilt, Finset.sum_pair (by decide),
    uVdm_eq_half_log_abs (β := 2) (by simpa using hne),
    uVdm_eq_half_log_abs (β := 2) (by simpa using hne.symm)]
  simp only [Function.comp_apply, MeasurableEquiv.finTwoArrow_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [abs_sub_comm (x 1) (x 0)]
  norm_num; ring

private lemma finiteEnergy_symmPair_props (V : ℝ → ℝ) (hV_cont : Continuous V) (M : ℝ)
    (hM : 0 ≤ M) (hV_ge : ∀ z : ℝ, -2 * M ≤ V z) (hV_lo : ∀ z : ℝ, |z| - 1 - 2 * M ≤ V z)
    (hV_hi : ∀ z : ℝ, V z ≤ |z| + 2 * |z| + 2 * M)
    (h : MultiTraceInteractionAssumptions 2 2
      (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (V (x 0) + V (x 1))))
    {ν : ProbabilityMeasure ℝ}
    (hfin : multiTraceEnergy 2 2
      (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (V (x 0) + V (x 1))) ν < ⊤) :
    ((ν : Measure ℝ).prod (ν : Measure ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 ∧
      Integrable (fun z : ℝ ↦ Real.log (1 + z ^ 2)) (ν : Measure ℝ) ∧
      Integrable (fun z : ℝ ↦ |z|) (ν : Measure ℝ) ∧
      Integrable V (ν : Measure ℝ) ∧
      Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) ((ν : Measure ℝ).prod (ν : Measure ℝ)) ∧
      multiTraceEnergy 2 2 (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (V (x 0) + V (x 1))) ν =
        (((∫ z : ℝ, V z ∂(ν : Measure ℝ)) +
          (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂((ν : Measure ℝ).prod (ν : Measure ℝ))) : ℝ) :
          EReal) := by
  let U : (Fin 2 → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (V (x 0) + V (x 1))
  let m : Measure ℝ := (ν : Measure ℝ)
  let m2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ m
  obtain ⟨b, hb_E⟩ := h.exists_lower_bound
  have hdiag_pi : m2 (diagonalPairSet 2) = 0 := by
    by_contra hne
    exact hfin.ne
      (multiTraceEnergy_eq_top_of_pos_measure_diagonal le_rfl h.continuous_U.measurable ν hb_E hne)
  have hdiag_pair : (m.prod m) {p : ℝ × ℝ | p.1 = p.2} = 0 :=
    (pi_diagonalPairSet_eq_zero_iff le_rfl m).mp hdiag_pi
  have hs_lt : ∫⁻ x : Fin 2 → ℝ, (energyIntegrand 2 2 U x - (b : EReal)).toENNReal ∂m2 < ⊤ := by
    by_contra htop; rw [not_lt, top_le_iff] at htop
    have heq := multiTraceEnergy_eq_lintegral_sub h.continuous_U.measurable ν hb_E
    rw [htop, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot b)] at heq
    exact hfin.ne heq
  have habs_int : Integrable (fun z : ℝ ↦ |z|) m := by
    have hpt : ∀ x : Fin 2 → ℝ,
        ENNReal.ofReal ((1 / 8 : ℝ) * (|x 0| + |x 1|) - (601 + 2 * M + |b|)) ≤
          (energyIntegrand 2 2 U x - (b : EReal)).toENNReal := fun x ↦ by
      by_cases hdiag : x ∈ diagonalPairSet 2
      · rw [energyIntegrand_of_mem_diagonal le_rfl U hdiag]; simp
      · rw [energyIntegrand_of_not_mem_diagonal U hdiag, ← EReal.coe_sub,
          EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
        dsimp only [U]
        exact ENNReal.ofReal_le_ofReal
          (by linarith [quarter_abs_le_symmPair_energy V M hV_lo x hdiag, le_abs_self b])
    have hfin_abs0 : ∫⁻ x : Fin 2 → ℝ, ENNReal.ofReal ((1 / 8 : ℝ) * |x 0|) ∂m2 < ⊤ := by
      let g1 : (Fin 2 → ℝ) → ℝ≥0∞ := fun x ↦
        ENNReal.ofReal ((1 / 8 : ℝ) * (|x 0| + |x 1|) - (601 + 2 * M + |b|))
      let g2 : ℝ≥0∞ := ENNReal.ofReal (601 + 2 * M + |b|)
      have hle_sum : ∀ x : Fin 2 → ℝ,
          ENNReal.ofReal ((1 / 8 : ℝ) * |x 0|) ≤ g1 x + g2 := fun x ↦
        (ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg (x 1)])).trans ENNReal.ofReal_add_le
      have hsum_lt : ∫⁻ x : Fin 2 → ℝ, (g1 x + g2) ∂m2 < ⊤ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        exact ENNReal.add_lt_top.mpr ⟨(lintegral_mono hpt).trans_lt hs_lt, ENNReal.ofReal_lt_top⟩
      exact (lintegral_mono hle_sum).trans_lt hsum_lt
    have hmp := measurePreserving_eval (fun _ : Fin 2 ↦ m) 0
    have hmeas0 : Measurable (fun z : ℝ ↦ ENNReal.ofReal ((1 / 8 : ℝ) * |z|)) :=
      (measurable_const.mul continuous_abs.measurable).ennreal_ofReal
    have hfin_abs0' : ∫⁻ z : ℝ, ENNReal.ofReal ((1 / 8 : ℝ) * |z|) ∂m < ⊤ := by
      rw [← hmp.lintegral_comp hmeas0]
      exact hfin_abs0
    refine ⟨continuous_abs.aestronglyMeasurable, ?_⟩
    have hcongr : (fun z : ℝ ↦ ‖|z|‖ₑ) = fun z : ℝ ↦ 8 * ENNReal.ofReal ((1 / 8 : ℝ) * |z|) := by
      ext z
      rw [Real.eNorm_of_nonneg (abs_nonneg z), ← ENNReal.ofReal_ofNat 8,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    have hmul : ∫⁻ z : ℝ, 8 * ENNReal.ofReal ((1 / 8 : ℝ) * |z|) ∂m =
        8 * ∫⁻ z : ℝ, ENNReal.ofReal ((1 / 8 : ℝ) * |z|) ∂m :=
      lintegral_const_mul 8 (measurable_const.mul continuous_abs.measurable).ennreal_ofReal
    rw [HasFiniteIntegral, hcongr, hmul]
    exact ENNReal.mul_lt_top (by norm_num) hfin_abs0'
  have hlog1 : Integrable (fun z : ℝ ↦ Real.log (1 + z ^ 2)) m := by
    refine (habs_int.const_mul 2).mono'
      (Continuous.log (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg z]))]
    exact log_one_add_sq_le_two_mul_abs z
  have hV_int : Integrable V m := by
    refine ((habs_int.const_mul 3).add (integrable_const (2 * M))).mono'
      hV_cont.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hV_ge z, abs_nonneg z], by linarith [hV_hi z]⟩
  have hU_int : Integrable U m2 := by
    have h0 := (measurePreserving_eval (fun _ : Fin 2 ↦ m) 0).integrable_comp_of_integrable hV_int
    have h1 := (measurePreserving_eval (fun _ : Fin 2 ↦ m) 1).integrable_comp_of_integrable hV_int
    exact ((h0.add h1).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun x ↦ rfl)
  have hae_off : ∀ᵐ x ∂m2, x ∉ diagonalPairSet 2 := by
    refine ae_iff.mpr ?_
    rw [show {x : Fin 2 → ℝ | ¬x ∉ diagonalPairSet 2} = diagonalPairSet 2 from
      Set.ext fun _ ↦ not_not]
    exact hdiag_pi
  have hW_int : Integrable (fun x : Fin 2 → ℝ ↦ U x - permAvg 2 2 (uVdm 2) x) m2 := by
    have hWb_int : Integrable (fun x : Fin 2 → ℝ ↦ U x - permAvg 2 2 (uVdm 2) x - b) m2 := by
      refine ⟨((h.continuous_U.measurable.sub (measurable_permAvg (measurable_uVdm 2))).sub
        measurable_const).stronglyMeasurable.aestronglyMeasurable, ?_⟩
      have hcongr : (fun x : Fin 2 → ℝ ↦ ‖U x - permAvg 2 2 (uVdm 2) x - b‖ₑ) =ᵐ[m2]
          fun x ↦ (energyIntegrand 2 2 U x - (b : EReal)).toENNReal := by
        filter_upwards [hae_off] with x hx
        have hbr : b ≤ U x - permAvg 2 2 (uVdm 2) x := by
          have := hb_E x
          rwa [energyIntegrand_of_not_mem_diagonal U hx, EReal.coe_le_coe_iff] at this
        rw [Real.eNorm_of_nonneg (sub_nonneg.mpr hbr), energyIntegrand_of_not_mem_diagonal U hx,
          ← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
      rw [HasFiniteIntegral, lintegral_congr_ae hcongr]; exact hs_lt
    exact (hWb_int.add (integrable_const b)).congr (Eventually.of_forall fun x ↦ by dsimp; ring)
  have hperm_int : Integrable (permAvg 2 2 (uVdm 2)) m2 :=
    (hU_int.sub hW_int).congr (Eventually.of_forall fun x ↦ by dsimp; ring)
  have hlogabs : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (m.prod m) :=
    integrable_log_abs_of_permAvg_two hdiag_pi hperm_int
  have hE_eq : multiTraceEnergy 2 2 U ν =
      (((∫ z : ℝ, V z ∂m) + (∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(m.prod m)) : ℝ) : EReal) := by
    rw [multiTraceEnergy_eq_integral ν (Or.inr hdiag_pi) hU_int
      (integrable_permAvg_uVdm_of_log_abs 2 le_rfl m hdiag_pair hlogabs),
      (integral_symmPair_eq V hV_cont M hM hV_ge m hU_int).2,
      integral_permAvg_uVdm 2 le_rfl m hdiag_pair hlogabs, integral_neg]
    congr 1; ring
  exact ⟨hdiag_pair, hlog1, habs_int, hV_int, hlogabs, hE_eq⟩

/-- The unique equilibrium probability measure of `cantorMultiTraceAssumptions` is
`cantorProbMeasure`. -/
theorem equilibriumMeasure_cantorMultiTraceAssumptions :
    equilibriumMeasure cantorMultiTraceAssumptions = cantorProbMeasure := by
  let μ₀ : ProbabilityMeasure ℝ := cantorProbMeasure
  let m₀ : Measure ℝ := (μ₀ : Measure ℝ)
  have hU_def : cantorMultiTraceU =
      fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (cantorSinglePot (x 0) + cantorSinglePot (x 1)) := by
    rfl
  have hV_ge : ∀ z : ℝ, -2 * cantorPotBound ≤ cantorSinglePot z := fun z ↦ by
    dsimp [cantorSinglePot]
    linarith [Metric.infDist_nonneg (x := z) (s := cantorSet), cantorPotBound_spec.2 z]
  have hV_lo : ∀ z : ℝ, |z| - 1 - 2 * cantorPotBound ≤ cantorSinglePot z := fun z ↦ by
    dsimp [cantorSinglePot]; linarith [abs_sub_one_le_infDist z, cantorPotBound_spec.2 z]
  have hV_hi : ∀ z : ℝ, cantorSinglePot z ≤ |z| + 2 * |z| + 2 * cantorPotBound := fun z ↦ by
    have hlog : Real.log (|z| + 1) ≤ |z| := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < |z| + 1)]
    dsimp [cantorSinglePot]
    linarith [infDist_le_abs z, neg_log_add_one_le_cantorPotential z, cantorPotBound_spec.1]
  have hdiag_pair₀ : (m₀.prod m₀) {p : ℝ × ℝ | p.1 = p.2} = 0 :=
    prod_diag_eq_zero_of_singleton_zero cantorProbMeasure_singleton
  have hdiag_pi₀ : Measure.pi (fun _ : Fin 2 ↦ m₀) (diagonalPairSet 2) = 0 :=
    (pi_diagonalPairSet_eq_zero_iff le_rfl m₀).mpr hdiag_pair₀
  have hlog1₀ : Integrable (fun z : ℝ ↦ Real.log (1 + z ^ 2)) m₀ := by
    refine Integrable.of_bound
      (Continuous.log (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable (Real.log 2) ?_
    filter_upwards [ae_iff.mpr cantorProbMeasure_compl_cantorSet] with z hz
    have hz_Icc := cantorSet_subset_Icc (by simpa using hz : z ∈ cantorSet)
    have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz_Icc.1, hz_Icc.2]
    rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg z]))]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlogabs₀ : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (m₀.prod m₀) :=
    integrable_log_abs_sub_cantorProbMeasure
  have hV₀_int : Integrable cantorSinglePot m₀ := by
    obtain ⟨C, hC⟩ :=
      isCompact_cantorSet.exists_bound_of_continuousOn continuous_cantorSinglePot.continuousOn
    refine Integrable.of_bound continuous_cantorSinglePot.aestronglyMeasurable C ?_
    filter_upwards [ae_iff.mpr cantorProbMeasure_compl_cantorSet] with z hz
    exact hC z (by simpa using hz)
  have hU₀_int : Integrable cantorMultiTraceU (Measure.pi fun _ : Fin 2 ↦ m₀) := by
    have h0 := (measurePreserving_eval (fun _ : Fin 2 ↦ m₀) 0).integrable_comp_of_integrable hV₀_int
    have h1 := (measurePreserving_eval (fun _ : Fin 2 ↦ m₀) 1).integrable_comp_of_integrable hV₀_int
    exact ((h0.add h1).const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun x ↦ rfl)
  have hE₀_lt_top : multiTraceEnergy 2 2 cantorMultiTraceU μ₀ < ⊤ := by
    rw [multiTraceEnergy_eq_integral μ₀ (Or.inr hdiag_pi₀) hU₀_int
      (integrable_permAvg_uVdm_of_log_abs 2 le_rfl m₀ hdiag_pair₀ hlogabs₀)]
    exact EReal.coe_lt_top _
  obtain ⟨_, _, _, _, _, hE₀_eq⟩ := finiteEnergy_symmPair_props cantorSinglePot
    continuous_cantorSinglePot cantorPotBound cantorPotBound_spec.1 hV_ge hV_lo hV_hi
    cantorMultiTraceAssumptions hE₀_lt_top
  have hV₀_val : ∫ z : ℝ, cantorSinglePot z ∂m₀ =
      -2 * ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(m₀.prod m₀) := by
    have hinf0 : ∫ z : ℝ, Metric.infDist z cantorSet ∂m₀ = 0 :=
      integral_eq_zero_of_ae ((ae_iff.mpr cantorProbMeasure_compl_cantorSet).mono
        fun z hz ↦ Metric.infDist_zero_of_mem (by simpa using hz))
    have hpot0 :
        ∫ z : ℝ, cantorPotential z ∂m₀ = ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(m₀.prod m₀) := by
      rw [integral_prod (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) hlogabs₀.neg]; rfl
    have hinf_int0 : Integrable (fun z : ℝ ↦ Metric.infDist z cantorSet) m₀ :=
      Integrable.of_bound (Metric.continuous_infDist_pt cantorSet).aestronglyMeasurable 0
        ((ae_iff.mpr cantorProbMeasure_compl_cantorSet).mono fun z hz ↦ by
          rw [Real.norm_of_nonneg Metric.infDist_nonneg,
            Metric.infDist_zero_of_mem (by simpa using hz)])
    have hpot_int0 : Integrable cantorPotential m₀ := by
      obtain ⟨C, hC⟩ :=
        isCompact_cantorSet.exists_bound_of_continuousOn continuous_cantorPotential.continuousOn
      exact Integrable.of_bound continuous_cantorPotential.aestronglyMeasurable C
        ((ae_iff.mpr cantorProbMeasure_compl_cantorSet).mono fun z hz ↦ hC z (by simpa using hz))
    change ∫ z : ℝ, (Metric.infDist z cantorSet - 2 * cantorPotential z) ∂m₀ = _
    rw [integral_sub hinf_int0 (hpot_int0.const_mul 2), integral_const_mul, hinf0, hpot0]; ring
  rw [hV₀_val] at hE₀_eq
  have hmin : ∀ ν : ProbabilityMeasure ℝ,
      multiTraceEnergy 2 2 cantorMultiTraceU μ₀ ≤ multiTraceEnergy 2 2 cantorMultiTraceU ν := by
    intro ν
    by_cases htop : multiTraceEnergy 2 2 cantorMultiTraceU ν = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨hdiag_pair, hlog1, habs_int, _, hlogabs, hE_eq⟩ :=
        finiteEnergy_symmPair_props cantorSinglePot continuous_cantorSinglePot cantorPotBound
          cantorPotBound_spec.1 hV_ge hV_lo hV_hi cantorMultiTraceAssumptions
          (lt_top_iff_ne_top.mpr htop)
      let m : Measure ℝ := (ν : Measure ℝ)
      have hmut_int : Integrable (fun p : ℝ × ℝ ↦ Real.log |p.1 - p.2|) (m₀.prod m) :=
        MeasureTheory.integrable_log_abs_sub_prod
          hlog1₀ hlog1 hdiag_pair₀ hdiag_pair hlogabs₀ hlogabs
      have hinf_int : Integrable (fun z : ℝ ↦ Metric.infDist z cantorSet) m :=
        habs_int.mono' (Metric.continuous_infDist_pt cantorSet).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg Metric.infDist_nonneg]; exact infDist_le_abs z)
      have hpot_int : Integrable cantorPotential m := by
        refine (habs_int.add (integrable_const cantorPotBound)).mono'
          continuous_cantorPotential.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
        have hlog_le : Real.log (|z| + 1) ≤ |z| := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < |z| + 1)]
        dsimp only [Pi.add_apply]
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [neg_log_add_one_le_cantorPotential z, cantorPotBound_spec.1],
          by linarith [cantorPotBound_spec.2 z, abs_nonneg z]⟩
      have hpot_m_eq : ∫ z : ℝ, cantorPotential z ∂m =
          ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(m₀.prod m) := by
        rw [integral_prod_symm (fun p : ℝ × ℝ ↦ -Real.log |p.1 - p.2|) hmut_int.neg]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only [cantorPotential]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [abs_sub_comm])
      have hV_m_eq : ∫ z : ℝ, cantorSinglePot z ∂m =
          (∫ z : ℝ, Metric.infDist z cantorSet ∂m) -
            2 * ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(m₀.prod m) := by
        change ∫ z : ℝ, (Metric.infDist z cantorSet - 2 * cantorPotential z) ∂m = _
        rw [integral_sub hinf_int (hpot_int.const_mul 2), integral_const_mul, hpot_m_eq]
      set D := ∫ z : ℝ, Metric.infDist z cantorSet ∂m
      set I₀ := ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(m₀.prod m₀)
      set I₁ := ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(m.prod m)
      set I₂ := ∫ p : ℝ × ℝ, -Real.log |p.1 - p.2| ∂(m₀.prod m)
      have hinf_nn : 0 ≤ D := integral_nonneg fun _ ↦ Metric.infDist_nonneg
      have hdiff_nn : 0 ≤ I₀ + I₁ - 2 * I₂ :=
        MeasureTheory.integral_neg_log_abs_diff_nonneg
          hlog1₀ hlog1 hdiag_pair₀ hdiag_pair hlogabs₀ hlogabs
      rw [hU_def, hE₀_eq, hE_eq, hV_m_eq, EReal.coe_le_coe_iff]
      linarith
  obtain ⟨_, _, huniq⟩ := (equilibrium_measure_exists_unique cantorMultiTraceAssumptions).1
  exact (huniq (equilibriumMeasure cantorMultiTraceAssumptions)
    (equilibriumMeasure_spec cantorMultiTraceAssumptions)).trans (huniq μ₀ hmin).symm

end EquilibriumIdentification

/-! ## 5. Counterexample to Literal `thm:convergence_of_tracial_observables` -/

section DiscontinuousConstituentErratum

private lemma volume_exists_mem_cantorSet_eq_zero (N : ℕ) :
    volume {x : Fin N → ℝ | ∃ j : Fin N, x j ∈ cantorSet} = 0 := by
  have heq : {x : Fin N → ℝ | ∃ j : Fin N, x j ∈ cantorSet} =
      ⋃ j : Fin N, (fun x : Fin N → ℝ ↦ x j) ⁻¹' cantorSet := by ext x; simp
  rw [heq]; refine measure_iUnion_null fun j ↦ ?_
  rcases N with _ | N'
  · exact Fin.elim0 j
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N' + 1) ↦ ℝ) j
    have hmp :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (N' + 1) ↦ (volume : Measure ℝ)) j
    have hpre : ((fun x : Fin (N' + 1) → ℝ ↦ x j) ⁻¹' cantorSet) =
        e ⁻¹' (cantorSet ×ˢ (Set.univ : Set (Fin N' → ℝ))) := by ext x; simp [e]
    rw [volume_pi, hpre,
      hmp.measure_preimage (measurableSet_cantorSet.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, volume_cantorSet, zero_mul]

/-- Case-1 counterexample to literal `thm:convergence_of_tracial_observables`
(`main.tex`, lines 503–519): without continuity `hconst_cont`,
taking `f v = v 0`, `g _ = 1`, and `f₁ y = 1_{cantorSet}(y 0)` under `cantorMultiTraceU` yields
`⟨F_N⟩_{p_N} = 0` for all `N ≥ 1` (hence limit `0`), whereas `f (∫ f₁ dμ_E) = 1 ≠ 0`. -/
theorem erratum_tracialObservable_discontinuous_constituent :
    ∃ (U : (Fin 2 → ℝ) → ℝ) (h : MultiTraceInteractionAssumptions 2 2 U)
      (f : (Fin 1 → ℝ) → ℝ) (constituents : ∀ _ : Fin 1, (Fin 1 → ℝ) → ℝ)
      (g : (Fin 1 → ℝ) → ℝ),
      Measurable g ∧ (∀ y, 0 ≤ g y) ∧
      (∀ (r : ℕ) (τ : Fin 1 → Fin r),
        Integrable (fun z : Fin r → ℝ ↦ g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j)))
          volume) ∧
      (∀ i, Measurable (constituents i)) ∧
      (∀ i, ∃ M, ∀ y, |constituents i y| ≤ M) ∧
      (∀ (N : ℕ) (x : Fin N → ℝ),
        |tracialObservable f (fun _ ↦ 1) constituents N x| ≤ symmAvg 1 N g x) ∧
      (∀ ν : ProbabilityMeasure ℝ,
        ContinuousAt f
          (fun i ↦ ∫ y, constituents i y ∂(Measure.pi fun _ ↦ (ν : Measure ℝ)))) ∧
      (∀ N ≥ 1,
        (∫ x, tracialObservable f (fun _ ↦ 1) constituents N x
          ∂(eigenvalueMeasure 2 2 U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))) = 0) ∧
      Tendsto (fun N : ℕ ↦
        ∫ x, tracialObservable f (fun _ ↦ 1) constituents N x
          ∂(eigenvalueMeasure 2 2 U N (eigenvaluePartition_ne_zero h N)
            (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
        atTop (𝓝 0) ∧
      f (fun i ↦ ∫ y, constituents i y
        ∂(Measure.pi fun _ ↦ (equilibriumMeasure h : Measure ℝ))) = 1 ∧
      (0 : ℝ) ≠ 1 := by
  classical
  let U := cantorMultiTraceU
  let h := cantorMultiTraceAssumptions
  let f : (Fin 1 → ℝ) → ℝ := fun v ↦ v 0
  let constituents : ∀ _ : Fin 1, (Fin 1 → ℝ) → ℝ :=
    fun _ y ↦ if y 0 ∈ cantorSet then (1 : ℝ) else 0
  let g : (Fin 1 → ℝ) → ℝ := fun _ ↦ (1 : ℝ)
  have hg_int : ∀ (r : ℕ) (τ : Fin 1 → Fin r),
      Integrable (fun z : Fin r → ℝ ↦ g (z ∘ τ) * Real.exp (-∑ j : Fin r, h.u (z j)))
        volume := fun r τ ↦ by
    refine (integrable_prod_pi r fun _ ↦ integrable_exp_neg_u h).congr
      (Eventually.of_forall fun z ↦ ?_)
    dsimp only [g]; rw [one_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hconst_meas : ∀ i : Fin 1, Measurable (constituents i) := fun _ ↦
    Measurable.ite (measurableSet_cantorSet.preimage (measurable_pi_apply 0))
      measurable_const measurable_const
  have hconst_bdd : ∀ i : Fin 1, ∃ M, ∀ y, |constituents i y| ≤ M := fun _ ↦
    ⟨1, fun y ↦ by dsimp [constituents]; split_ifs <;> norm_num⟩
  have hF_le : ∀ (N : ℕ) (x : Fin N → ℝ),
      |tracialObservable f (fun _ ↦ 1) constituents N x| ≤ symmAvg 1 N g x := fun N x ↦ by
    rw [tracialObservable_apply]; dsimp only [f]
    refine (abs_symmAvg_le 1 N (constituents 0) x).trans (symmAvg_le_symmAvg (fun y ↦ ?_) x)
    dsimp [constituents, g]; split_ifs <;> norm_num
  have hexp_zero : ∀ N ≥ 1,
      (∫ x, tracialObservable f (fun _ ↦ 1) constituents N x
        ∂(eigenvalueMeasure 2 2 U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))) = 0 := fun N _ ↦ by
    let pN : Measure (Fin N → ℝ) :=
      (eigenvalueMeasure 2 2 U N (eigenvaluePartition_ne_zero h N)
        (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ))
    let S : Set (Fin N → ℝ) := {x : Fin N → ℝ | ∃ j : Fin N, x j ∈ cantorSet}
    have hpN_S : pN S = 0 := by
      dsimp only [pN]
      rw [eigenvalueMeasure_toMeasure, smul_apply, smul_eq_mul, withDensity_apply' _ S,
        setLIntegral_measure_zero S _ (volume_exists_mem_cantorSet_eq_zero N), mul_zero]
    have hae_S : ∀ᵐ x ∂pN, x ∉ S := by
      refine ae_iff.mpr ?_
      rw [show {x : Fin N → ℝ | ¬x ∉ S} = S from Set.ext fun _ ↦ not_not]
      exact hpN_S
    have hae : ∀ᵐ x ∂pN, tracialObservable f (fun _ ↦ 1) constituents N x = 0 := by
      filter_upwards [hae_S] with x hx
      have hnot : ∀ j : Fin N, x j ∉ cantorSet := fun j hj ↦ hx ⟨j, hj⟩
      rw [tracialObservable_apply]; dsimp only [f]; rw [symmAvg_apply]
      have hsum0 : ∑ ι : Fin 1 → Fin N, constituents 0 (x ∘ ι) = 0 :=
        Finset.sum_eq_zero fun ι _ ↦ by simp [constituents, hnot (ι 0)]
      rw [hsum0, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  have htend : Tendsto (fun N : ℕ ↦
      ∫ x, tracialObservable f (fun _ ↦ 1) constituents N x
        ∂(eigenvalueMeasure 2 2 U N (eigenvaluePartition_ne_zero h N)
          (eigenvaluePartition_ne_top h N) : Measure (Fin N → ℝ)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ (hexp_zero N hN).symm)
  have heq_one : f (fun i ↦ ∫ y, constituents i y
      ∂(Measure.pi fun _ ↦ (equilibriumMeasure h : Measure ℝ))) = 1 := by
    dsimp only [f]
    rw [equilibriumMeasure_cantorMultiTraceAssumptions]
    let m₀ : Measure ℝ := (cantorProbMeasure : Measure ℝ)
    have hmp := measurePreserving_eval (fun _ : Fin 1 ↦ m₀) 0
    have hfun : (fun y : Fin 1 → ℝ ↦ constituents 0 y) =
        fun y : Fin 1 → ℝ ↦ cantorSet.indicator (fun _ ↦ (1 : ℝ)) (y 0) := by
      ext y; simp [constituents, Set.indicator_apply]
    have hind_meas : AEStronglyMeasurable (cantorSet.indicator (fun _ ↦ (1 : ℝ))) m₀ :=
      (measurable_const.indicator measurableSet_cantorSet).aestronglyMeasurable
    rw [hfun, ← integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hind_meas),
      hmp.map_eq, integral_indicator measurableSet_cantorSet, setIntegral_const,
      smul_eq_mul, mul_one]
    dsimp only [m₀]; rw [Measure.real, cantorProbMeasure_toMeasure_cantorSet, ENNReal.toReal_one]
  exact ⟨U, h, f, constituents, g, measurable_const, fun _ ↦ zero_le_one, hg_int, hconst_meas,
    hconst_bdd, hF_le, fun _ ↦ (continuous_apply 0).continuousAt, hexp_zero, htend, heq_one,
    zero_ne_one⟩

end DiscontinuousConstituentErratum

end Papers.arxiv_2405_05056

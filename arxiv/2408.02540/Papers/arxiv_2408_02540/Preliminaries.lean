module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Root, Mark Kon, "Classifying the
   Concentration of the Boolean Cube for Dependent Distributions", arXiv:2408.02540,
   https://arxiv.org/abs/2408.02540. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.ConditionalProbability
import TauCeti.Analysis.SpecialFunctions.Exp.Chord

/-!
# Preliminaries on the Boolean Cube and Hoeffding's Lemma

This module formalizes the foundational notation, prefix marginals, one-dimensional coordinate
marginals, conditional bit probabilities, conditional independence deviations, and Hoeffding's
lemma for probability distributions on the Boolean cube `{0, 1}^n` (modeled as `Fin n → Bool`)
from Section 2.1 of Jonathan Root and Mark Kon, *Classifying the Concentration of the Boolean Cube
for Dependent Distributions* (`arXiv:2408.02540`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02540.prefixProj`: coordinate restriction from `Fin n → Bool` to
  `Fin k → Bool` for `k ≤ n`, with `_def`, `@[simp]` application, `prefixProj_prefixProj`, and
  `Fin.snoc` simplification, reflexivity, composition, and measurability.
* `Papers.arxiv_2408_02540.prefixMeasure`: pushforward prefix marginal measure on `Fin k → Bool`,
  with probability-measure instance, reflexivity, transitivity, two-branch `Fin.snoc` mass
  conservation (`prefixMeasure_snoc_sum`), and finite-sum integral formulas
  (`integral_boolCube_eq_sum`, `integral_boolCube_succ_eq_sum_snoc`).
* `Papers.arxiv_2408_02540.coordMeasure`: one-dimensional coordinate marginal on `Bool`, with
  probability-measure instance, complement identity (`coordMeasure_real_not`), prefix-sum
  representation (`coordMeasure_real_eq_sum_snoc`), and expected Hamming distance identity
  (`integral_hammingDist_eq_sum_coordMeasure`).
* `Papers.arxiv_2408_02540.condProbBit`: conditional probability of the `(k + 1)`-st bit given
  a length-`k` prefix, defaulting to the coordinate marginal on zero-measure prefixes, together with
  bounds in `[0, 1]`, complement and sum-to-one identities, multiplication rule
  (`prefixMeasure_snoc_real_eq`), expectation identity (`integral_condProbBit_eq`), and bridge to
  `ProbabilityTheory.cond` (`condProbBit_eq_cond_real`).
* `Papers.arxiv_2408_02540.condDev`: conditional deviation from independence
  `condProbBit hk μ x' b - (coordMeasure μ ⟨k, hk⟩).real {b}`, with sign-flip under bit negation,
  zero expectation under the prefix measure, and vanishing on zero-measure and length-zero
  prefixes.
* `Papers.arxiv_2408_02540.cosh_le_exp_sq_div_two`,
  `Papers.arxiv_2408_02540.hoeffding_lemma_of_abs_le`,
  `Papers.arxiv_2408_02540.hoeffding_lemma`, and
  `Papers.arxiv_2408_02540.integral_centeredExp_single_coord_le`: Hoeffding's lemma with the
  intermediate hyperbolic-cosine bound and its single-coordinate Boolean specialization.

## Source correspondence

* Section 2.1, prefix and coordinate marginals: `prefixProj`, `prefixMeasure`, `coordMeasure`,
  `prefixMeasure_snoc_sum`, `condProbBit`, `integral_condProbBit_eq`, `condProbBit_eq_cond_real`.
* Section 2.1, expected Hamming distance identity: `integral_hammingDist_eq_sum_coordMeasure`.
* Section 2.1, Hoeffding's lemma: `hoeffding_lemma` and `integral_centeredExp_single_coord_le`.
* Section 1 and Section 2.2.1, conditional deviation from independence: `condDev`, `condDev_not`,
  `integral_condDev_eq_zero`, `condDev_zero_prefix`.

## Formalization Notes

None in Section 2.1.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2408_02540

/-! ### Prefix projections on the Boolean cube -/

/-- Projection of an `n`-bit Boolean vector onto its first `k` coordinates for `k ≤ n`. -/
@[expose]
def prefixProj (k n : ℕ) (hk : k ≤ n) (x : Fin n → Bool) : Fin k → Bool :=
  fun i ↦ x (Fin.castLE hk i)

/-- Definitional unfolding of `prefixProj`. -/
theorem prefixProj_def (k n : ℕ) (hk : k ≤ n) (x : Fin n → Bool) :
    prefixProj k n hk x = fun i ↦ x (Fin.castLE hk i) :=
  rfl

/-- Coordinate evaluation of a prefix projection. -/
@[simp]
theorem prefixProj_apply (k n : ℕ) (hk : k ≤ n) (x : Fin n → Bool) (i : Fin k) :
    prefixProj k n hk x i = x (Fin.castLE hk i) :=
  rfl

/-- Projecting all `n` coordinates of an `n`-bit vector is the identity. -/
@[simp]
theorem prefixProj_le_refl {n : ℕ} (hn : n ≤ n) (x : Fin n → Bool) :
    prefixProj n n hn x = x := by
  ext i
  rfl

/-- Composition of prefix projections is a prefix projection. -/
theorem prefixProj_comp {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    prefixProj m k hmk ∘ prefixProj k n hkn = prefixProj m n (hmk.trans hkn) :=
  rfl

/-- Pointwise composition of prefix projections. -/
@[simp]
theorem prefixProj_prefixProj {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (x : Fin n → Bool) :
    prefixProj m k hmk (prefixProj k n hkn x) = prefixProj m n (hmk.trans hkn) x :=
  rfl

private lemma castLE_succ_eq_castSucc {k : ℕ} (hk : k ≤ k + 1) (j : Fin k) :
    Fin.castLE hk j = j.castSucc :=
  rfl

private lemma castLE_last_eq {k n : ℕ} (hk : k + 1 ≤ n) :
    Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ :=
  rfl

private lemma castLE_castSucc_eq {k n : ℕ} (hk : k + 1 ≤ n) (j : Fin k) :
    Fin.castLE hk j.castSucc = Fin.castLE (Nat.le_of_succ_le hk) j :=
  rfl

private lemma snoc_castSucc_bool {k : ℕ} (x' : Fin k → Bool) (b : Bool) (i : Fin k) :
    (Fin.snoc x' b : Fin (k + 1) → Bool) i.castSucc = x' i := by
  simp

private lemma snoc_last_bool {k : ℕ} (x' : Fin k → Bool) (b : Bool) :
    (Fin.snoc x' b : Fin (k + 1) → Bool) (Fin.last k) = b := by
  simp

/-- Projecting `Fin.snoc x' b` onto its first `k` coordinates recovers `x'`. -/
@[simp]
theorem prefixProj_snoc {k : ℕ} (hk : k ≤ k + 1) (x' : Fin k → Bool) (b : Bool) :
    prefixProj k (k + 1) hk (Fin.snoc x' b) = x' := by
  ext i
  rw [prefixProj_apply, castLE_succ_eq_castSucc, snoc_castSucc_bool]

/-- Prefix projection on the Boolean cube is measurable. -/
@[fun_prop]
theorem measurable_prefixProj (k n : ℕ) (hk : k ≤ n) :
    Measurable (prefixProj k n hk) := by
  rw [measurable_pi_iff]
  intro i
  simpa [prefixProj_apply] using measurable_pi_apply (Fin.castLE hk i)

private def snocEquiv (k : ℕ) : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) where
  toFun p := Fin.snoc p.1 p.2
  invFun x := (prefixProj k (k + 1) (Nat.le_succ k) x, x (Fin.last k))
  left_inv p := by
    ext i
    · exact snoc_castSucc_bool p.1 p.2 i
    · exact snoc_last_bool p.1 p.2
  right_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact snoc_last_bool _ _
    · exact snoc_castSucc_bool _ _ j

/-! ### Prefix marginal measures and Boolean-cube sums -/

/-- The `k`-dimensional prefix marginal of a measure `μ` on `Fin n → Bool`. -/
@[expose]
def prefixMeasure {n k : ℕ} (hk : k ≤ n) (μ : Measure (Fin n → Bool)) :
    Measure (Fin k → Bool) :=
  μ.map (prefixProj k n hk)

/-- Definitional unfolding of `prefixMeasure`. -/
theorem prefixMeasure_def {n k : ℕ} (hk : k ≤ n) (μ : Measure (Fin n → Bool)) :
    prefixMeasure hk μ = μ.map (prefixProj k n hk) :=
  rfl

/-- A prefix marginal of a probability measure is a probability measure. -/
instance instIsProbabilityMeasurePrefixMeasure {n k : ℕ} (hk : k ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (prefixMeasure hk μ) := by
  rw [prefixMeasure_def]
  infer_instance

/-- The full-length prefix marginal recovers the original measure. -/
@[simp]
theorem prefixMeasure_le_refl {n : ℕ} (hn : n ≤ n) (μ : Measure (Fin n → Bool)) :
    prefixMeasure hn μ = μ := by
  rw [prefixMeasure_def]
  have h : prefixProj n n hn = id := funext (prefixProj_le_refl hn)
  rw [h, Measure.map_id]

/-- Prefix marginals are compatible under nested restrictions. -/
@[simp]
theorem prefixMeasure_prefixMeasure {n k m : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (μ : Measure (Fin n → Bool)) :
    prefixMeasure hmk (prefixMeasure hkn μ) = prefixMeasure (hmk.trans hkn) μ := by
  rw [prefixMeasure_def, prefixMeasure_def, prefixMeasure_def,
    Measure.map_map (measurable_prefixProj m k hmk) (measurable_prefixProj k n hkn),
    prefixProj_comp]

/-- Summing the `(k + 1)`-prefix masses over the two extensions of `x'` gives the `k`-prefix
mass at `x'`. -/
theorem prefixMeasure_snoc_sum {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ] (x' : Fin k → Bool) :
    (prefixMeasure hk μ).real {Fin.snoc x' false} +
      (prefixMeasure hk μ).real {Fin.snoc x' true} =
      (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} := by
  have hfin : IsFiniteMeasure (prefixMeasure hk μ) := by
    rw [prefixMeasure_def]
    infer_instance
  have hpre : (prefixProj k (k + 1) (Nat.le_succ k)) ⁻¹' {x'} =
      {Fin.snoc x' false} ∪ {Fin.snoc x' true} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    constructor
    · intro hy
      have hsnoc : y = Fin.snoc (prefixProj k (k + 1) (Nat.le_succ k) y) (y (Fin.last k)) :=
        (snocEquiv k).right_inv y |>.symm
      rw [hy] at hsnoc
      cases hb : y (Fin.last k)
      · exact Or.inl (by simpa [hb] using hsnoc)
      · exact Or.inr (by simpa [hb] using hsnoc)
    · rintro (rfl | rfl) <;> simp
  have hdisj : Disjoint ({Fin.snoc x' false} : Set (Fin (k + 1) → Bool)) {Fin.snoc x' true} := by
    rw [Set.disjoint_singleton]
    intro heq
    have hlast := congr_fun heq (Fin.last k)
    rw [snoc_last_bool, snoc_last_bool] at hlast
    exact Bool.false_ne_true hlast
  have hmap : (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} =
      (prefixMeasure hk μ).real ((prefixProj k (k + 1) (Nat.le_succ k)) ⁻¹' {x'}) := by
    rw [← prefixMeasure_prefixMeasure (Nat.le_succ k) hk μ, prefixMeasure_def, Measure.real_def,
      Measure.map_apply (measurable_prefixProj k (k + 1) (Nat.le_succ k))
        (measurableSet_singleton x'),
      ← Measure.real_def]
  rw [hmap, hpre, measureReal_union hdisj (measurableSet_singleton _)]

/-- Expectation on the Boolean cube `Fin n → Bool` expressed as a finite sum. -/
theorem integral_boolCube_eq_sum {n : ℕ} (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ]
    (f : (Fin n → Bool) → ℝ) :
    ∫ x, f x ∂μ = ∑ x : Fin n → Bool, μ.real {x} * f x := by
  rw [integral_fintype Integrable.of_finite]
  simp [smul_eq_mul]

/-- Expectation on `Fin (k + 1) → Bool` decomposed by splitting off the last coordinate. -/
theorem integral_boolCube_succ_eq_sum_snoc {k : ℕ}
    (μ : Measure (Fin (k + 1) → Bool)) [IsFiniteMeasure μ]
    (f : (Fin (k + 1) → Bool) → ℝ) :
    ∫ x, f x ∂μ =
      ∑ x' : Fin k → Bool, ∑ b : Bool, μ.real {Fin.snoc x' b} * f (Fin.snoc x' b) := by
  rw [integral_boolCube_eq_sum, ← Fintype.sum_equiv (snocEquiv k)
    (fun p ↦ μ.real {Fin.snoc p.1 p.2} * f (Fin.snoc p.1 p.2))
    (fun x ↦ μ.real {x} * f x) (fun _ ↦ rfl)]
  exact Fintype.sum_prod_type _

/-! ### Coordinate marginals and expected Hamming distance -/

/-- The one-dimensional marginal distribution of `μ` at coordinate `i`. -/
@[expose]
def coordMeasure {n : ℕ} (μ : Measure (Fin n → Bool)) (i : Fin n) : Measure Bool :=
  μ.map (fun x ↦ x i)

/-- Definitional unfolding of `coordMeasure`. -/
theorem coordMeasure_def {n : ℕ} (μ : Measure (Fin n → Bool)) (i : Fin n) :
    coordMeasure μ i = μ.map (fun x ↦ x i) :=
  rfl

/-- A one-dimensional coordinate marginal of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureCoordMeasure {n : ℕ} (μ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] (i : Fin n) :
    IsProbabilityMeasure (coordMeasure μ i) := by
  rw [coordMeasure_def]
  infer_instance

private lemma bool_measureReal_not (ν : Measure Bool) [IsProbabilityMeasure ν] (b : Bool) :
    ν.real {(!b)} = 1 - ν.real {b} := by
  have hcompl : ({!b} : Set Bool) = ({b} : Set Bool)ᶜ := by
    ext c
    cases b <;> cases c <;> simp
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton b)]

/-- Complement probability for a single coordinate marginal. -/
theorem coordMeasure_real_not {n : ℕ} (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (i : Fin n) (b : Bool) :
    (coordMeasure μ i).real {(!b)} = 1 - (coordMeasure μ i).real {b} :=
  bool_measureReal_not (coordMeasure μ i) b

/-- The coordinate marginal mass at index `k` is the sum of `(k + 1)`-prefix masses over all
`k`-prefixes. -/
theorem coordMeasure_real_eq_sum_snoc {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ] (b : Bool) :
    (coordMeasure μ ⟨k, hk⟩).real {b} =
      ∑ x' : Fin k → Bool, (prefixMeasure hk μ).real {Fin.snoc x' b} := by
  have hfin : IsFiniteMeasure (prefixMeasure hk μ) := by
    rw [prefixMeasure_def]
    infer_instance
  have hpre : (fun x : Fin n → Bool ↦ x ⟨k, hk⟩) ⁻¹' {b} =
      (prefixProj (k + 1) n hk) ⁻¹' {y : Fin (k + 1) → Bool | y (Fin.last k) = b} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, prefixProj_apply,
      castLE_last_eq]
  have hmeas : MeasurableSet {y : Fin (k + 1) → Bool | y (Fin.last k) = b} :=
    (measurableSet_singleton b).preimage (measurable_pi_apply (Fin.last k))
  have hind : ∫ y : Fin (k + 1) → Bool,
      (if y (Fin.last k) = b then (1 : ℝ) else 0) ∂(prefixMeasure hk μ) =
      (prefixMeasure hk μ).real {y : Fin (k + 1) → Bool | y (Fin.last k) = b} := by
    have hfun : (fun y : Fin (k + 1) → Bool ↦ if y (Fin.last k) = b then (1 : ℝ) else 0) =
        Set.indicator {y : Fin (k + 1) → Bool | y (Fin.last k) = b} (fun _ ↦ 1) := by
      ext y
      simp [Set.indicator]
    rw [hfun, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  have hcoord : (coordMeasure μ ⟨k, hk⟩).real {b} =
      (prefixMeasure hk μ).real {y : Fin (k + 1) → Bool | y (Fin.last k) = b} := by
    simp_rw [Measure.real_def]
    rw [coordMeasure_def,
      Measure.map_apply (f := fun x : Fin n → Bool ↦ x (⟨k, hk⟩ : Fin n))
        (measurable_pi_apply (⟨k, hk⟩ : Fin n)) (measurableSet_singleton b),
      hpre, ← Measure.map_apply (measurable_prefixProj (k + 1) n hk) hmeas,
      ← prefixMeasure_def]
  rw [hcoord, ← hind, integral_boolCube_succ_eq_sum_snoc]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  cases b <;> simp

/-- Expected Hamming distance from `x` to a fixed `y` equals the sum of coordinate disagreement
probabilities. -/
theorem integral_hammingDist_eq_sum_coordMeasure {n : ℕ}
    (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ] (y : Fin n → Bool) :
    ∫ x, (hammingDist x y : ℝ) ∂μ = ∑ i : Fin n, (coordMeasure μ i).real {(!y i)} := by
  have hham : (fun x : Fin n → Bool ↦ (hammingDist x y : ℝ)) =
      fun x ↦ ∑ i : Fin n, if x i = !y i then (1 : ℝ) else 0 := by
    ext x
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases x i <;> cases y i <;> simp
  rw [hham, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun x : Fin n → Bool ↦ if x i = !y i then (1 : ℝ) else 0) =
      Set.indicator ((fun x : Fin n → Bool ↦ x i) ⁻¹' {(!y i)}) (fun _ ↦ 1) := by
    ext x
    simp [Set.indicator]
  have hmeas : MeasurableSet ((fun x : Fin n → Bool ↦ x i) ⁻¹' {(!y i)}) :=
    (measurableSet_singleton (!y i)).preimage (measurable_pi_apply i)
  rw [hfun, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [Measure.real_def]
  rw [coordMeasure_def, Measure.map_apply (f := fun x : Fin n → Bool ↦ x i)
    (measurable_pi_apply i) (measurableSet_singleton (!y i))]

/-! ### Conditional bit probabilities and conditional deviations -/

/-- Conditional probability that coordinate `k` takes value `b` given the prefix `x'`, defaulting
to the marginal probability `(coordMeasure μ ⟨k, hk⟩).real {b}` when `x'` has zero mass. -/
@[expose]
def condProbBit {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (x' : Fin k → Bool) (b : Bool) : ℝ :=
  if (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} = 0 then
    (coordMeasure μ ⟨k, hk⟩).real {b}
  else
    (prefixMeasure hk μ).real {Fin.snoc x' b} /
      (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'}

/-- Definitional unfolding of `condProbBit`. -/
theorem condProbBit_def {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (x' : Fin k → Bool) (b : Bool) :
    condProbBit hk μ x' b =
      if (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} = 0 then
        (coordMeasure μ ⟨k, hk⟩).real {b}
      else
        (prefixMeasure hk μ).real {Fin.snoc x' b} /
          (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} :=
  rfl

/-- Conditional bit probabilities are nonnegative. -/
theorem condProbBit_nonneg {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (x' : Fin k → Bool) (b : Bool) :
    0 ≤ condProbBit hk μ x' b := by
  rw [condProbBit_def]
  split_ifs
  · exact measureReal_nonneg
  · exact div_nonneg measureReal_nonneg measureReal_nonneg

/-- Conditional bit probabilities are at most `1`. -/
theorem condProbBit_le_one {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] (x' : Fin k → Bool) (b : Bool) :
    condProbBit hk μ x' b ≤ 1 := by
  rw [condProbBit_def]
  split_ifs with h0
  · exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · have hpos : 0 < (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    rw [div_le_one hpos, ← prefixMeasure_snoc_sum hk μ x']
    cases b
    · exact le_add_of_nonneg_right measureReal_nonneg
    · exact le_add_of_nonneg_left measureReal_nonneg

/-- Negating the target bit complements `condProbBit`. -/
@[simp]
theorem condProbBit_not {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] (x' : Fin k → Bool) (b : Bool) :
    condProbBit hk μ x' (!b) = 1 - condProbBit hk μ x' b := by
  rw [condProbBit_def, condProbBit_def]
  split_ifs with h0
  · exact coordMeasure_real_not μ ⟨k, hk⟩ b
  · have hsum := prefixMeasure_snoc_sum hk μ x'
    have hsub : (prefixMeasure hk μ).real {Fin.snoc x' (!b)} =
        (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} -
          (prefixMeasure hk μ).real {Fin.snoc x' b} := by
      cases b <;> simp at hsum ⊢ <;> linarith
    rw [hsub, sub_div, div_self h0]

/-- Conditional bit probabilities sum to `1` over `false` and `true`. -/
@[simp]
theorem condProbBit_false_add_true {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] (x' : Fin k → Bool) :
    condProbBit hk μ x' false + condProbBit hk μ x' true = 1 := by
  have h : (true : Bool) = !false := rfl
  rw [h, condProbBit_not, add_sub_cancel]

/-- Chain rule factoring a `(k + 1)`-prefix mass into `condProbBit` and the `k`-prefix mass. -/
theorem prefixMeasure_snoc_real_eq {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ]
    (x' : Fin k → Bool) (b : Bool) :
    (prefixMeasure hk μ).real {Fin.snoc x' b} =
      condProbBit hk μ x' b * (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} := by
  rw [condProbBit_def]
  split_ifs with h0
  · have hsum := prefixMeasure_snoc_sum hk μ x'
    have hle : (prefixMeasure hk μ).real {Fin.snoc x' b} ≤
        (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} := by
      cases b <;> linarith [
        measureReal_nonneg (μ := prefixMeasure hk μ) (s := {Fin.snoc x' false}),
        measureReal_nonneg (μ := prefixMeasure hk μ) (s := {Fin.snoc x' true})]
    have hzero : (prefixMeasure hk μ).real {Fin.snoc x' b} = 0 :=
      le_antisymm (hle.trans_eq h0) measureReal_nonneg
    rw [hzero, h0, mul_zero]
  · rw [div_mul_cancel₀ _ h0]

/-- Integrating `condProbBit` against the `k`-prefix marginal recovers the `k`-th coordinate
marginal. -/
@[simp]
theorem integral_condProbBit_eq {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsFiniteMeasure μ] (b : Bool) :
    ∫ x', condProbBit hk μ x' b ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) =
      (coordMeasure μ ⟨k, hk⟩).real {b} := by
  have hfin : IsFiniteMeasure (prefixMeasure (Nat.le_of_succ_le hk) μ) := by
    rw [prefixMeasure_def]
    infer_instance
  rw [integral_boolCube_eq_sum]
  simp_rw [mul_comm ((prefixMeasure (Nat.le_of_succ_le hk) μ).real {_}),
    ← prefixMeasure_snoc_real_eq hk μ _ b]
  exact (coordMeasure_real_eq_sum_snoc hk μ b).symm

/-- On prefixes of nonzero mass, `condProbBit` agrees with `ProbabilityTheory.cond`. -/
theorem condProbBit_eq_cond_real {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (x' : Fin k → Bool) (b : Bool)
    (hx' : (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} ≠ 0) :
    condProbBit hk μ x' b =
      (ProbabilityTheory.cond μ
        {x : Fin n → Bool | prefixProj k n (Nat.le_of_succ_le hk) x = x'}).real
        {x : Fin n → Bool | x ⟨k, hk⟩ = b} := by
  let s : Set (Fin n → Bool) :=
    {x : Fin n → Bool | prefixProj k n (Nat.le_of_succ_le hk) x = x'}
  let t : Set (Fin n → Bool) := {x : Fin n → Bool | x ⟨k, hk⟩ = b}
  have hs : MeasurableSet s :=
    (measurableSet_singleton x').preimage (measurable_prefixProj k n (Nat.le_of_succ_le hk))
  have hms : μ s = prefixMeasure (Nat.le_of_succ_le hk) μ {x'} := by
    rw [prefixMeasure_def, Measure.map_apply (measurable_prefixProj k n _)
      (measurableSet_singleton x')]
    rfl
  have hst : s ∩ t = (prefixProj (k + 1) n hk) ⁻¹' {Fin.snoc x' b} := by
    ext x
    simp only [s, t, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx1, hx2⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [prefixProj_apply, castLE_last_eq, hx2, snoc_last_bool]
      · rw [prefixProj_apply, castLE_castSucc_eq, snoc_castSucc_bool, ← hx1, prefixProj_apply]
    · intro hx
      refine ⟨?_, ?_⟩
      · ext j
        have hj := congr_fun hx j.castSucc
        rw [prefixProj_apply] at hj
        exact hj.trans (snoc_castSucc_bool x' b j)
      · have hlast := congr_fun hx (Fin.last k)
        rw [prefixProj_apply, castLE_last_eq] at hlast
        exact hlast.trans (snoc_last_bool x' b)
  have hmst : μ (s ∩ t) = prefixMeasure hk μ {Fin.snoc x' b} := by
    rw [hst, prefixMeasure_def, Measure.map_apply (measurable_prefixProj (k + 1) n hk)
      (measurableSet_singleton (Fin.snoc x' b))]
  have hcond : μ[t | s] = (μ s)⁻¹ * μ (s ∩ t) := ProbabilityTheory.cond_apply hs μ t
  rw [condProbBit_def]
  simp only [hx', ↓reduceIte]
  change (prefixMeasure hk μ).real {Fin.snoc x' b} /
      (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} =
    (μ[|s]).real t
  rw [Measure.real_def]
  change (prefixMeasure hk μ).real {Fin.snoc x' b} /
      (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} =
    (μ[t | s]).toReal
  rw [hcond, ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, ← div_eq_mul_inv,
    hms, hmst, ← Measure.real_def, ← Measure.real_def]

/-- Deviation of the conditional bit probability given `x'` from the coordinate marginal. -/
@[expose]
def condDev {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (x' : Fin k → Bool) (b : Bool) : ℝ :=
  condProbBit hk μ x' b - (coordMeasure μ ⟨k, hk⟩).real {b}

/-- Definitional unfolding of `condDev`. -/
theorem condDev_def {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    (x' : Fin k → Bool) (b : Bool) :
    condDev hk μ x' b = condProbBit hk μ x' b - (coordMeasure μ ⟨k, hk⟩).real {b} :=
  rfl

/-- Additive decomposition of `condProbBit` into marginal plus conditional deviation. -/
theorem condProbBit_eq_add_condDev {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (x' : Fin k → Bool) (b : Bool) :
    condProbBit hk μ x' b = (coordMeasure μ ⟨k, hk⟩).real {b} + condDev hk μ x' b := by
  rw [condDev_def]
  ring

/-- Negating the bit negates the conditional deviation. -/
@[simp]
theorem condDev_not {n k : ℕ} (hk : k + 1 ≤ n) (μ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] (x' : Fin k → Bool) (b : Bool) :
    condDev hk μ x' (!b) = -condDev hk μ x' b := by
  rw [condDev_def, condDev_def, condProbBit_not, coordMeasure_real_not]
  ring

/-- The conditional deviation has mean zero under the `k`-prefix marginal. -/
@[simp]
theorem integral_condDev_eq_zero {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] (b : Bool) :
    ∫ x', condDev hk μ x' b ∂(prefixMeasure (Nat.le_of_succ_le hk) μ) = 0 := by
  simp_rw [condDev_def]
  rw [integral_sub Integrable.of_finite (integrable_const _),
    integral_condProbBit_eq, integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]

/-- The conditional deviation vanishes on prefixes of zero measure. -/
theorem condDev_eq_zero_of_prefixMeasure_eq_zero {n k : ℕ} (hk : k + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) (x' : Fin k → Bool) (b : Bool)
    (hx' : (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} = 0) :
    condDev hk μ x' b = 0 := by
  simp [condDev_def, condProbBit_def, hx']

/-- The conditional deviation vanishes identically for the empty prefix of length `0`. -/
@[simp]
theorem condDev_zero_prefix {n : ℕ} (hk : 0 + 1 ≤ n)
    (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (x' : Fin 0 → Bool) (b : Bool) :
    condDev hk μ x' b = 0 := by
  have huniv : ({x'} : Set (Fin 0 → Bool)) = Set.univ := by
    ext y
    simp [Subsingleton.elim y x']
  have hpref1 : (prefixMeasure (Nat.le_of_succ_le hk) μ).real {x'} = 1 := by
    rw [huniv, probReal_univ]
  have hsnoc : ({Fin.snoc x' b} : Set (Fin 1 → Bool)) =
      (fun y : Fin 1 → Bool ↦ y 0) ⁻¹' {b} := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · rintro rfl
      exact snoc_last_bool x' b
    · intro hy
      ext i
      rw [Fin.fin_one_eq_zero i, hy]
      exact (snoc_last_bool x' b).symm
  have hpref2 : (prefixMeasure hk μ).real {Fin.snoc x' b} =
      (coordMeasure μ ⟨0, hk⟩).real {b} := by
    simp_rw [Measure.real_def]
    rw [hsnoc, prefixMeasure_def, coordMeasure_def,
      Measure.map_apply (measurable_prefixProj 1 n hk)
        ((measurableSet_singleton b).preimage (measurable_pi_apply 0)),
      Measure.map_apply (f := fun x : Fin n → Bool ↦ x (⟨0, hk⟩ : Fin n))
        (measurable_pi_apply (⟨0, hk⟩ : Fin n)) (measurableSet_singleton b)]
    rfl
  simp [condDev_def, condProbBit_def, hpref1, hpref2]

/-! ### Hoeffding's lemma and single-coordinate exponential moment bound -/

/-- Hyperbolic cosine bound `(exp u + exp (-u)) / 2 ≤ exp (u ^ 2 / 2)`. -/
theorem cosh_le_exp_sq_div_two (u : ℝ) :
    (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
  rw [← Real.cosh_eq]
  exact Real.cosh_le_exp_half_sq u

/-- Hoeffding's lemma for a centered random variable bounded almost everywhere by `M`. -/
theorem hoeffding_lemma_of_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf_int : Integrable f P) {M : ℝ} (hM : ∀ᵐ ω ∂P, |f ω| ≤ M)
    (hf_zero : ∫ ω, f ω ∂P = 0) (t : ℝ) :
    ∫ ω, Real.exp (t * f ω) ∂P ≤ (Real.exp (t * M) + Real.exp (-t * M)) / 2 ∧
      (Real.exp (t * M) + Real.exp (-t * M)) / 2 ≤ Real.exp (t ^ 2 * M ^ 2 / 2) := by
  have h2 : (Real.exp (t * M) + Real.exp (-t * M)) / 2 ≤ Real.exp (t ^ 2 * M ^ 2 / 2) := by
    have h := cosh_le_exp_sq_div_two (t * M)
    rw [← neg_mul, mul_pow] at h
    exact h
  refine ⟨?_, h2⟩
  obtain ⟨ω₀, hω₀⟩ := hM.exists
  have hM_nonneg : 0 ≤ M := (abs_nonneg (f ω₀)).trans hω₀
  rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
  · have hf0 : ∀ᵐ ω ∂P, Real.exp (t * f ω) = 1 := by
      filter_upwards [hM] with ω hω
      have : f ω = 0 := abs_nonpos_iff.mp hω
      simp [this]
    rw [integral_congr_ae hf0, integral_const, probReal_univ, smul_eq_mul, mul_one]
    simp
  · have hnegM : -M < M := neg_lt_self hM_pos
    let c₀ : ℝ := (Real.exp (t * M) + Real.exp (-t * M)) / 2
    let c₁ : ℝ := (Real.exp (t * M) - Real.exp (-t * M)) / (M - -M)
    have hchord : ∀ᵐ ω ∂P, Real.exp (t * f ω) ≤ c₀ + c₁ * f ω := by
      filter_upwards [hM] with ω hω
      have hle := Real.exp_mul_le_add_mul hnegM (abs_le.mp hω) t
      have hc₀ : (M * Real.exp (t * -M) - -M * Real.exp (t * M)) / (M - -M) = c₀ := by
        simp only [c₀, mul_neg]
        field_simp
        ring
      have hc₁ : (Real.exp (t * M) - Real.exp (t * -M)) / (M - -M) = c₁ := by
        simp only [c₁, mul_neg, ← neg_mul]
      rwa [hc₀, hc₁] at hle
    have hexp_int : Integrable (fun ω ↦ Real.exp (t * f ω)) P := by
      refine Integrable.of_bound
        (Real.continuous_exp.comp_aestronglyMeasurable (hf_int.aestronglyMeasurable.const_mul t))
        (Real.exp (|t| * M)) ?_
      filter_upwards [hM] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      calc
        t * f ω ≤ |t * f ω| := le_abs_self _
        _ = |t| * |f ω| := abs_mul _ _
        _ ≤ |t| * M := mul_le_mul_of_nonneg_left hω (abs_nonneg t)
    have hlin_int : Integrable (fun ω ↦ c₀ + c₁ * f ω) P :=
      (integrable_const c₀).add (hf_int.const_mul c₁)
    calc
      ∫ ω, Real.exp (t * f ω) ∂P ≤ ∫ ω, (c₀ + c₁ * f ω) ∂P :=
        integral_mono_ae hexp_int hlin_int hchord
      _ = (∫ _ : Ω, c₀ ∂P) + c₁ * ∫ ω, f ω ∂P := by
        rw [integral_add (integrable_const c₀) (hf_int.const_mul c₁), integral_const_mul]
      _ = (Real.exp (t * M) + Real.exp (-t * M)) / 2 := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul, hf_zero, mul_zero, add_zero]

/-- Hoeffding's lemma for a centered `L^∞` random variable on a probability space. -/
theorem hoeffding_lemma {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ)
    (hf_int : Integrable f P) (hf_bdd : MemLp f ⊤ P)
    (hf_zero : ∫ ω, f ω ∂P = 0) (t : ℝ) :
    ∫ ω, Real.exp (t * f ω) ∂P ≤
        (Real.exp (t * (eLpNorm f ⊤ P).toReal) +
          Real.exp (-t * (eLpNorm f ⊤ P).toReal)) / 2 ∧
      (Real.exp (t * (eLpNorm f ⊤ P).toReal) +
        Real.exp (-t * (eLpNorm f ⊤ P).toReal)) / 2 ≤
        Real.exp (t ^ 2 * (eLpNorm f ⊤ P).toReal ^ 2 / 2) := by
  have hM : ∀ᵐ ω ∂P, |f ω| ≤ (eLpNorm f ⊤ P).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := P)] with ω hω
    rw [← eLpNorm_exponent_top hf_bdd.aestronglyMeasurable] at hω
    have hle := ENNReal.toReal_mono hf_bdd.eLpNorm_ne_top hω
    simpa [Real.eNorm_eq_ofReal_abs] using hle
  exact hoeffding_lemma_of_abs_le P f hf_int hM hf_zero t

private lemma sum_bool_eq (g : Bool → ℝ) (y₀ : Bool) :
    ∑ b : Bool, g b = g y₀ + g (!y₀) := by
  cases y₀ <;> simp [add_comm]

/-- Single-coordinate exponential moment bound on `Bool` derived from Hoeffding's lemma. -/
theorem integral_centeredExp_single_coord_le (ν : Measure Bool) [IsProbabilityMeasure ν]
    (y₀ : Bool) (t : ℝ) :
    Real.exp (-t * ν.real {(!y₀)}) * (ν.real {y₀} + Real.exp t * ν.real {(!y₀)}) ≤
      Real.exp (t ^ 2 / 2) := by
  let p : ℝ := ν.real {(!y₀)}
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hy0 : ν.real {y₀} = 1 - p := by
    have h := bool_measureReal_not ν (!y₀)
    simpa [p] using h
  let f : Bool → ℝ := fun b ↦ (if b = y₀ then 0 else 1) - p
  have hM : ∀ᵐ b ∂ν, |f b| ≤ 1 := by
    refine ae_of_all ν fun b ↦ ?_
    by_cases hb : b = y₀
    · simp only [f, hb, ↓reduceIte, zero_sub, abs_neg, abs_of_nonneg hp0, hp1]
    · simp only [f, hb, ↓reduceIte, abs_of_nonneg (sub_nonneg.mpr hp1), sub_le_self 1 hp0]
  have hf_zero : ∫ b, f b ∂ν = 0 := by
    rw [integral_fintype Integrable.of_finite, sum_bool_eq _ y₀]
    have hne : (!y₀) ≠ y₀ := by cases y₀ <;> simp
    simp only [smul_eq_mul, f, ↓reduceIte, hne, hy0]
    ring
  have hint : ∫ b, Real.exp (t * f b) ∂ν =
      Real.exp (-t * ν.real {(!y₀)}) * (ν.real {y₀} + Real.exp t * ν.real {(!y₀)}) := by
    rw [integral_fintype Integrable.of_finite, sum_bool_eq _ y₀]
    have hne : (!y₀) ≠ y₀ := by cases y₀ <;> simp
    simp only [smul_eq_mul, f, ↓reduceIte, hne, zero_sub, mul_neg, mul_one, mul_sub,
      sub_eq_add_neg (t : ℝ), Real.exp_add]
    simp only [p, neg_mul]
    ring
  have hhoeff := hoeffding_lemma_of_abs_le ν f Integrable.of_finite hM hf_zero t
  have hle : ∫ b, Real.exp (t * f b) ∂ν ≤ Real.exp (t ^ 2 / 2) := by
    simpa using hhoeff.1.trans hhoeff.2
  rwa [hint] at hle

end Papers.arxiv_2408_02540

end

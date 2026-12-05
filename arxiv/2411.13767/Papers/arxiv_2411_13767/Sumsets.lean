module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Santiago Morales,
   "Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical Semigroups",
   arXiv:2411.13767, https://arxiv.org/abs/2411.13767. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Sumsets of Random Subsets of Prime Cyclic Groups

This module formalizes the prime cyclic sumset coverage results in Section 2 of Tristram Bogart
and Santiago Morales, *Improved Upper Bounds on Key Invariants of Erdős-Rényi Numerical
Semigroups* (`arXiv:2411.13767`), under standard Lean axioms.

For a prime `q`, let `𝒜` be drawn uniformly from the family of `s`-element subsets of the cyclic
group `ZMod q` via `ProbabilityTheory.uniformOn`. When `s = 2 * k` and `k = ⌈b * log₂ q⌉₊` with
`0 ≤ b` and `2 * k ≤ q`, we prove that the probability that the `k`-fold sumset `k • 𝒜` fails to
cover all of `ZMod q` — and in fact even the stronger event that the set `distinctSubsetSums k 𝒜`
of sums of `k` *distinct* elements of `𝒜` fails to cover `ZMod q` — is bounded above by
`(2 * b * Real.logb 2 q + 3) / q ^ (b - 2)`.

## Main declarations

* `Papers.«arxiv-2411.13767».mem_kFoldSumset_iff`: characterization of membership in the pointwise
  `k`-fold sumset `k • A` via `k`-tuples in `A`.
* `Papers.«arxiv-2411.13767».distinctSubsetSums`: the set of sums of `k`-element subsets of `A`,
  together with `distinctSubsetSums_subset_nsmul : distinctSubsetSums k A ⊆ k • A`.
* `Papers.«arxiv-2411.13767».uniformSubsetsMeasure`: the uniform probability measure on the family
  of `s`-element subsets of `ZMod q`, with `isProbabilityMeasure_uniformSubsetsMeasure` and
  counting-ratio equivalence `measureReal_uniformOn_powersetCard`.
* `Papers.«arxiv-2411.13767».targetSumSubsets` and
  `Papers.«arxiv-2411.13767».targetSumSubsetCount`: the family `N_z^k` of `k`-subsets of `ZMod q`
  summing to `z` and the random subset count `X_z(𝒜)`, together with translation bijections
  `targetSumSubsetsEquiv`, exact cardinality `card_targetSumSubsets_mul_eq`, and first moment
  `integral_targetSumSubsetCount`.
* `Papers.«arxiv-2411.13767».integral_sub_mean_sq_targetSumSubsetCount_le` and
  `Papers.«arxiv-2411.13767».measureReal_targetSumSubsetCount_eq_zero_le`: variance and
  single-residue second-moment bounds for `X_z(𝒜)` via Plancherel's identity and Maclaurin's
  symmetric-mean inequality.
* `Papers.«arxiv-2411.13767».measureReal_distinctSubsetSums_ne_univ_le` and
  `Papers.«arxiv-2411.13767».measureReal_nsmul_sumset_ne_univ_le`: integer-parameter upper bound
  `4 * k * q ^ 2 / 4 ^ k` for `1 ≤ k` and `2 * k ≤ q`.
* `Papers.«arxiv-2411.13767».measureReal_sumset_ne_univ_le` and
  `Papers.«arxiv-2411.13767».measureReal_distinctSubsetSums_ceil_ne_univ_le`: real-parameter upper
  bound `(2 * b * Real.logb 2 q + 3) / q ^ (b - 2)` for `0 ≤ b` and
  `2 * ⌈b * Real.logb 2 q⌉₊ ≤ q`.

## Source correspondence

* Section 2, `k`-fold sumset equation (line 211): `mem_kFoldSumset_iff`.
* Section 2, Theorem 2.1 (`thm:sumsets`, lines 214–220): `measureReal_sumset_ne_univ_le` (and
  integer-parameter form `measureReal_nsmul_sumset_ne_univ_le`).
* Section 2, Remark 2(2) (lines 227–228): `distinctSubsetSums`, `distinctSubsetSums_subset_nsmul`,
  `measureReal_distinctSubsetSums_ne_univ_le`, and `measureReal_distinctSubsetSums_ceil_ne_univ_le`.
* Section 2, exact combinatorics of `N_z^k` and Equation (2) (`eq:upperbound:expected`,
  lines 241–256): `targetSumSubsets`, `targetSumSubsetsEquiv`, `card_targetSumSubsets_mul_eq`,
  `sum_targetSumSubsetCount`, and `integral_targetSumSubsetCount`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2411_13767

/-! ### Pointwise `k`-fold sumsets and sums of `k` distinct elements -/

/-- Membership in the `k`-fold pointwise sumset `k • A` of a finite subset `A` of an additive
commutative monoid is equivalent to representation as the sum of a `k`-tuple of elements of `A`. -/
theorem mem_kFoldSumset_iff {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {k : ℕ} {A : Finset G} {z : G} :
    z ∈ k • A ↔ ∃ f : Fin k → G, (∀ i, f i ∈ A) ∧ ∑ i, f i = z := by
  induction k generalizing z with
  | zero =>
    rw [zero_nsmul, Finset.mem_zero]
    exact ⟨fun h ↦ h ▸ ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩,
      fun ⟨f, _, hf⟩ ↦ by simpa using hf.symm⟩
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨g, hgA, rfl⟩ := ih.mp hx
      refine ⟨Fin.snoc g y,
        fun i ↦ Fin.lastCases (by simpa using hy) (fun j ↦ by simpa using hgA j) i, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp
    · rintro ⟨f, hfA, rfl⟩
      exact ⟨∑ i : Fin k, f i.castSucc, ih.mpr ⟨fun i ↦ f i.castSucc, fun i ↦ hfA i.castSucc, rfl⟩,
        f (Fin.last k), hfA (Fin.last k), (Fin.sum_univ_castSucc f).symm⟩

/-- The set of all sums of `k` distinct elements chosen from a finite subset `A` of an additive
commutative monoid. -/
def distinctSubsetSums {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (k : ℕ) (A : Finset G) : Finset G :=
  (A.powersetCard k).image (fun K ↦ ∑ x ∈ K, x)

theorem distinctSubsetSums_def {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (k : ℕ) (A : Finset G) :
    distinctSubsetSums k A = (A.powersetCard k).image (fun K ↦ ∑ x ∈ K, x) := by
  rfl

@[simp, grind =]
theorem mem_distinctSubsetSums_iff {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {k : ℕ} {A : Finset G} {z : G} :
    z ∈ distinctSubsetSums k A ↔ ∃ K ⊆ A, K.card = k ∧ ∑ x ∈ K, x = z := by
  simp only [distinctSubsetSums, Finset.mem_image, Finset.mem_powersetCard]
  tauto

@[simp]
theorem distinctSubsetSums_zero {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G) :
    distinctSubsetSums 0 A = {0} := by
  simp [distinctSubsetSums]

/-- Every sum of `k` distinct elements of `A` belongs to the `k`-fold sumset `k • A`. -/
theorem distinctSubsetSums_subset_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (k : ℕ) (A : Finset G) :
    distinctSubsetSums k A ⊆ k • A := by
  intro z hz
  obtain ⟨K, hKA, hKcard, rfl⟩ := mem_distinctSubsetSums_iff.mp hz
  let e : Fin k ≃ K := Fintype.equivOfCardEq (by simp [hKcard])
  refine mem_kFoldSumset_iff.mpr ⟨fun i ↦ (e i : G), fun i ↦ hKA (e i).2, ?_⟩
  rw [Equiv.sum_comp e (fun x : K ↦ (x : G))]
  exact Finset.sum_coe_sort K (fun x ↦ x)

/-- If the `k`-distinct-element subset sums of `A` cover a finite additive monoid, so does `k • A`.
-/
theorem eq_univ_of_distinctSubsetSums_eq_univ {G : Type*} [AddCommMonoid G] [Fintype G]
    [DecidableEq G] {k : ℕ} {A : Finset G} (h : distinctSubsetSums k A = Finset.univ) :
    k • A = Finset.univ := by
  exact Finset.eq_univ_of_forall fun z ↦
    distinctSubsetSums_subset_nsmul k A (h ▸ Finset.mem_univ z)

/-! ### Uniform measure on `s`-element subsets of `ZMod q` -/

/-- The uniform probability measure on the family of `s`-element subsets of `ZMod q`. -/
noncomputable def uniformSubsetsMeasure (q s : ℕ) [NeZero q] :
    MeasureTheory.Measure (Finset (ZMod q)) :=
  ProbabilityTheory.uniformOn
    ((Finset.univ : Finset (ZMod q)).powersetCard s : Set (Finset (ZMod q)))

theorem uniformSubsetsMeasure_def (q s : ℕ) [NeZero q] :
    uniformSubsetsMeasure q s =
      ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (ZMod q)).powersetCard s : Set (Finset (ZMod q))) := by
  rfl

instance instIsFiniteMeasureUniformSubsetsMeasure (q s : ℕ) [NeZero q] :
    MeasureTheory.IsFiniteMeasure (uniformSubsetsMeasure q s) := by
  unfold uniformSubsetsMeasure
  infer_instance

/-- Whenever `s ≤ q` (with `q ≠ 0`), `uniformSubsetsMeasure q s` is a probability measure. -/
theorem isProbabilityMeasure_uniformSubsetsMeasure {q s : ℕ} [NeZero q] (hs : s ≤ q) :
    MeasureTheory.IsProbabilityMeasure (uniformSubsetsMeasure q s) := by
  apply ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
  rw [Finset.coe_nonempty, Finset.powersetCard_nonempty]
  simpa [ZMod.card q] using hs

/-- Equivalence between the real-valued `uniformOn` probability on `s`-subsets of `ZMod q` and the
finite-counting ratio over `Finset.univ.powersetCard s`. -/
theorem measureReal_uniformOn_powersetCard (q s : ℕ) [NeZero q]
    (P : Finset (ZMod q) → Prop) [DecidablePred P] :
    (uniformSubsetsMeasure q s).real {A | P A} =
      ((((Finset.univ : Finset (ZMod q)).powersetCard s).filter P).card : ℝ) /
        (q.choose s : ℝ) := by
  let S : Finset (Finset (ZMod q)) := (Finset.univ : Finset (ZMod q)).powersetCard s
  have hinter : (S : Set (Finset (ZMod q))) ∩ {A | P A} = ↑(S.filter P) := by ext A; simp
  have hsub : S ∩ S.filter P = S.filter P := Finset.inter_eq_right.mpr (Finset.filter_subset P S)
  rw [MeasureTheory.measureReal_def, uniformSubsetsMeasure_def,
    ← ProbabilityTheory.uniformOn_inter_self S.finite_toSet, hinter,
    ProbabilityTheory.uniformOn_apply_finset, hsub, ENNReal.toReal_div]
  simp [S, Finset.card_powersetCard, ZMod.card q]

/-- Singleton mass under `uniformSubsetsMeasure q s`. -/
theorem measureReal_uniformSubsetsMeasure_singleton {q s : ℕ} [NeZero q] (A : Finset (ZMod q)) :
    (uniformSubsetsMeasure q s).real {A} =
      if A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s then 1 / (q.choose s : ℝ) else 0 := by
  have hset : ({A} : Set (Finset (ZMod q))) = {B | B = A} := by ext B; simp
  rw [hset, measureReal_uniformOn_powersetCard]
  split_ifs with hA
  · have hflt : ((Finset.univ : Finset (ZMod q)).powersetCard s).filter (· = A) = {A} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hA, h⟩⟩
    simp [hflt]
  · have hflt : ((Finset.univ : Finset (ZMod q)).powersetCard s).filter (· = A) = ∅ := by
      ext B
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hmem hBA ↦ hA (hBA ▸ hmem)
    simp [hflt]

/-- Bochner expectation of any real-valued observable under `uniformSubsetsMeasure q s`. -/
theorem integral_uniformSubsetsMeasure {q s : ℕ} [NeZero q] (f : Finset (ZMod q) → ℝ) :
    (∫ A, f A ∂(uniformSubsetsMeasure q s)) =
      (∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s, f A) / (q.choose s : ℝ) := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp_rw [measureReal_uniformSubsetsMeasure_singleton, smul_eq_mul, ite_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun A ↦ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s)]
  have hflt :
      (Finset.univ : Finset (Finset (ZMod q))).filter
        (fun A ↦ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s) =
        (Finset.univ : Finset (ZMod q)).powersetCard s := by ext A; simp
  rw [hflt, Finset.sum_div]
  exact Finset.sum_congr rfl fun A _ ↦ by ring

/-! ### Exact combinatorics of `N_z^k` and first moment of `X_z` -/

/-- The family `N_z^k` of all `k`-element subsets of `ZMod q` whose elements sum to `z`. -/
def targetSumSubsets (q k : ℕ) [NeZero q] (z : ZMod q) : Finset (Finset (ZMod q)) :=
  ((Finset.univ : Finset (ZMod q)).powersetCard k).filter (fun K ↦ ∑ t ∈ K, t = z)

theorem targetSumSubsets_def (q k : ℕ) [NeZero q] (z : ZMod q) :
    targetSumSubsets q k z =
      ((Finset.univ : Finset (ZMod q)).powersetCard k).filter (fun K ↦ ∑ t ∈ K, t = z) := by
  rfl

@[simp, grind =]
theorem mem_targetSumSubsets_iff {q k : ℕ} [NeZero q] {z : ZMod q} {K : Finset (ZMod q)} :
    K ∈ targetSumSubsets q k z ↔ K.card = k ∧ ∑ t ∈ K, t = z := by
  simp [targetSumSubsets]

/-- The random variable `X_z(A)` counting `k`-element subsets of `A` whose elements sum to `z`. -/
def targetSumSubsetCount {q : ℕ} (k : ℕ) (z : ZMod q) (A : Finset (ZMod q)) : ℕ :=
  ((A.powersetCard k).filter (fun K ↦ ∑ t ∈ K, t = z)).card

theorem targetSumSubsetCount_def {q : ℕ} (k : ℕ) (z : ZMod q) (A : Finset (ZMod q)) :
    targetSumSubsetCount k z A = ((A.powersetCard k).filter (fun K ↦ ∑ t ∈ K, t = z)).card := by
  rfl

/-- Decomposition `X_z(A) = |{K ∈ N_z^k : K ⊆ A}|` as a sum of subset-inclusion indicators over
`targetSumSubsets q k z`. -/
theorem targetSumSubsetCount_eq_card_filter_targetSumSubsets {q : ℕ} [NeZero q]
    (k : ℕ) (z : ZMod q) (A : Finset (ZMod q)) :
    targetSumSubsetCount k z A = ((targetSumSubsets q k z).filter (· ⊆ A)).card := by
  unfold targetSumSubsetCount targetSumSubsets
  congr 1
  ext K
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

@[simp, grind =]
theorem targetSumSubsetCount_pos_iff {q : ℕ} {k : ℕ} {z : ZMod q} {A : Finset (ZMod q)} :
    0 < targetSumSubsetCount k z A ↔ z ∈ distinctSubsetSums k A := by
  rw [targetSumSubsetCount_def, Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter, Finset.mem_powersetCard, mem_distinctSubsetSums_iff]
  tauto

@[simp, grind =]
theorem targetSumSubsetCount_eq_zero_iff {q : ℕ} {k : ℕ} {z : ZMod q} {A : Finset (ZMod q)} :
    targetSumSubsetCount k z A = 0 ↔ z ∉ distinctSubsetSums k A := by
  rw [← not_iff_not]
  change targetSumSubsetCount k z A ≠ 0 ↔ _
  rw [← Nat.pos_iff_ne_zero, targetSumSubsetCount_pos_iff, Classical.not_not]

/-- Partition identity `∑ z, X_z(A) = A.card.choose k` over all target residues `z ∈ ZMod q`. -/
theorem sum_targetSumSubsetCount {q : ℕ} [NeZero q] (k : ℕ) (A : Finset (ZMod q)) :
    ∑ z : ZMod q, targetSumSubsetCount k z A = A.card.choose k := by
  simp_rw [targetSumSubsetCount_def]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := A.powersetCard k) (t := (Finset.univ : Finset (ZMod q)))
    (f := fun K : Finset (ZMod q) ↦ ∑ t ∈ K, t) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hpart, Finset.card_powersetCard]

private theorem zmod_natCast_ne_zero_of_pos_of_lt {q k : ℕ} [Fact (Nat.Prime q)]
    (hk1 : 1 ≤ k) (hkq : k < q) : (k : ZMod q) ≠ 0 := by
  intro h0
  have hdvd : q ∣ k := (ZMod.natCast_eq_zero_iff k q).mp h0
  exact Nat.not_lt.mpr (Nat.le_of_dvd (by omega) hdvd) hkq

private theorem image_add_right_sum {q : ℕ} (K : Finset (ZMod q)) (c : ZMod q) :
    ∑ x ∈ K.image (· + c), x = (∑ x ∈ K, x) + (K.card : ZMod q) * c := by
  rw [Finset.sum_image (fun x _ y _ hxy ↦ add_right_cancel hxy)]
  simp [Finset.sum_add_distrib, nsmul_eq_mul]

/-- Translation by `k⁻¹ * z` gives a bijection between `N_0^k` and `N_z^k` in `ZMod q` whenever
`q` is prime and `1 ≤ k < q`. -/
noncomputable def targetSumSubsetsEquiv {q k : ℕ} [Fact (Nat.Prime q)]
    (hk1 : 1 ≤ k) (hkq : k < q) (z : ZMod q) :
    targetSumSubsets q k 0 ≃ targetSumSubsets q k z := by
  let c : ZMod q := (k : ZMod q)⁻¹ * z
  have hk_ne : (k : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_pos_of_lt hk1 hkq
  refine
    { toFun := fun K ↦ ⟨K.1.image (· + c), ?_⟩
      invFun := fun L ↦ ⟨L.1.image (· + -c), ?_⟩
      left_inv := fun K ↦ ?_
      right_inv := fun L ↦ ?_ }
  · obtain ⟨hcard, hsum⟩ := mem_targetSumSubsets_iff.mp K.2
    rw [mem_targetSumSubsets_iff]
    refine ⟨(Finset.card_image_of_injective _ (add_left_injective c)).trans hcard, ?_⟩
    rw [image_add_right_sum, hcard, hsum, zero_add, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul]
  · obtain ⟨hcard, hsum⟩ := mem_targetSumSubsets_iff.mp L.2
    rw [mem_targetSumSubsets_iff]
    refine ⟨(Finset.card_image_of_injective _ (add_left_injective (-c))).trans hcard, ?_⟩
    rw [image_add_right_sum, hcard, hsum, mul_neg, ← mul_assoc,
      mul_inv_cancel₀ hk_ne, one_mul, add_neg_cancel]
  · ext x; simp [add_assoc]
  · ext x; simp [add_assoc]

/-- For prime `q` and `1 ≤ k < q`, every residue class `z ∈ ZMod q` is the sum of the same number
`q.choose k / q` of `k`-element subsets of `ZMod q`. -/
theorem card_targetSumSubsets_mul_eq {q k : ℕ} [Fact (Nat.Prime q)]
    (hk1 : 1 ≤ k) (hkq : k < q) (z : ZMod q) :
    (targetSumSubsets q k z).card * q = q.choose k := by
  have hcard_eq : ∀ w : ZMod q, (targetSumSubsets q k w).card = (targetSumSubsets q k 0).card :=
    fun w ↦ by simpa only [Fintype.card_coe] using
      Fintype.card_congr (targetSumSubsetsEquiv hk1 hkq w).symm
  have htot : ∑ w : ZMod q, (targetSumSubsets q k w).card = q.choose k := by
    have h := sum_targetSumSubsetCount (q := q) k Finset.univ
    simpa [targetSumSubsetCount_def, targetSumSubsets_def, ZMod.card q] using h
  rw [hcard_eq z]
  simpa [hcard_eq, ZMod.card q, mul_comm] using htot

/-- Real-cast cardinality formula `|N_z^k| = q.choose k / q` for prime `q` and `1 ≤ k < q`. -/
theorem card_targetSumSubsets_cast {q k : ℕ} [Fact (Nat.Prime q)]
    (hk1 : 1 ≤ k) (hkq : k < q) (z : ZMod q) :
    ((targetSumSubsets q k z).card : ℝ) = (q.choose k : ℝ) / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  rw [eq_div_iff hq_pos.ne']
  exact_mod_cast card_targetSumSubsets_mul_eq hk1 hkq z

/-- Translation of `s`-subsets `A ↦ A.image (· + c)` permutes `Finset.univ.powersetCard s` and
relates `X_0` to `X_z` whenever `1 ≤ k < q`. -/
private theorem sum_powersetCard_targetSumSubsetCount_congr {q s k : ℕ} [Fact (Nat.Prime q)]
    (hk1 : 1 ≤ k) (hkq : k < q) (z : ZMod q) (g : ℕ → ℝ) :
    ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s, g (targetSumSubsetCount k z A) =
      ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s, g (targetSumSubsetCount k 0 A) := by
  let c : ZMod q := (k : ZMod q)⁻¹ * z
  have hk_ne : (k : ZMod q) ≠ 0 := zmod_natCast_ne_zero_of_pos_of_lt hk1 hkq
  refine Finset.sum_bij (fun A _ ↦ A.image (· + -c)) (fun A hA ↦ ?_) (fun A₁ _ A₂ _ h ↦ ?_)
    (fun B hB ↦ ⟨B.image (· + c), ?_, ?_⟩) (fun A _ ↦ ?_)
  · rw [Finset.mem_powersetCard] at hA ⊢
    exact ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ (add_left_injective (-c))).trans hA.2⟩
  · calc
      A₁ = (A₁.image (· + -c)).image (· + c) := by ext x; simp [add_assoc]
      _ = (A₂.image (· + -c)).image (· + c) := by rw [h]
      _ = A₂ := by ext x; simp [add_assoc]
  · rw [Finset.mem_powersetCard] at hB ⊢
    exact ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ (add_left_injective c)).trans hB.2⟩
  · ext x; simp [add_assoc]
  · congr 1
    rw [targetSumSubsetCount_def, targetSumSubsetCount_def]
    refine Finset.card_bij (fun K _ ↦ K.image (· + -c)) (fun K hK ↦ ?_) (fun K₁ _ K₂ _ h ↦ ?_)
      (fun L hL ↦ ⟨L.image (· + c), ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hK ⊢
      refine ⟨⟨Finset.image_subset_image hK.1.1,
        (Finset.card_image_of_injective _ (add_left_injective (-c))).trans hK.1.2⟩, ?_⟩
      rw [image_add_right_sum, hK.1.2, hK.2, mul_neg, ← mul_assoc,
        mul_inv_cancel₀ hk_ne, one_mul, add_neg_cancel]
    · calc
        K₁ = (K₁.image (· + -c)).image (· + c) := by ext x; simp [add_assoc]
        _ = (K₂.image (· + -c)).image (· + c) := by rw [h]
        _ = K₂ := by ext x; simp [add_assoc]
    · simp only [Finset.mem_filter, Finset.mem_powersetCard] at hL ⊢
      have hsub : L.image (· + c) ⊆ A := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (hL.1.1 hy)
        simpa [add_assoc] using hu
      refine ⟨⟨hsub,
        (Finset.card_image_of_injective _ (add_left_injective c)).trans hL.1.2⟩, ?_⟩
      rw [image_add_right_sum, hL.1.2, hL.2, zero_add, ← mul_assoc,
        mul_inv_cancel₀ hk_ne, one_mul]
    · ext x; simp [add_assoc]

/-- First moment formula `E[X_z] = s.choose k / q` over a uniformly random `s`-subset of `ZMod q`
whenever `q` is prime, `1 ≤ k < q`, and `s ≤ q`. -/
theorem integral_targetSumSubsetCount {q s k : ℕ} [Fact (Nat.Prime q)]
    (hk1 : 1 ≤ k) (hkq : k < q) (hs : s ≤ q) (z : ZMod q) :
    (∫ A, (targetSumSubsetCount k z A : ℝ) ∂(uniformSubsetsMeasure q s)) =
      (s.choose k : ℝ) / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hchoose_pos : (0 : ℝ) < q.choose s := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have hall : ∀ w : ZMod q,
      (∫ A, (targetSumSubsetCount k w A : ℝ) ∂(uniformSubsetsMeasure q s)) =
        (∫ A, (targetSumSubsetCount k 0 A : ℝ) ∂(uniformSubsetsMeasure q s)) := fun w ↦ by
    rw [integral_uniformSubsetsMeasure, integral_uniformSubsetsMeasure,
      sum_powersetCard_targetSumSubsetCount_congr hk1 hkq w (fun n : ℕ ↦ (n : ℝ))]
  have hsum :
      ∑ w : ZMod q, (∫ A, (targetSumSubsetCount k w A : ℝ) ∂(uniformSubsetsMeasure q s)) =
        s.choose k := by
    simp_rw [integral_uniformSubsetsMeasure, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
        (∑ w : ZMod q, (targetSumSubsetCount k w A : ℝ)) = s.choose k := fun A hA ↦ by
      rw [← Nat.cast_sum, sum_targetSumSubsetCount, (Finset.mem_powersetCard.mp hA).2]
    rw [Finset.sum_congr rfl hinner]
    simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, ZMod.card q,
      nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ hchoose_pos.ne']
  rw [hall z]
  have hconst :
      ∑ w : ZMod q, (∫ A, (targetSumSubsetCount k w A : ℝ) ∂(uniformSubsetsMeasure q s)) =
        (q : ℝ) * (∫ A, (targetSumSubsetCount k 0 A : ℝ) ∂(uniformSubsetsMeasure q s)) := by
    simp [hall, ZMod.card q]
  rw [eq_div_iff hq_pos.ne', mul_comm]
  linarith

/-! ### Maclaurin's symmetric-mean inequality for nonnegative weights -/

/-- Division-free Maclaurin inequality: for any finite set `S`, nonnegative weights `w : α → ℝ`,
and `s ≤ S.card`, the `s`-th elementary symmetric sum of `w` over `S` satisfies
`S.card ^ s * ∑_{A ∈ S.powersetCard s} ∏_{a ∈ A} w a ≤ S.card.choose s * (∑_{a ∈ S} w a) ^ s`. -/
private theorem pow_card_mul_esymm_le_choose_mul_sum_pow {α : Type*}
    (S : Finset α) (w : α → ℝ) (hw : ∀ a ∈ S, 0 ≤ w a) :
    ∀ s ≤ S.card,
      (S.card : ℝ) ^ s * (∑ A ∈ S.powersetCard s, ∏ a ∈ A, w a) ≤
        (S.card.choose s : ℝ) * (∑ a ∈ S, w a) ^ s := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro s hs
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hs
    simp
  | @insert x S hx ih =>
    intro s hs
    have hw_x : 0 ≤ w x := hw x (Finset.mem_insert_self x S)
    have hw_S : ∀ a ∈ S, 0 ≤ w a := fun a ha ↦ hw a (Finset.mem_insert_of_mem ha)
    rw [Finset.card_insert_of_notMem hx] at hs ⊢
    rw [Finset.sum_insert hx]
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
    have hm_le : m ≤ S.card := by omega
    have hdisj : Disjoint (S.powersetCard (m + 1)) ((S.powersetCard m).image (insert x)) := by
      refine Finset.disjoint_left.mpr fun A hA₁ hA₂ ↦ hx ?_
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hA₂
      exact (Finset.mem_powersetCard.mp hA₁).1 (Finset.mem_insert_self x B)
    rw [Finset.powersetCard_succ_insert hx, Finset.sum_union hdisj]
    have himg :
        ∑ A ∈ (S.powersetCard m).image (insert x), ∏ a ∈ A, w a =
          w x * ∑ B ∈ S.powersetCard m, ∏ a ∈ B, w a := by
      rw [Finset.sum_image (fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_), Finset.mul_sum]
      · refine Finset.sum_congr rfl fun B hB ↦ ?_
        exact Finset.prod_insert fun hmem ↦ hx ((Finset.mem_powersetCard.mp hB).1 hmem)
      · have hxB₁ : x ∉ B₁ := fun hmem ↦ hx ((Finset.mem_powersetCard.mp hB₁).1 hmem)
        have hxB₂ : x ∉ B₂ := fun hmem ↦ hx ((Finset.mem_powersetCard.mp hB₂).1 hmem)
        simpa [Finset.erase_insert hxB₁, Finset.erase_insert hxB₂] using
          congr_arg (fun T ↦ T.erase x) hEq
    rw [himg]
    let n : ℕ := S.card
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · have hS_empty : S = ∅ := Finset.card_eq_zero.mp hn0
      have hm0 : m = 0 := by omega
      subst hS_empty hm0
      have hempty : (∅ : Finset α).powersetCard 1 = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [hempty]
    let Sigma : ℝ := ∑ a ∈ S, w a
    have hSigma_nonneg : 0 ≤ Sigma := Finset.sum_nonneg hw_S
    rcases hSigma_nonneg.eq_or_lt with hSigma0 | hSigma_pos
    · have hw_zero : ∀ a ∈ S, w a = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hw_S).mp hSigma0.symm
      have h0 : ∑ a ∈ S, w a = 0 := hSigma0.symm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hE1 : ∑ A ∈ S.powersetCard 1, ∏ a ∈ A, w a = 0 := by
          refine Finset.sum_eq_zero fun A hA ↦ ?_
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hA).2
          have haS : a ∈ S := (Finset.mem_powersetCard.mp hA).1 (Finset.mem_singleton_self a)
          simp [hw_zero a haS]
        rw [hE1, h0]
        simp
      · have hEm1 : ∑ A ∈ S.powersetCard (m + 1), ∏ a ∈ A, w a = 0 := by
          refine Finset.sum_eq_zero fun A hA ↦ ?_
          obtain ⟨a, haA⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hA).2]; omega)
          exact Finset.prod_eq_zero haA (hw_zero a ((Finset.mem_powersetCard.mp hA).1 haA))
        have hEm : ∑ B ∈ S.powersetCard m, ∏ a ∈ B, w a = 0 := by
          refine Finset.sum_eq_zero fun B hB ↦ ?_
          obtain ⟨a, haB⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hB).2]; omega)
          exact Finset.prod_eq_zero haB (hw_zero a ((Finset.mem_powersetCard.mp hB).1 haB))
        rw [hEm1, hEm, h0]
        simp only [mul_zero, add_zero]
        positivity
    · -- Main case `n ≥ 1` and `Sigma > 0`: reduce to Bernoulli's inequality `one_add_mul_le_pow`.
      have hn_pos_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hn1_pos_real : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hih_m : (n : ℝ) ^ m * (∑ B ∈ S.powersetCard m, ∏ a ∈ B, w a) ≤
          (n.choose m : ℝ) * Sigma ^ m := ih hw_S m hm_le
      have hih_m1 : (n : ℝ) ^ (m + 1) * (∑ A ∈ S.powersetCard (m + 1), ∏ a ∈ A, w a) ≤
          (n.choose (m + 1) : ℝ) * Sigma ^ (m + 1) := by
        by_cases hm1_le : m + 1 ≤ n
        · exact ih hw_S (m + 1) hm1_le
        · have hgt : S.card < m + 1 := by omega
          rw [Finset.powersetCard_eq_empty.mpr hgt, Nat.choose_eq_zero_of_lt hgt]
          simp
      let mu : ℝ := Sigma / n
      have hmu_pos : 0 < mu := div_pos hSigma_pos hn_pos_real
      have hSigma_eq : Sigma = (n : ℝ) * mu := by
        dsimp [mu]
        rw [mul_div_cancel₀ _ hn_pos_real.ne']
      have hE_m : ∑ B ∈ S.powersetCard m, ∏ a ∈ B, w a ≤ (n.choose m : ℝ) * mu ^ m := by
        have hpow : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos_real m
        rw [← mul_le_mul_iff_right₀ hpow]
        calc
          (n : ℝ) ^ m * (∑ B ∈ S.powersetCard m, ∏ a ∈ B, w a)
            ≤ (n.choose m : ℝ) * Sigma ^ m := hih_m
          _ = (n : ℝ) ^ m * ((n.choose m : ℝ) * mu ^ m) := by rw [hSigma_eq, mul_pow]; ring
      have hE_m1 :
          ∑ A ∈ S.powersetCard (m + 1), ∏ a ∈ A, w a ≤ (n.choose (m + 1) : ℝ) * mu ^ (m + 1) := by
        have hpow : (0 : ℝ) < (n : ℝ) ^ (m + 1) := pow_pos hn_pos_real (m + 1)
        rw [← mul_le_mul_iff_right₀ hpow]
        calc
          (n : ℝ) ^ (m + 1) * (∑ A ∈ S.powersetCard (m + 1), ∏ a ∈ A, w a)
            ≤ (n.choose (m + 1) : ℝ) * Sigma ^ (m + 1) := hih_m1
          _ = (n : ℝ) ^ (m + 1) * ((n.choose (m + 1) : ℝ) * mu ^ (m + 1)) := by
            rw [hSigma_eq, mul_pow]
            ring
      -- Binomial identities for `n.choose (m + 1)` and `n.choose m`.
      have hchoose_add : (n + 1).choose (m + 1) = n.choose (m + 1) + n.choose m := by
        rw [Nat.choose_succ_succ, add_comm]
      have hchoose_mul :
          ((n : ℝ) + 1) * (n.choose m : ℝ) =
            ((m : ℝ) + 1) * ((n + 1).choose (m + 1) : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n m).trans (mul_comm _ _)
      have hchoose_sub :
          ((n : ℝ) + 1) * (n.choose (m + 1) : ℝ) =
            ((n : ℝ) - m) * ((n + 1).choose (m + 1) : ℝ) := by
        have hcast : ((n + 1).choose (m + 1) : ℝ) = (n.choose (m + 1) : ℝ) + (n.choose m : ℝ) := by
          exact_mod_cast hchoose_add
        nlinarith
      -- Apply Bernoulli's inequality `1 + (m + 1) * u ≤ (1 + u) ^ (m + 1)`.
      let u : ℝ := (w x - mu) / (((n : ℝ) + 1) * mu)
      have hu_ge : -2 ≤ u := by
        have h1 : -1 ≤ u := by
          dsimp [u]
          rw [le_div_iff₀ (mul_pos hn1_pos_real hmu_pos)]
          nlinarith
        linarith
      have hbern : 1 + ((m : ℝ) + 1) * u ≤ (1 + u) ^ (m + 1) := by
        simpa using one_add_mul_le_pow hu_ge (m + 1)
      have h1u : 1 + u = (w x + Sigma) / (((n : ℝ) + 1) * mu) := by
        dsimp [u]
        rw [one_add_div (mul_pos hn1_pos_real hmu_pos).ne', hSigma_eq]
        ring
      have h1mu :
          1 + ((m : ℝ) + 1) * u =
            (((n : ℝ) - m) * mu + ((m : ℝ) + 1) * w x) / (((n : ℝ) + 1) * mu) := by
        dsimp [u]
        rw [mul_div_assoc', one_add_div (mul_pos hn1_pos_real hmu_pos).ne']
        ring
      -- Clear denominators in Bernoulli's inequality.
      have hkey :
          ((n : ℝ) + 1) ^ m * mu ^ m * (((n : ℝ) - m) * mu + ((m : ℝ) + 1) * w x) ≤
            (w x + Sigma) ^ (m + 1) := by
        have hmul_pos : 0 < (((n : ℝ) + 1) * mu) ^ (m + 1) :=
          pow_pos (mul_pos hn1_pos_real hmu_pos) (m + 1)
        have hbern' := mul_le_mul_of_nonneg_right hbern hmul_pos.le
        have hrhs : (1 + u) ^ (m + 1) * (((n : ℝ) + 1) * mu) ^ (m + 1) =
            (w x + Sigma) ^ (m + 1) := by
          rw [h1u, div_pow, div_mul_cancel₀ _ hmul_pos.ne']
        have hlhs :
            (1 + ((m : ℝ) + 1) * u) * (((n : ℝ) + 1) * mu) ^ (m + 1) =
              ((n : ℝ) + 1) ^ m * mu ^ m * (((n : ℝ) - m) * mu + ((m : ℝ) + 1) * w x) := by
          rw [h1mu, pow_succ', ← mul_assoc,
            div_mul_cancel₀ _ (mul_pos hn1_pos_real hmu_pos).ne', mul_pow]
          ring
        linarith
      -- Assemble the upper bound on `insert x S`.
      change (((n + 1 : ℕ) : ℝ) ^ (m + 1) *
          ((∑ A ∈ S.powersetCard (m + 1), ∏ a ∈ A, w a) +
            w x * ∑ B ∈ S.powersetCard m, ∏ a ∈ B, w a)) ≤
          ((n + 1).choose (m + 1) : ℝ) * (w x + Sigma) ^ (m + 1)
      rw [Nat.cast_add, Nat.cast_one]
      calc
        ((n : ℝ) + 1) ^ (m + 1) *
            ((∑ A ∈ S.powersetCard (m + 1), ∏ a ∈ A, w a) +
              w x * ∑ B ∈ S.powersetCard m, ∏ a ∈ B, w a)
          ≤ ((n : ℝ) + 1) ^ (m + 1) *
              ((n.choose (m + 1) : ℝ) * mu ^ (m + 1) +
                w x * ((n.choose m : ℝ) * mu ^ m)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hE_m1 (mul_le_mul_of_nonneg_left hE_m hw_x))
              (pow_nonneg hn1_pos_real.le (m + 1))
        _ = ((n : ℝ) + 1) ^ m * mu ^ m *
              ((((n : ℝ) + 1) * (n.choose (m + 1) : ℝ)) * mu +
                (((n : ℝ) + 1) * (n.choose m : ℝ)) * w x) := by ring
        _ = (((n + 1).choose (m + 1) : ℝ) *
              (((n : ℝ) + 1) ^ m * mu ^ m *
                (((n : ℝ) - m) * mu + ((m : ℝ) + 1) * w x))) := by
          rw [hchoose_sub, hchoose_mul]
          ring
        _ ≤ ((n + 1).choose (m + 1) : ℝ) * (w x + Sigma) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg _)

/-! ### Character Plancherel identity and variance upper bound -/

/-- The canonical additive character `(ξ, x) ↦ exp(2πi / q) ^ (ξ * x).val` on `ZMod q`. -/
private noncomputable def zmodChar {q : ℕ} (ξ x : ZMod q) : ℂ :=
  (Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ))) ^ (ξ * x).val

private theorem primRoot_zmod (q : ℕ) [NeZero q] :
    IsPrimitiveRoot (Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ))) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)

private theorem zmod_zeta_pow_mod (q : ℕ) [NeZero q] (n : ℕ) :
    (Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ))) ^ (n % q) =
      (Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ))) ^ n := by
  let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ))
  have h1 : ζ ^ q = 1 := (primRoot_zmod q).pow_eq_one
  conv_rhs => rw [← Nat.div_add_mod n q]
  rw [pow_add, pow_mul, h1, one_pow, one_mul]

private theorem zmodChar_zero_left {q : ℕ} (x : ZMod q) :
    zmodChar 0 x = 1 := by
  simp [zmodChar]

private theorem zmodChar_zero_right {q : ℕ} (ξ : ZMod q) :
    zmodChar ξ 0 = 1 := by
  simp [zmodChar]

private theorem zmodChar_add_right {q : ℕ} [NeZero q] (ξ x y : ZMod q) :
    zmodChar ξ (x + y) = zmodChar ξ x * zmodChar ξ y := by
  unfold zmodChar
  rw [mul_add, ZMod.val_add, zmod_zeta_pow_mod, pow_add]

private theorem zmodChar_prod_sum {q : ℕ} [NeZero q] (ξ : ZMod q) (K : Finset (ZMod q)) :
    ∏ x ∈ K, zmodChar ξ x = zmodChar ξ (∑ x ∈ K, x) := by
  induction K using Finset.cons_induction with
  | empty => simp [zmodChar_zero_right]
  | cons a K ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, zmodChar_add_right, ih]

private theorem norm_exp_two_pi_div (m : ℕ) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I / (m : ℂ))‖ = 1 := by
  have hexp :
      Complex.exp (2 * ↑Real.pi * Complex.I / (m : ℂ)) =
        Complex.exp (↑(2 * Real.pi / (m : ℝ)) * Complex.I) := by
    congr 1
    push_cast
    ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private theorem normSq_exp_two_pi_div_pow (m r : ℕ) :
    Complex.normSq ((Complex.exp (2 * ↑Real.pi * Complex.I / (m : ℂ))) ^ r) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_pow, norm_exp_two_pi_div]
  norm_num

private theorem normSq_zmodChar {q : ℕ} (ξ x : ZMod q) :
    Complex.normSq (zmodChar ξ x) = 1 :=
  normSq_exp_two_pi_div_pow q (ξ * x).val

private theorem star_zmodChar {q : ℕ} [NeZero q] (ξ x : ZMod q) :
    starRingEnd ℂ (zmodChar ξ x) = zmodChar ξ (-x) := by
  have h1 : starRingEnd ℂ (zmodChar ξ x) * zmodChar ξ x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_eq_one]
    exact normSq_zmodChar ξ x
  have h2 : zmodChar ξ (-x) * zmodChar ξ x = 1 := by
    rw [← zmodChar_add_right, neg_add_cancel, zmodChar_zero_right]
  have hne : zmodChar ξ x ≠ 0 := fun h0 ↦ by simp [h0] at h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

/-- Character orthogonality over `ZMod q` when `q` is prime. -/
private theorem sum_zmodChar_left {q : ℕ} [Fact (Nat.Prime q)] (u : ZMod q) :
    ∑ ξ : ZMod q, zmodChar ξ u = if u = 0 then (q : ℂ) else 0 := by
  split_ifs with hu
  · subst hu
    simp [zmodChar_zero_right, ZMod.card q]
  · have hbij : ∑ ξ : ZMod q, zmodChar ξ u = ∑ y : ZMod q, zmodChar y 1 := by
      refine Fintype.sum_equiv (Equiv.mulRight₀ u hu) _ _ fun ξ ↦ ?_
      simp [zmodChar]
    rw [hbij]
    let ζ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (q : ℂ))
    have hrange : ∑ y : ZMod q, zmodChar y 1 = ∑ j ∈ Finset.range q, ζ ^ j := by
      refine Finset.sum_bij (fun y _ ↦ y.val)
        (fun y _ ↦ Finset.mem_range.mpr (ZMod.val_lt y))
        (fun y₁ _ y₂ _ h ↦ ZMod.val_injective q h)
        (fun j hj ↦ ⟨(j : ZMod q), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
        (fun y _ ↦ by simp [zmodChar, ζ])
    rw [hrange]
    exact (primRoot_zmod q).geom_sum_eq_zero (Fact.out : Nat.Prime q).one_lt

private theorem sum_zmodChar_right {q : ℕ} [Fact (Nat.Prime q)] {ξ : ZMod q} (hξ : ξ ≠ 0) :
    ∑ t : ZMod q, zmodChar ξ t = 0 := by
  have hsymm : ∑ t : ZMod q, zmodChar ξ t = ∑ t : ZMod q, zmodChar t ξ :=
    Finset.sum_congr rfl fun t _ ↦ by simp [zmodChar, mul_comm]
  rw [hsymm, sum_zmodChar_left]
  simp [hξ]

/-- Elementary symmetric character sum `e_k(ξ, A) = ∑_{K ∈ A.powersetCard k} ∏_{x ∈ K} χ(ξ, x)`. -/
private noncomputable def charEsymm {q : ℕ}
    (k : ℕ) (ξ : ZMod q) (A : Finset (ZMod q)) : ℂ :=
  ∑ K ∈ A.powersetCard k, ∏ x ∈ K, zmodChar ξ x

private theorem charEsymm_eq_fourier {q : ℕ} [NeZero q]
    (k : ℕ) (ξ : ZMod q) (A : Finset (ZMod q)) :
    charEsymm k ξ A = ∑ z : ZMod q, (targetSumSubsetCount k z A : ℂ) * zmodChar ξ z := by
  unfold charEsymm
  simp_rw [zmodChar_prod_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun K : Finset (ZMod q) ↦ ∑ x ∈ K, x)
    (t := (Finset.univ : Finset (ZMod q)))
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hconst :
      ∑ K ∈ (A.powersetCard k).filter (fun K ↦ ∑ x ∈ K, x = z), zmodChar ξ (∑ x ∈ K, x) =
        ∑ _K ∈ (A.powersetCard k).filter (fun K ↦ ∑ x ∈ K, x = z), zmodChar ξ z :=
    Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_filter.mp hK).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, targetSumSubsetCount_def]

private theorem charEsymm_zero_ξ {q : ℕ} (k : ℕ) (A : Finset (ZMod q)) :
    charEsymm k 0 A = (A.card.choose k : ℂ) := by
  unfold charEsymm
  simp [zmodChar_zero_left, Finset.card_powersetCard]

/-- Forward Plancherel identity on `ZMod q`: for any `s`-element subset `A`,
`q * ∑_{z} (X_z(A) - s.choose k / q) ^ 2 = ∑_{ξ ≠ 0} normSq (e_k(ξ, A))`. -/
private theorem mul_sum_sub_mean_sq_eq_sum_normSq_charEsymm {q s k : ℕ} [Fact (Nat.Prime q)]
    {A : Finset (ZMod q)} (hA : A.card = s) :
    (q : ℝ) * ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2 =
      ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, Complex.normSq (charEsymm k ξ A) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  -- Step 1: Complex Plancherel sum over all `ξ : ZMod q`.
  have hplanch_complex :
      (∑ ξ : ZMod q, (Complex.normSq (charEsymm k ξ A) : ℂ)) =
        (q : ℂ) * ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℂ) ^ 2) := by
    have hexpand : ∀ ξ : ZMod q,
        (Complex.normSq (charEsymm k ξ A) : ℂ) =
          ∑ z₁ : ZMod q, ∑ z₂ : ZMod q,
            (targetSumSubsetCount k z₁ A : ℂ) * (targetSumSubsetCount k z₂ A : ℂ) *
              zmodChar ξ (z₁ - z₂) := by
      intro ξ
      rw [← Complex.mul_conj, charEsymm_eq_fourier, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ ↦ ?_
      rw [map_mul, Complex.conj_natCast, star_zmodChar, sub_eq_add_neg, zmodChar_add_right]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ z₂ : ZMod q,
        (∑ ξ : ZMod q,
          (targetSumSubsetCount k z₁ A : ℂ) * (targetSumSubsetCount k z₂ A : ℂ) *
            zmodChar ξ (z₁ - z₂)) =
          if z₂ = z₁ then (q : ℂ) * ((targetSumSubsetCount k z₁ A : ℂ) ^ 2) else 0 := by
      intro z₂
      rw [← Finset.mul_sum, sum_zmodChar_left]
      by_cases hz : z₂ = z₁
      · subst hz
        simp
        ring
      · have hne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
        simp [hz, hne]
    simp [hinner]
  -- Step 2: Deduce the real Plancherel identity by injectivity of `ℝ → ℂ`.
  have hplanch_real :
      ∑ ξ : ZMod q, Complex.normSq (charEsymm k ξ A) =
        (q : ℝ) * ∑ z : ZMod q, (targetSumSubsetCount k z A : ℝ) ^ 2 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_pow] using hplanch_complex
  -- Step 3: Split off `ξ = 0` on the right and simplify the centered sum of squares on the left.
  have herase :
      Complex.normSq (charEsymm k 0 A) +
        ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0, Complex.normSq (charEsymm k ξ A) =
        ∑ ξ : ZMod q, Complex.normSq (charEsymm k ξ A) :=
    Finset.add_sum_erase Finset.univ (fun ξ ↦ Complex.normSq (charEsymm k ξ A))
      (Finset.mem_univ 0)
  have hξ0 : Complex.normSq (charEsymm k 0 A) = (s.choose k : ℝ) ^ 2 := by
    rw [charEsymm_zero_ξ, hA]
    have hcast : ((s.choose k : ℕ) : ℂ) = ((s.choose k : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.normSq_ofReal]
    ring
  have hsumX : ∑ z : ZMod q, (targetSumSubsetCount k z A : ℝ) = s.choose k := by
    rw [← Nat.cast_sum, sum_targetSumSubsetCount, hA]
  have hcenter :
      (q : ℝ) *
        ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2 =
        (q : ℝ) * (∑ z : ZMod q, (targetSumSubsetCount k z A : ℝ) ^ 2) -
          (s.choose k : ℝ) ^ 2 := by
    have hexp_sq :
        ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2 =
          (∑ z : ZMod q, (targetSumSubsetCount k z A : ℝ) ^ 2) -
            2 * ((s.choose k : ℝ) / (q : ℝ)) * (∑ z : ZMod q, (targetSumSubsetCount k z A : ℝ)) +
            (q : ℝ) * ((s.choose k : ℝ) / (q : ℝ)) ^ 2 := by
      have h1 : ∀ z : ZMod q,
          ((targetSumSubsetCount k z A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2 =
            (targetSumSubsetCount k z A : ℝ) ^ 2 -
              (2 * ((s.choose k : ℝ) / (q : ℝ)) * (targetSumSubsetCount k z A : ℝ)) +
              ((s.choose k : ℝ) / (q : ℝ)) ^ 2 := fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [ZMod.card q]
    rw [hexp_sq, hsumX]
    field_simp [hq_pos.ne']
    ring
  linarith

/-- Polynomial expansion on the unit circle:
`∏_{a ∈ A} (1 + ω * χ(ξ, a)) = ∑_{j < A.card + 1} ω ^ j * e_j(ξ, A)`. -/
private theorem prod_one_add_mul_zmodChar {q : ℕ}
    (ξ : ZMod q) (A : Finset (ZMod q)) (ω : ℂ) :
    ∏ a ∈ A, (1 + ω * zmodChar ξ a) =
      ∑ j ∈ Finset.range (A.card + 1), ω ^ j * charEsymm j ξ A := by
  rw [Finset.prod_one_add, A.powerset_card_biUnion,
    Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij A A)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  unfold charEsymm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hK).2]

/-- Orthogonality of `(s + 1)`-st roots of unity bounds a single coefficient `normSq (e_k(ξ, A))`
by the average of `∏_{a ∈ A} normSq (1 + η ^ r * χ(ξ, a))` over `r ∈ range (s + 1)`. -/
private theorem mul_normSq_charEsymm_le_sum_prod_normSq {q s k : ℕ}
    {A : Finset (ZMod q)} (hA : A.card = s) (hk : k ≤ s) (ξ : ZMod q) :
    ((s : ℝ) + 1) * Complex.normSq (charEsymm k ξ A) ≤
      ∑ r ∈ Finset.range (s + 1),
        ∏ a ∈ A, Complex.normSq
          (1 + (Complex.exp (2 * ↑Real.pi * Complex.I / ((s + 1 : ℕ) : ℂ))) ^ r *
            zmodChar ξ a) := by
  let m : ℕ := s + 1
  let η : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (m : ℂ))
  have hη : IsPrimitiveRoot η m := Complex.isPrimitiveRoot_exp m (Nat.succ_ne_zero s)
  -- Orthogonality of `η ^ (r * j₁) * conj (η ^ (r * j₂))` over `r ∈ range m`.
  have horth : ∀ j₁ ∈ Finset.range m, ∀ j₂ ∈ Finset.range m,
      (∑ r ∈ Finset.range m, (η ^ r) ^ j₁ * starRingEnd ℂ ((η ^ r) ^ j₂)) =
        if j₁ = j₂ then (m : ℂ) else 0 := by
    have hgt : ∀ {a b : ℕ}, b < a → a < m →
        (∑ r ∈ Finset.range m, (η ^ r) ^ a * starRingEnd ℂ ((η ^ r) ^ b)) = 0 := by
      intro a b hba ham
      have hterm : ∀ r : ℕ,
          (η ^ r) ^ a * starRingEnd ℂ ((η ^ r) ^ b) = (η ^ (a - b)) ^ r := by
        intro r
        have hsplit : a = (a - b) + b := (Nat.sub_add_cancel hba.le).symm
        conv_lhs => rw [hsplit, pow_add, mul_assoc]
        have hunit : (η ^ r) ^ b * starRingEnd ℂ ((η ^ r) ^ b) = 1 := by
          rw [Complex.mul_conj, Complex.ofReal_eq_one]
          simpa [η, pow_mul] using normSq_exp_two_pi_div_pow m (r * b)
        rw [hunit, mul_one, ← pow_mul, mul_comm, pow_mul]
      simp_rw [hterm]
      have hne1 : η ^ (a - b) ≠ 1 :=
        hη.pow_ne_one_of_pos_of_lt (Nat.sub_pos_of_lt hba).ne' (by omega)
      have hmul0 : (η ^ (a - b) - 1) * ∑ r ∈ Finset.range m, (η ^ (a - b)) ^ r = 0 := by
        rw [mul_comm, geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow,
          sub_self]
      exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)
    intro j₁ hj₁ j₂ hj₂
    have hj₁_lt : j₁ < m := Finset.mem_range.mp hj₁
    have hj₂_lt : j₂ < m := Finset.mem_range.mp hj₂
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt'
    · simp only [hlt.ne, ↓reduceIte]
      have hconj := congr_arg (starRingEnd ℂ) (hgt hlt hj₂_lt)
      rw [map_zero, map_sum] at hconj
      convert hconj using 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, starRingEnd_self_apply, mul_comm]
    · simp only [↓reduceIte]
      have h1 : ∀ r : ℕ, (η ^ r) ^ j₁ * starRingEnd ℂ ((η ^ r) ^ j₁) = 1 := by
        intro r
        rw [Complex.mul_conj, Complex.ofReal_eq_one]
        simpa [η, pow_mul] using normSq_exp_two_pi_div_pow m (r * j₁)
      simp_rw [h1]
      simp
    · simp only [hgt'.ne', ↓reduceIte]
      exact hgt hgt' hj₁_lt
  -- Discrete Parseval identity over `r ∈ range m`.
  have hparseval_complex :
      (∑ r ∈ Finset.range m,
        (Complex.normSq (∏ a ∈ A, (1 + η ^ r * zmodChar ξ a)) : ℂ)) =
        (m : ℂ) * ∑ j ∈ Finset.range m, (Complex.normSq (charEsymm j ξ A) : ℂ) := by
    have hexp : ∀ r : ℕ,
        (Complex.normSq (∏ a ∈ A, (1 + η ^ r * zmodChar ξ a)) : ℂ) =
          ∑ j₁ ∈ Finset.range m, ∑ j₂ ∈ Finset.range m,
            ((η ^ r) ^ j₁ * starRingEnd ℂ ((η ^ r) ^ j₂)) *
              (charEsymm j₁ ξ A * starRingEnd ℂ (charEsymm j₂ ξ A)) := by
      intro r
      rw [← Complex.mul_conj, prod_one_add_mul_zmodChar, hA]
      change (∑ j₁ ∈ Finset.range m, (η ^ r) ^ j₁ * charEsymm j₁ ξ A) *
          starRingEnd ℂ (∑ j₂ ∈ Finset.range m, (η ^ r) ^ j₂ * charEsymm j₂ ξ A) = _
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [map_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ j₂ ∈ Finset.range m,
        (∑ r ∈ Finset.range m,
          ((η ^ r) ^ j₁ * starRingEnd ℂ ((η ^ r) ^ j₂)) *
            (charEsymm j₁ ξ A * starRingEnd ℂ (charEsymm j₂ ξ A))) =
          if j₁ = j₂ then (m : ℂ) * (Complex.normSq (charEsymm j₁ ξ A) : ℂ) else 0 := by
      intro j₂ hj₂
      rw [← Finset.sum_mul, horth j₁ hj₁ j₂ hj₂]
      split_ifs with h12
      · subst h12; rw [Complex.mul_conj]
      · simp
    rw [Finset.sum_congr rfl hinner]
    simp [Finset.mem_range.mp hj₁]
  have hparseval_real :
      ∑ r ∈ Finset.range m, Complex.normSq (∏ a ∈ A, (1 + η ^ r * zmodChar ξ a)) =
        (m : ℝ) * ∑ j ∈ Finset.range m, Complex.normSq (charEsymm j ξ A) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] using
      hparseval_complex
  have hsingle :
      Complex.normSq (charEsymm k ξ A) ≤ ∑ j ∈ Finset.range m, Complex.normSq (charEsymm j ξ A) :=
    Finset.single_le_sum (f := fun j ↦ Complex.normSq (charEsymm j ξ A))
      (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_range.mpr (by omega))
  have hm_cast : ((s : ℝ) + 1) = (m : ℝ) := by simp [m]
  rw [hm_cast]
  calc
    (m : ℝ) * Complex.normSq (charEsymm k ξ A)
      ≤ (m : ℝ) * ∑ j ∈ Finset.range m, Complex.normSq (charEsymm j ξ A) := by gcongr
    _ = ∑ r ∈ Finset.range m, Complex.normSq (∏ a ∈ A, (1 + η ^ r * zmodChar ξ a)) :=
        hparseval_real.symm
    _ = ∑ r ∈ Finset.range m, ∏ a ∈ A, Complex.normSq (1 + η ^ r * zmodChar ξ a) :=
        Finset.sum_congr rfl fun r _ ↦ map_prod Complex.normSq (fun a ↦ 1 + η ^ r * zmodChar ξ a) A

/-- Average of `normSq (e_k(ξ, A))` over all `s`-subsets `A` of `ZMod q` is bounded by `2 ^ s`
for every nonzero frequency `ξ ≠ 0`. -/
private theorem sum_powersetCard_normSq_charEsymm_le {q s k : ℕ} [Fact (Nat.Prime q)]
    (hs : s ≤ q) (hk : k ≤ s) {ξ : ZMod q} (hξ : ξ ≠ 0) :
    ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s, Complex.normSq (charEsymm k ξ A) ≤
      (q.choose s : ℝ) * (2 : ℝ) ^ s := by
  let m : ℕ := s + 1
  let η : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / (m : ℂ))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by positivity
  -- For any unit complex number `ω`, `∑_{t : ZMod q} normSq(1 + ω * χ(ξ, t)) = 2 * q`.
  have hsum_weights : ∀ r : ℕ,
      (∑ t : ZMod q, Complex.normSq (1 + η ^ r * zmodChar ξ t)) = 2 * (q : ℝ) := by
    intro r
    have hpt : ∀ t : ZMod q,
        Complex.normSq (1 + η ^ r * zmodChar ξ t) = 2 + 2 * (η ^ r * zmodChar ξ t).re := by
      intro t
      have hu : Complex.normSq (η ^ r * zmodChar ξ t) = 1 := by
        rw [map_mul, normSq_exp_two_pi_div_pow, normSq_zmodChar, mul_one]
      rw [Complex.normSq_apply] at hu ⊢
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
      linarith
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hre0 : (∑ t : ZMod q, (η ^ r * zmodChar ξ t).re) = 0 := by
      rw [← Complex.re_sum, ← Finset.mul_sum, sum_zmodChar_right hξ, mul_zero, Complex.zero_re]
    rw [hre0]
    simp [ZMod.card q, mul_comm]
  -- Apply Maclaurin's inequality for each fixed `r`.
  have hmac : ∀ r : ℕ,
      (∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
        ∏ a ∈ A, Complex.normSq (1 + η ^ r * zmodChar ξ a)) ≤
        (q.choose s : ℝ) * (2 : ℝ) ^ s := by
    intro r
    have hcard_univ : (Finset.univ : Finset (ZMod q)).card = q := ZMod.card q
    have hineq := pow_card_mul_esymm_le_choose_mul_sum_pow
      (Finset.univ : Finset (ZMod q))
      (fun t ↦ Complex.normSq (1 + η ^ r * zmodChar ξ t))
      (fun _ _ ↦ Complex.normSq_nonneg _) s (by simpa [hcard_univ] using hs)
    rw [hcard_univ, hsum_weights r, mul_pow] at hineq
    have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ s := pow_pos hq_pos s
    rw [← mul_le_mul_iff_right₀ hqpow_pos]
    linarith
  -- Average over `r ∈ range (s + 1)`.
  rw [← mul_le_mul_iff_right₀ hs1_pos, Finset.mul_sum]
  calc
    ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
        ((s : ℝ) + 1) * Complex.normSq (charEsymm k ξ A)
      ≤ ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
          ∑ r ∈ Finset.range (s + 1),
            ∏ a ∈ A, Complex.normSq (1 + η ^ r * zmodChar ξ a) := by
        refine Finset.sum_le_sum fun A hA ↦
          mul_normSq_charEsymm_le_sum_prod_normSq (Finset.mem_powersetCard.mp hA).2 hk ξ
    _ = ∑ r ∈ Finset.range (s + 1),
          ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
            ∏ a ∈ A, Complex.normSq (1 + η ^ r * zmodChar ξ a) := Finset.sum_comm
    _ ≤ ∑ _r ∈ Finset.range (s + 1), (q.choose s : ℝ) * (2 : ℝ) ^ s :=
        Finset.sum_le_sum fun r _ ↦ hmac r
    _ = ((s : ℝ) + 1) * ((q.choose s : ℝ) * (2 : ℝ) ^ s) := by
        simp [nsmul_eq_mul]

/-- Total centered second moment bound over all residues `z ∈ ZMod q` and all `s`-subsets `A`:
`∑_{A ∈ powersetCard s univ} ∑_{z : ZMod q} (X_z(A) - s.choose k / q) ^ 2 ≤ q.choose s * 2 ^ s`.
-/
private theorem sum_powersetCard_sum_sub_mean_sq_le {q s k : ℕ} [Fact (Nat.Prime q)]
    (hs : s ≤ q) (hk : k ≤ s) :
    ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
      ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2 ≤
        (q.choose s : ℝ) * (2 : ℝ) ^ s := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  rw [← mul_le_mul_iff_right₀ hq_pos, Finset.mul_sum]
  have hplanch :
      ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
        (q : ℝ) *
          ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2 =
        ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
            Complex.normSq (charEsymm k ξ A) := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA ↦
      mul_sum_sub_mean_sq_eq_sum_normSq_charEsymm (Finset.mem_powersetCard.mp hA).2
  rw [hplanch]
  calc
    ∑ ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
          Complex.normSq (charEsymm k ξ A)
      ≤ ∑ _ξ ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          (q.choose s : ℝ) * (2 : ℝ) ^ s :=
        Finset.sum_le_sum fun ξ hξ ↦
          sum_powersetCard_normSq_charEsymm_le hs hk (Finset.ne_of_mem_erase hξ)
    _ = (((Finset.univ : Finset (ZMod q)).erase 0).card : ℝ) *
          ((q.choose s : ℝ) * (2 : ℝ) ^ s) := by simp [nsmul_eq_mul]
    _ ≤ (q : ℝ) * ((q.choose s : ℝ) * (2 : ℝ) ^ s) := by
        have hle : ((Finset.univ : Finset (ZMod q)).erase 0).card ≤ q :=
          Finset.card_erase_le.trans_eq (by simp [ZMod.card q])
        gcongr

/-- Variance upper bound for `X_z` under `uniformSubsetsMeasure q s`: for prime `q`, `1 ≤ k < q`,
and `k ≤ s ≤ q`, `q * Var[X_z] ≤ 2 ^ s`. -/
theorem integral_sub_mean_sq_targetSumSubsetCount_le {q s k : ℕ} [Fact (Nat.Prime q)]
    (hk1 : 1 ≤ k) (hkq : k < q) (hks : k ≤ s) (hs : s ≤ q) (z : ZMod q) :
    (q : ℝ) *
      (∫ A, ((targetSumSubsetCount k z A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2
        ∂(uniformSubsetsMeasure q s)) ≤
      (2 : ℝ) ^ s := by
  have hchoose_pos : (0 : ℝ) < q.choose s := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have hall : ∀ w : ZMod q,
      (∫ A, ((targetSumSubsetCount k w A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2
        ∂(uniformSubsetsMeasure q s)) =
      (∫ A, ((targetSumSubsetCount k 0 A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2
        ∂(uniformSubsetsMeasure q s)) := fun w ↦ by
    rw [integral_uniformSubsetsMeasure, integral_uniformSubsetsMeasure,
      sum_powersetCard_targetSumSubsetCount_congr hk1 hkq w
        (fun n : ℕ ↦ ((n : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2)]
  rw [hall z]
  have hsum :
      (q : ℝ) *
        (∫ A, ((targetSumSubsetCount k 0 A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2
          ∂(uniformSubsetsMeasure q s)) =
        ∑ w : ZMod q,
          (∫ A, ((targetSumSubsetCount k w A : ℝ) - (s.choose k : ℝ) / (q : ℝ)) ^ 2
            ∂(uniformSubsetsMeasure q s)) := by
    simp [hall, ZMod.card q]
  rw [hsum]
  simp_rw [integral_uniformSubsetsMeasure, ← Finset.sum_div]
  rw [Finset.sum_comm, div_le_iff₀ hchoose_pos]
  simpa [mul_comm] using sum_powersetCard_sum_sub_mean_sq_le (q := q) hs hks

/-- Second-moment probability bound for a single residue `z ∈ ZMod q`: when `q` is prime,
`1 ≤ k < q`, and `k ≤ s ≤ q`, `Pr[X_z = 0] ≤ (q * 2 ^ s) / (s.choose k) ^ 2`. -/
theorem measureReal_targetSumSubsetCount_eq_zero_le {q s k : ℕ} [Fact (Nat.Prime q)]
    (hk1 : 1 ≤ k) (hkq : k < q) (hks : k ≤ s) (hs : s ≤ q) (z : ZMod q) :
    (uniformSubsetsMeasure q s).real {A | targetSumSubsetCount k z A = 0} ≤
      ((q : ℝ) * (2 : ℝ) ^ s) / ((s.choose k : ℝ) ^ 2) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hchoose_s_pos : (0 : ℝ) < q.choose s := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have hchoose_k_pos : (0 : ℝ) < s.choose k := Nat.cast_pos.mpr (Nat.choose_pos hks)
  let μ : ℝ := (s.choose k : ℝ) / (q : ℝ)
  have hvar := integral_sub_mean_sq_targetSumSubsetCount_le hk1 hkq hks hs z
  rw [integral_uniformSubsetsMeasure] at hvar
  rw [measureReal_uniformOn_powersetCard]
  let Z := ((Finset.univ : Finset (ZMod q)).powersetCard s).filter
    (fun A ↦ targetSumSubsetCount k z A = 0)
  have hsum_le : (Z.card : ℝ) * μ ^ 2 ≤
      ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
        ((targetSumSubsetCount k z A : ℝ) - μ) ^ 2 := by
    calc
      (Z.card : ℝ) * μ ^ 2 = ∑ _A ∈ Z, μ ^ 2 := by simp [nsmul_eq_mul]
      _ = ∑ A ∈ Z, ((targetSumSubsetCount k z A : ℝ) - μ) ^ 2 :=
          Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]; ring
      _ ≤ ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
            ((targetSumSubsetCount k z A : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ sq_nonneg _)
  rw [div_le_div_iff₀ hchoose_s_pos (sq_pos_of_pos hchoose_k_pos)]
  have hvar' :
      (q : ℝ) * ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
          ((targetSumSubsetCount k z A : ℝ) - μ) ^ 2 ≤
        (2 : ℝ) ^ s * (q.choose s : ℝ) := by
    rwa [mul_div_assoc', div_le_iff₀ hchoose_s_pos] at hvar
  have hid :
      (Z.card : ℝ) * (s.choose k : ℝ) ^ 2 = (q : ℝ) * ((q : ℝ) * ((Z.card : ℝ) * μ ^ 2)) := by
    dsimp [μ]
    field_simp [hq_pos.ne']
  nlinarith [mul_le_mul_of_nonneg_left hsum_le hq_pos.le, mul_le_mul_of_nonneg_left hvar' hq_pos.le]

/-! ### Central binomial and exponential-logarithmic bounds -/

/-- Elementary lower bound `16 ^ k ≤ 4 * k * ((2 * k).choose k) ^ 2` for all `1 ≤ k`. -/
private theorem sixteen_pow_le_four_mul_centralBinom_sq :
    ∀ {k : ℕ}, 1 ≤ k → 16 ^ k ≤ 4 * k * ((2 * k).choose k) ^ 2 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hrec : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      have h1 : (2 * k + 2) * (2 * k + 1).choose k = (2 * k + 2).choose (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq (2 * k + 1) k
      have h2 : (2 * k + 1) * (2 * k).choose k = (2 * k + 1).choose (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq (2 * k) k
      have hsymm : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
        have hsub : 2 * k + 1 - (k + 1) = k := by omega
        rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1), hsub]
      have hmul :
          ((2 * (k + 1)).choose (k + 1) * (k + 1)) * (k + 1) =
            (2 * (2 * k + 1) * (2 * k).choose k) * (k + 1) := by
        calc
          ((2 * (k + 1)).choose (k + 1) * (k + 1)) * (k + 1)
            = ((2 * k + 2) * (2 * k + 1).choose k) * (k + 1) := by
              have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
              rw [h2k, ← h1]
          _ = (2 * k + 2) * ((2 * k + 1).choose (k + 1) * (k + 1)) := by rw [hsymm, mul_assoc]
          _ = 2 * (k + 1) * ((2 * k + 1) * (2 * k).choose k) := by rw [← h2]; ring
          _ = (2 * (2 * k + 1) * (2 * k).choose k) * (k + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hmul
    have hpos : 0 < k * (k + 1) := Nat.mul_pos (by omega) (Nat.succ_pos k)
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      k * (k + 1) * 16 ^ (k + 1)
        = 16 * k * (k + 1) * 16 ^ k := by ring
      _ ≤ 4 * (2 * k + 1) ^ 2 * 16 ^ k :=
          Nat.mul_le_mul_right (16 ^ k) (by nlinarith)
      _ ≤ 4 * (2 * k + 1) ^ 2 * (4 * k * ((2 * k).choose k) ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 4 * k * ((2 * (2 * k + 1) * (2 * k).choose k) ^ 2) := by ring
      _ = 4 * k * (((2 * (k + 1)).choose (k + 1) * (k + 1)) ^ 2) := by rw [← hrec]
      _ = k * (k + 1) * (4 * (k + 1) * ((2 * (k + 1)).choose (k + 1)) ^ 2) := by ring

private theorem two_mul_le_two_pow : ∀ {k : ℕ}, 1 ≤ k → 2 * k ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    calc
      2 * (k + 1) ≤ 2 * (2 * k) := by omega
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

/-! ### Sumset coverage probability bounds -/

/-- Integer-parameter upper bound on the probability that the `k`-distinct-element subset sums of a
uniformly random `(2 * k)`-element subset of `ZMod q` fail to cover `ZMod q`. -/
theorem measureReal_distinctSubsetSums_ne_univ_le {q k : ℕ} [Fact (Nat.Prime q)]
    (hk : 1 ≤ k) (hs : 2 * k ≤ q) :
    (uniformSubsetsMeasure q (2 * k)).real {A | distinctSubsetSums k A ≠ Finset.univ} ≤
      (4 * (k : ℝ) * (q : ℝ) ^ 2) / (4 : ℝ) ^ k := by
  let s : ℕ := 2 * k
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hks : k ≤ s := by omega
  have hchoose_s_pos : (0 : ℝ) < q.choose s := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have hcentral_pos : (0 : ℝ) < (2 * k).choose k :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  let μ : ℝ := ((2 * k).choose k : ℝ) / (q : ℝ)
  have hμ_pos : 0 < μ := div_pos hcentral_pos hq_pos
  -- Pointwise second-moment inequality: if `distinctSubsetSums k A ≠ univ`, some `X_z(A) = 0`.
  have hbad_le : ∀ A ∈ ((Finset.univ : Finset (ZMod q)).powersetCard s).filter
      (fun A ↦ distinctSubsetSums k A ≠ Finset.univ),
      μ ^ 2 ≤
        ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℝ) - μ) ^ 2 := by
    intro A hA
    have hne : distinctSubsetSums k A ≠ Finset.univ := (Finset.mem_filter.mp hA).2
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ZMod q, z₀ ∉ distinctSubsetSums k A := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_iff_forall.mpr hall)
    have hX0 : targetSumSubsetCount k z₀ A = 0 := targetSumSubsetCount_eq_zero_iff.mpr hz₀
    calc
      μ ^ 2 = ((targetSumSubsetCount k z₀ A : ℝ) - μ) ^ 2 := by rw [hX0]; ring
      _ ≤ ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℝ) - μ) ^ 2 :=
        Finset.single_le_sum (f := fun z ↦ ((targetSumSubsetCount k z A : ℝ) - μ) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ z₀)
  -- Sum over all failing `A` and apply the Plancherel + Maclaurin second-moment bound.
  let Bad := ((Finset.univ : Finset (ZMod q)).powersetCard s).filter
    (fun A ↦ distinctSubsetSums k A ≠ Finset.univ)
  have hcard_bad :
      (Bad.card : ℝ) * μ ^ 2 ≤ (q.choose s : ℝ) * (2 : ℝ) ^ s := by
    calc
      (Bad.card : ℝ) * μ ^ 2
        = ∑ _A ∈ Bad, μ ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ A ∈ Bad, ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum hbad_le
      _ ≤ ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard s,
            ∑ z : ZMod q, ((targetSumSubsetCount k z A : ℝ) - μ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ ≤ (q.choose s : ℝ) * (2 : ℝ) ^ s :=
          sum_powersetCard_sum_sub_mean_sq_le hs hks
  -- Divide by `q.choose s * μ ^ 2` and apply `16 ^ k ≤ 4 * k * ((2 * k).choose k) ^ 2`.
  rw [measureReal_uniformOn_powersetCard]
  have hprob_le :
      (Bad.card : ℝ) / (q.choose s : ℝ) ≤
        ((q : ℝ) ^ 2 * (4 : ℝ) ^ k) / (((2 * k).choose k : ℝ) ^ 2) := by
    have h2s : ((2 : ℝ) ^ s) = (4 : ℝ) ^ k := by dsimp [s]; rw [pow_mul]; norm_num
    rw [div_le_iff₀ hchoose_s_pos]
    have hμ_sq_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
    rw [← mul_le_mul_iff_left₀ hμ_sq_pos]
    have hrhs :
        (((q : ℝ) ^ 2 * (4 : ℝ) ^ k) / (((2 * k).choose k : ℝ) ^ 2) * (q.choose s : ℝ)) *
          μ ^ 2 = (q.choose s : ℝ) * (2 : ℝ) ^ s := by
      dsimp [μ]; rw [h2s]; field_simp [hq_pos.ne', hcentral_pos.ne']
    linarith
  have hbinom : (16 : ℝ) ^ k ≤ 4 * (k : ℝ) * (((2 * k).choose k : ℝ) ^ 2) := by
    exact_mod_cast sixteen_pow_le_four_mul_centralBinom_sq hk
  have h16 : (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  calc
    (Bad.card : ℝ) / (q.choose s : ℝ)
      ≤ ((q : ℝ) ^ 2 * (4 : ℝ) ^ k) / (((2 * k).choose k : ℝ) ^ 2) := hprob_le
    _ ≤ (4 * (k : ℝ) * (q : ℝ) ^ 2) / (4 : ℝ) ^ k := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hcentral_pos) h4k_pos]
        nlinarith [hbinom, h16]

/-- Integer-parameter upper bound on the probability that the `k`-fold sumset `k • A` of a
uniformly random `(2 * k)`-element subset `A` of `ZMod q` fails to cover `ZMod q`. -/
theorem measureReal_nsmul_sumset_ne_univ_le {q k : ℕ} [Fact (Nat.Prime q)]
    (hk : 1 ≤ k) (hs : 2 * k ≤ q) :
    (uniformSubsetsMeasure q (2 * k)).real {A | k • A ≠ Finset.univ} ≤
      (4 * (k : ℝ) * (q : ℝ) ^ 2) / (4 : ℝ) ^ k := by
  refine (MeasureTheory.measureReal_mono ?_).trans
    (measureReal_distinctSubsetSums_ne_univ_le hk hs)
  intro A hA hdist
  exact hA (eq_univ_of_distinctSubsetSums_eq_univ hdist)

/-- Real-parameter upper bound on the probability that sums of `⌈b * log₂ q⌉₊` *distinct* elements
of a uniformly random `(2 * ⌈b * log₂ q⌉₊)`-element subset of `ZMod q` fail to cover `ZMod q`. -/
theorem measureReal_distinctSubsetSums_ceil_ne_univ_le {q : ℕ} [Fact (Nat.Prime q)] {b : ℝ}
    (hb : 0 ≤ b) (hs : 2 * ⌈b * Real.logb 2 (q : ℝ)⌉₊ ≤ q) :
    (uniformSubsetsMeasure q (2 * ⌈b * Real.logb 2 (q : ℝ)⌉₊)).real
      {A | distinctSubsetSums ⌈b * Real.logb 2 (q : ℝ)⌉₊ A ≠ Finset.univ} ≤
      (2 * b * Real.logb 2 (q : ℝ) + 3) / (q : ℝ) ^ (b - 2) := by
  have hq_prime : Nat.Prime q := Fact.out
  have hq_ge2 : (2 : ℝ) ≤ q := by exact_mod_cast hq_prime.two_le
  have hq_pos : (0 : ℝ) < q := by positivity
  rcases hb.eq_or_lt with rfl | hb_pos
  · -- Boundary case `b = 0`: `s = 0 ≤ q`, probability is at most `1`, while `3 * q ^ 2 ≥ 12`.
    simp only [zero_mul, Nat.ceil_zero, mul_zero, zero_sub, zero_add]
    have : MeasureTheory.IsProbabilityMeasure (uniformSubsetsMeasure q 0) :=
      isProbabilityMeasure_uniformSubsetsMeasure (Nat.zero_le q)
    have hle1 :
        (uniformSubsetsMeasure q 0).real {A | distinctSubsetSums 0 A ≠ Finset.univ} ≤ 1 := by
      calc
        (uniformSubsetsMeasure q 0).real {A | distinctSubsetSums 0 A ≠ Finset.univ}
          ≤ (uniformSubsetsMeasure q 0).real Set.univ :=
            MeasureTheory.measureReal_mono (Set.subset_univ _)
        _ = 1 := MeasureTheory.probReal_univ
    have hrpow : (q : ℝ) ^ (-2 : ℝ) = ((q : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hq_pos.le, Real.rpow_two]
    rw [hrpow, div_inv_eq_mul]
    nlinarith
  · -- Main case `0 < b`: `k = ⌈b * log₂ q⌉₊ ≥ 1`.
    let x : ℝ := b * Real.logb 2 (q : ℝ)
    let k : ℕ := ⌈x⌉₊
    have hlog_pos : 0 < Real.logb 2 (q : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast hq_prime.one_lt)
    have hx_pos : 0 < x := mul_pos hb_pos hlog_pos
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
    have hstep1 := measureReal_distinctSubsetSums_ne_univ_le (q := q) hk_pos hs
    have hqb_le_2k : (q : ℝ) ^ b ≤ (2 : ℝ) ^ k := by
      have hqb_eq : (2 : ℝ) ^ x = (q : ℝ) ^ b := by
        dsimp [x]
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hq_pos]
      rw [← hqb_eq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil x)
    have h4k_le : 4 * (k : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
      have h2k : (2 * k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast two_mul_le_two_pow hk_pos
      linarith
    have h4pow : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hqb_pos : 0 < (q : ℝ) ^ b := Real.rpow_pos_of_pos hq_pos b
    have hq_sub : (q : ℝ) ^ (b - 2) = (q : ℝ) ^ b / (q : ℝ) ^ 2 := by
      rw [Real.rpow_sub hq_pos, Real.rpow_two]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine hstep1.trans ?_
    calc
      (4 * (k : ℝ) * (q : ℝ) ^ 2) / (4 : ℝ) ^ k
        = ((4 * (k : ℝ)) / (2 : ℝ) ^ k) * ((q : ℝ) ^ 2 / (2 : ℝ) ^ k) := by rw [h4pow]; ring
      _ ≤ 2 * ((q : ℝ) ^ 2 / (q : ℝ) ^ b) := by
          have h1 : (4 * (k : ℝ)) / (2 : ℝ) ^ k ≤ 2 := (div_le_iff₀ h2k_pos).mpr h4k_le
          have h2 : (q : ℝ) ^ 2 / (2 : ℝ) ^ k ≤ (q : ℝ) ^ 2 / (q : ℝ) ^ b :=
            div_le_div_of_nonneg_left (sq_nonneg _) hqb_pos hqb_le_2k
          exact mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = 2 / (q : ℝ) ^ (b - 2) := by rw [hq_sub]; field_simp [hq_pos.ne', hqb_pos.ne']
      _ ≤ (2 * b * Real.logb 2 (q : ℝ) + 3) / (q : ℝ) ^ (b - 2) :=
          div_le_div_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hq_pos (b - 2)).le

/-- Probability bound that the `⌈b * log₂ q⌉₊`-fold sumset of a uniformly random subset of `ZMod q`
of size `2 * ⌈b * log₂ q⌉₊` fails to cover `ZMod q`. -/
theorem measureReal_sumset_ne_univ_le {q : ℕ} [Fact (Nat.Prime q)] {b : ℝ}
    (hb : 0 ≤ b) (hs : 2 * ⌈b * Real.logb 2 (q : ℝ)⌉₊ ≤ q) :
    (uniformSubsetsMeasure q (2 * ⌈b * Real.logb 2 (q : ℝ)⌉₊)).real
      {A | ⌈b * Real.logb 2 (q : ℝ)⌉₊ • A ≠ Finset.univ} ≤
      (2 * b * Real.logb 2 (q : ℝ) + 3) / (q : ℝ) ^ (b - 2) := by
  refine (MeasureTheory.measureReal_mono ?_).trans
    (measureReal_distinctSubsetSums_ceil_ne_univ_le hb hs)
  intro A hA hdist
  exact hA (eq_univ_of_distinctSubsetSums_eq_univ hdist)

/-! ### Genuine `ZMod q` counterexamples documenting omitted hypotheses and intermediate typos -/

/-- Without `2 * ⌈b * log₂ q⌉₊ ≤ q`, at `q = 2` and `b = 2` (`2 * ⌈2 * log₂ 2⌉₊ = 4 > 2`), no
subset of `ZMod 2` of size `2 * ⌈b * log₂ q⌉₊` exists, so `uniformSubsetsMeasure` is not a
probability measure. -/
theorem counterexample_powersetCard_empty_q2 :
    Nat.Prime 2 ∧ (0 : ℝ) < 2 ∧
      (Finset.univ : Finset (ZMod 2)).powersetCard (2 * ⌈(2 : ℝ) * Real.logb 2 (2 : ℝ)⌉₊) = ∅ ∧
      ¬ MeasureTheory.IsProbabilityMeasure
          (uniformSubsetsMeasure 2 (2 * ⌈(2 : ℝ) * Real.logb 2 (2 : ℝ)⌉₊)) := by
  have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  have hceil : 2 * ⌈(2 : ℝ) * Real.logb 2 (2 : ℝ)⌉₊ = 4 := by rw [hlog]; norm_num
  have hempty : (Finset.univ : Finset (ZMod 2)).powersetCard 4 = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simp [ZMod.card 2]
  refine ⟨Nat.prime_two, by norm_num, hceil ▸ hempty, ?_⟩
  rw [hceil]
  intro hprob
  have h1 := hprob.measure_univ
  rw [uniformSubsetsMeasure_def, hempty, Finset.coe_empty,
    ProbabilityTheory.uniformOn_empty_meas] at h1
  simp at h1

/-- Without `2 * ⌈b * log₂ q⌉₊ ≤ q`, at the odd prime `q = 7` and `b = 2`
(`2 * ⌈2 * log₂ 7⌉₊ = 12 > 7`), the family of subsets of `ZMod 7` of size `2 * ⌈2 * log₂ 7⌉₊` is
likewise empty. -/
theorem counterexample_powersetCard_empty_q7 :
    Nat.Prime 7 ∧ (0 : ℝ) < 2 ∧
      (Finset.univ : Finset (ZMod 7)).powersetCard (2 * ⌈(2 : ℝ) * Real.logb 2 (7 : ℝ)⌉₊) = ∅ := by
  have hgt : ((5 : ℕ) : ℝ) < (2 : ℝ) * Real.logb 2 (7 : ℝ) := by
    have h32_49 : (2 : ℝ) ^ (5 : ℝ) < (7 : ℝ) ^ (2 : ℝ) := by norm_num
    have hlog := (Real.logb_lt_logb_iff (b := 2) (by norm_num) (by positivity) (by positivity)).mpr
      h32_49
    rw [Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hlog
    norm_num
    linarith
  have hceil_gt : 5 < ⌈(2 : ℝ) * Real.logb 2 (7 : ℝ)⌉₊ := Nat.lt_ceil.mpr hgt
  refine ⟨by decide, by norm_num, ?_⟩
  rw [Finset.powersetCard_eq_empty, Finset.card_univ, ZMod.card 7]
  omega

/-- On `ZMod 5` with `k = 2`, `s = 4`, `z = 0`, and `j = 0`, the disjoint-pair correlation sum
`Δ_0 = ∑_{|K ∩ L| = 0, K, L ∈ N_0^2} Pr[K ⊆ A ∧ L ⊆ A]` equals `2 / 5` while `E[X_0] = 6 / 5`, so
`Δ_0 / E[X_0] ^ 2 = 5 / 18 > 1 / 15 = k.choose (k / 2) / (q * (2 * k).choose k)`, refuting the
inverted-`q` intermediate inequality on `ZMod 5`. -/
theorem counterexample_delta_ratio_zmod5 :
    let Δ₀ : ℝ :=
      ∑ K ∈ targetSumSubsets 5 2 0, ∑ L ∈ targetSumSubsets 5 2 0,
        if (K ∩ L).card = 0 then (uniformSubsetsMeasure 5 4).real {A | K ⊆ A ∧ L ⊆ A} else 0
    let μ : ℝ := (Nat.choose 4 2 : ℝ) / (5 : ℝ)
    ((Nat.choose 2 1 : ℝ) / (5 * (Nat.choose 4 2 : ℝ))) < Δ₀ / μ ^ 2 := by
  intro Δ₀ μ
  have hDelta : Δ₀ = 2 / 5 := by
    dsimp [Δ₀]
    simp_rw [measureReal_uniformOn_powersetCard]
    have hcard :
        ∑ K ∈ targetSumSubsets 5 2 0, ∑ L ∈ targetSumSubsets 5 2 0,
          (if (K ∩ L).card = 0 then
            ((((Finset.univ : Finset (ZMod 5)).powersetCard 4).filter
              (fun A ↦ K ⊆ A ∧ L ⊆ A)).card : ℝ) / (Nat.choose 5 4 : ℝ)
          else 0) =
        ((∑ K ∈ targetSumSubsets 5 2 0, ∑ L ∈ targetSumSubsets 5 2 0,
          if (K ∩ L).card = 0 then
            (((Finset.univ : Finset (ZMod 5)).powersetCard 4).filter
              (fun A ↦ K ⊆ A ∧ L ⊆ A)).card
          else 0 : ℕ) : ℝ) / (Nat.choose 5 4 : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      split_ifs <;> simp
    rw [hcard]
    have hnum :
        (∑ K ∈ targetSumSubsets 5 2 0, ∑ L ∈ targetSumSubsets 5 2 0,
          if (K ∩ L).card = 0 then
            (((Finset.univ : Finset (ZMod 5)).powersetCard 4).filter
              (fun A ↦ K ⊆ A ∧ L ⊆ A)).card
          else 0) = 2 := by decide
    have hden : Nat.choose 5 4 = 5 := by decide
    rw [hnum, hden]
    norm_num
  have hμ : μ = 6 / 5 := by
    dsimp [μ]
    have hc : Nat.choose 4 2 = 6 := by decide
    rw [hc]
    norm_num
  have hc21 : Nat.choose 2 1 = 2 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  rw [hDelta, hμ, hc21, hc42]
  norm_num

end Papers.arxiv_2411_13767

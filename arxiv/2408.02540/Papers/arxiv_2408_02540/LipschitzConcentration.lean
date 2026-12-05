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

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2408_02540.Preliminaries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Exponential Concentration for Lipschitz Functions on the Boolean Cube

This module formalizes Section 3 of Jonathan Root and Mark Kon,
*Classifying the Concentration of the Boolean Cube for Dependent Distributions*
(`arXiv:2408.02540`), establishing Talagrand-type exponential concentration inequalities for the
Hamming distance to arbitrary nonempty subsets of `{0, 1}^n` under dependent distributions with
uniformly bounded conditional bit probabilities, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02540.hammingSetDist`: Hamming distance from a point `x : Fin n → Bool`
  to a subset `A : Set (Fin n → Bool)`, with `_def`, nonnegativity, vanishing on members, finite
  infimum formula (`hammingSetDist_eq_inf'`), and 1-Lipschitz property
  (`abs_hammingSetDist_sub_le`).
* `Papers.arxiv_2408_02540.sliceFalse` and `Papers.arxiv_2408_02540.sliceTrue`: codimension-1
  slices of `A ⊆ (Fin (n + 1) → Bool)` along the last coordinate, with `_def`, `@[simp]`
  membership characterizations, slice nonemptiness (`nonempty_sliceFalse_or_sliceTrue`), recursive
  Hamming distance identities (`hammingSetDist_snoc_false_both`,
  `hammingSetDist_snoc_false_left_empty`, `hammingSetDist_snoc_false_right_empty`,
  `hammingSetDist_snoc_true_both`, `hammingSetDist_snoc_true_left_empty`,
  `hammingSetDist_snoc_true_right_empty`), and measure decomposition
  (`measureReal_le_add_slice`).
* `Papers.arxiv_2408_02540.min_inv_add_min_inv_le`,
  `Papers.arxiv_2408_02540.half_add_cosh_half_le_exp_sq_div_four`, and
  `Papers.arxiv_2408_02540.two_add_exp_add_exp_neg_pow_le`: algebraic and hyperbolic-exponential
  bounds from the inductive step.
* `Papers.arxiv_2408_02540.measureReal_mul_integral_exp_hammingSetDist_le` and
  `Papers.arxiv_2408_02540.integral_exp_hammingSetDist_le`: cleared-denominator and exact
  division forms of the Section 3 exponential concentration theorem for `hammingSetDist`.
* `Papers.arxiv_2408_02540.exists_nontrivial_dependent_cube_witness`: explicit non-product
  probability measure on `Fin 3 → Bool` satisfying all hypotheses of the theorem and witnessing
  strict exponential concentration bounds.

## Source correspondence

* Section 3, set distance and 1-Lipschitz property: `hammingSetDist`,
  `abs_hammingSetDist_sub_le`.
* Section 3, slice decomposition and recursive distance identities: `sliceFalse`, `sliceTrue`,
  `measureReal_le_add_slice`, `hammingSetDist_snoc_false_both`,
  `hammingSetDist_snoc_false_left_empty`, `hammingSetDist_snoc_false_right_empty`,
  `hammingSetDist_snoc_true_both`, `hammingSetDist_snoc_true_left_empty`,
  `hammingSetDist_snoc_true_right_empty`.
* Section 3, inductive optimization and hyperbolic-exponential estimates:
  `min_inv_add_min_inv_le`, `half_add_cosh_half_le_exp_sq_div_four`,
  `two_add_exp_add_exp_neg_pow_le`.
* Section 3, main theorem: `measureReal_mul_integral_exp_hammingSetDist_le`,
  `integral_exp_hammingSetDist_le`.

## Formalization Notes

None in Section 3.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2408_02540

/-! ### Hamming distance to a subset of the Boolean cube -/

/-- Hamming distance from a point `x : Fin n → Bool` to a subset `A : Set (Fin n → Bool)`. -/
@[expose]
def hammingSetDist {n : ℕ} (x : Fin n → Bool) (A : Set (Fin n → Bool)) : ℝ :=
  Metric.infDist (Hamming.toHamming x) (Hamming.toHamming '' A)

/-- Definitional unfolding of `hammingSetDist`. -/
theorem hammingSetDist_def {n : ℕ} (x : Fin n → Bool) (A : Set (Fin n → Bool)) :
    hammingSetDist x A = Metric.infDist (Hamming.toHamming x) (Hamming.toHamming '' A) :=
  rfl

/-- The Hamming distance to a subset is always nonnegative. -/
theorem hammingSetDist_nonneg {n : ℕ} (x : Fin n → Bool) (A : Set (Fin n → Bool)) :
    0 ≤ hammingSetDist x A :=
  Metric.infDist_nonneg

/-- The Hamming distance from a point to a subset containing it is zero. -/
@[simp]
theorem hammingSetDist_of_mem {n : ℕ} {x : Fin n → Bool} {A : Set (Fin n → Bool)} (hx : x ∈ A) :
    hammingSetDist x A = 0 :=
  Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hx)

/-- On a nonempty finite subset `s : Finset (Fin n → Bool)`, `hammingSetDist x s` equals the
minimum of `hammingDist x y` over `y ∈ s` cast to `ℝ`. -/
theorem hammingSetDist_eq_inf' {n : ℕ} (x : Fin n → Bool)
    (s : Finset (Fin n → Bool)) (hs : s.Nonempty) :
    hammingSetDist x (s : Set (Fin n → Bool)) =
      ((s.inf' hs (fun y ↦ hammingDist x y) : ℕ) : ℝ) := by
  obtain ⟨y₀, hy₀, hmin⟩ := s.exists_mem_eq_inf' hs (fun y ↦ hammingDist x y)
  refine le_antisymm ?_ ?_
  · rw [hammingSetDist_def]
    calc
      Metric.infDist (Hamming.toHamming x) (Hamming.toHamming '' (s : Set (Fin n → Bool)))
        ≤ dist (Hamming.toHamming x) (Hamming.toHamming y₀) :=
          Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hy₀)
      _ = ((s.inf' hs (fun y ↦ hammingDist x y) : ℕ) : ℝ) := by
          rw [Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming, Hamming.ofHamming_toHamming,
            hmin]
  · rw [hammingSetDist_def, Metric.le_infDist (hs.to_set.image _)]
    rintro _ ⟨y, hy, rfl⟩
    rw [Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming, Hamming.ofHamming_toHamming]
    exact Nat.cast_le.mpr (Finset.inf'_le (fun z ↦ hammingDist x z) hy)

/-- The distance function `x ↦ hammingSetDist x A` is 1-Lipschitz with respect to Hamming
distance. -/
theorem abs_hammingSetDist_sub_le {n : ℕ} (x y : Fin n → Bool) (A : Set (Fin n → Bool)) :
    |hammingSetDist x A - hammingSetDist y A| ≤ (hammingDist x y : ℝ) := by
  have hxy : hammingSetDist x A - hammingSetDist y A ≤ (hammingDist x y : ℝ) := by
    rw [hammingSetDist_def, hammingSetDist_def]
    have h1 := Metric.infDist_le_infDist_add_dist (x := Hamming.toHamming x)
      (y := Hamming.toHamming y) (s := Hamming.toHamming '' A)
    rw [Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming, Hamming.ofHamming_toHamming] at h1
    linarith
  have hyx : hammingSetDist y A - hammingSetDist x A ≤ (hammingDist x y : ℝ) := by
    rw [hammingSetDist_def, hammingSetDist_def, hammingDist_comm x y]
    have h2 := Metric.infDist_le_infDist_add_dist (x := Hamming.toHamming y)
      (y := Hamming.toHamming x) (s := Hamming.toHamming '' A)
    rw [Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming, Hamming.ofHamming_toHamming] at h2
    linarith
  exact abs_sub_le_iff.mpr ⟨hxy, hyx⟩

/-! ### Codimension-1 slices and recursive distance formulas -/

/-- The slice of `A : Set (Fin (n + 1) → Bool)` consisting of prefixes whose `false`-extension
lies in `A`. -/
@[expose]
def sliceFalse {n : ℕ} (A : Set (Fin (n + 1) → Bool)) : Set (Fin n → Bool) :=
  {x' | Fin.snoc x' false ∈ A}

/-- The slice of `A : Set (Fin (n + 1) → Bool)` consisting of prefixes whose `true`-extension
lies in `A`. -/
@[expose]
def sliceTrue {n : ℕ} (A : Set (Fin (n + 1) → Bool)) : Set (Fin n → Bool) :=
  {x' | Fin.snoc x' true ∈ A}

/-- Definitional unfolding of `sliceFalse`. -/
theorem sliceFalse_def {n : ℕ} (A : Set (Fin (n + 1) → Bool)) :
    sliceFalse A = {x' | Fin.snoc x' false ∈ A} :=
  rfl

/-- Definitional unfolding of `sliceTrue`. -/
theorem sliceTrue_def {n : ℕ} (A : Set (Fin (n + 1) → Bool)) :
    sliceTrue A = {x' | Fin.snoc x' true ∈ A} :=
  rfl

/-- Membership characterization for `sliceFalse`. -/
@[simp]
theorem mem_sliceFalse_iff {n : ℕ} {A : Set (Fin (n + 1) → Bool)} {x' : Fin n → Bool} :
    x' ∈ sliceFalse A ↔ Fin.snoc x' false ∈ A :=
  Iff.rfl

/-- Membership characterization for `sliceTrue`. -/
@[simp]
theorem mem_sliceTrue_iff {n : ℕ} {A : Set (Fin (n + 1) → Bool)} {x' : Fin n → Bool} :
    x' ∈ sliceTrue A ↔ Fin.snoc x' true ∈ A :=
  Iff.rfl

/-- Every nonempty subset of `Fin (n + 1) → Bool` has at least one nonempty slice. -/
theorem nonempty_sliceFalse_or_sliceTrue {n : ℕ} {A : Set (Fin (n + 1) → Bool)}
    (hA : A.Nonempty) :
    (sliceFalse A).Nonempty ∨ (sliceTrue A).Nonempty := by
  obtain ⟨y, hy⟩ := hA
  have hsnoc : Fin.snoc (Fin.init y) (y (Fin.last n)) = y := Fin.snoc_init_self y
  cases hlast : y (Fin.last n)
  · left
    refine ⟨Fin.init y, ?_⟩
    rw [mem_sliceFalse_iff, ← hlast, hsnoc]
    exact hy
  · right
    refine ⟨Fin.init y, ?_⟩
    rw [mem_sliceTrue_iff, ← hlast, hsnoc]
    exact hy

private lemma hammingDist_snoc_eq {n : ℕ} (x' y' : Fin n → Bool) (a b : Bool) :
    hammingDist (Fin.snoc (α := fun _ ↦ Bool) x' a) (Fin.snoc (α := fun _ ↦ Bool) y' b) =
      hammingDist x' y' + if a = b then 0 else 1 := by
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  · simp

private def sliceBit {n : ℕ} (A : Set (Fin (n + 1) → Bool)) (b : Bool) : Set (Fin n → Bool) :=
  {x' | Fin.snoc x' b ∈ A}

private lemma mem_sliceBit_iff {n : ℕ} (A : Set (Fin (n + 1) → Bool)) (b : Bool)
    (x' : Fin n → Bool) :
    x' ∈ sliceBit A b ↔ Fin.snoc x' b ∈ A :=
  Iff.rfl

private lemma bool_eq_or_eq_not (a b : Bool) : a = b ∨ a = !b := by
  cases a <;> cases b <;> simp

private lemma inf'_image_snoc_same {n : ℕ} (x' : Fin n → Bool) (b : Bool)
    (s : Finset (Fin n → Bool)) (hs : s.Nonempty) :
    (s.image (fun y' : Fin n → Bool ↦ Fin.snoc y' b)).inf' (hs.image _)
        (fun y ↦ hammingDist (Fin.snoc (α := fun _ ↦ Bool) x' b) y) =
      s.inf' hs (fun y' ↦ hammingDist x' y') := by
  rw [Finset.inf'_image]
  dsimp only [Function.comp_def]
  refine Finset.inf'_congr (H := hs) rfl fun y' _ ↦ ?_
  simp [hammingDist_snoc_eq]

private lemma inf'_image_snoc_opp {n : ℕ} (x' : Fin n → Bool) (b : Bool)
    (s : Finset (Fin n → Bool)) (hs : s.Nonempty) :
    (s.image (fun y' : Fin n → Bool ↦ Fin.snoc y' (!b))).inf' (hs.image _)
        (fun y ↦ hammingDist (Fin.snoc (α := fun _ ↦ Bool) x' b) y) =
      s.inf' hs (fun y' ↦ hammingDist x' y') + 1 := by
  rw [Finset.inf'_image]
  have hne : b ≠ !b := by cases b <;> simp
  obtain ⟨y₀, hy₀, hmin⟩ := s.exists_mem_eq_inf' hs (fun y' ↦ hammingDist x' y')
  refine le_antisymm ?_ (Finset.le_inf' hs _ fun y' hy' ↦ ?_)
  · calc
      s.inf' hs ((fun y ↦ hammingDist (Fin.snoc (α := fun _ ↦ Bool) x' b) y) ∘
          fun y' ↦ Fin.snoc y' (!b))
        ≤ hammingDist (Fin.snoc (α := fun _ ↦ Bool) x' b)
            (Fin.snoc (α := fun _ ↦ Bool) y₀ (!b)) :=
          Finset.inf'_le _ hy₀
      _ = s.inf' hs (fun y' ↦ hammingDist x' y') + 1 := by
          simp [hammingDist_snoc_eq, hne, hmin]
  · simp only [Function.comp_apply, hammingDist_snoc_eq, hne, ↓reduceIte, Nat.add_le_add_iff_right]
    exact Finset.inf'_le (fun z ↦ hammingDist x' z) hy'

private lemma hammingSetDist_snoc_both_aux {n : ℕ} (x' : Fin n → Bool) (b : Bool)
    (A : Set (Fin (n + 1) → Bool))
    (hb : (sliceBit A b).Nonempty) (hnb : (sliceBit A (!b)).Nonempty) :
    hammingSetDist (Fin.snoc x' b) A =
      min (hammingSetDist x' (sliceBit A b)) (hammingSetDist x' (sliceBit A (!b)) + 1) := by
  classical
  let f0 : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun y' ↦ Fin.snoc y' b
  let f1 : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun y' ↦ Fin.snoc y' (!b)
  let s0 : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ sliceBit A b)
  let s1 : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ sliceBit A (!b))
  let sA : Finset (Fin (n + 1) → Bool) := s0.image f0 ∪ s1.image f1
  have hs0_coe : (s0 : Set (Fin n → Bool)) = sliceBit A b := by ext y'; simp [s0]
  have hs1_coe : (s1 : Set (Fin n → Bool)) = sliceBit A (!b) := by ext y'; simp [s1]
  have hs0 : s0.Nonempty := by obtain ⟨y', hy'⟩ := hb; exact ⟨y', by simp [s0, hy']⟩
  have hs1 : s1.Nonempty := by obtain ⟨y', hy'⟩ := hnb; exact ⟨y', by simp [s1, hy']⟩
  have hsA_coe : (sA : Set (Fin (n + 1) → Bool)) = A := by
    ext y
    simp only [sA, s0, s1, f0, f1, Finset.coe_union, Finset.coe_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq,
      mem_sliceBit_iff]
    constructor
    · rintro (⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩) <;> exact hy'
    · intro hy
      rcases bool_eq_or_eq_not (y (Fin.last n)) b with h | h
      · left
        exact ⟨Fin.init y, by rw [← h, Fin.snoc_init_self]; exact hy,
          by rw [← h, Fin.snoc_init_self]⟩
      · right
        exact ⟨Fin.init y, by rw [← h, Fin.snoc_init_self]; exact hy,
          by rw [← h, Fin.snoc_init_self]⟩
  have hsA : sA.Nonempty := (hs0.image f0).mono Finset.subset_union_left
  nth_rw 1 [← hsA_coe]
  rw [hammingSetDist_eq_inf' _ sA hsA]
  have hinf : sA.inf' hsA (fun y ↦ hammingDist (Fin.snoc x' b) y) =
      min (s0.inf' hs0 (fun y' ↦ hammingDist x' y'))
        (s1.inf' hs1 (fun y' ↦ hammingDist x' y') + 1) := by
    dsimp [sA]
    rw [Finset.inf'_union (hs0.image f0) (hs1.image f1),
      inf'_image_snoc_same x' b s0 hs0, inf'_image_snoc_opp x' b s1 hs1]
  rw [hinf, Nat.cast_min, Nat.cast_add, Nat.cast_one,
    ← hammingSetDist_eq_inf' x' s0 hs0, ← hammingSetDist_eq_inf' x' s1 hs1, hs0_coe, hs1_coe]

private lemma hammingSetDist_snoc_left_empty_aux {n : ℕ} (x' : Fin n → Bool) (b : Bool)
    (A : Set (Fin (n + 1) → Bool))
    (hb : sliceBit A b = ∅) (hnb : (sliceBit A (!b)).Nonempty) :
    hammingSetDist (Fin.snoc x' b) A = hammingSetDist x' (sliceBit A (!b)) + 1 := by
  classical
  let f1 : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun y' ↦ Fin.snoc y' (!b)
  let s1 : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ sliceBit A (!b))
  let sA : Finset (Fin (n + 1) → Bool) := s1.image f1
  have hs1_coe : (s1 : Set (Fin n → Bool)) = sliceBit A (!b) := by ext y'; simp [s1]
  have hs1 : s1.Nonempty := by obtain ⟨y', hy'⟩ := hnb; exact ⟨y', by simp [s1, hy']⟩
  have hsA_coe : (sA : Set (Fin (n + 1) → Bool)) = A := by
    ext y
    simp only [sA, s1, f1, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image, Set.mem_ofPred_eq, mem_sliceBit_iff]
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact hy'
    · intro hy
      rcases bool_eq_or_eq_not (y (Fin.last n)) b with h | h
      · exfalso
        have hmem : Fin.init y ∈ sliceBit A b := by
          rw [mem_sliceBit_iff, ← h, Fin.snoc_init_self]
          exact hy
        rw [hb] at hmem
        exact hmem
      · exact ⟨Fin.init y, by rw [← h, Fin.snoc_init_self]; exact hy,
          by rw [← h, Fin.snoc_init_self]⟩
  have hsA : sA.Nonempty := hs1.image f1
  nth_rw 1 [← hsA_coe]
  rw [hammingSetDist_eq_inf' _ sA hsA]
  have hinf : sA.inf' hsA (fun y ↦ hammingDist (Fin.snoc x' b) y) =
      s1.inf' hs1 (fun y' ↦ hammingDist x' y') + 1 := by
    dsimp [sA]
    exact inf'_image_snoc_opp x' b s1 hs1
  rw [hinf, Nat.cast_add, Nat.cast_one, ← hammingSetDist_eq_inf' x' s1 hs1, hs1_coe]

private lemma hammingSetDist_snoc_right_empty_aux {n : ℕ} (x' : Fin n → Bool) (b : Bool)
    (A : Set (Fin (n + 1) → Bool))
    (hb : (sliceBit A b).Nonempty) (hnb : sliceBit A (!b) = ∅) :
    hammingSetDist (Fin.snoc x' b) A = hammingSetDist x' (sliceBit A b) := by
  classical
  let f0 : (Fin n → Bool) → (Fin (n + 1) → Bool) := fun y' ↦ Fin.snoc y' b
  let s0 : Finset (Fin n → Bool) := Finset.univ.filter (· ∈ sliceBit A b)
  let sA : Finset (Fin (n + 1) → Bool) := s0.image f0
  have hs0_coe : (s0 : Set (Fin n → Bool)) = sliceBit A b := by ext y'; simp [s0]
  have hs0 : s0.Nonempty := by obtain ⟨y', hy'⟩ := hb; exact ⟨y', by simp [s0, hy']⟩
  have hsA_coe : (sA : Set (Fin (n + 1) → Bool)) = A := by
    ext y
    simp only [sA, s0, f0, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image, Set.mem_ofPred_eq, mem_sliceBit_iff]
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact hy'
    · intro hy
      rcases bool_eq_or_eq_not (y (Fin.last n)) b with h | h
      · exact ⟨Fin.init y, by rw [← h, Fin.snoc_init_self]; exact hy,
          by rw [← h, Fin.snoc_init_self]⟩
      · exfalso
        have hmem : Fin.init y ∈ sliceBit A (!b) := by
          rw [mem_sliceBit_iff, ← h, Fin.snoc_init_self]
          exact hy
        rw [hnb] at hmem
        exact hmem
  have hsA : sA.Nonempty := hs0.image f0
  nth_rw 1 [← hsA_coe]
  rw [hammingSetDist_eq_inf' _ sA hsA]
  have hinf : sA.inf' hsA (fun y ↦ hammingDist (Fin.snoc x' b) y) =
      s0.inf' hs0 (fun y' ↦ hammingDist x' y') := by
    dsimp [sA]
    exact inf'_image_snoc_same x' b s0 hs0
  rw [hinf, ← hammingSetDist_eq_inf' x' s0 hs0, hs0_coe]

/-- Slice Hamming distance formula for `false`-extensions when both slices are nonempty. -/
theorem hammingSetDist_snoc_false_both {n : ℕ} (x' : Fin n → Bool)
    (A : Set (Fin (n + 1) → Bool))
    (h0 : (sliceFalse A).Nonempty) (h1 : (sliceTrue A).Nonempty) :
    hammingSetDist (Fin.snoc x' false) A =
      min (hammingSetDist x' (sliceFalse A)) (hammingSetDist x' (sliceTrue A) + 1) :=
  hammingSetDist_snoc_both_aux x' false A h0 h1

/-- Slice Hamming distance formula for `false`-extensions when `sliceFalse A` is empty. -/
theorem hammingSetDist_snoc_false_left_empty {n : ℕ} (x' : Fin n → Bool)
    (A : Set (Fin (n + 1) → Bool))
    (h0 : sliceFalse A = ∅) (h1 : (sliceTrue A).Nonempty) :
    hammingSetDist (Fin.snoc x' false) A = hammingSetDist x' (sliceTrue A) + 1 :=
  hammingSetDist_snoc_left_empty_aux x' false A h0 h1

/-- Slice Hamming distance formula for `false`-extensions when `sliceTrue A` is empty. -/
theorem hammingSetDist_snoc_false_right_empty {n : ℕ} (x' : Fin n → Bool)
    (A : Set (Fin (n + 1) → Bool))
    (h0 : (sliceFalse A).Nonempty) (h1 : sliceTrue A = ∅) :
    hammingSetDist (Fin.snoc x' false) A = hammingSetDist x' (sliceFalse A) :=
  hammingSetDist_snoc_right_empty_aux x' false A h0 h1

/-- Slice Hamming distance formula for `true`-extensions when both slices are nonempty. -/
theorem hammingSetDist_snoc_true_both {n : ℕ} (x' : Fin n → Bool)
    (A : Set (Fin (n + 1) → Bool))
    (h0 : (sliceFalse A).Nonempty) (h1 : (sliceTrue A).Nonempty) :
    hammingSetDist (Fin.snoc x' true) A =
      min (hammingSetDist x' (sliceTrue A)) (hammingSetDist x' (sliceFalse A) + 1) :=
  hammingSetDist_snoc_both_aux x' true A h1 h0

/-- Slice Hamming distance formula for `true`-extensions when `sliceTrue A` is empty. -/
theorem hammingSetDist_snoc_true_left_empty {n : ℕ} (x' : Fin n → Bool)
    (A : Set (Fin (n + 1) → Bool))
    (h1 : sliceTrue A = ∅) (h0 : (sliceFalse A).Nonempty) :
    hammingSetDist (Fin.snoc x' true) A = hammingSetDist x' (sliceFalse A) + 1 :=
  hammingSetDist_snoc_left_empty_aux x' true A h1 h0

/-- Slice Hamming distance formula for `true`-extensions when `sliceFalse A` is empty. -/
theorem hammingSetDist_snoc_true_right_empty {n : ℕ} (x' : Fin n → Bool)
    (A : Set (Fin (n + 1) → Bool))
    (h1 : (sliceTrue A).Nonempty) (h0 : sliceFalse A = ∅) :
    hammingSetDist (Fin.snoc x' true) A = hammingSetDist x' (sliceTrue A) :=
  hammingSetDist_snoc_right_empty_aux x' true A h1 h0

private lemma measureReal_eq_sum_indicator {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (S : Set α) :
    μ.real S = ∑ x : α, S.indicator (fun _ ↦ (1 : ℝ)) x * μ.real {x} := by
  have hind : ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = μ.real S := by
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hind, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

private lemma sum_boolCube_succ {M : Type*} [AddCommMonoid M] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → M) :
    ∑ x : Fin (n + 1) → Bool, f x =
      ∑ x' : Fin n → Bool, (f (Fin.snoc x' false) + f (Fin.snoc x' true)) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ ↦ Bool))
    (fun p ↦ f (Fin.snoc p.2 p.1)) f (fun p ↦ by rw [Fin.snocEquiv_apply])]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]

/-- Upper bound on the `μ`-measure of `A` in terms of the prefix measures of its two slices when
last-coordinate conditional probabilities are uniformly bounded by `c`. -/
theorem measureReal_le_add_slice {n : ℕ} (μ : Measure (Fin (n + 1) → Bool))
    [IsFiniteMeasure μ] (A : Set (Fin (n + 1) → Bool)) {c : ℝ}
    (hc : ∀ (x' : Fin n → Bool) (b : Bool),
      condProbBit (le_refl (n + 1)) μ x' b ≤ c) :
    μ.real A ≤
      c * ((prefixMeasure (Nat.le_succ n) μ).real (sliceFalse A) +
        (prefixMeasure (Nat.le_succ n) μ).real (sliceTrue A)) := by
  have hfin : IsFiniteMeasure (prefixMeasure (Nat.le_succ n) μ) := by
    rw [prefixMeasure_def]
    infer_instance
  rw [measureReal_eq_sum_indicator μ A, sum_boolCube_succ,
    measureReal_eq_sum_indicator _ (sliceFalse A), measureReal_eq_sum_indicator _ (sliceTrue A),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ ↦ ?_
  have hfalse : μ.real {Fin.snoc x' false} ≤
      c * (prefixMeasure (Nat.le_succ n) μ).real {x'} := by
    have hsnoc := prefixMeasure_snoc_real_eq (le_refl (n + 1)) μ x' false
    rw [prefixMeasure_le_refl] at hsnoc
    rw [hsnoc]
    exact mul_le_mul_of_nonneg_right (hc x' false) measureReal_nonneg
  have htrue : μ.real {Fin.snoc x' true} ≤
      c * (prefixMeasure (Nat.le_succ n) μ).real {x'} := by
    have hsnoc := prefixMeasure_snoc_real_eq (le_refl (n + 1)) μ x' true
    rw [prefixMeasure_le_refl] at hsnoc
    rw [hsnoc]
    exact mul_le_mul_of_nonneg_right (hc x' true) measureReal_nonneg
  by_cases h0 : x' ∈ sliceFalse A <;> by_cases h1 : x' ∈ sliceTrue A
  · have ha0 : Fin.snoc x' false ∈ A := mem_sliceFalse_iff.mp h0
    have ha1 : Fin.snoc x' true ∈ A := mem_sliceTrue_iff.mp h1
    simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h1,
      Set.indicator_of_mem ha0, Set.indicator_of_mem ha1, one_mul]
    linarith
  · have ha0 : Fin.snoc x' false ∈ A := mem_sliceFalse_iff.mp h0
    have ha1 : Fin.snoc x' true ∉ A := fun h ↦ h1 (mem_sliceTrue_iff.mpr h)
    simp only [Set.indicator_of_mem h0, Set.indicator_of_notMem h1,
      Set.indicator_of_mem ha0, Set.indicator_of_notMem ha1, one_mul, zero_mul, add_zero]
    exact hfalse
  · have ha0 : Fin.snoc x' false ∉ A := fun h ↦ h0 (mem_sliceFalse_iff.mpr h)
    have ha1 : Fin.snoc x' true ∈ A := mem_sliceTrue_iff.mp h1
    simp only [Set.indicator_of_notMem h0, Set.indicator_of_mem h1,
      Set.indicator_of_notMem ha0, Set.indicator_of_mem ha1, one_mul, zero_mul, zero_add]
    exact htrue
  · have ha0 : Fin.snoc x' false ∉ A := fun h ↦ h0 (mem_sliceFalse_iff.mpr h)
    have ha1 : Fin.snoc x' true ∉ A := fun h ↦ h1 (mem_sliceTrue_iff.mpr h)
    simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1,
      Set.indicator_of_notMem ha0, Set.indicator_of_notMem ha1, zero_mul, add_zero, mul_zero,
      le_refl]

/-! ### Algebraic and hyperbolic-exponential estimates -/

private lemma min_inv_add_min_inv_le_of_le {c a₀ a₁ t : ℝ} (hc : 0 < c)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (ha₁₀ : a₁ ≤ a₀)
    (hsum : 1 / c ≤ a₀ + a₁) (ht : 0 ≤ t) :
    c * min a₀⁻¹ (Real.exp t * a₁⁻¹) + c * min a₁⁻¹ (Real.exp t * a₀⁻¹) ≤
      c ^ 2 * (2 + Real.exp t + Real.exp (-t)) := by
  set E : ℝ := Real.exp t
  have hE1 : 1 ≤ E := Real.one_le_exp ht
  have hEpos : 0 < E := Real.exp_pos t
  have hEneg : Real.exp (-t) = E⁻¹ := Real.exp_neg t
  have hmin1 : min a₀⁻¹ (E * a₁⁻¹) = a₀⁻¹ := by
    refine min_eq_left ?_
    have hinv : a₀⁻¹ ≤ a₁⁻¹ := inv_anti₀ ha₁ ha₁₀
    have hmul : a₁⁻¹ ≤ E * a₁⁻¹ := by
      simpa using mul_le_mul_of_nonneg_right hE1 (inv_nonneg.mpr ha₁.le)
    exact hinv.trans hmul
  rw [hmin1, hEneg]
  rcases le_total a₁⁻¹ (E * a₀⁻¹) with hcase | hcase
  · rw [min_eq_left hcase]
    set r : ℝ := a₀ / a₁
    have hr1 : 1 ≤ r := (one_le_div ha₁).mpr ha₁₀
    have hrE : r ≤ E := by
      rw [div_le_iff₀ ha₁]
      have hmul := mul_le_mul_of_nonneg_right hcase (mul_nonneg ha₀.le ha₁.le)
      have h1 : a₁⁻¹ * (a₀ * a₁) = a₀ := by field_simp
      have h2 : E * a₀⁻¹ * (a₀ * a₁) = E * a₁ := by field_simp
      linarith
    have hrec : r + r⁻¹ ≤ E + E⁻¹ := by
      have hrpos : 0 < r := zero_lt_one.trans_le hr1
      have hdiff : (E + E⁻¹) - (r + r⁻¹) = (E - r) * (E * r - 1) / (E * r) := by
        field_simp
        ring
      have hEr : 1 ≤ E * r := by
        simpa using mul_le_mul hE1 hr1 zero_le_one hEpos.le
      have hnonneg : 0 ≤ (E - r) * (E * r - 1) / (E * r) := by positivity
      linarith
    have hsum1 : 1 ≤ c * (a₀ + a₁) := by
      calc
        (1 : ℝ) = c * (1 / c) := by field_simp
        _ ≤ c * (a₀ + a₁) := mul_le_mul_of_nonneg_left hsum hc.le
    have hid : (a₀ + a₁) * (a₀⁻¹ + a₁⁻¹) = 2 + r + r⁻¹ := by
      simp only [r]
      field_simp
      ring
    have hinv_sum : a₀⁻¹ + a₁⁻¹ ≤ c * (2 + E + E⁻¹) := by
      have hpos_inv : 0 < a₀⁻¹ + a₁⁻¹ := add_pos (inv_pos.mpr ha₀) (inv_pos.mpr ha₁)
      calc
        a₀⁻¹ + a₁⁻¹ = 1 * (a₀⁻¹ + a₁⁻¹) := (one_mul _).symm
        _ ≤ c * (a₀ + a₁) * (a₀⁻¹ + a₁⁻¹) :=
            mul_le_mul_of_nonneg_right hsum1 hpos_inv.le
        _ = c * ((a₀ + a₁) * (a₀⁻¹ + a₁⁻¹)) := mul_assoc _ _ _
        _ = c * (2 + r + r⁻¹) := by rw [hid]
        _ ≤ c * (2 + E + E⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ hc.le
            linarith
    calc
      c * a₀⁻¹ + c * a₁⁻¹ = c * (a₀⁻¹ + a₁⁻¹) := (mul_add _ _ _).symm
      _ ≤ c * (c * (2 + E + E⁻¹)) := mul_le_mul_of_nonneg_left hinv_sum hc.le
      _ = c ^ 2 * (2 + E + E⁻¹) := by ring
  · rw [min_eq_right hcase]
    have ha₁_le : a₁ ≤ E⁻¹ * a₀ := by
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcase (mul_nonneg ha₀.le ha₁.le))
        (inv_nonneg.mpr hEpos.le)
      have h1 : E⁻¹ * (E * a₀⁻¹ * (a₀ * a₁)) = a₁ := by field_simp
      have h2 : E⁻¹ * (a₁⁻¹ * (a₀ * a₁)) = E⁻¹ * a₀ := by field_simp
      linarith
    have ha₀_inv : a₀⁻¹ ≤ c * (1 + E⁻¹) := by
      have h1 : 1 / c ≤ (1 + E⁻¹) * a₀ := by linarith
      have h1' : 1 ≤ c * ((1 + E⁻¹) * a₀) := by
        calc
          (1 : ℝ) = c * (1 / c) := by field_simp
          _ ≤ c * ((1 + E⁻¹) * a₀) := mul_le_mul_of_nonneg_left h1 hc.le
      have h2 : a₀⁻¹ ≤ c * ((1 + E⁻¹) * a₀) * a₀⁻¹ := by
        simpa using mul_le_mul_of_nonneg_right h1' (inv_nonneg.mpr ha₀.le)
      have h3 : c * ((1 + E⁻¹) * a₀) * a₀⁻¹ = c * (1 + E⁻¹) := by field_simp
      rwa [h3] at h2
    have hEE : (1 + E) * (1 + E⁻¹) = 2 + E + E⁻¹ := by
      have hmul : E * E⁻¹ = 1 := mul_inv_cancel₀ hEpos.ne'
      linear_combination hmul
    calc
      c * a₀⁻¹ + c * (E * a₀⁻¹) = c * (1 + E) * a₀⁻¹ := by ring
      _ ≤ c * (1 + E) * (c * (1 + E⁻¹)) := by
          refine mul_le_mul_of_nonneg_left ha₀_inv ?_
          positivity
      _ = c ^ 2 * ((1 + E) * (1 + E⁻¹)) := by ring
      _ = c ^ 2 * (2 + E + E⁻¹) := by rw [hEE]

/-- Inductive minimization bound for reciprocal slice measures. -/
theorem min_inv_add_min_inv_le {c a₀ a₁ t : ℝ} (hc : 0 < c)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hsum : 1 / c ≤ a₀ + a₁) (ht : 0 ≤ t) :
    c * min a₀⁻¹ (Real.exp t * a₁⁻¹) + c * min a₁⁻¹ (Real.exp t * a₀⁻¹) ≤
      c ^ 2 * (2 + Real.exp t + Real.exp (-t)) := by
  rcases le_total a₁ a₀ with ha₁₀ | ha₀₁
  · exact min_inv_add_min_inv_le_of_le hc ha₀ ha₁ ha₁₀ hsum ht
  · rw [add_comm (c * min a₀⁻¹ (Real.exp t * a₁⁻¹))]
    exact min_inv_add_min_inv_le_of_le hc ha₁ ha₀ ha₀₁ (by linarith) ht

/-- Hyperbolic-exponential estimate `1 / 2 + (exp t + exp (-t)) / 4 ≤ exp (t ^ 2 / 4)`. -/
theorem half_add_cosh_half_le_exp_sq_div_four (t : ℝ) :
    1 / 2 + (Real.exp t + Real.exp (-t)) / 4 ≤ Real.exp (t ^ 2 / 4) := by
  have hcosh := cosh_le_exp_sq_div_two (t / 2)
  have hnonneg : 0 ≤ (Real.exp (t / 2) + Real.exp (-(t / 2))) / 2 := by positivity
  have hsq : ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2 ≤
      (Real.exp ((t / 2) ^ 2 / 2)) ^ 2 :=
    pow_le_pow_left₀ hnonneg hcosh 2
  have hlhs : ((Real.exp (t / 2) + Real.exp (-(t / 2))) / 2) ^ 2 =
      1 / 2 + (Real.exp t + Real.exp (-t)) / 4 := by
    have he1 : Real.exp (t / 2) ^ 2 = Real.exp t := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have he2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have he12 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (he1 + 2 * he12 + he2) / 4
  have hrhs : (Real.exp ((t / 2) ^ 2 / 2)) ^ 2 = Real.exp (t ^ 2 / 4) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rwa [hlhs, hrhs] at hsq

/-- Power estimate `(2 + exp t + exp (-t)) ^ m ≤ 4 ^ m * exp (t ^ 2 * m / 4)`. -/
theorem two_add_exp_add_exp_neg_pow_le (t : ℝ) (m : ℕ) :
    (2 + Real.exp t + Real.exp (-t)) ^ m ≤ (4 : ℝ) ^ m * Real.exp (t ^ 2 * m / 4) := by
  have hbase : 2 + Real.exp t + Real.exp (-t) ≤ 4 * Real.exp (t ^ 2 / 4) := by
    have h := half_add_cosh_half_le_exp_sq_div_four t
    linarith
  have hnonneg : 0 ≤ 2 + Real.exp t + Real.exp (-t) := by positivity
  have hpow : (2 + Real.exp t + Real.exp (-t)) ^ m ≤ (4 * Real.exp (t ^ 2 / 4)) ^ m :=
    pow_le_pow_left₀ hnonneg hbase m
  have hrhs : (4 * Real.exp (t ^ 2 / 4)) ^ m = (4 : ℝ) ^ m * Real.exp (t ^ 2 * m / 4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rwa [hrhs] at hpow

/-! ### Main exponential concentration theorem -/

private lemma coordMeasure_prefixMeasure {m n : ℕ} (hm : n ≤ m) (μ : Measure (Fin m → Bool))
    (i : Fin n) :
    coordMeasure (prefixMeasure hm μ) i = coordMeasure μ (Fin.castLE hm i) := by
  rw [coordMeasure_def, coordMeasure_def, prefixMeasure_def,
    Measure.map_map (measurable_pi_apply i) (measurable_prefixProj n m hm)]
  have hfn : (fun f : Fin n → Bool ↦ f i) ∘ prefixProj n m hm =
      fun x : Fin m → Bool ↦ x (Fin.castLE hm i) := by
    ext x
    exact prefixProj_apply n m hm x i
  rw [hfn]

private lemma condProbBit_prefixMeasure {m n k : ℕ} (hk : k + 1 ≤ n) (hm : n ≤ m)
    (μ : Measure (Fin m → Bool)) (x' : Fin k → Bool) (b : Bool) :
    condProbBit hk (prefixMeasure hm μ) x' b = condProbBit (hk.trans hm) μ x' b := by
  rw [condProbBit_def, condProbBit_def,
    prefixMeasure_prefixMeasure (Nat.le_of_succ_le hk) hm μ,
    prefixMeasure_prefixMeasure hk hm μ,
    coordMeasure_prefixMeasure hm μ ⟨k, hk⟩]
  rfl

private lemma hammingSetDist_snoc_le_same {n : ℕ} (x' : Fin n → Bool) (b : Bool)
    (A : Set (Fin (n + 1) → Bool)) (hb : (sliceBit A b).Nonempty) :
    hammingSetDist (Fin.snoc x' b) A ≤ hammingSetDist x' (sliceBit A b) := by
  rcases Set.eq_empty_or_nonempty (sliceBit A (!b)) with hnb | hnb
  · rw [hammingSetDist_snoc_right_empty_aux x' b A hb hnb]
  · rw [hammingSetDist_snoc_both_aux x' b A hb hnb]
    exact min_le_left _ _

private lemma hammingSetDist_snoc_le_opp {n : ℕ} (x' : Fin n → Bool) (b : Bool)
    (A : Set (Fin (n + 1) → Bool)) (hnb : (sliceBit A (!b)).Nonempty) :
    hammingSetDist (Fin.snoc x' b) A ≤ hammingSetDist x' (sliceBit A (!b)) + 1 := by
  rcases Set.eq_empty_or_nonempty (sliceBit A b) with hb | hb
  · rw [hammingSetDist_snoc_left_empty_aux x' b A hb hnb]
  · rw [hammingSetDist_snoc_both_aux x' b A hb hnb]
    exact min_le_right _ _

private lemma sum_exp_snoc_same_le {n : ℕ} (μ' : Measure (Fin n → Bool)) [IsProbabilityMeasure μ']
    (A : Set (Fin (n + 1) → Bool)) (b : Bool) (hb : (sliceBit A b).Nonempty)
    (t : ℝ) (ht : 0 < t) :
    ∑ x' : Fin n → Bool, μ'.real {x'} * Real.exp (t * hammingSetDist (Fin.snoc x' b) A) ≤
      ∫ x', Real.exp (t * hammingSetDist x' (sliceBit A b)) ∂μ' := by
  rw [integral_boolCube_eq_sum]
  refine Finset.sum_le_sum fun x' _ ↦ ?_
  have hd : t * hammingSetDist (Fin.snoc x' b) A ≤ t * hammingSetDist x' (sliceBit A b) :=
    mul_le_mul_of_nonneg_left (hammingSetDist_snoc_le_same x' b A hb) ht.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) measureReal_nonneg

private lemma sum_exp_snoc_opp_le {n : ℕ} (μ' : Measure (Fin n → Bool)) [IsProbabilityMeasure μ']
    (A : Set (Fin (n + 1) → Bool)) (b : Bool) (hnb : (sliceBit A (!b)).Nonempty)
    (t : ℝ) (ht : 0 < t) :
    ∑ x' : Fin n → Bool, μ'.real {x'} * Real.exp (t * hammingSetDist (Fin.snoc x' b) A) ≤
      Real.exp t * ∫ x', Real.exp (t * hammingSetDist x' (sliceBit A (!b))) ∂μ' := by
  rw [integral_boolCube_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ ↦ ?_
  have hd : t * hammingSetDist (Fin.snoc x' b) A ≤
      t + t * hammingSetDist x' (sliceBit A (!b)) := by
    linarith [mul_le_mul_of_nonneg_left (hammingSetDist_snoc_le_opp x' b A hnb) ht.le]
  calc
    μ'.real {x'} * Real.exp (t * hammingSetDist (Fin.snoc x' b) A)
      ≤ μ'.real {x'} * Real.exp (t + t * hammingSetDist x' (sliceBit A (!b))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) measureReal_nonneg
    _ = Real.exp t * (μ'.real {x'} * Real.exp (t * hammingSetDist x' (sliceBit A (!b)))) := by
        rw [Real.exp_add]
        ring

private lemma mul_min_div_le {S M mA cn m0 m1 et : ℝ}
    (hmA : 0 ≤ mA) (hcn : 0 ≤ cn) (hM : 0 ≤ M)
    (hS : S ≤ cn * min (M / m0) (et * (M / m1))) :
    mA * S ≤ M * (cn * min (m0 / mA)⁻¹ (et * (m1 / mA)⁻¹)) := by
  have heq1 : mA * (cn * (M / m0)) = M * (cn * (m0 / mA)⁻¹) := by
    rw [inv_div]
    ring
  have heq2 : mA * (cn * (et * (M / m1))) = M * (cn * (et * (m1 / mA)⁻¹)) := by
    rw [inv_div]
    ring
  calc
    mA * S ≤ mA * (cn * min (M / m0) (et * (M / m1))) :=
        mul_le_mul_of_nonneg_left hS hmA
    _ = (mA * cn) * min (M / m0) (et * (M / m1)) := (mul_assoc _ _ _).symm
    _ = min ((mA * cn) * (M / m0)) ((mA * cn) * (et * (M / m1))) :=
        mul_min_of_nonneg _ _ (mul_nonneg hmA hcn)
    _ = min (mA * (cn * (M / m0))) (mA * (cn * (et * (M / m1)))) := by
        rw [mul_assoc, mul_assoc]
    _ = min (M * (cn * (m0 / mA)⁻¹)) (M * (cn * (et * (m1 / mA)⁻¹))) := by
        rw [heq1, heq2]
    _ = M * (cn * min (m0 / mA)⁻¹ (et * (m1 / mA)⁻¹)) := by
        rw [← mul_min_of_nonneg _ _ hM, ← mul_min_of_nonneg _ _ hcn]

private lemma fin1_bool_eq_or (x : Fin 1 → Bool) :
    x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) := by
  cases hx : x 0
  · left
    ext i
    fin_cases i
    exact hx
  · right
    ext i
    fin_cases i
    exact hx

private lemma measureReal_mul_integral_exp_base
    (μ : Measure (Fin 1 → Bool)) [IsProbabilityMeasure μ]
    (A : Set (Fin 1 → Bool)) (hA : A.Nonempty) (c : ℕ → ℝ)
    (hmarg0 : (coordMeasure μ ⟨0, by decide⟩).real {false} = 1 / 2)
    (t : ℝ) :
    μ.real A * ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
      (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
        (∏ k ∈ Finset.Icc 2 1, c k ^ 2) *
        (2 + Real.exp t + Real.exp (-t)) ^ (1 - 1) := by
  classical
  have hicc : Finset.Icc 2 1 = ∅ := by decide
  rw [hicc, Finset.prod_empty, Nat.sub_self, pow_zero, mul_one, mul_one]
  let xF : Fin 1 → Bool := fun _ ↦ false
  let xT : Fin 1 → Bool := fun _ ↦ true
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {xF, xT} := by decide
  have hne : xF ≠ xT := by decide
  have hsum_fn : ∀ f : (Fin 1 → Bool) → ℝ, ∑ x : Fin 1 → Bool, f x = f xF + f xT := by
    intro f
    change Finset.univ.sum f = f xF + f xT
    rw [huniv, Finset.sum_pair hne]
  have hpreF : (fun x : Fin 1 → Bool ↦ x ⟨0, by decide⟩) ⁻¹' {false} = {xF} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx; ext i; fin_cases i; exact hx
    · rintro rfl; rfl
  have hpreT : (fun x : Fin 1 → Bool ↦ x ⟨0, by decide⟩) ⁻¹' {true} = {xT} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx; ext i; fin_cases i; exact hx
    · rintro rfl; rfl
  have hmF : μ.real {xF} = 1 / 2 := by
    rw [← hmarg0, coordMeasure_def, Measure.real_def, Measure.real_def,
      Measure.map_apply (f := fun x : Fin 1 → Bool ↦ x ⟨0, by decide⟩)
        (measurable_pi_apply _) (measurableSet_singleton false),
      hpreF]
  have hmT : μ.real {xT} = 1 / 2 := by
    have hnot := coordMeasure_real_not μ ⟨0, by decide⟩ false
    rw [hmarg0] at hnot
    have htrue : (!false : Bool) = true := rfl
    rw [htrue, coordMeasure_def, Measure.real_def,
      Measure.map_apply (f := fun x : Fin 1 → Bool ↦ x ⟨0, by decide⟩)
        (measurable_pi_apply _) (measurableSet_singleton true),
      hpreT, ← Measure.real_def] at hnot
    linarith
  have hmA : μ.real A =
      A.indicator (fun _ ↦ (1 : ℝ)) xF * (1 / 2 : ℝ) +
      A.indicator (fun _ ↦ (1 : ℝ)) xT * (1 / 2 : ℝ) := by
    rw [measureReal_eq_sum_indicator μ A, hsum_fn, hmF, hmT]
  have hint : ∫ x, Real.exp (t * hammingSetDist x A) ∂μ =
      (1 / 2 : ℝ) * Real.exp (t * hammingSetDist xF A) +
      (1 / 2 : ℝ) * Real.exp (t * hammingSetDist xT A) := by
    rw [integral_boolCube_eq_sum, hsum_fn, hmF, hmT]
  have hcosh : 2 ≤ Real.exp t + Real.exp (-t) := by
    have hsq : 0 ≤ (Real.exp t - 1) ^ 2 := sq_nonneg _
    rw [Real.exp_neg]
    field_simp
    nlinarith [Real.exp_pos t]
  by_cases hF : xF ∈ A <;> by_cases hT : xT ∈ A
  · simp only [hmA, hint, Set.indicator_of_mem hF, Set.indicator_of_mem hT,
      hammingSetDist_of_mem hF, hammingSetDist_of_mem hT, mul_zero, Real.exp_zero]
    linarith
  · have hA_eq : A = {xF} := by
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases fin1_bool_eq_or x with rfl | rfl
        · rfl
        · exact absurd hx hT
      · rintro rfl; exact hF
    have hdT : hammingSetDist xT A = 1 := by
      rw [hA_eq, ← Finset.coe_singleton xF,
        hammingSetDist_eq_inf' xT {xF} (Finset.singleton_nonempty xF),
        Finset.inf'_singleton]
      have hdist : hammingDist xT xF = 1 := by decide
      rw [hdist, Nat.cast_one]
    simp only [hmA, hint, Set.indicator_of_mem hF, Set.indicator_of_notMem hT,
      zero_mul, add_zero, hammingSetDist_of_mem hF, mul_zero, Real.exp_zero, hdT, mul_one]
    linarith [Real.exp_pos (-t)]
  · have hA_eq : A = {xT} := by
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hx
        rcases fin1_bool_eq_or x with rfl | rfl
        · exact absurd hx hF
        · rfl
      · rintro rfl; exact hT
    have hdF : hammingSetDist xF A = 1 := by
      rw [hA_eq, ← Finset.coe_singleton xT,
        hammingSetDist_eq_inf' xF {xT} (Finset.singleton_nonempty xT),
        Finset.inf'_singleton]
      have hdist : hammingDist xF xT = 1 := by decide
      rw [hdist, Nat.cast_one]
    simp only [hmA, hint, Set.indicator_of_notMem hF, Set.indicator_of_mem hT,
      zero_mul, zero_add, hammingSetDist_of_mem hT, mul_zero, Real.exp_zero, hdF, mul_one]
    linarith [Real.exp_pos (-t)]
  · exfalso
    obtain ⟨x, hx⟩ := hA
    rcases fin1_bool_eq_or x with rfl | rfl
    · exact hF hx
    · exact hT hx

private lemma integral_exp_snoc_branch_le {n : ℕ} (μ : Measure (Fin (n + 1) → Bool))
    [IsProbabilityMeasure μ] (A : Set (Fin (n + 1) → Bool)) (c_top : ℝ)
    (hc_top : ∀ (x' : Fin n → Bool) (b : Bool),
      condProbBit (le_refl (n + 1)) μ x' b ≤ c_top)
    (t : ℝ) (b : Bool) :
    ∑ x' : Fin n → Bool,
      μ.real {Fin.snoc x' b} * Real.exp (t * hammingSetDist (Fin.snoc x' b) A) ≤
      c_top * ∑ x' : Fin n → Bool,
        (prefixMeasure (Nat.le_succ n) μ).real {x'} *
          Real.exp (t * hammingSetDist (Fin.snoc x' b) A) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x' _ ↦ ?_
  have hsnoc := prefixMeasure_snoc_real_eq (le_refl (n + 1)) μ x' b
  rw [prefixMeasure_le_refl] at hsnoc
  rw [hsnoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc_top x' b)
    (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)

private lemma measureReal_mul_integral_exp_one_slice_empty
    {n : ℕ} (μ : Measure (Fin (n + 1) → Bool))
    (A : Set (Fin (n + 1) → Bool)) (b : Bool) (c_top M t : ℝ)
    (hcn_nonneg : 0 ≤ c_top) (hM_nonneg : 0 ≤ M)
    (hslice_meas : μ.real A ≤
      c_top * (prefixMeasure (Nat.le_succ n) μ).real (sliceBit A (!b)))
    (hint_le : ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
      c_top * (Real.exp t + 1) *
        ∫ x', Real.exp (t * hammingSetDist x' (sliceBit A (!b)))
          ∂(prefixMeasure (Nat.le_succ n) μ))
    (hih : (prefixMeasure (Nat.le_succ n) μ).real (sliceBit A (!b)) *
      ∫ x', Real.exp (t * hammingSetDist x' (sliceBit A (!b)))
        ∂(prefixMeasure (Nat.le_succ n) μ) ≤ M) :
    μ.real A * ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
      M * (c_top ^ 2 * (2 + Real.exp t + Real.exp (-t))) := by
  have hint_nonneg : 0 ≤ ∫ x, Real.exp (t * hammingSetDist x A) ∂μ :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have h1et : Real.exp t + 1 ≤ 2 + Real.exp t + Real.exp (-t) := by
    linarith [Real.exp_pos (-t)]
  calc
    μ.real A * ∫ x, Real.exp (t * hammingSetDist x A) ∂μ
      ≤ (c_top * (prefixMeasure (Nat.le_succ n) μ).real (sliceBit A (!b))) *
          (c_top * (Real.exp t + 1) *
            ∫ x', Real.exp (t * hammingSetDist x' (sliceBit A (!b)))
              ∂(prefixMeasure (Nat.le_succ n) μ)) :=
        mul_le_mul hslice_meas hint_le hint_nonneg (mul_nonneg hcn_nonneg measureReal_nonneg)
    _ = (c_top ^ 2 * (Real.exp t + 1)) *
          ((prefixMeasure (Nat.le_succ n) μ).real (sliceBit A (!b)) *
            ∫ x', Real.exp (t * hammingSetDist x' (sliceBit A (!b)))
              ∂(prefixMeasure (Nat.le_succ n) μ)) := by
        ring
    _ ≤ (c_top ^ 2 * (Real.exp t + 1)) * M :=
        mul_le_mul_of_nonneg_left hih (mul_nonneg (sq_nonneg _) (by positivity))
    _ ≤ (c_top ^ 2 * (2 + Real.exp t + Real.exp (-t))) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1et (sq_nonneg _)) hM_nonneg
    _ = M * (c_top ^ 2 * (2 + Real.exp t + Real.exp (-t))) := mul_comm _ _

private lemma measureReal_mul_integral_exp_succ
    (n : ℕ) (hn : 1 ≤ n)
    (ih : ∀ (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
      (A : Set (Fin n → Bool)), A.Nonempty →
      ∀ (c : ℕ → ℝ),
        (∀ hn0 : 0 < n, (coordMeasure μ ⟨0, hn0⟩).real {false} = 1 / 2) →
        (∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k → ∀ x' b, condProbBit hk μ x' b ≤ c (k + 1)) →
        ∀ t : ℝ, 0 < t →
          μ.real A * ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
            (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
              (∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
              (2 + Real.exp t + Real.exp (-t)) ^ (n - 1))
    (μ : Measure (Fin (n + 1) → Bool)) [IsProbabilityMeasure μ]
    (A : Set (Fin (n + 1) → Bool)) (c : ℕ → ℝ)
    (hmarg0 : ∀ hn0 : 0 < n + 1, (coordMeasure μ ⟨0, hn0⟩).real {false} = 1 / 2)
    (hc : ∀ (k : ℕ) (hk : k + 1 ≤ n + 1), 1 ≤ k → ∀ x' b, condProbBit hk μ x' b ≤ c (k + 1))
    (t : ℝ) (ht : 0 < t) :
    μ.real A * ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
      (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
        (∏ k ∈ Finset.Icc 2 (n + 1), c k ^ 2) *
        (2 + Real.exp t + Real.exp (-t)) ^ (n + 1 - 1) := by
  let μ' : Measure (Fin n → Bool) := prefixMeasure (Nat.le_succ n) μ
  have hmarg0' : ∀ hn0 : 0 < n, (coordMeasure μ' ⟨0, hn0⟩).real {false} = 1 / 2 := by
    intro hn0
    rw [coordMeasure_prefixMeasure (Nat.le_succ n) μ ⟨0, hn0⟩]
    exact hmarg0 (Nat.lt_succ_of_lt hn0)
  have hc' : ∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k → ∀ x' b, condProbBit hk μ' x' b ≤ c (k + 1) := by
    intro k hk hk1 x' b
    rw [condProbBit_prefixMeasure hk (Nat.le_succ n) μ x' b]
    exact hc k (hk.trans (Nat.le_succ n)) hk1 x' b
  have hc_top : ∀ (x' : Fin n → Bool) (b : Bool),
      condProbBit (le_refl (n + 1)) μ x' b ≤ c (n + 1) :=
    hc n (le_refl (n + 1)) hn
  have hcn_nonneg : 0 ≤ c (n + 1) :=
    (condProbBit_nonneg (le_refl (n + 1)) μ (fun _ ↦ false) false).trans
      (hc_top (fun _ ↦ false) false)
  let M : ℝ := (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
    (∏ k ∈ Finset.Icc 2 n, c k ^ 2) * (2 + Real.exp t + Real.exp (-t)) ^ (n - 1)
  have hM_nonneg : 0 ≤ M := by
    refine mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ ↦ sq_nonneg _))
      (by positivity)
  have hrhs_eq : (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
      (∏ k ∈ Finset.Icc 2 (n + 1), c k ^ 2) *
      (2 + Real.exp t + Real.exp (-t)) ^ (n + 1 - 1) =
      M * (c (n + 1) ^ 2 * (2 + Real.exp t + Real.exp (-t))) := by
    have hprod : ∏ k ∈ Finset.Icc 2 (n + 1), c k ^ 2 =
        (∏ k ∈ Finset.Icc 2 n, c k ^ 2) * c (n + 1) ^ 2 :=
      Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1) (fun k ↦ c k ^ 2)
    have hpow : (2 + Real.exp t + Real.exp (-t)) ^ (n + 1 - 1) =
        (2 + Real.exp t + Real.exp (-t)) ^ (n - 1) * (2 + Real.exp t + Real.exp (-t)) := by
      have hexp : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [hexp, pow_succ]
    rw [hprod, hpow]
    simp only [M]
    ring
  rw [hrhs_eq]
  have hslice_meas := measureReal_le_add_slice μ A hc_top
  change μ.real A ≤ c (n + 1) * (μ'.real (sliceFalse A) + μ'.real (sliceTrue A)) at hslice_meas
  have hint_split : ∫ x, Real.exp (t * hammingSetDist x A) ∂μ =
      (∑ x' : Fin n → Bool,
        μ.real {Fin.snoc x' false} * Real.exp (t * hammingSetDist (Fin.snoc x' false) A)) +
      (∑ x' : Fin n → Bool,
        μ.real {Fin.snoc x' true} * Real.exp (t * hammingSetDist (Fin.snoc x' true) A)) := by
    rw [integral_boolCube_succ_eq_sum_snoc]
    simp_rw [Fintype.sum_bool, add_comm (μ.real {Fin.snoc _ true} * _)]
    exact Finset.sum_add_distrib
  have hbranchF := integral_exp_snoc_branch_le μ A (c (n + 1)) hc_top t false
  have hbranchT := integral_exp_snoc_branch_le μ A (c (n + 1)) hc_top t true
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ') (s := sliceFalse A)) with hm0 | hm0 <;>
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ') (s := sliceTrue A)) with hm1 | hm1
  · have hmA0 : μ.real A = 0 := by
      have hle : μ.real A ≤ 0 := by
        calc
          μ.real A ≤ c (n + 1) * (μ'.real (sliceFalse A) + μ'.real (sliceTrue A)) := hslice_meas
          _ = 0 := by rw [← hm0, ← hm1, add_zero, mul_zero]
      exact le_antisymm hle measureReal_nonneg
    rw [hmA0, zero_mul]
    exact mul_nonneg hM_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
  · have hA1 : (sliceTrue A).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hm1
    have hsumF_le := sum_exp_snoc_opp_le μ' A false hA1 t ht
    have hsumT_le := sum_exp_snoc_same_le μ' A true hA1 t ht
    have hint_le : ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
        c (n + 1) * (Real.exp t + 1) *
          ∫ x', Real.exp (t * hammingSetDist x' (sliceTrue A)) ∂μ' := by
      have h1 := hbranchF.trans (mul_le_mul_of_nonneg_left hsumF_le hcn_nonneg)
      have h2 := hbranchT.trans (mul_le_mul_of_nonneg_left hsumT_le hcn_nonneg)
      change _ ≤ c (n + 1) *
        (Real.exp t * ∫ x', Real.exp (t * hammingSetDist x' (sliceTrue A)) ∂μ') at h1
      change _ ≤ c (n + 1) * ∫ x', Real.exp (t * hammingSetDist x' (sliceTrue A)) ∂μ' at h2
      linarith [hint_split]
    have hmA_le : μ.real A ≤ c (n + 1) * μ'.real (sliceTrue A) := by
      simpa [← hm0] using hslice_meas
    exact measureReal_mul_integral_exp_one_slice_empty μ A false (c (n + 1)) M t hcn_nonneg
      hM_nonneg hmA_le hint_le (ih μ' (sliceTrue A) hA1 c hmarg0' hc' t ht)
  · have hA0 : (sliceFalse A).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hm0
    have hsumF_le := sum_exp_snoc_same_le μ' A false hA0 t ht
    have hsumT_le := sum_exp_snoc_opp_le μ' A true hA0 t ht
    have hint_le : ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
        c (n + 1) * (Real.exp t + 1) *
          ∫ x', Real.exp (t * hammingSetDist x' (sliceFalse A)) ∂μ' := by
      have h1 := hbranchF.trans (mul_le_mul_of_nonneg_left hsumF_le hcn_nonneg)
      have h2 := hbranchT.trans (mul_le_mul_of_nonneg_left hsumT_le hcn_nonneg)
      change _ ≤ c (n + 1) * ∫ x', Real.exp (t * hammingSetDist x' (sliceFalse A)) ∂μ' at h1
      change _ ≤ c (n + 1) *
        (Real.exp t * ∫ x', Real.exp (t * hammingSetDist x' (sliceFalse A)) ∂μ') at h2
      linarith [hint_split]
    have hmA_le : μ.real A ≤ c (n + 1) * μ'.real (sliceFalse A) := by
      simpa [← hm1] using hslice_meas
    exact measureReal_mul_integral_exp_one_slice_empty μ A true (c (n + 1)) M t hcn_nonneg
      hM_nonneg hmA_le hint_le (ih μ' (sliceFalse A) hA0 c hmarg0' hc' t ht)
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with hmA | hmA
    · rw [← hmA, zero_mul]
      exact mul_nonneg hM_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
    · have hA0 : (sliceFalse A).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hm0
      have hA1 : (sliceTrue A).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hm1
      have hih0 : ∫ x', Real.exp (t * hammingSetDist x' (sliceFalse A)) ∂μ' ≤
          M / μ'.real (sliceFalse A) :=
        (le_div_iff₀' hm0).mpr (ih μ' (sliceFalse A) hA0 c hmarg0' hc' t ht)
      have hih1 : ∫ x', Real.exp (t * hammingSetDist x' (sliceTrue A)) ∂μ' ≤
          M / μ'.real (sliceTrue A) :=
        (le_div_iff₀' hm1).mpr (ih μ' (sliceTrue A) hA1 c hmarg0' hc' t ht)
      have hF_le0 := (sum_exp_snoc_same_le μ' A false hA0 t ht).trans hih0
      have hF_le1 := (sum_exp_snoc_opp_le μ' A false hA1 t ht).trans
        (mul_le_mul_of_nonneg_left hih1 (Real.exp_pos t).le)
      have hT_le1 := (sum_exp_snoc_same_le μ' A true hA1 t ht).trans hih1
      have hT_le0 := (sum_exp_snoc_opp_le μ' A true hA0 t ht).trans
        (mul_le_mul_of_nonneg_left hih0 (Real.exp_pos t).le)
      let a₀ : ℝ := μ'.real (sliceFalse A) / μ.real A
      let a₁ : ℝ := μ'.real (sliceTrue A) / μ.real A
      have ha₀_pos : 0 < a₀ := div_pos hm0 hmA
      have ha₁_pos : 0 < a₁ := div_pos hm1 hmA
      have hcn_pos : 0 < c (n + 1) := by
        by_contra hle
        push Not at hle
        have h0 : μ.real A ≤ 0 := hslice_meas.trans
          (mul_nonpos_of_nonpos_of_nonneg hle (add_pos hm0 hm1).le)
        linarith
      have hsum_a : 1 / c (n + 1) ≤ a₀ + a₁ := by
        have ha_eq : a₀ + a₁ = (μ'.real (sliceFalse A) + μ'.real (sliceTrue A)) / μ.real A := by
          simp only [a₀, a₁, add_div]
        rw [ha_eq, div_le_div_iff₀ hcn_pos hmA, one_mul, mul_comm]
        exact hslice_meas
      have hmin_bound := min_inv_add_min_inv_le hcn_pos ha₀_pos ha₁_pos hsum_a ht.le
      have hF_min := mul_min_div_le hmA.le hcn_nonneg hM_nonneg
        (hbranchF.trans (mul_le_mul_of_nonneg_left (le_min hF_le0 hF_le1) hcn_nonneg))
      have hT_min := mul_min_div_le hmA.le hcn_nonneg hM_nonneg
        (hbranchT.trans (mul_le_mul_of_nonneg_left (le_min hT_le1 hT_le0) hcn_nonneg))
      calc
        μ.real A * ∫ x, Real.exp (t * hammingSetDist x A) ∂μ
          = μ.real A * ∑ x' : Fin n → Bool,
              μ.real {Fin.snoc x' false} * Real.exp (t * hammingSetDist (Fin.snoc x' false) A) +
            μ.real A * ∑ x' : Fin n → Bool,
              μ.real {Fin.snoc x' true} * Real.exp (t * hammingSetDist (Fin.snoc x' true) A) := by
            rw [hint_split, mul_add]
        _ ≤ M * (c (n + 1) * min a₀⁻¹ (Real.exp t * a₁⁻¹)) +
              M * (c (n + 1) * min a₁⁻¹ (Real.exp t * a₀⁻¹)) := add_le_add hF_min hT_min
        _ = M * (c (n + 1) * min a₀⁻¹ (Real.exp t * a₁⁻¹) +
              c (n + 1) * min a₁⁻¹ (Real.exp t * a₀⁻¹)) := (mul_add _ _ _).symm
        _ ≤ M * (c (n + 1) ^ 2 * (2 + Real.exp t + Real.exp (-t))) :=
            mul_le_mul_of_nonneg_left hmin_bound hM_nonneg

/-- Cleared-denominator exponential concentration bound for the Hamming distance to a nonempty
subset `A` of the Boolean cube `Fin n → Bool`. -/
theorem measureReal_mul_integral_exp_hammingSetDist_le
    {n : ℕ} (hn : 1 ≤ n) (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (A : Set (Fin n → Bool)) (hA : A.Nonempty) (c : ℕ → ℝ)
    (hmarg0 : (coordMeasure μ ⟨0, hn⟩).real {false} = 1 / 2)
    (hc : ∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k → ∀ x' b, condProbBit hk μ x' b ≤ c (k + 1))
    (t : ℝ) (ht : 0 < t) :
    μ.real A * ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
      (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
        (∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
        (2 + Real.exp t + Real.exp (-t)) ^ (n - 1) := by
  have hgen : ∀ m : ℕ, 1 ≤ m →
      ∀ (ν : Measure (Fin m → Bool)) [IsProbabilityMeasure ν]
        (B : Set (Fin m → Bool)), B.Nonempty →
        ∀ (d : ℕ → ℝ),
          (∀ hm0 : 0 < m, (coordMeasure ν ⟨0, hm0⟩).real {false} = 1 / 2) →
          (∀ (k : ℕ) (hk : k + 1 ≤ m), 1 ≤ k → ∀ x' b, condProbBit hk ν x' b ≤ d (k + 1)) →
          ∀ s : ℝ, 0 < s →
            ν.real B * ∫ x, Real.exp (s * hammingSetDist x B) ∂ν ≤
              (1 / 2 + (Real.exp s + Real.exp (-s)) / 4) *
                (∏ k ∈ Finset.Icc 2 m, d k ^ 2) *
                (2 + Real.exp s + Real.exp (-s)) ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro ν _ B hB d hmarg0_base _ s _
      exact measureReal_mul_integral_exp_base ν B hB d (hmarg0_base (by decide)) s
    | succ m hm ih =>
      exact fun ν _ B _ d hmarg0_s hc_s s hs ↦
        measureReal_mul_integral_exp_succ m hm ih ν B d hmarg0_s hc_s s hs
  exact hgen n hn μ A hA c (fun _ ↦ hmarg0) hc t ht

/-- Exponential concentration bound for the Hamming distance to a subset `A` of positive
measure on the Boolean cube `Fin n → Bool`. -/
theorem integral_exp_hammingSetDist_le
    {n : ℕ} (hn : 1 ≤ n) (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (A : Set (Fin n → Bool)) (hA_pos : 0 < μ.real A) (c : ℕ → ℝ)
    (hmarg0 : (coordMeasure μ ⟨0, hn⟩).real {false} = 1 / 2)
    (hc : ∀ (k : ℕ) (hk : k + 1 ≤ n), 1 ≤ k → ∀ x' b, condProbBit hk μ x' b ≤ c (k + 1))
    (t : ℝ) (ht : 0 < t) :
    ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
        (1 / μ.real A) * (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
          (∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
          (2 + Real.exp t + Real.exp (-t)) ^ (n - 1) ∧
      (1 / μ.real A) * (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
          (∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
          (2 + Real.exp t + Real.exp (-t)) ^ (n - 1) ≤
        (1 / μ.real A) * ((4 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
          Real.exp (t ^ 2 * n / 4) := by
  have hA_ne : A.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ by simp [h] at hA_pos
  have hmul := measureReal_mul_integral_exp_hammingSetDist_le hn μ A hA_ne c hmarg0 hc t ht
  refine ⟨?_, ?_⟩
  · have hdiv := div_le_div_of_nonneg_right hmul hA_pos.le
    rw [mul_div_cancel_left₀ _ hA_pos.ne'] at hdiv
    calc
      ∫ x, Real.exp (t * hammingSetDist x A) ∂μ
        ≤ ((1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
            (∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
            (2 + Real.exp t + Real.exp (-t)) ^ (n - 1)) / μ.real A := hdiv
      _ = (1 / μ.real A) * (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
            (∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
            (2 + Real.exp t + Real.exp (-t)) ^ (n - 1) := by ring
  · have h1 := half_add_cosh_half_le_exp_sq_div_four t
    have h2 := two_add_exp_add_exp_neg_pow_le t (n - 1)
    have h1_nonneg : 0 ≤ 1 / 2 + (Real.exp t + Real.exp (-t)) / 4 := by positivity
    have h2_nonneg : 0 ≤ (2 + Real.exp t + Real.exp (-t)) ^ (n - 1) := by positivity
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.Icc 2 n, c k ^ 2 :=
      Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
    have hinv_nonneg : 0 ≤ 1 / μ.real A := div_nonneg zero_le_one hA_pos.le
    have hexp_mul : Real.exp (t ^ 2 / 4) * Real.exp (t ^ 2 * ↑(n - 1) / 4) =
        Real.exp (t ^ 2 * ↑n / 4) := by
      rw [← Real.exp_add, Nat.cast_sub hn, Nat.cast_one]
      congr 1
      ring
    calc
      (1 / μ.real A) * (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
          (∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
          (2 + Real.exp t + Real.exp (-t)) ^ (n - 1)
        ≤ (1 / μ.real A) * Real.exp (t ^ 2 / 4) *
            (∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
            ((4 : ℝ) ^ (n - 1) * Real.exp (t ^ 2 * ↑(n - 1) / 4)) := by
          refine mul_le_mul ?_ h2 h2_nonneg ?_
          · refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 hinv_nonneg) hprod_nonneg
          · positivity
      _ = (1 / μ.real A) * ((4 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
            (Real.exp (t ^ 2 / 4) * Real.exp (t ^ 2 * ↑(n - 1) / 4)) := by
          ring
      _ = (1 / μ.real A) * ((4 : ℝ) ^ (n - 1) * ∏ k ∈ Finset.Icc 2 n, c k ^ 2) *
            Real.exp (t ^ 2 * n / 4) := by
          rw [hexp_mul]

/-! ### Non-vacuity and genuinely dependent cube witness -/

private def snoc3 (a b c : Bool) : Fin 3 → Bool :=
  Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c

private lemma snoc3_zero (a b c : Bool) : snoc3 a b c 0 = a := rfl
private lemma snoc3_one (a b c : Bool) : snoc3 a b c 1 = b := rfl
private lemma snoc3_two (a b c : Bool) : snoc3 a b c 2 = c := rfl

private lemma prefixProj_1_3_snoc3 (a b c : Bool) :
    prefixProj 1 3 (by decide) (snoc3 a b c) = Fin.snoc Fin.elim0 a := by
  ext i
  fin_cases i
  rfl

private lemma prefixProj_2_3_snoc3 (a b c : Bool) :
    prefixProj 2 3 (by decide) (snoc3 a b c) = Fin.snoc (Fin.snoc Fin.elim0 a) b := by
  ext i
  fin_cases i <;> rfl

private lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ x : Fin 3 → Bool, f x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f (snoc3 a b c) := by
  rw [sum_boolCube_succ]
  simp_rw [sum_boolCube_succ]
  have h0 : ∀ g : (Fin 0 → Bool) → M, ∑ x0 : Fin 0 → Bool, g x0 = g Fin.elim0 :=
    fun g ↦ Fintype.sum_eq_single Fin.elim0 fun y hy ↦ (hy (Subsingleton.elim y _)).elim
  simp_rw [h0, Fintype.sum_bool]
  ac_rfl

private def witnessNNWeight (x : Fin 3 → Bool) : NNReal :=
  (1 / 2) *
  (if x 0 = x 1 then 3 / 4 else 1 / 4) *
  (if x 1 = x 2 then 2 / 3 else 1 / 3)

private lemma witnessNNWeight_sum : ∑ x : Fin 3 → Bool, witnessNNWeight x = 1 := by
  rw [sum_fin3_bool]
  simp only [Fintype.sum_bool, witnessNNWeight, snoc3_zero, snoc3_one, snoc3_two]
  norm_num

private def witnessWeight (x : Fin 3 → Bool) : ENNReal :=
  (witnessNNWeight x : ENNReal)

private lemma witnessWeight_sum : ∑ x : Fin 3 → Bool, witnessWeight x = 1 := by
  have hsum : (↑(∑ x : Fin 3 → Bool, witnessNNWeight x) : ENNReal) =
      ∑ x : Fin 3 → Bool, witnessWeight x := by
    simp only [witnessWeight]
    push_cast
    rfl
  rw [← hsum, witnessNNWeight_sum, ENNReal.coe_one]

private def witnessPMF : PMF (Fin 3 → Bool) :=
  PMF.ofFintype witnessWeight witnessWeight_sum

private def witnessMeasure : Measure (Fin 3 → Bool) :=
  witnessPMF.toMeasure

private instance instIsProbabilityMeasureWitness : IsProbabilityMeasure witnessMeasure :=
  PMF.toMeasure.isProbabilityMeasure witnessPMF

private lemma witnessMeasure_real_singleton (x : Fin 3 → Bool) :
    witnessMeasure.real {x} = (1 / 2 : ℝ) *
      (if x 0 = x 1 then 3 / 4 else 1 / 4) *
      (if x 1 = x 2 then 2 / 3 else 1 / 3) := by
  rw [Measure.real_def, witnessMeasure,
    PMF.toMeasure_apply_singleton witnessPMF x (measurableSet_singleton x)]
  change (PMF.ofFintype witnessWeight witnessWeight_sum x).toReal = _
  rw [PMF.ofFintype_apply, witnessWeight, ENNReal.coe_toReal, witnessNNWeight]
  split_ifs <;> norm_num

private lemma witnessMeasure_real_set (S : Set (Fin 3 → Bool)) :
    witnessMeasure.real S =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        S.indicator (fun _ ↦ (1 : ℝ)) (snoc3 a b c) *
          ((1 / 2 : ℝ) * (if a = b then 3 / 4 else 1 / 4) * (if b = c then 2 / 3 else 1 / 3)) := by
  rw [measureReal_eq_sum_indicator, sum_fin3_bool]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  rw [witnessMeasure_real_singleton, snoc3_zero, snoc3_one, snoc3_two]

private lemma witness_prefix1_apply (a : Bool) :
    (prefixMeasure (by decide : 1 ≤ 3) witnessMeasure).real {Fin.snoc Fin.elim0 a} = 1 / 2 := by
  classical
  rw [prefixMeasure_def, Measure.real_def,
    Measure.map_apply (f := prefixProj 1 3 (by decide))
      (measurable_prefixProj 1 3 (by decide)) (measurableSet_singleton _),
    ← Measure.real_def, witnessMeasure_real_set]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, prefixProj_1_3_snoc3,
    Fintype.sum_bool]
  cases a <;> simp <;> norm_num

private lemma witness_prefix2_apply (a b : Bool) :
    (prefixMeasure (by decide : 2 ≤ 3) witnessMeasure).real
      {Fin.snoc (Fin.snoc Fin.elim0 a) b} = if a = b then 3 / 8 else 1 / 8 := by
  classical
  rw [prefixMeasure_def, Measure.real_def,
    Measure.map_apply (f := prefixProj 2 3 (by decide))
      (measurable_prefixProj 2 3 (by decide)) (measurableSet_singleton _),
    ← Measure.real_def, witnessMeasure_real_set]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, prefixProj_2_3_snoc3,
    Fintype.sum_bool]
  cases a <;> cases b <;> simp <;> norm_num

private lemma snoc3_apply (a b c : Bool) (i : Fin 3) :
    snoc3 a b c i = match i with | 0 => a | 1 => b | 2 => c := by
  fin_cases i <;> rfl

private lemma witness_coord (i : Fin 3) :
    (coordMeasure witnessMeasure i).real {false} = 1 / 2 := by
  classical
  rw [coordMeasure_def, Measure.real_def,
    Measure.map_apply (f := fun x : Fin 3 → Bool ↦ x i)
      (measurable_pi_apply i) (measurableSet_singleton false),
    ← Measure.real_def, witnessMeasure_real_set]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, snoc3_apply,
    Fintype.sum_bool]
  fin_cases i <;> simp <;> norm_num

private lemma witness_condProbBit_1 (a b : Bool) :
    condProbBit (by decide : 1 + 1 ≤ 3) witnessMeasure (Fin.snoc Fin.elim0 a) b =
      if a = b then 3 / 4 else 1 / 4 := by
  rw [condProbBit_def]
  have h1 : (prefixMeasure (Nat.le_of_succ_le (by decide : 1 + 1 ≤ 3)) witnessMeasure).real
      {Fin.snoc Fin.elim0 a} = 1 / 2 := witness_prefix1_apply a
  have h2 : (prefixMeasure (by decide : 1 + 1 ≤ 3) witnessMeasure).real
      {Fin.snoc (Fin.snoc Fin.elim0 a) b} = if a = b then 3 / 8 else 1 / 8 :=
    witness_prefix2_apply a b
  rw [h1, h2]
  cases a <;> cases b <;> norm_num

private lemma witness_condProbBit_2 (a b d : Bool) :
    condProbBit (by decide : 2 + 1 ≤ 3) witnessMeasure
      (Fin.snoc (Fin.snoc Fin.elim0 a) b) d = if b = d then 2 / 3 else 1 / 3 := by
  rw [condProbBit_def]
  have h1 : (prefixMeasure (Nat.le_of_succ_le (by decide : 2 + 1 ≤ 3)) witnessMeasure).real
      {Fin.snoc (Fin.snoc Fin.elim0 a) b} = if a = b then 3 / 8 else 1 / 8 :=
    witness_prefix2_apply a b
  have h2 : (prefixMeasure (by decide : 2 + 1 ≤ 3) witnessMeasure).real
      {Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) d} =
      witnessMeasure.real {snoc3 a b d} := by
    rw [prefixMeasure_le_refl]
    rfl
  rw [h1, h2, witnessMeasure_real_singleton, snoc3_zero, snoc3_one, snoc3_two]
  cases a <;> cases b <;> cases d <;> norm_num

private lemma witness_condProbBit_le :
    ∀ (k : ℕ) (hk : k + 1 ≤ 3), 1 ≤ k → ∀ x' b,
      condProbBit hk witnessMeasure x' b ≤ if k + 1 = 2 then (3 / 4 : ℝ) else 2 / 3 := by
  intro k hk hk1 x' b
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · have hx' : x' = Fin.snoc Fin.elim0 (x' 0) := by ext i; fin_cases i; rfl
    rw [hx', witness_condProbBit_1]
    cases x' 0 <;> cases b <;> norm_num
  · have hx' : x' = Fin.snoc (Fin.snoc Fin.elim0 (x' 0)) (x' 1) := by
      ext i
      fin_cases i <;> rfl
    rw [hx', witness_condProbBit_2]
    cases x' 1 <;> cases b <;> norm_num

private def witnessSetFinset : Finset (Fin 3 → Bool) :=
  {snoc3 false false false, snoc3 false false true}

private def witnessSet : Set (Fin 3 → Bool) :=
  (witnessSetFinset : Set (Fin 3 → Bool))

private lemma snoc3_eq_iff (a₁ b₁ c₁ a₂ b₂ c₂ : Bool) :
    snoc3 a₁ b₁ c₁ = snoc3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  simp [snoc3, and_assoc]

private lemma witnessSet_measureReal : witnessMeasure.real witnessSet = 3 / 8 := by
  rw [witnessMeasure_real_set]
  simp only [witnessSet, Set.indicator_apply, Finset.mem_coe, witnessSetFinset,
    Finset.mem_insert, Finset.mem_singleton, snoc3_eq_iff, Fintype.sum_bool]
  norm_num

private lemma witnessSet_inf'_eq (a b c : Bool) :
    witnessSetFinset.inf' ⟨snoc3 false false false, by decide⟩
        (fun y ↦ hammingDist (snoc3 a b c) y) =
      if a = false ∧ b = false then 0 else if a = true ∧ b = true then 2 else 1 := by
  cases a <;> cases b <;> cases c <;> decide

private lemma witnessSet_dist_snoc3 (a b c : Bool) :
    hammingSetDist (snoc3 a b c) witnessSet =
      if a = false ∧ b = false then 0 else if a = true ∧ b = true then 2 else 1 := by
  rw [witnessSet, hammingSetDist_eq_inf' _ witnessSetFinset ⟨snoc3 false false false, by decide⟩,
    witnessSet_inf'_eq]
  split_ifs <;> simp

private lemma witness_integral_at_one :
    ∫ x, Real.exp (1 * hammingSetDist x witnessSet) ∂witnessMeasure =
      3 / 8 + (1 / 4 : ℝ) * Real.exp 1 + (3 / 8 : ℝ) * Real.exp 2 := by
  rw [integral_boolCube_eq_sum, sum_fin3_bool]
  simp only [Fintype.sum_bool, witnessMeasure_real_singleton, witnessSet_dist_snoc3,
    snoc3_zero, snoc3_one, snoc3_two]
  norm_num
  ring

/-- Non-vacuity and intended-domain witness: there exists a genuinely dependent (non-product)
probability measure `μ` on `Fin 3 → Bool`, a subset `A` of positive measure, and uniform
conditional bounds `c` satisfying `c 2 ≥ c 3 > 1 / 2` and `c k ≤ 1`, for which the exponential
moment inequalities for `hammingSetDist` hold strictly. -/
theorem exists_nontrivial_dependent_cube_witness :
    ∃ (μ : Measure (Fin 3 → Bool)) (_ : IsProbabilityMeasure μ)
      (A : Set (Fin 3 → Bool)) (c : ℕ → ℝ),
      (coordMeasure μ ⟨0, by decide⟩).real {false} = 1 / 2 ∧
      (∀ (k : ℕ) (hk : k + 1 ≤ 3), 1 ≤ k → ∀ x' b, condProbBit hk μ x' b ≤ c (k + 1)) ∧
      (∀ k, 2 ≤ k → k ≤ 3 → c k ≤ 1) ∧
      (1 / 2 < c 3 ∧ c 3 ≤ c 2) ∧
      0 < μ.real A ∧
      (∃ x : Fin 3 → Bool, μ.real {x} ≠ ∏ i : Fin 3, (coordMeasure μ i).real {x i}) ∧
      (∃ (x' : Fin 1 → Bool) (b : Bool),
        condDev (by decide : 1 + 1 ≤ 3) μ x' b ≠ 0) ∧
      (∀ t : ℝ, 0 < t →
        ∫ x, Real.exp (t * hammingSetDist x A) ∂μ ≤
            (1 / μ.real A) * (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
              (∏ k ∈ Finset.Icc 2 3, c k ^ 2) *
              (2 + Real.exp t + Real.exp (-t)) ^ (3 - 1) ∧
          (1 / μ.real A) * (1 / 2 + (Real.exp t + Real.exp (-t)) / 4) *
              (∏ k ∈ Finset.Icc 2 3, c k ^ 2) *
              (2 + Real.exp t + Real.exp (-t)) ^ (3 - 1) ≤
            (1 / μ.real A) * ((4 : ℝ) ^ (3 - 1) * ∏ k ∈ Finset.Icc 2 3, c k ^ 2) *
              Real.exp (t ^ 2 * 3 / 4)) ∧
      (∫ x, Real.exp (1 * hammingSetDist x A) ∂μ <
          (1 / μ.real A) * (1 / 2 + (Real.exp 1 + Real.exp (-1)) / 4) *
            (∏ k ∈ Finset.Icc 2 3, c k ^ 2) *
            (2 + Real.exp 1 + Real.exp (-1)) ^ (3 - 1) ∧
        (1 / μ.real A) * (1 / 2 + (Real.exp 1 + Real.exp (-1)) / 4) *
            (∏ k ∈ Finset.Icc 2 3, c k ^ 2) *
            (2 + Real.exp 1 + Real.exp (-1)) ^ (3 - 1) <
          (1 / μ.real A) * ((4 : ℝ) ^ (3 - 1) * ∏ k ∈ Finset.Icc 2 3, c k ^ 2) *
            Real.exp ((1 : ℝ) ^ 2 * 3 / 4)) := by
  let c : ℕ → ℝ := fun k ↦ if k = 2 then 3 / 4 else 2 / 3
  have hc_le : ∀ k, 2 ≤ k → k ≤ 3 → c k ≤ 1 := by
    intro k hk2 hk3
    have hk_cases : k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl <;> simp [c] <;> norm_num
  refine ⟨witnessMeasure, instIsProbabilityMeasureWitness, witnessSet, c,
    witness_coord 0, witness_condProbBit_le, hc_le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [c]
    norm_num
  · rw [witnessSet_measureReal]
    norm_num
  · refine ⟨snoc3 false false false, ?_⟩
    rw [witnessMeasure_real_singleton, snoc3_zero, snoc3_one, snoc3_two,
      Fin.prod_univ_three]
    simp only [snoc3_zero, snoc3_one, snoc3_two, witness_coord]
    norm_num
  · refine ⟨Fin.snoc Fin.elim0 false, false, ?_⟩
    rw [condDev_def, witness_condProbBit_1, witness_coord ⟨1, by decide⟩]
    norm_num
  · intro t ht
    exact integral_exp_hammingSetDist_le (by decide) witnessMeasure witnessSet
      (by rw [witnessSet_measureReal]; norm_num) c (witness_coord 0)
      witness_condProbBit_le t ht
  · have hicc : Finset.Icc 2 3 = {2, 3} := by decide
    have hprod : ∏ k ∈ Finset.Icc 2 3, c k ^ 2 = 1 / 4 := by
      rw [hicc, Finset.prod_pair (by decide)]
      simp [c]
      norm_num
    rw [witness_integral_at_one, witnessSet_measureReal, hprod]
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have he_inv_gt : (2.7182818286 : ℝ)⁻¹ < Real.exp (-1) := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ he_pos he_lt
    have he_inv_lt : Real.exp (-1) < (2.7182818283 : ℝ)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) he_gt
    have he2_lt : Real.exp 2 < (2.7182818286 : ℝ) ^ 2 := by
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h2]
      exact sq_lt_sq' (by linarith) he_lt
    refine ⟨?_, ?_⟩
    · have hbase_gt : (5 : ℝ) < 2 + Real.exp 1 + Real.exp (-1) := by linarith
      have hpow_gt : (125 : ℝ) < (2 + Real.exp 1 + Real.exp (-1)) ^ 3 := by
        calc
          (125 : ℝ) = 5 ^ 3 := by norm_num
          _ < (2 + Real.exp 1 + Real.exp (-1)) ^ 3 :=
              pow_lt_pow_left₀ hbase_gt (by norm_num) (by decide)
      have hmid_eq : (1 / (3 / 8 : ℝ)) * (1 / 2 + (Real.exp 1 + Real.exp (-1)) / 4) *
          (1 / 4 : ℝ) * (2 + Real.exp 1 + Real.exp (-1)) ^ (3 - 1) =
          (1 / 6 : ℝ) * (2 + Real.exp 1 + Real.exp (-1)) ^ 3 := by
        norm_num
        ring
      rw [hmid_eq]
      linarith
    · have hmid_eq : (1 / (3 / 8 : ℝ)) * (1 / 2 + (Real.exp 1 + Real.exp (-1)) / 4) *
          (1 / 4 : ℝ) * (2 + Real.exp 1 + Real.exp (-1)) ^ (3 - 1) =
          (32 / 3 : ℝ) * ((2 + Real.exp 1 + Real.exp (-1)) / 4) ^ 3 := by
        norm_num
        ring
      have hrhs_eq : (1 / (3 / 8 : ℝ)) * ((4 : ℝ) ^ (3 - 1) * (1 / 4 : ℝ)) *
          Real.exp ((1 : ℝ) ^ 2 * 3 / 4) =
          (32 / 3 : ℝ) * Real.exp (1 / 4) ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [hmid_eq, hrhs_eq]
      refine mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ?_ (by positivity) (by decide)) (by norm_num)
      have h4_lt : ((2 + Real.exp 1 + Real.exp (-1)) / 4) ^ 4 < Real.exp (1 / 4) ^ 4 := by
        have hexp4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [hexp4]
        have hsum_lt : (2 + Real.exp 1 + Real.exp (-1)) / 4 <
            (2 + 2.7182818286 + (2.7182818283 : ℝ)⁻¹) / 4 := by
          linarith
        have hpow4 : ((2 + Real.exp 1 + Real.exp (-1)) / 4) ^ 4 <
            ((2 + 2.7182818286 + (2.7182818283 : ℝ)⁻¹) / 4) ^ 4 :=
          pow_lt_pow_left₀ hsum_lt (by positivity) (by decide)
        have hnum : ((2 + 2.7182818286 + (2.7182818283 : ℝ)⁻¹) / 4) ^ 4 < 2.7182818283 := by
          norm_num
        exact hpow4.trans (hnum.trans he_gt)
      exact lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le h4_lt

end Papers.arxiv_2408_02540

end

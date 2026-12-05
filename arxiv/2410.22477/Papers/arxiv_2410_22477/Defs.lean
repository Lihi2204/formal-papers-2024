module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.Distributional.Search
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Preliminaries for Average-Case OV and Closest Pair

This module formalizes the foundational definitions and preliminary concentration bounds of
Josh Alman, Alexandr Andoni, and Hengjie Zhang, *Faster Algorithms for Average-Case Orthogonal
Vectors and Closest Pair Problems* (`arXiv:2410.22477`).

## Main definitions

* `OVConjecture`: the low-dimension Orthogonal Vectors Conjecture (Conjecture 1.1,
  `main.tex:162-164`) stated on `Cslib.Complexity.OV`.
* `bitInnerProd`, `hammingDist`: inner product and Hamming distance on `{0, 1}^d`.
* `bernoulliBitPMF`, `bernoulliVecPMF`, `ovDistribution`, `ovAccepts`, `ovProblem`:
  the average-case Orthogonal Vectors problem `OV(p)_{n,d}` (Definition 1.2, `def:ov`).
* `cpDistribution`, `cpAccepts`, `cpProblem`: the average-case Closest Pair problem `CP_{n,d}`
  (Definition 1.4, `def:cp`).
* `ovPoly`, `ovGroupSum`, `ovPolyInt`, `ovGroupSumInt`: the real and integer-centered polynomials
  `Q(z) = (z - p^2 d)^q` and group sums `A_{i,j} = ∑_{x ∈ X_i} Q(⟨x, y_j⟩)` (Section 2.2).
* `cpPadX`, `cpPadY`, `cpPoly`, `cpPolyInt`, `cpGroupSum`: the `2d`-dimensional Hamming-to-inner-
  product padding and polynomial `Q(z) = (z - d/2)^q` (Section 3).

## Main results

* `chernoff_bound`: the two-sided multiplicative Chernoff bound (Lemma 2.1, `lem:chernoff`),
  instantiated from `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`.
* `bitInnerProd_cpPad`: `⟨cpPadX u, cpPadY v⟩ = hammingDist u v` (Section 3.1, `main.tex:434`).
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.Probability
open scoped NNReal ENNReal BigOperators

/-! ### Conjecture 1.1: Orthogonal Vectors Conjecture (`main.tex:162-164`) -/

/-- The subset of Orthogonal Vectors instances whose two lists each have size `n` and whose
dimension is at most `⌊c * log₂ n⌋`. -/
def ovLowDim (c : ℝ) : Set (List (List Bool) × List (List Bool)) :=
  {p | p ∈ Cslib.Complexity.OV ∧ p.1.length = p.2.length ∧
    (Cslib.Complexity.OV.dim p : ℝ) ≤ c * Real.logb 2 (p.1.length : ℝ)}

/-- **Orthogonal Vectors Conjecture** (Conjecture 1.1, `main.tex:162-164`): for every `δ > 0`,
there exists `c > 0` such that Orthogonal Vectors in dimension `d = c log₂ n` cannot be solved
in time `O(n ^ (2 - δ))`. -/
def OVConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
    ¬Cslib.Complexity.DecidableInTimeO (ovLowDim c) Cslib.Complexity.encOV
      (fun p => ((p.1.length : ℕ) : ℝ) ^ (2 - δ))

/-! ### Bit-vector inner product and Hamming distance -/

/-- The integer inner product `⟨x, y⟩ = ∑ k, x_k · y_k` of two Boolean vectors in `{0, 1}^d`. -/
def bitInnerProd {d : ℕ} (x y : Fin d → Bool) : ℕ :=
  ∑ k : Fin d, if x k && y k then 1 else 0

/-- The Hamming weight `‖x‖₁` of a Boolean vector `x ∈ {0, 1}^d`. -/
def hammingWeight {d : ℕ} (x : Fin d → Bool) : ℕ :=
  ∑ k : Fin d, if x k then 1 else 0

/-- The Hamming distance `‖u - v‖₁` between two Boolean vectors `u, v ∈ {0, 1}^d`. -/
def hammingDist {d : ℕ} (u v : Fin d → Bool) : ℕ :=
  ∑ k : Fin d, if u k != v k then 1 else 0

/-- Explicit sum formula for `bitInnerProd`. -/
theorem bitInnerProd_eq_sum {d : ℕ} (x y : Fin d → Bool) :
    bitInnerProd x y = ∑ k : Fin d, if x k && y k then 1 else 0 := by
  unfold bitInnerProd; rfl

/-- Inner product is symmetric. -/
theorem bitInnerProd_comm {d : ℕ} (x y : Fin d → Bool) :
    bitInnerProd x y = bitInnerProd y x := by
  simp only [bitInnerProd, Bool.and_comm]

/-- Inner product is bounded by the dimension. -/
theorem bitInnerProd_le {d : ℕ} (x y : Fin d → Bool) :
    bitInnerProd x y ≤ d := by
  calc bitInnerProd x y ≤ ∑ _k : Fin d, 1 := Finset.sum_le_sum fun k _ => by
          cases x k <;> cases y k <;> decide
    _ = d := by simp

/-- Inner product vanishes iff no coordinate has both entries equal to `true`. -/
theorem bitInnerProd_eq_zero_iff {d : ℕ} (x y : Fin d → Bool) :
    bitInnerProd x y = 0 ↔ ∀ k : Fin d, x k = false ∨ y k = false := by
  simp only [bitInnerProd, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  constructor
  · intro h k
    have hk := h k
    cases hx : x k <;> cases hy : y k <;> simp_all
  · intro h k
    rcases h k with hx | hy
    · simp [hx]
    · simp [hy]

/-- Hamming weight is bounded by the dimension. -/
theorem hammingWeight_le {d : ℕ} (x : Fin d → Bool) :
    hammingWeight x ≤ d := by
  calc hammingWeight x ≤ ∑ _k : Fin d, 1 := Finset.sum_le_sum fun k _ => by
          cases x k <;> decide
    _ = d := by simp

/-- Hamming distance is symmetric. -/
theorem hammingDist_comm {d : ℕ} (u v : Fin d → Bool) :
    hammingDist u v = hammingDist v u := by
  refine Finset.sum_congr rfl fun k _ => ?_
  cases u k <;> cases v k <;> decide

/-- Hamming distance is bounded by the dimension. -/
theorem hammingDist_le {d : ℕ} (u v : Fin d → Bool) :
    hammingDist u v ≤ d := by
  calc hammingDist u v ≤ ∑ _k : Fin d, 1 := Finset.sum_le_sum fun k _ => by
          cases u k <;> cases v k <;> decide
    _ = d := by simp

/-- Real cast of `bitInnerProd`. -/
theorem bitInnerProd_cast {d : ℕ} (x y : Fin d → Bool) :
    (bitInnerProd x y : ℝ) = ∑ k : Fin d, if x k && y k then (1 : ℝ) else 0 := by
  simp [bitInnerProd]

/-- `bitInnerProd x y` equals the number of coordinates where both `x` and `y` are `true`. -/
theorem bitInnerProd_eq_card_filter {d : ℕ} (x y : Fin d → Bool) :
    bitInnerProd x y = (Finset.univ.filter fun k : Fin d => x k && y k).card := by
  rw [Finset.card_filter]
  rfl

/-- Real cast of `hammingWeight`. -/
theorem hammingWeight_cast {d : ℕ} (x : Fin d → Bool) :
    (hammingWeight x : ℝ) = ∑ k : Fin d, if x k then (1 : ℝ) else 0 := by
  simp [hammingWeight]

/-- Real cast of `hammingDist`. -/
theorem hammingDist_cast {d : ℕ} (u v : Fin d → Bool) :
    (hammingDist u v : ℝ) = ∑ k : Fin d, if u k != v k then (1 : ℝ) else 0 := by
  simp [hammingDist]

/-! ### Definition 1.2: Average-Case Orthogonal Vectors (`def:ov`, `main.tex:179-181`) -/

/-- Single-bit `Bernoulli(p)` distribution for `p ∈ [0, 1]`, setting the bit to `true` (`1`)
with probability `p` and `false` (`0`) otherwise. -/
noncomputable def bernoulliBitPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => ENNReal.ofReal (if b then p else 1 - p), by
    have hsum : ∑ b : Bool, ENNReal.ofReal (if b then p else 1 - p) = 1 := by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Evaluating `bernoulliBitPMF` at `true`. -/
@[simp]
theorem bernoulliBitPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBitPMF p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal (if true then p else 1 - p)).toReal = p
  simp [ENNReal.toReal_ofReal hp0]

/-- Evaluating `bernoulliBitPMF` at `false`. -/
@[simp]
theorem bernoulliBitPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliBitPMF p hp0 hp1 false).toReal = 1 - p := by
  change (ENNReal.ofReal (if false then p else 1 - p)).toReal = 1 - p
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Distribution of a single random vector `x ∈ {0, 1}^d` whose coordinates are i.i.d.
`Bernoulli(p)`. -/
noncomputable def bernoulliVecPMF (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin d → Bool) :=
  Cslib.Probability.PMF.iid (bernoulliBitPMF p hp0 hp1) d

/-- Coordinate factorization of `bernoulliVecPMF` as an i.i.d. product of `bernoulliBitPMF`. -/
theorem bernoulliVecPMF_eq_iid (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliVecPMF d p hp0 hp1 = Cslib.Probability.PMF.iid (bernoulliBitPMF p hp0 hp1) d := by
  rfl

/-- Product distribution on two independent families `X, Y : Fin n → Fin d → Bool` of `n`
i.i.d. `Bernoulli(p)` vectors each (Definition 1.2, `def:ov`). -/
noncomputable def ovDistribution (n d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) :=
  (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
    (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map fun Y => (X, Y)

/-- Factorization of `ovDistribution` into two independent `n`-vector i.i.d. families. -/
theorem ovDistribution_eq_pair (n d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ovDistribution n d p hp0 hp1 =
      (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).bind fun X =>
        (Cslib.Probability.PMF.iid (bernoulliVecPMF d p hp0 hp1) n).map fun Y => (X, Y) := by
  rfl

/-- Acceptance relation for `OV(p)_{n,d}`: output `some (i, j)` must exhibit an orthogonal pair
`⟨X i, Y j⟩ = 0`, and output `none` is valid iff no orthogonal pair exists. -/
def ovAccepts {n d : ℕ}
    (inst : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool))
    (ans : Option (Fin n × Fin n)) : Prop :=
  match ans with
  | some (i, j) => bitInnerProd (inst.1 i) (inst.2 j) = 0
  | none => ∀ i j : Fin n, bitInnerProd (inst.1 i) (inst.2 j) ≠ 0

/-- Characterization of `ovAccepts` on `some (i, j)`. -/
@[simp]
theorem ovAccepts_some {n d : ℕ}
    (inst : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) (i j : Fin n) :
    ovAccepts inst (some (i, j)) ↔ bitInnerProd (inst.1 i) (inst.2 j) = 0 := by
  rfl

/-- Characterization of `ovAccepts` on `none`. -/
@[simp]
theorem ovAccepts_none {n d : ℕ}
    (inst : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) :
    ovAccepts inst none ↔ ∀ i j : Fin n, bitInnerProd (inst.1 i) (inst.2 j) ≠ 0 := by
  rfl

/-- **Definition 1.2 (`OV(p)_{n,d}`, `def:ov`, `main.tex:179-181`)**: the distributional search
problem of finding an orthogonal pair `(X i, Y j)` if one exists, or certifying that none
exists, on two sets of `n` i.i.d. `Bernoulli(p)` vectors in `{0, 1}^d`. -/
noncomputable def ovProblem (n d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    DistributionalSearchProblem
      ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool))
      ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool))
      (Option (Fin n × Fin n)) :=
  DistributionalSearchProblem.ofRelation (ovDistribution n d p hp0 hp1) ovAccepts

/-- Unfolding `ovProblem` to `DistributionalSearchProblem.ofRelation`. -/
theorem ovProblem_eq_ofRelation (n d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ovProblem n d p hp0 hp1 =
      DistributionalSearchProblem.ofRelation (ovDistribution n d p hp0 hp1) ovAccepts := by
  rfl

/-! ### Definition 1.4: Average-Case Closest Pair (`def:cp`, `main.tex:217-219`) -/

/-- Distribution of a single uniformly random vector in `{0, 1}^d`. -/
noncomputable def uniformVecPMF (d : ℕ) : PMF (Fin d → Bool) :=
  PMF.uniformOfFintype (Fin d → Bool)

/-- Pointwise probability mass of `uniformVecPMF`. -/
theorem uniformVecPMF_apply (d : ℕ) (x : Fin d → Bool) :
    uniformVecPMF d x = ((2 : ℝ≥0∞) ^ d)⁻¹ := by
  unfold uniformVecPMF
  simp [PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.card_fin]

/-- Uniform distribution on two independent sets `X, Y` of `n` vectors each from `{0, 1}^d`
(Definition 1.4, `def:cp`). -/
noncomputable def cpDistribution (n d : ℕ) :
    PMF ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) :=
  (Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
    (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun Y => (X, Y)

/-- Factorization of `cpDistribution` into two independent uniform `n`-vector families. -/
theorem cpDistribution_eq_pair (n d : ℕ) :
    cpDistribution n d =
      (Cslib.Probability.PMF.iid (uniformVecPMF d) n).bind fun X =>
        (Cslib.Probability.PMF.iid (uniformVecPMF d) n).map fun Y => (X, Y) := by
  rfl

/-- Acceptance relation for `CP_{n,d}`: output `(i, j)` must achieve the minimum Hamming
distance among all pairs in `X × Y`. -/
def cpAccepts {n d : ℕ}
    (inst : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool))
    (ans : Fin n × Fin n) : Prop :=
  ∀ i j : Fin n, hammingDist (inst.1 ans.1) (inst.2 ans.2) ≤ hammingDist (inst.1 i) (inst.2 j)

/-- Characterization of `cpAccepts`. -/
theorem cpAccepts_iff {n d : ℕ}
    (inst : (Fin n → Fin d → Bool) × (Fin n → Fin d → Bool)) (ans : Fin n × Fin n) :
    cpAccepts inst ans ↔
      ∀ i j : Fin n,
        hammingDist (inst.1 ans.1) (inst.2 ans.2) ≤ hammingDist (inst.1 i) (inst.2 j) := by
  rfl

/-- **Definition 1.4 (`CP_{n,d}`, `def:cp`, `main.tex:217-219`)**: the distributional search
problem of outputting a pair `(i, j)` minimizing `‖X i - Y j‖₁` on two sets of `n` uniformly
random vectors in `{0, 1}^d`. -/
noncomputable def cpProblem (n d : ℕ) :
    DistributionalSearchProblem
      ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool))
      ((Fin n → Fin d → Bool) × (Fin n → Fin d → Bool))
      (Fin n × Fin n) :=
  DistributionalSearchProblem.ofRelation (cpDistribution n d) cpAccepts

/-- Unfolding `cpProblem` to `DistributionalSearchProblem.ofRelation`. -/
theorem cpProblem_eq_ofRelation (n d : ℕ) :
    cpProblem n d =
      DistributionalSearchProblem.ofRelation (cpDistribution n d) cpAccepts := by
  rfl

/-! ### Polynomials and group sums (Sections 2.2 and 3.1) -/

/-- The single-variable OV polynomial `Q(z) = (z - p² d)^q` over `ℝ` (Section 2.2,
`main.tex:289`). -/
def ovPoly (p : ℝ) (d q : ℕ) (z : ℝ) : ℝ :=
  (z - p ^ 2 * (d : ℝ)) ^ q

/-- The group sum `A_{i,j} = ∑_{x ∈ X_i} Q(⟨x, y_j⟩)` over a group `X_i` of `s` vectors and
a vector `y_j` (Section 2.2.1, `main.tex:292`). -/
def ovGroupSum {s d : ℕ} (p : ℝ) (q : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) : ℝ :=
  ∑ l : Fin s, ovPoly p d q (bitInnerProd (grp l) y : ℝ)

/-- Expansion of `ovGroupSum` as a sum of `q`-th powers. -/
theorem ovGroupSum_eq_sum {s d : ℕ} (p : ℝ) (q : ℕ) (grp : Fin s → Fin d → Bool)
    (y : Fin d → Bool) :
    ovGroupSum p q grp y =
      ∑ l : Fin s, ((bitInnerProd (grp l) y : ℝ) - p ^ 2 * (d : ℝ)) ^ q := by
  rfl

/-- Integer-centered OV polynomial `Q_ℤ(z) = (z - r)^q` over `ℤ` for integer evaluation via
Lemma 2.2 (`r = ⌊p² d⌋`). -/
def ovPolyInt (r q : ℕ) (z : ℤ) : ℤ :=
  (z - (r : ℤ)) ^ q

/-- Integer-centered group sum `A^ℤ_{i,j} = ∑_{x ∈ X_i} (⟨x, y_j⟩ - r)^q`. -/
def ovGroupSumInt {s d : ℕ} (r q : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) : ℤ :=
  ∑ l : Fin s, ovPolyInt r q (bitInnerProd (grp l) y : ℤ)

/-- Expansion of `ovGroupSumInt` as a sum of `q`-th powers. -/
theorem ovGroupSumInt_eq_sum {s d : ℕ} (r q : ℕ) (grp : Fin s → Fin d → Bool)
    (y : Fin d → Bool) :
    ovGroupSumInt r q grp y = ∑ l : Fin s, ((bitInnerProd (grp l) y : ℤ) - (r : ℤ)) ^ q := by
  rfl

/-- Nonnegativity of `ovPoly` for even degree `q`. -/
theorem ovPoly_nonneg {p : ℝ} {d q : ℕ} (hq : Even q) (z : ℝ) :
    0 ≤ ovPoly p d q z :=
  hq.pow_nonneg _

/-- Nonnegativity of `ovPolyInt` for even degree `q`. -/
theorem ovPolyInt_nonneg {r q : ℕ} (hq : Even q) (z : ℤ) :
    0 ≤ ovPolyInt r q z :=
  hq.pow_nonneg _

/-- Correctness of the OV threshold test (Section 2.2.1, `main.tex:300`): if some `x ∈ X_i` is
orthogonal to `y`, then `A_{i,j} ≥ (p² d)^q` for even `q`. -/
theorem ovGroupSum_ge_of_orthogonal {s d : ℕ} {p : ℝ} {q : ℕ} (hq : Even q)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool)
    {l : Fin s} (horth : bitInnerProd (grp l) y = 0) :
    (p ^ 2 * (d : ℝ)) ^ q ≤ ovGroupSum p q grp y := by
  have hsingle : ovPoly p d q (bitInnerProd (grp l) y : ℝ) = (p ^ 2 * (d : ℝ)) ^ q := by
    simp only [ovPoly, horth, Nat.cast_zero, zero_sub]
    exact hq.neg_pow _
  rw [← hsingle]
  exact Finset.single_le_sum (f := fun k => ovPoly p d q (bitInnerProd (grp k) y : ℝ))
    (fun k _ => ovPoly_nonneg hq _) (Finset.mem_univ l)

/-- Integer-centered correctness of the OV threshold test: if some `x ∈ X_i` is orthogonal to `y`,
then `A^ℤ_{i,j} ≥ r^q` for even `q`. -/
theorem ovGroupSumInt_ge_of_orthogonal {s d : ℕ} {r q : ℕ} (hq : Even q)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool)
    {l : Fin s} (horth : bitInnerProd (grp l) y = 0) :
    ((r : ℤ) ^ q) ≤ ovGroupSumInt r q grp y := by
  have hsingle : ovPolyInt r q (bitInnerProd (grp l) y : ℤ) = (r : ℤ) ^ q := by
    simp only [ovPolyInt, horth, Nat.cast_zero, zero_sub]
    exact hq.neg_pow _
  rw [← hsingle]
  exact Finset.single_le_sum (f := fun k => ovPolyInt r q (bitInnerProd (grp k) y : ℤ))
    (fun k _ => ovPolyInt_nonneg hq _) (Finset.mem_univ l)

/-- Left padding `x = (u, 1_d - u) ∈ {0, 1}^{2d}` for Closest Pair (Section 3.1,
`main.tex:434`). -/
def cpPadX {d : ℕ} (u : Fin d → Bool) : Fin (d + d) → Bool :=
  Fin.addCases u (fun k => !u k)

/-- Left half of `cpPadX u`. -/
theorem cpPadX_castAdd {d : ℕ} (u : Fin d → Bool) (k : Fin d) :
    cpPadX u (Fin.castAdd d k) = u k := by
  unfold cpPadX; exact Fin.addCases_left k

/-- Right half of `cpPadX u`. -/
theorem cpPadX_natAdd {d : ℕ} (u : Fin d → Bool) (k : Fin d) :
    cpPadX u (Fin.natAdd d k) = !u k := by
  unfold cpPadX; exact Fin.addCases_right k

/-- Right padding `y = (1_d - v, v) ∈ {0, 1}^{2d}` for Closest Pair (Section 3.1,
`main.tex:434`). -/
def cpPadY {d : ℕ} (v : Fin d → Bool) : Fin (d + d) → Bool :=
  Fin.addCases (fun k => !v k) v

/-- Left half of `cpPadY v`. -/
theorem cpPadY_castAdd {d : ℕ} (v : Fin d → Bool) (k : Fin d) :
    cpPadY v (Fin.castAdd d k) = !v k := by
  unfold cpPadY; exact Fin.addCases_left k

/-- Right half of `cpPadY v`. -/
theorem cpPadY_natAdd {d : ℕ} (v : Fin d → Bool) (k : Fin d) :
    cpPadY v (Fin.natAdd d k) = v k := by
  unfold cpPadY; exact Fin.addCases_right k

/-- **Padding identity** (Section 3.1, `main.tex:434`): `⟨cpPadX u, cpPadY v⟩ = ‖u - v‖₁`. -/
theorem bitInnerProd_cpPad {d : ℕ} (u v : Fin d → Bool) :
    bitInnerProd (cpPadX u) (cpPadY v) = hammingDist u v := by
  unfold bitInnerProd hammingDist cpPadX cpPadY
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases u k <;> cases v k <;> decide

/-- The single-variable CP polynomial `Q(z) = (z - d/2)^q` over `ℝ` (Section 3.2,
`main.tex:449`). -/
noncomputable def cpPoly (d q : ℕ) (z : ℝ) : ℝ :=
  (z - (d : ℝ) / 2) ^ q

/-- The CP group sum `A_{i,j} = ∑_{x ∈ X_i} (‖x - y_j‖₁ - d/2)^q` (Section 3.2,
`main.tex:452`). -/
noncomputable def cpGroupSum {s d : ℕ} (q : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) :
    ℝ :=
  ∑ l : Fin s, cpPoly d q (hammingDist (grp l) y : ℝ)

/-- Expansion of `cpGroupSum` as a sum of `q`-th powers. -/
theorem cpGroupSum_eq_sum {s d : ℕ} (q : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) :
    cpGroupSum q grp y = ∑ l : Fin s, ((hammingDist (grp l) y : ℝ) - (d : ℝ) / 2) ^ q := by
  rfl

/-- Exact integer scaled CP polynomial `Q_ℤ(z) = (2z - d)^q = 2^q · (z - d/2)^q`. -/
def cpPolyInt (d q : ℕ) (z : ℤ) : ℤ :=
  (2 * z - (d : ℤ)) ^ q

/-- Exact integer scaled CP group sum `2^q · A_{i,j} = ∑_{x ∈ X_i} (2‖x - y_j‖₁ - d)^q`. -/
def cpGroupSumInt {s d : ℕ} (q : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) : ℤ :=
  ∑ l : Fin s, cpPolyInt d q (hammingDist (grp l) y : ℤ)

/-- Expansion of `cpGroupSumInt` as a sum of `q`-th powers. -/
theorem cpGroupSumInt_eq_sum {s d : ℕ} (q : ℕ) (grp : Fin s → Fin d → Bool)
    (y : Fin d → Bool) :
    cpGroupSumInt q grp y = ∑ l : Fin s, (2 * (hammingDist (grp l) y : ℤ) - (d : ℤ)) ^ q := by
  rfl

/-- `cpGroupSumInt` is an exact `2^q` scaling of `cpGroupSum`. -/
theorem cpGroupSumInt_cast {s d : ℕ} (q : ℕ) (grp : Fin s → Fin d → Bool) (y : Fin d → Bool) :
    (cpGroupSumInt q grp y : ℝ) = (2 : ℝ) ^ q * cpGroupSum q grp y := by
  simp only [cpGroupSumInt, cpGroupSum, cpPolyInt, cpPoly, Int.cast_sum, Int.cast_pow,
    Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_pow]
  congr 1
  ring

/-- Correctness of the CP threshold test (Section 3.2, `main.tex:454`): if some `u ∈ X_i` has
Hamming distance `t ≤ d/2` to `v`, then `A_{i,j} ≥ (d/2 - t)^q` for even `q`. -/
theorem cpGroupSum_ge_of_dist_eq {s d : ℕ} {q : ℕ} (hq : Even q)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool)
    {l : Fin s} {t : ℕ} (hdist : hammingDist (grp l) y = t) :
    ((d : ℝ) / 2 - (t : ℝ)) ^ q ≤ cpGroupSum q grp y := by
  have hsingle : cpPoly d q (hammingDist (grp l) y : ℝ) = ((d : ℝ) / 2 - (t : ℝ)) ^ q := by
    simp only [cpPoly, hdist]
    have hneg : ((t : ℝ) - (d : ℝ) / 2) = -((d : ℝ) / 2 - (t : ℝ)) := by ring
    rw [hneg]
    exact hq.neg_pow _
  rw [← hsingle]
  exact Finset.single_le_sum (f := fun k => cpPoly d q (hammingDist (grp k) y : ℝ))
    (fun k _ => hq.pow_nonneg _) (Finset.mem_univ l)

/-- Monotonicity of the CP threshold test: if some `u ∈ X_i` has Hamming distance `≤ t ≤ d/2`
to `v`, then `A_{i,j} ≥ (d/2 - t)^q` for even `q`. -/
theorem cpGroupSum_ge_of_dist_le {s d : ℕ} {q : ℕ} (hq : Even q)
    (grp : Fin s → Fin d → Bool) (y : Fin d → Bool)
    {l : Fin s} {t : ℕ} (hdist : hammingDist (grp l) y ≤ t) (ht : (t : ℝ) ≤ (d : ℝ) / 2) :
    ((d : ℝ) / 2 - (t : ℝ)) ^ q ≤ cpGroupSum q grp y := by
  have hle : ((d : ℝ) / 2 - (t : ℝ)) ^ q ≤
      ((d : ℝ) / 2 - (hammingDist (grp l) y : ℝ)) ^ q :=
    pow_le_pow_left₀ (by linarith) (by
      have hcast : (hammingDist (grp l) y : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hdist
      linarith) q
  exact hle.trans (cpGroupSum_ge_of_dist_eq hq grp y rfl)

/-! ### Lemma 2.1: The Chernoff Bound (`lem:chernoff`, `main.tex:273-277`) -/

/-- **Lemma 2.1 (The Chernoff bound, `lem:chernoff`, `main.tex:273-277`)**: given `n` i.i.d.
`[0, 1]`-valued random variables with sum `X = ∑ i, score (outcome i)` and mean
`μ = n · E[score]`, for `0 < δ < 1` we have `Pr[|X - μ| ≥ δ · μ] ≤ 2 exp(-δ² μ / 3)`.
Directly specializes `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`. -/
theorem chernoff_bound {α : Type*} [Fintype α] (n : ℕ) (p : PMF α) (score : α → ℝ)
    (hscore : ∀ a ∈ p.support, score a ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let μ := (n : ℝ) * ∑ a, (p a).toReal * score a
    ((Cslib.Probability.PMF.iid p n).toOuterMeasure
        {outcome | δ * μ ≤ |∑ i : Fin n, score (outcome i) - μ|}).toReal ≤
      2 * Real.exp (-(δ ^ 2 * μ / 3)) := by
  have h := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul
    (p := fun _ : Fin n => p) (score := fun _ => score)
    (fun _ a ha => hscore a ha) hδ0.le hδ1.le
  rw [← Cslib.Probability.PMF.iid_eq_pi] at h
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- General two-sided Chernoff bound for independent `[0, 1]`-valued random variables,
directly citing `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`. -/
theorem chernoff_bound_indep {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    let μ := ∑ i, ∑ a, (p i a).toReal * score i a
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {outcome | δ * μ ≤ |∑ i, score i (outcome i) - μ|}).toReal ≤
      2 * Real.exp (-(δ ^ 2 * μ / 3)) :=
  Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul p score hscore hδ0 hδ1

end Papers.arxiv_2410_22477

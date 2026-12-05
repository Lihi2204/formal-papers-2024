module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_15533.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy

import TauCeti.MeasureTheory.Integral.Pi

/-!
# Self-Repellent Branching Random Walk: Gaussian Law, Density, and Gibbs Measure

Probabilistic setup for the discrete-time binary branching random walk (BRW) with i.i.d.
standard normal increments and the exponentially tilted self-repellent Gibbs measure
$P_{N,\beta,\varepsilon}$ up to time horizon $N$ (`arXiv:2407.15533`, Section 1.2 `\label{ss.model}`
and `\label{prob.1}` of `explosion-arxiv.tex`), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_15533.binTreeEdges`: finite set of edges $w \in \mathbb{T}^{(N)} \setminus
  \{\emptyset\}$ in the binary subtree up to horizon $N$, with membership characterization
  `mem_binTreeEdges_iff` and cardinality `card_binTreeEdges`.
* `Papers.arxiv_2407_15533.brwIncrSpace`: canonical increment space `binTreeEdges N → ℝ`.
* `Papers.arxiv_2407_15533.brwMeasure`: product probability measure $\mathbb{P}$ of i.i.d.
  standard normal edge increments `ProbabilityTheory.gaussianReal 0 1`, with marginal law
  `brwIncr_hasLaw` and mutual independence `brwIncr_iIndepFun`.
* `Papers.arxiv_2407_15533.brwPos`, `Papers.arxiv_2407_15533.brwCollisionTime`: particle
  positions $X(z)$ formed by summing increments along ancestral paths from the root, with
  `spreadCost_brwPos` matching the spread-out cost functional, measurability, and the collision
  local-time Hamiltonian $J_{N,\varepsilon}$.
* `Papers.arxiv_2407_15533.brwProductDensity`: product Gaussian Lebesgue density matching
  `\label{prob.1}` via `brwProductDensity_eq_exp_neg_spreadCost` and
  `brwMeasure_apply_eq_lintegral`.
* `Papers.arxiv_2407_15533.srbrwPartition`, `Papers.arxiv_2407_15533.srbrwGibbsMeasure`:
  partition function $Z_{N,\beta,\varepsilon}$ and tilted probability measure
  $P_{N,\beta,\varepsilon}$ built via `MeasureTheory.gibbsPartition` and
  `MeasureTheory.gibbsMeasure`.

## Source correspondence

Corresponds to Section 1.2 (`\label{ss.model}`, lines 343–367) and `\label{prob.1}` (lines
373–385) of `explosion-arxiv.tex`:
* `\label{BRW.1}`: `brwIncrSpace`, `brwMeasure`, `brwIncr_hasLaw`, `brwIncr_iIndepFun`, `brwPos`.
* `\label{int.1}`: `brwCollisionTime`.
* `\label{part.1}` and `\label{tilt.1}`: `srbrwPartition`, `srbrwGibbsMeasure`,
  `srbrwGibbsMeasure_apply`, `srbrwGibbsMeasure_real_apply`.
* `\label{prob.1}`: `brwProductDensity`, `brwProductDensity_eq_exp_neg_spreadCost`,
  `brwMeasure_apply_eq_lintegral`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_15533

open MeasureTheory

open scoped ENNReal NNReal

/-! ### Edge set of the depth-`N` binary tree -/

/-- The finite set of edges in the binary tree up to depth `N`, represented by non-root vertices
`w ∈ binSubtree N` (each `w` encodes the edge from `w.dropLast` to `w`). -/
def binTreeEdges (N : ℕ) : Finset (List Bool) :=
  (binSubtree N).erase []

/-- Unfolding identity for `binTreeEdges`. -/
theorem binTreeEdges_def (N : ℕ) : binTreeEdges N = (binSubtree N).erase [] := by rfl

/-- At horizon `0`, the tree consists only of the root and has no edges. -/
@[simp, grind =]
theorem binTreeEdges_zero : binTreeEdges 0 = ∅ := by simp [binTreeEdges_def]

/-- A binary word `w` indexes an edge of the depth-`N` tree if and only if
`1 ≤ w.length ∧ w.length ≤ N`. -/
@[simp, grind =]
theorem mem_binTreeEdges_iff {w : List Bool} {N : ℕ} :
    w ∈ binTreeEdges N ↔ 1 ≤ w.length ∧ w.length ≤ N := by
  cases w with
  | nil => simp [binTreeEdges_def]
  | cons b ws => simp [binTreeEdges_def]

/-- Generations `binGen m` for distinct `m` are pairwise disjoint. -/
theorem pairwiseDisjoint_binGen (s : Set ℕ) : s.PairwiseDisjoint binGen := by
  intro m _ n _ hmn
  rw [Function.onFun, Finset.disjoint_left]
  intro w hwm hwn
  rw [mem_binGen_iff] at hwm hwn
  exact hmn (hwm.symm.trans hwn)

/-- `binTreeEdges N` is the disjoint union of generations `1 ≤ n ≤ N`. -/
theorem binTreeEdges_eq_biUnion (N : ℕ) :
    binTreeEdges N = (Finset.Icc 1 N).biUnion binGen := by
  ext w
  rw [mem_binTreeEdges_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨h1, hN⟩
    exact ⟨w.length, Finset.mem_Icc.mpr ⟨h1, hN⟩, mem_binGen_iff.mpr rfl⟩
  · rintro ⟨n, hn, hw⟩
    rw [Finset.mem_Icc] at hn
    rw [mem_binGen_iff] at hw
    omega

private lemma sum_Icc_two_pow (N : ℕ) : ∑ n ∈ Finset.Icc 1 N, (2 ^ n : ℕ) = 2 ^ (N + 1) - 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hpow : 2 ≤ 2 ^ (N + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos N)
    rw [hIcc, Finset.sum_insert (by simp), ih, Nat.pow_succ]
    omega

/-- The depth-`N` binary tree has `2 ^ (N + 1) - 2` edges. -/
@[simp, grind =]
theorem card_binTreeEdges (N : ℕ) : (binTreeEdges N).card = 2 ^ (N + 1) - 2 := by
  rw [binTreeEdges_eq_biUnion,
    Finset.card_biUnion (fun m _ n _ hmn ↦ pairwiseDisjoint_binGen Set.univ trivial trivial hmn)]
  simp only [card_binGen]
  exact sum_Icc_two_pow N

/-- The depth-`N` binary subtree has `2 ^ (N + 1) - 1` vertices. -/
@[simp, grind =]
theorem card_binSubtree (N : ℕ) : (binSubtree N).card = 2 ^ (N + 1) - 1 := by
  have hroot : ([] : List Bool) ∈ binSubtree N := mem_binSubtree_iff.mpr (Nat.zero_le N)
  have hcard : (binTreeEdges N).card + 1 = (binSubtree N).card := by
    rw [binTreeEdges_def]
    exact Finset.card_erase_add_one hroot
  have hle : 2 ≤ 2 ^ (N + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (N + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos N)
  rw [← hcard, card_binTreeEdges]
  omega

/-! ### Canonical increment space and i.i.d. Gaussian measure -/

/-- Canonical increment space `binTreeEdges N → ℝ` carrying one real-valued step increment per
edge of the depth-`N` binary tree. -/
abbrev brwIncrSpace (N : ℕ) : Type :=
  binTreeEdges N → ℝ

/-- Reference probability measure $\mathbb{P}$ on `brwIncrSpace N` under which the edge increments
are i.i.d. standard normal `ProbabilityTheory.gaussianReal 0 1`. -/
noncomputable def brwMeasure (N : ℕ) : Measure (brwIncrSpace N) :=
  Measure.pi (fun _ ↦ ProbabilityTheory.gaussianReal 0 1)

/-- Unfolding identity for `brwMeasure`. -/
theorem brwMeasure_def (N : ℕ) :
    brwMeasure N = Measure.pi (fun _ ↦ ProbabilityTheory.gaussianReal 0 1) := by rfl

/-- `brwMeasure N` is a probability measure for every horizon `N`. -/
instance instIsProbabilityMeasureBrwMeasure (N : ℕ) : IsProbabilityMeasure (brwMeasure N) := by
  rw [brwMeasure_def]
  infer_instance

/-- Under `brwMeasure N`, every edge increment `ξ ↦ ξ e` has the standard normal law
`ProbabilityTheory.gaussianReal 0 1`. -/
theorem brwIncr_hasLaw (N : ℕ) (e : binTreeEdges N) :
    ProbabilityTheory.HasLaw (fun ξ : brwIncrSpace N ↦ ξ e)
      (ProbabilityTheory.gaussianReal 0 1) (brwMeasure N) := by
  rw [brwMeasure_def]
  exact (measurePreserving_eval
    (fun _ : binTreeEdges N ↦ ProbabilityTheory.gaussianReal 0 1) e).hasLaw

/-- Pushing `brwMeasure N` forward along coordinate evaluation `ξ ↦ ξ e` yields
`ProbabilityTheory.gaussianReal 0 1`. -/
theorem brwIncr_map (N : ℕ) (e : binTreeEdges N) :
    (brwMeasure N).map (fun ξ : brwIncrSpace N ↦ ξ e) = ProbabilityTheory.gaussianReal 0 1 :=
  (brwIncr_hasLaw N e).map_eq

/-- Under `brwMeasure N`, the coordinate increments `(ξ ↦ ξ e)_{e ∈ binTreeEdges N}` are
mutually independent. -/
theorem brwIncr_iIndepFun (N : ℕ) :
    ProbabilityTheory.iIndepFun (fun (e : binTreeEdges N) (ξ : brwIncrSpace N) ↦ ξ e)
      (brwMeasure N) := by
  rw [brwMeasure_def]
  exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)

/-! ### Particle positions, spread-out cost, and collision local time -/

/-- Particle position $X(z)$ obtained by summing the edge increments `ξ` along all non-empty
ancestral prefixes `z.take k` (`1 ≤ k ≤ z.length`) belonging to `binTreeEdges N`. -/
def brwPos (N : ℕ) (ξ : brwIncrSpace N) (z : List Bool) : ℝ :=
  ∑ k ∈ Finset.Icc 1 z.length,
    if hk : z.take k ∈ binTreeEdges N then ξ ⟨z.take k, hk⟩ else 0

/-- Unfolding identity for `brwPos`. -/
theorem brwPos_def (N : ℕ) (ξ : brwIncrSpace N) (z : List Bool) :
    brwPos N ξ z =
      ∑ k ∈ Finset.Icc 1 z.length,
        if hk : z.take k ∈ binTreeEdges N then ξ ⟨z.take k, hk⟩ else 0 := by rfl

/-- At the root `[]`, the particle position vanishes. -/
@[simp, grind =]
theorem brwPos_nil (N : ℕ) (ξ : brwIncrSpace N) : brwPos N ξ [] = 0 := by simp [brwPos_def]

/-- Moving from an edge target `w ∈ binTreeEdges N` to its parent `w.dropLast` has increment
`ξ ⟨w, hw⟩`. -/
theorem brwPos_sub_dropLast (N : ℕ) (ξ : brwIncrSpace N) {w : List Bool}
    (hw : w ∈ binTreeEdges N) :
    brwPos N ξ w - brwPos N ξ w.dropLast = ξ ⟨w, hw⟩ := by
  have hlen : 1 ≤ w.length ∧ w.length ≤ N := mem_binTreeEdges_iff.mp hw
  have hdrop_len : w.dropLast.length = w.length - 1 := List.length_dropLast
  have hIcc : Finset.Icc 1 w.length = insert w.length (Finset.Icc 1 w.dropLast.length) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : w.length ∉ Finset.Icc 1 w.dropLast.length := by simp; omega
  have hcongr : ∑ k ∈ Finset.Icc 1 w.dropLast.length,
      (if hk : w.take k ∈ binTreeEdges N then ξ ⟨w.take k, hk⟩ else 0) =
      brwPos N ξ w.dropLast := by
    rw [brwPos_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have htake : w.dropLast.take k = w.take k := by
      rw [List.dropLast_eq_take, List.take_take, Nat.min_eq_left (by omega)]
    simp_rw [htake]
  rw [brwPos_def, hIcc, Finset.sum_insert hnot, hcongr, add_sub_cancel_right]
  have htake_full : w.take w.length = w := List.take_length
  split_ifs with hmem
  · simp_rw [htake_full]
  · exfalso; rw [htake_full] at hmem; exact hmem hw

/-- Appending bit `b` to `z` with `z.length < N` adds the edge increment `ξ ⟨z ++ [b], _⟩`. -/
theorem brwPos_append_bool (N : ℕ) (ξ : brwIncrSpace N) {z : List Bool} (hz : z.length < N)
    (b : Bool) :
    brwPos N ξ (z ++ [b]) - brwPos N ξ z =
      ξ ⟨z ++ [b], mem_binTreeEdges_iff.mpr ⟨by simp, by simp; omega⟩⟩ := by
  have hw : z ++ [b] ∈ binTreeEdges N := mem_binTreeEdges_iff.mpr ⟨by simp, by simp; omega⟩
  have h := brwPos_sub_dropLast N ξ hw
  simpa [List.dropLast_concat] using h

/-- The spread-out cost `spreadCost (brwPos N ξ) N` equals half the sum of squared increments
over all edges in `binTreeEdges N`. -/
theorem spreadCost_brwPos (N : ℕ) (ξ : brwIncrSpace N) :
    spreadCost (brwPos N ξ) N = (1 / 2 : ℝ) * ∑ e : binTreeEdges N, (ξ e) ^ 2 := by
  rw [spreadCost_eq_half_sum_incr]
  congr 1
  have hsum_gen :
      ∑ n ∈ Finset.Icc 1 N, ∑ w ∈ binGen n, (brwPos N ξ w - brwPos N ξ w.dropLast) ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ∑ w ∈ binGen n,
          if hw : w ∈ binTreeEdges N then (ξ ⟨w, hw⟩) ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hlen : w.length = n := mem_binGen_iff.mp hw
    have hedge : w ∈ binTreeEdges N := mem_binTreeEdges_iff.mpr ⟨by omega, by omega⟩
    simp only [hedge, ↓reduceDIte]
    rw [brwPos_sub_dropLast N ξ hedge]
  rw [hsum_gen,
    ← Finset.sum_biUnion (fun m _ n _ hmn ↦ pairwiseDisjoint_binGen Set.univ trivial trivial hmn),
    ← binTreeEdges_eq_biUnion,
    Finset.sum_subtype (binTreeEdges N) (fun _ ↦ Iff.rfl)
      (fun x ↦ if hw : x ∈ binTreeEdges N then (ξ ⟨x, hw⟩) ^ 2 else 0)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp

/-- For each word `z`, `ξ ↦ brwPos N ξ z` is continuous on `brwIncrSpace N`. -/
theorem continuous_brwPos (N : ℕ) (z : List Bool) :
    Continuous (fun ξ : brwIncrSpace N ↦ brwPos N ξ z) := by
  suffices h : ∀ s : Finset ℕ,
      Continuous (fun ξ : brwIncrSpace N ↦
        ∑ k ∈ s, if hk : z.take k ∈ binTreeEdges N then ξ ⟨z.take k, hk⟩ else 0) by
    simpa [brwPos_def] using h (Finset.Icc 1 z.length)
  intro s
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    refine Continuous.add ?_ ih
    by_cases hmem : z.take k ∈ binTreeEdges N
    · simp only [hmem, ↓reduceDIte]
      exact continuous_apply (⟨z.take k, hmem⟩ : binTreeEdges N)
    · simp only [hmem, ↓reduceDIte]
      exact continuous_const

/-- For each word `z`, `ξ ↦ brwPos N ξ z` is measurable on `brwIncrSpace N`. -/
@[fun_prop]
theorem measurable_brwPos (N : ℕ) (z : List Bool) :
    Measurable (fun ξ : brwIncrSpace N ↦ brwPos N ξ z) :=
  (continuous_brwPos N z).measurable

/-- Total collision local time $J_{N,\varepsilon}$ viewed as a real-valued Hamiltonian on
`brwIncrSpace N`. -/
noncomputable def brwCollisionTime (N : ℕ) (ε : ℝ) (ξ : brwIncrSpace N) : ℝ :=
  (totalCollisionTime (brwPos N ξ) ε N : ℝ)

/-- Unfolding identity for `brwCollisionTime`. -/
theorem brwCollisionTime_def (N : ℕ) (ε : ℝ) (ξ : brwIncrSpace N) :
    brwCollisionTime N ε ξ = (totalCollisionTime (brwPos N ξ) ε N : ℝ) := by rfl

/-- `brwCollisionTime N ε` is always nonnegative. -/
theorem brwCollisionTime_nonneg (N : ℕ) (ε : ℝ) (ξ : brwIncrSpace N) :
    0 ≤ brwCollisionTime N ε ξ := by
  rw [brwCollisionTime_def]
  exact Nat.cast_nonneg _

/-- `brwCollisionTime N ε` is uniformly bounded above on `brwIncrSpace N`. -/
theorem brwCollisionTime_le (N : ℕ) (ε : ℝ) (ξ : brwIncrSpace N) :
    brwCollisionTime N ε ξ ≤ ∑ n ∈ Finset.Icc 1 N, (2 ^ n * (2 ^ n - 1) : ℝ) := by
  rw [brwCollisionTime_def, totalCollisionTime_def, Nat.cast_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have h := Nat.cast_le (α := ℝ).mpr (collisionCountAt_le_mul_pred (brwPos N ξ) ε n)
  push_cast [Nat.one_le_two_pow] at h
  exact h

/-- `brwCollisionTime N ε` is measurable on `brwIncrSpace N`. -/
@[fun_prop]
theorem measurable_brwCollisionTime (N : ℕ) (ε : ℝ) :
    Measurable (brwCollisionTime N ε) := by
  have heq : brwCollisionTime N ε = fun ξ ↦
      ∑ n ∈ Finset.Icc 1 N, ∑ z ∈ binGen n, ∑ y ∈ binGen n,
        if z ≠ y ∧ |brwPos N ξ z - brwPos N ξ y| < ε then (1 : ℝ) else 0 := by
    ext ξ
    simp only [brwCollisionTime_def, totalCollisionTime_def, collisionCountAt_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun z _ ↦
      Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  rw [heq]
  refine Finset.measurable_sum _ fun n _ ↦ Finset.measurable_sum _ fun z _ ↦
    Finset.measurable_sum _ fun y _ ↦ ?_
  by_cases hzy : z = y
  · simp [hzy]
  · have hmeas :
        MeasurableSet {ξ : brwIncrSpace N | z ≠ y ∧ |brwPos N ξ z - brwPos N ξ y| < ε} :=
      (MeasurableSet.const (z ≠ y)).inter
        (measurableSet_lt
          ((measurable_brwPos N z).sub (measurable_brwPos N y)).norm measurable_const)
    exact Measurable.ite hmeas measurable_const measurable_const

/-- Repulsion cost of `brwPos N ξ` equals `β * brwCollisionTime N ε ξ`. -/
@[simp]
theorem repulsionCost_brwPos (N : ℕ) (β ε : ℝ) (ξ : brwIncrSpace N) :
    repulsionCost (brwPos N ξ) β ε N = β * brwCollisionTime N ε ξ := by
  rw [repulsionCost_def, brwCollisionTime_def]

/-! ### Product Gaussian density and relation to `(prob.1)` -/

/-- Product standard Gaussian Lebesgue density on `brwIncrSpace N`. -/
noncomputable def brwProductDensity (N : ℕ) (ξ : brwIncrSpace N) : ℝ :=
  ∏ e : binTreeEdges N, ProbabilityTheory.gaussianPDFReal 0 1 (ξ e)

/-- Unfolding identity for `brwProductDensity`. -/
theorem brwProductDensity_def (N : ℕ) (ξ : brwIncrSpace N) :
    brwProductDensity N ξ =
      ∏ e : binTreeEdges N, ProbabilityTheory.gaussianPDFReal 0 1 (ξ e) := by rfl

/-- `brwProductDensity N ξ` is always nonnegative. -/
theorem brwProductDensity_nonneg (N : ℕ) (ξ : brwIncrSpace N) :
    0 ≤ brwProductDensity N ξ := by
  rw [brwProductDensity_def]
  exact Finset.prod_nonneg fun e _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 (ξ e)

/-- `brwProductDensity N` is measurable on `brwIncrSpace N`. -/
@[fun_prop]
theorem measurable_brwProductDensity (N : ℕ) : Measurable (brwProductDensity N) := by
  change Measurable fun ξ ↦ brwProductDensity N ξ
  simp only [brwProductDensity_def]
  exact Finset.measurable_prod _ fun e _ ↦
    (ProbabilityTheory.measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply e)

/-- Density identity matching `(prob.1)`: `brwProductDensity N ξ` equals the Gaussian normalization
constant `(2π) ^ (-|E_N| / 2)` times `exp (-spreadCost (brwPos N ξ) N)`. -/
theorem brwProductDensity_eq_exp_neg_spreadCost (N : ℕ) (ξ : brwIncrSpace N) :
    brwProductDensity N ξ =
      (2 * Real.pi) ^ (-((binTreeEdges N).card : ℝ) / 2) *
        Real.exp (-spreadCost (brwPos N ξ) N) := by
  rw [brwProductDensity_def]
  have hfactor : ∀ e : binTreeEdges N,
      ProbabilityTheory.gaussianPDFReal 0 1 (ξ e) =
        (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * (ξ e) ^ 2) := by
    intro e
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    congr 1
    ring_nf
  simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe]
  have hpow : ((2 * Real.pi) ^ (-(1 / 2 : ℝ))) ^ (binTreeEdges N).card =
      (2 * Real.pi) ^ (-((binTreeEdges N).card : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hpow, ← Real.exp_sum, spreadCost_brwPos]
  congr 2
  rw [← Finset.mul_sum]
  ring

/-- `ENNReal.ofReal (brwProductDensity N ξ)` factors as the product of `gaussianPDF 0 1 (ξ e)`. -/
private theorem ennreal_ofReal_brwProductDensity (N : ℕ) (ξ : brwIncrSpace N) :
    ENNReal.ofReal (brwProductDensity N ξ) =
      ∏ e : binTreeEdges N, ProbabilityTheory.gaussianPDF 0 1 (ξ e) := by
  rw [brwProductDensity_def,
    ENNReal.ofReal_prod_of_nonneg fun e _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg 0 1 (ξ e)]
  simp_rw [ProbabilityTheory.gaussianPDF_def]

/-- `brwMeasure N` is the Lebesgue measure on `brwIncrSpace N` weighted by `brwProductDensity N`. -/
theorem brwMeasure_eq_withDensity (N : ℕ) :
    brwMeasure N = volume.withDensity (fun ξ ↦ ENNReal.ofReal (brwProductDensity N ξ)) := by
  rw [brwMeasure_def]
  refine Measure.pi_eq (μ := fun _ : binTreeEdges N ↦ ProbabilityTheory.gaussianReal 0 1)
    fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ ξ : brwIncrSpace N,
      (Set.univ.pi s).indicator (fun η ↦ ENNReal.ofReal (brwProductDensity N η)) ξ =
        ∏ e : binTreeEdges N, (s e).indicator (ProbabilityTheory.gaussianPDF 0 1) (ξ e) := by
    intro ξ
    by_cases hξ : ξ ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hξ, ennreal_ofReal_brwProductDensity]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      exact (Set.indicator_of_mem (hξ e (Set.mem_univ e))
        (ProbabilityTheory.gaussianPDF 0 1)).symm
    · rw [Set.indicator_of_notMem hξ]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hξ
      rcases hξ with ⟨e₀, he₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ e₀)
        (Set.indicator_of_notMem he₀ (ProbabilityTheory.gaussianPDF 0 1))
  simp_rw [hind]
  rw [MeasureTheory.volume_pi,
    TauCeti.lintegral_fintype_prod_eq_prod (fun _ ↦ volume)
      (fun e ↦ (ProbabilityTheory.measurable_gaussianPDF 0 1).indicator (hs e))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [lintegral_indicator (hs e), ← ProbabilityTheory.gaussianReal_apply 0 one_ne_zero (s e)]

/-- For any set `s : Set (brwIncrSpace N)`, `brwMeasure N s` equals the lower Lebesgue integral of
`ENNReal.ofReal (brwProductDensity N ξ)` over `s`. -/
theorem brwMeasure_apply_eq_lintegral (N : ℕ) (s : Set (brwIncrSpace N)) :
    brwMeasure N s = ∫⁻ ξ in s, ENNReal.ofReal (brwProductDensity N ξ) ∂volume := by
  rw [brwMeasure_eq_withDensity, withDensity_apply']

/-! ### Self-repellent Gibbs measure and partition function (`tilt.1`, `part.1`) -/

/-- Normalizing partition function
$Z_{N,\beta,\varepsilon} = \mathbb{E}[e^{-\beta J_{N,\varepsilon}(X)}]$ of the self-repellent
binary branching random walk. -/
noncomputable def srbrwPartition (N : ℕ) (β ε : ℝ) : ℝ :=
  MeasureTheory.gibbsPartition (brwMeasure N) β (brwCollisionTime N ε)

/-- Unfolding identity for `srbrwPartition`. -/
theorem srbrwPartition_def (N : ℕ) (β ε : ℝ) :
    srbrwPartition N β ε =
      MeasureTheory.gibbsPartition (brwMeasure N) β (brwCollisionTime N ε) := by rfl

/-- Bochner expectation formula
$Z_{N,\beta,\varepsilon} = \int e^{-\beta J_{N,\varepsilon}}\,d\mathbb{P}$
matching `\label{part.1}`. -/
theorem srbrwPartition_eq_integral (N : ℕ) (β ε : ℝ) :
    srbrwPartition N β ε =
      ∫ ξ, Real.exp (-(β * brwCollisionTime N ε ξ)) ∂brwMeasure N := by
  rw [srbrwPartition_def, MeasureTheory.gibbsPartition_def]

/-- Tilted Gibbs probability measure $P_{N,\beta,\varepsilon}$ of the self-repellent binary
branching random walk. -/
noncomputable def srbrwGibbsMeasure (N : ℕ) (β ε : ℝ) : Measure (brwIncrSpace N) :=
  MeasureTheory.gibbsMeasure (brwMeasure N) β (brwCollisionTime N ε)

/-- Unfolding identity for `srbrwGibbsMeasure`. -/
theorem srbrwGibbsMeasure_def (N : ℕ) (β ε : ℝ) :
    srbrwGibbsMeasure N β ε =
      MeasureTheory.gibbsMeasure (brwMeasure N) β (brwCollisionTime N ε) := by rfl

/-- The Boltzmann weight $\exp(-\beta J_{N,\varepsilon})$ is integrable under `brwMeasure N` for
all `N`, `β`, `ε`. -/
theorem integrable_exp_neg_brwCollisionTime (N : ℕ) (β ε : ℝ) :
    Integrable (fun ξ ↦ Real.exp (-(β * brwCollisionTime N ε ξ))) (brwMeasure N) := by
  let C : ℝ := |β| * ∑ n ∈ Finset.Icc 1 N, (2 ^ n * (2 ^ n - 1) : ℝ)
  have hmeas : Measurable (fun ξ ↦ -(β * brwCollisionTime N ε ξ)) :=
    (measurable_const.mul (measurable_brwCollisionTime N ε)).neg
  have hbound : ∀ ξ : brwIncrSpace N, |-(β * brwCollisionTime N ε ξ)| ≤ C := by
    intro ξ
    rw [abs_neg, abs_mul, abs_of_nonneg (brwCollisionTime_nonneg N ε ξ)]
    exact mul_le_mul_of_nonneg_left (brwCollisionTime_le N ε ξ) (abs_nonneg β)
  exact (MeasureTheory.integrable_exp_of_bounded hmeas ⟨C, hbound⟩).2

/-- The partition function `srbrwPartition N β ε` is strictly positive for all `N`, `β`, `ε`. -/
theorem srbrwPartition_pos (N : ℕ) (β ε : ℝ) : 0 < srbrwPartition N β ε := by
  rw [srbrwPartition_def]
  exact MeasureTheory.gibbsPartition_pos (integrable_exp_neg_brwCollisionTime N β ε)

/-- For nonnegative inverse temperature `0 ≤ β`, `srbrwPartition N β ε ≤ 1`. -/
theorem srbrwPartition_le_one (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (ε : ℝ) :
    srbrwPartition N β ε ≤ 1 := by
  rw [srbrwPartition_eq_integral]
  calc ∫ ξ, Real.exp (-(β * brwCollisionTime N ε ξ)) ∂brwMeasure N
      ≤ ∫ _, (1 : ℝ) ∂brwMeasure N := by
        refine integral_mono (integrable_exp_neg_brwCollisionTime N β ε) (integrable_const 1)
          fun ξ ↦ ?_
        exact Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (mul_nonneg hβ (brwCollisionTime_nonneg N ε ξ)))
    _ = 1 := by simp

/-- The Gibbs measure `srbrwGibbsMeasure N β ε` is a probability measure for all `N`, `β`, `ε`. -/
theorem isProbabilityMeasure_srbrwGibbsMeasure (N : ℕ) (β ε : ℝ) :
    IsProbabilityMeasure (srbrwGibbsMeasure N β ε) := by
  rw [srbrwGibbsMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_gibbsMeasure
    (integrable_exp_neg_brwCollisionTime N β ε)

/-- Typeclass instance registering that `srbrwGibbsMeasure N β ε` is a probability measure. -/
instance instIsProbabilityMeasureSrbrwGibbsMeasure (N : ℕ) (β ε : ℝ) :
    IsProbabilityMeasure (srbrwGibbsMeasure N β ε) :=
  isProbabilityMeasure_srbrwGibbsMeasure N β ε

/-- Evaluation of `srbrwGibbsMeasure N β ε` on any set `s`, matching `\label{tilt.1}`. -/
theorem srbrwGibbsMeasure_apply (N : ℕ) (β ε : ℝ) (s : Set (brwIncrSpace N)) :
    srbrwGibbsMeasure N β ε s =
      ∫⁻ ξ in s,
        ENNReal.ofReal (Real.exp (-(β * brwCollisionTime N ε ξ)) / srbrwPartition N β ε)
          ∂brwMeasure N := by
  rw [srbrwGibbsMeasure_def, srbrwPartition_def, MeasureTheory.gibbsMeasure_apply]

/-- Real-valued expectation evaluation of `srbrwGibbsMeasure N β ε` matching `\label{tilt.1}`:
$P_{N,\beta,\varepsilon}(s) =
Z_{N,\beta,\varepsilon}^{-1} \mathbb{E}[\mathbf{1}_s e^{-\beta J_{N,\varepsilon}}]$. -/
theorem srbrwGibbsMeasure_real_apply (N : ℕ) (β ε : ℝ) (s : Set (brwIncrSpace N)) :
    (srbrwGibbsMeasure N β ε).real s =
      (∫ ξ in s, Real.exp (-(β * brwCollisionTime N ε ξ)) ∂brwMeasure N) /
        srbrwPartition N β ε := by
  rw [Measure.real, srbrwGibbsMeasure_apply]
  have hint : IntegrableOn
      (fun ξ ↦ Real.exp (-(β * brwCollisionTime N ε ξ)) / srbrwPartition N β ε)
      s (brwMeasure N) :=
    ((integrable_exp_neg_brwCollisionTime N β ε).div_const (srbrwPartition N β ε)).integrableOn
  have hnn : ∀ᵐ ξ ∂(brwMeasure N).restrict s,
      0 ≤ Real.exp (-(β * brwCollisionTime N ε ξ)) / srbrwPartition N β ε :=
    Filter.Eventually.of_forall fun ξ ↦
      div_nonneg (Real.exp_pos _).le (srbrwPartition_pos N β ε).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.toReal_ofReal]
  · rw [integral_div]
  · exact integral_nonneg fun ξ ↦ div_nonneg (Real.exp_pos _).le (srbrwPartition_pos N β ε).le

/-- Combining the spread-out factor `(prob.1)` and the repulsion factor `(tilt.1)` recovers
$\exp(-S(h, \mathbb{T}^{(N)}))$. -/
theorem exp_neg_totalCost_eq (h : List Bool → ℝ) (β ε : ℝ) (N : ℕ) :
    Real.exp (-spreadCost h N) * Real.exp (-repulsionCost h β ε N) =
      Real.exp (-totalCost h β ε N) := by
  rw [← Real.exp_add, totalCost_def]
  ring_nf

/-- Product of `brwProductDensity N ξ` and the repulsion Boltzmann factor expressed in terms of
`totalCost (brwPos N ξ) β ε N`. -/
theorem brwProductDensity_mul_exp_neg_brwCollisionTime (N : ℕ) (β ε : ℝ) (ξ : brwIncrSpace N) :
    brwProductDensity N ξ * Real.exp (-(β * brwCollisionTime N ε ξ)) =
      (2 * Real.pi) ^ (-((binTreeEdges N).card : ℝ) / 2) *
        Real.exp (-totalCost (brwPos N ξ) β ε N) := by
  rw [brwProductDensity_eq_exp_neg_spreadCost, ← repulsionCost_brwPos N β ε ξ, mul_assoc,
    exp_neg_totalCost_eq]

/-! ### Non-vacuity benchmark checks at `N = 1, β = 1, ε = 1` -/

/-- At horizon `1`, the binary tree has `2` edges, `{[false], [true]}`. -/
theorem card_binTreeEdges_one : (binTreeEdges 1).card = 2 := by simp

/-- At `N = 1`, `β = 1`, `ε = 1`, the partition function satisfies
`0 < srbrwPartition 1 1 1 ∧ srbrwPartition 1 1 1 < 1`. -/
theorem srbrwPartition_one_bounds :
    0 < srbrwPartition 1 1 1 ∧ srbrwPartition 1 1 1 < 1 := by
  refine ⟨srbrwPartition_pos 1 1 1, ?_⟩
  let s : Set ℝ := Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
  let U : Set (brwIncrSpace 1) := Set.univ.pi fun _ ↦ s
  have hs_meas : MeasurableSet s := measurableSet_Ioo
  have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ hs_meas
  have hs_pos : 0 < ProbabilityTheory.gaussianReal 0 1 s := by
    refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
    have hvol0 : volume s = 0 :=
      (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero) h0
    have hvol : volume s = 1 := by
      simp [s, Real.volume_Ioo]
      norm_num
    exact one_ne_zero (hvol.symm.trans hvol0)
  have hU_pos : 0 < brwMeasure 1 U := by
    rw [brwMeasure_def, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hs_pos.ne')
  have hU_ne_top : brwMeasure 1 U ≠ ∞ := measure_ne_top _ _
  have hU_real_pos : 0 < (brwMeasure 1).real U :=
    ENNReal.toReal_pos hU_pos.ne' hU_ne_top
  have hcol_U : ∀ ξ ∈ U, brwCollisionTime 1 1 ξ = 2 := by
    intro ξ hξ
    have hf : [false] ∈ binTreeEdges 1 := mem_binTreeEdges_iff.mpr ⟨by simp, by simp⟩
    have ht : [true] ∈ binTreeEdges 1 := mem_binTreeEdges_iff.mpr ⟨by simp, by simp⟩
    have hpf : brwPos 1 ξ [false] = ξ ⟨[false], hf⟩ := by
      have h := brwPos_append_bool 1 ξ (z := []) (by simp) false
      simpa using h
    have hpt : brwPos 1 ξ [true] = ξ ⟨[true], ht⟩ := by
      have h := brwPos_append_bool 1 ξ (z := []) (by simp) true
      simpa using h
    have hξf : |ξ ⟨[false], hf⟩| < 1 / 2 := abs_lt.mpr (hξ ⟨[false], hf⟩ (Set.mem_univ _))
    have hξt : |ξ ⟨[true], ht⟩| < 1 / 2 := abs_lt.mpr (hξ ⟨[true], ht⟩ (Set.mem_univ _))
    have hdiff : |brwPos 1 ξ [false] - brwPos 1 ξ [true]| < 1 := by
      rw [hpf, hpt]
      have htri := abs_sub_le (ξ ⟨[false], hf⟩) 0 (ξ ⟨[true], ht⟩)
      rw [sub_zero, zero_sub, abs_neg] at htri
      linarith
    have h1 : binGen 1 = {[false], [true]} := by
      ext w
      rw [mem_binGen_iff]
      cases w with
      | nil => simp
      | cons b ws => cases ws <;> cases b <;> simp
    have hne : ([false] : List Bool) ≠ [true] := by decide
    have hcnt : collisionCountAt (brwPos 1 ξ) 1 1 = 2 := by
      rw [collisionCountAt_def, h1, Finset.sum_pair hne]
      have hft_sym : |brwPos 1 ξ [true] - brwPos 1 ξ [false]| < 1 := by
        simpa [abs_sub_comm] using hdiff
      simp [Finset.sum_pair hne, hdiff, hft_sym]
    rw [brwCollisionTime_def, totalCollisionTime_def]
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton, hcnt]
    norm_num
  have hle_bound : ∀ ξ : brwIncrSpace 1,
      Real.exp (-(1 * brwCollisionTime 1 1 ξ)) ≤
        1 - U.indicator (fun _ ↦ 1 - Real.exp (-2)) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ U
    · rw [Set.indicator_of_mem hξ, hcol_U ξ hξ]
      norm_num
    · rw [Set.indicator_of_notMem hξ, sub_zero]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg zero_le_one
        (brwCollisionTime_nonneg 1 1 ξ)))
  have hint_ind : Integrable (fun ξ ↦ 1 - U.indicator (fun _ ↦ 1 - Real.exp (-2)) ξ)
      (brwMeasure 1) :=
    (integrable_const 1).sub ((integrable_const _).indicator hU_meas)
  have hgap : 0 < 1 - Real.exp (-2) := by
    rw [sub_pos, Real.exp_lt_one_iff]
    norm_num
  rw [srbrwPartition_eq_integral]
  calc ∫ ξ, Real.exp (-(1 * brwCollisionTime 1 1 ξ)) ∂brwMeasure 1
      ≤ ∫ ξ, (1 - U.indicator (fun _ ↦ 1 - Real.exp (-2)) ξ) ∂brwMeasure 1 :=
        integral_mono (integrable_exp_neg_brwCollisionTime 1 1 1) hint_ind hle_bound
    _ = 1 - (1 - Real.exp (-2)) * (brwMeasure 1).real U := by
        rw [integral_sub (integrable_const 1) ((integrable_const _).indicator hU_meas),
          integral_const, probReal_univ, one_smul, integral_indicator hU_meas,
          setIntegral_const, smul_eq_mul, mul_comm]
    _ < 1 := by
        linarith [mul_pos hgap hU_real_pos]

/-- Non-vacuity benchmark: at `N = 1, β = 1, ε = 1`, the Gibbs measure `srbrwGibbsMeasure 1 1 1`
is a genuine probability measure whose total mass is `1`. -/
theorem srbrwGibbsMeasure_one_univ : srbrwGibbsMeasure 1 1 1 Set.univ = 1 :=
  measure_univ

end Papers.arxiv_2407_15533

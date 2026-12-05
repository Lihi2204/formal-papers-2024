module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.CompressionView
public import Papers.arxiv_2412_06552.FirstOneSearch
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Product-Distribution Compression Primitives (`Algorithms 6, 7` and Loop Coupling)

Formalization of sequential parity-tree composition, `Algorithm 6` (`algorithm:build_list`),
`Algorithm 7` (`algorithm:zero_query`), partial-view conditional weights `W(p, ρ)`, inner
`for`-loop coupling, and the idealized outer-loop step counter `K(T, x, ρ)` from Section 6.2 and
Appendix A.2 of `arXiv:2412.06552`.

## Main definitions

* `liftCoords`, `composeTree`, `composeRandTree`: lifting and sequential composition of randomized
  parity decision trees.
* `cappedQueries`, `expectCappedQueries`: bounded query-count functional `min(q(T, x), cap)`.
* `BuildEntry`, `buildList`: `Algorithm 6` (`algorithm:build_list`), scanning `T` assuming all
  unknown coordinates are `0` and recording active unknown coordinates along with resumption states.
* `zeroQueryTree`: `Algorithm 7` (`algorithm:zero_query`), returning the leaf reached by
  `buildList` without making any queries.
* `condFixingPartialWeight`, `forLoopGeneralAux`, `idealGeneralSteps`: partial-view conditioning
  weights `W(p, ρ)`, inner `for`-loop of `Algorithm 5`, and idealized step counter `K(T, x, ρ)`.

## Main results

* `buildList_spec`: structural, rank-invariant, and evaluation invariants of `Algorithm 6`.
* `condFixingPartialWeight_tower`: tower-property factorization of `W(p, ρ)`.
* `forLoopGeneralAux_expect_eq`: exact coupling between `forLoopGeneralAux` and `W(p, ρ)`.
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section GeneralCompressionAlg

variable {ι β : Type*} [Fintype ι]

/-! ### Sequential Tree Composition and Query Lifting -/

/-- Lift a parity query `w : Fin m → ZMod 2` along a coordinate list `coords : Fin m → ι` to a
parity query on `ι → ZMod 2`. -/
@[expose] def liftCoords [DecidableEq ι] {m : ℕ} (coords : Fin m → ι)
    (w : Fin m → ZMod 2) : ι → ZMod 2 :=
  fun j => ∑ r : Fin m, if coords r = j then w r else 0

omit [Fintype ι] in
theorem liftCoords_apply [DecidableEq ι] {m : ℕ} (coords : Fin m → ι)
    (w : Fin m → ZMod 2) (j : ι) :
    liftCoords coords w j = ∑ r : Fin m, if coords r = j then w r else 0 :=
  rfl

theorem dotProduct_liftCoords [DecidableEq ι] {m : ℕ} (coords : Fin m → ι)
    (w : Fin m → ZMod 2) (x : ι → ZMod 2) :
    dotProduct (liftCoords coords w) x = dotProduct w (fun r => x (coords r)) := by
  simp only [dotProduct, liftCoords, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (coords r)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Sequentially compose a deterministic tree `T` on `κ → ZMod 2` (lifted via `L`) with a
continuation `cont : α → RandParityTree ι β`. -/
@[expose] noncomputable def composeTree {κ α : Type*} (L : (κ → ZMod 2) → (ι → ZMod 2))
    (cont : α → RandParityTree ι β) : ParityTree κ α → RandParityTree ι β
  | .leaf a => cont a
  | .node w t₀ t₁ => nodeRandTree (L w) (composeTree L cont t₀) (composeTree L cont t₁)

omit [Fintype ι] in
theorem composeTree_leaf {κ α : Type*} (L : (κ → ZMod 2) → (ι → ZMod 2))
    (cont : α → RandParityTree ι β) (a : α) :
    composeTree L cont (.leaf a) = cont a :=
  rfl

omit [Fintype ι] in
theorem composeTree_node {κ α : Type*} (L : (κ → ZMod 2) → (ι → ZMod 2))
    (cont : α → RandParityTree ι β) (w : κ → ZMod 2) (t₀ t₁ : ParityTree κ α) :
    composeTree L cont (.node w t₀ t₁) =
      nodeRandTree (L w) (composeTree L cont t₀) (composeTree L cont t₁) :=
  rfl

/-- Sequentially compose a randomized tree `cF` on `κ → ZMod 2` (lifted via `L`) with a
continuation `cont : α → RandParityTree ι β`. -/
@[expose] noncomputable def composeRandTree {κ α : Type*} (L : (κ → ZMod 2) → (ι → ZMod 2))
    (cF : RandParityTree κ α) (cont : α → RandParityTree ι β) : RandParityTree ι β :=
  cF.bind (composeTree L cont)

omit [Fintype ι] in
theorem composeRandTree_eq_bind {κ α : Type*} (L : (κ → ZMod 2) → (ι → ZMod 2))
    (cF : RandParityTree κ α) (cont : α → RandParityTree ι β) :
    composeRandTree L cF cont = cF.bind (composeTree L cont) :=
  rfl

omit [Fintype ι] in
theorem depth_nodeRandTree_le {a : ι → ZMod 2} {c₀ c₁ : RandParityTree ι β} {d : ℕ}
    (h₀ : c₀.depth ≤ d) (h₁ : c₁.depth ≤ d) : (nodeRandTree a c₀ c₁).depth ≤ d + 1 := by
  rw [RandParityTree.depth_le_iff]
  intro T hT
  rw [nodeRandTree_eq, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff] at hT
  obtain ⟨T₀, hT₀, hT⟩ := hT
  rw [RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff] at hT
  obtain ⟨T₁, hT₁, rfl⟩ := hT
  have hd₀ : T₀.depth ≤ d := (RandParityTree.le_depth hT₀).trans h₀
  have hd₁ : T₁.depth ≤ d := (RandParityTree.le_depth hT₁).trans h₁
  simp only [ParityTree.depth_node]
  omega

omit [Fintype ι] in
theorem depth_composeTree_le {κ α : Type*} (L : (κ → ZMod 2) → (ι → ZMod 2))
    (cont : α → RandParityTree ι β) (T : ParityTree κ α) {dc : ℕ}
    (hc : ∀ a, (cont a).depth ≤ dc) :
    (composeTree L cont T).depth ≤ T.depth + dc := by
  induction T with
  | leaf a => simpa [composeTree] using hc a
  | node w t₀ t₁ ih₀ ih₁ =>
    simp only [composeTree, ParityTree.depth_node]
    have h0 : (composeTree L cont t₀).depth ≤ max t₀.depth t₁.depth + dc :=
      ih₀.trans (Nat.add_le_add_right (le_max_left _ _) dc)
    have h1 : (composeTree L cont t₁).depth ≤ max t₀.depth t₁.depth + dc :=
      ih₁.trans (Nat.add_le_add_right (le_max_right _ _) dc)
    exact (depth_nodeRandTree_le h0 h1).trans (by omega)

omit [Fintype ι] in
theorem depth_composeRandTree_le {κ α : Type*} (L : (κ → ZMod 2) → (ι → ZMod 2))
    (cF : RandParityTree κ α) (cont : α → RandParityTree ι β) {dc : ℕ}
    (hc : ∀ a, (cont a).depth ≤ dc) :
    (composeRandTree L cF cont).depth ≤ cF.depth + dc := by
  rw [RandParityTree.depth_le_iff]
  intro T' hT'
  rw [composeRandTree, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff] at hT'
  obtain ⟨T, hT, hT'⟩ := hT'
  exact (RandParityTree.le_depth hT').trans
    ((depth_composeTree_le L cont T hc).trans
      (Nat.add_le_add_right (RandParityTree.le_depth hT) dc))

omit [Fintype ι] in
theorem depth_biasedMixRandTree_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {c₁ c₀ : RandParityTree ι β} {d : ℕ} (h₁ : c₁.depth ≤ d) (h₀ : c₀.depth ≤ d) :
    (biasedMixRandTree q hq0 hq1 c₁ c₀).depth ≤ d := by
  classical
  have hsum0 :
      (∑ T ∈ (biasedMixRandTree q hq0 hq1 c₁ c₀).supportFinset,
          ((biasedMixRandTree q hq0 hq1 c₁ c₀).toPMF T).toReal *
            if T.depth ≤ d then (0 : ℝ) else 1) = 0 := by
    rw [biasedMixRandTree_expect]
    have hs1 : (∑ T ∈ c₁.supportFinset,
        (c₁.toPMF T).toReal * if T.depth ≤ d then (0 : ℝ) else 1) = 0 :=
      Finset.sum_eq_zero fun T hT => by
        have hd : T.depth ≤ d := (RandParityTree.le_depth
          ((RandParityTree.mem_supportFinset _ _).mp hT)).trans h₁
        simp [hd]
    have hs0 : (∑ T ∈ c₀.supportFinset,
        (c₀.toPMF T).toReal * if T.depth ≤ d then (0 : ℝ) else 1) = 0 :=
      Finset.sum_eq_zero fun T hT => by
        have hd : T.depth ≤ d := (RandParityTree.le_depth
          ((RandParityTree.mem_supportFinset _ _).mp hT)).trans h₀
        simp [hd]
    rw [hs1, hs0]; ring
  rw [RandParityTree.depth_le_iff]
  intro T hT
  by_contra hgt
  have hmem : T ∈ (biasedMixRandTree q hq0 hq1 c₁ c₀).supportFinset :=
    (RandParityTree.mem_supportFinset _ _).mpr hT
  have hpos : 0 < ((biasedMixRandTree q hq0 hq1 c₁ c₀).toPMF T).toReal *
      if T.depth ≤ d then (0 : ℝ) else 1 := by
    simp only [hgt, ↓reduceIte, mul_one]
    exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hT) (PMF.apply_ne_top _ _)
  have hle := Finset.single_le_sum
    (f := fun T' => ((biasedMixRandTree q hq0 hq1 c₁ c₀).toPMF T').toReal *
      if T'.depth ≤ d then (0 : ℝ) else 1)
    (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)) hmem
  linarith

/-- Expectation of a leaf-output functional `F (T'.eval x)` over `nodeRandTree`. -/
theorem nodeRandTree_expect_eval (a : ι → ZMod 2) (c₀ c₁ : RandParityTree ι β)
    (x : ι → ZMod 2) (F : β → ℝ) :
    (∑ T ∈ (nodeRandTree a c₀ c₁).supportFinset,
        ((nodeRandTree a c₀ c₁).toPMF T).toReal * F (T.eval x)) =
      if dotProduct a x = 0 then
        ∑ T ∈ c₀.supportFinset, (c₀.toPMF T).toReal * F (T.eval x)
      else
        ∑ T ∈ c₁.supportFinset, (c₁.toPMF T).toReal * F (T.eval x) := by
  rw [nodeRandTree_expect]
  by_cases hax : dotProduct a x = 0
  · simp only [hax, ↓reduceIte, ParityTree.eval_node]
    refine Finset.sum_congr rfl fun T₀ _ => ?_
    rw [← Finset.sum_mul, c₁.sum_supportFinset_toReal, one_mul]
  · simp only [hax, ↓reduceIte, ParityTree.eval_node]
    rw [← Finset.sum_mul, c₀.sum_supportFinset_toReal, one_mul]

omit [Fintype ι] in
/-- Expectation of a functional `F` over `c.bind g`. -/
private theorem randParityTree_bind_expect {κ γ : Type*} (c : RandParityTree ι β)
    (g : ParityTree ι β → RandParityTree κ γ) (F : ParityTree κ γ → ℝ) :
    (∑ T' ∈ (c.bind g).supportFinset, ((c.bind g).toPMF T').toReal * F T') =
      ∑ T ∈ c.supportFinset, (c.toPMF T).toReal *
        ∑ T' ∈ (g T).supportFinset, ((g T).toPMF T').toReal * F T' := by
  classical
  have hpt : ∀ T', ((c.bind g).toPMF T').toReal =
      ∑ T ∈ c.supportFinset, (c.toPMF T).toReal * ((g T).toPMF T').toReal := fun T' => by
    rw [RandParityTree.toPMF_bind, PMF.bind_apply, tsum_eq_sum (s := c.supportFinset)]
    · rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
    · intro T hT
      rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT
      simp [hT]
  simp_rw [hpt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.mul_sum]
  have hsub : (g T).supportFinset ⊆ (c.bind g).supportFinset := fun T' hT' => by
    rw [RandParityTree.mem_supportFinset, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff]
    exact ⟨T, (RandParityTree.mem_supportFinset _ _).mp hT,
      (RandParityTree.mem_supportFinset _ _).mp hT'⟩
  symm
  refine (Finset.sum_congr rfl fun T' _ => (mul_assoc _ _ _).symm).trans ?_
  refine Finset.sum_subset hsub fun T' _ hT' => ?_
  rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT'
  simp [hT']

/-- Bounded query cost `min(q(T, x), cap)` used to analyze pruned trees whose query count never
exceeds `n = Fintype.card ι`. -/
@[expose] noncomputable def cappedQueries (cap : ℕ) (x : ι → ZMod 2) (T : ParityTree ι β) : ℝ :=
  min (T.queriesMade x : ℝ) (cap : ℝ)

theorem cappedQueries_eq_min (cap : ℕ) (x : ι → ZMod 2) (T : ParityTree ι β) :
    cappedQueries cap x T = min (T.queriesMade x : ℝ) (cap : ℝ) :=
  rfl

theorem cappedQueries_leaf (cap : ℕ) (x : ι → ZMod 2) (b : β) :
    cappedQueries cap x (.leaf b) = 0 := by
  simp [cappedQueries]

theorem cappedQueries_le_cap (cap : ℕ) (x : ι → ZMod 2) (T : ParityTree ι β) :
    cappedQueries cap x T ≤ (cap : ℝ) :=
  min_le_right _ _

theorem cappedQueries_nonneg (cap : ℕ) (x : ι → ZMod 2) (T : ParityTree ι β) :
    0 ≤ cappedQueries cap x T :=
  le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Expected capped queries of `c : RandParityTree ι β` on input `x`. -/
@[expose] noncomputable def expectCappedQueries (cap : ℕ) (x : ι → ZMod 2)
    (c : RandParityTree ι β) : ℝ :=
  ∑ T ∈ c.supportFinset, (c.toPMF T).toReal * cappedQueries cap x T

theorem expectCappedQueries_eq_sum (cap : ℕ) (x : ι → ZMod 2) (c : RandParityTree ι β) :
    expectCappedQueries cap x c =
      ∑ T ∈ c.supportFinset, (c.toPMF T).toReal * cappedQueries cap x T :=
  rfl

theorem expectCappedQueries_pure_leaf (cap : ℕ) (x : ι → ZMod 2) (b : β) :
    expectCappedQueries cap x (RandParityTree.pure (.leaf b)) = 0 := by
  classical
  rw [expectCappedQueries]
  have hs : (RandParityTree.pure (ParityTree.leaf b : ParityTree ι β)).supportFinset =
      {ParityTree.leaf b} := by ext T'; simp [RandParityTree.toPMF_pure]
  rw [hs, Finset.sum_singleton, cappedQueries_leaf, mul_zero]

theorem expectCappedQueries_le_cap (cap : ℕ) (x : ι → ZMod 2) (c : RandParityTree ι β) :
    expectCappedQueries cap x c ≤ (cap : ℝ) := by
  calc
    expectCappedQueries cap x c
      ≤ ∑ T ∈ c.supportFinset, (c.toPMF T).toReal * (cap : ℝ) :=
        Finset.sum_le_sum fun T _ =>
          mul_le_mul_of_nonneg_left (cappedQueries_le_cap cap x T) ENNReal.toReal_nonneg
    _ = (∑ T ∈ c.supportFinset, (c.toPMF T).toReal) * (cap : ℝ) := by rw [Finset.sum_mul]
    _ = (cap : ℝ) := by rw [c.sum_supportFinset_toReal, one_mul]

theorem expectCappedQueries_nodeRandTree_le (cap : ℕ) (a : ι → ZMod 2)
    (c₀ c₁ : RandParityTree ι β) (x : ι → ZMod 2) :
    expectCappedQueries cap x (nodeRandTree a c₀ c₁) ≤
      1 + if dotProduct a x = 0 then expectCappedQueries cap x c₀
        else expectCappedQueries cap x c₁ := by
  rw [expectCappedQueries, nodeRandTree_expect]
  by_cases hax : dotProduct a x = 0
  · simp only [hax, ↓reduceIte]
    have hstep : ∀ T₀ T₁ : ParityTree ι β,
        cappedQueries cap x (.node a T₀ T₁) ≤ 1 + cappedQueries cap x T₀ := fun T₀ T₁ => by
      simp only [cappedQueries, ParityTree.queriesMade_node, hax, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
      rcases le_total (T₀.queriesMade x : ℝ) (cap : ℝ) with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
    calc
      ∑ T₀ ∈ c₀.supportFinset, (c₀.toPMF T₀).toReal *
          ∑ T₁ ∈ c₁.supportFinset, (c₁.toPMF T₁).toReal * cappedQueries cap x (.node a T₀ T₁)
        ≤ ∑ T₀ ∈ c₀.supportFinset, (c₀.toPMF T₀).toReal *
            ∑ T₁ ∈ c₁.supportFinset, (c₁.toPMF T₁).toReal * (1 + cappedQueries cap x T₀) :=
          Finset.sum_le_sum fun T₀ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun T₁ _ => mul_le_mul_of_nonneg_left (hstep T₀ T₁)
              ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = ∑ T₀ ∈ c₀.supportFinset, (c₀.toPMF T₀).toReal * (1 + cappedQueries cap x T₀) := by
          refine Finset.sum_congr rfl fun T₀ _ => ?_
          rw [← Finset.sum_mul, c₁.sum_supportFinset_toReal, one_mul]
      _ = 1 + expectCappedQueries cap x c₀ := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib, c₀.sum_supportFinset_toReal]
          rfl
  · simp only [hax, ↓reduceIte]
    have hstep : ∀ T₀ T₁ : ParityTree ι β,
        cappedQueries cap x (.node a T₀ T₁) ≤ 1 + cappedQueries cap x T₁ := fun T₀ T₁ => by
      simp only [cappedQueries, ParityTree.queriesMade_node, hax, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
      rcases le_total (T₁.queriesMade x : ℝ) (cap : ℝ) with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
    calc
      ∑ T₀ ∈ c₀.supportFinset, (c₀.toPMF T₀).toReal *
          ∑ T₁ ∈ c₁.supportFinset, (c₁.toPMF T₁).toReal * cappedQueries cap x (.node a T₀ T₁)
        ≤ ∑ T₀ ∈ c₀.supportFinset, (c₀.toPMF T₀).toReal *
            ∑ T₁ ∈ c₁.supportFinset, (c₁.toPMF T₁).toReal * (1 + cappedQueries cap x T₁) :=
          Finset.sum_le_sum fun T₀ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun T₁ _ => mul_le_mul_of_nonneg_left (hstep T₀ T₁)
              ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = ∑ T₁ ∈ c₁.supportFinset, (c₁.toPMF T₁).toReal * (1 + cappedQueries cap x T₁) := by
          rw [← Finset.sum_mul, c₀.sum_supportFinset_toReal, one_mul]
      _ = 1 + expectCappedQueries cap x c₁ := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib, c₁.sum_supportFinset_toReal]
          rfl

private theorem composeTree_expect_eval {κ α : Type*} [Fintype κ]
    (L : (κ → ZMod 2) → (ι → ZMod 2)) (cont : α → RandParityTree ι β)
    (T : ParityTree κ α) (x : ι → ZMod 2) (y : κ → ZMod 2)
    (hL : ∀ w, dotProduct (L w) x = dotProduct w y) (F : β → ℝ) :
    (∑ T' ∈ (composeTree L cont T).supportFinset,
        ((composeTree L cont T).toPMF T').toReal * F (T'.eval x)) =
      ∑ T' ∈ (cont (T.eval y)).supportFinset,
        ((cont (T.eval y)).toPMF T').toReal * F (T'.eval x) := by
  induction T with
  | leaf a => rfl
  | node w t₀ t₁ ih₀ ih₁ =>
    rw [composeTree, nodeRandTree_expect_eval, hL w, ParityTree.eval_node]
    split_ifs <;> [exact ih₀; exact ih₁]

private theorem expectCappedQueries_composeTree_le {κ α : Type*} [Fintype κ]
    (cap : ℕ) (L : (κ → ZMod 2) → (ι → ZMod 2)) (cont : α → RandParityTree ι β)
    (T : ParityTree κ α) (x : ι → ZMod 2) (y : κ → ZMod 2)
    (hL : ∀ w, dotProduct (L w) x = dotProduct w y) :
    expectCappedQueries cap x (composeTree L cont T) ≤
      (T.queriesMade y : ℝ) + expectCappedQueries cap x (cont (T.eval y)) := by
  induction T with
  | leaf a => simp [composeTree]
  | node w t₀ t₁ ih₀ ih₁ =>
    rw [composeTree]
    have hstep := expectCappedQueries_nodeRandTree_le cap (L w)
      (composeTree L cont t₀) (composeTree L cont t₁) x
    rw [hL w] at hstep
    simp only [ParityTree.queriesMade_node, ParityTree.eval_node]
    split_ifs at hstep ⊢ <;> push_cast <;> linarith

theorem composeRandTree_pointwiseErr_le {κ α : Type*} [Fintype κ]
    (L : (κ → ZMod 2) → (ι → ZMod 2)) (cF : RandParityTree κ α)
    (cont : α → RandParityTree ι β) (f : (κ → ZMod 2) → α)
    (target : (ι → ZMod 2) → β) (x : ι → ZMod 2) (y : κ → ZMod 2)
    (hL : ∀ w, dotProduct (L w) x = dotProduct w y) :
    (composeRandTree L cF cont).pointwiseErr target x ≤
      cF.pointwiseErr f y + (cont (f y)).pointwiseErr target x := by
  classical
  rw [RandParityTree.pointwiseErr_eq_sum, composeRandTree, randParityTree_bind_expect,
    RandParityTree.pointwiseErr_eq_sum]
  have hterm : ∀ T ∈ cF.supportFinset,
      (∑ T' ∈ (composeTree L cont T).supportFinset,
          ((composeTree L cont T).toPMF T').toReal * if T'.eval x = target x then (0 : ℝ) else 1) ≤
        (if T.eval y = f y then (0 : ℝ) else 1) + (cont (f y)).pointwiseErr target x := by
    intro T _
    rw [composeTree_expect_eval L cont T x y hL (fun b => if b = target x then (0 : ℝ) else 1),
      ← RandParityTree.pointwiseErr_eq_sum]
    by_cases heq : T.eval y = f y
    · simp [heq]
    · simp only [heq, ↓reduceIte]
      have h1 := (cont (T.eval y)).pointwiseErr_le_one target x
      have h2 := (cont (f y)).pointwiseErr_nonneg target x
      linarith
  calc
    (∑ T ∈ cF.supportFinset, (cF.toPMF T).toReal *
        ∑ T' ∈ (composeTree L cont T).supportFinset,
          ((composeTree L cont T).toPMF T').toReal * if T'.eval x = target x then (0 : ℝ) else 1)
      ≤ ∑ T ∈ cF.supportFinset, (cF.toPMF T).toReal *
          ((if T.eval y = f y then (0 : ℝ) else 1) + (cont (f y)).pointwiseErr target x) :=
        Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hterm T hT) ENNReal.toReal_nonneg
    _ = (∑ T ∈ cF.supportFinset, (cF.toPMF T).toReal * if T.eval y = f y then (0 : ℝ) else 1) +
          (cont (f y)).pointwiseErr target x := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, cF.sum_supportFinset_toReal,
          one_mul]

theorem expectCappedQueries_composeRandTree_le {κ α : Type*} [Fintype κ]
    (cap : ℕ) (L : (κ → ZMod 2) → (ι → ZMod 2)) (cF : RandParityTree κ α)
    (cont : α → RandParityTree ι β) (f : (κ → ZMod 2) → α)
    (x : ι → ZMod 2) (y : κ → ZMod 2) (hL : ∀ w, dotProduct (L w) x = dotProduct w y) :
    expectCappedQueries cap x (composeRandTree L cF cont) ≤
      cF.pointwiseErr f y * (cap : ℝ) + (cF.depth : ℝ) +
        expectCappedQueries cap x (cont (f y)) := by
  classical
  rw [expectCappedQueries, composeRandTree, randParityTree_bind_expect,
    RandParityTree.pointwiseErr_eq_sum]
  have hterm : ∀ T ∈ cF.supportFinset,
      expectCappedQueries cap x (composeTree L cont T) ≤
        (if T.eval y = f y then (0 : ℝ) else 1) * (cap : ℝ) + (cF.depth : ℝ) +
          expectCappedQueries cap x (cont (f y)) := by
    intro T hT
    by_cases heq : T.eval y = f y
    · simp only [heq, ↓reduceIte, zero_mul, zero_add]
      have h1 := expectCappedQueries_composeTree_le cap L cont T x y hL
      rw [heq] at h1
      have hq : (T.queriesMade y : ℝ) ≤ (cF.depth : ℝ) := by
        exact_mod_cast (T.queriesMade_le_depth y).trans
          (RandParityTree.le_depth ((RandParityTree.mem_supportFinset _ _).mp hT))
      linarith
    · simp only [heq, ↓reduceIte, one_mul]
      have h1 := expectCappedQueries_le_cap cap x (composeTree L cont T)
      have h2 : 0 ≤ expectCappedQueries cap x (cont (f y)) :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (cappedQueries_nonneg _ _ _)
      have h3 : (0 : ℝ) ≤ (cF.depth : ℝ) := Nat.cast_nonneg _
      linarith
  calc
    ∑ T ∈ cF.supportFinset, (cF.toPMF T).toReal * expectCappedQueries cap x (composeTree L cont T)
      ≤ ∑ T ∈ cF.supportFinset, (cF.toPMF T).toReal *
          ((if T.eval y = f y then (0 : ℝ) else 1) * (cap : ℝ) + (cF.depth : ℝ) +
            expectCappedQueries cap x (cont (f y))) :=
        Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hterm T hT) ENNReal.toReal_nonneg
    _ = (∑ T ∈ cF.supportFinset, (cF.toPMF T).toReal * if T.eval y = f y then (0 : ℝ) else 1) *
          (cap : ℝ) + (cF.depth : ℝ) + expectCappedQueries cap x (cont (f y)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
          cF.sum_supportFinset_toReal, one_mul]

/-! ### `Algorithm 6` (`buildList`) and `Algorithm 7` (`zeroQueryTree`) -/

/-- Entry recorded by `buildList` (`algorithm:build_list`) when adding an active unknown coordinate
`coord` at node `(query, child₀, child₁)`, storing the state needed to resume `Algorithm 5` if the
`for`-loop breaks at `coord`. -/
structure BuildEntry (ι β : Type*) where
  /-- Coordinate `j ∈ D^{u, p'}` appended to `J`. -/
  coord : ι
  /-- Query vector `Q^u` at node `u = w_j`. -/
  query : ι → ZMod 2
  /-- Zero-outcome subtree `child(u, 0)`. -/
  child₀ : ParityTree ι β
  /-- One-outcome subtree `child(u, 1)`. -/
  child₁ : ParityTree ι β
  /-- Ancestor query span `col(Q^{\prec u})` before node `u`. -/
  spanBefore : Submodule (ZMod 2) (ι → ZMod 2)
  /-- Ancestor affine subspace `A` before node `u`. -/
  spaceBefore : AffineSubspace (ZMod 2) (ι → ZMod 2)
  /-- Updated partial view obtained by setting earlier entries in `J` to `0` and `coord` to `★`. -/
  viewAfterStar : PartialView ι

/-- Inner loop of `buildList` over a list `L` of active coordinates at node `(a, t₀, t₁)`:
records each coordinate `j ∈ L` with its resumption snapshot and sets `p'_j ← 0`. -/
@[expose] noncomputable def addActiveEntries (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) :
    PartialView ι → List ι → List (BuildEntry ι β) × PartialView ι
  | p, [] => ([], p)
  | p, j :: js =>
    let _ : DecidableEq ι := Classical.decEq ι
    let pStar := Function.update p j TriState.star
    let pZero := Function.update p j TriState.zero
    let res := addActiveEntries a t₀ t₁ M A pZero js
    (⟨j, a, t₀, t₁, M, A, pStar⟩ :: res.1, res.2)

omit [Fintype ι] in
private theorem addActiveEntries_cons [DecidableEq ι] (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (j : ι) (js : List ι) :
    addActiveEntries a t₀ t₁ M A p (j :: js) =
      let res := addActiveEntries a t₀ t₁ M A (Function.update p j TriState.zero) js
      (⟨j, a, t₀, t₁, M, A, Function.update p j TriState.star⟩ :: res.1, res.2) := by
  conv_lhs => unfold addActiveEntries
  exact congrArg (fun d : DecidableEq ι =>
    let _ : DecidableEq ι := d
    let res := addActiveEntries a t₀ t₁ M A (Function.update p j TriState.zero) js
    (⟨j, a, t₀, t₁, M, A, Function.update p j TriState.star⟩ :: res.1, res.2))
    (Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›)

/-- `Algorithm 6` (`algorithm:build_list`): traverses `T` assuming all unknown coordinates are `0`,
returning the ordered list `J` of active coordinates (with resumption snapshots) and the reached
leaf output `ℓ`. -/
@[expose] noncomputable def buildList :
    ParityTree ι β → Submodule (ZMod 2) (ι → ZMod 2) →
    AffineSubspace (ZMod 2) (ι → ZMod 2) → PartialView ι →
    List (BuildEntry ι β) × β
  | .leaf b, _, _, _ => ([], b)
  | .node a t₀ t₁, M, A, p =>
    let _ : DecidableEq ι := Classical.decEq ι
    let M' := M ⊔ Submodule.span (ZMod 2) {a}
    let D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    let res := addActiveEntries a t₀ t₁ M A p D
    let pAfter := res.2
    let b := inferredBit A pAfter a
    let tail :=
      if b = 0 then buildList t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) pAfter
      else buildList t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) pAfter
    (res.1 ++ tail.1, tail.2)

/-- `Algorithm 7` (`algorithm:zero_query`): runs `buildList` from the root with `p = ?^n` and
returns the leaf value `L(ℓ)` as a zero-query parity decision tree. -/
@[expose] noncomputable def zeroQueryTree (T : ParityTree ι β) : ParityTree ι β :=
  ParityTree.leaf (buildList T ⊥ ⊤ (fun _ => TriState.unknown)).2

theorem depth_zeroQueryTree (T : ParityTree ι β) : (zeroQueryTree T).depth = 0 := rfl

omit [Fintype ι] in
private theorem addActiveEntries_spec [DecidableEq ι] (a : ι → ZMod 2) (t₀ t₁ : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) :
    ∀ (L : List ι) (q : PartialView ι),
      L.Nodup → (∀ j ∈ L, q j = .unknown) →
      let res := addActiveEntries a t₀ t₁ M A q L
      res.1.map (·.coord) = L ∧
      (∀ k : ι, res.2 k = if k ∈ L then TriState.zero else q k) ∧
      (∀ (r : ℕ) (hr : r < res.1.length),
        let e := res.1[r]'hr
        e.query = a ∧ e.child₀ = t₀ ∧ e.child₁ = t₁ ∧ e.spanBefore = M ∧ e.spaceBefore = A ∧
        (∀ k : ι, e.viewAfterStar k =
          if k = e.coord then TriState.star
          else if k ∈ L.take r then TriState.zero
          else q k)) := by
  classical
  intro L
  induction L with
  | nil =>
    intro q _ _
    refine ⟨rfl, fun k => by simp [addActiveEntries], fun r hr => by simp [addActiveEntries] at hr⟩
  | cons j js ih =>
    intro q hnd hunk
    have hj_not_js : j ∉ js := (List.nodup_cons.mp hnd).1
    have hjs_nd : js.Nodup := (List.nodup_cons.mp hnd).2
    have hq_unk : ∀ k ∈ js, Function.update q j TriState.zero k = TriState.unknown := fun k hk => by
      have hkj : k ≠ j := fun h => hj_not_js (h ▸ hk)
      rw [Function.update_of_ne hkj]
      exact hunk k (List.mem_cons_of_mem j hk)
    obtain ⟨hmap, hp_end, hentry⟩ := ih (Function.update q j TriState.zero) hjs_nd hq_unk
    set sub := addActiveEntries a t₀ t₁ M A (Function.update q j TriState.zero) js
    refine ⟨?_, ?_, ?_⟩
    · simp only [addActiveEntries_cons, List.map_cons]
      exact congrArg (j :: ·) hmap
    · intro k
      simp only [addActiveEntries_cons]
      rw [hp_end k]
      by_cases hkj : k = j
      · subst hkj; simp [hj_not_js]
      · simp [hkj]
    · intro r hr
      cases r with
      | zero =>
        simp only [addActiveEntries_cons, List.getElem_cons_zero, List.take_zero, List.not_mem_nil,
          ↓reduceIte, true_and]
        intro k
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]
      | succ r' =>
        have hr' : r' < sub.1.length := by simpa [addActiveEntries_cons, sub] using hr
        obtain ⟨hq, hc0, hc1, hsp, hA, hv⟩ := hentry r' hr'
        simp only [addActiveEntries_cons, List.getElem_cons_succ]
        refine ⟨hq, hc0, hc1, hsp, hA, fun k => ?_⟩
        simp only [List.take_succ_cons, List.mem_cons]
        rw [hv k]
        have he_ne_j : (sub.1[r']'hr').coord ≠ j := by
          intro heq
          have hmem : (sub.1[r']'hr').coord ∈ sub.1.map (·.coord) :=
            List.mem_map.mpr ⟨_, List.getElem_mem hr', rfl⟩
          rw [hmap, heq] at hmem
          exact hj_not_js hmem
        by_cases hke : k = (sub.1[r']'hr').coord
        · simp [sub, hke]
        · by_cases hkj : k = j
          · subst hkj; simp [sub, hke]
          · simp [sub, hke, hkj]

/-- Structural invariant of `buildList T M A p = (J, leafVal)`:
1. Coordinates in `J` are distinct and all lie in `viewUnknown p`.
2. Every entry `e = J[r]` has `RankInvariant (e.spanBefore ⊔ span {e.query}) e.viewAfterStar`,
   `e.spaceBefore.direction = orthSub e.spanBefore`, and its view `e.viewAfterStar` updates `p`
   by setting `J.take r` to `.zero` and `e.coord` to `.star`.
3. For any `x ∈ A` vanishing on `viewZero p`:
   - If `x` vanishes on `J.take r`, then `x ∈ e.spaceBefore`, `x` vanishes on
     `viewZero e.viewAfterStar`, `T.eval x = (node e.query e.child₀ e.child₁).eval x`, and
     `e.spanBefore ⊔ span(pathQuerySet (node ...) x) = M ⊔ span(pathQuerySet T x)`.
   - If `x` vanishes on all of `J`, then `leafVal = T.eval x`. -/
theorem buildList_spec [DecidableEq ι] (T : ParityTree ι β) :
    ∀ (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
      (p : PartialView ι),
      RankInvariant M p → A.direction = orthSub M →
      (∃ x₀ ∈ A, ∀ j ∈ viewZero p, x₀ j = 0) →
      let J := (buildList T M A p).1
      let leafVal := (buildList T M A p).2
      (J.map (·.coord)).Nodup ∧
      (∀ e ∈ J, p e.coord = .unknown) ∧
      (∀ (r : ℕ) (hr : r < J.length),
        let e := J[r]'hr
        RankInvariant (e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}) e.viewAfterStar ∧
        e.spaceBefore.direction = orthSub e.spanBefore ∧
        (∀ k : ι, e.viewAfterStar k =
          if k = e.coord then TriState.star
          else if k ∈ (J.take r).map (·.coord) then TriState.zero
          else p k)) ∧
      (∀ x : ι → ZMod 2, x ∈ A → (∀ k ∈ viewZero p, x k = 0) →
        (∀ (r : ℕ) (hr : r < J.length),
          (∀ s (hs : s < r), x (J[s]'(lt_trans hs hr)).coord = 0) →
          let e := J[r]'hr
          x ∈ e.spaceBefore ∧
          (∀ k ∈ viewZero e.viewAfterStar, x k = 0) ∧
          T.eval x = (ParityTree.node e.query e.child₀ e.child₁).eval x ∧
          e.spanBefore ⊔ Submodule.span (ZMod 2)
              (pathQuerySet (ParityTree.node e.query e.child₀ e.child₁) x) =
            M ⊔ Submodule.span (ZMod 2) (pathQuerySet T x)) ∧
        ((∀ e ∈ J, x e.coord = 0) → leafVal = T.eval x)) := by
  classical
  induction T with
  | leaf b =>
    intro M A p _ _ _
    refine ⟨List.nodup_nil, fun _ h => by simp [buildList] at h,
      fun r hr => by simp [buildList] at hr,
      fun x _ _ => ⟨fun r hr => by simp [buildList] at hr, fun _ => rfl⟩⟩
  | node a t₀ t₁ ih₀ ih₁ =>
    intro M A p hinv hdir hne
    set M' := M ⊔ Submodule.span (ZMod 2) {a}
    set D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    have hD_nd : D.Nodup := nodup_coordOrder.filter _
    have hD_mem : ∀ j : ι, j ∈ D ↔ j ∈ activeCoords M a p := fun j => by
      simp [D, List.mem_filter, mem_coordOrder]
    have hD_unk : ∀ j ∈ D, p j = .unknown := fun j hj =>
      (Finset.mem_filter.mp (activeCoords_subset_unknown M a p ((hD_mem j).mp hj))).2
    obtain ⟨hE_map, hpAfter_eq, hE_entry⟩ := addActiveEntries_spec a t₀ t₁ M A D p hD_nd hD_unk
    generalize hres_eq : addActiveEntries a t₀ t₁ M A p D = res at hE_map hpAfter_eq hE_entry
    rcases res with ⟨E, pAfter⟩
    dsimp only at hE_map hpAfter_eq hE_entry
    have hE_len : E.length = D.length := by rw [← List.length_map (f := (·.coord)), hE_map]
    have hpAfter_star : viewStar pAfter = viewStar p := by
      ext k
      simp only [mem_viewStar, hpAfter_eq k]
      by_cases hk : k ∈ D
      · simp only [hk, ↓reduceIte, hD_unk k hk]
        exact ⟨fun h => TriState.noConfusion h, fun h => TriState.noConfusion h⟩
      · simp only [hk, ↓reduceIte]
    have hpAfter_ne0 : viewNeZero pAfter = viewNeZero p \ activeCoords M a p := by
      ext k
      simp only [mem_viewNeZero, Finset.mem_sdiff, hpAfter_eq k, ← hD_mem k]
      by_cases hk : k ∈ D <;> simp [hk]
    have hinv_after : RankInvariant M' pAfter :=
      (rank_invariant hinv).2.1 pAfter hpAfter_star hpAfter_ne0
    have hcr_after : coordRank (viewNeZero pAfter) M' = coordRank (viewNeZero pAfter) M := by
      have hsub1 : viewStar p ⊆ viewNeZero pAfter := by
        rw [← hpAfter_star]; intro j hj
        have h := mem_viewStar.mp hj; simp [mem_viewNeZero, h]
      have hsub2 : viewNeZero pAfter ⊆ viewNeZero p := by
        rw [hpAfter_ne0]; exact Finset.sdiff_subset
      have h1 : (viewStar p).card ≤ coordRank (viewNeZero pAfter) M :=
        hinv.2 ▸ coordRank_mono_set hsub1 M
      have h2 : coordRank (viewNeZero pAfter) M ≤ (viewStar p).card :=
        (coordRank_mono_set hsub2 M).trans_eq (hinv.1.trans hinv.2)
      have h3 : coordRank (viewNeZero pAfter) M' = (viewStar p).card := by
        rw [hinv_after.1, hinv_after.2, hpAfter_star]
      omega
    set b := inferredBit A pAfter a
    have hb_if : (if b = 0 then (0 : ZMod 2) else 1) = b := by
      rcases zmod2_eq_zero_or_one b with hb | hb <;> simp [hb]
    set Ab := A ⊓ ParityTree.parityHyperplane a (if b = 0 then 0 else 1)
    set tChild := if b = 0 then t₀ else t₁
    obtain ⟨⟨y, hyA, hyz⟩, hy_unk⟩ :=
      (equiv_unknown_of_rankInvariant hinv hdir hne).2 (fun _ => 0)
    have hyz_after : ∀ k ∈ viewZero pAfter, y k = 0 := fun k hk => by
      have hp0 : pAfter k = .zero := (Finset.mem_filter.mp hk).2
      rw [hpAfter_eq k] at hp0
      by_cases hkD : k ∈ D
      · exact congr_fun hy_unk ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD_unk k hkD⟩⟩
      · simp only [hkD, ↓reduceIte] at hp0
        exact hyz k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩)
    have hy_dot : dotProduct a y = (if b = 0 then 0 else 1) := by
      rw [hb_if]
      exact (inferredBit_eq_dotProduct hdir hcr_after hyA hyz_after).symm
    have hyH : y ∈ ParityTree.parityHyperplane a (if b = 0 then 0 else 1) :=
      (ParityTree.mem_parityHyperplane _ _ _).mpr hy_dot
    have hne_after : ∃ x₀ ∈ Ab, ∀ j ∈ viewZero pAfter, x₀ j = 0 := ⟨y, ⟨hyA, hyH⟩, hyz_after⟩
    have hdir_after : Ab.direction = orthSub M' := by
      rw [AffineSubspace.direction_inf_of_mem hyA hyH, hdir, direction_parityHyperplane hyH,
        ← orthSub_sup]
    have htail :
        let Jt := (buildList tChild M' Ab pAfter).1
        let lt := (buildList tChild M' Ab pAfter).2
        (Jt.map (·.coord)).Nodup ∧
        (∀ e ∈ Jt, pAfter e.coord = .unknown) ∧
        (∀ (r : ℕ) (hr : r < Jt.length),
          let e := Jt[r]'hr
          RankInvariant (e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}) e.viewAfterStar ∧
          e.spaceBefore.direction = orthSub e.spanBefore ∧
          (∀ k : ι, e.viewAfterStar k =
            if k = e.coord then TriState.star
            else if k ∈ (Jt.take r).map (·.coord) then TriState.zero
            else pAfter k)) ∧
        (∀ x : ι → ZMod 2, x ∈ Ab → (∀ k ∈ viewZero pAfter, x k = 0) →
          (∀ (r : ℕ) (hr : r < Jt.length),
            (∀ s (hs : s < r), x (Jt[s]'(lt_trans hs hr)).coord = 0) →
            let e := Jt[r]'hr
            x ∈ e.spaceBefore ∧
            (∀ k ∈ viewZero e.viewAfterStar, x k = 0) ∧
            tChild.eval x = (ParityTree.node e.query e.child₀ e.child₁).eval x ∧
            e.spanBefore ⊔ Submodule.span (ZMod 2)
                (pathQuerySet (ParityTree.node e.query e.child₀ e.child₁) x) =
              M' ⊔ Submodule.span (ZMod 2) (pathQuerySet tChild x)) ∧
          ((∀ e ∈ Jt, x e.coord = 0) → lt = tChild.eval x)) := by
      by_cases hb0 : b = 0
      · simpa only [tChild, hb0, ↓reduceIte] using ih₀ M' Ab pAfter hinv_after hdir_after hne_after
      · simpa only [tChild, hb0, ↓reduceIte] using ih₁ M' Ab pAfter hinv_after hdir_after hne_after
    generalize hbuild_tail : buildList tChild M' Ab pAfter = tailRes at htail
    rcases tailRes with ⟨Jtail, leafTail⟩
    obtain ⟨htail_nd, htail_unk, htail_entry, htail_x⟩ := htail
    have hbuild_eq : buildList (ParityTree.node a t₀ t₁) M A p = (E ++ Jtail, leafTail) := by
      have hstep : buildList (ParityTree.node a t₀ t₁) M A p =
          let M' := M ⊔ Submodule.span (ZMod 2) {a}
          let D' := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
          let res := addActiveEntries a t₀ t₁ M A p D'
          let pAfter' := res.2
          let b' := inferredBit A pAfter' a
          let tail :=
            if b' = 0 then buildList t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) pAfter'
            else buildList t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) pAfter'
          (res.1 ++ tail.1, tail.2) := by
        conv_lhs => unfold buildList
        exact congrArg (fun d : DecidableEq ι =>
          let _ : DecidableEq ι := d
          let M' := M ⊔ Submodule.span (ZMod 2) {a}
          let D' := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
          let res := addActiveEntries a t₀ t₁ M A p D'
          let pAfter' := res.2
          let b' := inferredBit A pAfter' a
          let tail :=
            if b' = 0 then buildList t₀ M' (A ⊓ ParityTree.parityHyperplane a 0) pAfter'
            else buildList t₁ M' (A ⊓ ParityTree.parityHyperplane a 1) pAfter'
          (res.1 ++ tail.1, tail.2)) (Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›)
      rw [hstep]
      dsimp only
      change (let res := addActiveEntries a t₀ t₁ M A p D; _) = _
      rw [hres_eq]
      by_cases hb0 : b = 0
      · have ht : buildList t₀ (M ⊔ Submodule.span (ZMod 2) {a})
            (A ⊓ ParityTree.parityHyperplane a 0) pAfter = (Jtail, leafTail) := by
          simpa [tChild, Ab, M', hb0] using hbuild_tail
        simp only [show inferredBit A pAfter a = 0 from hb0, ↓reduceIte, ht]
      · have ht : buildList t₁ (M ⊔ Submodule.span (ZMod 2) {a})
            (A ⊓ ParityTree.parityHyperplane a 1) pAfter = (Jtail, leafTail) := by
          simpa [tChild, Ab, M', hb0] using hbuild_tail
        simp only [show inferredBit A pAfter a ≠ 0 from hb0, ↓reduceIte, ht]
    rw [hbuild_eq]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- (1) Nodup
      rw [List.map_append, hE_map, List.nodup_append]
      refine ⟨hD_nd, htail_nd, fun j hjD c hc hEq => ?_⟩
      subst hEq
      obtain ⟨e, heJ, rfl⟩ := List.mem_map.mp hc
      have hu := htail_unk e heJ
      rw [hpAfter_eq e.coord] at hu
      simp only [hjD, ↓reduceIte] at hu
      exact TriState.noConfusion hu
    · -- (2) All coords unknown in `p`
      intro e he
      rcases List.mem_append.mp he with heE | heT
      · exact hD_unk e.coord (hE_map ▸ List.mem_map.mpr ⟨e, heE, rfl⟩)
      · have hu := htail_unk e heT
        rw [hpAfter_eq e.coord] at hu
        by_cases hD' : e.coord ∈ D
        · simp only [hD', ↓reduceIte] at hu
          exact TriState.noConfusion hu
        · simp only [hD', ↓reduceIte] at hu
          exact hu
    · -- (3) Entry invariants
      intro r hr
      by_cases hrE : r < E.length
      · have hget : (E ++ Jtail)[r]'hr = E[r]'hrE := List.getElem_append_left hrE
        rw [hget]
        obtain ⟨hq, hc0, hc1, hsp, hA, hv⟩ := hE_entry r hrE
        have he_memD : (E[r]'hrE).coord ∈ D :=
          hE_map ▸ List.mem_map.mpr ⟨E[r]'hrE, List.getElem_mem hrE, rfl⟩
        have htake_map : ((E ++ Jtail).take r).map (·.coord) = D.take r := by
          rw [List.take_append_of_le_length (le_of_lt hrE), List.map_take, hE_map]
        have hstar' : viewStar (E[r]'hrE).viewAfterStar = insert (E[r]'hrE).coord (viewStar p) := by
          ext k
          simp only [mem_viewStar, Finset.mem_insert, hv k]
          by_cases hke : k = (E[r]'hrE).coord
          · simp [hke]
          · by_cases hkD : k ∈ D.take r
            · have hpk := hD_unk k (List.mem_of_mem_take hkD)
              simp only [hke, hkD, ↓reduceIte, hpk, false_or]
              exact ⟨fun h => TriState.noConfusion h, fun h => TriState.noConfusion h⟩
            · simp only [hke, hkD, ↓reduceIte, false_or]
        have hne0_sub : viewNeZero (E[r]'hrE).viewAfterStar ⊆ viewNeZero p := by
          intro k hk
          simp only [mem_viewNeZero, hv k] at hk ⊢
          intro hp0
          have hne_e : k ≠ (E[r]'hrE).coord := fun h => by
            have := hD_unk _ he_memD; rw [← h, hp0] at this; exact TriState.noConfusion this
          have hnot_take : k ∉ D.take r := fun h => by
            have := hD_unk k (List.mem_of_mem_take h); rw [hp0] at this
            exact TriState.noConfusion this
          simp only [hne_e, hnot_take, ↓reduceIte] at hk
          exact hk hp0
        refine ⟨?_, by rw [hA, hsp, hdir], fun k => by rw [hv k, htake_map]⟩
        rw [hsp, hq]
        exact (rank_invariant hinv).2.2 (E[r]'hrE).coord (E[r]'hrE).viewAfterStar
          ((hD_mem _).mp he_memD) hstar' hne0_sub
      · have hr' : r - E.length < Jtail.length := by
          rw [List.length_append] at hr; omega
        have hget : (E ++ Jtail)[r]'hr = Jtail[r - E.length]'hr' :=
          List.getElem_append_right (Nat.le_of_not_lt hrE)
        rw [hget]
        obtain ⟨hinv_e, hdir_e, hv_e⟩ := htail_entry (r - E.length) hr'
        refine ⟨hinv_e, hdir_e, fun k => ?_⟩
        rw [hv_e k, hpAfter_eq k]
        have htake : ((E ++ Jtail).take r).map (·.coord) =
            D ++ (Jtail.take (r - E.length)).map (·.coord) := by
          rw [List.take_append, List.take_of_length_le (Nat.le_of_not_lt hrE), List.map_append,
            hE_map]
        simp only [htake, List.mem_append]
        by_cases hke : k = (Jtail[r - E.length]'hr').coord
        · simp only [hke, ↓reduceIte]
        · by_cases hkT : k ∈ (Jtail.take (r - E.length)).map (·.coord)
          · simp only [hke, hkT, ↓reduceIte, or_true]
          · by_cases hkD : k ∈ D
            · simp only [hke, hkT, hkD, ↓reduceIte, true_or]
            · simp only [hke, hkT, hkD, ↓reduceIte, or_false]
    · -- (4) Evaluation & path-span invariance for `x ∈ A` vanishing on `viewZero p`
      intro x hxA hxz
      -- Helper: if `x` vanishes on all of `E`, then `x ∈ Ab` and `x` vanishes on `viewZero pAfter`
      have hpass_E : (∀ s (hs : s < E.length), x (E[s]'hs).coord = 0) →
          x ∈ Ab ∧ (∀ k ∈ viewZero pAfter, x k = 0) ∧
            (ParityTree.node a t₀ t₁).eval x = tChild.eval x ∧
            M ⊔ Submodule.span (ZMod 2) (pathQuerySet (ParityTree.node a t₀ t₁) x) =
              M' ⊔ Submodule.span (ZMod 2) (pathQuerySet tChild x) := by
        intro hxE
        have hxD : ∀ j ∈ D, x j = 0 := fun j hj => by
          rw [← hE_map] at hj
          obtain ⟨e, heE, rfl⟩ := List.mem_map.mp hj
          obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp heE
          exact hxE s hs
        have hxz_after : ∀ k ∈ viewZero pAfter, x k = 0 := fun k hk => by
          have hp0 : pAfter k = .zero := (Finset.mem_filter.mp hk).2
          rw [hpAfter_eq k] at hp0
          by_cases hkD : k ∈ D
          · exact hxD k hkD
          · simp only [hkD, ↓reduceIte] at hp0
            exact hxz k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩)
        have hax : dotProduct a x = b :=
          (inferredBit_eq_dotProduct hdir hcr_after hxA hxz_after).symm
        have hxAb : x ∈ Ab :=
          ⟨hxA, (ParityTree.mem_parityHyperplane _ _ _).mpr (by rw [hb_if]; exact hax)⟩
        have heval : (ParityTree.node a t₀ t₁).eval x = tChild.eval x := by
          simp only [ParityTree.eval_node, hax, tChild]
          split_ifs <;> rfl
        have hspan :
            M ⊔ Submodule.span (ZMod 2) (pathQuerySet (ParityTree.node a t₀ t₁) x) =
              M' ⊔ Submodule.span (ZMod 2) (pathQuerySet tChild x) := by
          have hpq : pathQuerySet (ParityTree.node a t₀ t₁) x =
              insert a (pathQuerySet tChild x) := by
            simp only [pathQuerySet_node, hax, tChild]
            split_ifs <;> rfl
          rw [hpq, Submodule.span_insert, show M' = M ⊔ Submodule.span (ZMod 2) {a} from rfl,
            sup_assoc]
        exact ⟨hxAb, hxz_after, heval, hspan⟩
      constructor
      · intro r hr hpre
        by_cases hrE : r < E.length
        · have hget : (E ++ Jtail)[r]'hr = E[r]'hrE := List.getElem_append_left hrE
          rw [hget]
          obtain ⟨hq, hc0, hc1, hsp, hA, hv⟩ := hE_entry r hrE
          refine ⟨by rw [hA]; exact hxA, ?_, by rw [hq, hc0, hc1], by rw [hsp, hq, hc0, hc1]⟩
          intro k hk
          have hp0 : (E[r]'hrE).viewAfterStar k = .zero := (Finset.mem_filter.mp hk).2
          rw [hv k] at hp0
          by_cases hke : k = (E[r]'hrE).coord
          · simp [hke] at hp0
          · by_cases hkD : k ∈ D.take r
            · have hk_map : k ∈ (E.take r).map (·.coord) := by
                rw [List.map_take, hE_map]; exact hkD
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk_map
              obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp he
              have hs_min : s < min r E.length := by simpa [List.length_take] using hs
              have hsr : s < r := lt_of_lt_of_le hs_min (min_le_left _ _)
              have hget_s : (E.take r)[s]'hs = (E ++ Jtail)[s]'(lt_trans hsr hr) := by
                rw [List.getElem_take, List.getElem_append_left (lt_trans hsr hrE)]
              rw [hget_s]
              exact hpre s hsr
            · simp only [hke, hkD, ↓reduceIte] at hp0
              exact hxz k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩)
        · have hE_zero : ∀ s (hs : s < E.length), x (E[s]'hs).coord = 0 := fun s hs => by
            have hsr : s < r := lt_of_lt_of_le hs (Nat.le_of_not_lt hrE)
            have hget_s : E[s]'hs = (E ++ Jtail)[s]'(lt_trans hsr hr) :=
              (List.getElem_append_left hs).symm
            rw [hget_s]; exact hpre s hsr
          obtain ⟨hxAb, hxz_after, heval, hspan⟩ := hpass_E hE_zero
          have hr' : r - E.length < Jtail.length := by rw [List.length_append] at hr; omega
          have hget : (E ++ Jtail)[r]'hr = Jtail[r - E.length]'hr' :=
            List.getElem_append_right (Nat.le_of_not_lt hrE)
          rw [hget]
          have hpre' : ∀ s (hs : s < r - E.length),
              x (Jtail[s]'(lt_trans hs hr')).coord = 0 := fun s hs => by
            have hsr : E.length + s < r := by omega
            have hget_s : Jtail[s]'(lt_trans hs hr') =
                (E ++ Jtail)[E.length + s]'(lt_trans hsr hr) := by
              rw [List.getElem_append_right (Nat.le_add_right _ _)]
              exact Option.some.inj (by
                rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem,
                  Nat.add_sub_cancel_left])
            rw [hget_s]; exact hpre (E.length + s) hsr
          obtain ⟨h1, h2, h3, h4⟩ := (htail_x x hxAb hxz_after).1 (r - E.length) hr' hpre'
          exact ⟨h1, h2, heval.trans h3, h4.trans hspan.symm⟩
      · intro hxJ
        have hE_zero : ∀ s (hs : s < E.length), x (E[s]'hs).coord = 0 := fun s hs =>
          hxJ (E[s]'hs) (List.mem_append_left _ (List.getElem_mem hs))
        obtain ⟨hxAb, hxz_after, heval, _⟩ := hpass_E hE_zero
        have htail_zero : ∀ e ∈ Jtail, x e.coord = 0 := fun e he =>
          hxJ e (List.mem_append_right _ he)
        exact ((htail_x x hxAb hxz_after).2 htail_zero).trans heval.symm

/-! ### Partial-View Conditioning Weights `W p ρ` and `for`-Loop Coupling -/

/-- Single-coordinate transition weight of `ρ_j ∈ {0, ★}` under `ℛ_μ^x`. -/
@[expose] noncomputable def condFixingCoordWeight (μ : PMF (ι → ZMod 2))
    (x : ι → ZMod 2) (j : ι) (v : FixingVal) : ℝ :=
  if x j = 1 then (if v = .star then 1 else 0)
  else (if v = .star then condStarProb μ j else 1 - condStarProb μ j)

omit [Fintype ι] in
theorem condFixingCoordWeight_apply (μ : PMF (ι → ZMod 2)) (x : ι → ZMod 2) (j : ι)
    (v : FixingVal) :
    condFixingCoordWeight μ x j v =
      if x j = 1 then (if v = .star then 1 else 0)
      else (if v = .star then condStarProb μ j else 1 - condStarProb μ j) :=
  rfl

omit [Fintype ι] in
theorem condFixingCoordWeight_nonneg (μ : PMF (ι → ZMod 2)) (x : ι → ZMod 2)
    (j : ι) (v : FixingVal) : 0 ≤ condFixingCoordWeight μ x j v := by
  simp only [condFixingCoordWeight]
  split_ifs
  · norm_num
  · norm_num
  · exact condStarProb_nonneg μ j
  · linarith [condStarProb_le_one μ j]

omit [Fintype ι] in
theorem condFixingCoordWeight_sum (μ : PMF (ι → ZMod 2)) (x : ι → ZMod 2) (j : ι) :
    condFixingCoordWeight μ x j .zero + condFixingCoordWeight μ x j .star = 1 := by
  simp only [condFixingCoordWeight, show FixingVal.zero ≠ FixingVal.star by decide, ↓reduceIte]
  split_ifs <;> ring

/-- Conditional weight `W(p, ρ) = Pr_{ρ' ~ ℛ_μ^x}[ρ' = ρ | ρ' ~ p]` of a partial fixing `ρ` given
consistency with a partial view `p`. -/
@[expose] noncomputable def condFixingPartialWeight (μ : PMF (ι → ZMod 2))
    (x : ι → ZMod 2) (p : PartialView ι) (ρ : PartialFixing ι) : ℝ :=
  let _ := Classical.propDecidable
  if FixingConsistent ρ p then
    ∏ j ∈ viewUnknown p, condFixingCoordWeight μ x j (ρ j)
  else 0

theorem condFixingPartialWeight_of_consistent {μ : PMF (ι → ZMod 2)} {x : ι → ZMod 2}
    {p : PartialView ι} {ρ : PartialFixing ι} (hc : FixingConsistent ρ p) :
    condFixingPartialWeight μ x p ρ =
      ∏ j ∈ viewUnknown p, condFixingCoordWeight μ x j (ρ j) := by
  unfold condFixingPartialWeight
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn => (hn hc).elim

theorem condFixingPartialWeight_of_not_consistent {μ : PMF (ι → ZMod 2)} {x : ι → ZMod 2}
    {p : PartialView ι} {ρ : PartialFixing ι} (hnc : ¬FixingConsistent ρ p) :
    condFixingPartialWeight μ x p ρ = 0 := by
  unfold condFixingPartialWeight
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun hp => (hnc hp).elim

theorem condFixingPartialWeight_nonneg (μ : PMF (ι → ZMod 2)) (x : ι → ZMod 2)
    (p : PartialView ι) (ρ : PartialFixing ι) :
    0 ≤ condFixingPartialWeight μ x p ρ := by
  by_cases hc : FixingConsistent ρ p
  · rw [condFixingPartialWeight_of_consistent hc]
    exact Finset.prod_nonneg fun _ _ => condFixingCoordWeight_nonneg _ _ _ _
  · rw [condFixingPartialWeight_of_not_consistent hc]

theorem condFixingPartialWeight_root (μ : PMF (ι → ZMod 2)) (x : ι → ZMod 2)
    (ρ : PartialFixing ι) :
    condFixingPartialWeight μ x (fun _ => TriState.unknown) ρ =
      (condPartialFixing μ x ρ).toReal := by
  have hc : FixingConsistent ρ (fun _ => TriState.unknown) := fun _ =>
    ⟨fun h => TriState.noConfusion h, fun h => TriState.noConfusion h⟩
  have hu : viewUnknown (fun _ : ι => TriState.unknown) = Finset.univ := by
    ext j; simp [mem_viewUnknown]
  simp only [condFixingPartialWeight_of_consistent hc, hu, condFixingCoordWeight,
    condPartialFixing_apply_toReal]

theorem sum_condFixingPartialWeight_eq_one [DecidableEq ι] (μ : PMF (ι → ZMod 2))
    (x : ι → ZMod 2) (p : PartialView ι) :
    ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ = 1 := by
  classical
  let w : ι → FixingVal → ℝ := fun j v =>
    match p j with
    | .zero => if v = .zero then 1 else 0
    | .star => if v = .star then 1 else 0
    | .unknown => condFixingCoordWeight μ x j v
  have hterm : ∀ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ = ∏ j : ι, w j (ρ j) := by
    intro ρ
    by_cases hc : FixingConsistent ρ p
    · rw [condFixingPartialWeight_of_consistent hc]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ι => p j = .unknown)]
      have h1 : (∏ j ∈ Finset.univ.filter (fun j : ι => p j = .unknown), w j (ρ j)) =
          ∏ j ∈ viewUnknown p, condFixingCoordWeight μ x j (ρ j) :=
        Finset.prod_congr rfl fun j hj => by
          have hp := (Finset.mem_filter.mp hj).2; simp [w, hp]
      have h2 : (∏ j ∈ Finset.univ.filter (fun j : ι => ¬p j = .unknown), w j (ρ j)) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        have hnu := (Finset.mem_filter.mp hj).2
        cases hp : p j
        · simp [w, hp, (hc j).1 hp]
        · simp [w, hp, (hc j).2 hp]
        · exact (hnu hp).elim
      rw [h1, h2, mul_one]
    · rw [condFixingPartialWeight_of_not_consistent hc]
      have hex : ∃ j₀ : ι, (p j₀ = .zero ∧ ρ j₀ ≠ .zero) ∨ (p j₀ = .star ∧ ρ j₀ ≠ .star) := by
        by_contra! hall
        exact hc hall
      obtain ⟨j₀, ⟨hp, hne⟩ | ⟨hp, hne⟩⟩ := hex
      · symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hp, hne])
      · symm; exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hp, hne])
  simp_rw [hterm]
  rw [← Fintype.prod_sum w]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [show (Finset.univ : Finset FixingVal) = {FixingVal.zero, FixingVal.star} by rfl,
    Finset.sum_pair (by decide : FixingVal.zero ≠ FixingVal.star)]
  cases hp : p j
  · simp [w, hp]
  · simp [w, hp]
  · simp only [w, hp]; exact condFixingCoordWeight_sum μ x j

/-- Single-coordinate splitting of `W(p, ρ)` on an unknown coordinate `j` (`p j = .unknown`). -/
private theorem condFixingPartialWeight_split [DecidableEq ι] (μ : PMF (ι → ZMod 2))
    (x : ι → ZMod 2) (p : PartialView ι) {j : ι} (hj : p j = .unknown) (ρ : PartialFixing ι) :
    condFixingPartialWeight μ x p ρ =
      condFixingCoordWeight μ x j .star *
        condFixingPartialWeight μ x (Function.update p j TriState.star) ρ +
      condFixingCoordWeight μ x j .zero *
        condFixingPartialWeight μ x (Function.update p j TriState.zero) ρ := by
  classical
  have hjU : j ∈ viewUnknown p := mem_viewUnknown.mpr hj
  have hU_upd : ∀ v : TriState, v ≠ .unknown →
      viewUnknown (Function.update p j v) = (viewUnknown p).erase j := fun v hv => by
    ext k
    simp only [mem_viewUnknown, Finset.mem_erase]
    by_cases hkj : k = j
    · subst hkj; simp [hv]
    · simp [hkj]
  by_cases hc : FixingConsistent ρ p
  · cases hρj : ρ j
    · have hc0 : FixingConsistent ρ (Function.update p j TriState.zero) := fun k => by
        by_cases hkj : k = j
        · subst hkj; simp [hρj]
        · simpa [Function.update_of_ne hkj] using hc k
      have hns : ¬FixingConsistent ρ (Function.update p j TriState.star) := fun hs => by
        have := (hs j).2 (by simp)
        rw [hρj] at this; exact FixingVal.noConfusion this
      simp only [condFixingPartialWeight_of_consistent hc,
        condFixingPartialWeight_of_consistent hc0,
        condFixingPartialWeight_of_not_consistent hns, mul_zero, zero_add,
        hU_upd TriState.zero (by decide)]
      rw [← Finset.mul_prod_erase (viewUnknown p) _ hjU, hρj]
    · have hcs : FixingConsistent ρ (Function.update p j TriState.star) := fun k => by
        by_cases hkj : k = j
        · subst hkj; simp [hρj]
        · simpa [Function.update_of_ne hkj] using hc k
      have hn0 : ¬FixingConsistent ρ (Function.update p j TriState.zero) := fun h0 => by
        have := (h0 j).1 (by simp)
        rw [hρj] at this; exact FixingVal.noConfusion this
      simp only [condFixingPartialWeight_of_consistent hc,
        condFixingPartialWeight_of_consistent hcs,
        condFixingPartialWeight_of_not_consistent hn0, mul_zero, add_zero,
        hU_upd TriState.star (by decide)]
      rw [← Finset.mul_prod_erase (viewUnknown p) _ hjU, hρj]
  · have hns : ¬FixingConsistent ρ (Function.update p j TriState.star) := fun hs =>
      hc fun k => by
        by_cases hkj : k = j
        · subst hkj; simp [hj]
        · simpa [Function.update_of_ne hkj] using hs k
    have hn0 : ¬FixingConsistent ρ (Function.update p j TriState.zero) := fun h0 =>
      hc fun k => by
        by_cases hkj : k = j
        · subst hkj; simp [hj]
        · simpa [Function.update_of_ne hkj] using h0 k
    simp [condFixingPartialWeight_of_not_consistent hc,
      condFixingPartialWeight_of_not_consistent hns,
      condFixingPartialWeight_of_not_consistent hn0]

/-- Tower-property factorization of `W(p, ρ)` when conditioning on a refined view `p'` extending
`p` (`∀ j, p j ≠ .unknown → p' j = p j`). -/
theorem condFixingPartialWeight_tower [DecidableEq ι] (μ : PMF (ι → ZMod 2)) (x : ι → ZMod 2)
    {p p' : PartialView ι} [DecidablePred (FixingConsistent · p')]
    (hext : ∀ j : ι, p j ≠ .unknown → p' j = p j)
    (Ψ : PartialFixing ι → ℝ) :
    (∑ ρ : PartialFixing ι,
        condFixingPartialWeight μ x p ρ *
          if FixingConsistent ρ p' then ∑ ρ', condFixingPartialWeight μ x p' ρ' * Ψ ρ' else 0) =
      ∑ ρ : PartialFixing ι,
        condFixingPartialWeight μ x p ρ * if FixingConsistent ρ p' then Ψ ρ else 0 := by
  classical
  have hsubU : viewUnknown p' ⊆ viewUnknown p := fun j hj => by
    have hp' := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hnu
    rw [hext j hnu] at hp'
    exact hnu hp'
  have hc_imp : ∀ ρ, FixingConsistent ρ p' → FixingConsistent ρ p := fun ρ hc j =>
    ⟨fun h0 => (hc j).1 (by rw [hext j (by simp [h0]), h0]),
     fun hs => (hc j).2 (by rw [hext j (by simp [hs]), hs])⟩
  let C : ℝ := ∏ j ∈ viewUnknown p \ viewUnknown p',
    condFixingCoordWeight μ x j (if p' j = .star then .star else .zero)
  have hfac : ∀ ρ : PartialFixing ι,
      (if FixingConsistent ρ p' then condFixingPartialWeight μ x p ρ else 0) =
        C * condFixingPartialWeight μ x p' ρ := fun ρ => by
    by_cases hc' : FixingConsistent ρ p'
    · have hc : FixingConsistent ρ p := hc_imp ρ hc'
      simp only [hc', ↓reduceIte, condFixingPartialWeight_of_consistent hc,
        condFixingPartialWeight_of_consistent hc']
      rw [← Finset.prod_sdiff hsubU]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      have hnu' : p' j ≠ .unknown := fun hu =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      cases hp' : p' j
      · simp [(hc' j).1 hp']
      · simp [(hc' j).2 hp']
      · exact (hnu' hp').elim
    · simp [condFixingPartialWeight_of_not_consistent hc', hc']
  have hC_eq : (∑ ρ : PartialFixing ι,
      if FixingConsistent ρ p' then condFixingPartialWeight μ x p ρ else 0) = C := by
    simp_rw [hfac]
    rw [← Finset.mul_sum, sum_condFixingPartialWeight_eq_one, mul_one]
  calc
    (∑ ρ : PartialFixing ι,
        condFixingPartialWeight μ x p ρ *
          if FixingConsistent ρ p' then ∑ ρ', condFixingPartialWeight μ x p' ρ' * Ψ ρ' else 0)
      = (∑ ρ : PartialFixing ι,
          if FixingConsistent ρ p' then condFixingPartialWeight μ x p ρ else 0) *
          (∑ ρ', condFixingPartialWeight μ x p' ρ' * Ψ ρ') := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
    _ = ∑ ρ' : PartialFixing ι, (C * condFixingPartialWeight μ x p' ρ') * Ψ ρ' := by
        rw [hC_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ' _ => by ring
    _ = ∑ ρ : PartialFixing ι,
          condFixingPartialWeight μ x p ρ * if FixingConsistent ρ p' then Ψ ρ else 0 := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [← hfac ρ]; split_ifs <;> ring

/-- First entry in `J` whose coordinate is set to `★` by `ρ`, or `none`. -/
@[expose] def firstStarEntry (ρ : PartialFixing ι) : List (BuildEntry ι β) → Option (BuildEntry ι β)
  | [] => none
  | e :: es => if ρ e.coord = .star then some e else firstStarEntry ρ es

/-- Position of the first entry in `J` where `x e.coord = 1`, or `none`. -/
@[expose] def firstOneNat (x : ι → ZMod 2) : List (BuildEntry ι β) → Option ℕ
  | [] => none
  | e :: es => if x e.coord = 1 then some 0 else (firstOneNat x es).map (· + 1)

omit [Fintype ι] in
theorem firstOne_map_val_eq_firstOneNat (x : ι → ZMod 2) (J : List (BuildEntry ι β)) :
    (firstOne J.length (fun r : Fin J.length => x (J[r.val]'r.isLt).coord)).map Fin.val =
      firstOneNat x J := by
  induction J with
  | nil =>
    have hnone :
        firstOne 0 (fun r : Fin 0 => x (([] : List (BuildEntry ι β))[r.val]'r.isLt).coord) =
        none := firstOne_eq_none_iff.mpr fun r => Fin.elim0 r
    simp [hnone, firstOneNat]
  | cons e es ih =>
    by_cases hx1 : x e.coord = 1
    · have h0 : firstOne (e :: es).length
          (fun r : Fin (e :: es).length => x ((e :: es)[r.val]'r.isLt).coord) =
          some ⟨0, Nat.succ_pos _⟩ := by
        rw [firstOne_eq_some_iff]
        exact ⟨hx1, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      rw [h0]; simp [firstOneNat, hx1]
    · have hx0 : x e.coord = 0 := (zmod2_eq_zero_or_one _).resolve_right hx1
      simp only [firstOneNat, hx1, ↓reduceIte, ← ih]
      cases hsub : firstOne es.length (fun r : Fin es.length => x (es[r.val]'r.isLt).coord) with
      | none =>
        have hall := firstOne_eq_none_iff.mp hsub
        have hnone : firstOne (e :: es).length
            (fun r : Fin (e :: es).length => x ((e :: es)[r.val]'r.isLt).coord) = none := by
          rw [firstOne_eq_none_iff]
          intro r
          cases r using Fin.cases with
          | zero => exact hx0
          | succ r' => exact hall r'
        rw [hnone]; rfl
      | some idx =>
        obtain ⟨hidx1, hidx0⟩ := firstOne_eq_some_iff.mp hsub
        have hsome : firstOne (e :: es).length
            (fun r : Fin (e :: es).length => x ((e :: es)[r.val]'r.isLt).coord) =
            some idx.succ := by
          rw [firstOne_eq_some_iff]
          refine ⟨hidx1, fun j hj => ?_⟩
          cases j using Fin.cases with
          | zero => exact hx0
          | succ j' => exact hidx0 j' (Fin.succ_lt_succ_iff.mp hj)
        rw [hsome]; rfl

/-- Inner `for`-loop of `Algorithm 5` (`algorithm:convert_general_distribution`): flips coins with
probability `condStarProb μ e.coord` for entries strictly before `opt`, breaking immediately at
`opt` (or returning `leafVal` if `opt = none` and all coins come up `0`). -/
@[expose] noncomputable def forLoopGeneralAux (μ : PMF (ι → ZMod 2)) (leafVal : β)
    (cont : BuildEntry ι β → RandParityTree ι β) :
    List (BuildEntry ι β) → Option ℕ → RandParityTree ι β
  | [], _ => RandParityTree.pure (.leaf leafVal)
  | e :: _, some 0 => cont e
  | e :: es, some (k + 1) =>
      biasedMixRandTree (condStarProb μ e.coord) (condStarProb_nonneg μ e.coord)
        (condStarProb_le_one μ e.coord) (cont e) (forLoopGeneralAux μ leafVal cont es (some k))
  | e :: es, none =>
      biasedMixRandTree (condStarProb μ e.coord) (condStarProb_nonneg μ e.coord)
        (condStarProb_le_one μ e.coord) (cont e) (forLoopGeneralAux μ leafVal cont es none)

omit [Fintype ι] in
theorem depth_forLoopGeneralAux_le (μ : PMF (ι → ZMod 2)) (leafVal : β)
    (cont : BuildEntry ι β → RandParityTree ι β) (J : List (BuildEntry ι β)) (opt : Option ℕ)
    {d : ℕ} (hc : ∀ e ∈ J, (cont e).depth ≤ d) :
    (forLoopGeneralAux μ leafVal cont J opt).depth ≤ d := by
  induction J generalizing opt with
  | nil =>
    rw [forLoopGeneralAux, RandParityTree.depth_le_iff]
    intro T hT
    rw [RandParityTree.toPMF_pure, PMF.mem_support_pure_iff] at hT
    simp [hT]
  | cons e es ih =>
    have he : (cont e).depth ≤ d := hc e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, (cont e').depth ≤ d := fun e' h => hc e' (List.mem_cons_of_mem e h)
    cases opt with
    | none => exact depth_biasedMixRandTree_le _ _ _ he (ih none hes)
    | some k =>
      cases k with
      | zero => exact he
      | succ k' => exact depth_biasedMixRandTree_le _ _ _ he (ih (some k') hes)

/-- Exact coupling between `forLoopGeneralAux` (given the true `firstOneNat x J`) and `W(p, ρ)`. -/
theorem forLoopGeneralAux_expect_eq [DecidableEq ι] (μ : PMF (ι → ZMod 2)) (leafVal : β)
    (cont : BuildEntry ι β → RandParityTree ι β) (x : ι → ZMod 2) (G : ParityTree ι β → ℝ) :
    ∀ (J : List (BuildEntry ι β)) (p : PartialView ι),
      (J.map (·.coord)).Nodup → (∀ e ∈ J, p e.coord = .unknown) →
      (∑ T ∈ (forLoopGeneralAux μ leafVal cont J (firstOneNat x J)).supportFinset,
          ((forLoopGeneralAux μ leafVal cont J (firstOneNat x J)).toPMF T).toReal * G T) =
        ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
          match firstStarEntry ρ J with
          | some e => ∑ T ∈ (cont e).supportFinset, ((cont e).toPMF T).toReal * G T
          | none => G (.leaf leafVal) := by
  classical
  intro J
  induction J with
  | nil =>
    intro p _ _
    simp only [forLoopGeneralAux, firstStarEntry]
    have hs : (RandParityTree.pure (ParityTree.leaf leafVal : ParityTree ι β)).supportFinset =
        {ParityTree.leaf leafVal} := by ext T; simp [RandParityTree.toPMF_pure]
    rw [hs, Finset.sum_singleton, RandParityTree.toPMF_pure, PMF.pure_apply_self,
      ENNReal.toReal_one, one_mul, ← Finset.sum_mul, sum_condFixingPartialWeight_eq_one, one_mul]
  | cons e es ih =>
    intro p hnd hunk
    have he_unk : p e.coord = .unknown := hunk e (List.mem_cons_self ..)
    have hnd_es : (es.map (·.coord)).Nodup := (List.nodup_cons.mp hnd).2
    have he_not_es : e.coord ∉ es.map (·.coord) := (List.nodup_cons.mp hnd).1
    have hunk_zero : ∀ e' ∈ es, Function.update p e.coord TriState.zero e'.coord = .unknown := by
      intro e' he'
      have hne : e'.coord ≠ e.coord := fun h => he_not_es (h ▸ List.mem_map.mpr ⟨e', he', rfl⟩)
      rw [Function.update_of_ne hne]
      exact hunk e' (List.mem_cons_of_mem e he')
    -- Split RHS by `condFixingPartialWeight_split` at `e.coord`
    have hrhs :
        (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
            match firstStarEntry ρ (e :: es) with
            | some e' => ∑ T ∈ (cont e').supportFinset, ((cont e').toPMF T).toReal * G T
            | none => G (.leaf leafVal)) =
          condFixingCoordWeight μ x e.coord .star *
            (∑ T ∈ (cont e).supportFinset, ((cont e).toPMF T).toReal * G T) +
          condFixingCoordWeight μ x e.coord .zero *
            (∑ ρ : PartialFixing ι,
              condFixingPartialWeight μ x (Function.update p e.coord TriState.zero) ρ *
                match firstStarEntry ρ es with
                | some e' => ∑ T ∈ (cont e').supportFinset, ((cont e').toPMF T).toReal * G T
                | none => G (.leaf leafVal)) := by
      have hsplit := fun ρ => condFixingPartialWeight_split μ x p he_unk ρ
      simp_rw [hsplit, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      · congr 1
        calc
          (∑ ρ : PartialFixing ι,
              condFixingPartialWeight μ x (Function.update p e.coord TriState.star) ρ *
                match firstStarEntry ρ (e :: es) with
                | some e' => ∑ T ∈ (cont e').supportFinset, ((cont e').toPMF T).toReal * G T
                | none => G (.leaf leafVal))
            = ∑ ρ : PartialFixing ι,
                condFixingPartialWeight μ x (Function.update p e.coord TriState.star) ρ *
                  (∑ T ∈ (cont e).supportFinset, ((cont e).toPMF T).toReal * G T) := by
              refine Finset.sum_congr rfl fun ρ _ => ?_
              by_cases hc : FixingConsistent ρ (Function.update p e.coord TriState.star)
              · have hρs : ρ e.coord = .star := (hc e.coord).2 (by simp)
                simp [firstStarEntry, hρs]
              · simp [condFixingPartialWeight_of_not_consistent hc]
          _ = ∑ T ∈ (cont e).supportFinset, ((cont e).toPMF T).toReal * G T := by
              rw [← Finset.sum_mul, sum_condFixingPartialWeight_eq_one, one_mul]
      · congr 1
        refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases hc : FixingConsistent ρ (Function.update p e.coord TriState.zero)
        · have hρ0 : ρ e.coord = .zero := (hc e.coord).1 (by simp)
          simp [firstStarEntry, hρ0]
        · simp [condFixingPartialWeight_of_not_consistent hc]
    rw [hrhs, ← ih (Function.update p e.coord TriState.zero) hnd_es hunk_zero]
    by_cases hx1 : x e.coord = 1
    · simp only [firstOneNat, hx1, ↓reduceIte, forLoopGeneralAux, condFixingCoordWeight,
        show FixingVal.zero ≠ FixingVal.star by decide, one_mul, zero_mul, add_zero]
    · simp only [firstOneNat, hx1, ↓reduceIte, condFixingCoordWeight,
        show FixingVal.zero ≠ FixingVal.star by decide]
      cases hopt : firstOneNat x es with
      | none =>
        simp only [Option.map_none, forLoopGeneralAux]
        exact biasedMixRandTree_expect _ _ _ _ _ G
      | some k =>
        simp only [Option.map_some, forLoopGeneralAux]
        exact biasedMixRandTree_expect _ _ _ _ _ G

/-! ### `Algorithm 5` (`convertGeneralDistAux`), Ideal Step Counter `K`, and Main Lemmas -/

/-- Fuel-bounded idealized outer-loop iteration counter `K(T, x, ρ)` of `Algorithm 5` under
zero-error `FFO` calls coupled to `ρ ~ ℛ_μ^x`. -/
@[expose] noncomputable def idealGeneralStepsAux :
    ℕ → ParityTree ι β → Submodule (ZMod 2) (ι → ZMod 2) →
    AffineSubspace (ZMod 2) (ι → ZMod 2) → PartialView ι →
    (ι → ZMod 2) → PartialFixing ι → ℕ
  | 0, _, _, _, _, _, _ => 0
  | fuel + 1, T, M, A, p, x, ρ =>
    let _ := Classical.propDecidable
    let J := (buildList T M A p).1
    if J = [] then 0
    else match firstStarEntry ρ J with
      | none => 1
      | some e =>
        let b := dotProduct e.query x
        let tChild := if b = 0 then e.child₀ else e.child₁
        let M' := e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}
        let Ab := e.spaceBefore ⊓ ParityTree.parityHyperplane e.query (if b = 0 then 0 else 1)
        1 + idealGeneralStepsAux fuel tChild M' Ab e.viewAfterStar x ρ

theorem idealGeneralStepsAux_zero (T : ParityTree ι β) (M : Submodule (ZMod 2) (ι → ZMod 2))
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) (p : PartialView ι) (x : ι → ZMod 2)
    (ρ : PartialFixing ι) :
    idealGeneralStepsAux 0 T M A p x ρ = 0 :=
  rfl

theorem idealGeneralStepsAux_succ (fuel : ℕ) (T : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (x : ι → ZMod 2) (ρ : PartialFixing ι)
    [Decidable ((buildList T M A p).1 = [])] :
    idealGeneralStepsAux (fuel + 1) T M A p x ρ =
      if (buildList T M A p).1 = [] then 0
      else (firstStarEntry ρ (buildList T M A p).1).elim 1 fun e =>
        1 + idealGeneralStepsAux fuel
          (if dotProduct e.query x = 0 then e.child₀ else e.child₁)
          (e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query})
          (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query
            (if dotProduct e.query x = 0 then 0 else 1))
          e.viewAfterStar x ρ := by
  conv_lhs => unfold idealGeneralStepsAux
  by_cases hJ : (buildList T M A p).1 = []
  · exact ((@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn => (hn hJ).elim).trans
      (ite_eq_left_iff.mpr fun hn => (hn hJ).elim).symm
  · refine ((@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
        fun hp => (hJ hp).elim).trans
      (Eq.trans ?_ (ite_eq_right_iff.mpr fun hp => (hJ hp).elim).symm)
    cases firstStarEntry ρ (buildList T M A p).1 with
    | none => rfl
    | some e =>
      exact congrArg (fun d : Decidable (dotProduct e.query x = 0) =>
        let _ := d
        1 + idealGeneralStepsAux fuel (if dotProduct e.query x = 0 then e.child₀ else e.child₁)
          (e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query})
          (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query
            (if dotProduct e.query x = 0 then 0 else 1))
          e.viewAfterStar x ρ) (Subsingleton.elim _ _)

/-- Idealized outer-loop iteration counter `K(T, x, ρ)` from the root. -/
@[expose] noncomputable def idealGeneralSteps (T : ParityTree ι β) (x : ι → ZMod 2)
    (ρ : PartialFixing ι) : ℕ :=
  idealGeneralStepsAux (Fintype.card ι + 1) T ⊥ ⊤ (fun _ => TriState.unknown) x ρ

theorem idealGeneralSteps_eq (T : ParityTree ι β) (x : ι → ZMod 2) (ρ : PartialFixing ι) :
    idealGeneralSteps T x ρ =
      idealGeneralStepsAux (Fintype.card ι + 1) T ⊥ ⊤ (fun _ => TriState.unknown) x ρ :=
  rfl

omit [Fintype ι] in
theorem firstStarEntry_some_iff (ρ : PartialFixing ι) (J : List (BuildEntry ι β))
    (hnd : (J.map (·.coord)).Nodup) (e : BuildEntry ι β) :
    firstStarEntry ρ J = some e ↔
      ∃ (r : ℕ) (hr : r < J.length),
        J[r]'hr = e ∧ ρ e.coord = .star ∧
        ∀ s (hs : s < r), ρ (J[s]'(lt_trans hs hr)).coord = .zero := by
  induction J with
  | nil => simp [firstStarEntry]
  | cons a es ih =>
    have hes_nd : (es.map (·.coord)).Nodup := (List.nodup_cons.mp hnd).2
    simp only [firstStarEntry]
    by_cases hρa : ρ a.coord = .star
    · simp only [hρa, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨0, Nat.succ_pos _, rfl, hρa, fun s hs => by omega⟩
      · rintro ⟨r, hr, hget, _, hpre⟩
        cases r with
        | zero => simpa using hget
        | succ r' =>
          have h0 := hpre 0 (Nat.succ_pos _)
          simp only [List.getElem_cons_zero] at h0
          rw [hρa] at h0; exact FixingVal.noConfusion h0
    · have hρa0 : ρ a.coord = .zero := by cases h : ρ a.coord <;> simp_all
      simp only [hρa, ↓reduceIte, ih hes_nd]
      constructor
      · rintro ⟨r, hr, hget, hst, hpre⟩
        refine ⟨r + 1, Nat.succ_lt_succ hr, hget, hst, fun s hs => ?_⟩
        cases s with
        | zero => exact hρa0
        | succ s' => exact hpre s' (Nat.lt_of_succ_lt_succ hs)
      · rintro ⟨r, hr, hget, hst, hpre⟩
        cases r with
        | zero =>
          simp only [List.getElem_cons_zero] at hget
          rw [← hget] at hst; exact (hρa hst).elim
        | succ r' =>
          exact ⟨r', Nat.lt_of_succ_lt_succ hr, hget, hst,
            fun s hs => hpre (s + 1) (Nat.succ_lt_succ hs)⟩

omit [Fintype ι] in
theorem firstStarEntry_none_iff (ρ : PartialFixing ι) (J : List (BuildEntry ι β)) :
    firstStarEntry ρ J = none ↔ ∀ e ∈ J, ρ e.coord = .zero := by
  induction J with
  | nil => simp [firstStarEntry]
  | cons a es ih =>
    simp only [firstStarEntry, List.mem_cons, forall_eq_or_imp]
    cases h : ρ a.coord <;> simp [ih]

end GeneralCompressionAlg

end Papers.arxiv_2412_06552

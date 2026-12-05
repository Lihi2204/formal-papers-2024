module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A Pavan, "Improved
   Evolutionary Algorithms for Submodular Maximization with Cost Constraints", arXiv:2405.05942,
   https://arxiv.org/abs/2405.05942, DOI: https://doi.org/10.24963/ijcai.2024/783. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05942.Defs
public import Papers.arxiv_2405_05942.Probability
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Candidate Solution Pools, Pool Updates, and Density-Invariant Steps

This module defines the shared candidate-pool machinery used by both `evo-SMC` (Algorithm 1,
`alg:po`) and `st-evo-SMC` (Algorithm 2, `alg:bpo`) in `arXiv:2405.05942`:

## Main definitions

* `Papers.arxiv_2405_05942.EvoPool`: the cardinality-indexed pools `F`, `G`, `G'`.
* `Papers.arxiv_2405_05942.bestAugment`: maximal marginal-gain feasible single-element
  augmentation (`main.tex:784-785, 1045-1046`).
* `Papers.arxiv_2405_05942.evoUpdate`: pool update under either literal pseudocode order
  (`augAfterUpdate = false`) or intended order (`augAfterUpdate = true`).
* `Papers.arxiv_2405_05942.EvoStepRand`, `Papers.arxiv_2405_05942.evoStepPMF`,
  `Papers.arxiv_2405_05942.evoRandEquiv`: per-iteration random selection and mutation law.

## Main results

* `Papers.arxiv_2405_05942.evoUpdate_valid`, `Papers.arxiv_2405_05942.bestVal_le_evoUpdate`,
  `Papers.arxiv_2405_05942.evoUpdate_ge_candidate`,
  `Papers.arxiv_2405_05942.evoUpdate_fixed_augInvariant`: pool invariants.
* `Papers.arxiv_2405_05942.density_step_same_slot`,
  `Papers.arxiv_2405_05942.density_step_advance`: reusable algebraic core of Lemma 3
  (`lem:Xt`), Theorem 1 (`th:po`), Lemma 5 (`lem:Xt-bpo`), and Theorem 2 (`th:bpo`).
-/

public section

namespace Papers.arxiv_2405_05942

open Cslib.Algorithms.Lean.Submodular

/-! ## Candidate Solution Pools (`F`, `G`, `G'`) -/

/-- The three cardinality-indexed candidate solution pools `F`, `G`, `G'` maintained by `evo-SMC`
(Algorithm 1, `alg:po`, `main.tex:763-793`) and `st-evo-SMC` (Algorithm 2, `alg:bpo`). -/
@[ext]
structure EvoPool (V : Type*) [Fintype V] where
  /-- Sets maximizing objective value `f` for each cardinality `0 ≤ j ≤ |V|`. -/
  F : Fin (Fintype.card V + 1) → Finset V
  /-- Sets maximizing surrogate density `g` for each cardinality `0 ≤ j ≤ |V|`. -/
  G : Fin (Fintype.card V + 1) → Finset V
  /-- Single-element augmentations associated with each cardinality `0 ≤ j ≤ |V|`. -/
  G' : Fin (Fintype.card V + 1) → Finset V

namespace EvoPool

variable {V : Type*} [Fintype V]

/-- Initial pool with every slot set to `∅` (Algorithm 1 line 1, `main.tex:774`). -/
def empty : EvoPool V where
  F := fun _ ↦ ∅
  G := fun _ ↦ ∅
  G' := fun _ ↦ ∅

/-- Select a candidate set from `{F_0, ..., F_{n-1}, G_0, ..., G_{n-1}}` indexed by
`Bool × Fin n` (`false` selects from `F`, `true` selects from `G`; Algorithm 1 line 3). -/
def select (pool : EvoPool V) (sel : Bool × Fin (Fintype.card V)) : Finset V :=
  if sel.1 then pool.G sel.2.castSucc else pool.F sel.2.castSucc

/-- The finite family `{F_0, ..., F_n, G_0, ..., G_n, G'_0, ..., G'_n}` of all candidate sets
considered in Algorithm 1's output (`main.tex:773`). -/
def allSets [DecidableEq V] (pool : EvoPool V) : Finset (Finset V) :=
  Finset.univ.image pool.F ∪ Finset.univ.image pool.G ∪ Finset.univ.image pool.G'

/-- The restricted candidate family `{F_0, ..., F_{n-1}, G_0, ..., G_{n-1}, G'_0, ..., G'_{n-1}}`
appearing in Algorithm 2's literal output line (`main.tex:1026`). -/
def prefixSets [DecidableEq V] (pool : EvoPool V) : Finset (Finset V) :=
  Finset.univ.image (fun j : Fin (Fintype.card V) ↦ pool.F j.castSucc) ∪
    Finset.univ.image (fun j : Fin (Fintype.card V) ↦ pool.G j.castSucc) ∪
    Finset.univ.image (fun j : Fin (Fintype.card V) ↦ pool.G' j.castSucc)

/-- `allSets` is always nonempty since `0 : Fin (|V| + 1)`. -/
theorem allSets_nonempty [DecidableEq V] (pool : EvoPool V) : pool.allSets.Nonempty :=
  ⟨pool.F 0, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
    (Finset.mem_univ 0)))⟩

/-- `prefixSets` is nonempty whenever `0 < |V|`. -/
theorem prefixSets_nonempty [DecidableEq V] (hn : 0 < Fintype.card V) (pool : EvoPool V) :
    pool.prefixSets.Nonempty := by
  refine ⟨pool.F ⟨0, Nat.lt_succ_of_lt hn⟩, Finset.mem_union_left _ (Finset.mem_union_left _ ?_)⟩
  exact Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩

/-- Output `argmax_{X ∈ allSets} f(X)` of Algorithm 1 (`main.tex:773`). -/
noncomputable def output [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V) : Finset V :=
  (pool.allSets.exists_max_image inst.f pool.allSets_nonempty).choose

/-- Literal output `argmax_{X ∈ prefixSets} f(X)` of Algorithm 2 (`main.tex:1026`). -/
noncomputable def outputPrefix [DecidableEq V] (hn : 0 < Fintype.card V)
    (inst : SMCInstance V) (pool : EvoPool V) : Finset V :=
  (pool.prefixSets.exists_max_image inst.f (pool.prefixSets_nonempty hn)).choose

/-- Maximum objective value `max_{X ∈ allSets} f(X)` currently held by the pool. -/
noncomputable def bestVal [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V) : ℝ :=
  inst.f (pool.output inst)

/-- `pool.bestVal inst` equals `inst.f (pool.output inst)`. -/
theorem bestVal_eq_f_output [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V) :
    pool.bestVal inst = inst.f (pool.output inst) := by
  rfl

/-- `pool.output inst` belongs to `pool.allSets`. -/
theorem output_mem_allSets [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V) :
    pool.output inst ∈ pool.allSets :=
  (pool.allSets.exists_max_image inst.f pool.allSets_nonempty).choose_spec.1

/-- Every set in `pool.allSets` has objective value at most `pool.bestVal inst`. -/
theorem f_le_bestVal_of_mem [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V)
    {X : Finset V} (hX : X ∈ pool.allSets) :
    inst.f X ≤ pool.bestVal inst :=
  (pool.allSets.exists_max_image inst.f pool.allSets_nonempty).choose_spec.2 X hX

/-- Every `F_j` has objective value at most `pool.bestVal inst`. -/
theorem f_F_le_bestVal [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V)
    (j : Fin (Fintype.card V + 1)) :
    inst.f (pool.F j) ≤ pool.bestVal inst :=
  pool.f_le_bestVal_of_mem inst (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))))

/-- Every `G_j` has objective value at most `pool.bestVal inst`. -/
theorem f_G_le_bestVal [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V)
    (j : Fin (Fintype.card V + 1)) :
    inst.f (pool.G j) ≤ pool.bestVal inst :=
  pool.f_le_bestVal_of_mem inst (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))))

/-- Every `G'_j` has objective value at most `pool.bestVal inst`. -/
theorem f_G'_le_bestVal [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V)
    (j : Fin (Fintype.card V + 1)) :
    inst.f (pool.G' j) ≤ pool.bestVal inst :=
  pool.f_le_bestVal_of_mem inst (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- `pool.outputPrefix hn inst` belongs to `pool.prefixSets`. -/
theorem outputPrefix_mem_prefixSets [DecidableEq V] (hn : 0 < Fintype.card V)
    (inst : SMCInstance V) (pool : EvoPool V) :
    pool.outputPrefix hn inst ∈ pool.prefixSets :=
  (pool.prefixSets.exists_max_image inst.f (pool.prefixSets_nonempty hn)).choose_spec.1

/-- Every set in `pool.prefixSets` has objective value at most `f (pool.outputPrefix hn inst)`. -/
theorem f_le_outputPrefix_of_mem [DecidableEq V] (hn : 0 < Fintype.card V)
    (inst : SMCInstance V) (pool : EvoPool V) {X : Finset V} (hX : X ∈ pool.prefixSets) :
    inst.f X ≤ inst.f (pool.outputPrefix hn inst) :=
  (pool.prefixSets.exists_max_image inst.f (pool.prefixSets_nonempty hn)).choose_spec.2 X hX

/-- Feasibility predicate for an entire candidate pool. -/
def AllFeasible [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V) : Prop :=
  ∀ j : Fin (Fintype.card V + 1),
    inst.IsFeasible (pool.F j) ∧ inst.IsFeasible (pool.G j) ∧ inst.IsFeasible (pool.G' j)

/-- Structural invariants maintained by every pool generated by `evoUpdate`. -/
def Valid [DecidableEq V] (inst : SMCInstance V) (pool : EvoPool V) : Prop :=
  pool.AllFeasible inst ∧
    (∀ j : Fin (Fintype.card V + 1), inst.f (pool.G j) ≤ inst.f (pool.F j)) ∧
    (∀ j : Fin (Fintype.card V + 1), pool.G j = ∅ ∨ (pool.G j).card = j.1) ∧
    pool.G 0 = ∅

/-- `EvoPool.empty` satisfies `Valid`. -/
theorem valid_empty [DecidableEq V] (inst : SMCInstance V) :
    (EvoPool.empty : EvoPool V).Valid inst :=
  ⟨fun _ ↦ ⟨inst.isFeasible_empty, inst.isFeasible_empty, inst.isFeasible_empty⟩,
    fun _ ↦ le_rfl, fun _ ↦ Or.inl rfl, rfl⟩

/-- Semantic projection: `pool.Valid` implies `pool.AllFeasible`. -/
theorem Valid.allFeasible [DecidableEq V] {inst : SMCInstance V} {pool : EvoPool V}
    (h : pool.Valid inst) : pool.AllFeasible inst :=
  h.1

/-- Semantic projection: `pool.Valid` implies each `G_j` is feasible. -/
theorem Valid.isFeasible_G [DecidableEq V] {inst : SMCInstance V} {pool : EvoPool V}
    (h : pool.Valid inst) (j : Fin (Fintype.card V + 1)) :
    inst.IsFeasible (pool.G j) :=
  (h.1 j).2.1

/-- Semantic projection: `pool.Valid` implies `f(G_j) ≤ f(F_j)`. -/
theorem Valid.f_G_le_f_F [DecidableEq V] {inst : SMCInstance V} {pool : EvoPool V}
    (h : pool.Valid inst) (j : Fin (Fintype.card V + 1)) :
    inst.f (pool.G j) ≤ inst.f (pool.F j) :=
  h.2.1 j

/-- Semantic projection: `pool.Valid` implies `G_j = ∅ ∨ |G_j| = j`. -/
theorem Valid.card_G_eq_or_empty [DecidableEq V] {inst : SMCInstance V} {pool : EvoPool V}
    (h : pool.Valid inst) (j : Fin (Fintype.card V + 1)) :
    pool.G j = ∅ ∨ (pool.G j).card = j.1 :=
  h.2.2.1 j

/-- Semantic projection: `pool.Valid` implies `G_0 = ∅`. -/
theorem Valid.G_zero_eq_empty [DecidableEq V] {inst : SMCInstance V} {pool : EvoPool V}
    (h : pool.Valid inst) : pool.G 0 = ∅ :=
  h.2.2.2

/-- If `pool.AllFeasible inst`, then `pool.output inst` is feasible. -/
theorem isFeasible_output [DecidableEq V] {inst : SMCInstance V} {pool : EvoPool V}
    (h : pool.AllFeasible inst) :
    inst.IsFeasible (pool.output inst) := by
  have hmem := pool.output_mem_allSets inst
  unfold allSets at hmem
  rcases Finset.mem_union.mp hmem with hFG | hG'
  · rcases Finset.mem_union.mp hFG with hF | hG
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hF
      rw [← hj]
      exact (h j).1
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hG
      rw [← hj]
      exact (h j).2.1
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hG'
    rw [← hj]
    exact (h j).2.2

/-- `pool.empty` has `F`, `G`, `G'` all equal to `∅`. -/
@[simp]
theorem empty_F (j : Fin (Fintype.card V + 1)) : (EvoPool.empty : EvoPool V).F j = ∅ := by rfl

/-- `pool.empty` has `G_j = ∅`. -/
@[simp]
theorem empty_G (j : Fin (Fintype.card V + 1)) : (EvoPool.empty : EvoPool V).G j = ∅ := by rfl

/-- `pool.empty` has `G'_j = ∅`. -/
@[simp]
theorem empty_G' (j : Fin (Fintype.card V + 1)) : (EvoPool.empty : EvoPool V).G' j = ∅ := by rfl

/-- `select` with `sel.1 = true` returns `pool.G sel.2.castSucc`. -/
@[simp]
theorem select_true (pool : EvoPool V) (j : Fin (Fintype.card V)) :
    pool.select (true, j) = pool.G j.castSucc := by rfl

/-- `select` with `sel.1 = false` returns `pool.F sel.2.castSucc`. -/
@[simp]
theorem select_false (pool : EvoPool V) (j : Fin (Fintype.card V)) :
    pool.select (false, j) = pool.F j.castSucc := by rfl

/-- Membership characterization of `EvoPool.allSets`. -/
theorem mem_allSets_iff [DecidableEq V] (pool : EvoPool V) (X : Finset V) :
    X ∈ pool.allSets ↔
      (∃ j : Fin (Fintype.card V + 1), pool.F j = X) ∨
        (∃ j : Fin (Fintype.card V + 1), pool.G j = X) ∨
        (∃ j : Fin (Fintype.card V + 1), pool.G' j = X) := by
  unfold allSets
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, or_assoc]

/-- Membership characterization of `EvoPool.prefixSets`. -/
theorem mem_prefixSets_iff [DecidableEq V] (pool : EvoPool V) (X : Finset V) :
    X ∈ pool.prefixSets ↔
      (∃ j : Fin (Fintype.card V), pool.F j.castSucc = X) ∨
        (∃ j : Fin (Fintype.card V), pool.G j.castSucc = X) ∨
        (∃ j : Fin (Fintype.card V), pool.G' j.castSucc = X) := by
  unfold prefixSets
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, or_assoc]

end EvoPool

/-! ## Maximal Marginal-Gain Augmentation and Pool Update -/

/-- Single-element maximal marginal-gain augmentation of `S` (Algorithm 1 lines 784–785):
`S ∪ {v}` where `v = argmax_{e ∈ V \ S, c(e) ≤ β - c(S)} f(e | S)`, or `S` if no feasible
element outside `S` exists. -/
noncomputable def bestAugment {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (S : Finset V) : Finset V := by
  classical
  let cands : Finset V := (Finset.univ \ S).filter fun e ↦ inst.c e ≤ inst.β - inst.cost S
  exact if h : cands.Nonempty then
    insert (cands.exists_max_image (marginalGain inst.f S) h).choose S
  else S

/-- `bestAugment inst S` preserves feasibility. -/
theorem isFeasible_bestAugment {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) {S : Finset V} (hS : inst.IsFeasible S) :
    inst.IsFeasible (bestAugment inst S) := by
  classical
  unfold bestAugment
  dsimp only
  split_ifs with h
  · set cands := (Finset.univ \ S).filter fun e ↦ inst.c e ≤ inst.β - inst.cost S
    set v := (cands.exists_max_image (marginalGain inst.f S) h).choose
    have hvmem : v ∈ cands := (cands.exists_max_image (marginalGain inst.f S) h).choose_spec.1
    have hvS : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvmem).1).2
    have hvc : inst.c v ≤ inst.β - inst.cost S := (Finset.mem_filter.mp hvmem).2
    rw [inst.isFeasible_iff, inst.cost_insert hvS]
    linarith
  · exact hS

/-- For any `e ∉ S` with `c(e) ≤ β - c(S)`, `f(S ∪ {e}) ≤ f(bestAugment inst S)`. -/
theorem f_insert_le_f_bestAugment {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) {S : Finset V} {e : V}
    (heS : e ∉ S) (hec : inst.c e ≤ inst.β - inst.cost S) :
    inst.f (insert e S) ≤ inst.f (bestAugment inst S) := by
  classical
  let cands : Finset V := (Finset.univ \ S).filter fun u ↦ inst.c u ≤ inst.β - inst.cost S
  have hemem : e ∈ cands :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, heS⟩, hec⟩
  have hne : cands.Nonempty := ⟨e, hemem⟩
  unfold bestAugment
  dsimp only
  rw [dite_eq_left hne]
  have hmax := (cands.exists_max_image (marginalGain inst.f S) hne).choose_spec.2 e hemem
  have hmg : ∀ u, marginalGain inst.f S u = inst.f (insert u S) - inst.f S := fun _ ↦ rfl
  rw [hmg, hmg] at hmax
  linarith

/-- `bestAugment inst S` increases cardinality by at most `1`. -/
theorem card_bestAugment_le {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (S : Finset V) :
    (bestAugment inst S).card ≤ S.card + 1 := by
  classical
  unfold bestAugment
  dsimp only
  split_ifs
  · exact Finset.card_insert_le _ _
  · omega

/-- If some feasible single-element extension `e ∉ S` exists, `bestAugment inst S` is `insert v S`
for a feasible `v ∉ S` maximizing `f(insert v S)`. -/
theorem bestAugment_exists_max {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) {S : Finset V}
    (hne : ((Finset.univ \ S).filter fun e ↦ inst.c e ≤ inst.β - inst.cost S).Nonempty) :
    ∃ v ∉ S, inst.c v ≤ inst.β - inst.cost S ∧ bestAugment inst S = insert v S ∧
      ∀ u ∉ S, inst.c u ≤ inst.β - inst.cost S → inst.f (insert u S) ≤ inst.f (insert v S) := by
  classical
  let cands := (Finset.univ \ S).filter fun e ↦ inst.c e ≤ inst.β - inst.cost S
  set v := (cands.exists_max_image (marginalGain inst.f S) hne).choose
  have hspec := (cands.exists_max_image (marginalGain inst.f S) hne).choose_spec
  have hvS : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hspec.1).1).2
  have hvc : inst.c v ≤ inst.β - inst.cost S := (Finset.mem_filter.mp hspec.1).2
  refine ⟨v, hvS, hvc, ?_, fun u huS huc ↦ ?_⟩
  · unfold bestAugment; dsimp only; rw [dite_eq_left hne]
  · have hmax :=
      hspec.2 u (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩, huc⟩)
    have hmg : ∀ w, marginalGain inst.f S w = inst.f (insert w S) - inst.f S := fun _ ↦ rfl
    rw [hmg, hmg] at hmax
    linarith

/-- One deterministic candidate-pool update given mutated candidate `S'` (Algorithm 1 lines
778–789 and Algorithm 2 lines 1039–1050).

* `augAfterUpdate = false`: literal pseudocode line order (`Q` augments the old `G_i`, updates
  `G'_i`, then sets `G_i ← S'`).
* `augAfterUpdate = true`: intended line order (`G_i ← S'` first, then `Q` augments `S'` and
  updates `G'_i`). -/
noncomputable def evoUpdate {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (pool : EvoPool V) (S' : Finset V) :
    EvoPool V := by
  classical
  exact if inst.IsFeasible S' then
    let i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    let newF := if inst.f (pool.F i) < inst.f S' then Function.update pool.F i S' else pool.F
    if inst.surrogate (pool.G i) < inst.surrogate S' then
      let base := if augAfterUpdate then S' else pool.G i
      let Q := bestAugment inst base
      let newG' := if inst.f (pool.G' i) < inst.f Q then Function.update pool.G' i Q else pool.G'
      let newG := Function.update pool.G i S'
      { F := newF, G := newG, G' := newG' }
    else
      { F := newF, G := pool.G, G' := pool.G' }
  else pool

/-- Helper: updated `F` slot under `evoUpdate` when `S'` is feasible. -/
private theorem evoUpdate_F_of_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (pool : EvoPool V) {S' : Finset V}
    (hS' : inst.IsFeasible S') :
    let i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    (evoUpdate inst augAfterUpdate pool S').F =
      if inst.f (pool.F i) < inst.f S' then Function.update pool.F i S' else pool.F := by
  classical
  dsimp only
  unfold evoUpdate
  rw [ite_eq_left hS']
  by_cases hg : inst.surrogate (pool.G ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩) <
      inst.surrogate S'
  · rw [ite_eq_left hg]
  · rw [ite_eq_right hg]

/-- Exact update formula for `evoUpdate` when `S'` is feasible and improves `surrogate (pool.G i)`.
-/
theorem evoUpdate_of_feasible_lt_surrogate {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (pool : EvoPool V) {S' : Finset V}
    (hS' : inst.IsFeasible S')
    (hg : inst.surrogate (pool.G ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩) <
      inst.surrogate S') :
    let i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    let Q := bestAugment inst (if augAfterUpdate then S' else pool.G i)
    evoUpdate inst augAfterUpdate pool S' =
      { F := if inst.f (pool.F i) < inst.f S' then Function.update pool.F i S' else pool.F
        G := Function.update pool.G i S'
        G' := if inst.f (pool.G' i) < inst.f Q then Function.update pool.G' i Q else pool.G' } := by
  classical
  dsimp only
  unfold evoUpdate
  rw [ite_eq_left hS', ite_eq_left hg]

/-- Exact update formula for `evoUpdate` when `S'` is feasible and does not improve
`surrogate (pool.G i)`. -/
theorem evoUpdate_of_feasible_not_lt_surrogate {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (pool : EvoPool V) {S' : Finset V}
    (hS' : inst.IsFeasible S')
    (hg : ¬ inst.surrogate (pool.G ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩) <
      inst.surrogate S') :
    let i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    evoUpdate inst augAfterUpdate pool S' =
      { F := if inst.f (pool.F i) < inst.f S' then Function.update pool.F i S' else pool.F
        G := pool.G
        G' := pool.G' } := by
  classical
  dsimp only
  unfold evoUpdate
  rw [ite_eq_left hS', ite_eq_right hg]

/-- `evoUpdate` preserves emptiness of slot `0` (`F 0 = G 0 = G' 0 = ∅`). -/
theorem evoUpdate_slot_zero_empty {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) {pool : EvoPool V} (S' : Finset V)
    (hF0 : pool.F 0 = ∅) (hG0 : pool.G 0 = ∅) (hG'0 : pool.G' 0 = ∅) :
    (evoUpdate inst augAfterUpdate pool S').F 0 = ∅ ∧
      (evoUpdate inst augAfterUpdate pool S').G 0 = ∅ ∧
      (evoUpdate inst augAfterUpdate pool S').G' 0 = ∅ := by
  classical
  unfold evoUpdate
  by_cases hS' : inst.IsFeasible S'
  · rw [ite_eq_left hS']
    set i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    by_cases hi0 : i = 0
    · have hS'0 : S' = ∅ := Finset.card_eq_zero.mp (congrArg Fin.val hi0)
      subst hS'0
      have hnotF : ¬ inst.f (pool.F i) < inst.f ∅ := by rw [hi0, hF0]; exact lt_irrefl _
      have hnotG : ¬ inst.surrogate (pool.G i) < inst.surrogate ∅ := by
        rw [hi0, hG0]; exact lt_irrefl _
      rw [ite_eq_right hnotG]
      simp only [hnotF, ↓reduceIte, hF0, hG0, hG'0, and_self]
    · by_cases hg : inst.surrogate (pool.G i) < inst.surrogate S'
      · rw [ite_eq_left hg]
        refine ⟨?_, ?_, ?_⟩
        · dsimp only
          split_ifs
          · rw [Function.update_of_ne (Ne.symm hi0), hF0]
          · exact hF0
        · dsimp only; rw [Function.update_of_ne (Ne.symm hi0), hG0]
        · dsimp only
          set Q := bestAugment inst (if augAfterUpdate then S' else pool.G i)
          by_cases hQ : inst.f (pool.G' i) < inst.f Q
          · rw [ite_eq_left hQ, Function.update_of_ne (Ne.symm hi0), hG'0]
          · rw [ite_eq_right hQ]; exact hG'0
      · rw [ite_eq_right hg]
        refine ⟨?_, hG0, hG'0⟩
        dsimp only
        split_ifs
        · rw [Function.update_of_ne (Ne.symm hi0), hF0]
        · exact hF0
  · rw [ite_eq_right hS']; exact ⟨hF0, hG0, hG'0⟩

/-- After one `evoUpdate` from `EvoPool.empty` with candidate `S'`, every set in `allSets` has
cardinality at most `|S'| + 1`. -/
theorem card_le_of_mem_evoUpdate_empty {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (S' : Finset V) {X : Finset V}
    (hX : X ∈ (evoUpdate inst augAfterUpdate EvoPool.empty S').allSets) :
    X.card ≤ S'.card + 1 := by
  classical
  unfold evoUpdate at hX
  by_cases hS' : inst.IsFeasible S'
  · rw [ite_eq_left hS'] at hX
    set i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    by_cases hg : inst.surrogate (EvoPool.empty.G i) < inst.surrogate S'
    · rw [ite_eq_left hg] at hX
      rcases (EvoPool.mem_allSets_iff _ X).mp hX with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [← hj]; dsimp only
        split_ifs
        · by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]
        · simp
      · rw [← hj]; dsimp only
        by_cases hji : j = i
        · subst hji; simp
        · simp [Function.update_of_ne hji]
      · rw [← hj]; dsimp only
        set base := if augAfterUpdate then S' else (EvoPool.empty : EvoPool V).G i
        set Q := bestAugment inst base
        by_cases hQ : inst.f ((EvoPool.empty : EvoPool V).G' i) < inst.f Q
        · rw [ite_eq_left hQ]
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self]
            have hbase : base.card ≤ S'.card := by
              cases augAfterUpdate
              · simp [base]
              · simp [base]
            exact (card_bestAugment_le inst base).trans (Nat.add_le_add_right hbase 1)
          · simp [Function.update_of_ne hji]
        · rw [ite_eq_right hQ]; simp
    · rw [ite_eq_right hg] at hX
      rcases (EvoPool.mem_allSets_iff _ X).mp hX with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [← hj]; dsimp only
        split_ifs
        · by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji]
        · simp
      · rw [← hj]; simp
      · rw [← hj]; simp
  · rw [ite_eq_right hS'] at hX
    rcases (EvoPool.mem_allSets_iff _ X).mp hX with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      (rw [← hj]; simp)

/-- `evoUpdate` preserves `EvoPool.Valid`. -/
theorem evoUpdate_valid {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) {pool : EvoPool V}
    (hvalid : pool.Valid inst) (S' : Finset V) :
    (evoUpdate inst augAfterUpdate pool S').Valid inst := by
  classical
  obtain ⟨hfeas, hFG, hcard, hG0⟩ := hvalid
  by_cases hS' : inst.IsFeasible S'
  · set i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    have hF_eq : (evoUpdate inst augAfterUpdate pool S').F =
        if inst.f (pool.F i) < inst.f S' then Function.update pool.F i S' else pool.F :=
      evoUpdate_F_of_feasible inst augAfterUpdate pool hS'
    have hF_feas : ∀ j, inst.IsFeasible ((evoUpdate inst augAfterUpdate pool S').F j) := by
      intro j
      rw [hF_eq]
      by_cases hlt : inst.f (pool.F i) < inst.f S'
      · rw [ite_eq_left hlt]
        by_cases hji : j = i
        · subst hji; simpa using hS'
        · simp [Function.update_of_ne hji, (hfeas j).1]
      · rw [ite_eq_right hlt]; exact (hfeas j).1
    have hF_ge_prev : ∀ j, inst.f (pool.F j) ≤
        inst.f ((evoUpdate inst augAfterUpdate pool S').F j) := by
      intro j
      rw [hF_eq]
      by_cases hlt : inst.f (pool.F i) < inst.f S'
      · rw [ite_eq_left hlt]
        by_cases hji : j = i
        · subst hji; simpa using hlt.le
        · simp [Function.update_of_ne hji]
      · rw [ite_eq_right hlt]
    have hF_ge_S' : inst.f S' ≤ inst.f ((evoUpdate inst augAfterUpdate pool S').F i) := by
      rw [hF_eq]
      by_cases hlt : inst.f (pool.F i) < inst.f S'
      · rw [ite_eq_left hlt, Function.update_self]
      · rw [ite_eq_right hlt]; exact not_lt.mp hlt
    by_cases hg : inst.surrogate (pool.G i) < inst.surrogate S'
    · have hG_eq : (evoUpdate inst augAfterUpdate pool S').G = Function.update pool.G i S' := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_left hg]
      set base := if augAfterUpdate then S' else pool.G i
      set Q := bestAugment inst base
      have hG'_eq : (evoUpdate inst augAfterUpdate pool S').G' =
          if inst.f (pool.G' i) < inst.f Q then Function.update pool.G' i Q else pool.G' := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_left hg]
      have hbaseFeas : inst.IsFeasible base := by
        cases augAfterUpdate
        · exact (hfeas i).2.1
        · exact hS'
      have hQFeas : inst.IsFeasible Q := isFeasible_bestAugment inst hbaseFeas
      have hi_ne0 : i ≠ 0 := by
        intro hi0
        have hcard0 : S'.card = 0 := congrArg Fin.val hi0
        have hS'e : S' = ∅ := Finset.card_eq_zero.mp hcard0
        rw [hS'e, inst.surrogate_empty] at hg
        linarith [inst.surrogate_nonneg (pool.G i)]
      refine ⟨fun j ↦ ⟨hF_feas j, ?_, ?_⟩, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · rw [hG_eq]
        by_cases hji : j = i
        · subst hji; simpa using hS'
        · simp [Function.update_of_ne hji, (hfeas j).2.1]
      · rw [hG'_eq]
        by_cases hlt : inst.f (pool.G' i) < inst.f Q
        · rw [ite_eq_left hlt]
          by_cases hji : j = i
          · subst hji; simpa using hQFeas
          · simp [Function.update_of_ne hji, (hfeas j).2.2]
        · rw [ite_eq_right hlt]; exact (hfeas j).2.2
      · rw [hG_eq]
        by_cases hji : j = i
        · subst hji; simpa using hF_ge_S'
        · rw [Function.update_of_ne hji]
          exact (hFG j).trans (hF_ge_prev j)
      · rw [hG_eq]
        by_cases hji : j = i
        · subst hji; right; simp [i]
        · rw [Function.update_of_ne hji]; exact hcard j
      · rw [hG_eq, Function.update_of_ne hi_ne0.symm]; exact hG0
    · have hG_eq : (evoUpdate inst augAfterUpdate pool S').G = pool.G := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_right hg]
      have hG'_eq : (evoUpdate inst augAfterUpdate pool S').G' = pool.G' := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_right hg]
      refine ⟨fun j ↦ ⟨hF_feas j, hG_eq ▸ (hfeas j).2.1, hG'_eq ▸ (hfeas j).2.2⟩,
        fun j ↦ hG_eq ▸ (hFG j).trans (hF_ge_prev j),
        fun j ↦ hG_eq ▸ hcard j, hG_eq ▸ hG0⟩
  · have hEq : evoUpdate inst augAfterUpdate pool S' = pool := by
      unfold evoUpdate; exact ite_eq_right hS'
    rw [hEq]
    exact ⟨hfeas, hFG, hcard, hG0⟩

/-- `F_j` objective value is monotonically non-decreasing under `evoUpdate`. -/
theorem f_F_le_evoUpdate {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (pool : EvoPool V) (S' : Finset V)
    (j : Fin (Fintype.card V + 1)) :
    inst.f (pool.F j) ≤ inst.f ((evoUpdate inst augAfterUpdate pool S').F j) := by
  classical
  by_cases hS' : inst.IsFeasible S'
  · rw [evoUpdate_F_of_feasible inst augAfterUpdate pool hS']
    set i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    by_cases hlt : inst.f (pool.F i) < inst.f S'
    · rw [ite_eq_left hlt]
      by_cases hji : j = i
      · subst hji; simpa using hlt.le
      · simp [Function.update_of_ne hji]
    · rw [ite_eq_right hlt]
  · unfold evoUpdate; rw [ite_eq_right hS']

/-- `G'_j` objective value is monotonically non-decreasing under `evoUpdate`. -/
theorem f_G'_le_evoUpdate {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (pool : EvoPool V) (S' : Finset V)
    (j : Fin (Fintype.card V + 1)) :
    inst.f (pool.G' j) ≤ inst.f ((evoUpdate inst augAfterUpdate pool S').G' j) := by
  classical
  by_cases hS' : inst.IsFeasible S'
  · set i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    by_cases hg : inst.surrogate (pool.G i) < inst.surrogate S'
    · set Q := bestAugment inst (if augAfterUpdate then S' else pool.G i)
      have hG'_eq : (evoUpdate inst augAfterUpdate pool S').G' =
          if inst.f (pool.G' i) < inst.f Q then Function.update pool.G' i Q else pool.G' := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_left hg]
      rw [hG'_eq]
      by_cases hlt : inst.f (pool.G' i) < inst.f Q
      · rw [ite_eq_left hlt]
        by_cases hji : j = i
        · subst hji; simpa using hlt.le
        · simp [Function.update_of_ne hji]
      · rw [ite_eq_right hlt]
    · unfold evoUpdate; rw [ite_eq_left hS', ite_eq_right hg]
  · unfold evoUpdate; rw [ite_eq_right hS']

/-- `g(G_j)` is monotonically non-decreasing under `evoUpdate` (`main.tex:896, 960`). -/
theorem surrogate_G_le_evoUpdate {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (pool : EvoPool V) (S' : Finset V)
    (j : Fin (Fintype.card V + 1)) :
    inst.surrogate (pool.G j) ≤ inst.surrogate ((evoUpdate inst augAfterUpdate pool S').G j) := by
  classical
  by_cases hS' : inst.IsFeasible S'
  · set i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    by_cases hg : inst.surrogate (pool.G i) < inst.surrogate S'
    · have hG_eq : (evoUpdate inst augAfterUpdate pool S').G = Function.update pool.G i S' := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_left hg]
      rw [hG_eq]
      by_cases hji : j = i
      · subst hji; simpa using hg.le
      · simp [Function.update_of_ne hji]
    · unfold evoUpdate; rw [ite_eq_left hS', ite_eq_right hg]
  · unfold evoUpdate; rw [ite_eq_right hS']

/-- For any feasible candidate `S'`, after `evoUpdate`, `F_{|S'|}` has objective value at least
`f(S')` and `G_{|S'|}` has surrogate value at least `g(S')`. -/
theorem evoUpdate_ge_candidate {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) (pool : EvoPool V) {S' : Finset V}
    (hS' : inst.IsFeasible S') :
    let i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    inst.f S' ≤ inst.f ((evoUpdate inst augAfterUpdate pool S').F i) ∧
      inst.surrogate S' ≤ inst.surrogate ((evoUpdate inst augAfterUpdate pool S').G i) := by
  classical
  dsimp only
  set i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
  refine ⟨?_, ?_⟩
  · rw [evoUpdate_F_of_feasible inst augAfterUpdate pool hS']
    by_cases hlt : inst.f (pool.F i) < inst.f S'
    · rw [ite_eq_left hlt, Function.update_self]
    · rw [ite_eq_right hlt]; exact not_lt.mp hlt
  · by_cases hg : inst.surrogate (pool.G i) < inst.surrogate S'
    · have hG_eq : (evoUpdate inst augAfterUpdate pool S').G = Function.update pool.G i S' := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_left hg]
      rw [hG_eq, Function.update_self]
    · have hG_eq : (evoUpdate inst augAfterUpdate pool S').G = pool.G := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_right hg]
      rw [hG_eq]; exact not_lt.mp hg

/-- `bestVal` is monotonically non-decreasing under `evoUpdate` on any valid pool. -/
theorem bestVal_le_evoUpdate {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (augAfterUpdate : Bool) {pool : EvoPool V}
    (hvalid : pool.Valid inst) (S' : Finset V) :
    pool.bestVal inst ≤ (evoUpdate inst augAfterUpdate pool S').bestVal inst := by
  have hmem := pool.output_mem_allSets inst
  unfold EvoPool.bestVal
  unfold EvoPool.allSets at hmem
  rcases Finset.mem_union.mp hmem with hFG | hG'
  · rcases Finset.mem_union.mp hFG with hF | hG
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hF
      rw [← hj]
      exact (f_F_le_evoUpdate inst augAfterUpdate pool S' j).trans
        ((evoUpdate inst augAfterUpdate pool S').f_F_le_bestVal inst j)
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hG
      rw [← hj]
      exact (hvalid.f_G_le_f_F j).trans ((f_F_le_evoUpdate inst augAfterUpdate pool S' j).trans
        ((evoUpdate inst augAfterUpdate pool S').f_F_le_bestVal inst j))
  · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hG'
    rw [← hj]
    exact (f_G'_le_evoUpdate inst augAfterUpdate pool S' j).trans
      ((evoUpdate inst augAfterUpdate pool S').f_G'_le_bestVal inst j)

/-- Augmentation invariant under the intended update order (`augAfterUpdate = true`):
for every nonempty `G_j`, `f(bestAugment inst (G_j)) ≤ f(G'_j)`. -/
def AugInvariant {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) (pool : EvoPool V) : Prop :=
  ∀ j : Fin (Fintype.card V + 1), (pool.G j).Nonempty →
    inst.f (bestAugment inst (pool.G j)) ≤ inst.f (pool.G' j)

/-- Applying `AugInvariant` at a nonempty slot `j`. -/
theorem AugInvariant.le_f_G' {V : Type*} [Fintype V] [DecidableEq V]
    {inst : SMCInstance V} {pool : EvoPool V} (h : AugInvariant inst pool)
    (j : Fin (Fintype.card V + 1)) (hj : (pool.G j).Nonempty) :
    inst.f (bestAugment inst (pool.G j)) ≤ inst.f (pool.G' j) :=
  h j hj

/-- `EvoPool.empty` vacuously satisfies `AugInvariant`. -/
theorem augInvariant_empty {V : Type*} [Fintype V] [DecidableEq V] (inst : SMCInstance V) :
    AugInvariant inst (EvoPool.empty : EvoPool V) := by
  intro _ hne
  exact absurd hne Finset.not_nonempty_empty

/-- `evoUpdate` with `augAfterUpdate = true` preserves `AugInvariant`. -/
theorem evoUpdate_fixed_augInvariant {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) {pool : EvoPool V} (hinv : AugInvariant inst pool) (S' : Finset V) :
    AugInvariant inst (evoUpdate inst true pool S') := by
  classical
  intro j hj
  by_cases hS' : inst.IsFeasible S'
  · set i : Fin (Fintype.card V + 1) := ⟨S'.card, Nat.lt_succ_of_le (Finset.card_le_univ S')⟩
    by_cases hg : inst.surrogate (pool.G i) < inst.surrogate S'
    · have hG_eq : (evoUpdate inst true pool S').G = Function.update pool.G i S' := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_left hg]
      set Q := bestAugment inst S'
      have hG'_eq : (evoUpdate inst true pool S').G' =
          if inst.f (pool.G' i) < inst.f Q then Function.update pool.G' i Q else pool.G' := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_left hg]; rfl
      rw [hG_eq] at hj ⊢
      rw [hG'_eq]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        by_cases hlt : inst.f (pool.G' i) < inst.f Q
        · rw [ite_eq_left hlt, Function.update_self]
        · rw [ite_eq_right hlt]; exact not_lt.mp hlt
      · rw [Function.update_of_ne hji] at hj ⊢
        have hprev := hinv j hj
        by_cases hlt : inst.f (pool.G' i) < inst.f Q
        · rw [ite_eq_left hlt, Function.update_of_ne hji]; exact hprev
        · rw [ite_eq_right hlt]; exact hprev
    · have hG_eq : (evoUpdate inst true pool S').G = pool.G := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_right hg]
      have hG'_eq : (evoUpdate inst true pool S').G' = pool.G' := by
        unfold evoUpdate; rw [ite_eq_left hS', ite_eq_right hg]
      rw [hG_eq] at hj ⊢
      rw [hG'_eq]
      exact hinv j hj
  · have hEq : evoUpdate inst true pool S' = pool := by
      unfold evoUpdate; exact ite_eq_right hS'
    rw [hEq] at hj ⊢
    exact hinv j hj

/-! ## Per-Iteration Sampling Distribution for `evo-SMC` -/

/-- Randomness consumed in one iteration of `evo-SMC`: a uniform slot index in `Bool × Fin |V|`
and an independent bit-flip mask `V → Bool`. -/
abbrev EvoStepRand (V : Type*) [Fintype V] := (Bool × Fin (Fintype.card V)) × (V → Bool)

/-- Per-iteration sampling distribution of Algorithm 1 (`alg:po`, lines 3–4, `main.tex:776-777`). -/
noncomputable def evoStepPMF (V : Type*) [Fintype V] (hn : 0 < Fintype.card V) :
    PMF (EvoStepRand V) :=
  let _ : Nonempty (Bool × Fin (Fintype.card V)) := ⟨(true, ⟨0, hn⟩)⟩
  (Cslib.Probability.PMF.uniformOfFintype (Bool × Fin (Fintype.card V))).bind fun sel ↦
    (flipMaskPMF V hn).map fun mask ↦ (sel, mask)

/-- Exact point mass of `evoStepPMF`. -/
theorem evoStepPMF_apply {V : Type*} [Fintype V] (hn : 0 < Fintype.card V)
    (r : EvoStepRand V) :
    evoStepPMF V hn r =
      (2 * Fintype.card V : ENNReal)⁻¹ * flipMaskPMF V hn r.2 := by
  let _ : Nonempty (Bool × Fin (Fintype.card V)) := ⟨(true, ⟨0, hn⟩)⟩
  unfold evoStepPMF
  rw [Cslib.Probability.PMF.bind_map_prodMk_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

/-- Real-valued point mass of selecting slot `(true, slot)` and flipping only `e : V`. -/
theorem evoStepPMF_singleFlip_toReal {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (slot : Fin (Fintype.card V)) (e : V) :
    (evoStepPMF V hn ((true, slot), singleFlip e)).toReal =
      (1 / (2 * (Fintype.card V : ℝ))) *
        ((1 / (Fintype.card V : ℝ)) *
          (1 - 1 / (Fintype.card V : ℝ)) ^ (Fintype.card V - 1)) := by
  rw [evoStepPMF_apply, ENNReal.toReal_mul, flipMaskPMF_singleFlip_toReal]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    one_div]

/-- Lower bound `1 / (2 e n²) ≤ Pr[r = ((true, slot), singleFlip e)]` (`main.tex:997`). -/
theorem evoStepPMF_singleFlip_toReal_ge {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (slot : Fin (Fintype.card V)) (e : V) :
    1 / (2 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2) ≤
      (evoStepPMF V hn ((true, slot), singleFlip e)).toReal := by
  rw [evoStepPMF_apply, ENNReal.toReal_mul]
  have h1 : (2 * Fintype.card V : ENNReal)⁻¹.toReal = 1 / (2 * (Fintype.card V : ℝ)) := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
      one_div]
  rw [h1]
  have hmask := flipMaskPMF_singleFlip_toReal_ge hn e
  calc
    1 / (2 * Real.exp 1 * (Fintype.card V : ℝ) ^ 2)
        = (1 / (2 * (Fintype.card V : ℝ))) * (1 / (Real.exp 1 * (Fintype.card V : ℝ))) := by
            ring
    _ ≤ (1 / (2 * (Fintype.card V : ℝ))) * (flipMaskPMF V hn (singleFlip e)).toReal :=
          mul_le_mul_of_nonneg_left hmask (by positivity)

/-- Equivalence on `EvoStepRand V` swapping slot `(true, slot)` with `(true, slot₀)` and
permuting the flip mask by `Equiv.swap e v₀`. -/
def evoRandEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (slot slot₀ : Fin (Fintype.card V)) (e v₀ : V) :
    EvoStepRand V ≃ EvoStepRand V :=
  Equiv.prodCongr (Equiv.swap (true, slot) (true, slot₀)) (maskPermEquiv (Equiv.swap e v₀))

/-- `evoRandEquiv` preserves `evoStepPMF` pointwise. -/
theorem evoStepPMF_evoRandEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 0 < Fintype.card V) (slot slot₀ : Fin (Fintype.card V)) (e v₀ : V)
    (r : EvoStepRand V) :
    evoStepPMF V hn (evoRandEquiv slot slot₀ e v₀ r) = evoStepPMF V hn r := by
  rw [evoStepPMF_apply, evoStepPMF_apply]
  congr 1
  exact flipMaskPMF_maskPermEquiv hn (Equiv.swap e v₀) r.2

/-- `evoRandEquiv slot slot₀ e v₀` maps `((true, slot), singleFlip e)` to
`((true, slot₀), singleFlip v₀)`. -/
theorem evoRandEquiv_apply_target {V : Type*} [Fintype V] [DecidableEq V]
    (slot slot₀ : Fin (Fintype.card V)) (e v₀ : V) :
    evoRandEquiv slot slot₀ e v₀ ((true, slot), singleFlip e) =
      ((true, slot₀), singleFlip v₀) := by
  apply Prod.ext
  · simp [evoRandEquiv]
  · funext x
    change maskPermEquiv (Equiv.swap e v₀) (singleFlip e) x = singleFlip v₀ x
    rw [maskPermEquiv_apply]
    exact congrFun (singleFlip_comp_swap e v₀) x

/-! ## Reusable Density-Invariant Step Lemmas -/

/-- Preservation of the density invariant at a fixed cardinality slot `idx` whenever
`g(G_idx)` does not decrease and no `1/2`-approximation has been admitted yet. -/
theorem density_step_same_slot {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) {O : Finset V} {o : V}
    (hfO_pos : 0 < inst.f O) (hden_pos : 0 < inst.cost O - inst.c o)
    {poolPrev poolNext : EvoPool V} (hvalidNext : poolNext.Valid inst)
    {idx : Fin (Fintype.card V + 1)}
    (hgMono : inst.surrogate (poolPrev.G idx) ≤ inst.surrogate (poolNext.G idx))
    (hcardPrev : (poolPrev.G idx).card = idx.1)
    (hboundPrev :
      inst.cost (poolPrev.G idx) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
        inst.f (poolPrev.G idx))
    (hnotWon : ¬ (1 / 2 : ℝ) * inst.f O ≤ poolNext.bestVal inst) :
    (poolNext.G idx).card = idx.1 ∧
      inst.cost (poolNext.G idx) < inst.cost O - inst.c o ∧
      inst.cost (poolNext.G idx) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
        inst.f (poolNext.G idx) := by
  rcases Nat.eq_zero_or_pos idx.1 with h0 | hpos
  · have hidx0 : idx = 0 := Fin.ext h0
    have hG0 : poolNext.G idx = ∅ := hidx0 ▸ hvalidNext.G_zero_eq_empty
    rw [hG0, Finset.card_empty, inst.cost_empty, zero_div, zero_mul, inst.empty_eq_zero]
    exact ⟨h0.symm, hden_pos, le_rfl⟩
  · have hPrev_ne : (poolPrev.G idx).Nonempty := Finset.card_pos.mp (hcardPrev.symm ▸ hpos)
    have hcPrev_pos : 0 < inst.cost (poolPrev.G idx) := inst.cost_pos_of_nonempty hPrev_ne
    have hPrev_surr_pos : 0 < inst.surrogate (poolPrev.G idx) := by
      rw [inst.surrogate_of_nonempty hPrev_ne]
      exact div_pos (lt_of_lt_of_le (by positivity) hboundPrev) hcPrev_pos
    have hNext_ne : (poolNext.G idx).Nonempty :=
      inst.nonempty_of_surrogate_pos (lt_of_lt_of_le hPrev_surr_pos hgMono)
    have hNext_card : (poolNext.G idx).card = idx.1 := by
      rcases hvalidNext.card_G_eq_or_empty idx with hemp | hcardEq
      · exact absurd hemp (Finset.nonempty_iff_ne_empty.mp hNext_ne)
      · exact hcardEq
    have hNext_bound :
        inst.cost (poolNext.G idx) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
          inst.f (poolNext.G idx) := by
      have hr : inst.f O / (2 * (inst.cost O - inst.c o)) * inst.cost (poolPrev.G idx) ≤
          inst.f (poolPrev.G idx) := by
        linarith [show inst.f O / (2 * (inst.cost O - inst.c o)) * inst.cost (poolPrev.G idx) =
          inst.cost (poolPrev.G idx) / (2 * (inst.cost O - inst.c o)) * inst.f O by ring]
      have hmul := inst.f_ge_mul_cost_of_surrogate_le hNext_ne hPrev_ne hr hgMono
      linarith [show inst.f O / (2 * (inst.cost O - inst.c o)) * inst.cost (poolNext.G idx) =
        inst.cost (poolNext.G idx) / (2 * (inst.cost O - inst.c o)) * inst.f O by ring]
    have hNext_cost : inst.cost (poolNext.G idx) < inst.cost O - inst.c o := by
      by_contra hge
      push Not at hge
      have hratio : (1 / 2 : ℝ) ≤
          inst.cost (poolNext.G idx) / (2 * (inst.cost O - inst.c o)) := by
        rw [div_le_div_iff₀ two_pos (by positivity)]
        linarith
      have hhalf : (1 / 2 : ℝ) * inst.f O ≤ inst.f (poolNext.G idx) :=
        (mul_le_mul_of_nonneg_right hratio hfO_pos.le).trans hNext_bound
      exact hnotWon (hhalf.trans (poolNext.f_G_le_bestVal inst idx))
    exact ⟨hNext_card, hNext_cost, hNext_bound⟩

/-- Advancement of the density invariant from cardinality `k` to `k + 1` when a density-maximizing
element `v ∈ O \ (X ∪ {o})` is inserted into `X` (`|X| = k`, `f(X ∪ {o}) < (1/2) f(O)`) and
`poolNext.G (k + 1)` has surrogate value at least `g(X ∪ {v})`. -/
theorem density_step_advance {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SMCInstance V) {O X : Finset V} {o v : V}
    (hO : inst.IsFeasible O) (ho : o ∈ O) (homax : ∀ e ∈ O, inst.c e ≤ inst.c o)
    (hfO_pos : 0 < inst.f O) (hden_pos : 0 < inst.cost O - inst.c o)
    (hvmem : v ∈ O \ insert o X)
    (hvmax : ∀ u ∈ O \ insert o X, inst.density X u ≤ inst.density X v)
    (hfoX : inst.f (insert o X) < (1 / 2 : ℝ) * inst.f O)
    (hboundX : inst.cost X / (2 * (inst.cost O - inst.c o)) * inst.f O ≤ inst.f X)
    {poolNext : EvoPool V} (hvalidNext : poolNext.Valid inst)
    {idxNext : Fin (Fintype.card V + 1)}
    (hgNext : inst.surrogate (insert v X) ≤ inst.surrogate (poolNext.G idxNext))
    (hnotWon : ¬ (1 / 2 : ℝ) * inst.f O ≤ poolNext.bestVal inst) :
    idxNext.1 < inst.maxFeasibleCard ∧
      (poolNext.G idxNext).card = idxNext.1 ∧
      inst.cost (poolNext.G idxNext) < inst.cost O - inst.c o ∧
      inst.cost (poolNext.G idxNext) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
        inst.f (poolNext.G idxNext) := by
  have hvNot : v ∉ insert o X := (Finset.mem_sdiff.mp hvmem).2
  have hvX : v ∉ X := fun h ↦ hvNot (Finset.mem_insert_of_mem h)
  have hgreedy := inst.greedy_marginalGain_ge ho hvmem hvmax
  have hfS'_ge :
      inst.cost (insert v X) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
        inst.f (insert v X) := by
    have hgain : inst.c v / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
        marginalGain inst.f X v := by
      have hsub : (1 / 2 : ℝ) * inst.f O ≤ inst.f O - inst.f (insert o X) := by linarith
      have h1 := mul_le_mul_of_nonneg_left hsub
        (div_nonneg (inst.cost_elem_nonneg v) hden_pos.le)
      calc
        inst.c v / (2 * (inst.cost O - inst.c o)) * inst.f O
            = inst.c v / (inst.cost O - inst.c o) * ((1 / 2 : ℝ) * inst.f O) := by
                have hne : inst.cost O - inst.c o ≠ 0 := hden_pos.ne'
                field_simp
        _ ≤ inst.c v / (inst.cost O - inst.c o) * (inst.f O - inst.f (insert o X)) := h1
        _ ≤ marginalGain inst.f X v := hgreedy
    rw [inst.cost_insert hvX]
    have hmg : marginalGain inst.f X v = inst.f (insert v X) - inst.f X := rfl
    rw [hmg] at hgain
    have hadd : (inst.c v + inst.cost X) / (2 * (inst.cost O - inst.c o)) * inst.f O =
        inst.c v / (2 * (inst.cost O - inst.c o)) * inst.f O +
        inst.cost X / (2 * (inst.cost O - inst.c o)) * inst.f O := by ring
    linarith
  have hS'_ne : (insert v X).Nonempty := Finset.insert_nonempty v X
  have hcS'_pos : 0 < inst.cost (insert v X) := inst.cost_pos_of_nonempty hS'_ne
  have hS'_surr_pos : 0 < inst.surrogate (insert v X) := by
    rw [inst.surrogate_of_nonempty hS'_ne]
    exact div_pos (lt_of_lt_of_le (by positivity) hfS'_ge) hcS'_pos
  have hGNext_ne : (poolNext.G idxNext).Nonempty :=
    inst.nonempty_of_surrogate_pos (lt_of_lt_of_le hS'_surr_pos hgNext)
  have hGNext_card : (poolNext.G idxNext).card = idxNext.1 := by
    rcases hvalidNext.card_G_eq_or_empty idxNext with hemp | hcardEq
    · exact absurd hemp (Finset.nonempty_iff_ne_empty.mp hGNext_ne)
    · exact hcardEq
  have hGNext_bound :
      inst.cost (poolNext.G idxNext) / (2 * (inst.cost O - inst.c o)) * inst.f O ≤
        inst.f (poolNext.G idxNext) := by
    have hr : inst.f O / (2 * (inst.cost O - inst.c o)) * inst.cost (insert v X) ≤
        inst.f (insert v X) := by
      linarith [show inst.f O / (2 * (inst.cost O - inst.c o)) * inst.cost (insert v X) =
        inst.cost (insert v X) / (2 * (inst.cost O - inst.c o)) * inst.f O by ring]
    have hmul := inst.f_ge_mul_cost_of_surrogate_le hGNext_ne hS'_ne hr hgNext
    linarith [show inst.f O / (2 * (inst.cost O - inst.c o)) * inst.cost (poolNext.G idxNext) =
      inst.cost (poolNext.G idxNext) / (2 * (inst.cost O - inst.c o)) * inst.f O by ring]
  have hGNext_cost : inst.cost (poolNext.G idxNext) < inst.cost O - inst.c o := by
    by_contra hge
    push Not at hge
    have hratio : (1 / 2 : ℝ) ≤
        inst.cost (poolNext.G idxNext) / (2 * (inst.cost O - inst.c o)) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      linarith
    have hhalf : (1 / 2 : ℝ) * inst.f O ≤ inst.f (poolNext.G idxNext) :=
      (mul_le_mul_of_nonneg_right hratio hfO_pos.le).trans hGNext_bound
    exact hnotWon (hhalf.trans (poolNext.f_G_le_bestVal inst idxNext))
  have hidx_lt : idxNext.1 < inst.maxFeasibleCard := by
    have hleK : idxNext.1 ≤ inst.maxFeasibleCard := by
      rw [← hGNext_card]
      exact inst.card_le_maxFeasibleCard (hvalidNext.allFeasible idxNext).2.1
    rcases lt_or_eq_of_le hleK with hlt | heq
    · exact hlt
    · have hge := inst.cost_ge_of_card_eq_maxFeasibleCard hO ho homax
        (hGNext_card.trans heq)
      linarith
  exact ⟨hidx_lt, hGNext_card, hGNext_cost, hGNext_bound⟩

end Papers.arxiv_2405_05942

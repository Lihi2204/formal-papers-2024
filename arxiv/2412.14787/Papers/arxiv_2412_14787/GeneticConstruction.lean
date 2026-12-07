module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Andrea Švob, Tin Zrinski,
   "Construction of directed strongly regular graphs via their orbit matrices and genetic
   algorithm", arXiv:2412.14787, https://arxiv.org/abs/2412.14787. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Duval
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.PiJoin
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.OrbitMatrix
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orbit-Matrix Genetic Algorithm Construction for Directed Strongly Regular Graphs

Formalization of the orbit-matrix genetic algorithm framework for constructing directed strongly
regular graphs (DSRGs) with a prescribed automorphism group, following Crnković, Švob, and
Zrinski (`arXiv:2412.14787`):

1. **Individuals, Genes, and Bits**: `OrbitIndividual`,
   `orbitIndividual_isRegularOfDegree_of_rowOrbitMatrix`, `OrbitBit`, `OrbitGene`,
   `orbitGeneEquivBits`, `orbitBitEquivFirstRow`, prime-order action enumeration
   (`stabilizer_eq_bot_of_prime_card`, `card_orbitBit_of_free_ne`, `card_orbitBit_of_free_self`,
   `card_orbitBit_of_prime_ne`, `card_orbitBit_of_prime_self`), fixed bits (`IsFixedBit`,
   `isFixedBit_iff_unique`, `isFixedBit_of_zero`, `isFixedBit_of_eq_orbitLen`,
   `isFixedBit_self_of_eq_pred`), and full individual decomposition `orbitIndividualEquivBits`.
2. **Fitness Function and DSRG Characterization**: `twoWalkCount` (`twoWalkCount_eq_adjMatrix_mul`,
   `twoWalkCount_eq_card_filter`), `fitness`, `targetFitness`, `fitness_le_targetFitness`,
   `sum_twoWalkCount_eq`, and `isDSRGWith_iff_fitness_eq` showing that under
   $k^2 = t + k\lambda + (v - k - 1)\mu$, a loopless $k$-regular digraph is a
   $\mathrm{DSRG}(v, k, t, \lambda, \mu)$ iff `fitness D t l μ = targetFitness v k t l μ`.
3. **Genetic Operators and GA Search Invariants**: gene-level `crossover` and bit-level
   `mutateBit` (`mutateBit_eq_of_isFixedBit`), `GAConfig`, `defaultGAConfig`
   (`four_dvd_defaultGAConfig_popSize`), `GAState`, `tournamentFourStep`, `workOnPopulation`,
   `generationStep`, `partialResetStep`, `completeResetStep`, `TournamentFourValid`,
   `WorkOnPopValid`, `workOnPopValid_replicate`, `GAReachable`, and `gaSearchSound`.

## Main declarations

- Individuals, genes, bits: `orbitIdx_of_mem`, `OrbitIndividual`, `isRegularOfDegree_of_individual`,
  `orbitIndividual_isRegularOfDegree_of_rowOrbitMatrix`, `OrbitIndividual.ofRowOrbitMatrix`,
  `OrbitBit`, `OrbitGene`, `OrbitGene.not_rel_self`, `orbitGeneEquivBits`,
  `orbitBitEquivFirstRow`, `stabilizer_eq_bot_of_prime_card`, `orbitBitEquivSubsetOfFree`,
  `card_orbitBit_of_free_ne`, `card_orbitBit_of_free_self`, `card_orbitBit_of_prime_ne`,
  `card_orbitBit_of_prime_self`, `IsFixedBit`, `isFixedBit_def`, `isFixedBit_iff`,
  `isFixedBit_iff_unique`, `isFixedBit_of_zero`, `isFixedBit_of_eq_orbitLen`,
  `isFixedBit_self_of_eq_pred`, `extractOrbitBit`, `orbitIndividualEquivBits`.
- Fitness and DSRG characterization: `twoWalkCount`, `twoWalkCount_def`,
  `twoWalkCount_eq_adjMatrix_mul`, `twoWalkCount_eq_card_filter`, `fitness`, `fitness_def`,
  `targetFitness`, `targetFitness_def`, `fitness_le_targetFitness`, `sum_twoWalkCount_eq`,
  `isDSRGWith_iff_fitness_eq`.
- Genetic operators and GA search: `crossoverHalf`, `crossover`, `crossover_fst_adj_mem`,
  `crossover_fst_adj_notMem`, `crossover_symm`, `mutateBit`, `mutateBit_adj_eq_of_mem`,
  `mutateBit_adj_eq_of_not_mem`, `mutateBit_eq_of_isFixedBit`, `GAConfig`, `defaultGAConfig`,
  `four_dvd_defaultGAConfig_popSize`, `GAState`, `bestFitnessOf`, `fitness_le_bestFitnessOf`,
  `exists_mem_fitness_eq_bestFitnessOf`, `applyBitMutations`, `bestIndexAux`, `bestTwoIndices`,
  `StepMutationList`, `tournamentFourStep`, `workOnPopulation`, `initialGAState`,
  `initialGAState_counters_lt_default`, `generationStep`, `generationStep_popLength`,
  `generationStep_bestFitness_mono`, `partialResetStep`, `completeResetStep`,
  `TournamentFourValid`, `tournamentFourValid_const`, `WorkOnPopValid`, `GAReachable`,
  `GAReachable.popLength_eq`, `gaSearchSound`, `gaSearchSound_of_bestFitness`,
  `workOnPopValid_replicate`.

## Source correspondence

- `main.tex`: Sections 4 and 5.

## Formalization Notes

None.
-/

public section

open Finset Function PaperLib
open scoped Matrix

namespace Papers.arxiv_2412_14787

/-! ### 1. Individuals, Genes, and Bits -/

section IndividualsGenesAndBits

/-- Orbit index of a vertex lying in `Digraph.orbitSet G V (orb i)`. -/
lemma orbitIdx_of_mem {G V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    {i : Fin b} {x : V} (hx : x ∈ Digraph.orbitSet G V (orb i)) :
    orb.symm (Quotient.mk'' x) = i := by
  rw [Digraph.mem_orbitSet_iff.mp hx, orb.symm_apply_apply]

/-- An individual in the orbit-matrix genetic algorithm: a loopless `k`-regular digraph on `V`
admitting `G` as an automorphism group whose row orbit matrix with respect to the orbit indexing
`orb` equals `M`. -/
@[ext]
structure OrbitIndividual (G : Type*) {V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    (k : ℕ) (M : Matrix (Fin b) (Fin b) ℕ) where
  /-- Underlying `k`-regular `G`-invariant digraph. -/ digraph : Digraph V
  loopless : digraph.IsLoopless
  regular : digraph.IsRegularOfDegree k
  autAction : digraph.IsAutAction G V
  rowOrbitEq : ∀ i j : Fin b, Digraph.rowOrbitMatrix G digraph (orb i) (orb j) = M i j

noncomputable instance instDecidableEqOrbitIndividual (G : Type*) {V : Type*} [Fintype V]
    [Group G] [MulAction G V] {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    (k : ℕ) (M : Matrix (Fin b) (Fin b) ℕ) : DecidableEq (OrbitIndividual G orb k M) := by
  classical
  exact fun P₁ P₂ ↦ decidable_of_iff (P₁.digraph = P₂.digraph) OrbitIndividual.ext_iff.symm

noncomputable instance instFintypeOrbitIndividual (G : Type*) {V : Type*} [Fintype V]
    [Group G] [MulAction G V] {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    (k : ℕ) (M : Matrix (Fin b) (Fin b) ℕ) : Fintype (OrbitIndividual G orb k M) := by
  classical
  exact Fintype.ofInjective (fun (P : OrbitIndividual G orb k M) (x y : V) ↦
    decide (P.digraph.Adj x y)) fun P₁ P₂ h ↦ by
      ext x y; exact decide_eq_decide.mp (congr_fun (congr_fun h x) y)

private lemma sum_colOrbitMatrix_eq_inDegree {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) {D : Digraph V}
    (hAut : D.IsAutAction G V) {j : Fin b} {x : V} (hx : Quotient.mk'' x = orb j) :
    ∑ i : Fin b, Digraph.colOrbitMatrix G D (orb i) (orb j) = D.inDegree x := by
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofEquiv (Fin b) orb
  let _ : DecidableEq (MulAction.orbitRel.Quotient G V) := orb.symm.decidableEq
  rw [← Digraph.outDegree_reverse,
    ← hAut.reverse.isEquitablePartition_rowOrbitMatrix.sum_row_eq_outDegree x, hx,
    ← Equiv.sum_comp orb (fun ω ↦ Digraph.rowOrbitMatrix G D.reverse (orb j) ω),
    hAut.colOrbitMatrix_eq_rowOrbitMatrix_reverse]; simp [Matrix.transpose_apply]

private lemma isRegularOfDegree_of_rowOrbitMatrix_eq {G V : Type*} [Fintype V] [Group G]
    [MulAction G V] {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    {M : Matrix (Fin b) (Fin b) ℕ} {k : ℕ} (hrowM : ∀ i, ∑ j : Fin b, M i j = k)
    (hcolM : ∀ j, ∑ i : Fin b, (Digraph.orbitSet G V (orb i)).ncard * M i j =
      (Digraph.orbitSet G V (orb j)).ncard * k) {D : Digraph V} (hAut : D.IsAutAction G V)
    (hrow : ∀ i j : Fin b, Digraph.rowOrbitMatrix G D (orb i) (orb j) = M i j) :
    D.IsRegularOfDegree k := by
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofEquiv (Fin b) orb
  let _ : DecidableEq (MulAction.orbitRel.Quotient G V) := orb.symm.decidableEq
  intro x; refine ⟨?_, ?_⟩
  · let i := orb.symm (Quotient.mk'' x)
    rw [← hAut.isEquitablePartition_rowOrbitMatrix.sum_row_eq_outDegree x,
      (orb.apply_symm_apply (Quotient.mk'' x)).symm,
      ← Equiv.sum_comp orb (fun ω ↦ Digraph.rowOrbitMatrix G D (orb i) ω)]
    simp_rw [hrow i]; exact hrowM i
  · let j := orb.symm (Quotient.mk'' x)
    apply Nat.eq_of_mul_eq_mul_left (Digraph.ncard_orbitSet_pos G V (orb j))
    rw [← sum_colOrbitMatrix_eq_inDegree orb hAut (orb.apply_symm_apply (Quotient.mk'' x)).symm,
      Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ ↦ by
      rw [← hAut.ncard_orbitSet_mul_rowOrbitMatrix (orb i) (orb j), hrow i j]).trans (hcolM j)

/-- Any `G`-invariant digraph sharing the row orbit matrix `M` of an `OrbitIndividual` is also
`k`-regular. -/
theorem isRegularOfDegree_of_individual {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {M : Matrix (Fin b) (Fin b) ℕ}
    {k : ℕ} (P : OrbitIndividual G orb k M) {D : Digraph V} (hAut : D.IsAutAction G V)
    (hrow : ∀ i j : Fin b, Digraph.rowOrbitMatrix G D (orb i) (orb j) = M i j) :
    D.IsRegularOfDegree k := by
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofEquiv (Fin b) orb
  let _ : DecidableEq (MulAction.orbitRel.Quotient G V) := orb.symm.decidableEq
  refine isRegularOfDegree_of_rowOrbitMatrix_eq orb (fun i ↦ ?_) (fun j ↦ ?_) hAut hrow
  · let x := (Digraph.orbitSet_nonempty G V (orb i)).some; simp_rw [← P.rowOrbitEq i]
    rw [Equiv.sum_comp orb (fun ω ↦ Digraph.rowOrbitMatrix G P.digraph (orb i) ω),
      ← (Digraph.orbitSet_nonempty G V (orb i)).some_mem,
      P.autAction.isEquitablePartition_rowOrbitMatrix.sum_row_eq_outDegree x,
      P.regular.outDegree_eq x]
  · let y := (Digraph.orbitSet_nonempty G V (orb j)).some
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [← P.rowOrbitEq i j, P.autAction.ncard_orbitSet_mul_rowOrbitMatrix], ← Finset.mul_sum]
    congr 1; exact (sum_colOrbitMatrix_eq_inDegree orb P.autAction
      (Digraph.orbitSet_nonempty G V (orb j)).some_mem).trans (P.regular.inDegree_eq y)

/-- Any `G`-invariant digraph `D` whose row orbit matrix equals a valid row orbit matrix `M`
for `(v, k, t, l, μ)` is automatically `k`-regular. -/
theorem orbitIndividual_isRegularOfDegree_of_rowOrbitMatrix {G V : Type*} [Fintype V] [Group G]
    [MulAction G V] {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    {M : Matrix (Fin b) (Fin b) ℕ} {v k t l μ : ℕ}
    (hM : Digraph.IsRowOrbitMatrix M (fun i ↦ (Digraph.orbitSet G V (orb i)).ncard) v k t l μ)
    {D : Digraph V} (hAut : D.IsAutAction G V)
    (hrow : ∀ i j : Fin b, Digraph.rowOrbitMatrix G D (orb i) (orb j) = M i j) :
    D.IsRegularOfDegree k := by
  obtain ⟨_, _, hrowM, hcolM, _⟩ := (Digraph.isRowOrbitMatrix_iff _ _ _ _ _ _ _).mp hM
  exact isRegularOfDegree_of_rowOrbitMatrix_eq orb hrowM hcolM hAut hrow

/-- Construct an `OrbitIndividual` from a loopless `G`-invariant digraph whose row orbit matrix
equals a valid row orbit matrix `M`. -/
def OrbitIndividual.ofRowOrbitMatrix {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    {M : Matrix (Fin b) (Fin b) ℕ} {v k t l μ : ℕ}
    (hM : Digraph.IsRowOrbitMatrix M (fun i ↦ (Digraph.orbitSet G V (orb i)).ncard) v k t l μ)
    (D : Digraph V) (hloop : D.IsLoopless) (hAut : D.IsAutAction G V)
    (hrow : ∀ i j : Fin b, Digraph.rowOrbitMatrix G D (orb i) (orb j) = M i j) :
    OrbitIndividual G orb k M :=
  { digraph := D, loopless := hloop, autAction := hAut, rowOrbitEq := hrow
    regular := orbitIndividual_isRegularOfDegree_of_rowOrbitMatrix orb hM hAut hrow }

/-- A bit corresponding to entry `(i, j)` of the row orbit matrix with value `m`: a `G`-invariant
relation supported on `orbitSet G V (orb i) × orbitSet G V (orb j)`, irreflexive when `i = j`,
such that each vertex in orbit `i` has exactly `m` related vertices in orbit `j`. -/
@[ext]
structure OrbitBit (G : Type*) {V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i j : Fin b) (m : ℕ) where
  /-- Adjacency relation on `V` realizing this bit, stored as a subset of `V × V`. -/
  rel : Set (V × V)
  support_left : ∀ x y, (x, y) ∈ rel → x ∈ Digraph.orbitSet G V (orb i)
  support_right : ∀ x y, (x, y) ∈ rel → y ∈ Digraph.orbitSet G V (orb j)
  irrefl_of_eq : i = j → ∀ x, (x, x) ∉ rel
  smul_iff : ∀ (g : G) (x y : V), (g • x, g • y) ∈ rel ↔ (x, y) ∈ rel
  row_ncard : ∀ x ∈ Digraph.orbitSet G V (orb i),
    {y ∈ Digraph.orbitSet G V (orb j) | (x, y) ∈ rel}.ncard = m

noncomputable instance instDecidableEqOrbitBit (G : Type*) {V : Type*} [Group G]
    [MulAction G V] {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    (i j : Fin b) (m : ℕ) : DecidableEq (OrbitBit G orb i j m) := by
  classical exact fun B₁ B₂ ↦ decidable_of_iff (B₁.rel = B₂.rel) OrbitBit.ext_iff.symm

noncomputable instance instFintypeOrbitBit (G : Type*) {V : Type*} [Fintype V] [Group G]
    [MulAction G V] {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    (i j : Fin b) (m : ℕ) : Fintype (OrbitBit G orb i j m) := by
  classical
  exact Fintype.ofInjective (fun (B : OrbitBit G orb i j m) (p : V × V) ↦ decide (p ∈ B.rel))
    fun B₁ B₂ h ↦ by
      ext ⟨x, y⟩; exact decide_eq_decide.mp (congr_fun h (x, y))

/-- A gene corresponding to orbit `i` and row `row` of the row orbit matrix: a `G`-invariant
relation supported on `orbitSet G V (orb i) × V`, irreflexive on `orbitSet G V (orb i)`, with
`row j` related vertices in `orbitSet G V (orb j)` for each `j`. -/
@[ext]
structure OrbitGene (G : Type*) {V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i : Fin b) (row : Fin b → ℕ) where
  /-- Adjacency relation on `V` realizing this gene, stored as a subset of `V × V`. -/
  rel : Set (V × V)
  support_left : ∀ x y, (x, y) ∈ rel → x ∈ Digraph.orbitSet G V (orb i)
  irrefl : ∀ x ∈ Digraph.orbitSet G V (orb i), (x, x) ∉ rel
  smul_iff : ∀ (g : G) (x y : V), (g • x, g • y) ∈ rel ↔ (x, y) ∈ rel
  row_ncard : ∀ x ∈ Digraph.orbitSet G V (orb i), ∀ j : Fin b,
    {y ∈ Digraph.orbitSet G V (orb j) | (x, y) ∈ rel}.ncard = row j

/-- An `OrbitGene` is irreflexive on all vertices of `V`. -/
theorem OrbitGene.not_rel_self {G : Type*} {V : Type*} [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {i : Fin b} {row : Fin b → ℕ}
    (g : OrbitGene G orb i row) (x : V) : (x, x) ∉ g.rel :=
  fun h ↦ g.irrefl x (g.support_left x x h) h

/-- Decomposition of an `OrbitGene` for orbit `i` into its constituent `OrbitBit`s across
all target orbits `j : Fin b`. -/
def orbitGeneEquivBits (G : Type*) {V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i : Fin b) (row : Fin b → ℕ) :
    OrbitGene G orb i row ≃ ∀ j : Fin b, OrbitBit G orb i j (row j) where
  toFun gene j :=
    { rel := {p : V × V | p ∈ gene.rel ∧ p.2 ∈ Digraph.orbitSet G V (orb j)}
      support_left := fun x y h ↦ gene.support_left x y h.1, support_right := fun _ _ h ↦ h.2
      irrefl_of_eq := fun _ x h ↦ gene.not_rel_self x h.1
      smul_iff := fun g x y ↦ and_congr (gene.smul_iff g x y) (Digraph.smul_mem_orbitSet_iff g)
      row_ncard := fun x hx ↦ by
        change {y ∈ Digraph.orbitSet G V (orb j) |
          (x, y) ∈ gene.rel ∧ y ∈ Digraph.orbitSet G V (orb j)}.ncard = row j
        rw [show {y ∈ Digraph.orbitSet G V (orb j) |
            (x, y) ∈ gene.rel ∧ y ∈ Digraph.orbitSet G V (orb j)} =
            {y ∈ Digraph.orbitSet G V (orb j) | (x, y) ∈ gene.rel} by
          ext y; simp only [Set.mem_sep_iff]; tauto]
        exact gene.row_ncard x hx j }
  invFun bits :=
    { rel := {p : V × V | ∃ j : Fin b, p ∈ (bits j).rel}
      support_left := fun x y ⟨j, hj⟩ ↦ (bits j).support_left x y hj
      irrefl := fun x hx ⟨j, hj⟩ ↦
        (bits j).irrefl_of_eq (orb.injective ((Digraph.mem_orbitSet_iff.mp hx).symm.trans
          (Digraph.mem_orbitSet_iff.mp ((bits j).support_right x x hj)))) x hj
      smul_iff := fun g x y ↦ exists_congr fun j ↦ (bits j).smul_iff g x y
      row_ncard := fun x hx j ↦ by
        change {y ∈ Digraph.orbitSet G V (orb j) | ∃ j' : Fin b, (x, y) ∈ (bits j').rel}.ncard =
          row j
        have hset : {y ∈ Digraph.orbitSet G V (orb j) | ∃ j' : Fin b, (x, y) ∈ (bits j').rel} =
            {y ∈ Digraph.orbitSet G V (orb j) | (x, y) ∈ (bits j).rel} := by
          ext y; simp only [Set.mem_sep_iff]
          refine ⟨fun ⟨hy, j', hj'⟩ ↦ ?_, fun ⟨hy, hj⟩ ↦ ⟨hy, j, hj⟩⟩
          obtain rfl : j = j' := orb.injective ((Digraph.mem_orbitSet_iff.mp hy).symm.trans
            (Digraph.mem_orbitSet_iff.mp ((bits j').support_right x y hj')))
          exact ⟨hy, hj'⟩
        rw [hset]; exact (bits j).row_ncard x hx }
  left_inv gene := by
    ext p; rcases p with ⟨x, y⟩
    change (∃ j : Fin b, (x, y) ∈ gene.rel ∧ y ∈ Digraph.orbitSet G V (orb j)) ↔
      (x, y) ∈ gene.rel
    exact ⟨fun ⟨_, h, _⟩ ↦ h,
      fun h ↦ ⟨orb.symm (Quotient.mk'' y), h, by simp [Digraph.mem_orbitSet_iff]⟩⟩
  right_inv bits := by
    funext j; ext p; rcases p with ⟨x, y⟩
    change ((∃ j' : Fin b, (x, y) ∈ (bits j').rel) ∧ y ∈ Digraph.orbitSet G V (orb j)) ↔
      (x, y) ∈ (bits j).rel
    refine ⟨fun ⟨⟨j', hj'⟩, hy⟩ ↦ ?_, fun h ↦ ⟨⟨j, h⟩, (bits j).support_right x y h⟩⟩
    obtain rfl : j = j' := orb.injective ((Digraph.mem_orbitSet_iff.mp hy).symm.trans
      (Digraph.mem_orbitSet_iff.mp ((bits j').support_right x y hj')))
    exact hj'

/-- **First-row determination theorem**: given orbit representatives `rep`, every `OrbitBit`
for `(i, j, m)` is uniquely determined by the out-neighborhood subset of `rep i` in orbit `j`,
which is an `m`-element subset of orbit `j` (excluding `rep i` when `i = j`) invariant under
the stabilizer `MulAction.stabilizer G (rep i)`. -/
noncomputable def orbitBitEquivFirstRow (G : Type*) {V : Type*} [Fintype V]
    [Group G] [MulAction G V] [DecidableEq (MulAction.orbitRel.Quotient G V)]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    (rep : Fin b → V) (hrep : ∀ i, rep i ∈ Digraph.orbitSet G V (orb i))
    (i j : Fin b) (m : ℕ) :
    OrbitBit G orb i j m ≃
      { S : Finset V //
        S ⊆ (Digraph.orbitSet G V (orb j)).toFinset ∧ (i = j → rep i ∉ S) ∧ S.card = m ∧
        ∀ g ∈ MulAction.stabilizer G (rep i), ∀ y, y ∈ S ↔ g • y ∈ S } where
  toFun B := by
    classical
    refine ⟨(Digraph.orbitSet G V (orb j)).toFinset.filter (fun y ↦ (rep i, y) ∈ B.rel),
      Finset.filter_subset _ _, fun hij hmem ↦ B.irrefl_of_eq hij (rep i)
        (Finset.mem_filter.mp hmem).2, ?_, fun g hg y ↦ ?_⟩
    · rw [← Set.ncard_coe_finset, show ((Finset.filter (fun y ↦ (rep i, y) ∈ B.rel)
        (Digraph.orbitSet G V (orb j)).toFinset : Finset V) : Set V) =
        {y ∈ Digraph.orbitSet G V (orb j) | (rep i, y) ∈ B.rel} by ext y; simp]
      exact B.row_ncard (rep i) (hrep i)
    · simp only [Finset.mem_filter, Set.mem_toFinset, Digraph.smul_mem_orbitSet_iff]
      refine and_congr Iff.rfl ?_
      conv_rhs => rw [← MulAction.mem_stabilizer_iff.mp hg]
      exact (B.smul_iff g (rep i) y).symm
  invFun S :=
    { rel := {p : V × V | ∃ g : G, g • rep i = p.1 ∧ g⁻¹ • p.2 ∈ S.1}
      support_left := fun x y ⟨g, hg, _⟩ ↦ by
        dsimp only at hg
        exact hg ▸ (Digraph.smul_mem_orbitSet_iff g).mpr (hrep i)
      support_right := fun x y ⟨g, _, hy⟩ ↦ by
        simpa using (Digraph.smul_mem_orbitSet_iff g).mpr (Set.mem_toFinset.mp (S.2.1 hy))
      irrefl_of_eq := fun hij x ⟨g, hgx, hgy⟩ ↦ by
        dsimp only at hgx hgy
        rw [← hgx, inv_smul_smul] at hgy
        exact S.2.2.1 hij hgy
      smul_iff := fun h x y ↦ ⟨fun ⟨g, hgx, hgy⟩ ↦ ⟨h⁻¹ * g, by rw [mul_smul, hgx, inv_smul_smul],
        by simpa [mul_inv_rev, mul_smul] using hgy⟩, fun ⟨g, hgx, hgy⟩ ↦ ⟨h * g,
        by rw [mul_smul, hgx], by simpa [mul_inv_rev, mul_smul] using hgy⟩⟩
      row_ncard := fun x hx ↦ by
        obtain ⟨g, hg⟩ := Digraph.orbitSet_transitive (hrep i) hx
        have hstab_eq : ∀ g' : G, g' • rep i = x → ∀ y, g'⁻¹ • y ∈ S.1 ↔ g⁻¹ • y ∈ S.1 :=
          fun g' hg' y ↦ by
            have hmem : g'⁻¹ * g ∈ MulAction.stabilizer G (rep i) := by
              rw [MulAction.mem_stabilizer_iff, mul_smul, hg, ← hg', inv_smul_smul]
            simpa [mul_smul] using (S.2.2.2.2 (g'⁻¹ * g) hmem (g⁻¹ • y)).symm
        change {y ∈ Digraph.orbitSet G V (orb j) |
          ∃ g' : G, g' • rep i = x ∧ g'⁻¹ • y ∈ S.1}.ncard = m
        rw [show {y ∈ Digraph.orbitSet G V (orb j) | ∃ g' : G, g' • rep i = x ∧ g'⁻¹ • y ∈ S.1} =
            (g • ·) '' (S.1 : Set V) by
          ext y; simp only [Set.mem_sep_iff, Set.mem_image, Finset.mem_coe]
          exact ⟨fun ⟨_, g', hg', hy'⟩ ↦ ⟨g⁻¹ • y, (hstab_eq g' hg' y).mp hy', smul_inv_smul g y⟩,
            fun ⟨z, hz, hy⟩ ↦ hy ▸ ⟨(Digraph.smul_mem_orbitSet_iff g).mpr
              (Set.mem_toFinset.mp (S.2.1 hz)), g, hg, by simpa using hz⟩⟩,
          Set.ncard_image_of_injective _ (MulAction.injective g), Set.ncard_coe_finset,
          S.2.2.2.1] }
  left_inv B := by
    classical
    ext ⟨x, y⟩; refine ⟨fun ⟨g, hgx, hy⟩ ↦ ?_, fun hxy ↦ ?_⟩
    · simpa [hgx] using (B.smul_iff g (rep i) (g⁻¹ • y)).mpr (Finset.mem_filter.mp hy).2
    obtain ⟨g, hg⟩ := Digraph.orbitSet_transitive (hrep i) (B.support_left x y hxy)
    refine ⟨g, hg, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr ?_, ?_⟩⟩
    · simpa using (Digraph.smul_mem_orbitSet_iff g⁻¹).mpr (B.support_right x y hxy)
    · simpa [← hg] using (B.smul_iff g⁻¹ x y).mpr hxy
  right_inv S := by
    classical
    ext y; simp only [Finset.mem_filter, Set.mem_toFinset]
    exact ⟨fun ⟨_, g, hg, hy⟩ ↦ by simpa using
      (S.2.2.2.2 g (MulAction.mem_stabilizer_iff.mpr hg) (g⁻¹ • y)).mp hy,
      fun hy ↦ ⟨Set.mem_toFinset.mp (S.2.1 hy), 1, one_smul G (rep i), by simpa using hy⟩⟩

/-- Under an action of a finite group `G` of prime order `p`, every vertex `x` lying in an orbit
of size `> 1` has trivial stabilizer `MulAction.stabilizer G x = ⊥`. -/
theorem stabilizer_eq_bot_of_prime_card {G V : Type*} [Group G] [Fintype G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) {p : ℕ} [Fact (Nat.Prime p)]
    (hcard : Fintype.card G = p) {i : Fin b} {x : V} (hx : x ∈ Digraph.orbitSet G V (orb i))
    (hlt : 1 < (Digraph.orbitSet G V (orb i)).ncard) : MulAction.stabilizer G x = ⊥ := by
  have horb_eq : MulAction.orbit G x = Digraph.orbitSet G V (orb i) := by
    ext y; rw [MulAction.mem_orbit_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ (Digraph.smul_mem_orbitSet_iff g).mpr hx,
      fun hy ↦ Digraph.orbitSet_transitive hx hy⟩
  have hind : (MulAction.stabilizer G x).index = (Digraph.orbitSet G V (orb i)).ncard := by
    rw [Subgroup.index_eq_card, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x).symm,
      horb_eq, Nat.card_coe_set_eq]
  have hmul : Nat.card (MulAction.stabilizer G x) * (Digraph.orbitSet G V (orb i)).ncard = p := by
    rw [← hind, Subgroup.card_mul_index, Nat.card_eq_fintype_card, hcard]
  have hp : Nat.Prime p := Fact.out
  have horb_p : (Digraph.orbitSet G V (orb i)).ncard = p := (hp.eq_one_or_self_of_dvd _
    ⟨Nat.card (MulAction.stabilizer G x), by rw [mul_comm, hmul]⟩).resolve_left (by omega)
  have hsub : Subsingleton (MulAction.stabilizer G x) := (Nat.card_eq_one_iff_unique.mp
    (Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [horb_p] using hmul))).1
  ext g; refine ⟨fun hg ↦ Subgroup.mem_bot.mpr ?_, fun hg ↦ ?_⟩
  · exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨g, hg⟩ 1)
  · rw [Subgroup.mem_bot.mp hg]; exact one_mem _

/-- When `MulAction.stabilizer G (rep i) = ⊥`, stabilizer invariance is vacuous and every
`OrbitBit` corresponds bijectively to an `m`-element subset of orbit `j` avoiding `rep i` when
`i = j`. -/
noncomputable def orbitBitEquivSubsetOfFree (G : Type*) {V : Type*} [Fintype V] [Group G]
    [MulAction G V] [DecidableEq (MulAction.orbitRel.Quotient G V)]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (rep : Fin b → V)
    (hrep : ∀ i, rep i ∈ Digraph.orbitSet G V (orb i)) {i : Fin b}
    (hfree : MulAction.stabilizer G (rep i) = ⊥) (j : Fin b) (m : ℕ) :
    OrbitBit G orb i j m ≃
      { S : Finset V //
        S ⊆ (Digraph.orbitSet G V (orb j)).toFinset ∧ (i = j → rep i ∉ S) ∧ S.card = m } :=
  (orbitBitEquivFirstRow G orb rep hrep i j m).trans
    { toFun := fun S ↦ ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1⟩
      invFun := fun S ↦ ⟨S.1, S.2.1, S.2.2.1, S.2.2.2, fun g hg y ↦ by
        rw [hfree] at hg; rw [Subgroup.mem_bot.mp hg, one_smul]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Exact count of off-diagonal `OrbitBit`s (`i ≠ j`) when `MulAction.stabilizer G (rep i) = ⊥`:
`Fintype.card (OrbitBit G orb i j m) = (n j).choose m`. -/
theorem card_orbitBit_of_free_ne (G : Type*) {V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (rep : Fin b → V)
    (hrep : ∀ i, rep i ∈ Digraph.orbitSet G V (orb i)) {i j : Fin b} (hij : i ≠ j)
    (hfree : MulAction.stabilizer G (rep i) = ⊥) (m : ℕ) :
    Fintype.card (OrbitBit G orb i j m) = (Digraph.orbitSet G V (orb j)).ncard.choose m := by
  classical
  let A : Finset V := (Digraph.orbitSet G V (orb j)).toFinset
  have hA_card : A.card = (Digraph.orbitSet G V (orb j)).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  let e₂ : { S : Finset V // S ⊆ A ∧ (i = j → rep i ∉ S) ∧ S.card = m } ≃
      ↥(Finset.powersetCard m A) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨S.2.1, S.2.2.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).1,
        fun h ↦ absurd h hij, (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr ((orbitBitEquivSubsetOfFree G orb rep hrep hfree j m).trans e₂),
    Fintype.card_coe, Finset.card_powersetCard, hA_card]

/-- Exact count of diagonal `OrbitBit`s (`i = j`) when `MulAction.stabilizer G (rep i) = ⊥`:
`Fintype.card (OrbitBit G orb i i m) = (n i - 1).choose m`. -/
theorem card_orbitBit_of_free_self (G : Type*) {V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (rep : Fin b → V)
    (hrep : ∀ i, rep i ∈ Digraph.orbitSet G V (orb i)) {i : Fin b}
    (hfree : MulAction.stabilizer G (rep i) = ⊥) (m : ℕ) :
    Fintype.card (OrbitBit G orb i i m) = ((Digraph.orbitSet G V (orb i)).ncard - 1).choose m := by
  classical
  let A : Finset V := (Digraph.orbitSet G V (orb i)).toFinset
  have hA_card : (A.erase (rep i)).card = (Digraph.orbitSet G V (orb i)).ncard - 1 := by
    rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr (hrep i)),
      ← Set.ncard_coe_finset, Set.coe_toFinset]
  let e₂ : { S : Finset V // S ⊆ A ∧ (i = i → rep i ∉ S) ∧ S.card = m } ≃
      ↥(Finset.powersetCard m (A.erase (rep i))) :=
    { toFun := fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_erase.mpr ⟨S.2.1, S.2.2.1 rfl⟩, S.2.2.2⟩⟩
      invFun := fun S ↦ ⟨S.1, (Finset.subset_erase.mp (Finset.mem_powersetCard.mp S.2).1).1,
        fun _ ↦ (Finset.subset_erase.mp (Finset.mem_powersetCard.mp S.2).1).2,
        (Finset.mem_powersetCard.mp S.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr ((orbitBitEquivSubsetOfFree G orb rep hrep hfree i m).trans e₂),
    Fintype.card_coe, Finset.card_powersetCard, hA_card]

/-- Prime-order off-diagonal `OrbitBit` count: when `Fintype.card G = p` is prime and
`1 < n i`, `Fintype.card (OrbitBit G orb i j m) = (n j).choose m`. -/
theorem card_orbitBit_of_prime_ne (G : Type*) {V : Type*} [Fintype V] [Group G] [Fintype G]
    [MulAction G V] {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) {p : ℕ}
    [Fact (Nat.Prime p)] (hcard : Fintype.card G = p) {i j : Fin b} (hij : i ≠ j)
    (hlt : 1 < (Digraph.orbitSet G V (orb i)).ncard) (m : ℕ) :
    Fintype.card (OrbitBit G orb i j m) = (Digraph.orbitSet G V (orb j)).ncard.choose m := by
  let rep : Fin b → V := fun k ↦ (Digraph.orbitSet_nonempty G V (orb k)).some
  have hrep := fun k : Fin b ↦ (Digraph.orbitSet_nonempty G V (orb k)).some_mem
  exact card_orbitBit_of_free_ne G orb rep hrep hij
    (stabilizer_eq_bot_of_prime_card orb hcard (hrep i) hlt) m

/-- Prime-order diagonal `OrbitBit` count: when `Fintype.card G = p` is prime and `1 < n i`,
`Fintype.card (OrbitBit G orb i i m) = (n i - 1).choose m`. -/
theorem card_orbitBit_of_prime_self (G : Type*) {V : Type*} [Fintype V] [Group G] [Fintype G]
    [MulAction G V] {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) {p : ℕ}
    [Fact (Nat.Prime p)] (hcard : Fintype.card G = p) {i : Fin b}
    (hlt : 1 < (Digraph.orbitSet G V (orb i)).ncard) (m : ℕ) :
    Fintype.card (OrbitBit G orb i i m) = ((Digraph.orbitSet G V (orb i)).ncard - 1).choose m := by
  let rep : Fin b → V := fun k ↦ (Digraph.orbitSet_nonempty G V (orb k)).some
  have hrep := fun k : Fin b ↦ (Digraph.orbitSet_nonempty G V (orb k)).some_mem
  exact card_orbitBit_of_free_self G orb rep hrep
    (stabilizer_eq_bot_of_prime_card orb hcard (hrep i) hlt) m

/-- A bit `(i, j)` with entry `m` is *fixed* if there is a unique `OrbitBit G orb i j m`. -/
@[expose] def IsFixedBit (G : Type*) {V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i j : Fin b) (m : ℕ) : Prop :=
  Nonempty (OrbitBit G orb i j m) ∧ Subsingleton (OrbitBit G orb i j m)

/-- Definitional unfolding of `IsFixedBit`. -/
lemma isFixedBit_def (G : Type*) {V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i j : Fin b) (m : ℕ) :
    IsFixedBit G orb i j m =
      (Nonempty (OrbitBit G orb i j m) ∧ Subsingleton (OrbitBit G orb i j m)) := rfl

/-- Characterization of `IsFixedBit`. -/
@[simp, grind =]
theorem isFixedBit_iff (G : Type*) {V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i j : Fin b) (m : ℕ) :
    IsFixedBit G orb i j m ↔
      Nonempty (OrbitBit G orb i j m) ∧ Subsingleton (OrbitBit G orb i j m) := .rfl

/-- Characterization of `IsFixedBit` via `Nonempty (Unique (OrbitBit G orb i j m))`. -/
theorem isFixedBit_iff_unique (G : Type*) {V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i j : Fin b) (m : ℕ) :
    IsFixedBit G orb i j m ↔ Nonempty (Unique (OrbitBit G orb i j m)) :=
  ⟨fun ⟨⟨B⟩, hsub⟩ ↦ ⟨{ default := B, uniq := fun B' ↦ @Subsingleton.elim _ hsub B' B }⟩,
   fun ⟨h⟩ ↦ ⟨⟨h.default⟩, ⟨fun a b ↦ (h.uniq a).trans (h.uniq b).symm⟩⟩⟩

private lemma orbitBit_empty_of_zero {G V : Type*} [Finite V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {i j : Fin b}
    (B : OrbitBit G orb i j 0) (x y : V) : (x, y) ∉ B.rel := by
  intro hxy
  have hempty : {z ∈ Digraph.orbitSet G V (orb j) | (x, z) ∈ B.rel} = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (B.row_ncard x (B.support_left x y hxy))
  have hy_mem : y ∈ ({z ∈ Digraph.orbitSet G V (orb j) | (x, z) ∈ B.rel} : Set V) :=
    ⟨B.support_right x y hxy, hxy⟩
  rw [hempty] at hy_mem; exact hy_mem

/-- Every zero entry `m = 0` gives a fixed bit. -/
theorem isFixedBit_of_zero (G : Type*) {V : Type*} [Finite V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i j : Fin b) :
    IsFixedBit G orb i j 0 := by
  refine ⟨⟨{
    rel := ∅, support_left := fun _ _ h ↦ False.elim h,
    support_right := fun _ _ h ↦ False.elim h, irrefl_of_eq := fun _ _ h ↦ h,
    smul_iff := fun _ _ _ ↦ Iff.rfl, row_ncard := fun _ _ ↦ by simp }⟩, ⟨fun B₁ B₂ ↦ by
      ext ⟨x, y⟩
      exact iff_of_false (orbitBit_empty_of_zero B₁ x y) (orbitBit_empty_of_zero B₂ x y)⟩⟩

private lemma orbitBit_full_of_eq_orbitLen {G V : Type*} [Finite V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {i j : Fin b} {m : ℕ}
    (hm : m = (Digraph.orbitSet G V (orb j)).ncard) (B : OrbitBit G orb i j m) (x y : V) :
    (x, y) ∈ B.rel ↔ x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb j) := by
  refine ⟨fun h ↦ ⟨B.support_left x y h, B.support_right x y h⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  have heq := Set.eq_of_subset_of_ncard_le
    (fun (_ : V) hz ↦ hz.1 : {z ∈ Digraph.orbitSet G V (orb j) | (x, z) ∈ B.rel} ⊆
      Digraph.orbitSet G V (orb j)) (by rw [B.row_ncard x hx, hm]) (Set.toFinite _)
  exact (heq.symm ▸ hy : y ∈ ({z ∈ Digraph.orbitSet G V (orb j) | (x, z) ∈ B.rel} : Set V)).2

/-- Every off-diagonal entry `m = n j` equal to the target orbit length gives a fixed bit. -/
theorem isFixedBit_of_eq_orbitLen (G : Type*) {V : Type*} [Finite V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) {i j : Fin b} (hij : i ≠ j) {m : ℕ}
    (hm : m = (Digraph.orbitSet G V (orb j)).ncard) : IsFixedBit G orb i j m := by
  refine ⟨⟨{
    rel := Digraph.orbitSet G V (orb i) ×ˢ Digraph.orbitSet G V (orb j),
    support_left := fun _ _ h ↦ h.1, support_right := fun _ _ h ↦ h.2,
    irrefl_of_eq := fun eq_ij ↦ absurd eq_ij hij,
    smul_iff := fun g _ _ ↦
      and_congr (Digraph.smul_mem_orbitSet_iff g) (Digraph.smul_mem_orbitSet_iff g),
    row_ncard := fun x hx ↦ by
      rw [show {y ∈ Digraph.orbitSet G V (orb j) |
          (x, y) ∈ Digraph.orbitSet G V (orb i) ×ˢ Digraph.orbitSet G V (orb j)} =
          Digraph.orbitSet G V (orb j) by
        ext y; simp only [Set.mem_sep_iff, Set.mem_prod]
        exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, hx, hy⟩⟩]
      exact hm.symm }⟩, ⟨fun B₁ B₂ ↦ by
      ext ⟨x, y⟩
      rw [orbitBit_full_of_eq_orbitLen hm B₁ x y, orbitBit_full_of_eq_orbitLen hm B₂ x y]⟩⟩

private lemma orbitBit_diag_full_of_eq_pred {G V : Type*} [Finite V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {i : Fin b} {m : ℕ}
    (hm : m = (Digraph.orbitSet G V (orb i)).ncard - 1) (B : OrbitBit G orb i i m) (x y : V) :
    (x, y) ∈ B.rel ↔
      x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb i) ∧ x ≠ y := by
  refine ⟨fun h ↦ ⟨B.support_left x y h, B.support_right x y h,
    fun hxy ↦ B.irrefl_of_eq rfl x (hxy ▸ h)⟩, fun ⟨hx, hy, hne⟩ ↦ ?_⟩
  have heq := Set.eq_of_subset_of_ncard_le
    (fun z ⟨hz, hxz⟩ ↦ ⟨hz, fun hzx ↦ B.irrefl_of_eq rfl x (hzx ▸ hxz)⟩ :
      {z ∈ Digraph.orbitSet G V (orb i) | (x, z) ∈ B.rel} ⊆ Digraph.orbitSet G V (orb i) \ {x})
    (by rw [Set.ncard_sdiff_singleton_of_mem hx, B.row_ncard x hx, hm]) (Set.toFinite _)
  exact (heq.symm ▸ ⟨hy, Ne.symm hne⟩ :
    y ∈ ({z ∈ Digraph.orbitSet G V (orb i) | (x, z) ∈ B.rel} : Set V)).2

/-- Every diagonal entry `m = n i - 1` gives a fixed bit. -/
theorem isFixedBit_self_of_eq_pred (G : Type*) {V : Type*} [Finite V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (i : Fin b) {m : ℕ}
    (hm : m = (Digraph.orbitSet G V (orb i)).ncard - 1) : IsFixedBit G orb i i m := by
  refine ⟨⟨{
    rel := {p : V × V |
      p.1 ∈ Digraph.orbitSet G V (orb i) ∧ p.2 ∈ Digraph.orbitSet G V (orb i) ∧ p.1 ≠ p.2},
    support_left := fun _ _ h ↦ h.1, support_right := fun _ _ h ↦ h.2.1,
    irrefl_of_eq := fun _ _ h ↦ h.2.2 rfl,
    smul_iff := fun g x y ↦ and_congr (Digraph.smul_mem_orbitSet_iff g)
      (and_congr (Digraph.smul_mem_orbitSet_iff g) (MulAction.injective g).ne_iff),
    row_ncard := fun x hx ↦ by
      change {y ∈ Digraph.orbitSet G V (orb i) |
        x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb i) ∧ x ≠ y}.ncard = m
      rw [show {y ∈ Digraph.orbitSet G V (orb i) |
          x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb i) ∧ x ≠ y} =
          Digraph.orbitSet G V (orb i) \ {x} by
        ext y; simp only [Set.mem_sep_iff, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hy, _, _, hne⟩ ↦ ⟨hy, fun heq ↦ hne heq.symm⟩,
          fun ⟨hy, hne⟩ ↦ ⟨hy, hx, hy, fun heq ↦ hne heq.symm⟩⟩,
        Set.ncard_sdiff_singleton_of_mem hx, hm] }⟩, ⟨fun B₁ B₂ ↦ by
      ext ⟨x, y⟩
      rw [orbitBit_diag_full_of_eq_pred hm B₁ x y, orbitBit_diag_full_of_eq_pred hm B₂ x y]⟩⟩

/-- Extracts the `(i, j)` `OrbitBit` from an `OrbitIndividual`. -/
@[expose] def extractOrbitBit {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ}
    {M : Matrix (Fin b) (Fin b) ℕ} (P : OrbitIndividual G orb k M) (i j : Fin b) :
    OrbitBit G orb i j (M i j) where
  rel := {p : V × V |
    p.1 ∈ Digraph.orbitSet G V (orb i) ∧ p.2 ∈ Digraph.orbitSet G V (orb j) ∧ P.digraph.Adj p.1 p.2}
  support_left := fun _ _ h ↦ h.1
  support_right := fun _ _ h ↦ h.2.1
  irrefl_of_eq := fun _ x h ↦ P.loopless x h.2.2
  smul_iff := fun g x y ↦ and_congr (Digraph.smul_mem_orbitSet_iff g)
    (and_congr (Digraph.smul_mem_orbitSet_iff g) (P.autAction g x y))
  row_ncard := fun x hx ↦ by
    change {y ∈ Digraph.orbitSet G V (orb j) |
      x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb j) ∧
      P.digraph.Adj x y}.ncard = M i j
    have hset : {y ∈ Digraph.orbitSet G V (orb j) |
        x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb j) ∧
        P.digraph.Adj x y} = P.digraph.outNeighborSet x ∩ Digraph.orbitSet G V (orb j) := by
      ext y; simp only [Set.mem_sep_iff, Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff]; tauto
    rw [hset, ← P.autAction.rowOrbitMatrix_apply hx (orb j), P.rowOrbitEq i j]

/-- Full equivalence between `OrbitIndividual G orb k M` and dependent families of `OrbitBit`s
`(i, j) ↦ OrbitBit G orb i j (M i j)` whenever `M` is a valid row orbit matrix. -/
noncomputable def orbitIndividualEquivBits (G : Type*) {V : Type*} [Fintype V] [Group G]
    [MulAction G V] {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    {M : Matrix (Fin b) (Fin b) ℕ} {v k t l μ : ℕ}
    (hM : Digraph.IsRowOrbitMatrix M (fun i ↦ (Digraph.orbitSet G V (orb i)).ncard) v k t l μ) :
    OrbitIndividual G orb k M ≃ ∀ i j : Fin b, OrbitBit G orb i j (M i j) where
  toFun := extractOrbitBit
  invFun bits :=
    let D : Digraph V := { Adj := fun x y ↦ ∃ i j : Fin b, (x, y) ∈ (bits i j).rel }
    have hloop : D.IsLoopless := fun x ⟨i, j, hxx⟩ ↦ (bits i j).irrefl_of_eq
      ((orbitIdx_of_mem orb ((bits i j).support_left x x hxx)).symm.trans
        (orbitIdx_of_mem orb ((bits i j).support_right x x hxx))) x hxx
    have hAut : D.IsAutAction G V := fun g x y ↦
      exists_congr fun i ↦ exists_congr fun j ↦ (bits i j).smul_iff g x y
    have hrow : ∀ i j : Fin b, Digraph.rowOrbitMatrix G D (orb i) (orb j) = M i j := fun i j ↦ by
      let x := (Digraph.orbitSet_nonempty G V (orb i)).some
      have hx := (Digraph.orbitSet_nonempty G V (orb i)).some_mem
      have hset : D.outNeighborSet x ∩ Digraph.orbitSet G V (orb j) =
          {y ∈ Digraph.orbitSet G V (orb j) | (x, y) ∈ (bits i j).rel} := by
        ext y; simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Set.mem_sep_iff, D]
        refine ⟨fun ⟨⟨i', j', hrel⟩, hy⟩ ↦ ?_, fun ⟨hy, hrel⟩ ↦ ⟨⟨i, j, hrel⟩, hy⟩⟩
        obtain rfl := (orbitIdx_of_mem orb hx).symm.trans
          (orbitIdx_of_mem orb ((bits i' j').support_left x y hrel))
        obtain rfl := (orbitIdx_of_mem orb hy).symm.trans
          (orbitIdx_of_mem orb ((bits i j').support_right x y hrel))
        exact ⟨hy, hrel⟩
      rw [Digraph.rowOrbitMatrix_apply_some, hset]; exact (bits i j).row_ncard x hx
    OrbitIndividual.ofRowOrbitMatrix orb hM D hloop hAut hrow
  left_inv P := by
    ext x y
    change (∃ i j : Fin b,
      x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb j) ∧
      P.digraph.Adj x y) ↔ P.digraph.Adj x y
    exact ⟨fun ⟨_, _, _, _, hadj⟩ ↦ hadj, fun hadj ↦ ⟨orb.symm (Quotient.mk'' x),
      orb.symm (Quotient.mk'' y), by simp [Digraph.mem_orbitSet_iff],
      by simp [Digraph.mem_orbitSet_iff], hadj⟩⟩
  right_inv bits := by
    funext i j; ext p; rcases p with ⟨x, y⟩
    change (x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb j) ∧
      ∃ i' j' : Fin b, (x, y) ∈ (bits i' j').rel) ↔ (x, y) ∈ (bits i j).rel
    refine ⟨fun ⟨hx, hy, i', j', hrel⟩ ↦ ?_,
      fun hrel ↦ ⟨(bits i j).support_left x y hrel, (bits i j).support_right x y hrel, i, j, hrel⟩⟩
    obtain rfl : i = i' :=
      (orbitIdx_of_mem orb hx).symm.trans (orbitIdx_of_mem orb ((bits i' j').support_left x y hrel))
    obtain rfl : j = j' :=
      (orbitIdx_of_mem orb hy).symm.trans (orbitIdx_of_mem orb ((bits i j').support_right x y hrel))
    exact hrel

end IndividualsGenesAndBits

/-! ### 2. Fitness Function and DSRG Characterization -/

section FitnessAndCharacterization

/-- Number of directed 2-walks from `x` to `y` in `D`. -/
@[expose] noncomputable def twoWalkCount {V : Type*} (D : Digraph V) (x y : V) : ℕ :=
  (D.outNeighborSet x ∩ D.inNeighborSet y).ncard

/-- Definitional unfolding of `twoWalkCount`. -/
lemma twoWalkCount_def {V : Type*} (D : Digraph V) (x y : V) :
    twoWalkCount D x y = (D.outNeighborSet x ∩ D.inNeighborSet y).ncard := rfl

/-- Entry `(x, y)` of `(D.adjMatrix ℕ * D.adjMatrix ℕ)` equals `twoWalkCount D x y`. -/
theorem twoWalkCount_eq_adjMatrix_mul {V : Type*} [Fintype V] (D : Digraph V) (x y : V) :
    twoWalkCount D x y = (D.adjMatrix ℕ * D.adjMatrix ℕ) x y :=
  (Digraph.adjMatrix_mul_adjMatrix_apply D ℕ x y).symm

/-- Decidable `Finset.filter`-cardinality formula for `twoWalkCount`. -/
theorem twoWalkCount_eq_card_filter {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (x y : V) :
    twoWalkCount D x y = #{z : V | D.Adj x z ∧ D.Adj z y} := by
  rw [twoWalkCount_def, ← Set.ncard_coe_finset]; congr 1; ext z; simp

/-- Genetic algorithm fitness function of `D` with respect to DSRG parameters `(t, l, μ)`. -/
@[expose] noncomputable def fitness {V : Type*} [Fintype V] (D : Digraph V) (t l μ : ℕ) : ℕ := by
  classical
  exact ∑ x : V, ∑ y : V, if x = y then min (twoWalkCount D x y) t
    else if D.Adj x y then min (twoWalkCount D x y) l else min (twoWalkCount D x y) μ

/-- Decidable evaluation form of `fitness`. -/
theorem fitness_def {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (t l μ : ℕ) :
    fitness D t l μ = ∑ x : V, ∑ y : V,
      if x = y then min (twoWalkCount D x y) t
      else if D.Adj x y then min (twoWalkCount D x y) l
      else min (twoWalkCount D x y) μ := by
  classical
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y <;> [simp [hxy]; by_cases hadj : D.Adj x y <;> simp [hxy, hadj]]

/-- Target fitness value `v * t + v * k * l + v * (v - k - 1) * μ` for a `(v, k, t, l, μ)`-DSRG.
-/
@[expose] def targetFitness (v k t l μ : ℕ) : ℕ := v * t + v * k * l + v * (v - k - 1) * μ

/-- Definitional unfolding of `targetFitness`. -/
lemma targetFitness_def (v k t l μ : ℕ) :
    targetFitness v k t l μ = v * t + v * k * l + v * (v - k - 1) * μ := rfl

private lemma sum_ideal_fitness_eq {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {v k : ℕ} (hcard : Fintype.card V = v)
    (hloop : D.IsLoopless) (hreg : D.IsRegularOfDegree k) (t l μ : ℕ) :
    (∑ x : V, ∑ y : V, if x = y then t else if D.Adj x y then l else μ) =
      targetFitness v k t l μ := by
  have hrow : ∀ x : V, (∑ y : V, if x = y then t else if D.Adj x y then l else μ) =
      t + k * l + (v - k - 1) * μ := fun x ↦ by
    let Sdiag : Finset V := {x}; let Sadj := Finset.univ.filter (D.Adj x)
    let Snon := Finset.univ.filter fun y : V ↦ x ≠ y ∧ ¬ D.Adj x y
    have hdisj1 : Disjoint Sdiag Sadj := Finset.disjoint_singleton_left.mpr
      fun hx ↦ hloop.not_adj_self x (Finset.mem_filter.mp hx).2
    have hdisj2 : Disjoint (Sdiag ∪ Sadj) Snon := by
      rw [Finset.disjoint_left]; intro y hy1 hy2; rcases Finset.mem_union.mp hy1 with hy1 | hy1
      · exact (Finset.mem_filter.mp hy2).2.1 (Finset.mem_singleton.mp hy1).symm
      · exact (Finset.mem_filter.mp hy2).2.2 (Finset.mem_filter.mp hy1).2
    have hunion : (Sdiag ∪ Sadj) ∪ Snon = (Finset.univ : Finset V) := by
      ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true, Sdiag, Sadj, Snon]
      by_cases hyx : y = x <;>
        [exact Or.inl (Or.inl hyx); by_cases hadj : D.Adj x y <;> simp [Ne.symm hyx, hadj]]
    have hSadj_card : Sadj.card = k := by rw [← D.outDegree_eq_card_filter x, hreg.outDegree_eq x]
    have hcard_sum : 1 + k + Snon.card = v := by
      have h := congrArg Finset.card hunion
      rwa [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_singleton, hSadj_card, Finset.card_univ, hcard] at h
    have hSnon_card : Snon.card = v - k - 1 := by omega
    let g : V → ℕ := fun y ↦ if x = y then t else if D.Adj x y then l else μ
    have h1 : ∑ y ∈ Sdiag, g y = t := by simp [g, Sdiag]
    have h2 : ∑ y ∈ Sadj, g y = k * l := by rw [Finset.sum_congr rfl (g := fun _ ↦ l) fun y hy ↦
      by have hadj := (Finset.mem_filter.mp hy).2; simp [g, hloop.ne_of_adj hadj, hadj],
      Finset.sum_const, smul_eq_mul, hSadj_card]
    have h3 : ∑ y ∈ Snon, g y = (v - k - 1) * μ := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ μ) fun y hy ↦ by
        obtain ⟨hne, hna⟩ := (Finset.mem_filter.mp hy).2; simp [g, hne, hna],
        Finset.sum_const, smul_eq_mul, hSnon_card]
    change ∑ y : V, g y = t + k * l + (v - k - 1) * μ; rw [← hunion,
      Finset.sum_union hdisj2, Finset.sum_union hdisj1, h1, h2, h3]
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_const, Finset.card_univ, hcard,
    smul_eq_mul, targetFitness_def]; ring

/-- For any loopless `k`-regular digraph `D` on `v` vertices, `fitness D t l μ` is bounded above
by `targetFitness v k t l μ`. -/
theorem fitness_le_targetFitness {V : Type*} [Fintype V] {D : Digraph V} {v k : ℕ}
    (hcard : Fintype.card V = v) (hloop : D.IsLoopless) (hreg : D.IsRegularOfDegree k)
    (t l μ : ℕ) : fitness D t l μ ≤ targetFitness v k t l μ := by
  classical
  rw [fitness_def, ← sum_ideal_fitness_eq hcard hloop hreg t l μ]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs <;> exact Nat.min_le_right _ _

/-- For any `k`-regular digraph `D` on `v` vertices, the sum of all directed 2-walk counts
equals `v * k ^ 2`. -/
theorem sum_twoWalkCount_eq {V : Type*} [Fintype V] {D : Digraph V} {v k : ℕ}
    (hcard : Fintype.card V = v) (hreg : D.IsRegularOfDegree k) :
    ∑ x : V, ∑ y : V, twoWalkCount D x y = v * k ^ 2 := by
  simp_rw [twoWalkCount_eq_adjMatrix_mul, Matrix.mul_apply]
  calc ∑ x : V, ∑ y : V, ∑ z : V, D.adjMatrix ℕ x z * D.adjMatrix ℕ z y
      = ∑ x : V, ∑ z : V, ∑ y : V, D.adjMatrix ℕ x z * D.adjMatrix ℕ z y :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
    _ = ∑ z : V, ∑ x : V, ∑ y : V, D.adjMatrix ℕ x z * D.adjMatrix ℕ z y := Finset.sum_comm
    _ = ∑ z : V, (∑ x : V, D.adjMatrix ℕ x z) * (∑ y : V, D.adjMatrix ℕ z y) :=
        Finset.sum_congr rfl fun z _ ↦ by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ _ : V, k * k := Finset.sum_congr rfl fun z _ ↦ by
        rw [hreg.sum_adjMatrix_col ℕ z, hreg.sum_adjMatrix_row ℕ z]; simp
    _ = v * k ^ 2 := by rw [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, sq]

/-- **Main Fitness Characterization Theorem**: for a loopless `k`-regular digraph `D` on `v`
vertices satisfying the DSRG parameter identity `k ^ 2 = t + k * l + (v - k - 1) * μ`, `D` is a
`(v, k, t, l, μ)`-DSRG if and only if `fitness D t l μ = targetFitness v k t l μ`. -/
theorem isDSRGWith_iff_fitness_eq {V : Type*} [Fintype V] {D : Digraph V} {v k t l μ : ℕ}
    (hcard : Fintype.card V = v) (hloop : D.IsLoopless) (hreg : D.IsRegularOfDegree k)
    (hparam : k ^ 2 = t + k * l + (v - k - 1) * μ) :
    D.IsDSRGWith v k t l μ ↔ fitness D t l μ = targetFitness v k t l μ := by
  classical
  let f : V × V → ℕ := fun p ↦ if p.1 = p.2 then min (twoWalkCount D p.1 p.2) t
    else if D.Adj p.1 p.2 then min (twoWalkCount D p.1 p.2) l else min (twoWalkCount D p.1 p.2) μ
  let g : V × V → ℕ := fun p ↦ if p.1 = p.2 then t else if D.Adj p.1 p.2 then l else μ
  have hfit_eq : fitness D t l μ = ∑ p : V × V, f p := by rw [fitness_def, ← Fintype.sum_prod_type']
  have hideal_eq : (∑ p : V × V, g p) = targetFitness v k t l μ :=
    (Fintype.sum_prod_type g).trans (sum_ideal_fitness_eq hcard hloop hreg t l μ)
  have hwalk_eq : (∑ p : V × V, twoWalkCount D p.1 p.2) = targetFitness v k t l μ := by
    rw [Fintype.sum_prod_type', sum_twoWalkCount_eq hcard hreg, hparam, targetFitness_def]; ring
  have hle_g : ∀ p ∈ (Finset.univ : Finset (V × V)), f p ≤ g p := fun p _ ↦ by
    dsimp only [f, g]; split_ifs <;> exact Nat.min_le_right _ _
  have hle_w : ∀ p ∈ (Finset.univ : Finset (V × V)), f p ≤ twoWalkCount D p.1 p.2 := fun p _ ↦ by
    dsimp only [f]; split_ifs <;> exact Nat.min_le_left _ _
  refine ⟨fun hDSRG ↦ ?_, fun hfit ↦ ?_⟩
  · rw [hfit_eq, ← hideal_eq]; refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_; dsimp only [f, g]
    by_cases hxy : x = y
    · subst hxy; have h2 := hDSRG.ncard_inter_self x; rw [← twoWalkCount_def] at h2; simp [h2]
    · by_cases hadj : D.Adj x y
      · have h2 := hDSRG.ncard_inter_of_adj hadj
        rw [← twoWalkCount_def] at h2; simp [hxy, hadj, h2]
      · have h2 := hDSRG.ncard_inter_of_not_adj hxy hadj
        rw [← twoWalkCount_def] at h2; simp [hxy, hadj, h2]
  · have hwg : ∀ x y : V, twoWalkCount D x y = g (x, y) := fun x y ↦
      ((Finset.sum_eq_sum_iff_of_le hle_w).mp (hfit_eq ▸ hwalk_eq ▸ hfit) (x, y)
        (Finset.mem_univ _)).symm.trans ((Finset.sum_eq_sum_iff_of_le hle_g).mp
          (hfit_eq ▸ hideal_eq ▸ hfit) (x, y) (Finset.mem_univ _))
    refine ⟨hcard, hloop, hreg, fun x ↦ ?_, fun x y hxy hadj ↦ ?_, fun x y hxy hna ↦ ?_⟩
    · simpa [twoWalkCount_def, g] using hwg x x
    · simpa [twoWalkCount_def, g, hxy, hadj] using hwg x y
    · simpa [twoWalkCount_def, g, hxy, hna] using hwg x y

end FitnessAndCharacterization

/-! ### 3. Genetic Operators and GA Search Invariants -/

section GeneticOperatorsAndGA

/-- Single child produced by gene-level crossover between `P₁` and `P₂` along `mask`. -/
@[expose] noncomputable def crossoverHalf {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P₁ P₂ : OrbitIndividual G orb k M) (mask : Finset (Fin b)) : OrbitIndividual G orb k M :=
  let D : Digraph V := ⟨fun x y ↦ if orb.symm (Quotient.mk'' x) ∈ mask then P₁.digraph.Adj x y
    else P₂.digraph.Adj x y⟩
  have hAut : D.IsAutAction G V := fun g x y ↦ by
    dsimp only [D]; rw [Quotient.eq''.mpr (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)]
    split_ifs <;> [exact P₁.autAction g x y; exact P₂.autAction g x y]
  have hrow : ∀ i j : Fin b, Digraph.rowOrbitMatrix G D (orb i) (orb j) = M i j := fun i j ↦ by
    let x := (Digraph.orbitSet_nonempty G V (orb i)).some
    have hx : x ∈ Digraph.orbitSet G V (orb i) := (Digraph.orbitSet_nonempty G V (orb i)).some_mem
    rw [Digraph.rowOrbitMatrix_apply_some]
    by_cases him : i ∈ mask
    · have hset : D.outNeighborSet x ∩ Digraph.orbitSet G V (orb j) =
          P₁.digraph.outNeighborSet x ∩ Digraph.orbitSet G V (orb j) := by
        ext y; simp [D, orbitIdx_of_mem orb hx, him]
      rw [hset, ← P₁.autAction.rowOrbitMatrix_apply hx (orb j), P₁.rowOrbitEq]
    · have hset : D.outNeighborSet x ∩ Digraph.orbitSet G V (orb j) =
          P₂.digraph.outNeighborSet x ∩ Digraph.orbitSet G V (orb j) := by
        ext y; simp [D, orbitIdx_of_mem orb hx, him]
      rw [hset, ← P₂.autAction.rowOrbitMatrix_apply hx (orb j), P₂.rowOrbitEq]
  { digraph := D, regular := isRegularOfDegree_of_individual P₁ hAut hrow
    autAction := hAut, rowOrbitEq := hrow, loopless := fun x hxx ↦ by
      dsimp only [D] at hxx; split_ifs at hxx
      · exact P₁.loopless x hxx
      · exact P₂.loopless x hxx }

/-- Gene-level crossover operator: given parents `P₁, P₂` and a gene mask `mask : Finset (Fin b)`,
produces two children taking genes `i ∈ mask` from `P₁` and `i ∉ mask` from `P₂`, and vice
versa. -/
@[expose] noncomputable def crossover {G : Type*} {V : Type*} [Fintype V] [Group G]
    [MulAction G V] {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ}
    {M : Matrix (Fin b) (Fin b) ℕ} (P₁ P₂ : OrbitIndividual G orb k M) (mask : Finset (Fin b)) :
    OrbitIndividual G orb k M × OrbitIndividual G orb k M :=
  (crossoverHalf P₁ P₂ mask, crossoverHalf P₂ P₁ mask)

/-- For `i ∈ mask` and `x` in orbit `i`, the first child of `crossover P₁ P₂ mask` inherits
out-adjacency from `P₁`. -/
theorem crossover_fst_adj_mem {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P₁ P₂ : OrbitIndividual G orb k M) (mask : Finset (Fin b))
    {i : Fin b} (hi : i ∈ mask) {x : V} (hx : x ∈ Digraph.orbitSet G V (orb i)) (y : V) :
    (crossover P₁ P₂ mask).1.digraph.Adj x y ↔ P₁.digraph.Adj x y := by
  simp [crossover, crossoverHalf, orbitIdx_of_mem orb hx, hi]

/-- For `i ∉ mask` and `x` in orbit `i`, the first child of `crossover P₁ P₂ mask` inherits
out-adjacency from `P₂`. -/
theorem crossover_fst_adj_notMem {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P₁ P₂ : OrbitIndividual G orb k M) (mask : Finset (Fin b))
    {i : Fin b} (hi : i ∉ mask) {x : V} (hx : x ∈ Digraph.orbitSet G V (orb i)) (y : V) :
    (crossover P₁ P₂ mask).1.digraph.Adj x y ↔ P₂.digraph.Adj x y := by
  simp [crossover, crossoverHalf, orbitIdx_of_mem orb hx, hi]

/-- Swapping the parents in `crossover` swaps the two children. -/
theorem crossover_symm {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P₁ P₂ : OrbitIndividual G orb k M) (mask : Finset (Fin b)) :
    (crossover P₁ P₂ mask).swap = crossover P₂ P₁ mask := rfl

/-- Crossover with an empty mask returns the second parent as the first child. -/
@[simp] theorem crossoverHalf_empty {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P₁ P₂ : OrbitIndividual G orb k M) : crossoverHalf P₁ P₂ ∅ = P₂ := by
  ext x y; simp [crossoverHalf]

/-- Crossover with an empty mask swaps the two parents `(P₂, P₁)`. -/
@[simp] theorem crossover_empty {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P₁ P₂ : OrbitIndividual G orb k M) : crossover P₁ P₂ ∅ = (P₂, P₁) := by simp [crossover]

/-- Bit-level mutation operator: replaces bit `(i, j)` of individual `P` with `B'`, preserving
all `OrbitIndividual` invariants. -/
@[expose] noncomputable def mutateBit {G : Type*} {V : Type*} [Fintype V] [Group G]
    [MulAction G V] {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ}
    {M : Matrix (Fin b) (Fin b) ℕ} (P : OrbitIndividual G orb k M) (i j : Fin b)
    (B' : OrbitBit G orb i j (M i j)) : OrbitIndividual G orb k M :=
  let D : Digraph V := ⟨fun x y ↦ if orb.symm (Quotient.mk'' x) = i ∧
    orb.symm (Quotient.mk'' y) = j then (x, y) ∈ B'.rel else P.digraph.Adj x y⟩
  have hAut : D.IsAutAction G V := fun g x y ↦ by
    dsimp only [D]
    rw [Quotient.eq''.mpr (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩),
      Quotient.eq''.mpr (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)]
    split_ifs <;> [exact B'.smul_iff g x y; exact P.autAction g x y]
  have hrow : ∀ i' j' : Fin b, Digraph.rowOrbitMatrix G D (orb i') (orb j') = M i' j' := by
    intro i' j'
    let x := (Digraph.orbitSet_nonempty G V (orb i')).some
    have hx := (Digraph.orbitSet_nonempty G V (orb i')).some_mem
    rw [Digraph.rowOrbitMatrix_apply_some]
    by_cases hij : i' = i ∧ j' = j
    · rcases hij with ⟨hi_eq, hj_eq⟩
      have hset : D.outNeighborSet x ∩ Digraph.orbitSet G V (orb j') =
          {y ∈ Digraph.orbitSet G V (orb j') | (x, y) ∈ B'.rel} := by
        ext y; simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, Set.mem_sep_iff, D]
        refine ⟨fun ⟨hadj, hy⟩ ↦ ?_, fun ⟨hy, hrel⟩ ↦ ⟨?_, hy⟩⟩
        · rw [orbitIdx_of_mem orb hx, orbitIdx_of_mem orb hy, hi_eq, hj_eq] at hadj
          simp only [and_self, ↓reduceIte] at hadj; exact ⟨hy, hadj⟩
        · rw [orbitIdx_of_mem orb hx, orbitIdx_of_mem orb hy, hi_eq, hj_eq]
          simp only [and_self, ↓reduceIte]; exact hrel
      rw [hset]; subst hi_eq hj_eq; exact B'.row_ncard x hx
    · have hset : D.outNeighborSet x ∩ Digraph.orbitSet G V (orb j') =
          P.digraph.outNeighborSet x ∩ Digraph.orbitSet G V (orb j') := by
        ext y; simp only [Set.mem_inter_iff, Digraph.mem_outNeighborSet_iff, D]
        exact and_congr_left fun hy ↦ by
          rw [orbitIdx_of_mem orb hx, orbitIdx_of_mem orb hy]; simp [hij]
      rw [hset, ← P.autAction.rowOrbitMatrix_apply hx (orb j'), P.rowOrbitEq i' j']
  { digraph := D, regular := isRegularOfDegree_of_individual P hAut hrow, autAction := hAut
    rowOrbitEq := hrow, loopless := fun x hxx ↦ by
      dsimp only [D] at hxx; split_ifs at hxx with hij
      · exact B'.irrefl_of_eq (hij.1.symm.trans hij.2) x hxx
      · exact P.loopless x hxx }

/-- Inside block `(i, j)`, `mutateBit P i j B'` agrees with `B'.rel`. -/
theorem mutateBit_adj_eq_of_mem {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P : OrbitIndividual G orb k M) {i j : Fin b} (B' : OrbitBit G orb i j (M i j)) {x y : V}
    (hx : x ∈ Digraph.orbitSet G V (orb i)) (hy : y ∈ Digraph.orbitSet G V (orb j)) :
    (mutateBit P i j B').digraph.Adj x y ↔ (x, y) ∈ B'.rel := by
  change (if orb.symm (Quotient.mk'' x) = i ∧ orb.symm (Quotient.mk'' y) = j
    then (x, y) ∈ B'.rel else P.digraph.Adj x y) ↔ (x, y) ∈ B'.rel
  rw [orbitIdx_of_mem orb hx, orbitIdx_of_mem orb hy]; simp

/-- Outside block `(i, j)`, `mutateBit P i j B'` preserves the adjacency of `P`. -/
theorem mutateBit_adj_eq_of_not_mem {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P : OrbitIndividual G orb k M) {i j i' j' : Fin b} (hne : ¬ (i' = i ∧ j' = j))
    (B' : OrbitBit G orb i j (M i j)) {x y : V}
    (hx : x ∈ Digraph.orbitSet G V (orb i')) (hy : y ∈ Digraph.orbitSet G V (orb j')) :
    (mutateBit P i j B').digraph.Adj x y ↔ P.digraph.Adj x y := by
  change (if orb.symm (Quotient.mk'' x) = i ∧ orb.symm (Quotient.mk'' y) = j
    then (x, y) ∈ B'.rel else P.digraph.Adj x y) ↔ P.digraph.Adj x y
  rw [orbitIdx_of_mem orb hx, orbitIdx_of_mem orb hy]; simp [hne]

/-- Mutating a fixed bit leaves any individual `P` unchanged. -/
theorem mutateBit_eq_of_isFixedBit {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P : OrbitIndividual G orb k M) {i j : Fin b} (hfix : IsFixedBit G orb i j (M i j))
    (B' : OrbitBit G orb i j (M i j)) : mutateBit P i j B' = P := by
  have hBeq : B' = extractOrbitBit P i j :=
    @Subsingleton.elim _ ((isFixedBit_iff G orb i j (M i j)).mp hfix).2 _ _; ext x y
  change (if orb.symm (Quotient.mk'' x) = i ∧ orb.symm (Quotient.mk'' y) = j
    then (x, y) ∈ B'.rel else P.digraph.Adj x y) ↔ P.digraph.Adj x y
  split_ifs with hij
  · have hx : x ∈ Digraph.orbitSet G V (orb i) := by
      rw [Digraph.mem_orbitSet_iff, ← hij.1, orb.apply_symm_apply]
    have hy : y ∈ Digraph.orbitSet G V (orb j) := by
      rw [Digraph.mem_orbitSet_iff, ← hij.2, orb.apply_symm_apply]
    rw [hBeq]
    change (x ∈ Digraph.orbitSet G V (orb i) ∧ y ∈ Digraph.orbitSet G V (orb j) ∧
      P.digraph.Adj x y) ↔ P.digraph.Adj x y
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, hy, h⟩⟩
  · rfl

/-- Hyperparameter configuration for the orbit-matrix genetic algorithm. -/
@[ext] structure GAConfig where
  /-- Number of individuals in the population. -/ popSize : ℕ
  /-- Maximum number of generations per reset cycle. -/ maxGenerations : ℕ
  /-- Mutation probability percentage (`0..100`). -/ mutationPercent : ℕ
  /-- Crossover probability percentage (`0..100`). -/ crossoverPercent : ℕ
  /-- Number of genes exchanged during crossover. -/ nrGenesForCrossover : ℕ
  /-- Number of bits altered per mutation step. -/ nrBitsForMutation : ℕ
  /-- Stagnation generation threshold for partial reset. -/ maxStagnationRepeats : ℕ
  /-- Maximum number of partial resets per cycle. -/ maxPartialResets : ℕ
  /-- Maximum number of complete resets. -/ maxCompleteResets : ℕ
  /-- Percentage of elite individuals kept on partial reset. -/ startingPercentage : ℕ
  deriving DecidableEq, Repr

/-- Optimal genetic algorithm hyperparameters reported in the paper: population size `100`,
maximum `100_000` generations, `100%` mutation and crossover rates, `1`-gene crossover,
`1`-bit mutation, stagnation limit `100`, up to `10` partial resets and `100` complete resets,
and `10%` starting retention on partial resets. -/
@[expose] def defaultGAConfig : GAConfig :=
  { popSize := 100, maxGenerations := 100_000, mutationPercent := 100, crossoverPercent := 100
    nrGenesForCrossover := 1, nrBitsForMutation := 1, maxStagnationRepeats := 100
    maxPartialResets := 10, maxCompleteResets := 100, startingPercentage := 10 }

/-- The optimal population size `100` is divisible by `4`, as required for 4-tournament
selection. -/
theorem four_dvd_defaultGAConfig_popSize : 4 ∣ defaultGAConfig.popSize := by decide

/-- The optimal population size in `defaultGAConfig` is `100`. -/
@[simp] theorem defaultGAConfig_popSize : defaultGAConfig.popSize = 100 := rfl

/-- State of the orbit-matrix genetic algorithm search. -/
@[ext] structure GAState (G : Type*) {V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V)
    (k : ℕ) (M : Matrix (Fin b) (Fin b) ℕ) where
  /-- Current population of individuals. -/ population : List (OrbitIndividual G orb k M)
  /-- Retained elite starting population. -/ startingPopulation : List (OrbitIndividual G orb k M)
  /-- Current generation counter. -/ generation : ℕ
  /-- Highest fitness observed in the current run. -/ bestFitness : ℕ
  /-- Consecutive generations without fitness improvement. -/ stagnationRepeats : ℕ
  /-- Number of partial resets performed. -/ partialResets : ℕ
  /-- Number of complete resets performed. -/ completeResets : ℕ

/-- Maximum fitness across a population of `OrbitIndividual`s. -/
@[expose] noncomputable def bestFitnessOf {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (pop : List (OrbitIndividual G orb k M)) : ℕ :=
  (pop.map fun P ↦ fitness P.digraph t l μ).foldr max 0

private lemma le_foldr_max (a : ℕ) : ∀ (L : List ℕ), a ∈ L → a ≤ L.foldr max 0
  | [], h => absurd h List.not_mem_nil
  | _ :: xs, h => by
    simp only [List.foldr_cons]; rcases List.mem_cons.mp h with rfl | hxs
    · exact le_max_left _ _
    · exact (le_foldr_max a xs hxs).trans (le_max_right _ _)

private lemma exists_mem_foldr_max : ∀ (L : List ℕ), L ≠ [] → L.foldr max 0 ∈ L
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: xs, _ => by
    have ih := exists_mem_foldr_max (y :: xs) (List.cons_ne_nil _ _)
    change max x ((y :: xs).foldr max 0) ∈ x :: y :: xs
    rcases le_total x ((y :: xs).foldr max 0) with hle | hle
    · rw [max_eq_right hle]; exact List.mem_cons_of_mem x ih
    · rw [max_eq_left hle]; exact List.mem_cons_self

/-- Every individual in a population has fitness bounded by `bestFitnessOf`. -/
theorem fitness_le_bestFitnessOf {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) {pop : List (OrbitIndividual G orb k M)} {P : OrbitIndividual G orb k M}
    (hP : P ∈ pop) : fitness P.digraph t l μ ≤ bestFitnessOf t l μ pop :=
  le_foldr_max _ _ (List.mem_map.mpr ⟨P, hP, rfl⟩)

/-- Any nonempty population contains an individual attaining `bestFitnessOf`. -/
theorem exists_mem_fitness_eq_bestFitnessOf {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) {pop : List (OrbitIndividual G orb k M)} (hne : pop ≠ []) :
    ∃ P ∈ pop, fitness P.digraph t l μ = bestFitnessOf t l μ pop := by
  obtain ⟨P, hP, hfit⟩ := List.mem_map.mp (exists_mem_foldr_max
    (pop.map fun P ↦ fitness P.digraph t l μ) (mt List.map_eq_nil_iff.mp hne))
  exact ⟨P, hP, hfit⟩

/-- Sequential application of bit mutations to an `OrbitIndividual`. -/
@[expose] noncomputable def applyBitMutations {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P : OrbitIndividual G orb k M)
    (muts : List (Σ i j : Fin b, OrbitBit G orb i j (M i j))) : OrbitIndividual G orb k M :=
  muts.foldl (fun acc m ↦ mutateBit acc m.1 m.2.1 m.2.2) P

/-- Applying an empty mutation list leaves an individual unchanged. -/
@[simp] theorem applyBitMutations_nil {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P : OrbitIndividual G orb k M) : applyBitMutations P [] = P := rfl

/-- Applying a singleton mutation list performs a single `mutateBit`. -/
@[simp] theorem applyBitMutations_singleton {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (P : OrbitIndividual G orb k M) (m : Σ i j : Fin b, OrbitBit G orb i j (M i j)) :
    applyBitMutations P [m] = mutateBit P m.1 m.2.1 m.2.2 := rfl

/-- Auxiliary argmax scan over a list of `Fin 4` tournament indices. -/
@[expose] def bestIndexAux (score : Fin 4 → ℕ) : List (Fin 4) → Fin 4 → Fin 4
  | [], best => best
  | i :: rest, best =>
    if score best < score i then bestIndexAux score rest i else bestIndexAux score rest best

private lemma le_score_bestIndexAux (score : Fin 4 → ℕ) :
    ∀ (l : List (Fin 4)) (best x : Fin 4),
      x ∈ best :: l → score x ≤ score (bestIndexAux score l best)
  | [], best, x, hx => by rw [List.mem_singleton.mp hx]; exact le_rfl
  | i :: rest, best, x, hx => by
    dsimp only [bestIndexAux]; split_ifs with hlt
    · rcases List.mem_cons.mp hx with hxb | hx'
      · rw [hxb]; exact hlt.le.trans (le_score_bestIndexAux score rest i i List.mem_cons_self)
      · exact le_score_bestIndexAux score rest i x hx'
    · rcases List.mem_cons.mp hx with hxb | hx'
      · rw [hxb]; exact le_score_bestIndexAux score rest best best List.mem_cons_self
      · rcases List.mem_cons.mp hx' with hxi | hx''
        · rw [hxi]; exact (not_lt.mp hlt).trans
            (le_score_bestIndexAux score rest best best List.mem_cons_self)
        · exact le_score_bestIndexAux score rest best x (List.mem_cons_of_mem best hx'')

/-- Selects the two highest-scoring distinct indices among four tournament individuals. -/
@[expose] def bestTwoIndices (score : Fin 4 → ℕ) : Fin 4 × Fin 4 :=
  let i₁ := bestIndexAux score [1, 2, 3] 0
  let fallback : Fin 4 := if i₁ = 0 then 1 else 0
  (i₁, bestIndexAux score (([0, 1, 2, 3] : List (Fin 4)).filter fun idx ↦ decide (idx ≠ i₁))
    fallback)

private lemma bestIndexAux_const (c : ℕ) :
    ∀ (l : List (Fin 4)) (a : Fin 4), bestIndexAux (fun _ ↦ c) l a = a
  | [], _ => rfl
  | _ :: rest, a => by simp [bestIndexAux, bestIndexAux_const c rest a]

/-- On a constant score function, `bestTwoIndices` selects `(0, 1)`. -/
@[simp] theorem bestTwoIndices_const (c : ℕ) : bestTwoIndices (fun _ : Fin 4 ↦ c) = (0, 1) := by
  unfold bestTwoIndices; rw [bestIndexAux_const]; dsimp only; rw [bestIndexAux_const]; decide

private lemma bestTwoIndices_fst_max (score : Fin 4 → ℕ) (j : Fin 4) :
    score j ≤ score (bestTwoIndices score).1 :=
  le_score_bestIndexAux score [1, 2, 3] 0 j (by fin_cases j <;> decide)

/-- List of bit mutations applied during a single 4-tournament step. -/
abbrev StepMutationList {G V : Type*} [Group G] [MulAction G V]
    {b : ℕ} (orb : Fin b ≃ MulAction.orbitRel.Quotient G V) (M : Matrix (Fin b) (Fin b) ℕ) :=
  List (Σ i j : Fin b, OrbitBit G orb i j (M i j))

/-- Single 4-tournament step (`WorkOnFour`): selects the two highest-fitness parents among four
individuals, applies diversity mutation if identical, performs gene crossover with `mask`,
mutates both children, and replaces the two lower-fitness individuals. -/
@[expose] noncomputable def tournamentFourStep {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (quad : Fin 4 → OrbitIndividual G orb k M)
    (parentMut : StepMutationList orb M) (mask : Finset (Fin b))
    (childMut₁ childMut₂ : StepMutationList orb M) : Fin 4 → OrbitIndividual G orb k M := by
  classical
  let p := bestTwoIndices fun idx ↦ fitness (quad idx).digraph t l μ
  let P₁ := quad p.1; let P₂ := quad p.2
  let children := crossover P₁ (if P₁ = P₂ then applyBitMutations P₂ parentMut else P₂) mask
  let C₁ := applyBitMutations children.1 childMut₁; let C₂ := applyBitMutations children.2 childMut₂
  let worsts := ([0, 1, 2, 3] : List (Fin 4)).filter fun idx ↦ decide (idx ≠ p.1 ∧ idx ≠ p.2)
  exact fun idx ↦ if idx = p.1 then P₁ else if idx = p.2 then P₂
    else if idx = worsts.headD 0 then C₁ else C₂

/-- Evaluation of slot `2` in `tournamentFourStep` on a uniform quadruple `![P, P, P, P]`. -/
theorem tournamentFourStep_const_two {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (P : OrbitIndividual G orb k M)
    (parentMut : StepMutationList orb M) (mask : Finset (Fin b))
    (childMut₁ childMut₂ : StepMutationList orb M) :
    tournamentFourStep t l μ ![P, P, P, P] parentMut mask childMut₁ childMut₂ 2 =
      applyBitMutations (crossover P (applyBitMutations P parentMut) mask).1 childMut₁ := by
  classical
  dsimp only [tournamentFourStep]
  have hfn : (fun idx : Fin 4 ↦ fitness (![P, P, P, P] idx).digraph t l μ) =
      (fun _ ↦ fitness P.digraph t l μ) := by ext idx; fin_cases idx <;> rfl
  rw [hfn, bestTwoIndices_const]; dsimp only
  have hw : (([0, 1, 2, 3] : List (Fin 4)).filter
      fun idx ↦ decide (idx ≠ 0 ∧ idx ≠ 1)).headD 0 = 2 := by decide
  rw [show (![P, P, P, P] (0 : Fin 4)) = P from rfl, show (![P, P, P, P] (1 : Fin 4)) = P from rfl,
    hw, ite_eq_right_of_eq_false _ _ (show ((2 : Fin 4) = 0) = False by decide),
    ite_eq_right_of_eq_false _ _ (show ((2 : Fin 4) = 1) = False by decide),
    ite_eq_left_of_eq_true _ _ (show ((2 : Fin 4) = 2) = True by decide),
    ite_eq_left_of_eq_true _ _ (eq_true (rfl : P = P))]

private lemma tournamentFourStep_preserves_best {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (quad : Fin 4 → OrbitIndividual G orb k M)
    (parentMut : StepMutationList orb M) (mask : Finset (Fin b))
    (childMut₁ childMut₂ : StepMutationList orb M) :
    let quad' := tournamentFourStep t l μ quad parentMut mask childMut₁ childMut₂
    let p := bestTwoIndices (fun idx ↦ fitness (quad idx).digraph t l μ)
    quad' p.1 = quad p.1 := by classical simp [tournamentFourStep]

/-- Applies 4-tournament updates across consecutive groups of four individuals in a population. -/
@[expose] noncomputable def workOnPopulation {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M) (idx : ℕ) :
    List (OrbitIndividual G orb k M) → List (OrbitIndividual G orb k M)
  | a₀ :: a₁ :: a₂ :: a₃ :: rest =>
    let p := stepParams idx
    let q := tournamentFourStep t l μ ![a₀, a₁, a₂, a₃] p.1 p.2.1 p.2.2.1 p.2.2.2
    [q 0, q 1, q 2, q 3] ++ workOnPopulation t l μ stepParams (idx + 1) rest
  | rest => rest

/-- Unfolding lemma for `workOnPopulation` on a list of at least four individuals. -/
theorem workOnPopulation_cons_four {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M) (idx : ℕ)
    (a₀ a₁ a₂ a₃ : OrbitIndividual G orb k M) (rest : List (OrbitIndividual G orb k M)) :
    workOnPopulation t l μ stepParams idx (a₀ :: a₁ :: a₂ :: a₃ :: rest) =
      let p := stepParams idx
      let q := tournamentFourStep t l μ ![a₀, a₁, a₂, a₃] p.1 p.2.1 p.2.2.1 p.2.2.2
      [q 0, q 1, q 2, q 3] ++ workOnPopulation t l μ stepParams (idx + 1) rest := rfl

private lemma workOnPopulation_length {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M) :
    ∀ (idx : ℕ) (pop : List (OrbitIndividual G orb k M)),
      (workOnPopulation t l μ stepParams idx pop).length = pop.length
  | idx, a₀ :: a₁ :: a₂ :: a₃ :: rest => by
    simp [workOnPopulation, workOnPopulation_length t l μ stepParams (idx + 1) rest]
  | _, [] => rfl | _, [_] => rfl | _, [_, _] => rfl | _, [_, _, _] => rfl

private lemma bestFitnessOf_append {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (L₁ L₂ : List (OrbitIndividual G orb k M)) :
    bestFitnessOf t l μ (L₁ ++ L₂) = max (bestFitnessOf t l μ L₁) (bestFitnessOf t l μ L₂) := by
  induction L₁ with
  | nil => simp [bestFitnessOf]
  | cons x xs ih => simp only [bestFitnessOf, List.cons_append, List.map_cons, List.foldr_cons]
                      at ih ⊢; rw [ih, max_assoc]

private lemma workOnPopulation_bestFitness_le {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M) :
    ∀ (idx : ℕ) (pop : List (OrbitIndividual G orb k M)),
      bestFitnessOf t l μ pop ≤ bestFitnessOf t l μ (workOnPopulation t l μ stepParams idx pop)
  | idx, a₀ :: a₁ :: a₂ :: a₃ :: rest => by
    let quad : Fin 4 → OrbitIndividual G orb k M := ![a₀, a₁, a₂, a₃]; let params := stepParams idx
    let quad' := tournamentFourStep t l μ quad params.1 params.2.1 params.2.2.1 params.2.2.2
    let score : Fin 4 → ℕ := fun i ↦ fitness (quad i).digraph t l μ; let p := bestTwoIndices score
    have hp1 : fitness (quad p.1).digraph t l μ ≤
        bestFitnessOf t l μ [quad' 0, quad' 1, quad' 2, quad' 3] := by
      rw [← tournamentFourStep_preserves_best t l μ quad params.1 params.2.1
        params.2.2.1 params.2.2.2]
      refine fitness_le_bestFitnessOf t l μ ?_
      rcases hp : p.1 with ⟨val, hlt⟩; interval_cases val <;> simp [quad']
    have hhead : bestFitnessOf t l μ [a₀, a₁, a₂, a₃] ≤
        bestFitnessOf t l μ [quad' 0, quad' 1, quad' 2, quad' 3] := by
      simp only [bestFitnessOf, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      exact max_le ((bestTwoIndices_fst_max score 0).trans hp1)
        (max_le ((bestTwoIndices_fst_max score 1).trans hp1)
          (max_le ((bestTwoIndices_fst_max score 2).trans hp1)
            (max_le ((bestTwoIndices_fst_max score 3).trans hp1) (Nat.zero_le _))))
    have hcons : a₀ :: a₁ :: a₂ :: a₃ :: rest = [a₀, a₁, a₂, a₃] ++ rest := rfl
    rw [workOnPopulation, hcons, bestFitnessOf_append, bestFitnessOf_append]
    exact max_le_max hhead (workOnPopulation_bestFitness_le t l μ stepParams (idx + 1) rest)
  | _, [] => le_rfl | _, [_] => le_rfl | _, [_, _] => le_rfl | _, [_, _, _] => le_rfl

/-- Initial GA state constructed from an initial population `pop`. -/
@[expose] noncomputable def initialGAState {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (pop : List (OrbitIndividual G orb k M)) : GAState G orb k M :=
  { population := pop, startingPopulation := [], generation := 0, stagnationRepeats := 1
    bestFitness := bestFitnessOf t l μ pop, partialResets := 0, completeResets := 0 }

/-- Population and best-fitness accessors for `initialGAState`. -/
@[simp] theorem initialGAState_population {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (pop : List (OrbitIndividual G orb k M)) :
    (initialGAState t l μ pop).population = pop := rfl

@[simp] theorem initialGAState_bestFitness {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (pop : List (OrbitIndividual G orb k M)) :
    (initialGAState t l μ pop).bestFitness = bestFitnessOf t l μ pop := rfl

/-- Counter bounds for `initialGAState` against `defaultGAConfig`. -/
theorem initialGAState_counters_lt_default {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (pop : List (OrbitIndividual G orb k M)) :
    (initialGAState t l μ pop).generation < defaultGAConfig.maxGenerations ∧
      (initialGAState t l μ pop).stagnationRepeats < defaultGAConfig.maxStagnationRepeats ∧
      (initialGAState t l μ pop).partialResets < defaultGAConfig.maxPartialResets ∧
      (initialGAState t l μ pop).completeResets < defaultGAConfig.maxCompleteResets := by
  dsimp only [initialGAState, defaultGAConfig]; exact ⟨by decide, by decide, by decide, by decide⟩

/-- Single generation step: shuffles the population via `perm`, applies 4-tournament updates
across all groups of four, increments the generation counter, and updates `bestFitness` and
`stagnationRepeats`. -/
@[expose] noncomputable def generationStep {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (st : GAState G orb k M) (perm : Equiv.Perm (Fin st.population.length))
    (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M) : GAState G orb k M :=
  let shuffled := List.ofFn fun i : Fin st.population.length ↦ st.population[perm i]
  let pop' := workOnPopulation t l μ stepParams 0 shuffled; let fBest' := bestFitnessOf t l μ pop'
  { population := pop', startingPopulation := st.startingPopulation, generation := st.generation + 1
    bestFitness := max st.bestFitness fBest', partialResets := st.partialResets
    stagnationRepeats := if fBest' ≤ st.bestFitness then st.stagnationRepeats + 1 else 1
    completeResets := st.completeResets }

/-- Population produced by `generationStep`. -/
@[simp] theorem generationStep_population {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (st : GAState G orb k M) (perm : Equiv.Perm (Fin st.population.length))
    (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M) :
    (generationStep t l μ st perm stepParams).population = workOnPopulation t l μ stepParams 0
      (List.ofFn fun i : Fin st.population.length ↦ st.population[perm i]) := rfl

/-- `generationStep` preserves population size. -/
theorem generationStep_popLength {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (st : GAState G orb k M) (perm : Equiv.Perm (Fin st.population.length))
    (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M) :
    (generationStep t l μ st perm stepParams).population.length = st.population.length := by
  dsimp only [generationStep]; rw [workOnPopulation_length, List.length_ofFn]

/-- `generationStep` never decreases `bestFitness`, and `bestFitnessOf` never decreases along
`workOnPopulation`. -/
theorem generationStep_bestFitness_mono {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (st : GAState G orb k M) (perm : Equiv.Perm (Fin st.population.length))
    (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M) :
    st.bestFitness ≤ (generationStep t l μ st perm stepParams).bestFitness ∧
      bestFitnessOf t l μ (List.ofFn fun i : Fin st.population.length ↦ st.population[perm i]) ≤
      bestFitnessOf t l μ (generationStep t l μ st perm stepParams).population :=
  ⟨le_max_left _ _, workOnPopulation_bestFitness_le t l μ stepParams 0 _⟩

/-- Partial reset transition: retains a selected elite sublist `elitePrefix` of the current
population, replenishes with newly generated `OrbitIndividual`s, resets generation and stagnation
counters, and increments `partialResets`. -/
@[expose] noncomputable def partialResetStep {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (st : GAState G orb k M)
    (elitePrefix freshIndividuals : List (OrbitIndividual G orb k M)) : GAState G orb k M :=
  { population := elitePrefix ++ freshIndividuals, startingPopulation := elitePrefix
    generation := 0, stagnationRepeats := 1, completeResets := st.completeResets
    bestFitness := bestFitnessOf t l μ (elitePrefix ++ freshIndividuals)
    partialResets := st.partialResets + 1 }

/-- Complete reset transition: clears `startingPopulation`, initializes a fresh population of
`OrbitIndividual`s, resets generation and partial-reset counters, and increments `completeResets`.
-/
@[expose] noncomputable def completeResetStep {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (t l μ : ℕ) (st : GAState G orb k M) (freshPop : List (OrbitIndividual G orb k M)) :
    GAState G orb k M :=
  { population := freshPop, startingPopulation := [], generation := 0, stagnationRepeats := 1
    bestFitness := bestFitnessOf t l μ freshPop, partialResets := 0
    completeResets := st.completeResets + 1 }

/-- Diversity and novelty invariant for a single 4-tournament step (`WorkOnFour`): if the two
selected parents coincide, `parentMut` produces a distinct individual outside `pop`; and both
mutated children are outside `pop`. -/
@[expose] def TournamentFourValid {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (pop : List (OrbitIndividual G orb k M)) (t l μ : ℕ)
    (quad : Fin 4 → OrbitIndividual G orb k M) (parentMut : StepMutationList orb M)
    (mask : Finset (Fin b)) (childMut₁ childMut₂ : StepMutationList orb M) : Prop :=
  let p := bestTwoIndices fun idx ↦ fitness (quad idx).digraph t l μ
  let P₁ := quad p.1; let P₂ := quad p.2
  let P₂' := if P₁ = P₂ then applyBitMutations P₂ parentMut else P₂
  let children := crossover P₁ P₂' mask
  let C₁ := applyBitMutations children.1 childMut₁; let C₂ := applyBitMutations children.2 childMut₂
  (P₁ = P₂ → P₂' ≠ P₁ ∧ P₂' ∉ pop) ∧ C₁ ∉ pop ∧ C₂ ∉ pop

/-- Validity of all 4-tournament steps along a shuffled population relative to `pop`. -/
@[expose] def WorkOnPopValid {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (pop : List (OrbitIndividual G orb k M)) (t l μ : ℕ)
    (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
      StepMutationList orb M × StepMutationList orb M) :
    ℕ → List (OrbitIndividual G orb k M) → Prop
  | idx, a₀ :: a₁ :: a₂ :: a₃ :: rest =>
    let p := stepParams idx
    TournamentFourValid pop t l μ ![a₀, a₁, a₂, a₃] p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
      WorkOnPopValid pop t l μ stepParams (idx + 1) rest
  | _, _ => True

/-- Multi-step reachability relation for the orbit-matrix genetic algorithm under configuration
`cfg`, modeling the Section 5 generation loop (with `WorkOnFour` diversity/novelty guards),
partial resets (upon stagnation or generation limit, retaining top-ranked `startingPercentage`%
elites), and complete resets (upon reaching `maxPartialResets`). -/
inductive GAReachable {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (cfg : GAConfig) (v t l μ : ℕ) : GAState G orb k M → GAState G orb k M → Prop
  | refl (st : GAState G orb k M) : GAReachable cfg v t l μ st st
  | gen {st₀ st : GAState G orb k M} (hreach : GAReachable cfg v t l μ st₀ st)
      (hfit : st.bestFitness < targetFitness v k t l μ)
      (hgen : st.generation < cfg.maxGenerations)
      (hstag : st.stagnationRepeats < cfg.maxStagnationRepeats)
      (hpart : st.partialResets < cfg.maxPartialResets)
      (hcomp : st.completeResets < cfg.maxCompleteResets)
      (perm : Equiv.Perm (Fin st.population.length))
      (stepParams : ℕ → StepMutationList orb M × Finset (Fin b) ×
        StepMutationList orb M × StepMutationList orb M)
      (hvalid : WorkOnPopValid st.population t l μ stepParams 0
        (List.ofFn fun i : Fin st.population.length ↦ st.population[perm i])) :
      GAReachable cfg v t l μ st₀ (generationStep t l μ st perm stepParams)
  | partialReset {st₀ st : GAState G orb k M} (hreach : GAReachable cfg v t l μ st₀ st)
      (hfit : st.bestFitness < targetFitness v k t l μ)
      (hpart : st.partialResets < cfg.maxPartialResets)
      (hcomp : st.completeResets < cfg.maxCompleteResets)
      (htrig : st.stagnationRepeats = cfg.maxStagnationRepeats ∨
        st.generation = cfg.maxGenerations)
      (elitePrefix freshIndividuals : List (OrbitIndividual G orb k M))
      (helite_len : elitePrefix.length = (cfg.startingPercentage * cfg.popSize) / 100)
      (helite_rank : ∃ rest, List.Perm st.population (elitePrefix ++ rest) ∧
        ∀ P ∈ elitePrefix, ∀ Q ∈ rest, fitness Q.digraph t l μ ≤ fitness P.digraph t l μ)
      (hlen : elitePrefix.length + freshIndividuals.length = cfg.popSize) :
      GAReachable cfg v t l μ st₀ (partialResetStep t l μ st elitePrefix freshIndividuals)
  | completeReset {st₀ st : GAState G orb k M} (hreach : GAReachable cfg v t l μ st₀ st)
      (hfit : st.bestFitness < targetFitness v k t l μ)
      (hpart_done : st.partialResets = cfg.maxPartialResets)
      (hcomp : st.completeResets < cfg.maxCompleteResets)
      (freshPop : List (OrbitIndividual G orb k M)) (hlen : freshPop.length = cfg.popSize) :
      GAReachable cfg v t l μ st₀ (completeResetStep t l μ st freshPop)

/-- Every state reachable from a population of size `cfg.popSize` maintains population size
`cfg.popSize`. -/
theorem GAReachable.popLength_eq {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    {cfg : GAConfig} {v t l μ : ℕ} {st₀ st : GAState G orb k M}
    (hreach : GAReachable cfg v t l μ st₀ st) (hlen₀ : st₀.population.length = cfg.popSize) :
    st.population.length = cfg.popSize := by
  induction hreach with
  | refl => exact hlen₀
  | gen _ _ _ _ _ _ _ _ _ ih => rw [generationStep_popLength, ih]
  | partialReset _ _ _ _ _ _ _ _ _ hlen _ => simpa [partialResetStep] using hlen
  | completeReset _ _ _ _ _ hlen _ => exact hlen

/-- **GA Search Soundness Theorem**: starting from any state `st₀` of `OrbitIndividual G orb k M`s,
every individual in any reachable state `st` is a valid loopless `k`-regular `G`-invariant digraph
with row orbit matrix `M`, and any individual attaining `targetFitness v k t l μ` (under
`k ^ 2 = t + k * l + (v - k - 1) * μ`) is a `(v, k, t, l, μ)`-DSRG admitting `G` as an
automorphism group. -/
theorem gaSearchSound {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {v k t l μ : ℕ}
    {M : Matrix (Fin b) (Fin b) ℕ} (hcard : Fintype.card V = v)
    (hparam : k ^ 2 = t + k * l + (v - k - 1) * μ) {cfg : GAConfig} {st₀ st : GAState G orb k M}
    (hreach : GAReachable cfg v t l μ st₀ st) (hlen₀ : st₀.population.length = cfg.popSize) :
    st.population.length = cfg.popSize ∧ (∀ P ∈ st.population,
      P.digraph.IsLoopless ∧ P.digraph.IsRegularOfDegree k ∧ P.digraph.IsAutAction G V ∧
        ∀ i j : Fin b, Digraph.rowOrbitMatrix G P.digraph (orb i) (orb j) = M i j) ∧
      (∀ P ∈ st.population, fitness P.digraph t l μ = targetFitness v k t l μ →
        P.digraph.IsDSRGWith v k t l μ ∧ P.digraph.IsAutAction G V) :=
  ⟨hreach.popLength_eq hlen₀, fun P _ ↦ ⟨P.loopless, P.regular, P.autAction, P.rowOrbitEq⟩,
    fun P _ hfit ↦
      ⟨(isDSRGWith_iff_fitness_eq hcard P.loopless P.regular hparam).mpr hfit, P.autAction⟩⟩

/-- If a nonempty reachable population attains `bestFitnessOf t l μ st.population =
targetFitness v k t l μ`, then it contains a `(v, k, t, l, μ)`-DSRG admitting `G` as an
automorphism group. -/
theorem gaSearchSound_of_bestFitness {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {v k t l μ : ℕ}
    {M : Matrix (Fin b) (Fin b) ℕ} (hcard : Fintype.card V = v)
    (hparam : k ^ 2 = t + k * l + (v - k - 1) * μ) {cfg : GAConfig} {st₀ st : GAState G orb k M}
    (hreach : GAReachable cfg v t l μ st₀ st) (hlen₀ : st₀.population.length = cfg.popSize)
    (hne : st.population ≠ [])
    (hbest : bestFitnessOf t l μ st.population = targetFitness v k t l μ) :
    ∃ P ∈ st.population, P.digraph.IsDSRGWith v k t l μ ∧ P.digraph.IsAutAction G V := by
  obtain ⟨P, hP, hfit⟩ := exists_mem_fitness_eq_bestFitnessOf t l μ hne
  exact ⟨P, hP, (gaSearchSound hcard hparam hreach hlen₀).2.2 P hP (hfit.trans hbest)⟩

/-- `TournamentFourValid` on a uniform quadruple `![P, P, P, P]`. -/
theorem tournamentFourValid_const {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (pop : List (OrbitIndividual G orb k M)) (t l μ : ℕ) (P : OrbitIndividual G orb k M)
    (parentMut : StepMutationList orb M) (mask : Finset (Fin b))
    (childMut₁ childMut₂ : StepMutationList orb M)
    (hpar : applyBitMutations P parentMut ≠ P ∧ applyBitMutations P parentMut ∉ pop)
    (hc₁ : applyBitMutations (crossover P (applyBitMutations P parentMut) mask).1 childMut₁ ∉ pop)
    (hc₂ : applyBitMutations (crossover P (applyBitMutations P parentMut) mask).2 childMut₂ ∉ pop) :
    TournamentFourValid pop t l μ ![P, P, P, P] parentMut mask childMut₁ childMut₂ := by
  classical
  dsimp only [TournamentFourValid]
  have hfn : (fun idx : Fin 4 ↦ fitness (![P, P, P, P] idx).digraph t l μ) =
      (fun _ ↦ fitness P.digraph t l μ) := by ext idx; fin_cases idx <;> rfl
  rw [hfn, bestTwoIndices_const]; dsimp only
  rw [show (![P, P, P, P] (0 : Fin 4)) = P from rfl, show (![P, P, P, P] (1 : Fin 4)) = P from rfl,
    ite_eq_left_of_eq_true _ _ (eq_true (rfl : P = P))]
  exact ⟨fun _ ↦ hpar, hc₁, hc₂⟩

/-- `WorkOnPopValid` on a `4 * m`-element homogeneous population. -/
theorem workOnPopValid_replicate {G V : Type*} [Fintype V] [Group G] [MulAction G V]
    {b : ℕ} {orb : Fin b ≃ MulAction.orbitRel.Quotient G V} {k : ℕ} {M : Matrix (Fin b) (Fin b) ℕ}
    (pop : List (OrbitIndividual G orb k M)) (t l μ : ℕ) (P : OrbitIndividual G orb k M)
    (parentMut : StepMutationList orb M) (mask : Finset (Fin b))
    (childMut₁ childMut₂ : StepMutationList orb M)
    (hquad : TournamentFourValid pop t l μ ![P, P, P, P] parentMut mask childMut₁ childMut₂) :
    ∀ (m idx : ℕ), WorkOnPopValid pop t l μ (fun _ ↦ (parentMut, mask, childMut₁, childMut₂))
      idx (List.replicate (4 * m) P) := by
  intro m; induction m with
  | zero => intro _; trivial
  | succ m ih =>
    intro idx
    rw [Nat.mul_succ, Nat.add_comm (4 * m) 4, List.replicate_add,
      show List.replicate 4 P = [P, P, P, P] from rfl, List.cons_append, List.cons_append,
      List.cons_append, List.cons_append, List.nil_append]
    exact ⟨hquad, ih (idx + 1)⟩

end GeneticOperatorsAndGA
end Papers.arxiv_2412_14787

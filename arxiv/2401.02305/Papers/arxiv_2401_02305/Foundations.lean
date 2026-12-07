module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan Ebejer and Josef Lauri, "Using Schur Rings to Produce GRRs for Dihedral Groups.",
arXiv:2401.02305 (v2), https://arxiv.org/abs/2401.02305. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.SchurRing.Basic
public import PaperLib.Algebra.SchurRing.CayleyAut
public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.SimpleGraph.GraphicalRegularRep

/-!
# Foundations: Concrete Schur Rings, Basic Cayley Graphs, and the $D_7$ GRR Example

This module formalizes all concrete constructions, figure verifications, and algebraic
calculations in Section 1 of Jonathan Ebejer and Josef Lauri, *Using Schur Rings to Produce GRRs
for Dihedral Groups.* (`arXiv:2401.02305v2`). All declarations live in
`namespace Papers.arxiv_2401_02305`.

## Main declarations

* `Papers.arxiv_2401_02305.exists_iso_mulCayley_cubic_of_isGRR`,
  `Papers.arxiv_2401_02305.basicElements_ofMulAutSubgroup`,
  `Papers.arxiv_2401_02305.basicElements_conjClasses`,
  `Papers.arxiv_2401_02305.exists_basicSets_partition_of_simpleQuantity_mem`: Sabidussi cubic
  Cayley characterization, orbit and class-sum basis descriptions, and the basic-set partition
  property (Observation 1).
* `Papers.arxiv_2401_02305.cyclicEightGen`, `Papers.arxiv_2401_02305.cyclicEightB0` through
  `Papers.arxiv_2401_02305.cyclicEightB4`, `Papers.arxiv_2401_02305.cyclicEightSchurRing`:
  the rank-$5$ cyclotomic Schur ring over `Multiplicative (ZMod 8)`, with
  `basicSets_cyclicEightSchurRing` and `rank_cyclicEightSchurRing`.
* `Papers.arxiv_2401_02305.mul_simpleQuantity_cyclicEightB2_cyclicEightB4`,
  `Papers.arxiv_2401_02305.structConst_cyclicEightB2_cyclicEightB4_cyclicEightB2`,
  `Papers.arxiv_2401_02305.structConst_cyclicEightB2_cyclicEightB3_cyclicEightB1`,
  `Papers.arxiv_2401_02305.structConst_cyclicEightB2_cyclicEightB1_cyclicEightB4`,
  `Papers.arxiv_2401_02305.existsUnique_nonid_basicCayley_adj_cyclicEight`: product identity,
  two-step walk structure constants, basic Cayley digraph symmetries, and loopless colour-graph
  arc partition on `Multiplicative (ZMod 8)`.
* `Papers.arxiv_2401_02305.sr_zero_mul_r_one_pow`,
  `Papers.arxiv_2401_02305.dihedralSevenConnSet`,
  `Papers.arxiv_2401_02305.sq_simpleQuantity_dihedralSevenConnSet`,
  `Papers.arxiv_2401_02305.isTrivial_ofSet_dihedralSevenConnSet`,
  `Papers.arxiv_2401_02305.isGRR_mulCayley_dihedralSevenConnSet`: the $5$-element connecting
  set $C = \{a, ab, ab^3, b, b^6\} \subseteq D_7$, its Schur--Wielandt calculation in
  $\mathbb{Z}[D_7]$, triviality of $\langle\langle C \rangle\rangle$, and proof via
  `SchurRing.isGRR_mulCayley_of_isTrivial_ofSet` that $\mathrm{Cay}(D_7, C)$ is a GRR of $D_7$.

## Source correspondence

* `Paper1.tex`, Section 1.1 (Sabidussi's theorem corollary and cubic Cayley dichotomy):
  `SimpleGraph.IsGRR`, `SimpleGraph.IsGRR.exists_iso_mulCayley`,
  `SimpleGraph.cubic_mulCayley_genSet_dichotomy`,
  `Papers.arxiv_2401_02305.exists_iso_mulCayley_cubic_of_isGRR`.
* `Paper1.tex`, Section 1.2 (cyclotomic and conjugacy-class Schur rings):
  `SchurRing.ofMulAutSubgroup`, `SchurRing.basicSets_ofMulAutSubgroup`,
  `Papers.arxiv_2401_02305.basicElements_ofMulAutSubgroup`, `SchurRing.conjClasses`,
  `SchurRing.basicSets_conjClasses`, `Papers.arxiv_2401_02305.basicElements_conjClasses`.
* `Paper1.tex`, Section 1.2--1.4: `cyclicEightGen`, `orderOf_cyclicEightGen`, `cyclicEightB0`
  through
  `cyclicEightB4`, `cyclicEightSchurRing`, `basicSets_cyclicEightSchurRing`,
  `rank_cyclicEightSchurRing`, `mul_simpleQuantity_cyclicEightB2_cyclicEightB4`,
  `structConst_cyclicEightB2_cyclicEightB4_cyclicEightB0` through `cyclicEightB4`,
  `structConst_cyclicEightB2_cyclicEightB3_cyclicEightB1`,
  `structConst_cyclicEightB2_cyclicEightB1_cyclicEightB4`,
  `ncard_twoStepWalk_cyclicEightB2_cyclicEightB3_cyclicEightB1`,
  `ncard_twoStepWalk_cyclicEightB2_cyclicEightB1_cyclicEightB4`,
  `basicCayleyDigraph_cyclicEightB0_adj_iff`, `reverse_basicCayleyDigraph_cyclicEightB1`,
  `reverse_basicCayleyDigraph_cyclicEightB3`, `reverse_basicCayleyDigraph_cyclicEightB4`,
  `isLoopless_basicCayleyDigraph_nonid`, `existsUnique_nonid_basicCayley_adj_cyclicEight`.
* `Paper1.tex`, Section 1.5 (automorphisms of Schur rings):
  `SchurRing.autGroup`, `SchurRing.cayleyDigraphAut_eq_autGroup_ofSet`,
  `SchurRing.cayleySimpleGraphAut_eq_autGroup_ofSet`,
  `SchurRing.isGRR_mulCayley_of_isTrivial_ofSet`.
* `Paper1.tex`, Section 1.6 ($D_7$ calculation and Observation 1):
  `sr_zero_sq`, `r_one_pow_seven`, `sr_zero_mul_r_one_sq`, `sr_zero_mul_r_one_pow`,
  `dihedralSevenConnSet`, `one_notMem_dihedralSevenConnSet`, `inv_dihedralSevenConnSet`,
  `ncard_dihedralSevenConnSet`, `closure_dihedralSevenConnSet`,
  `sq_simpleQuantity_dihedralSevenConnSet`, `coeff_sq_simpleQuantity_dihedralSevenConnSet`,
  `single_sr_two_mem_ofSet_dihedralSevenConnSet`,
  `isIsolated_sr_two_ofSet_dihedralSevenConnSet`, `dihedralSevenLevelTwoSet`,
  `simpleQuantity_dihedralSevenLevelTwoSet_mem_ofSet`, `dihedralSevenProdSet`,
  `simpleQuantity_dihedralSevenProdSet_mem_ofSet`, `isTrivial_ofSet_dihedralSevenConnSet`,
  `ofSet_dihedralSevenConnSet_eq_top`, `isGRR_mulCayley_dihedralSevenConnSet`,
  `exists_basicSets_partition_of_simpleQuantity_mem`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2401_02305

open SchurRing
open scoped Pointwise

/-! ### 1. Orbit and Conjugacy Basis Elements and Observation 1 -/

/-- **Corollary of Sabidussi's Theorem (`Paper1.tex`, Section 1.1)**: if a locally finite simple
graph `G` is a cubic (`3`-regular) GRR of a group `Γ`, then `G` is isomorphic to a Cayley graph
`SimpleGraph.mulCayley S` of `Γ` with `1 ∉ S`, `S⁻¹ = S`, `S.ncard = 3`, and either every `s ∈ S`
has order `2` or `S = {a, a⁻¹, b}` with `a⁻¹ ≠ a` and `orderOf b = 2`. -/
theorem exists_iso_mulCayley_cubic_of_isGRR {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {Γ : Type*} [Group Γ] (hGRR : G.IsGRR Γ)
    (hreg : G.IsRegularOfDegree 3) :
    ∃ S : Set Γ, (1 : Γ) ∉ S ∧ S⁻¹ = S ∧ S.ncard = 3 ∧
      Nonempty (G ≃g SimpleGraph.mulCayley S) ∧ (SimpleGraph.mulCayley S).IsGRR Γ ∧
      ((∀ s ∈ S, orderOf s = 2) ∨ ∃ a b : Γ, a⁻¹ ≠ a ∧ orderOf b = 2 ∧ S = {a, a⁻¹, b}) := by
  classical
  obtain ⟨S, h1, hinv, ⟨e⟩, hS⟩ := hGRR.exists_iso_mulCayley
  have heqv : ∀ v : Γ, (SimpleGraph.mulCayley S).neighborSet v ≃ G.neighborSet (e.symm v) :=
    fun v ↦
      { toFun := fun w ↦ ⟨e.symm w.1, by
          rw [SimpleGraph.mem_neighborSet, e.symm.map_adj_iff]
          exact (SimpleGraph.mem_neighborSet _ _ _).mp w.2⟩
        invFun := fun u ↦ ⟨e u.1, by
          rw [SimpleGraph.mem_neighborSet]
          simpa using e.map_adj_iff.mpr ((SimpleGraph.mem_neighborSet _ _ _).mp u.2)⟩
        left_inv := fun w ↦ by ext; simp
        right_inv := fun u ↦ by ext; simp }
  let instLF : (SimpleGraph.mulCayley S).LocallyFinite := fun v ↦ Fintype.ofEquiv _ (heqv v).symm
  have hregS : @SimpleGraph.IsRegularOfDegree Γ (SimpleGraph.mulCayley S) instLF 3 := fun v ↦ by
    have hcard : @Fintype.card ((SimpleGraph.mulCayley S).neighborSet v) (instLF v) =
        Fintype.card (G.neighborSet (e.symm v)) :=
      @Fintype.card_congr _ _ (instLF v) inferInstance (heqv v)
    rw [← @SimpleGraph.card_neighborSet_eq_degree Γ (SimpleGraph.mulCayley S) v (instLF v), hcard,
      SimpleGraph.card_neighborSet_eq_degree]
    exact hreg (e.symm v)
  have hncard : S.ncard = 3 :=
    (@SimpleGraph.isRegularOfDegree_mulCayley_iff_ncard_eq Γ _ S instLF h1 hinv 3).mp hregS
  exact ⟨S, h1, hinv, hncard, ⟨e⟩, hS,
    SimpleGraph.cubic_mulCayley_genSet_dichotomy h1 hinv hncard⟩

section GeneralFoundations
variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- The basic elements of the cyclotomic Schur ring `ofMulAutSubgroup Δ` are the orbit sums
`simpleQuantity (MulAction.orbit Δ g)` as `g` ranges over `Γ`. -/
theorem basicElements_ofMulAutSubgroup (Δ : Subgroup (MulAut Γ)) :
    (ofMulAutSubgroup Δ).basicElements =
      Set.range (fun g : Γ ↦ simpleQuantity (MulAction.orbit Δ g)) := by
  rw [basicElements_def, basicSets_ofMulAutSubgroup, ← Set.range_comp]
  rfl

/-- The basic elements of the conjugacy-class Schur ring `conjClasses Γ` are the class sums
`simpleQuantity c.carrier` indexed by conjugacy classes `c : ConjClasses Γ`. -/
theorem basicElements_conjClasses :
    (conjClasses Γ).basicElements =
      Set.range (fun c : ConjClasses Γ ↦ simpleQuantity c.carrier) := by
  rw [basicElements_def, basicSets_conjClasses, ← Set.range_comp]
  rfl

/-- If `simpleQuantity A ∈ S` for a subset `A : Set Γ`, then `A` is partitioned by a subcollection
`Q ⊆ S.basicSets` whose simple quantities belong to `S.basicElements`. -/
theorem exists_basicSets_partition_of_simpleQuantity_mem {S : SchurRing Γ} {A : Set Γ}
    (hA : simpleQuantity A ∈ S) :
    ∃ Q ⊆ S.basicSets, ∅ ∉ Q ∧ Q.PairwiseDisjoint id ∧ ⋃₀ Q = A ∧
      simpleQuantity '' Q ⊆ S.basicElements := by
  obtain ⟨Q, hQ, hU⟩ := simpleQuantity_mem_iff.mp hA
  refine ⟨Q, hQ, fun hemp ↦ S.isPartition_basicSets.1 (hQ hemp),
    S.pairwiseDisjoint_basicSets.subset hQ, hU, ?_⟩
  rw [basicElements_def]
  exact Set.image_mono hQ

end GeneralFoundations

/-! ### 2. The Rank-$5$ Cyclotomic Schur Ring over $\mathbb{Z}_8$ and its Colour Graph -/

section CyclicEight

/-- Canonical generator $\gamma$ of the cyclic group `Multiplicative (ZMod 8)` of order $8$. -/
def cyclicEightGen : Multiplicative (ZMod 8) := Multiplicative.ofAdd 1

/-- Definitional unfolding of `cyclicEightGen`. -/
theorem cyclicEightGen_def : cyclicEightGen = Multiplicative.ofAdd (1 : ZMod 8) := by rfl

/-- Powers of `cyclicEightGen` match `Multiplicative.ofAdd (n : ZMod 8)`. -/
@[simp, grind =] theorem cyclicEightGen_pow (n : ℕ) :
    cyclicEightGen ^ n = Multiplicative.ofAdd (n : ZMod 8) := by
  rw [cyclicEightGen_def, ← ofAdd_nsmul, nsmul_one]

/-- The eighth power of `cyclicEightGen` is `1`. -/
theorem cyclicEightGen_pow_eight : cyclicEightGen ^ 8 = 1 := by
  rw [cyclicEightGen_pow]
  decide

/-- The generator `cyclicEightGen` has exact multiplicative order $8$. -/
@[simp] theorem orderOf_cyclicEightGen : orderOf cyclicEightGen = 8 := by
  refine orderOf_eq_iff (by norm_num) |>.mpr ⟨cyclicEightGen_pow_eight, fun m hm0 hm8 heq ↦ ?_⟩
  rw [cyclicEightGen_pow, ← ofAdd_zero] at heq
  have hcast : (m : ZMod 8) = 0 := Multiplicative.ofAdd.injective heq
  have hdvd : 8 ∣ m := (ZMod.natCast_eq_zero_iff m 8).mp hcast
  omega

/-- Every element of `Multiplicative (ZMod 8)` is a power of `cyclicEightGen`, so
`cyclicEightGen` generates the entire group. -/
theorem zpowers_cyclicEightGen : Subgroup.zpowers cyclicEightGen = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro x
  refine ⟨(Multiplicative.toAdd x).val, ?_⟩
  change cyclicEightGen ^ ((Multiplicative.toAdd x).val : ℤ) = x
  rw [zpow_natCast, cyclicEightGen_pow, ZMod.natCast_zmod_val, ofAdd_toAdd]

/-- Identity basic set $B_0 = \{1\}$ of the rank-$5$ Schur ring on `Multiplicative (ZMod 8)`. -/
def cyclicEightB0 : Set (Multiplicative (ZMod 8)) := {1}

/-- Basic set $B_1 = \{\gamma^1, \gamma^5\}$ (red directed arcs) on `Multiplicative (ZMod 8)`. -/
def cyclicEightB1 : Set (Multiplicative (ZMod 8)) := {cyclicEightGen ^ 1, cyclicEightGen ^ 5}

/-- Basic set $B_2 = \{\gamma^3, \gamma^7\}$ (blue directed arcs) on
`Multiplicative (ZMod 8)`. -/
def cyclicEightB2 : Set (Multiplicative (ZMod 8)) := {cyclicEightGen ^ 3, cyclicEightGen ^ 7}

/-- Basic set $B_3 = \{\gamma^2, \gamma^6\}$ (green undirected edges) on
`Multiplicative (ZMod 8)`. -/
def cyclicEightB3 : Set (Multiplicative (ZMod 8)) := {cyclicEightGen ^ 2, cyclicEightGen ^ 6}

/-- Basic set $B_4 = \{\gamma^4\}$ (black antipodal edges) on `Multiplicative (ZMod 8)`. -/
def cyclicEightB4 : Set (Multiplicative (ZMod 8)) := {cyclicEightGen ^ 4}

/-- Definitional unfolding of `cyclicEightB0`. -/
theorem cyclicEightB0_def : cyclicEightB0 = ({1} : Set (Multiplicative (ZMod 8))) := by rfl

/-- Definitional unfolding of `cyclicEightB1`. -/
theorem cyclicEightB1_def : cyclicEightB1 = {cyclicEightGen ^ 1, cyclicEightGen ^ 5} := by rfl

/-- Definitional unfolding of `cyclicEightB2`. -/
theorem cyclicEightB2_def : cyclicEightB2 = {cyclicEightGen ^ 3, cyclicEightGen ^ 7} := by rfl

/-- Definitional unfolding of `cyclicEightB3`. -/
theorem cyclicEightB3_def : cyclicEightB3 = {cyclicEightGen ^ 2, cyclicEightGen ^ 6} := by rfl

/-- Definitional unfolding of `cyclicEightB4`. -/
theorem cyclicEightB4_def : cyclicEightB4 = {cyclicEightGen ^ 4} := by rfl

/-- Membership characterization for `cyclicEightB0`. -/
@[simp, grind =] theorem mem_cyclicEightB0_iff (x : Multiplicative (ZMod 8)) :
    x ∈ cyclicEightB0 ↔ x = 1 := by
  simp [cyclicEightB0_def]

/-- Membership characterization for `cyclicEightB1`. -/
@[simp, grind =] theorem mem_cyclicEightB1_iff (x : Multiplicative (ZMod 8)) :
    x ∈ cyclicEightB1 ↔ x = cyclicEightGen ^ 1 ∨ x = cyclicEightGen ^ 5 := by
  simp [cyclicEightB1_def]

/-- Membership characterization for `cyclicEightB2`. -/
@[simp, grind =] theorem mem_cyclicEightB2_iff (x : Multiplicative (ZMod 8)) :
    x ∈ cyclicEightB2 ↔ x = cyclicEightGen ^ 3 ∨ x = cyclicEightGen ^ 7 := by
  simp [cyclicEightB2_def]

/-- Membership characterization for `cyclicEightB3`. -/
@[simp, grind =] theorem mem_cyclicEightB3_iff (x : Multiplicative (ZMod 8)) :
    x ∈ cyclicEightB3 ↔ x = cyclicEightGen ^ 2 ∨ x = cyclicEightGen ^ 6 := by
  simp [cyclicEightB3_def]

/-- Membership characterization for `cyclicEightB4`. -/
@[simp, grind =] theorem mem_cyclicEightB4_iff (x : Multiplicative (ZMod 8)) :
    x ∈ cyclicEightB4 ↔ x = cyclicEightGen ^ 4 := by
  simp [cyclicEightB4_def]

private instance instDecidableMemCyclicEightB0 : DecidablePred (· ∈ cyclicEightB0) :=
  fun x ↦ decidable_of_iff _ (mem_cyclicEightB0_iff x).symm

private instance instDecidableMemCyclicEightB1 : DecidablePred (· ∈ cyclicEightB1) :=
  fun x ↦ decidable_of_iff _ (mem_cyclicEightB1_iff x).symm

private instance instDecidableMemCyclicEightB2 : DecidablePred (· ∈ cyclicEightB2) :=
  fun x ↦ decidable_of_iff _ (mem_cyclicEightB2_iff x).symm

private instance instDecidableMemCyclicEightB3 : DecidablePred (· ∈ cyclicEightB3) :=
  fun x ↦ decidable_of_iff _ (mem_cyclicEightB3_iff x).symm

private instance instDecidableMemCyclicEightB4 : DecidablePred (· ∈ cyclicEightB4) :=
  fun x ↦ decidable_of_iff _ (mem_cyclicEightB4_iff x).symm

/-- Inversion swaps the directed basic sets $B_1$ and $B_2$. -/
@[simp] theorem inv_cyclicEightB1 : cyclicEightB1⁻¹ = cyclicEightB2 := by
  ext x
  rw [Set.mem_inv, mem_cyclicEightB1_iff, mem_cyclicEightB2_iff]
  revert x; decide

/-- Inversion swaps $B_2$ back to $B_1$. -/
@[simp] theorem inv_cyclicEightB2 : cyclicEightB2⁻¹ = cyclicEightB1 := by
  rw [← inv_cyclicEightB1, inv_inv]

/-- Basic set $B_3 = \{\gamma^2, \gamma^6\}$ is symmetric under inversion. -/
@[simp] theorem inv_cyclicEightB3 : cyclicEightB3⁻¹ = cyclicEightB3 := by
  ext x
  rw [Set.mem_inv, mem_cyclicEightB3_iff]
  revert x; decide

/-- Basic set $B_4 = \{\gamma^4\}$ is symmetric under inversion. -/
@[simp] theorem inv_cyclicEightB4 : cyclicEightB4⁻¹ = cyclicEightB4 := by
  ext x
  rw [Set.mem_inv, mem_cyclicEightB4_iff]
  revert x; decide

private theorem ncard_mul_pairs_cyclicEight (B₁ B₂ : Set (Multiplicative (ZMod 8)))
    [DecidablePred (· ∈ B₁)] [DecidablePred (· ∈ B₂)] (g : Multiplicative (ZMod 8)) :
    {p : Multiplicative (ZMod 8) × Multiplicative (ZMod 8) |
      p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = g}.ncard =
      (Finset.univ.filter fun p : Multiplicative (ZMod 8) × Multiplicative (ZMod 8) ↦
        p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = g).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

private theorem coeff_mul_simpleQuantity_cyclicEight (B₁ B₂ : Set (Multiplicative (ZMod 8)))
    [DecidablePred (· ∈ B₁)] [DecidablePred (· ∈ B₂)] (g : Multiplicative (ZMod 8)) :
    (simpleQuantity B₁ * simpleQuantity B₂).coeff g =
      ((Finset.univ.filter fun p : Multiplicative (ZMod 8) × Multiplicative (ZMod 8) ↦
        p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = g).card : ℤ) := by
  rw [coeff_mul_simpleQuantity, ncard_mul_pairs_cyclicEight]

private theorem coeff_simpleQuantity_eq_ite_cyclicEight (B : Set (Multiplicative (ZMod 8)))
    [DecidablePred (· ∈ B)] (g : Multiplicative (ZMod 8)) :
    (simpleQuantity B).coeff g = if g ∈ B then 1 else 0 := by
  by_cases hg : g ∈ B
  · simp only [coeff_simpleQuantity_of_mem hg, hg, ↓reduceIte]
  · simp only [coeff_simpleQuantity_of_notMem hg, hg, ↓reduceIte]

/-- Product identity $\overline{B_2} \cdot \overline{B_4} = \overline{B_2}$ in the integral
group ring of `Multiplicative (ZMod 8)`. -/
theorem mul_simpleQuantity_cyclicEightB2_cyclicEightB4 :
    simpleQuantity cyclicEightB2 * simpleQuantity cyclicEightB4 =
      simpleQuantity cyclicEightB2 := by
  ext g
  rw [coeff_mul_simpleQuantity_cyclicEight, coeff_simpleQuantity_eq_ite_cyclicEight]
  revert g; decide

private def cyclicEightPart : Set (Set (Multiplicative (ZMod 8))) :=
  {cyclicEightB0, cyclicEightB1, cyclicEightB2, cyclicEightB3, cyclicEightB4}

private theorem cyclicEightB0_ne_B1 : cyclicEightB0 ≠ cyclicEightB1 := fun h ↦ by
  have hm : (1 : Multiplicative (ZMod 8)) ∈ cyclicEightB1 := h ▸ Set.mem_singleton 1
  rw [mem_cyclicEightB1_iff] at hm; revert hm; decide

private theorem cyclicEightB0_ne_B2 : cyclicEightB0 ≠ cyclicEightB2 := fun h ↦ by
  have hm : (1 : Multiplicative (ZMod 8)) ∈ cyclicEightB2 := h ▸ Set.mem_singleton 1
  rw [mem_cyclicEightB2_iff] at hm; revert hm; decide

private theorem cyclicEightB0_ne_B3 : cyclicEightB0 ≠ cyclicEightB3 := fun h ↦ by
  have hm : (1 : Multiplicative (ZMod 8)) ∈ cyclicEightB3 := h ▸ Set.mem_singleton 1
  rw [mem_cyclicEightB3_iff] at hm; revert hm; decide

private theorem cyclicEightB0_ne_B4 : cyclicEightB0 ≠ cyclicEightB4 := fun h ↦ by
  have hm : (1 : Multiplicative (ZMod 8)) ∈ cyclicEightB4 := h ▸ Set.mem_singleton 1
  rw [mem_cyclicEightB4_iff] at hm; revert hm; decide

private theorem cyclicEightB1_ne_B2 : cyclicEightB1 ≠ cyclicEightB2 := fun h ↦ by
  have hm : cyclicEightGen ^ 1 ∈ cyclicEightB2 := h ▸ Or.inl rfl
  rw [mem_cyclicEightB2_iff] at hm; revert hm; decide

private theorem cyclicEightB1_ne_B3 : cyclicEightB1 ≠ cyclicEightB3 := fun h ↦ by
  have hm : cyclicEightGen ^ 1 ∈ cyclicEightB3 := h ▸ Or.inl rfl
  rw [mem_cyclicEightB3_iff] at hm; revert hm; decide

private theorem cyclicEightB1_ne_B4 : cyclicEightB1 ≠ cyclicEightB4 := fun h ↦ by
  have hm : cyclicEightGen ^ 1 ∈ cyclicEightB4 := h ▸ Or.inl rfl
  rw [mem_cyclicEightB4_iff] at hm; revert hm; decide

private theorem cyclicEightB2_ne_B3 : cyclicEightB2 ≠ cyclicEightB3 := fun h ↦ by
  have hm : cyclicEightGen ^ 3 ∈ cyclicEightB3 := h ▸ Or.inl rfl
  rw [mem_cyclicEightB3_iff] at hm; revert hm; decide

private theorem cyclicEightB2_ne_B4 : cyclicEightB2 ≠ cyclicEightB4 := fun h ↦ by
  have hm : cyclicEightGen ^ 3 ∈ cyclicEightB4 := h ▸ Or.inl rfl
  rw [mem_cyclicEightB4_iff] at hm; revert hm; decide

private theorem cyclicEightB3_ne_B4 : cyclicEightB3 ≠ cyclicEightB4 := fun h ↦ by
  have hm : cyclicEightGen ^ 2 ∈ cyclicEightB4 := h ▸ Or.inl rfl
  rw [mem_cyclicEightB4_iff] at hm; revert hm; decide

private theorem isPartition_cyclicEightPart : Setoid.IsPartition cyclicEightPart := by
  refine ⟨?_, fun g ↦ ?_⟩
  · rintro (h | h | h | h | h)
    · exact Set.singleton_ne_empty 1 h.symm
    · exact Set.Nonempty.ne_empty ⟨cyclicEightGen ^ 1, Or.inl rfl⟩ h.symm
    · exact Set.Nonempty.ne_empty ⟨cyclicEightGen ^ 3, Or.inl rfl⟩ h.symm
    · exact Set.Nonempty.ne_empty ⟨cyclicEightGen ^ 2, Or.inl rfl⟩ h.symm
    · exact Set.singleton_ne_empty (cyclicEightGen ^ 4) (Set.mem_singleton_iff.mp h).symm
  · have hmem : g ∈ cyclicEightB0 ∨ g ∈ cyclicEightB1 ∨ g ∈ cyclicEightB2 ∨
        g ∈ cyclicEightB3 ∨ g ∈ cyclicEightB4 := by
      rw [mem_cyclicEightB0_iff, mem_cyclicEightB1_iff, mem_cyclicEightB2_iff,
        mem_cyclicEightB3_iff, mem_cyclicEightB4_iff]
      revert g; decide
    have hdisj : ∀ B C, B ∈ cyclicEightPart → C ∈ cyclicEightPart → g ∈ B → g ∈ C → B = C := by
      rintro B C (rfl | rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl | rfl) hgB hgC <;>
        first
        | rfl
        | (exfalso; revert g hgB hgC; decide)
    rcases hmem with hg | hg | hg | hg | hg
    · exact ⟨cyclicEightB0, ⟨Or.inl rfl, hg⟩,
        fun C ⟨hCP, hgC⟩ ↦ (hdisj _ _ (Or.inl rfl) hCP hg hgC).symm⟩
    · exact ⟨cyclicEightB1, ⟨Or.inr (Or.inl rfl), hg⟩,
        fun C ⟨hCP, hgC⟩ ↦ (hdisj _ _ (Or.inr (Or.inl rfl)) hCP hg hgC).symm⟩
    · exact ⟨cyclicEightB2, ⟨Or.inr (Or.inr (Or.inl rfl)), hg⟩,
        fun C ⟨hCP, hgC⟩ ↦ (hdisj _ _ (Or.inr (Or.inr (Or.inl rfl))) hCP hg hgC).symm⟩
    · exact ⟨cyclicEightB3, ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), hg⟩,
        fun C ⟨hCP, hgC⟩ ↦ (hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hCP hg hgC).symm⟩
    · exact ⟨cyclicEightB4, ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), hg⟩,
        fun C ⟨hCP, hgC⟩ ↦ (hdisj _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hCP hg hgC).symm⟩

private def cyclicEightConstPred (r : MonoidAlgebra ℤ (Multiplicative (ZMod 8))) : Prop :=
  r.coeff (cyclicEightGen ^ 1) = r.coeff (cyclicEightGen ^ 5) ∧
    r.coeff (cyclicEightGen ^ 3) = r.coeff (cyclicEightGen ^ 7) ∧
    r.coeff (cyclicEightGen ^ 2) = r.coeff (cyclicEightGen ^ 6)

private theorem cyclicEightConstPred_iff_blocks
    {r : MonoidAlgebra ℤ (Multiplicative (ZMod 8))} :
    cyclicEightConstPred r ↔ ∀ B ∈ cyclicEightPart, ∀ x ∈ B, ∀ y ∈ B, r.coeff x = r.coeff y := by
  refine ⟨fun ⟨h15, h37, h26⟩ B hB x hx y hy ↦ ?_, fun h ↦ ?_⟩
  · rcases hB with rfl | rfl | rfl | rfl | rfl
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [rfl, h15, h15.symm, rfl]
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [rfl, h37, h37.symm, rfl]
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [rfl, h26, h26.symm, rfl]
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  · refine ⟨h cyclicEightB1 (Or.inr (Or.inl rfl)) _ (Or.inl rfl) _ (Or.inr rfl),
      h cyclicEightB2 (Or.inr (Or.inr (Or.inl rfl))) _ (Or.inl rfl) _ (Or.inr rfl),
      h cyclicEightB3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _ (Or.inl rfl) _ (Or.inr rfl)⟩

/-- The rank-$5$ Schur ring over `Multiplicative (ZMod 8)` with basic sets
`{1}`, `{γ, γ^5}`, `{γ^3, γ^7}`, `{γ^2, γ^6}`, and `{γ^4}`. -/
def cyclicEightSchurRing : SchurRing (Multiplicative (ZMod 8)) :=
  ofLevelSetClosed
    { carrier := {r |
        r.coeff (cyclicEightGen ^ 1) = r.coeff (cyclicEightGen ^ 5) ∧
          r.coeff (cyclicEightGen ^ 3) = r.coeff (cyclicEightGen ^ 7) ∧
          r.coeff (cyclicEightGen ^ 2) = r.coeff (cyclicEightGen ^ 6)}
      zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ↦ by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, *]
      neg_mem' := fun ⟨a1, a2, a3⟩ ↦ by
        refine ⟨?_, ?_, ?_⟩ <;> simp only [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, *]
      one_mem' := by
        classical
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply] <;>
          decide
      mul_mem' := fun {a b} ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩ ↦ by
        have hstep : ∀ g : Multiplicative (ZMod 8),
            (a * b).coeff g = ∑ h : Multiplicative (ZMod 8), a.coeff h * b.coeff (h⁻¹ * g) := by
          intro g
          rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
        have hexpand : ∀ g : Multiplicative (ZMod 8),
            (a * b).coeff g =
              a.coeff 1 * b.coeff g +
              a.coeff (cyclicEightGen ^ 1) *
                (b.coeff ((cyclicEightGen ^ 1)⁻¹ * g) + b.coeff ((cyclicEightGen ^ 5)⁻¹ * g)) +
              a.coeff (cyclicEightGen ^ 3) *
                (b.coeff ((cyclicEightGen ^ 3)⁻¹ * g) + b.coeff ((cyclicEightGen ^ 7)⁻¹ * g)) +
              a.coeff (cyclicEightGen ^ 2) *
                (b.coeff ((cyclicEightGen ^ 2)⁻¹ * g) + b.coeff ((cyclicEightGen ^ 6)⁻¹ * g)) +
              a.coeff (cyclicEightGen ^ 4) * b.coeff ((cyclicEightGen ^ 4)⁻¹ * g) := by
          intro g
          rw [hstep]
          have huniv : (Finset.univ : Finset (Multiplicative (ZMod 8))) =
              {1, cyclicEightGen ^ 1, cyclicEightGen ^ 5, cyclicEightGen ^ 3,
                cyclicEightGen ^ 7, cyclicEightGen ^ 2, cyclicEightGen ^ 6,
                cyclicEightGen ^ 4} := by decide
          rw [huniv]
          repeat rw [Finset.sum_insert (by decide)]
          rw [Finset.sum_singleton, inv_one, one_mul, ha1, ha2, ha3]
          ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hexpand, hexpand]
          have p1 : (cyclicEightGen ^ 1)⁻¹ * cyclicEightGen ^ 1 = 1 := by decide
          have p2 : (cyclicEightGen ^ 5)⁻¹ * cyclicEightGen ^ 1 = cyclicEightGen ^ 4 := by decide
          have p3 : (cyclicEightGen ^ 1)⁻¹ * cyclicEightGen ^ 5 = cyclicEightGen ^ 4 := by decide
          have p4 : (cyclicEightGen ^ 5)⁻¹ * cyclicEightGen ^ 5 = 1 := by decide
          have p5 : (cyclicEightGen ^ 3)⁻¹ * cyclicEightGen ^ 1 = cyclicEightGen ^ 6 := by decide
          have p6 : (cyclicEightGen ^ 7)⁻¹ * cyclicEightGen ^ 1 = cyclicEightGen ^ 2 := by decide
          have p7 : (cyclicEightGen ^ 3)⁻¹ * cyclicEightGen ^ 5 = cyclicEightGen ^ 2 := by decide
          have p8 : (cyclicEightGen ^ 7)⁻¹ * cyclicEightGen ^ 5 = cyclicEightGen ^ 6 := by decide
          have p9 : (cyclicEightGen ^ 2)⁻¹ * cyclicEightGen ^ 1 = cyclicEightGen ^ 7 := by decide
          have p10 : (cyclicEightGen ^ 6)⁻¹ * cyclicEightGen ^ 1 = cyclicEightGen ^ 3 := by decide
          have p11 : (cyclicEightGen ^ 2)⁻¹ * cyclicEightGen ^ 5 = cyclicEightGen ^ 3 := by decide
          have p12 : (cyclicEightGen ^ 6)⁻¹ * cyclicEightGen ^ 5 = cyclicEightGen ^ 7 := by decide
          have p13 : (cyclicEightGen ^ 4)⁻¹ * cyclicEightGen ^ 1 = cyclicEightGen ^ 5 := by decide
          have p14 : (cyclicEightGen ^ 4)⁻¹ * cyclicEightGen ^ 5 = cyclicEightGen ^ 1 := by decide
          rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, hb1]
          ring
        · rw [hexpand, hexpand]
          have p1 : (cyclicEightGen ^ 1)⁻¹ * cyclicEightGen ^ 3 = cyclicEightGen ^ 2 := by decide
          have p2 : (cyclicEightGen ^ 5)⁻¹ * cyclicEightGen ^ 3 = cyclicEightGen ^ 6 := by decide
          have p3 : (cyclicEightGen ^ 1)⁻¹ * cyclicEightGen ^ 7 = cyclicEightGen ^ 6 := by decide
          have p4 : (cyclicEightGen ^ 5)⁻¹ * cyclicEightGen ^ 7 = cyclicEightGen ^ 2 := by decide
          have p5 : (cyclicEightGen ^ 3)⁻¹ * cyclicEightGen ^ 3 = 1 := by decide
          have p6 : (cyclicEightGen ^ 7)⁻¹ * cyclicEightGen ^ 3 = cyclicEightGen ^ 4 := by decide
          have p7 : (cyclicEightGen ^ 3)⁻¹ * cyclicEightGen ^ 7 = cyclicEightGen ^ 4 := by decide
          have p8 : (cyclicEightGen ^ 7)⁻¹ * cyclicEightGen ^ 7 = 1 := by decide
          have p9 : (cyclicEightGen ^ 2)⁻¹ * cyclicEightGen ^ 3 = cyclicEightGen ^ 1 := by decide
          have p10 : (cyclicEightGen ^ 6)⁻¹ * cyclicEightGen ^ 3 = cyclicEightGen ^ 5 := by decide
          have p11 : (cyclicEightGen ^ 2)⁻¹ * cyclicEightGen ^ 7 = cyclicEightGen ^ 5 := by decide
          have p12 : (cyclicEightGen ^ 6)⁻¹ * cyclicEightGen ^ 7 = cyclicEightGen ^ 1 := by decide
          have p13 : (cyclicEightGen ^ 4)⁻¹ * cyclicEightGen ^ 3 = cyclicEightGen ^ 7 := by decide
          have p14 : (cyclicEightGen ^ 4)⁻¹ * cyclicEightGen ^ 7 = cyclicEightGen ^ 3 := by decide
          rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, hb2]
          ring
        · rw [hexpand, hexpand]
          have p1 : (cyclicEightGen ^ 1)⁻¹ * cyclicEightGen ^ 2 = cyclicEightGen ^ 1 := by decide
          have p2 : (cyclicEightGen ^ 5)⁻¹ * cyclicEightGen ^ 2 = cyclicEightGen ^ 5 := by decide
          have p3 : (cyclicEightGen ^ 1)⁻¹ * cyclicEightGen ^ 6 = cyclicEightGen ^ 5 := by decide
          have p4 : (cyclicEightGen ^ 5)⁻¹ * cyclicEightGen ^ 6 = cyclicEightGen ^ 1 := by decide
          have p5 : (cyclicEightGen ^ 3)⁻¹ * cyclicEightGen ^ 2 = cyclicEightGen ^ 7 := by decide
          have p6 : (cyclicEightGen ^ 7)⁻¹ * cyclicEightGen ^ 2 = cyclicEightGen ^ 3 := by decide
          have p7 : (cyclicEightGen ^ 3)⁻¹ * cyclicEightGen ^ 6 = cyclicEightGen ^ 3 := by decide
          have p8 : (cyclicEightGen ^ 7)⁻¹ * cyclicEightGen ^ 6 = cyclicEightGen ^ 7 := by decide
          have p9 : (cyclicEightGen ^ 2)⁻¹ * cyclicEightGen ^ 2 = 1 := by decide
          have p10 : (cyclicEightGen ^ 6)⁻¹ * cyclicEightGen ^ 2 = cyclicEightGen ^ 4 := by decide
          have p11 : (cyclicEightGen ^ 2)⁻¹ * cyclicEightGen ^ 6 = cyclicEightGen ^ 4 := by decide
          have p12 : (cyclicEightGen ^ 6)⁻¹ * cyclicEightGen ^ 6 = 1 := by decide
          have p13 : (cyclicEightGen ^ 4)⁻¹ * cyclicEightGen ^ 2 = cyclicEightGen ^ 6 := by decide
          have p14 : (cyclicEightGen ^ 4)⁻¹ * cyclicEightGen ^ 6 = cyclicEightGen ^ 2 := by decide
          rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, hb3]
          ring }
    (by
      refine ⟨?_, ?_, ?_⟩ <;>
        rw [coeff_simpleQuantity_of_mem (Set.mem_univ _),
          coeff_simpleQuantity_of_mem (Set.mem_univ _)])
    (by
      rintro r ⟨h1, h2, h3⟩
      refine ⟨?_, ?_, ?_⟩ <;> simp only [coeff_groupInv]
      · have i1 : (cyclicEightGen ^ 1)⁻¹ = cyclicEightGen ^ 7 := by decide
        have i5 : (cyclicEightGen ^ 5)⁻¹ = cyclicEightGen ^ 3 := by decide
        rw [i1, i5]
        exact h2.symm
      · have i3 : (cyclicEightGen ^ 3)⁻¹ = cyclicEightGen ^ 5 := by decide
        have i7 : (cyclicEightGen ^ 7)⁻¹ = cyclicEightGen ^ 1 := by decide
        rw [i3, i7]
        exact h1.symm
      · have i2 : (cyclicEightGen ^ 2)⁻¹ = cyclicEightGen ^ 6 := by decide
        have i6 : (cyclicEightGen ^ 6)⁻¹ = cyclicEightGen ^ 2 := by decide
        rw [i2, i6]
        exact h3.symm)
    (by
      rintro r ⟨h1, h2, h3⟩ k
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [coeff_levelSet, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, h1, h2,
          h3])

/-- Membership characterization for `cyclicEightSchurRing`: coefficients are equal on
`{γ^1, γ^5}`, on `{γ^3, γ^7}`, and on `{γ^2, γ^6}`. -/
@[simp, grind =] theorem mem_cyclicEightSchurRing_iff
    {r : MonoidAlgebra ℤ (Multiplicative (ZMod 8))} :
    r ∈ cyclicEightSchurRing ↔
      r.coeff (cyclicEightGen ^ 1) = r.coeff (cyclicEightGen ^ 5) ∧
        r.coeff (cyclicEightGen ^ 3) = r.coeff (cyclicEightGen ^ 7) ∧
        r.coeff (cyclicEightGen ^ 2) = r.coeff (cyclicEightGen ^ 6) := by rfl

/-- The canonical basic partition of `cyclicEightSchurRing` consists of the five subsets
`cyclicEightB0`, `cyclicEightB1`, `cyclicEightB2`, `cyclicEightB3`, and `cyclicEightB4`. -/
theorem basicSets_cyclicEightSchurRing :
    cyclicEightSchurRing.basicSets =
      {cyclicEightB0, cyclicEightB1, cyclicEightB2, cyclicEightB3, cyclicEightB4} := by
  refine basicSets_eq_of_isPartition isPartition_cyclicEightPart ?_
  ext r
  simp only [SetLike.mem_coe, mem_cyclicEightSchurRing_iff]
  change cyclicEightConstPred r ↔ _
  rw [cyclicEightConstPred_iff_blocks]
  refine ⟨fun hconst ↦ ?_, fun hr B hB x hx y hy ↦ ?_⟩
  · have hmem0 : cyclicEightB0 ∈ cyclicEightPart := Or.inl rfl
    have hmem1 : cyclicEightB1 ∈ cyclicEightPart := Or.inr (Or.inl rfl)
    have hmem2 : cyclicEightB2 ∈ cyclicEightPart := Or.inr (Or.inr (Or.inl rfl))
    have hmem3 : cyclicEightB3 ∈ cyclicEightPart := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have hmem4 : cyclicEightB4 ∈ cyclicEightPart := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hdecomp : r = r.coeff 1 • simpleQuantity cyclicEightB0 +
        r.coeff (cyclicEightGen ^ 1) • simpleQuantity cyclicEightB1 +
        r.coeff (cyclicEightGen ^ 3) • simpleQuantity cyclicEightB2 +
        r.coeff (cyclicEightGen ^ 2) • simpleQuantity cyclicEightB3 +
        r.coeff (cyclicEightGen ^ 4) • simpleQuantity cyclicEightB4 := by
      ext g
      obtain ⟨B, ⟨hBP, hgB⟩, _⟩ := isPartition_cyclicEightPart.2 g
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, smul_eq_mul]
      have hdisj := isPartition_cyclicEightPart.pairwiseDisjoint
      have hnot : ∀ {A B : Set (Multiplicative (ZMod 8))},
          A ∈ cyclicEightPart → B ∈ cyclicEightPart → A ≠ B → g ∈ A → g ∉ B :=
        fun hA hB hne hgA ↦ Set.disjoint_left.mp (hdisj hA hB hne) hgA
      rcases hBP with rfl | rfl | rfl | rfl | rfl
      · rw [coeff_simpleQuantity_of_mem hgB,
          coeff_simpleQuantity_of_notMem (hnot hmem0 hmem1 cyclicEightB0_ne_B1 hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem0 hmem2 cyclicEightB0_ne_B2 hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem0 hmem3 cyclicEightB0_ne_B3 hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem0 hmem4 cyclicEightB0_ne_B4 hgB),
          Set.mem_singleton_iff.mp hgB]
        ring
      · rw [coeff_simpleQuantity_of_notMem (hnot hmem1 hmem0 cyclicEightB0_ne_B1.symm hgB),
          coeff_simpleQuantity_of_mem hgB,
          coeff_simpleQuantity_of_notMem (hnot hmem1 hmem2 cyclicEightB1_ne_B2 hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem1 hmem3 cyclicEightB1_ne_B3 hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem1 hmem4 cyclicEightB1_ne_B4 hgB),
          hconst cyclicEightB1 hmem1 g hgB _ (Or.inl rfl)]
        ring
      · rw [coeff_simpleQuantity_of_notMem (hnot hmem2 hmem0 cyclicEightB0_ne_B2.symm hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem2 hmem1 cyclicEightB1_ne_B2.symm hgB),
          coeff_simpleQuantity_of_mem hgB,
          coeff_simpleQuantity_of_notMem (hnot hmem2 hmem3 cyclicEightB2_ne_B3 hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem2 hmem4 cyclicEightB2_ne_B4 hgB),
          hconst cyclicEightB2 hmem2 g hgB _ (Or.inl rfl)]
        ring
      · rw [coeff_simpleQuantity_of_notMem (hnot hmem3 hmem0 cyclicEightB0_ne_B3.symm hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem3 hmem1 cyclicEightB1_ne_B3.symm hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem3 hmem2 cyclicEightB2_ne_B3.symm hgB),
          coeff_simpleQuantity_of_mem hgB,
          coeff_simpleQuantity_of_notMem (hnot hmem3 hmem4 cyclicEightB3_ne_B4 hgB),
          hconst cyclicEightB3 hmem3 g hgB _ (Or.inl rfl)]
        ring
      · rw [coeff_simpleQuantity_of_notMem (hnot hmem4 hmem0 cyclicEightB0_ne_B4.symm hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem4 hmem1 cyclicEightB1_ne_B4.symm hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem4 hmem2 cyclicEightB2_ne_B4.symm hgB),
          coeff_simpleQuantity_of_notMem (hnot hmem4 hmem3 cyclicEightB3_ne_B4.symm hgB),
          coeff_simpleQuantity_of_mem hgB,
          Set.mem_singleton_iff.mp hgB]
        ring
    rw [hdecomp]
    let M := Submodule.span ℤ (simpleQuantity '' cyclicEightPart)
    refine M.add_mem (M.add_mem (M.add_mem (M.add_mem ?_ ?_) ?_) ?_) ?_
    · exact M.smul_mem _ (Submodule.subset_span ⟨cyclicEightB0, hmem0, rfl⟩)
    · exact M.smul_mem _ (Submodule.subset_span ⟨cyclicEightB1, hmem1, rfl⟩)
    · exact M.smul_mem _ (Submodule.subset_span ⟨cyclicEightB2, hmem2, rfl⟩)
    · exact M.smul_mem _ (Submodule.subset_span ⟨cyclicEightB3, hmem3, rfl⟩)
    · exact M.smul_mem _ (Submodule.subset_span ⟨cyclicEightB4, hmem4, rfl⟩)
  · refine Submodule.span_induction ?_ (fun _ _ _ _ ↦ rfl) ?_ ?_ hr x hx y hy
    · rintro _ ⟨C, hC, rfl⟩ a ha b hb
      by_cases hBC : B = C
      · subst hBC; rw [coeff_simpleQuantity_of_mem ha, coeff_simpleQuantity_of_mem hb]
      · have hdisj : Disjoint B C := isPartition_cyclicEightPart.pairwiseDisjoint hB hC hBC
        rw [coeff_simpleQuantity_of_notMem (Set.disjoint_left.mp hdisj ha),
          coeff_simpleQuantity_of_notMem (Set.disjoint_left.mp hdisj hb)]
    · intro a b _ _ ha hb u hu v hv
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, ha u hu v hv, hb u hu v hv]
    · intro z a _ ha u hu v hv
      simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, ha u hu v hv]

/-- The Schur ring `cyclicEightSchurRing` over `Multiplicative (ZMod 8)` has rank $5$. -/
@[simp] theorem rank_cyclicEightSchurRing : cyclicEightSchurRing.rank = 5 := by
  rw [rank_def, basicSets_cyclicEightSchurRing]
  rw [Set.ncard_insert_of_notMem
      (by simp [cyclicEightB0_ne_B1, cyclicEightB0_ne_B2, cyclicEightB0_ne_B3,
        cyclicEightB0_ne_B4]),
    Set.ncard_insert_of_notMem
      (by simp [cyclicEightB1_ne_B2, cyclicEightB1_ne_B3, cyclicEightB1_ne_B4]),
    Set.ncard_insert_of_notMem (by simp [cyclicEightB2_ne_B3, cyclicEightB2_ne_B4]),
    Set.ncard_pair cyclicEightB3_ne_B4]

private theorem cyclicEightB0_mem_basicSets : cyclicEightB0 ∈ cyclicEightSchurRing.basicSets := by
  rw [basicSets_cyclicEightSchurRing]; simp

private theorem cyclicEightB1_mem_basicSets : cyclicEightB1 ∈ cyclicEightSchurRing.basicSets := by
  rw [basicSets_cyclicEightSchurRing]; simp

private theorem cyclicEightB2_mem_basicSets : cyclicEightB2 ∈ cyclicEightSchurRing.basicSets := by
  rw [basicSets_cyclicEightSchurRing]; simp

private theorem cyclicEightB3_mem_basicSets : cyclicEightB3 ∈ cyclicEightSchurRing.basicSets := by
  rw [basicSets_cyclicEightSchurRing]; simp

private theorem cyclicEightB4_mem_basicSets : cyclicEightB4 ∈ cyclicEightSchurRing.basicSets := by
  rw [basicSets_cyclicEightSchurRing]; simp

/-- Structure constant $\beta^2_{2, 4} = 1$ in `cyclicEightSchurRing`. -/
@[simp] theorem structConst_cyclicEightB2_cyclicEightB4_cyclicEightB2 :
    structConst cyclicEightB2 cyclicEightB4 cyclicEightB2 = 1 := by
  rw [structConst_eq_ncard_of_mem_basicSets cyclicEightB2_mem_basicSets
    cyclicEightB4_mem_basicSets cyclicEightB2_mem_basicSets
    (g := cyclicEightGen ^ 3) (Or.inl rfl),
    ncard_mul_pairs_cyclicEight]
  decide

/-- Structure constant $\beta^0_{2, 4} = 0$ in `cyclicEightSchurRing`. -/
@[simp] theorem structConst_cyclicEightB2_cyclicEightB4_cyclicEightB0 :
    structConst cyclicEightB2 cyclicEightB4 cyclicEightB0 = 0 := by
  rw [structConst_eq_ncard_of_mem_basicSets cyclicEightB2_mem_basicSets
    cyclicEightB4_mem_basicSets cyclicEightB0_mem_basicSets (g := 1) rfl,
    ncard_mul_pairs_cyclicEight]
  decide

/-- Structure constant $\beta^1_{2, 4} = 0$ in `cyclicEightSchurRing`. -/
@[simp] theorem structConst_cyclicEightB2_cyclicEightB4_cyclicEightB1 :
    structConst cyclicEightB2 cyclicEightB4 cyclicEightB1 = 0 := by
  rw [structConst_eq_ncard_of_mem_basicSets cyclicEightB2_mem_basicSets
    cyclicEightB4_mem_basicSets cyclicEightB1_mem_basicSets
    (g := cyclicEightGen ^ 1) (Or.inl rfl),
    ncard_mul_pairs_cyclicEight]
  decide

/-- Structure constant $\beta^3_{2, 4} = 0$ in `cyclicEightSchurRing`. -/
@[simp] theorem structConst_cyclicEightB2_cyclicEightB4_cyclicEightB3 :
    structConst cyclicEightB2 cyclicEightB4 cyclicEightB3 = 0 := by
  rw [structConst_eq_ncard_of_mem_basicSets cyclicEightB2_mem_basicSets
    cyclicEightB4_mem_basicSets cyclicEightB3_mem_basicSets
    (g := cyclicEightGen ^ 2) (Or.inl rfl),
    ncard_mul_pairs_cyclicEight]
  decide

/-- Structure constant $\beta^4_{2, 4} = 0$ in `cyclicEightSchurRing`. -/
@[simp] theorem structConst_cyclicEightB2_cyclicEightB4_cyclicEightB4 :
    structConst cyclicEightB2 cyclicEightB4 cyclicEightB4 = 0 := by
  rw [structConst_eq_ncard_of_mem_basicSets cyclicEightB2_mem_basicSets
    cyclicEightB4_mem_basicSets cyclicEightB4_mem_basicSets (g := cyclicEightGen ^ 4) rfl,
    ncard_mul_pairs_cyclicEight]
  decide

/-- Structure constant $\beta^1_{2, 3} = 2$ ($\beta^{\mathrm{red}}_{\mathrm{blue}, \mathrm{green}}
= 2$) in `cyclicEightSchurRing`. -/
@[simp] theorem structConst_cyclicEightB2_cyclicEightB3_cyclicEightB1 :
    structConst cyclicEightB2 cyclicEightB3 cyclicEightB1 = 2 := by
  rw [structConst_eq_ncard_of_mem_basicSets cyclicEightB2_mem_basicSets
    cyclicEightB3_mem_basicSets cyclicEightB1_mem_basicSets
    (g := cyclicEightGen ^ 1) (Or.inl rfl),
    ncard_mul_pairs_cyclicEight]
  decide

/-- Structure constant $\beta^4_{2, 1} = 2$ ($\beta^{\mathrm{black}}_{\mathrm{blue}, \mathrm{red}}
= 2$) in `cyclicEightSchurRing`. -/
@[simp] theorem structConst_cyclicEightB2_cyclicEightB1_cyclicEightB4 :
    structConst cyclicEightB2 cyclicEightB1 cyclicEightB4 = 2 := by
  rw [structConst_eq_ncard_of_mem_basicSets cyclicEightB2_mem_basicSets
    cyclicEightB1_mem_basicSets cyclicEightB4_mem_basicSets (g := cyclicEightGen ^ 4) rfl,
    ncard_mul_pairs_cyclicEight]
  decide

/-- Every red arc $(u, v)$ in $\mathrm{Cay}(\Gamma, B_1)$ has exactly $2$ two-step walks
consisting of a blue arc in $\mathrm{Cay}(\Gamma, B_2)$ followed by a green edge in
$\mathrm{Cay}(\Gamma, B_3)$. -/
theorem ncard_twoStepWalk_cyclicEightB2_cyclicEightB3_cyclicEightB1
    {u v : Multiplicative (ZMod 8)}
    (huv : (Digraph.cayley (Multiplicative (ZMod 8)) cyclicEightB1).Adj u v) :
    {w : Multiplicative (ZMod 8) |
      (Digraph.cayley (Multiplicative (ZMod 8)) cyclicEightB2).Adj u w ∧
        (Digraph.cayley (Multiplicative (ZMod 8)) cyclicEightB3).Adj w v}.ncard = 2 := by
  rw [SchurRing.ncard_twoStepWalk_eq_structConst cyclicEightB2_mem_basicSets
    cyclicEightB3_mem_basicSets cyclicEightB1_mem_basicSets huv,
    structConst_cyclicEightB2_cyclicEightB3_cyclicEightB1]

/-- Every black edge $(u, v)$ in $\mathrm{Cay}(\Gamma, B_4)$ has exactly $2$ two-step walks
consisting of a blue arc in $\mathrm{Cay}(\Gamma, B_2)$ followed by a red arc in
$\mathrm{Cay}(\Gamma, B_1)$. -/
theorem ncard_twoStepWalk_cyclicEightB2_cyclicEightB1_cyclicEightB4
    {u v : Multiplicative (ZMod 8)}
    (huv : (Digraph.cayley (Multiplicative (ZMod 8)) cyclicEightB4).Adj u v) :
    {w : Multiplicative (ZMod 8) |
      (Digraph.cayley (Multiplicative (ZMod 8)) cyclicEightB2).Adj u w ∧
        (Digraph.cayley (Multiplicative (ZMod 8)) cyclicEightB1).Adj w v}.ncard = 2 := by
  rw [SchurRing.ncard_twoStepWalk_eq_structConst cyclicEightB2_mem_basicSets
    cyclicEightB1_mem_basicSets cyclicEightB4_mem_basicSets huv,
    structConst_cyclicEightB2_cyclicEightB1_cyclicEightB4]

/-- The identity basic Cayley graph `basicCayleyDigraph cyclicEightB0` consists precisely of
self-loops `(u, u)` (Figure 1, top-left panel). -/
theorem basicCayleyDigraph_cyclicEightB0_adj_iff (u v : Multiplicative (ZMod 8)) :
    (basicCayleyDigraph cyclicEightB0).Adj u v ↔ u = v := by
  rw [basicCayleyDigraph_adj, mem_cyclicEightB0_iff, inv_mul_eq_one]

/-- Reversing the red basic Cayley digraph `basicCayleyDigraph cyclicEightB1` produces the blue
basic Cayley digraph `basicCayleyDigraph cyclicEightB2` (Figure 1, top-middle/right panels). -/
theorem reverse_basicCayleyDigraph_cyclicEightB1 :
    (basicCayleyDigraph cyclicEightB1).reverse = basicCayleyDigraph cyclicEightB2 := by
  rw [basicCayleyDigraph_def, basicCayleyDigraph_def, Digraph.reverse_cayley, inv_cyclicEightB1]

/-- The green basic Cayley graph `basicCayleyDigraph cyclicEightB3` is symmetric (undirected,
Figure 1, bottom-left panel). -/
theorem reverse_basicCayleyDigraph_cyclicEightB3 :
    (basicCayleyDigraph cyclicEightB3).reverse = basicCayleyDigraph cyclicEightB3 := by
  rw [basicCayleyDigraph_def, Digraph.reverse_cayley, inv_cyclicEightB3]

/-- The black basic Cayley graph `basicCayleyDigraph cyclicEightB4` is symmetric (undirected
antipodal matching, Figure 1, bottom-right panel). -/
theorem reverse_basicCayleyDigraph_cyclicEightB4 :
    (basicCayleyDigraph cyclicEightB4).reverse = basicCayleyDigraph cyclicEightB4 := by
  rw [basicCayleyDigraph_def, Digraph.reverse_cayley, inv_cyclicEightB4]

/-- Every non-identity basic Cayley graph of `cyclicEightSchurRing` is loopless (Figure 2). -/
theorem isLoopless_basicCayleyDigraph_nonid {B : Set (Multiplicative (ZMod 8))}
    (hB : B ∈ ({cyclicEightB1, cyclicEightB2, cyclicEightB3, cyclicEightB4} :
      Set (Set (Multiplicative (ZMod 8))))) :
    (basicCayleyDigraph B).IsLoopless := by
  rw [basicCayleyDigraph_def, Digraph.isLoopless_cayley_iff]
  rcases hB with rfl | rfl | rfl | rfl
  · rw [mem_cyclicEightB1_iff]; decide
  · rw [mem_cyclicEightB2_iff]; decide
  · rw [mem_cyclicEightB3_iff]; decide
  · rw [mem_cyclicEightB4_iff]; decide

/-- **Colour-graph arc partition**: every distinct ordered pair of vertices $u \neq v$ in
`Multiplicative (ZMod 8)` is a directed arc of `Digraph.cayley (Multiplicative (ZMod 8)) B` for a
unique non-identity basic set $B \in \{B_1, B_2, B_3, B_4\}$ of `cyclicEightSchurRing`. -/
theorem existsUnique_nonid_basicCayley_adj_cyclicEight {u v : Multiplicative (ZMod 8)}
    (huv : u ≠ v) :
    ∃! B ∈ ({cyclicEightB1, cyclicEightB2, cyclicEightB3, cyclicEightB4} :
      Set (Set (Multiplicative (ZMod 8)))),
      (Digraph.cayley (Multiplicative (ZMod 8)) B).Adj u v := by
  obtain ⟨B, ⟨hBS, hmem⟩, huniq⟩ := cyclicEightSchurRing.existsUnique_mem_basicSets (u⁻¹ * v)
  have hBne0 : B ≠ cyclicEightB0 := fun h0 ↦ by
    rw [h0, mem_cyclicEightB0_iff, inv_mul_eq_one] at hmem
    exact huv hmem
  have hBnonid : B ∈ ({cyclicEightB1, cyclicEightB2, cyclicEightB3, cyclicEightB4} :
      Set (Set (Multiplicative (ZMod 8)))) := by
    rw [basicSets_cyclicEightSchurRing] at hBS
    rcases hBS with rfl | hrest
    · exact absurd rfl hBne0
    · exact hrest
  refine ⟨B, ⟨hBnonid, hmem⟩, fun C ⟨hCnonid, hCad⟩ ↦ huniq C ⟨?_, hCad⟩⟩
  rw [basicSets_cyclicEightSchurRing]
  exact Or.inr hCnonid

end CyclicEight

/-! ### 3. The $D_7$ GAP Calculation and GRR Verification (Section 1.6) -/

section DihedralSeven

/-- Generator relation $a^2 = 1$ for `sr 0 : DihedralGroup 7`. -/
theorem sr_zero_sq : (DihedralGroup.sr (0 : ZMod 7)) ^ 2 = 1 := by decide

/-- Generator relation $b^7 = 1$ for `r 1 : DihedralGroup 7`. -/
theorem r_one_pow_seven : (DihedralGroup.r (1 : ZMod 7)) ^ 7 = 1 := by decide

/-- Presentation relation $(ab)^2 = 1$ in `DihedralGroup 7`. -/
theorem sr_zero_mul_r_one_sq :
    (DihedralGroup.sr (0 : ZMod 7) * DihedralGroup.r (1 : ZMod 7)) ^ 2 = 1 := by decide

/-- Presentation relation $a \cdot b^k = ab^k$ in `DihedralGroup 7`, identifying `sr 0` with $a$
and `r 1` with $b$. -/
theorem sr_zero_mul_r_one_pow (k : ℕ) :
    DihedralGroup.sr (0 : ZMod 7) * DihedralGroup.r (1 : ZMod 7) ^ k =
      DihedralGroup.sr (k : ZMod 7) := by
  rw [DihedralGroup.r_pow, DihedralGroup.sr_mul_r, zero_add, one_mul]

/-- The $5$-element connecting set $C = \{a, ab, ab^3, b, b^6\}$ in `DihedralGroup 7`. -/
def dihedralSevenConnSet : Set (DihedralGroup 7) :=
  {.sr 0, .sr 1, .sr 3, .r 1, .r 6}

/-- Definitional unfolding of `dihedralSevenConnSet`. -/
theorem dihedralSevenConnSet_def :
    dihedralSevenConnSet = ({.sr 0, .sr 1, .sr 3, .r 1, .r 6} : Set (DihedralGroup 7)) := by
  rfl

/-- Membership characterization for `dihedralSevenConnSet`. -/
@[simp, grind =] theorem mem_dihedralSevenConnSet_iff (g : DihedralGroup 7) :
    g ∈ dihedralSevenConnSet ↔
      g = .sr 0 ∨ g = .sr 1 ∨ g = .sr 3 ∨ g = .r 1 ∨ g = .r 6 := by
  rfl

/-- The identity element $1$ does not lie in `dihedralSevenConnSet`. -/
theorem one_notMem_dihedralSevenConnSet :
    (1 : DihedralGroup 7) ∉ dihedralSevenConnSet := by
  rw [mem_dihedralSevenConnSet_iff]
  decide

/-- The connecting set `dihedralSevenConnSet` is inverse-closed ($C^{-1} = C$). -/
@[simp] theorem inv_dihedralSevenConnSet :
    dihedralSevenConnSet⁻¹ = dihedralSevenConnSet := by
  ext g
  rw [Set.mem_inv, mem_dihedralSevenConnSet_iff, mem_dihedralSevenConnSet_iff]
  revert g; decide

/-- The connecting set `dihedralSevenConnSet` has cardinality $5$. -/
@[simp] theorem ncard_dihedralSevenConnSet : dihedralSevenConnSet.ncard = 5 := by
  rw [dihedralSevenConnSet_def,
    Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide),
    Set.ncard_insert_of_notMem (by decide),
    Set.ncard_singleton]

/-- The connecting set `dihedralSevenConnSet` generates `DihedralGroup 7`. -/
theorem closure_dihedralSevenConnSet : Subgroup.closure dihedralSevenConnSet = ⊤ := by
  rw [eq_top_iff]
  rintro g -
  have hsr0 : DihedralGroup.sr (0 : ZMod 7) ∈ Subgroup.closure dihedralSevenConnSet :=
    Subgroup.subset_closure (Or.inl rfl)
  have hr1 : DihedralGroup.r (1 : ZMod 7) ∈ Subgroup.closure dihedralSevenConnSet :=
    Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  rcases g with k | k
  · have hk : DihedralGroup.r (1 : ZMod 7) ^ k.val = DihedralGroup.r k := by
      rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val]
    exact hk ▸ Subgroup.pow_mem _ hr1 k.val
  · have hk : DihedralGroup.sr (0 : ZMod 7) * DihedralGroup.r (1 : ZMod 7) ^ k.val =
        DihedralGroup.sr k := by
      rw [sr_zero_mul_r_one_pow, ZMod.natCast_zmod_val]
    exact hk ▸ Subgroup.mul_mem _ hsr0 (Subgroup.pow_mem _ hr1 k.val)

/-- Level-$2$ support $\{a, ab, b^2, ab^4, b^5, ab^6\}$ appearing with coefficient $2$ in
$\overline{C}^2$. -/
def dihedralSevenLevelTwoSet : Set (DihedralGroup 7) :=
  {.sr 0, .sr 1, .r 2, .sr 4, .r 5, .sr 6}

/-- Definitional unfolding of `dihedralSevenLevelTwoSet`. -/
theorem dihedralSevenLevelTwoSet_def :
    dihedralSevenLevelTwoSet =
      ({.sr 0, .sr 1, .r 2, .sr 4, .r 5, .sr 6} : Set (DihedralGroup 7)) := by
  rfl

/-- Membership characterization for `dihedralSevenLevelTwoSet`. -/
@[simp, grind =] theorem mem_dihedralSevenLevelTwoSet_iff (g : DihedralGroup 7) :
    g ∈ dihedralSevenLevelTwoSet ↔
      g = .sr 0 ∨ g = .sr 1 ∨ g = .r 2 ∨ g = .sr 4 ∨ g = .r 5 ∨ g = .sr 6 := by
  rfl

/-- Support $\{a, b^2, b^4, ab^4, b^5, b^6\}$ of the product $x y = ab^2 \cdot y$ in the $D_7$
calculation. -/
def dihedralSevenProdSet : Set (DihedralGroup 7) :=
  {.sr 0, .r 2, .r 4, .sr 4, .r 5, .r 6}

/-- Definitional unfolding of `dihedralSevenProdSet`. -/
theorem dihedralSevenProdSet_def :
    dihedralSevenProdSet =
      ({.sr 0, .r 2, .r 4, .sr 4, .r 5, .r 6} : Set (DihedralGroup 7)) := by
  rfl

/-- Membership characterization for `dihedralSevenProdSet`. -/
@[simp, grind =] theorem mem_dihedralSevenProdSet_iff (g : DihedralGroup 7) :
    g ∈ dihedralSevenProdSet ↔
      g = .sr 0 ∨ g = .r 2 ∨ g = .r 4 ∨ g = .sr 4 ∨ g = .r 5 ∨ g = .r 6 := by
  rfl

private theorem simpleQuantity_dihedralSevenConnSet_eq :
    simpleQuantity dihedralSevenConnSet =
      MonoidAlgebra.single (.sr 0) 1 + MonoidAlgebra.single (.sr 1) 1 +
        MonoidAlgebra.single (.sr 3) 1 + MonoidAlgebra.single (.r 1) 1 +
        MonoidAlgebra.single (.r 6) 1 := by
  have hcoe : dihedralSevenConnSet =
      (({.sr 0, .sr 1, .sr 3, .r 1, .r 6} : Finset (DihedralGroup 7)) :
        Set (DihedralGroup 7)) := by
    rw [dihedralSevenConnSet_def]
    simp only [Finset.coe_insert, Finset.coe_singleton]
  rw [hcoe, simpleQuantity_coe_finset]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

/-- Exact expansion of $\overline{C}^2$ in $\mathbb{Z}[D_7]$, matching the GAP calculation:
$5 \cdot 1 + 4 ab^2 + 2(a + ab + b^2 + ab^4 + b^5 + ab^6) + (b + b^3 + b^4 + b^6)$. -/
theorem sq_simpleQuantity_dihedralSevenConnSet :
    simpleQuantity dihedralSevenConnSet ^ 2 =
      5 • (1 : MonoidAlgebra ℤ (DihedralGroup 7)) +
        4 • MonoidAlgebra.single (.sr 2) 1 +
        2 • MonoidAlgebra.single (.sr 0) 1 +
        2 • MonoidAlgebra.single (.sr 1) 1 +
        2 • MonoidAlgebra.single (.r 2) 1 +
        2 • MonoidAlgebra.single (.sr 4) 1 +
        2 • MonoidAlgebra.single (.r 5) 1 +
        2 • MonoidAlgebra.single (.sr 6) 1 +
        MonoidAlgebra.single (.r 3) 1 +
        MonoidAlgebra.single (.r 1) 1 +
        MonoidAlgebra.single (.r 4) 1 +
        MonoidAlgebra.single (.r 6) 1 := by
  rw [sq, simpleQuantity_dihedralSevenConnSet_eq]
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul,
    DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr,
    DihedralGroup.r_mul_r]
  ext g
  have h1 : (1 : DihedralGroup 7) = .r 0 := rfl
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, h1]
  revert g; decide

/-- Exact coefficient formula for $\overline{C}^2$ at every $g \in D_7$. -/
theorem coeff_sq_simpleQuantity_dihedralSevenConnSet (g : DihedralGroup 7) :
    (simpleQuantity dihedralSevenConnSet ^ 2).coeff g =
      if g = 1 then 5
      else if g = .sr 2 then 4
      else if g = .sr 0 ∨ g = .sr 1 ∨ g = .r 2 ∨ g = .sr 4 ∨ g = .r 5 ∨ g = .sr 6 then 2
      else if g = .r 1 ∨ g = .r 3 ∨ g = .r 4 ∨ g = .r 6 then 1
      else 0 := by
  rw [sq_simpleQuantity_dihedralSevenConnSet]
  have h1 : (1 : DihedralGroup 7) = .r 0 := rfl
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, h1]
  revert g; decide

/-- By the Schur--Wielandt principle applied at coefficient $4$ of $\overline{C}^2$, the element
$x = ab^2$ (`sr 2`) belongs to $\langle\langle C \rangle\rangle$. -/
theorem single_sr_two_mem_ofSet_dihedralSevenConnSet :
    MonoidAlgebra.single (.sr 2) 1 ∈ ofSet dihedralSevenConnSet := by
  let S := ofSet dihedralSevenConnSet
  have hx2 : simpleQuantity dihedralSevenConnSet ^ 2 ∈ S :=
    S.pow_mem (simpleQuantity_mem_ofSet _) 2
  have hl : levelSet (simpleQuantity dihedralSevenConnSet ^ 2) 4 =
      MonoidAlgebra.single (.sr 2) 1 := by
    rw [← simpleQuantity_singleton]
    refine levelSet_eq_simpleQuantity (Set.ext fun g ↦ ?_)
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
      coeff_sq_simpleQuantity_dihedralSevenConnSet]
    revert g; decide
  exact hl ▸ S.levelSet_mem hx2 4

/-- The element $ab^2$ (`sr 2`) is isolated in $\langle\langle C \rangle\rangle$. -/
theorem isIsolated_sr_two_ofSet_dihedralSevenConnSet :
    (ofSet dihedralSevenConnSet).IsIsolated (.sr 2) :=
  isIsolated_iff_single_mem.mpr single_sr_two_mem_ofSet_dihedralSevenConnSet

/-- By the Schur--Wielandt principle applied at coefficient $2$ of $\overline{C}^2$,
$y = a + ab + b^2 + ab^4 + b^5 + ab^6$ belongs to $\langle\langle C \rangle\rangle$. -/
theorem simpleQuantity_dihedralSevenLevelTwoSet_mem_ofSet :
    simpleQuantity dihedralSevenLevelTwoSet ∈ ofSet dihedralSevenConnSet := by
  let S := ofSet dihedralSevenConnSet
  have hx2 : simpleQuantity dihedralSevenConnSet ^ 2 ∈ S :=
    S.pow_mem (simpleQuantity_mem_ofSet _) 2
  have hl : levelSet (simpleQuantity dihedralSevenConnSet ^ 2) 2 =
      simpleQuantity dihedralSevenLevelTwoSet := by
    refine levelSet_eq_simpleQuantity (Set.ext fun g ↦ ?_)
    simp only [Set.mem_ofPred_eq, coeff_sq_simpleQuantity_dihedralSevenConnSet,
      mem_dihedralSevenLevelTwoSet_iff]
    revert g; decide
  exact hl ▸ S.levelSet_mem hx2 2

private theorem simpleQuantity_dihedralSevenLevelTwoSet_eq :
    simpleQuantity dihedralSevenLevelTwoSet =
      MonoidAlgebra.single (.sr 0) 1 + MonoidAlgebra.single (.sr 1) 1 +
        MonoidAlgebra.single (.r 2) 1 + MonoidAlgebra.single (.sr 4) 1 +
        MonoidAlgebra.single (.r 5) 1 + MonoidAlgebra.single (.sr 6) 1 := by
  have hcoe : dihedralSevenLevelTwoSet =
      (({.sr 0, .sr 1, .r 2, .sr 4, .r 5, .sr 6} : Finset (DihedralGroup 7)) :
        Set (DihedralGroup 7)) := by
    rw [dihedralSevenLevelTwoSet_def]
    simp only [Finset.coe_insert, Finset.coe_singleton]
  rw [hcoe, simpleQuantity_coe_finset]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

private theorem simpleQuantity_dihedralSevenProdSet_eq :
    simpleQuantity dihedralSevenProdSet =
      MonoidAlgebra.single (.sr 0) 1 + MonoidAlgebra.single (.r 2) 1 +
        MonoidAlgebra.single (.r 4) 1 + MonoidAlgebra.single (.sr 4) 1 +
        MonoidAlgebra.single (.r 5) 1 + MonoidAlgebra.single (.r 6) 1 := by
  have hcoe : dihedralSevenProdSet =
      (({.sr 0, .r 2, .r 4, .sr 4, .r 5, .r 6} : Finset (DihedralGroup 7)) :
        Set (DihedralGroup 7)) := by
    rw [dihedralSevenProdSet_def]
    simp only [Finset.coe_insert, Finset.coe_singleton]
  rw [hcoe, simpleQuantity_coe_finset]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  abel

private theorem single_sr_two_mul_dihedralSevenLevelTwoSet :
    MonoidAlgebra.single (.sr 2) 1 * simpleQuantity dihedralSevenLevelTwoSet =
      simpleQuantity dihedralSevenProdSet := by
  rw [simpleQuantity_dihedralSevenLevelTwoSet_eq, simpleQuantity_dihedralSevenProdSet_eq]
  simp only [mul_add, MonoidAlgebra.single_mul_single, one_mul,
    DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_r]
  ext g
  simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  revert g; decide

/-- The product $xy = a + b^2 + b^4 + ab^4 + b^5 + b^6$ belongs to
$\langle\langle C \rangle\rangle$. -/
theorem simpleQuantity_dihedralSevenProdSet_mem_ofSet :
    simpleQuantity dihedralSevenProdSet ∈ ofSet dihedralSevenConnSet := by
  rw [← single_sr_two_mul_dihedralSevenLevelTwoSet]
  exact (ofSet dihedralSevenConnSet).mul_mem
    single_sr_two_mem_ofSet_dihedralSevenConnSet
    simpleQuantity_dihedralSevenLevelTwoSet_mem_ofSet

/-- The Schur ring $\langle\langle C \rangle\rangle$ generated by
$C = \{a, ab, ab^3, b, b^6\} \subseteq D_7$ is trivial. -/
theorem isTrivial_ofSet_dihedralSevenConnSet :
    (ofSet dihedralSevenConnSet).IsTrivial := by
  let S := ofSet dihedralSevenConnSet
  have hxy_mem : simpleQuantity dihedralSevenProdSet ∈ S :=
    simpleQuantity_dihedralSevenProdSet_mem_ofSet
  have hxy_inv_mem : groupInv (simpleQuantity dihedralSevenProdSet) ∈ S :=
    S.groupInv_mem hxy_mem
  have hinv_eq : groupInv (simpleQuantity dihedralSevenProdSet) =
      MonoidAlgebra.single (.sr 0) 1 + MonoidAlgebra.single (.r 5) 1 +
        MonoidAlgebra.single (.r 3) 1 + MonoidAlgebra.single (.sr 4) 1 +
        MonoidAlgebra.single (.r 2) 1 + MonoidAlgebra.single (.r 1) 1 := by
    rw [simpleQuantity_dihedralSevenProdSet_eq]
    simp only [map_add, groupInv_single]
    have hsr0 : (DihedralGroup.sr (0 : ZMod 7))⁻¹ = .sr 0 := by decide
    have hr2 : (DihedralGroup.r (2 : ZMod 7))⁻¹ = .r 5 := by decide
    have hr4 : (DihedralGroup.r (4 : ZMod 7))⁻¹ = .r 3 := by decide
    have hsr4 : (DihedralGroup.sr (4 : ZMod 7))⁻¹ = .sr 4 := by decide
    have hr5 : (DihedralGroup.r (5 : ZMod 7))⁻¹ = .r 2 := by decide
    have hr6 : (DihedralGroup.r (6 : ZMod 7))⁻¹ = .r 1 := by decide
    rw [hsr0, hr2, hr4, hsr4, hr5, hr6]
  have hcommon : levelSet
      (simpleQuantity dihedralSevenProdSet +
        groupInv (simpleQuantity dihedralSevenProdSet)) 2 =
      MonoidAlgebra.single (.sr 0) 1 + MonoidAlgebra.single (.sr 4) 1 +
        MonoidAlgebra.single (.r 2) 1 + MonoidAlgebra.single (.r 5) 1 := by
    have hsum_eq :
        levelSet (simpleQuantity dihedralSevenProdSet +
          groupInv (simpleQuantity dihedralSevenProdSet)) 2 =
          simpleQuantity ({.sr 0, .sr 4, .r 2, .r 5} : Set (DihedralGroup 7)) := by
      refine levelSet_eq_simpleQuantity (Set.ext fun g ↦ ?_)
      rw [Set.mem_ofPred_eq, MonoidAlgebra.coeff_add, Finsupp.add_apply, hinv_eq,
        simpleQuantity_dihedralSevenProdSet_eq]
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert g; decide
    have hcoe : ({.sr 0, .sr 4, .r 2, .r 5} : Set (DihedralGroup 7)) =
        (({.sr 0, .sr 4, .r 2, .r 5} : Finset (DihedralGroup 7)) :
          Set (DihedralGroup 7)) := by
      simp only [Finset.coe_insert, Finset.coe_singleton]
    rw [hsum_eq, hcoe, simpleQuantity_coe_finset]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    abel
  have hcommon_mem :
      MonoidAlgebra.single (.sr 0) 1 + MonoidAlgebra.single (.sr 4) 1 +
        MonoidAlgebra.single (.r 2) 1 + MonoidAlgebra.single (.r 5) 1 ∈ S := by
    rw [← hcommon]
    exact S.levelSet_mem (S.add_mem hxy_mem hxy_inv_mem) 2
  have hpair_mem : MonoidAlgebra.single (.r 1) 1 + MonoidAlgebra.single (.r 3) 1 ∈ S := by
    have hsub : groupInv (simpleQuantity dihedralSevenProdSet) -
        (MonoidAlgebra.single (.sr 0) 1 + MonoidAlgebra.single (.sr 4) 1 +
          MonoidAlgebra.single (.r 2) 1 + MonoidAlgebra.single (.r 5) 1) =
        MonoidAlgebra.single (.r 1) 1 + MonoidAlgebra.single (.r 3) 1 := by
      rw [hinv_eq]
      abel
    exact hsub ▸ S.sub_mem hxy_inv_mem hcommon_mem
  have hr1_iso : S.IsIsolated (.r 1) := by
    have hne : DihedralGroup.r (1 : ZMod 7) ≠ .r 3 := by decide
    rcases S.mem_basicElements_or_isolated_of_pair hne hpair_mem with _ | ⟨hr1, _⟩
    · have hsq_mem : (MonoidAlgebra.single (DihedralGroup.r (1 : ZMod 7)) (1 : ℤ) +
          MonoidAlgebra.single (.r 3) 1) ^ 2 ∈ S := S.pow_mem hpair_mem 2
      have hsq_eq : (MonoidAlgebra.single (DihedralGroup.r (1 : ZMod 7)) (1 : ℤ) +
          MonoidAlgebra.single (.r 3) 1) ^ 2 =
          MonoidAlgebra.single (.r 2) 1 + 2 • MonoidAlgebra.single (.r 4) 1 +
            MonoidAlgebra.single (.r 6) 1 := by
        rw [sq]
        simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul,
          DihedralGroup.r_mul_r]
        ext g
        simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
        revert g; decide
      have hr4_lvl : levelSet
          ((MonoidAlgebra.single (DihedralGroup.r (1 : ZMod 7)) (1 : ℤ) +
            MonoidAlgebra.single (.r 3) 1) ^ 2) 2 =
          MonoidAlgebra.single (.r 4) 1 := by
        rw [← simpleQuantity_singleton (g := (.r 4 : DihedralGroup 7))]
        refine levelSet_eq_simpleQuantity (Set.ext fun g ↦ ?_)
        rw [Set.mem_ofPred_eq, hsq_eq]
        simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          Set.mem_singleton_iff]
        revert g; decide
      have hr4_iso : S.IsIsolated (.r 4) :=
        isIsolated_iff_single_mem.mpr (hr4_lvl ▸ S.levelSet_mem hsq_mem 2)
      have hpow : DihedralGroup.r (4 : ZMod 7) ^ 2 = .r 1 := by decide
      exact hpow ▸ hr4_iso.pow 2
    · exact hr1
  have hsr0_iso : S.IsIsolated (.sr 0) := by
    have hprod : DihedralGroup.sr (2 : ZMod 7) * DihedralGroup.r 1 ^ 5 = .sr 0 := by decide
    exact hprod ▸ isIsolated_sr_two_ofSet_dihedralSevenConnSet.mul (hr1_iso.pow 5)
  refine isTrivial_of_closure_eq_top (X := {.sr 0, .r 1}) ?_ ?_
  · rw [eq_top_iff]
    rintro g -
    have ha : DihedralGroup.sr (0 : ZMod 7) ∈
        Subgroup.closure ({.sr 0, .r 1} : Set (DihedralGroup 7)) :=
      Subgroup.subset_closure (Or.inl rfl)
    have hb : DihedralGroup.r (1 : ZMod 7) ∈
        Subgroup.closure ({.sr 0, .r 1} : Set (DihedralGroup 7)) :=
      Subgroup.subset_closure (Or.inr rfl)
    rcases g with k | k
    · have hk : DihedralGroup.r (1 : ZMod 7) ^ k.val = .r k := by
        rw [DihedralGroup.r_pow, one_mul, ZMod.natCast_zmod_val]
      exact hk ▸ Subgroup.pow_mem _ hb k.val
    · have hk : DihedralGroup.sr (0 : ZMod 7) * DihedralGroup.r (1 : ZMod 7) ^ k.val =
          .sr k := by
        rw [sr_zero_mul_r_one_pow, ZMod.natCast_zmod_val]
      exact hk ▸ Subgroup.mul_mem _ ha (Subgroup.pow_mem _ hb k.val)
  · rintro g (rfl | rfl)
    · exact hsr0_iso
    · exact hr1_iso

/-- The Schur ring `ofSet dihedralSevenConnSet` is the top (finest) Schur ring on
`DihedralGroup 7`. -/
theorem ofSet_dihedralSevenConnSet_eq_top :
    ofSet dihedralSevenConnSet = ⊤ :=
  isTrivial_iff_eq_top.mp isTrivial_ofSet_dihedralSevenConnSet

/-- The $5$-regular Cayley graph $\mathrm{Cay}(D_7, \{a, ab, ab^3, b, b^6\})$ is a graphical
regular representation (GRR) of `DihedralGroup 7`. -/
theorem isGRR_mulCayley_dihedralSevenConnSet :
    (SimpleGraph.mulCayley dihedralSevenConnSet).IsGRR (DihedralGroup 7) :=
  SchurRing.isGRR_mulCayley_of_isTrivial_ofSet inv_dihedralSevenConnSet
    isTrivial_ofSet_dihedralSevenConnSet

end DihedralSeven

end Papers.arxiv_2401_02305

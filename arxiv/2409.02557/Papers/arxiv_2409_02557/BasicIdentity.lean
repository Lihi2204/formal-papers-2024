module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Abramov, "Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity",
arXiv:2409.02557, https://arxiv.org/abs/2409.02557. Original paper copyright (c) 2024 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2409_02557.Defs

import Mathlib.Data.List.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# General Affine Group `GA(1,5)` and Basic Identity for Ternary Commutators

Formalization of Section 3 (`main.tex`, lines 346–452) of
Viktor Abramov, *Ternary Associativity and Ternary Lie Algebra at Cube Root of Unity*
(`arXiv:2409.02557`).

## Main declarations

* `gaSigma`, `gaTau`: the generating cycles `σ = (1 2 3 4 5)` and `τ = (2 4 5 3)` of the
  general affine group `GA(1,5)` acting on `Fin 5` (0-based indexing), together with their exact
  presentation relations (`gaSigma_pow_five`, `gaTau_pow_four`, `gaTau_conj_gaSigma`,
  `gaTau_inv_conj_gaSigma`, and `gaTau_conj_gaSigma_ne_sq`).
* `gaOrbit`, `gaOrbit0`, `gaOrbit1`, `gaOrbit2`, `gaOrbit3`: the four 5-element right-cyclic
  orbits (`\label{first 5}`–`\label{fourth 5}`) partitioning `GA(1,5)`.
* `gaSubgroup`, `dihedralTenSubgroup`: the subgroups `GA(1,5) = ⟨σ, τ⟩` of order `20` and
  `D_{10} = ⟨σ, τ^2⟩ ≤ GA(1,5)` of order `10`, and `sum_gaSubgroup_eq_basicIdentityExpr`
  identifying the sum over `GA(1,5)` with the 20-term left-hand side of the basic identity
  (`\label{Z_4}`).
* `basicIdentityExpr_eq_zero_of_firstKind`, `basicIdentityExpr_eq_zero_of_secondKind`,
  `theorem_one_firstKind`, `theorem_one_secondKind`, `theorem_one`, and
  `ternaryBracket_isTernaryOmegaLieAlgebra`: Theorem 1 (`\label{theorem identity}`), proving
  that the ternary commutator at a primitive cube root of unity `ω` satisfies the 20-term basic
  identity under ternary associativity of either the first or second kind, equipping any ternary
  algebra with the structure of a ternary `ω`-Lie algebra.
-/

@[expose] public section

namespace Papers.arxiv_2409_02557

open Complex

/-! ### 1. Generators and Presentation of `GA(1,5)` in `S_5` -/

/-- The 5-cycle `σ = (1 2 3 4 5)` in 0-based indexing (`0 ↦ 1 ↦ 2 ↦ 3 ↦ 4 ↦ 0`). -/
def gaSigma : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 0
  invFun
    | 0 => 4
    | 1 => 0
    | 2 => 1
    | 3 => 2
    | 4 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- The 4-cycle `τ = (2 4 5 3)` in 0-based indexing (`0 ↦ 0, 1 ↦ 3, 2 ↦ 1, 3 ↦ 4, 4 ↦ 2`). -/
def gaTau : Equiv.Perm (Fin 5) where
  toFun
    | 0 => 0
    | 1 => 3
    | 2 => 1
    | 3 => 4
    | 4 => 2
  invFun
    | 0 => 0
    | 1 => 2
    | 2 => 4
    | 3 => 1
    | 4 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Explicit values of `gaSigma` on `Fin 5` (`σ(1)=2, σ(2)=3, σ(3)=4, σ(4)=5, σ(5)=1`). -/
theorem gaSigma_apply :
    gaSigma 0 = 1 ∧ gaSigma 1 = 2 ∧ gaSigma 2 = 3 ∧ gaSigma 3 = 4 ∧ gaSigma 4 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Explicit values of `gaTau` on `Fin 5` (`τ(1)=1, τ(2)=4, τ(3)=2, τ(4)=5, τ(5)=3`). -/
theorem gaTau_apply :
    gaTau 0 = 0 ∧ gaTau 1 = 3 ∧ gaTau 2 = 1 ∧ gaTau 3 = 4 ∧ gaTau 4 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `σ ^ 5 = 1`. -/
@[simp]
theorem gaSigma_pow_five : gaSigma ^ 5 = 1 := by
  ext x
  fin_cases x <;> rfl

/-- `τ ^ 4 = 1`. -/
@[simp]
theorem gaTau_pow_four : gaTau ^ 4 = 1 := by
  ext x
  fin_cases x <;> rfl

/-- Under left-action composition `(f * g) x = f (g x)`, `τ * σ * τ⁻¹ = σ ^ 3`. -/
theorem gaTau_conj_gaSigma : gaTau * gaSigma * gaTau⁻¹ = gaSigma ^ 3 := by
  ext x
  fin_cases x <;> rfl

/-- Under left-action composition `(f * g) x = f (g x)`, `τ⁻¹ * σ * τ = σ ^ 2`. -/
theorem gaTau_inv_conj_gaSigma : gaTau⁻¹ * gaSigma * gaTau = gaSigma ^ 2 := by
  ext x
  fin_cases x <;> rfl

/-- In standard left-action composition, `τ * σ * τ⁻¹ ≠ σ ^ 2` (in contrast to the right-action
convention written in `main.tex` line 369). -/
theorem gaTau_conj_gaSigma_ne_sq : gaTau * gaSigma * gaTau⁻¹ ≠ gaSigma ^ 2 := by
  decide

/-- The element `gaSigma` has multiplicative order `5`. -/
theorem orderOf_gaSigma : orderOf gaSigma = 5 :=
  @orderOf_eq_prime _ _ gaSigma 5 ⟨by decide⟩ gaSigma_pow_five (by decide)

/-- The element `gaTau` has multiplicative order `4`. -/
theorem orderOf_gaTau : orderOf gaTau = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime gaTau_pow_four fun p hp hdvd ↦ ?_
  have hp2 : p = 2 := by
    have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · rfl
    · exact absurd hdvd (by decide)
    · exact absurd hp (by decide)
  subst hp2
  decide

/-! ### 2. The Four 5-Element Orbits, `GA(1,5)`, and `D_{10}` -/

/-- The `k`-th 5-element right-cyclic orbit `{τ^k σ^j | j ∈ Fin 5}` of `GA(1,5)`
(`\label{first 5}`–`\label{fourth 5}`). -/
def gaOrbit (k : Fin 4) : Finset (Equiv.Perm (Fin 5)) :=
  Finset.univ.image fun j : Fin 5 ↦ gaTau ^ k.val * gaSigma ^ j.val

/-- First 5-element orbit `{1, σ, σ^2, σ^3, σ^4}` (`\label{first 5}`). -/
def gaOrbit0 : Finset (Equiv.Perm (Fin 5)) := gaOrbit 0

/-- Second 5-element orbit `{τ, τσ^3, τσ, τσ^4, τσ^2}` (`\label{second 5}`). -/
def gaOrbit1 : Finset (Equiv.Perm (Fin 5)) := gaOrbit 1

/-- Third 5-element orbit `{τ^2, τ^2σ^4, τ^2σ^3, τ^2σ^2, τ^2σ}` (`\label{third 5}`). -/
def gaOrbit2 : Finset (Equiv.Perm (Fin 5)) := gaOrbit 2

/-- Fourth 5-element orbit `{τ^3, τ^3σ^2, τ^3σ^4, τ^3σ, τ^3σ^3}` (`\label{fourth 5}`). -/
def gaOrbit3 : Finset (Equiv.Perm (Fin 5)) := gaOrbit 3

theorem gaOrbit0_eq :
    gaOrbit0 = {1, gaSigma, gaSigma ^ 2, gaSigma ^ 3, gaSigma ^ 4} := by
  decide

theorem gaOrbit1_eq :
    gaOrbit1 =
      {gaTau, gaTau * gaSigma, gaTau * gaSigma ^ 2, gaTau * gaSigma ^ 3, gaTau * gaSigma ^ 4} := by
  decide

theorem gaOrbit1_eq_paper :
    gaOrbit1 =
      {gaTau, gaTau * gaSigma ^ 3, gaTau * gaSigma, gaTau * gaSigma ^ 4, gaTau * gaSigma ^ 2} := by
  decide

theorem gaOrbit2_eq :
    gaOrbit2 =
      {gaTau ^ 2, gaTau ^ 2 * gaSigma, gaTau ^ 2 * gaSigma ^ 2,
        gaTau ^ 2 * gaSigma ^ 3, gaTau ^ 2 * gaSigma ^ 4} := by
  decide

theorem gaOrbit2_eq_paper :
    gaOrbit2 =
      {gaTau ^ 2, gaTau ^ 2 * gaSigma ^ 4, gaTau ^ 2 * gaSigma ^ 3,
        gaTau ^ 2 * gaSigma ^ 2, gaTau ^ 2 * gaSigma} := by
  decide

theorem gaOrbit3_eq :
    gaOrbit3 =
      {gaTau ^ 3, gaTau ^ 3 * gaSigma, gaTau ^ 3 * gaSigma ^ 2,
        gaTau ^ 3 * gaSigma ^ 3, gaTau ^ 3 * gaSigma ^ 4} := by
  decide

theorem gaOrbit3_eq_paper :
    gaOrbit3 =
      {gaTau ^ 3, gaTau ^ 3 * gaSigma ^ 2, gaTau ^ 3 * gaSigma ^ 4,
        gaTau ^ 3 * gaSigma, gaTau ^ 3 * gaSigma ^ 3} := by
  decide

theorem gaOrbit_card (k : Fin 4) : (gaOrbit k).card = 5 := by
  fin_cases k <;> decide

theorem gaOrbit_pairwiseDisjoint :
    Disjoint gaOrbit0 gaOrbit1 ∧ Disjoint gaOrbit0 gaOrbit2 ∧ Disjoint gaOrbit0 gaOrbit3 ∧
      Disjoint gaOrbit1 gaOrbit2 ∧ Disjoint gaOrbit1 gaOrbit3 ∧ Disjoint gaOrbit2 gaOrbit3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The general affine group `GA(1,5) = ⟨σ, τ⟩ ≤ S_5`. -/
def gaSubgroup : Subgroup (Equiv.Perm (Fin 5)) :=
  Subgroup.closure {gaSigma, gaTau}

/-- The dihedral subgroup `D_{10} = ⟨σ, τ^2⟩ ≤ GA(1,5)`. -/
def dihedralTenSubgroup : Subgroup (Equiv.Perm (Fin 5)) :=
  Subgroup.closure {gaSigma, gaTau ^ 2}

/-- `D_{10}` is a subgroup of `GA(1,5)`. -/
theorem dihedralTenSubgroup_le_gaSubgroup : dihedralTenSubgroup ≤ gaSubgroup := by
  dsimp only [dihedralTenSubgroup]
  rw [Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact Subgroup.subset_closure (by simp)
  · exact pow_mem (Subgroup.subset_closure (by simp)) 2

/-- Dihedral presentation relations `(τ^2)^2 = 1` and `(τ^2) σ (τ^2)⁻¹ = σ⁻¹` on `D_{10}`. -/
theorem dihedralTen_relations :
    (gaTau ^ 2) ^ 2 = 1 ∧ (gaTau ^ 2) * gaSigma * (gaTau ^ 2)⁻¹ = gaSigma⁻¹ := by
  refine ⟨?_, ?_⟩ <;> ext x <;> fin_cases x <;> rfl

private abbrev Tuple5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5

private def permToTuple5 (g : Equiv.Perm (Fin 5)) : Tuple5 :=
  (g 0, g 1, g 2, g 3, g 4)

private def mapTuple5 (f : Fin 5 → Fin 5) (t : Tuple5) : Tuple5 :=
  (f t.1, f t.2.1, f t.2.2.1, f t.2.2.2.1, f t.2.2.2.2)

private theorem permToTuple5_injective : Function.Injective permToTuple5 := by
  intro g₁ g₂ h
  ext x
  simp only [permToTuple5, Prod.mk.injEq] at h
  fin_cases x <;> simp [h]

private def gaTupleList : List Tuple5 :=
  [(0, 1, 2, 3, 4), (1, 2, 3, 4, 0), (2, 3, 4, 0, 1), (3, 4, 0, 1, 2), (4, 0, 1, 2, 3),
   (0, 3, 1, 4, 2), (3, 1, 4, 2, 0), (1, 4, 2, 0, 3), (4, 2, 0, 3, 1), (2, 0, 3, 1, 4),
   (0, 4, 3, 2, 1), (4, 3, 2, 1, 0), (3, 2, 1, 0, 4), (2, 1, 0, 4, 3), (1, 0, 4, 3, 2),
   (0, 2, 4, 1, 3), (2, 4, 1, 3, 0), (4, 1, 3, 0, 2), (1, 3, 0, 2, 4), (3, 0, 2, 4, 1)]

private def listGetD {α : Type*} (d : α) : List α → Nat → α
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => listGetD d xs n

private def gaTuple (k : Fin 4) (j : Fin 5) : Tuple5 :=
  listGetD (0, 0, 0, 0, 0) gaTupleList (k.val * 5 + j.val)

private theorem gaTuple_eq (k : Fin 4) (j : Fin 5) :
    gaTuple k j = permToTuple5 (gaTau ^ k.val * gaSigma ^ j.val) := by
  fin_cases k <;> fin_cases j <;> rfl

private def d10TupleList : List Tuple5 :=
  [(0, 1, 2, 3, 4), (1, 2, 3, 4, 0), (2, 3, 4, 0, 1), (3, 4, 0, 1, 2), (4, 0, 1, 2, 3),
   (0, 4, 3, 2, 1), (4, 3, 2, 1, 0), (3, 2, 1, 0, 4), (2, 1, 0, 4, 3), (1, 0, 4, 3, 2)]

private theorem gaElem_mem_iff (g : Equiv.Perm (Fin 5)) :
    g ∈ (gaOrbit0 ∪ gaOrbit1 ∪ gaOrbit2 ∪ gaOrbit3) ↔ permToTuple5 g ∈ gaTupleList := by
  constructor
  · intro hg
    simp only [Finset.mem_union, gaOrbit0, gaOrbit1, gaOrbit2, gaOrbit3, gaOrbit,
      Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · rw [← gaTuple_eq 0 j]; fin_cases j <;> decide
    · rw [← gaTuple_eq 1 j]; fin_cases j <;> decide
    · rw [← gaTuple_eq 2 j]; fin_cases j <;> decide
    · rw [← gaTuple_eq 3 j]; fin_cases j <;> decide
  · intro hg
    have h1 : ∃ k : Fin 4, ∃ j : Fin 5, gaTuple k j = permToTuple5 g := by
      generalize permToTuple5 g = t at hg ⊢
      revert t hg
      decide
    rcases h1 with ⟨k, j, hkj⟩
    rw [gaTuple_eq] at hkj
    have heq : gaTau ^ k.val * gaSigma ^ j.val = g := permToTuple5_injective hkj
    rw [← heq]
    fin_cases k <;>
      simp only [Finset.mem_union, gaOrbit0, gaOrbit1, gaOrbit2, gaOrbit3, gaOrbit,
        Finset.mem_image, Finset.mem_univ, true_and]
    · exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩

private theorem d10Elem_mem_iff (g : Equiv.Perm (Fin 5)) :
    g ∈ (gaOrbit0 ∪ gaOrbit2) ↔ permToTuple5 g ∈ d10TupleList := by
  constructor
  · intro hg
    simp only [Finset.mem_union, gaOrbit0, gaOrbit2, gaOrbit, Finset.mem_image,
      Finset.mem_univ, true_and] at hg
    rcases hg with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← gaTuple_eq 0 j]; fin_cases j <;> decide
    · rw [← gaTuple_eq 2 j]; fin_cases j <;> decide
  · intro hg
    have h1 : ∃ m : Fin 2, ∃ j : Fin 5,
        gaTuple (if m = 0 then 0 else 2) j = permToTuple5 g := by
      generalize permToTuple5 g = t at hg ⊢
      revert t hg
      decide
    rcases h1 with ⟨m, j, hmj⟩
    rw [gaTuple_eq] at hmj
    have heq : gaTau ^ (if m = 0 then (0 : Fin 4) else 2).val * gaSigma ^ j.val = g :=
      permToTuple5_injective hmj
    rw [← heq]
    fin_cases m <;>
      simp only [Finset.mem_union, gaOrbit0, gaOrbit2, gaOrbit, Finset.mem_image,
        Finset.mem_univ, true_and]
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

/-- The underlying set of `GA(1,5)` is the union of the four 5-element orbits. -/
theorem gaSubgroup_carrier_eq :
    (gaSubgroup : Set (Equiv.Perm (Fin 5))) =
      ↑(gaOrbit0 ∪ gaOrbit1 ∪ gaOrbit2 ∪ gaOrbit3) := by
  have hS_sub : ∀ g ∈ (gaOrbit0 ∪ gaOrbit1 ∪ gaOrbit2 ∪ gaOrbit3), g ∈ gaSubgroup := by
    intro g hg
    simp only [Finset.mem_union, gaOrbit0, gaOrbit1, gaOrbit2, gaOrbit3, gaOrbit,
      Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) <;>
      exact mul_mem (pow_mem (Subgroup.subset_closure (by simp)) _)
        (pow_mem (Subgroup.subset_closure (by simp)) _)
  have h1 : permToTuple5 1 ∈ gaTupleList := by decide
  have hmul_s : ∀ t ∈ gaTupleList, mapTuple5 (fun i ↦ gaSigma i) t ∈ gaTupleList := by decide
  have hmul_t : ∀ t ∈ gaTupleList, mapTuple5 (fun i ↦ gaTau i) t ∈ gaTupleList := by decide
  have hmul_si : ∀ t ∈ gaTupleList, mapTuple5 (fun i ↦ gaSigma⁻¹ i) t ∈ gaTupleList := by decide
  have hmul_ti : ∀ t ∈ gaTupleList, mapTuple5 (fun i ↦ gaTau⁻¹ i) t ∈ gaTupleList := by decide
  ext x
  simp only [SetLike.mem_coe]
  refine ⟨fun hx ↦ ?_, hS_sub x⟩
  rw [gaElem_mem_iff]
  have hact : (∀ g, permToTuple5 g ∈ gaTupleList → permToTuple5 (x * g) ∈ gaTupleList) ∧
      (∀ g, permToTuple5 g ∈ gaTupleList → permToTuple5 (x⁻¹ * g) ∈ gaTupleList) := by
    refine Subgroup.closure_induction
      (p := fun y _ ↦
        (∀ g, permToTuple5 g ∈ gaTupleList → permToTuple5 (y * g) ∈ gaTupleList) ∧
        (∀ g, permToTuple5 g ∈ gaTupleList → permToTuple5 (y⁻¹ * g) ∈ gaTupleList))
      ?_ ⟨fun g hg ↦ by simpa using hg, fun g hg ↦ by simpa using hg⟩
      (fun y z _ _ hy hz ↦ ?_) (fun y _ hy ↦ ?_) hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨fun g hg ↦ hmul_s _ hg, fun g hg ↦ hmul_si _ hg⟩
      · exact ⟨fun g hg ↦ hmul_t _ hg, fun g hg ↦ hmul_ti _ hg⟩
    · exact ⟨fun g hg ↦ by rw [mul_assoc]; exact hy.1 _ (hz.1 g hg),
        fun g hg ↦ by rw [mul_inv_rev, mul_assoc]; exact hz.2 _ (hy.2 g hg)⟩
    · exact ⟨fun g hg ↦ hy.2 g hg, fun g hg ↦ by rw [inv_inv]; exact hy.1 g hg⟩
  simpa using hact.1 1 h1

/-- Computable `Fintype` instance on `GA(1,5)` via its 20-element orbit decomposition. -/
instance instFintypeGaSubgroup : Fintype gaSubgroup :=
  Fintype.subtype (gaOrbit0 ∪ gaOrbit1 ∪ gaOrbit2 ∪ gaOrbit3) fun x ↦ by
    have h := Set.ext_iff.mp gaSubgroup_carrier_eq x
    simpa using h.symm

/-- `GA(1,5)` has cardinality `20`. -/
theorem gaSubgroup_card : Fintype.card gaSubgroup = 20 := by
  change (gaOrbit0 ∪ gaOrbit1 ∪ gaOrbit2 ∪ gaOrbit3).card = 20
  decide

/-- `Nat.card gaSubgroup = 20`. -/
theorem gaSubgroup_natCard : Nat.card gaSubgroup = 20 := by
  rw [Nat.card_eq_fintype_card, gaSubgroup_card]

/-- The underlying set of `D_{10}` is the union of the first and third 5-element orbits
(`main.tex` line 436). -/
theorem dihedralTenSubgroup_carrier_eq :
    (dihedralTenSubgroup : Set (Equiv.Perm (Fin 5))) = ↑(gaOrbit0 ∪ gaOrbit2) := by
  have hD_sub : ∀ g ∈ (gaOrbit0 ∪ gaOrbit2), g ∈ dihedralTenSubgroup := by
    intro g hg
    simp only [Finset.mem_union, gaOrbit0, gaOrbit2, gaOrbit, Finset.mem_image,
      Finset.mem_univ, true_and] at hg
    have hs_mem : gaSigma ∈ dihedralTenSubgroup := Subgroup.subset_closure (by simp)
    have ht2_mem : gaTau ^ 2 ∈ dihedralTenSubgroup := Subgroup.subset_closure (by simp)
    rcases hg with (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · simpa using pow_mem hs_mem j.val
    · exact mul_mem ht2_mem (pow_mem hs_mem _)
  have h1 : permToTuple5 1 ∈ d10TupleList := by decide
  have hmul_s : ∀ t ∈ d10TupleList, mapTuple5 (fun i ↦ gaSigma i) t ∈ d10TupleList := by decide
  have hmul_t2 : ∀ t ∈ d10TupleList,
      mapTuple5 (fun i ↦ (gaTau ^ (2 : ℕ)) i) t ∈ d10TupleList := by decide
  have hmul_si : ∀ t ∈ d10TupleList,
      mapTuple5 (fun i ↦ gaSigma⁻¹ i) t ∈ d10TupleList := by decide
  have hmul_t2i : ∀ t ∈ d10TupleList,
      mapTuple5 (fun i ↦ (gaTau ^ (2 : ℕ))⁻¹ i) t ∈ d10TupleList := by decide
  ext x
  simp only [SetLike.mem_coe]
  refine ⟨fun hx ↦ ?_, hD_sub x⟩
  rw [d10Elem_mem_iff]
  have hact : (∀ g, permToTuple5 g ∈ d10TupleList → permToTuple5 (x * g) ∈ d10TupleList) ∧
      (∀ g, permToTuple5 g ∈ d10TupleList → permToTuple5 (x⁻¹ * g) ∈ d10TupleList) := by
    refine Subgroup.closure_induction
      (p := fun y _ ↦
        (∀ g, permToTuple5 g ∈ d10TupleList → permToTuple5 (y * g) ∈ d10TupleList) ∧
        (∀ g, permToTuple5 g ∈ d10TupleList → permToTuple5 (y⁻¹ * g) ∈ d10TupleList))
      ?_ ⟨fun g hg ↦ by simpa using hg, fun g hg ↦ by simpa using hg⟩
      (fun y z _ _ hy hz ↦ ?_) (fun y _ hy ↦ ?_) hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨fun g hg ↦ hmul_s _ hg, fun g hg ↦ hmul_si _ hg⟩
      · exact ⟨fun g hg ↦ hmul_t2 _ hg, fun g hg ↦ hmul_t2i _ hg⟩
    · exact ⟨fun g hg ↦ by rw [mul_assoc]; exact hy.1 _ (hz.1 g hg),
        fun g hg ↦ by rw [mul_inv_rev, mul_assoc]; exact hz.2 _ (hy.2 g hg)⟩
    · exact ⟨fun g hg ↦ hy.2 g hg, fun g hg ↦ by rw [inv_inv]; exact hy.1 g hg⟩
  simpa using hact.1 1 h1

/-- Computable `Fintype` instance on `D_{10}` via its 10-element orbit decomposition. -/
instance instFintypeDihedralTenSubgroup : Fintype dihedralTenSubgroup :=
  Fintype.subtype (gaOrbit0 ∪ gaOrbit2) fun x ↦ by
    have h := Set.ext_iff.mp dihedralTenSubgroup_carrier_eq x
    simpa using h.symm

/-- `D_{10}` has cardinality `10`. -/
theorem dihedralTenSubgroup_card : Fintype.card dihedralTenSubgroup = 10 := by
  change (gaOrbit0 ∪ gaOrbit2).card = 10
  decide

/-- `Nat.card dihedralTenSubgroup = 10`. -/
theorem dihedralTenSubgroup_natCard : Nat.card dihedralTenSubgroup = 10 := by
  rw [Nat.card_eq_fintype_card, dihedralTenSubgroup_card]

private theorem sum_gaOrbit_eq {L : Type*} [AddCommGroup L] [TernaryBracket L]
    (v : Fin 5 → L) (k : Fin 4) :
    ∑ g ∈ gaOrbit k,
      bracket (bracket (v (g 0)) (v (g 1)) (v (g 2))) (v (g 3)) (v (g 4)) =
      ∑ j : Fin 5,
        let t := gaTuple k j
        bracket (bracket (v t.1) (v t.2.1) (v t.2.2.1)) (v t.2.2.2.1) (v t.2.2.2.2) := by
  rw [gaOrbit, Finset.sum_image]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h := gaTuple_eq k j
    have h0 : (gaTuple k j).1 = (gaTau ^ k.val * gaSigma ^ j.val) 0 := congrArg Prod.fst h
    have h1 : (gaTuple k j).2.1 = (gaTau ^ k.val * gaSigma ^ j.val) 1 :=
      congrArg (fun p ↦ p.2.1) h
    have h2 : (gaTuple k j).2.2.1 = (gaTau ^ k.val * gaSigma ^ j.val) 2 :=
      congrArg (fun p ↦ p.2.2.1) h
    have h3 : (gaTuple k j).2.2.2.1 = (gaTau ^ k.val * gaSigma ^ j.val) 3 :=
      congrArg (fun p ↦ p.2.2.2.1) h
    have h4 : (gaTuple k j).2.2.2.2 = (gaTau ^ k.val * gaSigma ^ j.val) 4 :=
      congrArg (fun p ↦ p.2.2.2.2) h
    dsimp only
    rw [← h0, ← h1, ← h2, ← h3, ← h4]
  · intro j₁ _ j₂ _ h
    revert k j₁ j₂ h
    decide

/-- Summation over the 20 elements of `GA(1,5)` yields the 20-term left-hand side of the
basic identity (`\label{Z_4}`):
`∑ g : gaSubgroup, [[v (g 0), v (g 1), v (g 2)], v (g 3), v (g 4)] = basicIdentityExpr ...`. -/
theorem sum_gaSubgroup_eq_basicIdentityExpr {L : Type*} [AddCommGroup L]
    [TernaryBracket L] (v : Fin 5 → L) :
    ∑ g : gaSubgroup,
      bracket (bracket (v (g.1 0)) (v (g.1 1)) (v (g.1 2))) (v (g.1 3)) (v (g.1 4)) =
      basicIdentityExpr (v 0) (v 1) (v 2) (v 3) (v 4) := by
  let S : Finset (Equiv.Perm (Fin 5)) := gaOrbit0 ∪ gaOrbit1 ∪ gaOrbit2 ∪ gaOrbit3
  have hmem : ∀ x : Equiv.Perm (Fin 5), x ∈ S ↔ x ∈ gaSubgroup := by
    intro x
    have h := Set.ext_iff.mp gaSubgroup_carrier_eq x
    simpa [S] using h.symm
  rw [← Finset.sum_subtype S hmem
    (fun g ↦ bracket (bracket (v (g 0)) (v (g 1)) (v (g 2))) (v (g 3)) (v (g 4)))]
  obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := gaOrbit_pairwiseDisjoint
  have hd01_2 : Disjoint (gaOrbit0 ∪ gaOrbit1) gaOrbit2 :=
    Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hd012_3 : Disjoint (gaOrbit0 ∪ gaOrbit1 ∪ gaOrbit2) gaOrbit3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  dsimp only [S]
  rw [Finset.sum_union hd012_3, Finset.sum_union hd01_2, Finset.sum_union hd01]
  change (∑ g ∈ gaOrbit 0, _) + (∑ g ∈ gaOrbit 1, _) +
    (∑ g ∈ gaOrbit 2, _) + (∑ g ∈ gaOrbit 3, _) = _
  rw [sum_gaOrbit_eq v 0, sum_gaOrbit_eq v 1, sum_gaOrbit_eq v 2, sum_gaOrbit_eq v 3]
  simp only [Fin.sum_univ_five, gaTuple, gaTupleList, listGetD, basicIdentityExpr_def,
    cyclicFiveSum_def]
  abel

/-! ### 3. Proof of the Basic Identity and Theorem 1 (`\label{theorem identity}`) -/

private def pow3 (ω : ℂ) : Fin 3 → ℂ
  | 0 => 1
  | 1 => ω
  | 2 => starRingEnd ℂ ω

private theorem pow3_mul {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b : Fin 3) :
    pow3 ω a * pow3 ω b = pow3 ω (a + b) := by
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add, add_zero, Fin.reduceAdd,
      pow3, one_mul, mul_one]
  · rw [← sq, ← cubeRoot_conj_eq_sq hω]
  · rw [cubeRoot_conj_eq_sq hω, ← pow_succ', cubeRoot_pow_three hω]
  · rw [cubeRoot_conj_eq_sq hω, ← pow_succ, cubeRoot_pow_three hω]
  · rw [cubeRoot_conj_eq_sq hω]
    calc
      ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [cubeRoot_pow_three hω, one_mul]

private def exp3 (i : Fin 6) : Fin 3 :=
  if Nat.beq i.val 0 then 0
  else if Nat.beq i.val 1 then 1
  else if Nat.beq i.val 2 then 2
  else if Nat.beq i.val 3 then 0
  else if Nat.beq i.val 4 then 2
  else 1

private def pick3 {α : Type*} (a b c : α) (r : Fin 3) : α :=
  if Nat.beq r.val 0 then a
  else if Nat.beq r.val 1 then b
  else c

private def perm3 (i : Fin 6) : Fin 3 → Fin 3 :=
  if Nat.beq i.val 0 then pick3 0 1 2
  else if Nat.beq i.val 1 then pick3 1 2 0
  else if Nat.beq i.val 2 then pick3 2 0 1
  else if Nat.beq i.val 3 then pick3 2 1 0
  else if Nat.beq i.val 4 then pick3 1 0 2
  else pick3 0 2 1

private theorem ternaryBracket_eq_sum_fin6 {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TernaryMul T] (ω : ℂ) (u : Fin 3 → T) :
    ternaryBracket ω (u 0) (u 1) (u 2) =
      ∑ i : Fin 6, pow3 ω (exp3 i) • tmul (u (perm3 i 0)) (u (perm3 i 1)) (u (perm3 i 2)) := by
  rw [Fin.sum_univ_six, ternaryBracket_def]
  simp [pow3, exp3, perm3, pick3]

private theorem ternaryBracket_sum_left {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TernaryMul T] [IsComplexTernaryAlgebra T] (ω : ℂ) (c : Fin 6 → ℂ) (m : Fin 6 → T)
    (y₃ y₄ : T) :
    ternaryBracket ω (∑ i : Fin 6, c i • m i) y₃ y₄ =
      ∑ i : Fin 6, c i • ternaryBracket ω (m i) y₃ y₄ := by
  simp only [Fin.sum_univ_six, ternaryBracket_add_left, ternaryBracket_smul_left]

private def evalRawTerm {T : Type*} [TernaryMul T] (x : Fin 5 → T) (shape : Fin 3)
    (q : Tuple5) : T :=
  match shape with
  | 0 => tmul (tmul (x q.1) (x q.2.1) (x q.2.2.1)) (x q.2.2.2.1) (x q.2.2.2.2)
  | 1 => tmul (x q.1) (tmul (x q.2.1) (x q.2.2.1) (x q.2.2.2.1)) (x q.2.2.2.2)
  | 2 => tmul (x q.1) (x q.2.1) (tmul (x q.2.2.1) (x q.2.2.2.1) (x q.2.2.2.2))

private def midProdTuple {T : Type*} [TernaryMul T] (x : Fin 5 → T) (q : Tuple5) : T :=
  tmul (x q.1) (tmul (x q.2.1) (x q.2.2.1) (x q.2.2.2.1)) (x q.2.2.2.2)

private def outerShape (l : Fin 6) : Fin 3 :=
  if Nat.beq l.val 0 then 0
  else if Nat.beq l.val 1 then 2
  else if Nat.beq l.val 2 then 1
  else if Nat.beq l.val 3 then 2
  else if Nat.beq l.val 4 then 1
  else 0

private def outerTuple (z₀ z₁ z₂ y₃ y₄ : Fin 5) (l : Fin 6) : Tuple5 :=
  if Nat.beq l.val 0 then (z₀, z₁, z₂, y₃, y₄)
  else if Nat.beq l.val 1 then (y₃, y₄, z₀, z₁, z₂)
  else if Nat.beq l.val 2 then (y₄, z₀, z₁, z₂, y₃)
  else if Nat.beq l.val 3 then (y₄, y₃, z₀, z₁, z₂)
  else if Nat.beq l.val 4 then (y₃, z₀, z₁, z₂, y₄)
  else (z₀, z₁, z₂, y₄, y₃)

private theorem ternaryBracket_tmul_left {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TernaryMul T] (ω : ℂ) (x : Fin 5 → T) (z₀ z₁ z₂ y₃ y₄ : Fin 5) :
    ternaryBracket ω (tmul (x z₀) (x z₁) (x z₂)) (x y₃) (x y₄) =
      ∑ l : Fin 6, pow3 ω (exp3 l) •
        evalRawTerm x (outerShape l) (outerTuple z₀ z₁ z₂ y₃ y₄ l) := by
  rw [Fin.sum_univ_six, ternaryBracket_def]
  simp [pow3, exp3, outerShape, outerTuple, evalRawTerm]

private abbrev TermIdx := (Fin 4 × Fin 5) × Fin 6 × Fin 6

private def rawExp (idx : TermIdx) : Fin 3 :=
  ⟨((exp3 idx.2.1).val + (exp3 idx.2.2).val) % 3, Nat.mod_lt _ (by decide)⟩

private theorem rawExp_eq_add (idx : TermIdx) :
    rawExp idx = exp3 idx.2.1 + exp3 idx.2.2 := by
  ext
  simp [rawExp, Fin.val_add]

private def rawShape (idx : TermIdx) : Fin 3 :=
  outerShape idx.2.2

private def rawTuple (idx : TermIdx) : Tuple5 :=
  let t := gaTuple idx.1.1 idx.1.2
  let u := pick3 t.1 t.2.1 t.2.2.1
  let i := idx.2.1
  outerTuple (u (perm3 i 0)) (u (perm3 i 1)) (u (perm3 i 2)) t.2.2.2.1 t.2.2.2.2 idx.2.2

private theorem basicIdentityExpr_eq_rawSum {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TernaryMul T] [IsComplexTernaryAlgebra T] {ω : ℂ} (hω : IsPrimitiveRoot ω 3)
    (x : Fin 5 → T) :
    @basicIdentityExpr T _ ⟨ternaryBracket ω⟩ (x 0) (x 1) (x 2) (x 3) (x 4) =
      ∑ idx : TermIdx, pow3 ω (rawExp idx) • evalRawTerm x (rawShape idx) (rawTuple idx) := by
  let _ : TernaryBracket T := ⟨ternaryBracket ω⟩
  rw [← sum_gaSubgroup_eq_basicIdentityExpr x]
  let S : Finset (Equiv.Perm (Fin 5)) := gaOrbit0 ∪ gaOrbit1 ∪ gaOrbit2 ∪ gaOrbit3
  have hmem : ∀ g : Equiv.Perm (Fin 5), g ∈ S ↔ g ∈ gaSubgroup := by
    intro g
    have h := Set.ext_iff.mp gaSubgroup_carrier_eq g
    simpa [S] using h.symm
  rw [← Finset.sum_subtype S hmem
    (fun g ↦ bracket (bracket (x (g 0)) (x (g 1)) (x (g 2))) (x (g 3)) (x (g 4)))]
  obtain ⟨hd01, hd02, hd03, hd12, hd13, hd23⟩ := gaOrbit_pairwiseDisjoint
  have hd01_2 : Disjoint (gaOrbit0 ∪ gaOrbit1) gaOrbit2 :=
    Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hd012_3 : Disjoint (gaOrbit0 ∪ gaOrbit1 ∪ gaOrbit2) gaOrbit3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  dsimp only [S]
  rw [Finset.sum_union hd012_3, Finset.sum_union hd01_2, Finset.sum_union hd01]
  change (∑ g ∈ gaOrbit 0, _) + (∑ g ∈ gaOrbit 1, _) +
    (∑ g ∈ gaOrbit 2, _) + (∑ g ∈ gaOrbit 3, _) = _
  rw [sum_gaOrbit_eq x 0, sum_gaOrbit_eq x 1, sum_gaOrbit_eq x 2, sum_gaOrbit_eq x 3]
  have hsum4 :
      (∑ j : Fin 5, let t := gaTuple 0 j
        bracket (bracket (x t.1) (x t.2.1) (x t.2.2.1)) (x t.2.2.2.1) (x t.2.2.2.2)) +
      (∑ j : Fin 5, let t := gaTuple 1 j
        bracket (bracket (x t.1) (x t.2.1) (x t.2.2.1)) (x t.2.2.2.1) (x t.2.2.2.2)) +
      (∑ j : Fin 5, let t := gaTuple 2 j
        bracket (bracket (x t.1) (x t.2.1) (x t.2.2.1)) (x t.2.2.2.1) (x t.2.2.2.2)) +
      (∑ j : Fin 5, let t := gaTuple 3 j
        bracket (bracket (x t.1) (x t.2.1) (x t.2.2.1)) (x t.2.2.2.1) (x t.2.2.2.2)) =
      ∑ p : Fin 4 × Fin 5,
        let t := gaTuple p.1 p.2
        bracket (bracket (x t.1) (x t.2.1) (x t.2.2.1)) (x t.2.2.2.1) (x t.2.2.2.2) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
  rw [hsum4]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only
  let t := gaTuple p.1 p.2
  let u := pick3 t.1 t.2.1 t.2.2.1
  have hinner :
      ternaryBracket ω (x t.1) (x t.2.1) (x t.2.2.1) =
        ∑ i : Fin 6, pow3 ω (exp3 i) • tmul (x (u (perm3 i 0))) (x (u (perm3 i 1)))
          (x (u (perm3 i 2))) := by
    simpa [u, pick3] using ternaryBracket_eq_sum_fin6 ω (fun r : Fin 3 ↦ x (u r))
  change ternaryBracket ω (ternaryBracket ω (x t.1) (x t.2.1) (x t.2.2.1))
    (x t.2.2.2.1) (x t.2.2.2.2) = _
  rw [hinner, ternaryBracket_sum_left, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ternaryBracket_tmul_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_smul, pow3_mul hω, ← rawExp_eq_add (p, i, l)]
  rfl

private def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def pairs36 : List (Fin 6 × Fin 6) :=
  fin6List.flatMap fun i ↦ fin6List.map fun l ↦ (i, l)

private def gaGrid20 : List (Fin 4 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4),
   (1, 0), (1, 1), (1, 2), (1, 3), (1, 4),
   (2, 0), (2, 1), (2, 2), (2, 3), (2, 4),
   (3, 0), (3, 1), (3, 2), (3, 3), (3, 4)]

private def allTermIndices : List TermIdx :=
  gaGrid20.flatMap fun p ↦ pairs36.map fun il ↦ (p, il.1, il.2)

private def encodeTuple5 (q : Tuple5) : Nat :=
  (((q.1.val * 5 + q.2.1.val) * 5 + q.2.2.1.val) * 5 + q.2.2.2.1.val) * 5 + q.2.2.2.2.val

private def encodePair (p : Tuple5 × Fin 3) : Nat :=
  encodeTuple5 p.1 * 3 + p.2.val

private theorem encodeTuple5_inj {a b : Tuple5} (h : encodeTuple5 a = encodeTuple5 b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  rcases b with ⟨b0, b1, b2, b3, b4⟩
  have ha0 := a0.isLt; have ha1 := a1.isLt; have ha2 := a2.isLt; have ha3 := a3.isLt
  have ha4 := a4.isLt
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  have hb4 := b4.isLt
  simp only [encodeTuple5] at h
  have e0 : a0.val = b0.val := by omega
  have e1 : a1.val = b1.val := by omega
  have e2 : a2.val = b2.val := by omega
  have e3 : a3.val = b3.val := by omega
  have e4 : a4.val = b4.val := by omega
  simp [Fin.ext_iff, e0, e1, e2, e3, e4]

private def lePair (a b : Tuple5 × Fin 3) : Bool :=
  Nat.blt (encodePair a) (encodePair b)

private def insertSorted (x : Tuple5 × Fin 3) : List (Tuple5 × Fin 3) → List (Tuple5 × Fin 3)
  | [] => [x]
  | y :: ys => if lePair x y then x :: y :: ys else y :: insertSorted x ys

private def sortSmall : List (Tuple5 × Fin 3) → List (Tuple5 × Fin 3)
  | [] => []
  | x :: xs => insertSorted x (sortSmall xs)

private def mergeHelper (x : Tuple5 × Fin 3)
    (mergeTail : List (Tuple5 × Fin 3) → List (Tuple5 × Fin 3)) :
    List (Tuple5 × Fin 3) → List (Tuple5 × Fin 3)
  | [] => x :: mergeTail []
  | y :: ys =>
      if lePair x y then x :: mergeTail (y :: ys)
      else y :: mergeHelper x mergeTail ys

private def mergeSorted : List (Tuple5 × Fin 3) → List (Tuple5 × Fin 3) → List (Tuple5 × Fin 3)
  | [], ys => ys
  | x :: xs, ys => mergeHelper x (mergeSorted xs) ys

private theorem insertSorted_perm (x : Tuple5 × Fin 3) :
    ∀ ys : List (Tuple5 × Fin 3), (insertSorted x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    simp only [insertSorted]
    split
    · exact List.Perm.refl _
    · exact ((insertSorted_perm x ys).cons y).trans (List.Perm.swap x y ys)

private theorem sortSmall_perm : ∀ xs : List (Tuple5 × Fin 3), (sortSmall xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (insertSorted_perm x (sortSmall xs)).trans ((sortSmall_perm xs).cons x)

private theorem mergeHelper_perm (x : Tuple5 × Fin 3) {xs : List (Tuple5 × Fin 3)}
    (mergeTail : List (Tuple5 × Fin 3) → List (Tuple5 × Fin 3))
    (htail : ∀ ys, (mergeTail ys).Perm (xs ++ ys)) :
    ∀ ys : List (Tuple5 × Fin 3), (mergeHelper x mergeTail ys).Perm (x :: xs ++ ys)
  | [] => (htail []).cons x
  | y :: ys => by
    simp only [mergeHelper]
    split
    · exact (htail (y :: ys)).cons x
    · refine ((mergeHelper_perm x mergeTail htail ys).cons y).trans ?_
      simpa [List.append_assoc] using
        (List.perm_middle (l₁ := x :: xs) (l₂ := ys) (a := y)).symm

private theorem mergeSorted_perm :
    ∀ (xs ys : List (Tuple5 × Fin 3)), (mergeSorted xs ys).Perm (xs ++ ys)
  | [], ys => List.Perm.refl ys
  | x :: xs, ys => mergeHelper_perm x (mergeSorted xs) (mergeSorted_perm xs) ys

private def checkBlocks6 : List (Tuple5 × Fin 3) → Bool
  | [] => true
  | (q0, r0) :: (q1, r1) :: (q2, r2) :: (q3, r3) :: (q4, r4) :: (q5, r5) :: rest =>
      let c := encodeTuple5 q0
      Nat.beq (encodeTuple5 q1) c && Nat.beq (encodeTuple5 q2) c &&
      Nat.beq (encodeTuple5 q3) c && Nat.beq (encodeTuple5 q4) c &&
      Nat.beq (encodeTuple5 q5) c &&
      Nat.beq r0.val 0 && Nat.beq r1.val 0 &&
      Nat.beq r2.val 1 && Nat.beq r3.val 1 &&
      Nat.beq r4.val 2 && Nat.beq r5.val 2 &&
      checkBlocks6 rest
  | _ => false

private theorem checkBlocks6_count_eq :
    ∀ (xs : List (Tuple5 × Fin 3)),
      checkBlocks6 xs = true →
      ∀ q : Tuple5, xs.count (q, 0) = xs.count (q, 1) ∧ xs.count (q, 1) = xs.count (q, 2)
  | [], _, _ => ⟨rfl, rfl⟩
  | [_], h, _ => by simp [checkBlocks6] at h
  | [_, _], h, _ => by simp [checkBlocks6] at h
  | [_, _, _], h, _ => by simp [checkBlocks6] at h
  | [_, _, _, _], h, _ => by simp [checkBlocks6] at h
  | [_, _, _, _, _], h, _ => by simp [checkBlocks6] at h
  | (q0, r0) :: (q1, r1) :: (q2, r2) :: (q3, r3) :: (q4, r4) :: (q5, r5) :: rest, h, q => by
      simp only [checkBlocks6, Bool.and_eq_true, Nat.beq_eq] at h
      rcases h with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq1, hq2⟩, hq3⟩, hq4⟩, hq5⟩, hr0⟩, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hrest⟩
      have eq1 : q0 = q1 := (encodeTuple5_inj hq1).symm
      have eq2 : q0 = q2 := (encodeTuple5_inj hq2).symm
      have eq3 : q0 = q3 := (encodeTuple5_inj hq3).symm
      have eq4 : q0 = q4 := (encodeTuple5_inj hq4).symm
      have eq5 : q0 = q5 := (encodeTuple5_inj hq5).symm
      have er0 : r0 = 0 := Fin.ext hr0
      have er1 : r1 = 0 := Fin.ext hr1
      have er2 : r2 = 1 := Fin.ext hr2
      have er3 : r3 = 1 := Fin.ext hr3
      have er4 : r4 = 2 := Fin.ext hr4
      have er5 : r5 = 2 := Fin.ext hr5
      subst eq1 eq2 eq3 eq4 eq5 er0 er1 er2 er3 er4 er5
      obtain ⟨ih01, ih12⟩ := checkBlocks6_count_eq rest hrest q
      simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq, Fin.reduceEq, and_false, and_true]
      by_cases hq : q0 = q <;> simp [hq, ih01, ih12]

private def sortedBlockPairs (tupleFn : TermIdx → Tuple5) (p : Fin 4 × Fin 5) :
    List (Tuple5 × Fin 3) :=
  sortSmall (pairs36.map fun il ↦ (tupleFn (p, il.1, il.2), rawExp (p, il.1, il.2)))

private def sortedRow (tupleFn : TermIdx → Tuple5) (k : Fin 4) : List (Tuple5 × Fin 3) :=
  mergeSorted
    (mergeSorted (sortedBlockPairs tupleFn (k, 0)) (sortedBlockPairs tupleFn (k, 1)))
    (mergeSorted (sortedBlockPairs tupleFn (k, 2))
      (mergeSorted (sortedBlockPairs tupleFn (k, 3)) (sortedBlockPairs tupleFn (k, 4))))

private def sortedAllPairs (tupleFn : TermIdx → Tuple5) : List (Tuple5 × Fin 3) :=
  mergeSorted
    (mergeSorted (sortedRow tupleFn 0) (sortedRow tupleFn 1))
    (mergeSorted (sortedRow tupleFn 2) (sortedRow tupleFn 3))

private theorem list_map_flatMap {α β γ : Type*} (f : α → List β) (g : β → γ) :
    ∀ l : List α, (l.flatMap f).map g = l.flatMap fun a ↦ (f a).map g
  | [] => rfl
  | x :: xs => by
    simp only [List.flatMap_cons, List.map_append, list_map_flatMap f g xs]

private theorem merge5_perm (a b c d e : List (Tuple5 × Fin 3)) :
    (mergeSorted (mergeSorted a b) (mergeSorted c (mergeSorted d e))).Perm
      (a ++ b ++ c ++ d ++ e) := by
  refine (mergeSorted_perm _ _).trans ?_
  refine ((mergeSorted_perm _ _).append (mergeSorted_perm _ _)).trans ?_
  simp only [List.append_assoc]
  refine (List.Perm.refl _).append ((List.Perm.refl _).append ?_)
  exact (List.Perm.refl _).append (mergeSorted_perm _ _)

private theorem merge4_perm (a b c d : List (Tuple5 × Fin 3)) :
    (mergeSorted (mergeSorted a b) (mergeSorted c d)).Perm (a ++ b ++ c ++ d) := by
  refine (mergeSorted_perm _ _).trans ?_
  simpa [List.append_assoc] using (mergeSorted_perm a b).append (mergeSorted_perm c d)

private theorem flatMap_append4 {α β : Type*} (l₁ l₂ l₃ l₄ : List α) (f : α → List β) :
    ((l₁ ++ l₂ ++ l₃ ++ l₄).flatMap f) =
      l₁.flatMap f ++ l₂.flatMap f ++ l₃.flatMap f ++ l₄.flatMap f := by
  simp [List.flatMap_append]

private theorem sortedRow_perm (tupleFn : TermIdx → Tuple5) (k : Fin 4) :
    (sortedRow tupleFn k).Perm
      ([(k, 0), (k, 1), (k, 2), (k, 3), (k, 4)].flatMap fun p ↦
        pairs36.map fun il ↦ (tupleFn (p, il.1, il.2), rawExp (p, il.1, il.2))) := by
  refine (merge5_perm _ _ _ _ _).trans ?_
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  refine (sortSmall_perm _).append ((sortSmall_perm _).append ?_)
  exact (sortSmall_perm _).append ((sortSmall_perm _).append (sortSmall_perm _))

private theorem sortedAllPairs_perm (tupleFn : TermIdx → Tuple5) :
    (sortedAllPairs tupleFn).Perm (allTermIndices.map fun idx ↦ (tupleFn idx, rawExp idx)) := by
  rw [sortedAllPairs, allTermIndices, list_map_flatMap]
  have hgrid : gaGrid20 =
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] ++
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4)] ++
      [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4)] ++
      [(3, 0), (3, 1), (3, 2), (3, 3), (3, 4)] := rfl
  rw [hgrid, flatMap_append4]
  refine (merge4_perm _ _ _ _).trans ?_
  exact (((sortedRow_perm _ 0).append (sortedRow_perm _ 1)).append
    (sortedRow_perm _ 2)).append (sortedRow_perm _ 3)

private def isBalancedSorted (tupleFn : TermIdx → Tuple5) : Bool :=
  checkBlocks6 (sortedAllPairs tupleFn)

private theorem allTermIndices_nodup : allTermIndices.Nodup := by
  have hgrid : gaGrid20.Nodup := by decide
  have hpairs : pairs36.Nodup := by decide
  rw [allTermIndices, List.nodup_flatMap]
  refine ⟨fun p _ ↦ hpairs.map fun il₁ il₂ h ↦ ?_, ?_⟩
  · have h2 := (Prod.mk.inj h).2
    exact Prod.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2)
  · refine hgrid.imp fun {p₁ p₂} hne ↦ List.disjoint_left.mpr fun idx h1 h2 ↦ ?_
    simp only [List.mem_map] at h1 h2
    rcases h1 with ⟨il₁, _, rfl⟩
    rcases h2 with ⟨il₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

private theorem allTermIndices_length : allTermIndices.length = 720 := by
  have hlen : ∀ (l : List (Fin 4 × Fin 5)),
      (l.flatMap fun p ↦ pairs36.map fun il ↦ ((p, il.1, il.2) : TermIdx)).length =
        l.length * 36 := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      have hp : pairs36.length = 36 := by decide
      rw [hp]
      ring
  have hg : gaGrid20.length = 20 := by decide
  rw [allTermIndices, hlen, hg]

private theorem allTermIndices_toFinset : allTermIndices.toFinset = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup allTermIndices_nodup, allTermIndices_length]
  simp

private theorem list_count_map_eq_filter_length {α β : Type*} [DecidableEq β]
    (f : α → β) (y : β) : ∀ l : List α,
    (l.map f).count y = (l.filter fun x ↦ decide (f x = y)).length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.count_cons, List.filter_cons]
    by_cases h : f x = y
    · simp [h, list_count_map_eq_filter_length f y xs]
    · simp [h, list_count_map_eq_filter_length f y xs]

private theorem count_map_eq_card (tupleFn : TermIdx → Tuple5) (q : Tuple5) (r : Fin 3) :
    (allTermIndices.map fun idx ↦ (tupleFn idx, rawExp idx)).count (q, r) =
      (Finset.univ.filter fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = r).card := by
  rw [← allTermIndices_toFinset]
  have hset :
      (allTermIndices.toFinset.filter fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = r) =
        (allTermIndices.filter fun idx ↦
          decide ((tupleFn idx, rawExp idx) = (q, r))).toFinset := by
    ext idx
    simp
  rw [hset, List.toFinset_card_of_nodup (allTermIndices_nodup.filter _),
    list_count_map_eq_filter_length]

private theorem vanish_of_sorted_blocks {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TernaryMul T] {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (x : Fin 5 → T)
    (tupleFn : TermIdx → Tuple5) (hbal : isBalancedSorted tupleFn = true) :
    ∑ idx : TermIdx, pow3 ω (rawExp idx) • midProdTuple x (tupleFn idx) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := tupleFn) (t := Finset.univ.image tupleFn)
    (fun idx _ ↦ Finset.mem_image_of_mem tupleFn (Finset.mem_univ idx))]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hperm := sortedAllPairs_perm tupleFn
  have heq_counts := checkBlocks6_count_eq _ hbal q
  have hc01 : (Finset.univ.filter fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = 0).card =
      (Finset.univ.filter fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = 1).card := by
    rw [← count_map_eq_card, ← count_map_eq_card, ← hperm.count_eq, ← hperm.count_eq]
    exact heq_counts.1
  have hc12 : (Finset.univ.filter fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = 1).card =
      (Finset.univ.filter fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = 2).card := by
    rw [← count_map_eq_card, ← count_map_eq_card, ← hperm.count_eq, ← hperm.count_eq]
    exact heq_counts.2
  have hrewrite :
      ∑ idx : TermIdx with tupleFn idx = q,
        pow3 ω (rawExp idx) • midProdTuple x (tupleFn idx) =
        (∑ idx : TermIdx with tupleFn idx = q, pow3 ω (rawExp idx)) •
          midProdTuple x q := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    simp only [Finset.mem_filter] at hidx
    rw [hidx.2]
  rw [hrewrite]
  have hcoeff :
      (∑ idx : TermIdx with tupleFn idx = q, pow3 ω (rawExp idx)) = 0 := by
    have hsplit :
        ∀ idx ∈ Finset.univ.filter (fun idx : TermIdx ↦ tupleFn idx = q),
          rawExp idx ∈ (Finset.univ : Finset (Fin 3)) := fun _ _ ↦ Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to (g := rawExp) hsplit, Fin.sum_univ_three]
    simp only [Finset.filter_filter]
    have hterm : ∀ r : Fin 3,
        (∑ idx ∈ Finset.univ.filter fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = r,
          pow3 ω (rawExp idx)) =
        ((Finset.univ.filter fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = r).card : ℂ) *
          pow3 ω r := by
      intro r
      have h1 : ∀ idx ∈ Finset.univ.filter (fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = r),
          pow3 ω (rawExp idx) = pow3 ω r := by
        intro idx hidx
        simp only [Finset.mem_filter] at hidx
        rw [hidx.2.2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hterm 0, hterm 1, hterm 2, hc01, hc12]
    simp only [pow3]
    linear_combination
      ((Finset.univ.filter fun idx : TermIdx ↦ tupleFn idx = q ∧ rawExp idx = 2).card : ℂ) *
        cubeRoot_one_add_add_conj hω
  rw [hcoeff, zero_smul]

private theorem evalRawTerm_eq_midProdTuple_of_firstKind {T : Type*} [TernaryMul T]
    [IsTernaryAssocFirstKind T] (x : Fin 5 → T) (shape : Fin 3) (q : Tuple5) :
    evalRawTerm x shape q = midProdTuple x q := by
  fin_cases shape
  · exact tmul_assoc₁_lm (x q.1) (x q.2.1) (x q.2.2.1) (x q.2.2.2.1) (x q.2.2.2.2)
  · rfl
  · exact (tmul_assoc₁_mr (x q.1) (x q.2.1) (x q.2.2.1) (x q.2.2.2.1) (x q.2.2.2.2)).symm

private def normTuple₂ (shape : Fin 3) (q : Tuple5) : Tuple5 :=
  if Nat.beq shape.val 1 then q
  else (q.1, q.2.2.2.1, q.2.2.1, q.2.1, q.2.2.2.2)

private theorem evalRawTerm_eq_midProdTuple_of_secondKind {T : Type*} [TernaryMul T]
    [IsTernaryAssocSecondKind T] (x : Fin 5 → T) (shape : Fin 3) (q : Tuple5) :
    evalRawTerm x shape q = midProdTuple x (normTuple₂ shape q) := by
  fin_cases shape
  · exact tmul_assoc₂_lm (x q.1) (x q.2.1) (x q.2.2.1) (x q.2.2.2.1) (x q.2.2.2.2)
  · rfl
  · exact (tmul_assoc₂_mr (x q.1) (x q.2.1) (x q.2.2.1) (x q.2.2.2.1) (x q.2.2.2.2)).symm

private theorem rawTuple_balanced : isBalancedSorted rawTuple = true := by
  decide

private def rawTuple₂ (idx : TermIdx) : Tuple5 :=
  normTuple₂ (rawShape idx) (rawTuple idx)

private theorem rawTuple₂_balanced : isBalancedSorted rawTuple₂ = true := by
  decide

/-- The ternary commutator at a primitive cube root of unity `ω` satisfies the 20-term basic
identity (`\label{identity}`) under ternary associativity of the first kind. -/
theorem basicIdentityExpr_eq_zero_of_firstKind {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TernaryMul T] [IsComplexTernaryAlgebra T] [IsTernaryAssocFirstKind T]
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c d f : T) :
    @basicIdentityExpr T _ ⟨ternaryBracket ω⟩ a b c d f = 0 := by
  let x : Fin 5 → T := ![a, b, c, d, f]
  change @basicIdentityExpr T _ ⟨ternaryBracket ω⟩ (x 0) (x 1) (x 2) (x 3) (x 4) = 0
  rw [basicIdentityExpr_eq_rawSum hω x]
  simp_rw [evalRawTerm_eq_midProdTuple_of_firstKind]
  exact vanish_of_sorted_blocks hω x rawTuple rawTuple_balanced

/-- The ternary commutator at a primitive cube root of unity `ω` satisfies the 20-term basic
identity (`\label{identity}`) under ternary associativity of the second kind. -/
theorem basicIdentityExpr_eq_zero_of_secondKind {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TernaryMul T] [IsComplexTernaryAlgebra T] [IsTernaryAssocSecondKind T]
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c d f : T) :
    @basicIdentityExpr T _ ⟨ternaryBracket ω⟩ a b c d f = 0 := by
  let x : Fin 5 → T := ![a, b, c, d, f]
  change @basicIdentityExpr T _ ⟨ternaryBracket ω⟩ (x 0) (x 1) (x 2) (x 3) (x 4) = 0
  rw [basicIdentityExpr_eq_rawSum hω x]
  simp_rw [evalRawTerm_eq_midProdTuple_of_secondKind]
  exact vanish_of_sorted_blocks hω x rawTuple₂ rawTuple₂_balanced

/-- **Theorem 1** (`\label{theorem identity}`, first-kind associativity): for any complex ternary
algebra associative of the first kind and any primitive cube root of unity `ω`, the ternary
commutator and its conjugate satisfy cyclic `ω`-symmetry and the 20-term basic identity. -/
theorem theorem_one_firstKind {T : Type*} [AddCommGroup T] [Module ℂ T] [TernaryMul T]
    [IsComplexTernaryAlgebra T] [IsTernaryAssocFirstKind T]
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c d f : T) :
    ternaryBracket ω a b c = ω • ternaryBracket ω b c a ∧
      ternaryBracket ω a b c = starRingEnd ℂ ω • ternaryBracket ω c a b ∧
      ternaryBracketConj ω a b c = starRingEnd ℂ ω • ternaryBracketConj ω b c a ∧
      ternaryBracketConj ω a b c = ω • ternaryBracketConj ω c a b ∧
      @basicIdentityExpr T _ ⟨ternaryBracket ω⟩ a b c d f = 0 :=
  ⟨ternaryBracket_cycle_one hω a b c,
    ternaryBracket_cycle_two hω a b c,
    ternaryBracketConj_cycle_one hω a b c,
    ternaryBracketConj_cycle_two hω a b c,
    basicIdentityExpr_eq_zero_of_firstKind hω a b c d f⟩

/-- **Theorem 1** (`\label{theorem identity}`, second-kind associativity): for any complex ternary
algebra associative of the second kind and any primitive cube root of unity `ω`, the ternary
commutator and its conjugate satisfy cyclic `ω`-symmetry and the 20-term basic identity. -/
theorem theorem_one_secondKind {T : Type*} [AddCommGroup T] [Module ℂ T] [TernaryMul T]
    [IsComplexTernaryAlgebra T] [IsTernaryAssocSecondKind T]
    {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c d f : T) :
    ternaryBracket ω a b c = ω • ternaryBracket ω b c a ∧
      ternaryBracket ω a b c = starRingEnd ℂ ω • ternaryBracket ω c a b ∧
      ternaryBracketConj ω a b c = starRingEnd ℂ ω • ternaryBracketConj ω b c a ∧
      ternaryBracketConj ω a b c = ω • ternaryBracketConj ω c a b ∧
      @basicIdentityExpr T _ ⟨ternaryBracket ω⟩ a b c d f = 0 :=
  ⟨ternaryBracket_cycle_one hω a b c,
    ternaryBracket_cycle_two hω a b c,
    ternaryBracketConj_cycle_one hω a b c,
    ternaryBracketConj_cycle_two hω a b c,
    basicIdentityExpr_eq_zero_of_secondKind hω a b c d f⟩

/-- **Theorem 1** (`\label{theorem identity}`, combined statement for any `IsTernaryAlgebra T`). -/
theorem theorem_one {T : Type*} [AddCommGroup T] [Module ℂ T] [TernaryMul T]
    (hT : IsTernaryAlgebra T) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) (a b c d f : T) :
    ternaryBracket ω a b c = ω • ternaryBracket ω b c a ∧
      ternaryBracket ω a b c = starRingEnd ℂ ω • ternaryBracket ω c a b ∧
      ternaryBracketConj ω a b c = starRingEnd ℂ ω • ternaryBracketConj ω b c a ∧
      ternaryBracketConj ω a b c = ω • ternaryBracketConj ω c a b ∧
      @basicIdentityExpr T _ ⟨ternaryBracket ω⟩ a b c d f = 0 := by
  rcases hT with ⟨hcomp, h1 | h2⟩
  · exact @theorem_one_firstKind T _ _ _ hcomp h1 ω hω a b c d f
  · exact @theorem_one_secondKind T _ _ _ hcomp h2 ω hω a b c d f

/-- Any ternary algebra `T` equipped with the ternary commutator `ternaryBracket ω` at a primitive
cube root of unity `ω` is a ternary `ω`-Lie algebra (Definition 1). -/
theorem ternaryBracket_isTernaryOmegaLieAlgebra {T : Type*} [AddCommGroup T] [Module ℂ T]
    [TernaryMul T] (hT : IsTernaryAlgebra T) {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    @IsTernaryOmegaLieAlgebra ω T _ _ ⟨ternaryBracket ω⟩ := by
  rcases hT with ⟨hcomp, hassoc⟩
  let _ : TernaryBracket T := ⟨ternaryBracket ω⟩
  refine
    { bracket_add_left := ternaryBracket_add_left ω
      bracket_smul_left := ternaryBracket_smul_left ω
      bracket_add_mid := ternaryBracket_add_mid ω
      bracket_smul_mid := ternaryBracket_smul_mid ω
      bracket_add_right := ternaryBracket_add_right ω
      bracket_smul_right := ternaryBracket_smul_right ω
      omega_symm_left := ternaryBracket_cycle_one hω
      basic_identity := fun a b c d f ↦ ?_ }
  rcases hassoc with h1 | h2
  · exact @basicIdentityExpr_eq_zero_of_firstKind T _ _ _ hcomp h1 ω hω a b c d f
  · exact @basicIdentityExpr_eq_zero_of_secondKind T _ _ _ hcomp h2 ω hω a b c d f

end Papers.arxiv_2409_02557

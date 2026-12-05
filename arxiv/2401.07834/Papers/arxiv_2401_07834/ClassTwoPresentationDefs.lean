module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, William Cocke, Andrew
   Misseldine, Geetha Venkataraman, "Exponent-Critical Groups", arXiv:2401.07834,
   https://arxiv.org/abs/2401.07834, DOI: https://doi.org/10.1515/jgth-2024-0177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Defining Presentation, Order, and Normal Form of $2$-Generated Class-$2$ $p$-Groups

This module defines `Papers.arxiv_2401_07834.ClassTwoPresentedGroup p α β ρ σ`:
$$G(p, \alpha, \beta, \rho, \sigma) =
  \left\langle a, b \;\middle|\;
    [a, b]^p = [a, b, a] = [a, b, b] = 1,\;
    a^{p^\alpha} = [a, b]^{p^\rho},\;
    b^{p^\beta} = [a, b]^{p^\sigma}
  \right\rangle$$
with right-handed commutator convention $[x, y] = x^{-1} y^{-1} x y$, establishes its universal
mapping property, constructs a semidirect-quotient realization, and proves exact order
$p^{\alpha + \beta + 1}$ together with the unique normal form $a^i b^j [a, b]^k$. Derived
subgroup structure, abelianization, exponents, and canonical parameter uniqueness are developed in
`Papers.arxiv_2401_07834.ClassTwoPresentationBase`, and the full existence and `∃!`
classification theorems are proved in `Papers.arxiv_2401_07834.ClassTwoPresentation`.

## Main declarations

* `Papers.arxiv_2401_07834.classTwoRelators`,
  `Papers.arxiv_2401_07834.ClassTwoPresentedGroup`,
  `Papers.arxiv_2401_07834.classTwoGenA`, `Papers.arxiv_2401_07834.classTwoGenB`,
  `Papers.arxiv_2401_07834.classTwoComm`, `Papers.arxiv_2401_07834.classTwoLift`.
* `Papers.arxiv_2401_07834.normalFormMap`,
  `Papers.arxiv_2401_07834.normalFormMap_surjective`,
  `Papers.arxiv_2401_07834.finite_classTwoPresentedGroup`,
  `Papers.arxiv_2401_07834.natCard_classTwoPresentedGroup`,
  `Papers.arxiv_2401_07834.classTwoNormalFormEquiv`.

## Source correspondence

* `main.tex`, `\label{expcriticalpgrp_nc2}` (Theorem 4.2,
  lines 276–310): defining presentation, order, and normal form for finite non-abelian
  $2$-generated $p$-groups of order $p^n$ with derived subgroup of order $p$.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2401_07834

/-! ### 1. Defining Presentation and Universal Mapping Property -/

/-- Relator set on `FreeGroup (Fin 2)` (`a = of 0`, `b = of 1`, `c = a⁻¹ * b⁻¹ * a * b`) for the
five relations $c^p = 1$, $[c, a] = 1$, $[c, b] = 1$, $a^{p^\alpha} = c^{p^\rho}$, and
$b^{p^\beta} = c^{p^\sigma}$. -/
def classTwoRelators (p α β ρ σ : ℕ) : Set (FreeGroup (Fin 2)) :=
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  let c : FreeGroup (Fin 2) := a⁻¹ * b⁻¹ * a * b
  {c ^ p, c⁻¹ * a⁻¹ * c * a, c⁻¹ * b⁻¹ * c * b,
    a ^ (p ^ α) * (c ^ (p ^ ρ))⁻¹, b ^ (p ^ β) * (c ^ (p ^ σ))⁻¹}

/-- Definitional unfolding of `Papers.arxiv_2401_07834.classTwoRelators`. -/
theorem classTwoRelators_def (p α β ρ σ : ℕ) :
    classTwoRelators p α β ρ σ =
      let a : FreeGroup (Fin 2) := FreeGroup.of 0
      let b : FreeGroup (Fin 2) := FreeGroup.of 1
      let c : FreeGroup (Fin 2) := a⁻¹ * b⁻¹ * a * b
      {c ^ p, c⁻¹ * a⁻¹ * c * a, c⁻¹ * b⁻¹ * c * b,
        a ^ (p ^ α) * (c ^ (p ^ ρ))⁻¹, b ^ (p ^ β) * (c ^ (p ^ σ))⁻¹} := by rfl

/-- The two-generator group
$\langle a, b \mid [a, b]^p = [a, b, a] = [a, b, b] = 1,\;
a^{p^\alpha} = [a, b]^{p^\rho},\; b^{p^\beta} = [a, b]^{p^\sigma} \rangle$
with right-handed commutator convention $[x, y] = x^{-1} y^{-1} x y$. -/
@[expose] def ClassTwoPresentedGroup (p α β ρ σ : ℕ) : Type :=
  PresentedGroup (classTwoRelators p α β ρ σ)
deriving Group

/-- First canonical generator $a$ of
`Papers.arxiv_2401_07834.ClassTwoPresentedGroup p α β ρ σ`. -/
def classTwoGenA (p α β ρ σ : ℕ) : ClassTwoPresentedGroup p α β ρ σ :=
  PresentedGroup.of (rels := classTwoRelators p α β ρ σ) 0

/-- Second canonical generator $b$ of
`Papers.arxiv_2401_07834.ClassTwoPresentedGroup p α β ρ σ`. -/
def classTwoGenB (p α β ρ σ : ℕ) : ClassTwoPresentedGroup p α β ρ σ :=
  PresentedGroup.of (rels := classTwoRelators p α β ρ σ) 1

/-- Right-handed generator commutator $c = a^{-1} b^{-1} a b$ in
`Papers.arxiv_2401_07834.ClassTwoPresentedGroup p α β ρ σ`. -/
def classTwoComm (p α β ρ σ : ℕ) : ClassTwoPresentedGroup p α β ρ σ :=
  (classTwoGenA p α β ρ σ)⁻¹ * (classTwoGenB p α β ρ σ)⁻¹ *
    classTwoGenA p α β ρ σ * classTwoGenB p α β ρ σ

/-- Definitional expansion of `Papers.arxiv_2401_07834.classTwoComm`. -/
theorem classTwoComm_def (p α β ρ σ : ℕ) :
    classTwoComm p α β ρ σ =
      (classTwoGenA p α β ρ σ)⁻¹ * (classTwoGenB p α β ρ σ)⁻¹ *
        classTwoGenA p α β ρ σ * classTwoGenB p α β ρ σ := by rfl

private lemma mk_comm_word (p α β ρ σ : ℕ) :
    (PresentedGroup.mk (classTwoRelators p α β ρ σ)
      ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) :
      ClassTwoPresentedGroup p α β ρ σ) = classTwoComm p α β ρ σ := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]; rfl

@[simp, grind =]
theorem classTwoComm_pow_eq_one (p α β ρ σ : ℕ) :
    classTwoComm p α β ρ σ ^ p = 1 := by
  have hp : classTwoComm p α β ρ σ ^ p =
      PresentedGroup.mk (classTwoRelators p α β ρ σ)
        (((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) ^ p) := by
    rw [← mk_comm_word]
    exact (map_pow (PresentedGroup.mk (classTwoRelators p α β ρ σ)) _ p).symm
  rw [hp]; exact PresentedGroup.one_of_mem (by simp [classTwoRelators])

/-- The commutator generator `classTwoComm` commutes with `classTwoGenA`. -/
theorem commute_classTwoComm_genA (p α β ρ σ : ℕ) :
    Commute (classTwoComm p α β ρ σ) (classTwoGenA p α β ρ σ) := by
  have h1 : (classTwoComm p α β ρ σ)⁻¹ * (classTwoGenA p α β ρ σ)⁻¹ *
      classTwoComm p α β ρ σ * classTwoGenA p α β ρ σ = 1 := by
    rw [← mk_comm_word]
    exact PresentedGroup.one_of_mem (rels := classTwoRelators p α β ρ σ)
      (by simp [classTwoRelators])
  rw [commute_iff_eq]
  calc classTwoComm p α β ρ σ * classTwoGenA p α β ρ σ
      = classTwoGenA p α β ρ σ * classTwoComm p α β ρ σ *
          ((classTwoComm p α β ρ σ)⁻¹ * (classTwoGenA p α β ρ σ)⁻¹ *
            classTwoComm p α β ρ σ * classTwoGenA p α β ρ σ) := by group
    _ = classTwoGenA p α β ρ σ * classTwoComm p α β ρ σ := by rw [h1, mul_one]

/-- The commutator generator `classTwoComm` commutes with `classTwoGenB`. -/
theorem commute_classTwoComm_genB (p α β ρ σ : ℕ) :
    Commute (classTwoComm p α β ρ σ) (classTwoGenB p α β ρ σ) := by
  have h1 : (classTwoComm p α β ρ σ)⁻¹ * (classTwoGenB p α β ρ σ)⁻¹ *
      classTwoComm p α β ρ σ * classTwoGenB p α β ρ σ = 1 := by
    rw [← mk_comm_word]
    exact PresentedGroup.one_of_mem (rels := classTwoRelators p α β ρ σ)
      (by simp [classTwoRelators])
  rw [commute_iff_eq]
  calc classTwoComm p α β ρ σ * classTwoGenB p α β ρ σ
      = classTwoGenB p α β ρ σ * classTwoComm p α β ρ σ *
          ((classTwoComm p α β ρ σ)⁻¹ * (classTwoGenB p α β ρ σ)⁻¹ *
            classTwoComm p α β ρ σ * classTwoGenB p α β ρ σ) := by group
    _ = classTwoGenB p α β ρ σ * classTwoComm p α β ρ σ := by rw [h1, mul_one]

/-- The two canonical generators generate `ClassTwoPresentedGroup p α β ρ σ`. -/
@[simp]
theorem closure_classTwoGenA_genB (p α β ρ σ : ℕ) :
    Subgroup.closure ({classTwoGenA p α β ρ σ, classTwoGenB p α β ρ σ} :
      Set (ClassTwoPresentedGroup p α β ρ σ)) = ⊤ := by
  rw [eq_top_iff]; intro x _
  refine PresentedGroup.generated_by (classTwoRelators p α β ρ σ) _ (fun j ↦ ?_) x
  fin_cases j
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- The commutator generator `classTwoComm` lies in the center of
`ClassTwoPresentedGroup p α β ρ σ`. -/
theorem classTwoComm_mem_center (p α β ρ σ : ℕ) :
    classTwoComm p α β ρ σ ∈ Subgroup.center (ClassTwoPresentedGroup p α β ρ σ) := by
  have hle : (⊤ : Subgroup (ClassTwoPresentedGroup p α β ρ σ)) ≤
      Subgroup.centralizer ({classTwoComm p α β ρ σ} : Set _) := by
    rw [← closure_classTwoGenA_genB p α β ρ σ, Subgroup.closure_le]
    intro g hg; rcases Set.mem_insert_iff.mp hg with rfl | hgB
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro _ hz; rw [Set.mem_singleton_iff.mp hz]; exact (commute_classTwoComm_genA p α β ρ σ).eq
    · rw [Set.mem_singleton_iff.mp hgB, SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro _ hz; rw [Set.mem_singleton_iff.mp hz]; exact (commute_classTwoComm_genB p α β ρ σ).eq
  rw [Subgroup.mem_center_iff]
  intro g; exact (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top g)) _ rfl).symm

/-- Because `classTwoComm` commutes with `classTwoGenA` and `classTwoGenB`, the left-handed
commutator `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹` equals `classTwoComm = a⁻¹ * b⁻¹ * a * b`. -/
@[simp, grind =]
theorem commutatorElement_genA_genB (p α β ρ σ : ℕ) :
    ⁅classTwoGenA p α β ρ σ, classTwoGenB p α β ρ σ⁆ = classTwoComm p α β ρ σ := by
  set a := classTwoGenA p α β ρ σ
  set b := classTwoGenB p α β ρ σ
  set c := classTwoComm p α β ρ σ
  have hcba : Commute c (b * a) :=
    (commute_classTwoComm_genB p α β ρ σ).mul_right (commute_classTwoComm_genA p α β ρ σ)
  have hab : a * b = b * a * c := by change a * b = b * a * (a⁻¹ * b⁻¹ * a * b); group
  calc ⁅a, b⁆ = (a * b) * (b * a)⁻¹ := by rw [commutatorElement_def]; group
    _ = b * a * c * (b * a)⁻¹ := by rw [hab]
    _ = b * a * (b * a)⁻¹ * c := by rw [mul_assoc (b * a), hcba.inv_right.eq, ← mul_assoc]
    _ = c := by group

/-- Defining power relation $a^{p^\alpha} = [a, b]^{p^\rho}$ in
`ClassTwoPresentedGroup p α β ρ σ`. -/
theorem classTwoGenA_pow_eq (p α β ρ σ : ℕ) :
    classTwoGenA p α β ρ σ ^ (p ^ α) = classTwoComm p α β ρ σ ^ (p ^ ρ) := by
  refine eq_of_mul_inv_eq_one ?_
  rw [← mk_comm_word]
  exact PresentedGroup.one_of_mem (rels := classTwoRelators p α β ρ σ)
    (by simp [classTwoRelators])

/-- Defining power relation $b^{p^\beta} = [a, b]^{p^\sigma}$ in
`ClassTwoPresentedGroup p α β ρ σ`. -/
theorem classTwoGenB_pow_eq (p α β ρ σ : ℕ) :
    classTwoGenB p α β ρ σ ^ (p ^ β) = classTwoComm p α β ρ σ ^ (p ^ σ) := by
  refine eq_of_mul_inv_eq_one ?_
  rw [← mk_comm_word]
  exact PresentedGroup.one_of_mem (rels := classTwoRelators p α β ρ σ)
    (by simp [classTwoRelators])

/-- Two homomorphisms out of `ClassTwoPresentedGroup p α β ρ σ` are equal when they agree on
`classTwoGenA` and `classTwoGenB`. -/
@[ext]
theorem classTwoPresentedGroup_hom_ext {H : Type*} [Group H] {p α β ρ σ : ℕ}
    {φ ψ : ClassTwoPresentedGroup p α β ρ σ →* H}
    (ha : φ (classTwoGenA p α β ρ σ) = ψ (classTwoGenA p α β ρ σ))
    (hb : φ (classTwoGenB p α β ρ σ) = ψ (classTwoGenB p α β ρ σ)) :
    φ = ψ := by
  apply PresentedGroup.ext; intro j; fin_cases j <;> assumption

/-- Universal group homomorphism `ClassTwoPresentedGroup p α β ρ σ →* H` induced by a pair of
elements `(a, b)` in `H` satisfying the five defining relations. -/
def classTwoLift {H : Type*} [Group H] {p α β ρ σ : ℕ} (a b : H)
    (hcp : (a⁻¹ * b⁻¹ * a * b) ^ p = 1)
    (hca : Commute (a⁻¹ * b⁻¹ * a * b) a)
    (hcb : Commute (a⁻¹ * b⁻¹ * a * b) b)
    (ha : a ^ (p ^ α) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ ρ))
    (hb : b ^ (p ^ β) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ σ)) :
    ClassTwoPresentedGroup p α β ρ σ →* H :=
  PresentedGroup.toGroup (f := ![a, b]) (rels := classTwoRelators p α β ρ σ) (by
    intro r hr
    have hc_eval : FreeGroup.lift ![a, b]
        ((FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1) =
        a⁻¹ * b⁻¹ * a * b := by simp
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · simp [hcp]
    · simp only [map_mul, map_inv, hc_eval, FreeGroup.lift_apply_of, Matrix.cons_val_zero]
      calc (a⁻¹ * b⁻¹ * a * b)⁻¹ * a⁻¹ * (a⁻¹ * b⁻¹ * a * b) * a
          = (a⁻¹ * b⁻¹ * a * b)⁻¹ * a⁻¹ * ((a⁻¹ * b⁻¹ * a * b) * a) := by group
        _ = (a⁻¹ * b⁻¹ * a * b)⁻¹ * a⁻¹ * (a * (a⁻¹ * b⁻¹ * a * b)) := by rw [hca.eq]
        _ = 1 := by group
    · simp only [map_mul, map_inv, hc_eval, FreeGroup.lift_apply_of, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      calc (a⁻¹ * b⁻¹ * a * b)⁻¹ * b⁻¹ * (a⁻¹ * b⁻¹ * a * b) * b
          = (a⁻¹ * b⁻¹ * a * b)⁻¹ * b⁻¹ * ((a⁻¹ * b⁻¹ * a * b) * b) := by group
        _ = (a⁻¹ * b⁻¹ * a * b)⁻¹ * b⁻¹ * (b * (a⁻¹ * b⁻¹ * a * b)) := by rw [hcb.eq]
        _ = 1 := by group
    · simp only [map_mul, map_inv, map_pow, hc_eval, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, ha, mul_inv_cancel]
    · simp only [map_mul, map_inv, map_pow, hc_eval, FreeGroup.lift_apply_of,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hb, mul_inv_cancel])

@[simp, grind =]
theorem classTwoLift_genA {H : Type*} [Group H] {p α β ρ σ : ℕ} (a b : H)
    (hcp : (a⁻¹ * b⁻¹ * a * b) ^ p = 1) (hca : Commute (a⁻¹ * b⁻¹ * a * b) a)
    (hcb : Commute (a⁻¹ * b⁻¹ * a * b) b)
    (ha : a ^ (p ^ α) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ ρ))
    (hb : b ^ (p ^ β) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ σ)) :
    classTwoLift a b hcp hca hcb ha hb (classTwoGenA p α β ρ σ) = a := by
  exact PresentedGroup.toGroup.of _

@[simp, grind =]
theorem classTwoLift_genB {H : Type*} [Group H] {p α β ρ σ : ℕ} (a b : H)
    (hcp : (a⁻¹ * b⁻¹ * a * b) ^ p = 1) (hca : Commute (a⁻¹ * b⁻¹ * a * b) a)
    (hcb : Commute (a⁻¹ * b⁻¹ * a * b) b)
    (ha : a ^ (p ^ α) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ ρ))
    (hb : b ^ (p ^ β) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ σ)) :
    classTwoLift a b hcp hca hcb ha hb (classTwoGenB p α β ρ σ) = b := by
  exact PresentedGroup.toGroup.of _

@[simp, grind =]
theorem classTwoLift_comm {H : Type*} [Group H] {p α β ρ σ : ℕ} (a b : H)
    (hcp : (a⁻¹ * b⁻¹ * a * b) ^ p = 1) (hca : Commute (a⁻¹ * b⁻¹ * a * b) a)
    (hcb : Commute (a⁻¹ * b⁻¹ * a * b) b)
    (ha : a ^ (p ^ α) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ ρ))
    (hb : b ^ (p ^ β) = (a⁻¹ * b⁻¹ * a * b) ^ (p ^ σ)) :
    classTwoLift a b hcp hca hcb ha hb (classTwoComm p α β ρ σ) = a⁻¹ * b⁻¹ * a * b := by
  simp [classTwoComm_def]

/-! ### 2. Semidirect-Quotient Realization, Order, and Normal Form -/

private def zmodModPHom (p k : ℕ) : ZMod (p ^ (k + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)

private def semidirectShearAut (p α β : ℕ) (y : ZMod (p ^ (β + 1))) :
    ZMod (p ^ (α + 1)) × ZMod p ≃+ ZMod (p ^ (α + 1)) × ZMod p where
  toFun xz := (xz.1, xz.2 - zmodModPHom p β y * zmodModPHom p α xz.1)
  invFun xz := (xz.1, xz.2 + zmodModPHom p β y * zmodModPHom p α xz.1)
  left_inv xz := by ext <;> simp
  right_inv xz := by ext <;> simp
  map_add' u v := by
    ext; · rfl
    · change (u.2 + v.2) - zmodModPHom p β y * zmodModPHom p α (u.1 + v.1) =
        (u.2 - zmodModPHom p β y * zmodModPHom p α u.1) +
        (v.2 - zmodModPHom p β y * zmodModPHom p α v.1)
      rw [map_add]; ring

private def semidirectAction (p α β : ℕ) :
    Multiplicative (ZMod (p ^ (β + 1))) →*
      MulAut (Multiplicative (ZMod (p ^ (α + 1)) × ZMod p)) where
  toFun y := AddEquiv.toMultiplicative (semidirectShearAut p α β (Multiplicative.toAdd y))
  map_one' := by
    ext xz; · rfl
    · change (semidirectShearAut p α β 0 (Multiplicative.toAdd xz)).2 =
        (Multiplicative.toAdd xz).2
      simp [semidirectShearAut]
  map_mul' y₁ y₂ := by
    ext xz; · rfl
    · change (semidirectShearAut p α β (Multiplicative.toAdd y₁ + Multiplicative.toAdd y₂)
          (Multiplicative.toAdd xz)).2 =
        (semidirectShearAut p α β (Multiplicative.toAdd y₁)
          (semidirectShearAut p α β (Multiplicative.toAdd y₂) (Multiplicative.toAdd xz))).2
      simp only [semidirectShearAut, AddEquiv.coe_mk, Equiv.coe_fn_mk, map_add]; ring

private abbrev ClassTwoSemidirect (p α β : ℕ) : Type :=
  Multiplicative (ZMod (p ^ (α + 1)) × ZMod p) ⋊[semidirectAction p α β]
    Multiplicative (ZMod (p ^ (β + 1)))

private def mkSemidirect {p α β : ℕ} (x : ZMod (p ^ (α + 1))) (z : ZMod p)
    (y : ZMod (p ^ (β + 1))) : ClassTwoSemidirect p α β :=
  ⟨Multiplicative.ofAdd (x, z), Multiplicative.ofAdd y⟩

private lemma mkSemidirect_mul {p α β : ℕ} (x₁ x₂ : ZMod (p ^ (α + 1))) (z₁ z₂ : ZMod p)
    (y₁ y₂ : ZMod (p ^ (β + 1))) :
    mkSemidirect x₁ z₁ y₁ * mkSemidirect x₂ z₂ y₂ =
      mkSemidirect (x₁ + x₂) (z₁ + z₂ - zmodModPHom p β y₁ * zmodModPHom p α x₂) (y₁ + y₂) := by
  ext; · rfl
  · change z₁ + (z₂ - zmodModPHom p β y₁ * zmodModPHom p α x₂) =
      z₁ + z₂ - zmodModPHom p β y₁ * zmodModPHom p α x₂
    ring
  · rfl

private lemma mkSemidirect_one (p α β : ℕ) :
    (1 : ClassTwoSemidirect p α β) = mkSemidirect 0 0 0 := rfl

private lemma mkSemidirect_inv {p α β : ℕ} (x : ZMod (p ^ (α + 1))) (z : ZMod p)
    (y : ZMod (p ^ (β + 1))) :
    (mkSemidirect x z y)⁻¹ =
      mkSemidirect (-x) (-z - zmodModPHom p β y * zmodModPHom p α x) (-y) := by
  rw [inv_eq_iff_mul_eq_one, mkSemidirect_mul, mkSemidirect_one]
  apply congrArg₂ (fun a b ↦ (⟨a, b⟩ : ClassTwoSemidirect p α β))
  · apply congrArg Multiplicative.ofAdd; ext
    · simp
    · change z + (-z - zmodModPHom p β y * zmodModPHom p α x) -
        zmodModPHom p β y * zmodModPHom p α (-x) = 0
      rw [map_neg]; ring
  · apply congrArg Multiplicative.ofAdd; simp

private lemma mkSemidirect_pow_x {p α β : ℕ} (n : ℕ) :
    (mkSemidirect (p := p) (α := α) (β := β) 1 0 0) ^ n = mkSemidirect n 0 0 := by
  induction n with
  | zero => simp [mkSemidirect_one]
  | succ n ih => rw [pow_succ, ih, mkSemidirect_mul]; simp

private lemma mkSemidirect_pow_y {p α β : ℕ} (n : ℕ) :
    (mkSemidirect (p := p) (α := α) (β := β) 0 0 1) ^ n = mkSemidirect 0 0 n := by
  induction n with
  | zero => simp [mkSemidirect_one]
  | succ n ih => rw [pow_succ, ih, mkSemidirect_mul]; simp

private lemma mkSemidirect_pow_z {p α β : ℕ} (n : ℕ) :
    (mkSemidirect (p := p) (α := α) (β := β) 0 1 0) ^ n = mkSemidirect 0 n 0 := by
  induction n with
  | zero => simp [mkSemidirect_one]
  | succ n ih => rw [pow_succ, ih, mkSemidirect_mul]; simp

private def classTwoCentralSubgroup (p α β ρ σ : ℕ) : Subgroup (ClassTwoSemidirect p α β) :=
  (Subgroup.zpowers (mkSemidirect (p ^ α) (-(p ^ ρ : ZMod p)) 0) ⊔
    Subgroup.zpowers (mkSemidirect 0 (-(p ^ σ : ZMod p)) (p ^ β))) ⊓
    Subgroup.center (ClassTwoSemidirect p α β)

private instance instNormalClassTwoCentralSubgroup (p α β ρ σ : ℕ) :
    (classTwoCentralSubgroup p α β ρ σ).Normal :=
  Subgroup.normal_of_le_center inf_le_right

private abbrev ClassTwoQuotient (p α β ρ σ : ℕ) : Type :=
  ClassTwoSemidirect p α β ⧸ classTwoCentralSubgroup p α β ρ σ

private def socleLiftHom (p k : ℕ) : ZMod p →+ ZMod (p ^ (k + 1)) :=
  ZMod.lift p ⟨zmultiplesHom (ZMod (p ^ (k + 1))) ((p ^ k : ℕ) : ZMod (p ^ (k + 1))), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
      ZMod.natCast_self]⟩

private lemma socleLiftHom_injective {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Function.Injective (socleLiftHom p k) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [injective_iff_map_eq_zero]; intro r hr
  rw [← ZMod.natCast_zmod_val r] at hr
  have heval : socleLiftHom p k (r.val : ZMod p) =
      ((r.val * p ^ k : ℕ) : ZMod (p ^ (k + 1))) := by
    have h1 := ZMod.lift_coe p ⟨zmultiplesHom (ZMod (p ^ (k + 1)))
      ((p ^ k : ℕ) : ZMod (p ^ (k + 1))), by
      rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
        ZMod.natCast_self]⟩ r.val
    simpa [socleLiftHom, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul] using h1
  rw [heval, ZMod.natCast_eq_zero_iff, pow_succ] at hr
  have hdvd : p ∣ r.val :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos k)).mp (by simpa [mul_comm] using hr)
  exact ZMod.val_injective p (by simpa using Nat.eq_zero_of_dvd_of_lt hdvd r.val_lt)

private lemma zmodModPHom_pow_eq_zero {p k : ℕ} (hk : 1 ≤ k) : zmodModPHom p k (p ^ k) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [zmodModPHom, ← Nat.cast_pow, map_natCast, pow_add, pow_one, Nat.cast_mul,
    ZMod.natCast_self, mul_zero]

private lemma zmodModPHom_socleLiftHom_eq_zero {p k : ℕ} (hk : 1 ≤ k) (r : ZMod p) :
    zmodModPHom p k (socleLiftHom p k r) = 0 := by
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
  have heval : socleLiftHom p k (t : ZMod p) = t • ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) :=
    ZMod.lift_coe p _ t
  rw [heval, map_zsmul, Nat.cast_pow, zmodModPHom_pow_eq_zero hk, zsmul_zero]

private lemma mkSemidirect_mem_center_of_modP_zero {p α β : ℕ} {x : ZMod (p ^ (α + 1))}
    {z : ZMod p} {y : ZMod (p ^ (β + 1))} (hx : zmodModPHom p α x = 0)
    (hy : zmodModPHom p β y = 0) :
    mkSemidirect x z y ∈ Subgroup.center (ClassTwoSemidirect p α β) := by
  rw [Subgroup.mem_center_iff]; rintro ⟨u, v⟩
  change mkSemidirect (Multiplicative.toAdd u).1 (Multiplicative.toAdd u).2
      (Multiplicative.toAdd v) * mkSemidirect x z y =
    mkSemidirect x z y * mkSemidirect (Multiplicative.toAdd u).1 (Multiplicative.toAdd u).2
      (Multiplicative.toAdd v)
  rw [mkSemidirect_mul, mkSemidirect_mul, hx, hy, mul_zero, zero_mul, sub_zero, sub_zero]
  apply congrArg₂ (fun a b ↦ (⟨a, b⟩ : ClassTwoSemidirect p α β))
  · apply congrArg Multiplicative.ofAdd; ext <;> exact add_comm _ _
  · apply congrArg Multiplicative.ofAdd; exact add_comm _ y

private def centralRelatorHom (p α β : ℕ) (hβ : 1 ≤ β) (ρ σ : ℕ) :
    Multiplicative (ZMod p × ZMod p) →* ClassTwoSemidirect p α β where
  toFun rs :=
    let r := (Multiplicative.toAdd rs).1
    let s := (Multiplicative.toAdd rs).2
    mkSemidirect (socleLiftHom p α r) (-r * (p ^ ρ : ZMod p) - s * (p ^ σ : ZMod p))
      (socleLiftHom p β s)
  map_one' := by simp [mkSemidirect_one]
  map_mul' u v := by
    change mkSemidirect _ _ _ = mkSemidirect _ _ _ * mkSemidirect _ _ _
    rw [mkSemidirect_mul, zmodModPHom_socleLiftHom_eq_zero hβ, zero_mul, sub_zero]
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, map_add]
    apply congrArg₂ (fun a b ↦ (⟨a, b⟩ : ClassTwoSemidirect p α β))
    · apply congrArg Multiplicative.ofAdd; ext; · rfl
      · change -((Multiplicative.toAdd u).1 + (Multiplicative.toAdd v).1) * ↑p ^ ρ -
            ((Multiplicative.toAdd u).2 + (Multiplicative.toAdd v).2) * ↑p ^ σ =
          -(Multiplicative.toAdd u).1 * ↑p ^ ρ - (Multiplicative.toAdd u).2 * ↑p ^ σ +
            (-(Multiplicative.toAdd v).1 * ↑p ^ ρ - (Multiplicative.toAdd v).2 * ↑p ^ σ)
        ring
    · rfl

private lemma centralRelatorHom_injective {p α β : ℕ} (hp : p.Prime) (hβ : 1 ≤ β) (ρ σ : ℕ) :
    Function.Injective (centralRelatorHom p α β hβ ρ σ) := by
  rw [injective_iff_map_eq_one]; intro rs hrs
  have h1 : socleLiftHom p α (Multiplicative.toAdd rs).1 = socleLiftHom p α 0 := by
    rw [map_zero]
    simpa [centralRelatorHom, mkSemidirect] using
      congrArg (fun g : ClassTwoSemidirect p α β ↦ (Multiplicative.toAdd g.left).1) hrs
  have h2 : socleLiftHom p β (Multiplicative.toAdd rs).2 = socleLiftHom p β 0 := by
    rw [map_zero]
    simpa [centralRelatorHom, mkSemidirect] using
      congrArg (fun g : ClassTwoSemidirect p α β ↦ Multiplicative.toAdd g.right) hrs
  exact Multiplicative.toAdd.injective
    (Prod.ext (socleLiftHom_injective hp α h1) (socleLiftHom_injective hp β h2))

private lemma range_centralRelatorHom_eq {p α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (ρ σ : ℕ) :
    (centralRelatorHom p α β hβ ρ σ).range = classTwoCentralSubgroup p α β ρ σ := by
  let u₁ : ClassTwoSemidirect p α β := mkSemidirect (p ^ α) (-(p ^ ρ : ZMod p)) 0
  let u₂ : ClassTwoSemidirect p α β := mkSemidirect 0 (-(p ^ σ : ZMod p)) (p ^ β)
  have hu₁_c : u₁ ∈ Subgroup.center (ClassTwoSemidirect p α β) :=
    mkSemidirect_mem_center_of_modP_zero (zmodModPHom_pow_eq_zero hα) (map_zero _)
  have hu₂_c : u₂ ∈ Subgroup.center (ClassTwoSemidirect p α β) :=
    mkSemidirect_mem_center_of_modP_zero (map_zero _) (zmodModPHom_pow_eq_zero hβ)
  rw [show classTwoCentralSubgroup p α β ρ σ = Subgroup.zpowers u₁ ⊔ Subgroup.zpowers u₂ from
    inf_eq_left.mpr (sup_le (Subgroup.zpowers_le.mpr hu₁_c) (Subgroup.zpowers_le.mpr hu₂_c))]
  have heval₁ : centralRelatorHom p α β hβ ρ σ (Multiplicative.ofAdd (1, 0)) = u₁ := by
    have h1 : socleLiftHom p α 1 = (p ^ α : ZMod (p ^ (α + 1))) := by
      simpa [socleLiftHom] using ZMod.lift_coe p ⟨zmultiplesHom (ZMod (p ^ (α + 1)))
        ((p ^ α : ℕ) : ZMod (p ^ (α + 1))), by
        rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
          ZMod.natCast_self]⟩ 1
    simp [centralRelatorHom, u₁, h1]
  have heval₂ : centralRelatorHom p α β hβ ρ σ (Multiplicative.ofAdd (0, 1)) = u₂ := by
    have h1 : socleLiftHom p β 1 = (p ^ β : ZMod (p ^ (β + 1))) := by
      simpa [socleLiftHom] using ZMod.lift_coe p ⟨zmultiplesHom (ZMod (p ^ (β + 1)))
        ((p ^ β : ℕ) : ZMod (p ^ (β + 1))), by
        rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
          ZMod.natCast_self]⟩ 1
    simp [centralRelatorHom, u₂, h1]
  apply le_antisymm
  · rintro _ ⟨rs, rfl⟩
    obtain ⟨kr, hkr⟩ := ZMod.intCast_surjective (Multiplicative.toAdd rs).1
    obtain ⟨ks, hks⟩ := ZMod.intCast_surjective (Multiplicative.toAdd rs).2
    have hrs_eq : rs = Multiplicative.ofAdd (1, 0) ^ kr * Multiplicative.ofAdd (0, 1) ^ ks :=
      Multiplicative.toAdd.injective (Prod.ext (by simp [← hkr]) (by simp [← hks]))
    rw [hrs_eq, map_mul, map_zpow, map_zpow, heval₁, heval₂]
    exact mul_mem (le_sup_left (α := Subgroup _) (Subgroup.zpow_mem_zpowers u₁ kr))
      (le_sup_right (α := Subgroup _) (Subgroup.zpow_mem_zpowers u₂ ks))
  · exact sup_le (Subgroup.zpowers_le.mpr ⟨_, heval₁⟩) (Subgroup.zpowers_le.mpr ⟨_, heval₂⟩)

private lemma natCard_classTwoQuotient {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hβ : 1 ≤ β) (ρ σ : ℕ) :
    Nat.card (ClassTwoQuotient p α β ρ σ) = p ^ (α + β + 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (α + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (β + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hcardE : Nat.card (ClassTwoSemidirect p α β) = p ^ (α + β + 3) := by
    let eProd : ClassTwoSemidirect p α β ≃
        Multiplicative (ZMod (p ^ (α + 1)) × ZMod p) × Multiplicative (ZMod (p ^ (β + 1))) :=
      { toFun := fun g ↦ (g.left, g.right), invFun := fun xy ↦ ⟨xy.1, xy.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eProd, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
      Nat.card_zmod]
    calc p ^ (α + 1) * p * p ^ (β + 1) = p ^ (α + 1 + 1) * p ^ (β + 1) := by
          rw [pow_add p (α + 1) 1, pow_one]
      _ = p ^ (α + 1 + 1 + (β + 1)) := (pow_add _ _ _).symm
      _ = p ^ (α + β + 3) := by congr 1; omega
  have hcardZ : Nat.card (classTwoCentralSubgroup p α β ρ σ) = p ^ 2 := by
    rw [← range_centralRelatorHom_eq hα hβ ρ σ]
    let eRng : Multiplicative (ZMod p × ZMod p) ≃
        (centralRelatorHom p α β hβ ρ σ).range :=
      Equiv.ofInjective _ (centralRelatorHom_injective hp hβ ρ σ)
    rw [← Nat.card_congr eRng, Nat.card_congr Multiplicative.toAdd, Nat.card_prod,
      Nat.card_zmod, sq]
  have hprod :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup (classTwoCentralSubgroup p α β ρ σ)
  change Nat.card (ClassTwoSemidirect p α β) =
    Nat.card (ClassTwoQuotient p α β ρ σ) * _ at hprod
  rw [hcardE, hcardZ] at hprod
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (hprod.symm.trans (by rw [← pow_add]))

private lemma mkSemidirect_comm_gen (p α β : ℕ) :
    (mkSemidirect (p := p) (α := α) (β := β) 1 0 0)⁻¹ *
      (mkSemidirect 0 0 1)⁻¹ * mkSemidirect 1 0 0 * mkSemidirect 0 0 1 = mkSemidirect 0 1 0 := by
  simp only [mkSemidirect_inv, mkSemidirect_mul, map_zero, map_one, mul_zero, zero_mul]
  apply congrArg₂ (fun a b ↦ (⟨a, b⟩ : ClassTwoSemidirect p α β))
  · apply congrArg Multiplicative.ofAdd; ext
    · change (-1 : ZMod (p ^ (α + 1))) + (-0) + 1 + 0 = 0; ring
    · dsimp only
      simp only [map_neg, map_one, map_zero, neg_zero, sub_zero, mul_zero, add_zero,
        zero_add, mul_one, sub_neg_eq_add]
  · apply congrArg Multiplicative.ofAdd; simp

private def toQuotientGroupHom (p α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β) (ρ σ : ℕ) :
    ClassTwoPresentedGroup p α β ρ σ →* ClassTwoQuotient p α β ρ σ := by
  let qmk := QuotientGroup.mk' (classTwoCentralSubgroup p α β ρ σ)
  let qa := qmk (mkSemidirect 1 0 0); let qb := qmk (mkSemidirect 0 0 1)
  have hqc : qa⁻¹ * qb⁻¹ * qa * qb = qmk (mkSemidirect 0 1 0) := by
    simp only [qa, qb, ← map_inv, ← map_mul, mkSemidirect_comm_gen]
  have hc_center : mkSemidirect (p := p) (α := α) (β := β) 0 1 0 ∈
      Subgroup.center (ClassTwoSemidirect p α β) :=
    mkSemidirect_mem_center_of_modP_zero (map_zero _) (map_zero _)
  refine classTwoLift qa qb ?_ ?_ ?_ ?_ ?_
  · rw [hqc, ← map_pow, mkSemidirect_pow_z, ZMod.natCast_self, ← mkSemidirect_one, map_one]
  · rw [hqc, commute_iff_eq, ← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hc_center _).symm]
  · rw [hqc, commute_iff_eq, ← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hc_center _).symm]
  · rw [hqc, ← map_pow, ← map_pow, mkSemidirect_pow_x, mkSemidirect_pow_z]
    apply QuotientGroup.eq.mpr; rw [mkSemidirect_inv, mkSemidirect_mul]
    have hmem : mkSemidirect (-(p ^ α : ZMod (p ^ (α + 1)))) ((p ^ ρ : ZMod p)) 0 =
        centralRelatorHom p α β hβ ρ σ (Multiplicative.ofAdd (-1, 0)) := by
      have h1 : socleLiftHom p α (-1) = -(p ^ α : ZMod (p ^ (α + 1))) := by
        simpa [socleLiftHom] using ZMod.lift_coe p ⟨zmultiplesHom (ZMod (p ^ (α + 1)))
          ((p ^ α : ℕ) : ZMod (p ^ (α + 1))), by
          rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
            ZMod.natCast_self]⟩ (-1)
      simp [centralRelatorHom, h1]
    have hprod_eq :
        (mkSemidirect (p := p) (α := α) (β := β) (-((p ^ α : ℕ) : ZMod (p ^ (α + 1))) + 0)
          (-(0 : ZMod p) - zmodModPHom p β 0 *
              zmodModPHom p α ((p ^ α : ℕ) : ZMod (p ^ (α + 1))) +
            ((p ^ ρ : ℕ) : ZMod p) - zmodModPHom p β (-0) * zmodModPHom p α 0) (-0 + 0)) =
        mkSemidirect (-(p ^ α : ZMod (p ^ (α + 1)))) ((p ^ ρ : ZMod p)) 0 := by
      apply congrArg₂ (fun a b ↦ (⟨a, b⟩ : ClassTwoSemidirect p α β))
      · apply congrArg Multiplicative.ofAdd; ext <;> simp
      · apply congrArg Multiplicative.ofAdd; simp
    rw [hprod_eq, hmem, ← range_centralRelatorHom_eq hα hβ ρ σ]; exact ⟨_, rfl⟩
  · rw [hqc, ← map_pow, ← map_pow, mkSemidirect_pow_y, mkSemidirect_pow_z]
    apply QuotientGroup.eq.mpr; rw [mkSemidirect_inv, mkSemidirect_mul]
    have hmem : mkSemidirect 0 ((p ^ σ : ZMod p)) (-(p ^ β : ZMod (p ^ (β + 1)))) =
        centralRelatorHom p α β hβ ρ σ (Multiplicative.ofAdd (0, -1)) := by
      have h1 : socleLiftHom p β (-1) = -(p ^ β : ZMod (p ^ (β + 1))) := by
        simpa [socleLiftHom] using ZMod.lift_coe p ⟨zmultiplesHom (ZMod (p ^ (β + 1)))
          ((p ^ β : ℕ) : ZMod (p ^ (β + 1))), by
          rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
            ZMod.natCast_self]⟩ (-1)
      simp [centralRelatorHom, h1]
    have hprod_eq :
        (mkSemidirect (p := p) (α := α) (β := β) (-(0 : ZMod (p ^ (α + 1))) + 0)
          (-(0 : ZMod p) - zmodModPHom p β ((p ^ β : ℕ) : ZMod (p ^ (β + 1))) *
              zmodModPHom p α 0 + ((p ^ σ : ℕ) : ZMod p) -
            zmodModPHom p β (-((p ^ β : ℕ) : ZMod (p ^ (β + 1)))) * zmodModPHom p α 0)
          (-((p ^ β : ℕ) : ZMod (p ^ (β + 1))) + 0)) =
        mkSemidirect 0 ((p ^ σ : ZMod p)) (-(p ^ β : ZMod (p ^ (β + 1)))) := by
      apply congrArg₂ (fun a b ↦ (⟨a, b⟩ : ClassTwoSemidirect p α β))
      · apply congrArg Multiplicative.ofAdd; ext <;> simp
      · apply congrArg Multiplicative.ofAdd; simp
    rw [hprod_eq, hmem, ← range_centralRelatorHom_eq hα hβ ρ σ]; exact ⟨_, rfl⟩

private lemma toQuotientGroupHom_surjective {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hβ : 1 ≤ β) (ρ σ : ℕ) :
    Function.Surjective (toQuotientGroupHom p α β hα hβ ρ σ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (α + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ (β + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  intro q; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (classTwoCentralSubgroup p α β ρ σ) q
  let x := (Multiplicative.toAdd g.left).1
  let z := (Multiplicative.toAdd g.left).2
  let y := Multiplicative.toAdd g.right
  have hg_eq : g = (mkSemidirect 1 0 0) ^ x.val * (mkSemidirect 0 0 1) ^ y.val *
      (mkSemidirect 0 1 0) ^ z.val := by
    rw [mkSemidirect_pow_x, mkSemidirect_pow_y, mkSemidirect_pow_z, mkSemidirect_mul,
      mkSemidirect_mul]
    simp only [ZMod.natCast_zmod_val, map_zero, mul_zero, sub_zero, add_zero, zero_add]
    ext <;> rfl
  refine ⟨classTwoGenA p α β ρ σ ^ x.val * classTwoGenB p α β ρ σ ^ y.val *
    classTwoComm p α β ρ σ ^ z.val, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, toQuotientGroupHom, classTwoLift_genA,
    classTwoLift_genB, classTwoLift_comm]
  simp only [← map_inv, ← map_mul, mkSemidirect_comm_gen]
  exact congrArg (QuotientGroup.mk' (classTwoCentralSubgroup p α β ρ σ)) hg_eq.symm

/-- Normal-form map `(i, j, k) ↦ a^i b^j [a, b]^k` from
`Fin (p ^ α) × Fin (p ^ β) × Fin p` to `ClassTwoPresentedGroup p α β ρ σ`. -/
def normalFormMap (p α β ρ σ : ℕ) :
    Fin (p ^ α) × Fin (p ^ β) × Fin p → ClassTwoPresentedGroup p α β ρ σ :=
  fun ijk ↦ classTwoGenA p α β ρ σ ^ ijk.1.1 * classTwoGenB p α β ρ σ ^ ijk.2.1.1 *
    classTwoComm p α β ρ σ ^ ijk.2.2.1

/-- Evaluation of `Papers.arxiv_2401_07834.normalFormMap` on a normal-form triple `(i, j, k)`. -/
@[simp, grind =]
theorem normalFormMap_apply (p α β ρ σ : ℕ) (ijk : Fin (p ^ α) × Fin (p ^ β) × Fin p) :
    normalFormMap p α β ρ σ ijk =
      classTwoGenA p α β ρ σ ^ ijk.1.1 * classTwoGenB p α β ρ σ ^ ijk.2.1.1 *
        classTwoComm p α β ρ σ ^ ijk.2.2.1 := by rfl

/-- Every element of `ClassTwoPresentedGroup p α β ρ σ` admits a normal-form representation
$a^i b^j [a, b]^k$ with $i < p^\alpha$, $j < p^\beta$, $k < p$. -/
theorem normalFormMap_surjective {p α β : ℕ} (hp : p.Prime) (ρ σ : ℕ) :
    Function.Surjective (normalFormMap p α β ρ σ) := by
  set G := ClassTwoPresentedGroup p α β ρ σ
  set a := classTwoGenA p α β ρ σ; set b := classTwoGenB p α β ρ σ
  set c := classTwoComm p α β ρ σ
  have hp_pos : 0 < p := hp.pos
  have hpa_pos : 0 < p ^ α := pow_pos hp_pos α; have hpb_pos : 0 < p ^ β := pow_pos hp_pos β
  have hca : Commute c a := commute_classTwoComm_genA p α β ρ σ
  have hcb : Commute c b := commute_classTwoComm_genB p α β ρ σ
  have hcp : c ^ p = 1 := classTwoComm_pow_eq_one p α β ρ σ
  have hc_mod : ∀ m : ℕ, c ^ m = c ^ (m % p) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m p]; rw [pow_add, pow_mul, hcp, one_pow, one_mul]
  have hba : b * a = a * b * c⁻¹ := by change b * a = a * b * (a⁻¹ * b⁻¹ * a * b)⁻¹; group
  have hba_pow : ∀ i : ℕ, b * a ^ i = a ^ i * b * (c⁻¹) ^ i := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      calc b * a ^ (i + 1) = (b * a ^ i) * a := by rw [pow_succ, ← mul_assoc]
        _ = a ^ i * b * ((c⁻¹) ^ i * a) := by rw [ih, mul_assoc]
        _ = a ^ i * (b * a) * (c⁻¹) ^ i := by
            rw [(hca.inv_left.pow_left i).eq]; simp only [mul_assoc]
        _ = a ^ (i + 1) * b * (c⁻¹) ^ (i + 1) := by
            rw [hba, pow_succ a, pow_succ' (c⁻¹)]; simp only [mul_assoc]
  have hcinv : c⁻¹ = c ^ (p - 1) := inv_eq_of_mul_eq_one_right
    (by rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le, hcp])
  have ha_mul_mem : ∀ x ∈ Set.range (normalFormMap p α β ρ σ),
      a * x ∈ Set.range (normalFormMap p α β ρ σ) := by
    rintro _ ⟨⟨i, j, k⟩, rfl⟩; rw [normalFormMap_apply]
    rw [show a * (a ^ i.1 * b ^ j.1 * c ^ k.1) = a ^ (i.1 + 1) * b ^ j.1 * c ^ k.1 by
      simp only [pow_succ', mul_assoc]]
    by_cases hi : i.1 + 1 < p ^ α
    · exact ⟨(⟨i.1 + 1, hi⟩, j, k), rfl⟩
    · rw [show i.1 + 1 = p ^ α by omega, classTwoGenA_pow_eq,
        ((hcb.pow_left (p ^ ρ)).pow_right j.1).eq, mul_assoc, ← pow_add, hc_mod]
      exact ⟨(⟨0, hpa_pos⟩, j, ⟨(p ^ ρ + k.1) % p, Nat.mod_lt _ hp_pos⟩), by simp [b, c]⟩
  have hb_mul_mem : ∀ x ∈ Set.range (normalFormMap p α β ρ σ),
      b * x ∈ Set.range (normalFormMap p α β ρ σ) := by
    rintro _ ⟨⟨i, j, k⟩, rfl⟩; rw [normalFormMap_apply]
    have hstep : b * (a ^ i.1 * b ^ j.1 * c ^ k.1) =
        a ^ i.1 * b ^ (j.1 + 1) * c ^ ((p - 1) * i.1 + k.1) := by
      calc b * (a ^ i.1 * b ^ j.1 * c ^ k.1)
          = a ^ i.1 * b * ((c⁻¹) ^ i.1 * b ^ j.1) * c ^ k.1 := by
              rw [← mul_assoc b, ← mul_assoc b, hba_pow]; simp only [mul_assoc]
        _ = a ^ i.1 * (b * b ^ j.1) * ((c⁻¹) ^ i.1 * c ^ k.1) := by
              rw [((hcb.inv_left.pow_left i.1).pow_right j.1).eq]; simp only [mul_assoc]
        _ = a ^ i.1 * b ^ (j.1 + 1) * c ^ ((p - 1) * i.1 + k.1) := by
              rw [← pow_succ' b, hcinv, ← pow_mul, ← pow_add]
    rw [hstep]
    by_cases hj : j.1 + 1 < p ^ β
    · rw [hc_mod]
      exact ⟨(i, ⟨j.1 + 1, hj⟩, ⟨((p - 1) * i.1 + k.1) % p, Nat.mod_lt _ hp_pos⟩), rfl⟩
    · rw [show j.1 + 1 = p ^ β by omega, classTwoGenB_pow_eq, mul_assoc, ← pow_add, hc_mod]
      exact ⟨(i, ⟨0, hpb_pos⟩, ⟨(p ^ σ + ((p - 1) * i.1 + k.1)) % p, Nat.mod_lt _ hp_pos⟩), by
        simp [a, c]⟩
  have hpow_mem : ∀ {g : G}, (∀ x ∈ Set.range (normalFormMap p α β ρ σ),
      g * x ∈ Set.range (normalFormMap p α β ρ σ)) → ∀ (m : ℕ) (x : G),
      x ∈ Set.range (normalFormMap p α β ρ σ) →
        g ^ m * x ∈ Set.range (normalFormMap p α β ρ σ) := fun hg m x hx ↦ by
    induction m with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ', mul_assoc]; exact hg _ ih
  let H : Subgroup G :=
    { carrier := {g : G | ∀ x ∈ Set.range (normalFormMap p α β ρ σ),
        g * x ∈ Set.range (normalFormMap p α β ρ σ) ∧
          g⁻¹ * x ∈ Set.range (normalFormMap p α β ρ σ)}
      one_mem' := fun x hx ↦ by simpa using hx
      mul_mem' := fun {g₁ g₂} hg₁ hg₂ x hx ↦
        ⟨by rw [mul_assoc]; exact (hg₁ _ (hg₂ _ hx).1).1,
         by rw [mul_inv_rev, mul_assoc]; exact (hg₂ _ (hg₁ _ hx).2).2⟩
      inv_mem' := fun {g} hg x hx ↦ by simpa using (hg x hx).symm }
  have haH : a ∈ H := fun x hx ↦ ⟨ha_mul_mem x hx, by
    have ha_ord : a ^ (p ^ (α + 1)) = 1 := by
      rw [pow_succ, pow_mul, classTwoGenA_pow_eq, ← pow_mul, mul_comm, pow_mul, hcp, one_pow]
    have hinv : a⁻¹ = a ^ (p ^ (α + 1) - 1) := inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp_pos (α + 1)), ha_ord])
    rw [hinv]; exact hpow_mem ha_mul_mem _ x hx⟩
  have hbH : b ∈ H := fun x hx ↦ ⟨hb_mul_mem x hx, by
    have hb_ord : b ^ (p ^ (β + 1)) = 1 := by
      rw [pow_succ, pow_mul, classTwoGenB_pow_eq, ← pow_mul, mul_comm, pow_mul, hcp, one_pow]
    have hinv : b⁻¹ = b ^ (p ^ (β + 1) - 1) := inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', Nat.sub_add_cancel (pow_pos hp_pos (β + 1)), hb_ord])
    rw [hinv]; exact hpow_mem hb_mul_mem _ x hx⟩
  have hH_top : H = ⊤ := top_unique (by
    rw [← closure_classTwoGenA_genB p α β ρ σ, Subgroup.closure_le]
    intro g hg; rcases Set.mem_insert_iff.mp hg with rfl | hgB
    · exact haH
    · rw [Set.mem_singleton_iff.mp hgB]; exact hbH)
  intro g
  have h1_mem : (1 : G) ∈ Set.range (normalFormMap p α β ρ σ) :=
    ⟨(⟨0, hpa_pos⟩, ⟨0, hpb_pos⟩, ⟨0, hp_pos⟩), by simp⟩
  have hgH : g ∈ H := hH_top ▸ Subgroup.mem_top g
  simpa using (hgH 1 h1_mem).1

/-- For every prime $p$, `ClassTwoPresentedGroup p α β ρ σ` is finite. -/
theorem finite_classTwoPresentedGroup {p : ℕ} (hp : p.Prime) (α β ρ σ : ℕ) :
    Finite (ClassTwoPresentedGroup p α β ρ σ) :=
  Finite.of_surjective (normalFormMap p α β ρ σ) (normalFormMap_surjective hp ρ σ)

private noncomputable def classTwoQuotientMulEquiv {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hβ : 1 ≤ β) (ρ σ : ℕ) :
    ClassTwoPresentedGroup p α β ρ σ ≃* ClassTwoQuotient p α β ρ σ := by
  have : Finite (ClassTwoPresentedGroup p α β ρ σ) := finite_classTwoPresentedGroup hp α β ρ σ
  have hsurj := toQuotientGroupHom_surjective hp hα hβ ρ σ
  have hcard_dom_le : Nat.card (ClassTwoPresentedGroup p α β ρ σ) ≤ p ^ (α + β + 1) := by
    have hle := Nat.card_le_card_of_surjective (normalFormMap p α β ρ σ)
      (normalFormMap_surjective hp ρ σ)
    rwa [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin, ← mul_assoc,
      ← pow_add, ← pow_succ] at hle
  have hcard_cod_le : p ^ (α + β + 1) ≤ Nat.card (ClassTwoPresentedGroup p α β ρ σ) := by
    rw [← natCard_classTwoQuotient hp hα hβ ρ σ]
    exact Nat.card_le_card_of_surjective _ hsurj
  have hcard_eq : Nat.card (ClassTwoPresentedGroup p α β ρ σ) =
      Nat.card (ClassTwoQuotient p α β ρ σ) :=
    (le_antisymm hcard_dom_le hcard_cod_le).trans (natCard_classTwoQuotient hp hα hβ ρ σ).symm
  exact MulEquiv.ofBijective (toQuotientGroupHom p α β hα hβ ρ σ)
    (hsurj.bijective_of_nat_card_le hcard_eq.le)

/-- For $p$ prime and $\alpha, \beta \ge 1$, `ClassTwoPresentedGroup p α β ρ σ` has order
$p^{\alpha + \beta + 1}$. -/
theorem natCard_classTwoPresentedGroup {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (ρ σ : ℕ) :
    Nat.card (ClassTwoPresentedGroup p α β ρ σ) = p ^ (α + β + 1) :=
  (Nat.card_congr (classTwoQuotientMulEquiv hp hα hβ ρ σ).toEquiv).trans
    (natCard_classTwoQuotient hp hα hβ ρ σ)

/-- Unique normal-form bijection `(i, j, k) ↦ a^i b^j [a, b]^k` between
`Fin (p ^ α) × Fin (p ^ β) × Fin p` and `ClassTwoPresentedGroup p α β ρ σ`. -/
noncomputable def classTwoNormalFormEquiv {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hβ : 1 ≤ β) (ρ σ : ℕ) :
    Fin (p ^ α) × Fin (p ^ β) × Fin p ≃ ClassTwoPresentedGroup p α β ρ σ :=
  Equiv.ofBijective (normalFormMap p α β ρ σ)
    ((normalFormMap_surjective (α := α) (β := β) hp ρ σ).bijective_of_nat_card_le (by
      rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin, ← mul_assoc,
        ← pow_add, ← pow_succ, natCard_classTwoPresentedGroup hp hα hβ ρ σ]))

@[simp, grind =]
theorem classTwoNormalFormEquiv_apply {p α β : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (ρ σ : ℕ) (ijk : Fin (p ^ α) × Fin (p ^ β) × Fin p) :
    classTwoNormalFormEquiv hp hα hβ ρ σ ijk =
      classTwoGenA p α β ρ σ ^ ijk.1.1 * classTwoGenB p α β ρ σ ^ ijk.2.1.1 *
        classTwoComm p α β ρ σ ^ ijk.2.2.1 := by
  rw [classTwoNormalFormEquiv, Equiv.ofBijective_apply, normalFormMap_apply]

end Papers.arxiv_2401_07834

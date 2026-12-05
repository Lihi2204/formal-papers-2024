module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, Naufil Sakran,
   "Irreducible Unipotent Numerical Monoids", arXiv:2407.06319,
   https://arxiv.org/abs/2407.06319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06319.SpecialGaps

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric and Strongly Symmetric Irreducible Unipotent Numerical Monoids

This module formalizes Section `S:Irreducibility` of the paper: left, right, and two-sided types
(`leftType`, `rightType`, `twoSidedType`), the symmetric, pseudo-symmetric, strongly symmetric,
and strongly pseudo-symmetric properties, equality of `PF_t(S)` and `F_t(S)` for symmetric monoids
(`P:PF=F`), equality of `F_l(S)`, `F_r(S)`, and `F_t(S)` for strongly symmetric monoids, the
sharp interval-count conjugation equivalence (`theorem_intro_T8_iff_conj`) for `intro:T8` together
with unconditional proofs for commutative monoids, `P(n, ℤ)`, and `n ≤ 3` (while the general
closed-subgroup statement is disproved in `SubgroupErrata.lean`), and the entrywise interval
identity `|n(G(ℕ), C, ≤_e)| = g(S) + |n(S, C, ≤_e)|` together with the repaired lattice-point
count in `P(n, ℕ)`. All results are proved under standard Lean axioms.

## Main declarations

* `leftType`, `rightType`, `twoSidedType`, `twoSidedType_eq_one_of_leftType_rightType_eq_one`:
  pseudo-Frobenius cardinalities and the Remark `|PF_l| = |PF_r| = 1 → |PF_t| = 1`.
* `IsSymmetric`, `IsPseudoSymmetric`, `IsStronglySymmetric`, `IsStronglyPseudoSymmetric`:
  symmetry notions for irreducible unipotent numerical monoids.
* `not_exists_sq_mem_twoSidedFrobenius_of_isSymmetric`,
  `twoSidedPseudoFrobenius_eq_twoSidedFrobenius_of_isSymmetric`, `prop_PF_eq_F`:
  non-existence of square gaps in `F_t(S)` and Proposition `P:PF=F`.
* `frobenius_eq_of_isStronglySymmetric`: equality `F_r(S) = F_l(S) = F_t(S)` for strongly
  symmetric monoids.
* `intervalCount`, `gapIntervalCount`, `gapIntervalCount_eq_gaps_of_isStronglySymmetric`,
  `theorem_intro_T8_iff_conj`, `theorem_intro_T8_of_comm`, `theorem_intro_T8_parabolic`,
  `theorem_intro_T8_dim3`: interval duality `intro:T8` (sharp equivalence and valid families).
* `intervalCount_natPoints_entrywiseLE_ncard_eq`, `parabolic_entrywiseLE_iff_twoSidedOrder`,
  `intervalCount_parabolic_entrywiseLE_ncard_eq`: entrywise interval identity and parabolic
  lattice-point count.

## Source correspondence

Formalizes Section `S:Irreducibility` (`P:PF=F`, Corollary `F_r = F_l = F_t`, Introduction
Theorem `intro:T8`, and the final Proposition) of Mahir Bilen Can and Naufil Sakran,
*Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`. Counterexamples to `intro:T7'`,
`intro:T7`, and the Euclidean-volume formulation `vol(Cube(C)) = 2 g(S)` are formalized in
`Errata.lean`, and the counterexample to general `intro:T8` is formalized in `SubgroupErrata.lean`.

## Formalization Notes

1. Proposition `P:PF=F` (`|PF_t(S)| = |F_t(S)| = 1`) requires `S ≠ G(ℕ)` because the improper
   monoid `G(ℕ)` is vacuously symmetric with `PF_t(G(ℕ)) = F_t(G(ℕ)) = ∅` (`ncard = 0`).
2. Theorem `intro:T8` requires strong symmetry for all `A ∈ G(ℕ) \ S` (the introduction statement
   had an unquantified `A`) and fails as stated for general closed subgroups `G ≤ U(n, ℂ)`
   (disproved in `SubgroupErrata.lean` via `disproof_theorem_intro_T8` on a 3-dimensional
   Zariski-closed subgroup of `U(6, ℂ)`). Here we prove the exact equivalence
   `|n(S, C, ⪯)| = |g(S, C, ⪯)| ↔ ∀ X ∈ gaps G S, C * X * C⁻¹ ∈ natPoints G` and verify it
   unconditionally when `S` is commutative (including `P(n, ℤ)`) and whenever `n ≤ 3`.
3. The final proposition's parabolic specialization states `vol(Cube(C)) = 2 g(S)`, conflating the
   Euclidean volume of the hypercube `[0, c_2] × ⋯ × [0, c_n]` with its integer lattice-point
   count `∏_{j > 0} (c_{0,j} + 1)`; we formalize the exact lattice-point identity.
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

/-! ### Types and Symmetry Definitions -/

section TypesAndSymmetry

variable {n : ℕ}
variable {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
variable {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

/-- The left type `|PF_l(S)|` of a unipotent numerical monoid `S`. -/
noncomputable def leftType (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : ℕ :=
  (leftPseudoFrobenius G S (S : Set _)).ncard

theorem leftType_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    leftType G S = (leftPseudoFrobenius G S (S : Set _)).ncard := by rfl

/-- The right type `|PF_r(S)|` of a unipotent numerical monoid `S`. -/
noncomputable def rightType (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : ℕ :=
  (rightPseudoFrobenius G S (S : Set _)).ncard

theorem rightType_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    rightType G S = (rightPseudoFrobenius G S (S : Set _)).ncard := by rfl

/-- The two-sided type `|PF_t(S)|` of a unipotent numerical monoid `S`. -/
noncomputable def twoSidedType (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : ℕ :=
  (twoSidedPseudoFrobenius G S (S : Set _)).ncard

theorem twoSidedType_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    twoSidedType G S = (twoSidedPseudoFrobenius G S (S : Set _)).ncard := by rfl

/-- An irreducible unipotent numerical monoid `S` in `G` is symmetric if for every gap
`A ∈ G(ℕ) \ S`, either `F_t(S) ∩ A S` or `F_t(S) ∩ S A` is nonempty. -/
def IsSymmetric (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : Prop :=
  IsIrreducible G S ∧
    ∀ A ∈ gaps G S,
      (twoSidedFrobenius G (S : Set _) ∩ ({A} * (S : Set _))).Nonempty ∨
        (twoSidedFrobenius G (S : Set _) ∩ ((S : Set _) * {A})).Nonempty

theorem isSymmetric_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    IsSymmetric G S ↔
      IsIrreducible G S ∧
        ∀ A ∈ gaps G S,
          (twoSidedFrobenius G (S : Set _) ∩ ({A} * (S : Set _))).Nonempty ∨
            (twoSidedFrobenius G (S : Set _) ∩ ((S : Set _) * {A})).Nonempty := by rfl

theorem IsSymmetric.isIrreducible (h : IsSymmetric G S) : IsIrreducible G S := h.1

/-- An irreducible unipotent numerical monoid `S` in `G` is pseudo-symmetric if there exists a
gap `B ∈ G(ℕ) \ S` with `B ^ 2 ∈ F_t(S)` and every gap `A ≠ B` satisfies
`F_t(S) ∩ A S ≠ ∅` or `F_t(S) ∩ S A ≠ ∅`. -/
def IsPseudoSymmetric (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : Prop :=
  IsIrreducible G S ∧
    ∃ B ∈ gaps G S,
      B * B ∈ twoSidedFrobenius G (S : Set _) ∧
        ∀ A ∈ gaps G S \ {B},
          (twoSidedFrobenius G (S : Set _) ∩ ({A} * (S : Set _))).Nonempty ∨
            (twoSidedFrobenius G (S : Set _) ∩ ((S : Set _) * {A})).Nonempty

theorem isPseudoSymmetric_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    IsPseudoSymmetric G S ↔
      IsIrreducible G S ∧
        ∃ B ∈ gaps G S,
          B * B ∈ twoSidedFrobenius G (S : Set _) ∧
            ∀ A ∈ gaps G S \ {B},
              (twoSidedFrobenius G (S : Set _) ∩ ({A} * (S : Set _))).Nonempty ∨
                (twoSidedFrobenius G (S : Set _) ∩ ((S : Set _) * {A})).Nonempty := by rfl

theorem IsPseudoSymmetric.isIrreducible (h : IsPseudoSymmetric G S) : IsIrreducible G S := h.1

/-- An irreducible unipotent numerical monoid `S` in `G` is strongly symmetric if for every gap
`A ∈ G(ℕ) \ S`, `F_t(S) ∩ A S ∩ S A` is nonempty. -/
def IsStronglySymmetric (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : Prop :=
  IsIrreducible G S ∧
    ∀ A ∈ gaps G S,
      (twoSidedFrobenius G (S : Set _) ∩ ({A} * (S : Set _)) ∩ ((S : Set _) * {A})).Nonempty

theorem isStronglySymmetric_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    IsStronglySymmetric G S ↔
      IsIrreducible G S ∧
        ∀ A ∈ gaps G S,
          (twoSidedFrobenius G (S : Set _) ∩ ({A} * (S : Set _)) ∩
            ((S : Set _) * {A})).Nonempty := by rfl

theorem IsStronglySymmetric.isIrreducible (h : IsStronglySymmetric G S) : IsIrreducible G S := h.1

theorem IsStronglySymmetric.isSymmetric (h : IsStronglySymmetric G S) : IsSymmetric G S :=
  ⟨h.1, fun A hA ↦ let ⟨C, hC⟩ := h.2 A hA; Or.inl ⟨C, hC.1⟩⟩

/-- An irreducible unipotent numerical monoid `S` in `G` is strongly pseudo-symmetric if there
exists a gap `B ∈ G(ℕ) \ S` with `B ^ 2 ∈ F_t(S)` and every gap `A ≠ B` satisfies
`F_t(S) ∩ A S ∩ S A ≠ ∅`. -/
def IsStronglyPseudoSymmetric (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) : Prop :=
  IsIrreducible G S ∧
    ∃ B ∈ gaps G S,
      B * B ∈ twoSidedFrobenius G (S : Set _) ∧
        ∀ A ∈ gaps G S \ {B},
          (twoSidedFrobenius G (S : Set _) ∩ ({A} * (S : Set _)) ∩ ((S : Set _) * {A})).Nonempty

theorem isStronglyPseudoSymmetric_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    IsStronglyPseudoSymmetric G S ↔
      IsIrreducible G S ∧
        ∃ B ∈ gaps G S,
          B * B ∈ twoSidedFrobenius G (S : Set _) ∧
            ∀ A ∈ gaps G S \ {B},
              (twoSidedFrobenius G (S : Set _) ∩ ({A} * (S : Set _)) ∩
                ((S : Set _) * {A})).Nonempty := by rfl

theorem IsStronglyPseudoSymmetric.isIrreducible (h : IsStronglyPseudoSymmetric G S) :
    IsIrreducible G S := h.1

theorem IsStronglyPseudoSymmetric.isPseudoSymmetric (h : IsStronglyPseudoSymmetric G S) :
    IsPseudoSymmetric G S := by
  rcases h with ⟨hIrr, B, hBgap, hBB, hrest⟩
  exact ⟨hIrr, B, hBgap, hBB, fun A hA ↦ let ⟨C, hC⟩ := hrest A hA; Or.inl ⟨C, hC.1⟩⟩

end TypesAndSymmetry

/-! ### Sound Theorems of Section 8 -/

section SymmetryTheorems

variable {n : ℕ}
variable {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
variable {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

private theorem IsIrreducible.unm (h : IsIrreducible G S) : IsUnipotentNumericalMonoid G S :=
  ((isIrreducible_def G S).mp h).1

private theorem gaps_eq_sdiff (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)) :
    gaps G S = (natPoints G : Set _) \ (S : Set _) := by
  ext X; exact mem_gaps

private theorem twoSidedFrobenius_eq_singleton_of_mem
    (hIrr : IsIrreducible G S) {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius G (S : Set _)) :
    twoSidedFrobenius G (S : Set _) = {C} := by
  have hC' := mem_twoSidedFrobenius.mp hC
  have hproper : S ≠ natPoints G := fun hEq ↦ hC'.2.1 (hEq ▸ hC'.1)
  rcases Set.ncard_eq_one.mp (twoSidedFrobenius_ncard_eq_one_of_isIrreducible hIrr hproper) with
    ⟨C₀, hC₀⟩
  have hCC₀ : C = C₀ := Set.mem_singleton_iff.mp (hC₀ ▸ hC)
  exact hCC₀ ▸ hC₀

/-- If `|PF_l(S)| = 1` and `|PF_r(S)| = 1`, then `|PF_t(S)| = 1`. -/
theorem twoSidedType_eq_one_of_leftType_rightType_eq_one
    (hS : IsUnipotentNumericalMonoid G S) (hl : leftType G S = 1) (hr : rightType G S = 1) :
    twoSidedType G S = 1 := by
  rw [leftType_def, Set.ncard_eq_one] at hl
  rw [rightType_def, Set.ncard_eq_one] at hr
  rcases hl with ⟨A, hAeq⟩
  rcases hr with ⟨B, hBeq⟩
  have hA_mem : A ∈ leftPseudoFrobenius G S (S : Set _) := hAeq ▸ Set.mem_singleton A
  have hproper : S ≠ natPoints G := fun hEq ↦
    (mem_leftPseudoFrobenius.mp hA_mem).2.1 (hEq ▸ (mem_leftPseudoFrobenius.mp hA_mem).1)
  rcases twoSidedFrobenius_nonempty hS hproper with ⟨C, hC⟩
  have hC_pf := twoSidedFrobenius_subset_twoSidedPseudoFrobenius hS.le_natPoints (S : Set _) hC
  have hCA : C = A := Set.mem_singleton_iff.mp
    (hAeq ▸ twoSidedPseudoFrobenius_subset_leftPseudoFrobenius G S (S : Set _) hC_pf)
  have hCB : C = B := Set.mem_singleton_iff.mp
    (hBeq ▸ twoSidedPseudoFrobenius_subset_rightPseudoFrobenius G S (S : Set _) hC_pf)
  rw [twoSidedType_def, twoSidedPseudoFrobenius_eq_inter, hAeq, hBeq, ← hCA, ← hCB,
    Set.inter_self, Set.ncard_singleton]

/-- In a symmetric unipotent numerical monoid, no gap `B` satisfies `B ^ 2 ∈ F_t(S)`. -/
theorem not_exists_sq_mem_twoSidedFrobenius_of_isSymmetric (hSym : IsSymmetric G S) :
    ¬ ∃ B ∈ gaps G S, B * B ∈ twoSidedFrobenius G (S : Set _) := by
  rintro ⟨B, hBgap, hBB⟩
  have hFeq := twoSidedFrobenius_eq_singleton_of_mem hSym.isIrreducible hBB
  rcases hSym.2 B hBgap with ⟨F, hF, hFmul⟩ | ⟨F, hF, hFmul⟩
  · have hFBB : F = B * B := Set.mem_singleton_iff.mp (hFeq ▸ hF)
    rcases Set.mem_mul.mp hFmul with ⟨B', hB', D, hDS, rfl⟩
    rw [Set.mem_singleton_iff] at hB'
    subst hB'
    exact (mem_gaps.mp hBgap).2 ((mul_left_cancel hFBB.symm) ▸ hDS)
  · have hFBB : F = B * B := Set.mem_singleton_iff.mp (hFeq ▸ hF)
    rcases Set.mem_mul.mp hFmul with ⟨D, hDS, B', hB', rfl⟩
    rw [Set.mem_singleton_iff] at hB'
    subst hB'
    exact (mem_gaps.mp hBgap).2 ((mul_right_cancel hFBB.symm) ▸ hDS)

/-- For any symmetric unipotent numerical monoid `S`, `PF_t(S) = F_t(S)`. -/
theorem twoSidedPseudoFrobenius_eq_twoSidedFrobenius_of_isSymmetric (hSym : IsSymmetric G S) :
    twoSidedPseudoFrobenius G S (S : Set _) = twoSidedFrobenius G (S : Set _) := by
  refine Set.Subset.antisymm ?_
    (twoSidedFrobenius_subset_twoSidedPseudoFrobenius hSym.isIrreducible.unm.le_natPoints
      (S : Set _))
  intro A hA
  rcases mem_twoSidedPseudoFrobenius.mp hA with ⟨hAN, hAnotS, hAS, hSA⟩
  have hAgap : A ∈ gaps G S := mem_gaps.mpr ⟨hAN, hAnotS⟩
  rcases hSym.2 A hAgap with ⟨C, hC, hCmul⟩ | ⟨C, hC, hCmul⟩
  · rcases Set.mem_mul.mp hCmul with ⟨A', hA', D, hDS, rfl⟩
    rw [Set.mem_singleton_iff] at hA'
    subst hA'
    by_cases hD1 : D = 1
    · simpa only [hD1, mul_one] using hC
    · exact absurd (hAS D (mem_starSet.mpr ⟨hDS, hD1⟩)) (mem_twoSidedFrobenius.mp hC).2.1
  · rcases Set.mem_mul.mp hCmul with ⟨D, hDS, A', hA', rfl⟩
    rw [Set.mem_singleton_iff] at hA'
    subst hA'
    by_cases hD1 : D = 1
    · simpa only [hD1, one_mul] using hC
    · exact absurd (hSA D (mem_starSet.mpr ⟨hDS, hD1⟩)) (mem_twoSidedFrobenius.mp hC).2.1

/-- Proposition `P:PF=F`: for a proper symmetric unipotent numerical monoid `S`,
`|PF_t(S)| = |F_t(S)| = 1`. -/
theorem prop_PF_eq_F (hSym : IsSymmetric G S) (hproper : S ≠ natPoints G) :
    (twoSidedPseudoFrobenius G S (S : Set _)).ncard = 1 ∧
      (twoSidedFrobenius G (S : Set _)).ncard = 1 := by
  have hF := (theorem_intro_T6 hSym.isIrreducible hproper).2
  refine ⟨?_, hF⟩
  rw [twoSidedPseudoFrobenius_eq_twoSidedFrobenius_of_isSymmetric hSym]
  exact hF

/-- Corollary: if `S` is strongly symmetric, then `F_r(S) = F_l(S) = F_t(S)`. -/
theorem frobenius_eq_of_isStronglySymmetric (hSSym : IsStronglySymmetric G S) :
    rightFrobenius G (S : Set _) = twoSidedFrobenius G (S : Set _) ∧
      leftFrobenius G (S : Set _) = twoSidedFrobenius G (S : Set _) := by
  by_cases hproper : S = natPoints G
  · have hR : rightFrobenius G (S : Set _) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦
      (mem_rightFrobenius.mp hA).2.1 (hproper ▸ (mem_rightFrobenius.mp hA).1)
    have hL : leftFrobenius G (S : Set _) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦
      (mem_leftFrobenius.mp hA).2.1 (hproper ▸ (mem_leftFrobenius.mp hA).1)
    have hT : twoSidedFrobenius G (S : Set _) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦
      (mem_twoSidedFrobenius.mp hA).2.1 (hproper ▸ (mem_twoSidedFrobenius.mp hA).1)
    rw [hR, hL, hT]
    exact ⟨rfl, rfl⟩
  · rcases Set.ncard_eq_one.mp (theorem_intro_T6 hSSym.isIrreducible hproper).2 with ⟨C, hCeq⟩
    have hC : C ∈ twoSidedFrobenius G (S : Set _) := hCeq ▸ Set.mem_singleton C
    have hSle := hSSym.isIrreducible.unm.le_natPoints
    refine ⟨Set.Subset.antisymm (fun A hA ↦ ?_) (twoSidedFrobenius_subset_rightFrobenius G _),
      Set.Subset.antisymm (fun A hA ↦ ?_) (twoSidedFrobenius_subset_leftFrobenius G _)⟩
    · rcases hSSym.2 A (rightFrobenius_subset_gaps G S hA) with ⟨C', hC'⟩
      have hC'eq : C' = C := Set.mem_singleton_iff.mp (hCeq ▸ hC'.1.1)
      subst hC'eq
      rcases Set.mem_mul.mp hC'.2 with ⟨B, hBS, A', hA', hEq⟩
      rw [Set.mem_singleton_iff] at hA'
      subst hA'
      by_cases hB1 : B = 1
      · rw [hB1, one_mul] at hEq; exact hEq ▸ hC
      · exfalso
        exact not_exists_mul_of_mem_rightFrobenius
          (twoSidedFrobenius_subset_rightFrobenius G _ hC) hA
          ⟨B, mem_starSet.mpr ⟨hSle hBS, hB1⟩, hEq.symm⟩
    · rcases hSSym.2 A (leftFrobenius_subset_gaps G S hA) with ⟨C', hC'⟩
      have hC'eq : C' = C := Set.mem_singleton_iff.mp (hCeq ▸ hC'.1.1)
      subst hC'eq
      rcases Set.mem_mul.mp hC'.1.2 with ⟨A', hA', B, hBS, hEq⟩
      rw [Set.mem_singleton_iff] at hA'
      subst hA'
      by_cases hB1 : B = 1
      · rw [hB1, mul_one] at hEq; exact hEq ▸ hC
      · exfalso
        exact not_exists_mul_of_mem_leftFrobenius
          (twoSidedFrobenius_subset_leftFrobenius G _ hC) hA
          ⟨B, mem_starSet.mpr ⟨hSle hBS, hB1⟩, hEq.symm⟩

end SymmetryTheorems

/-! ### Interval Notation and Theorem `intro:T8` -/

section IntervalCount

variable {n : ℕ}
variable {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
variable {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

/-- The interval `n(X, A, ≤) = {B ∈ X | 1 ≤ B ≤ A}` with respect to a relation `R`. -/
def intervalCount
    (R : upperUnitriangularGroup (Fin n) ℤ → upperUnitriangularGroup (Fin n) ℤ → Prop)
    (X : Set (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {B ∈ X | R 1 B ∧ R B A}

theorem intervalCount_def
    (R : upperUnitriangularGroup (Fin n) ℤ → upperUnitriangularGroup (Fin n) ℤ → Prop)
    (X : Set (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    intervalCount R X A = {B ∈ X | R 1 B ∧ R B A} := by rfl

@[simp]
theorem mem_intervalCount
    {R : upperUnitriangularGroup (Fin n) ℤ → upperUnitriangularGroup (Fin n) ℤ → Prop}
    {X : Set (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    B ∈ intervalCount R X A ↔ B ∈ X ∧ R 1 B ∧ R B A := Iff.rfl

/-- The gap interval `g(X, A, ≤) = {B ∈ G(ℕ) \ X | 1 ≤ B ≤ A}` with respect to a relation `R`. -/
def gapIntervalCount (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (R : upperUnitriangularGroup (Fin n) ℤ → upperUnitriangularGroup (Fin n) ℤ → Prop)
    (X : Set (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    Set (upperUnitriangularGroup (Fin n) ℤ) :=
  {B ∈ (natPoints G : Set _) \ X | R 1 B ∧ R B A}

theorem gapIntervalCount_def (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (R : upperUnitriangularGroup (Fin n) ℤ → upperUnitriangularGroup (Fin n) ℤ → Prop)
    (X : Set (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    gapIntervalCount G R X A = {B ∈ (natPoints G : Set _) \ X | R 1 B ∧ R B A} := by rfl

@[simp]
theorem mem_gapIntervalCount
    {R : upperUnitriangularGroup (Fin n) ℤ → upperUnitriangularGroup (Fin n) ℤ → Prop}
    {X : Set (upperUnitriangularGroup (Fin n) ℤ)}
    {A B : upperUnitriangularGroup (Fin n) ℤ} :
    B ∈ gapIntervalCount G R X A ↔ B ∈ (natPoints G : Set _) \ X ∧ R 1 B ∧ R B A := Iff.rfl

/-- `g(X, A, ≤) = n(G(ℕ) \ X, A, ≤)`. -/
theorem gapIntervalCount_eq_intervalCount_sdiff
    (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (R : upperUnitriangularGroup (Fin n) ℤ → upperUnitriangularGroup (Fin n) ℤ → Prop)
    (X : Set (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    gapIntervalCount G R X A = intervalCount R ((natPoints G : Set _) \ X) A := by rfl

private theorem mem_unipotentNatMonoid_of_one_entrywiseLE
    {B : upperUnitriangularGroup (Fin n) ℤ} (h1B : entrywiseLE 1 B) :
    B ∈ unipotentNatMonoid n := by
  rw [mem_unipotentNatMonoid_iff_lt]
  intro i j hij
  have hle := (entrywiseLE_def 1 B).mp h1B i j
  simp only [entry_one, hij.ne, ↓reduceIte] at hle
  exact hle

/-- Every entrywise interval `n(X, A, ≤_e)` is finite. -/
theorem finite_intervalCount_entrywiseLE (X : Set (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    (intervalCount entrywiseLE X A).Finite := by
  by_cases hne : (intervalCount entrywiseLE X A).Nonempty
  · rcases hne with ⟨B₀, _, h1B₀, hB₀A⟩
    have hB₀U := mem_unipotentNatMonoid_of_one_entrywiseLE h1B₀
    have hAU : A ∈ unipotentNatMonoid n := mem_unipotentNatMonoid.mpr fun i j ↦
      le_trans (mem_unipotentNatMonoid.mp hB₀U i j) ((entrywiseLE_def B₀ A).mp hB₀A i j)
    exact (finite_entrywiseLE hAU).subset fun B ⟨_, h1B, hBA⟩ ↦
      ⟨mem_unipotentNatMonoid_of_one_entrywiseLE h1B, hBA⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- Every two-sided `G(ℕ)`-order interval `n(X, A, ⪯)` is finite. -/
theorem finite_intervalCount_twoSidedOrder
    (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
    (X : Set (upperUnitriangularGroup (Fin n) ℤ))
    (A : upperUnitriangularGroup (Fin n) ℤ) :
    (intervalCount (twoSidedOrder (natPoints G)) X A).Finite := by
  refine (finite_intervalCount_entrywiseLE X A).subset fun B ⟨hBX, h1B, hBA⟩ ↦ ?_
  have hG_le : natPoints G ≤ unipotentNatMonoid n := fun _ h ↦ (mem_natPoints.mp h).2
  have h1_mem : (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ unipotentNatMonoid n := one_mem _
  have hBN : B ∈ natPoints G := by
    simpa only [inv_one, one_mul] using (twoSidedOrder_iff.mp h1B).1
  exact ⟨hBX, entrywiseLE_of_twoSidedOrder hG_le h1_mem h1B,
    entrywiseLE_of_twoSidedOrder hG_le (mem_natPoints.mp hBN).2 hBA⟩

/-- For a strongly symmetric unipotent numerical monoid `S` with `C ∈ F_t(S)`,
`g(S, C, ⪯) = Gaps(S)`. -/
theorem gapIntervalCount_eq_gaps_of_isStronglySymmetric
    (hSSym : IsStronglySymmetric G S) {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius G (S : Set _)) :
    gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C = gaps G S := by
  have hFeq := twoSidedFrobenius_eq_singleton_of_mem hSSym.isIrreducible hC
  have hSle := hSSym.isIrreducible.unm.le_natPoints
  refine Set.Subset.antisymm (fun X hX ↦ mem_gaps.mpr hX.1) fun X hX ↦ ?_
  have hXN := (mem_gaps.mp hX).1
  refine ⟨mem_gaps.mp hX, ?_, ?_⟩
  · rw [twoSidedOrder_iff]
    simpa only [inv_one, one_mul, mul_one] using ⟨hXN, hXN⟩
  · rcases hSSym.2 X hX with ⟨C', hC'⟩
    have hC'eq : C' = C := Set.mem_singleton_iff.mp (hFeq ▸ hC'.1.1)
    rcases Set.mem_mul.mp hC'.1.2 with ⟨X₁, hX₁, A₁, hA₁, hEq1⟩
    rw [Set.mem_singleton_iff] at hX₁
    rw [hX₁, hC'eq] at hEq1
    rcases Set.mem_mul.mp hC'.2 with ⟨A₂, hA₂, X₂, hX₂, hEq2⟩
    rw [Set.mem_singleton_iff] at hX₂
    rw [hX₂, hC'eq] at hEq2
    refine twoSidedOrder_iff.mpr ⟨?_, ?_⟩
    · have hinv : X⁻¹ * C = A₁ := by rw [← hEq1]; group
      exact hinv ▸ hSle hA₁
    · have hinv : C * X⁻¹ = A₂ := by rw [← hEq2]; group
      exact hinv ▸ hSle hA₂

/-- For a strongly symmetric unipotent numerical monoid `S` with `C ∈ F_t(S)`,
`|g(S, C, ⪯)| = g(S)`. -/
theorem gapIntervalCount_ncard_eq_genus_of_isStronglySymmetric
    (hSSym : IsStronglySymmetric G S) {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius G (S : Set _)) :
    (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard = genus G S := by
  rw [gapIntervalCount_eq_gaps_of_isStronglySymmetric hSSym hC, genus_def]

/-- Sharp Theorem `intro:T8`: for a strongly symmetric unipotent numerical monoid `S` in `G(ℕ)`
with `C ∈ F_t(S)`, `|n(S, C, ⪯)| = |g(S, C, ⪯)|` holds if and only if
`C * X * C⁻¹ ∈ G(ℕ)` for every gap `X ∈ G(ℕ) \ S`. -/
theorem theorem_intro_T8_iff_conj
    (hSSym : IsStronglySymmetric G S) {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius G (S : Set _)) :
    (intervalCount (twoSidedOrder (natPoints G)) (S : Set _) C).ncard =
        (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard ↔
      ∀ X ∈ gaps G S, C * X * C⁻¹ ∈ natPoints G := by
  have hFeq := twoSidedFrobenius_eq_singleton_of_mem hSSym.isIrreducible hC
  have hCnotS : C ∉ S := (mem_twoSidedFrobenius.mp hC).2.1
  have hSle := hSSym.isIrreducible.unm.le_natPoints
  let im : Set (upperUnitriangularGroup (Fin n) ℤ) :=
    {X ∈ gaps G S | C * X * C⁻¹ ∈ natPoints G}
  have hcard : (intervalCount (twoSidedOrder (natPoints G)) (S : Set _) C).ncard = im.ncard := by
    refine Set.ncard_congr (fun Y _ ↦ Y⁻¹ * C) ?_ ?_ ?_
    · intro Y hY
      rcases mem_intervalCount.mp hY with ⟨hYS, _, hYC⟩
      rcases twoSidedOrder_iff.mp hYC with ⟨hYC1, hYC2⟩
      have hnotS : Y⁻¹ * C ∉ S := fun hmem ↦ by
        have hEq : Y * (Y⁻¹ * C) = C := by group
        exact hCnotS (hEq ▸ S.mul_mem hYS hmem)
      have hconj : C * (Y⁻¹ * C) * C⁻¹ ∈ natPoints G := by
        have hEq : C * (Y⁻¹ * C) * C⁻¹ = C * Y⁻¹ := by group
        exact hEq ▸ hYC2
      exact ⟨mem_gaps.mpr ⟨hYC1, hnotS⟩, hconj⟩
    · intro Y₁ Y₂ _ _ hEq
      have hinv : Y₁⁻¹ = Y₂⁻¹ := mul_right_cancel hEq
      exact inv_injective hinv
    · intro X hX
      rcases hX with ⟨hXgap, hconj⟩
      have hXN := (mem_gaps.mp hXgap).1
      rcases hSSym.2 X hXgap with ⟨C', hC'⟩
      have hC'eq : C' = C := Set.mem_singleton_iff.mp (hFeq ▸ hC'.1.1)
      rcases Set.mem_mul.mp hC'.2 with ⟨A, hAS, X', hX', hEq⟩
      rw [Set.mem_singleton_iff] at hX'
      rw [hX', hC'eq] at hEq
      have hCXS : C * X⁻¹ ∈ S := by
        have hA : C * X⁻¹ = A := by rw [← hEq]; group
        exact hA ▸ hAS
      refine ⟨C * X⁻¹, mem_intervalCount.mpr ⟨hCXS, ?_, ?_⟩, by group⟩
      · rw [twoSidedOrder_iff]
        simpa only [inv_one, one_mul, mul_one] using ⟨hSle hCXS, hSle hCXS⟩
      · refine twoSidedOrder_iff.mpr ⟨?_, ?_⟩
        · have h1 : (C * X⁻¹)⁻¹ * C = X := by group
          rw [h1]
          exact hXN
        · have h2 : C * (C * X⁻¹)⁻¹ = C * X * C⁻¹ := by group
          rw [h2]
          exact hconj
  rw [gapIntervalCount_eq_gaps_of_isStronglySymmetric hSSym hC, hcard]
  have hfin : (gaps G S).Finite := gaps_eq_sdiff G S ▸ hSSym.isIrreducible.unm.finite_gaps
  have him_sub : im ⊆ gaps G S := fun _ h ↦ h.1
  constructor
  · intro heq X hX
    have hset : im = gaps G S := Set.eq_of_subset_of_ncard_le him_sub heq.ge hfin
    exact (hset ▸ hX).2
  · intro hall
    have hset : im = gaps G S := Set.Subset.antisymm him_sub fun X hX ↦ ⟨hX, hall X hX⟩
    rw [hset]

/-- Theorem `intro:T8` for commutative strongly symmetric unipotent numerical monoids. -/
theorem theorem_intro_T8_of_comm
    (hSSym : IsStronglySymmetric G S) {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius G (S : Set _))
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A) :
    (intervalCount (twoSidedOrder (natPoints G)) (S : Set _) C).ncard =
        (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard ∧
      (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard = genus G S := by
  refine ⟨(theorem_intro_T8_iff_conj hSSym hC).mpr fun X hX ↦ ?_,
    gapIntervalCount_ncard_eq_genus_of_isStronglySymmetric hSSym hC⟩
  have hGcomm := comm_natPoints_of_comm hSSym.isIrreducible.unm hcomm
  have hCN := (mem_twoSidedFrobenius.mp hC).1
  have hXN := (mem_gaps.mp hX).1
  rw [hGcomm C hCN X hXN, mul_inv_cancel_right]
  exact hXN

/-- Theorem `intro:T8` specialized to the commutative parabolic subgroup `P(n, ℤ)`. -/
theorem theorem_intro_T8_parabolic
    (hSSym : IsStronglySymmetric (parabolicSubgroup n) S)
    {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius (parabolicSubgroup n) (S : Set _)) :
    (intervalCount (twoSidedOrder (natPoints (parabolicSubgroup n))) (S : Set _) C).ncard =
        (gapIntervalCount (parabolicSubgroup n)
          (twoSidedOrder (natPoints (parabolicSubgroup n))) (S : Set _) C).ncard ∧
      (gapIntervalCount (parabolicSubgroup n)
        (twoSidedOrder (natPoints (parabolicSubgroup n))) (S : Set _) C).ncard =
          genus (parabolicSubgroup n) S :=
  theorem_intro_T8_of_comm hSSym hC fun _ hA _ hB ↦
    parabolicSubgroup_comm (mem_natPoints.mp (hSSym.isIrreducible.unm.le_natPoints hA)).1
      (mem_natPoints.mp (hSSym.isIrreducible.unm.le_natPoints hB)).1

/-! ### Theorem `intro:T8` in Dimension `n ≤ 3` -/

private theorem upperUnitriangular_comm_of_le_two (hn : n ≤ 2)
    (A B : upperUnitriangularGroup (Fin n) ℤ) : A * B = B * A := by
  apply ext_entry
  intro i j hij
  rw [entry_mul_upper A B hij, entry_mul_upper B A hij]
  have hIoo : Finset.Ioo i j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
    rw [Finset.mem_Ioo] at hk
    have : i.1 < k.1 := hk.1
    have : k.1 < j.1 := hk.2
    have : j.1 < n := j.2
    omega
  rw [hIoo, Finset.sum_empty, Finset.sum_empty]
  ring

private theorem entry_mul_zero_one (A B : upperUnitriangularGroup (Fin 3) ℤ) :
    entry (A * B) 0 1 = entry A 0 1 + entry B 0 1 := by
  rw [entry_mul_upper A B (by decide)]
  have hIoo : Finset.Ioo (0 : Fin 3) 1 = ∅ := by decide
  simp [hIoo]

private theorem entry_mul_one_two (A B : upperUnitriangularGroup (Fin 3) ℤ) :
    entry (A * B) 1 2 = entry A 1 2 + entry B 1 2 := by
  rw [entry_mul_upper A B (by decide)]
  have hIoo : Finset.Ioo (1 : Fin 3) 2 = ∅ := by decide
  simp [hIoo]

private theorem entry_mul_zero_two (A B : upperUnitriangularGroup (Fin 3) ℤ) :
    entry (A * B) 0 2 = entry A 0 2 + entry B 0 2 + entry A 0 1 * entry B 1 2 := by
  rw [entry_mul_upper A B (by decide)]
  have hIoo : Finset.Ioo (0 : Fin 3) 2 = {1} := by decide
  rw [hIoo, Finset.sum_singleton]

private theorem entry_inv_zero_one (A : upperUnitriangularGroup (Fin 3) ℤ) :
    entry A⁻¹ 0 1 = -entry A 0 1 := by
  have h0 : entry (A * A⁻¹) 0 1 = 0 := by simp
  rw [entry_mul_zero_one] at h0
  linarith

private theorem entry_inv_one_two (A : upperUnitriangularGroup (Fin 3) ℤ) :
    entry A⁻¹ 1 2 = -entry A 1 2 := by
  have h0 : entry (A * A⁻¹) 1 2 = 0 := by simp
  rw [entry_mul_one_two] at h0
  linarith

private theorem entry_inv_zero_two (A : upperUnitriangularGroup (Fin 3) ℤ) :
    entry A⁻¹ 0 2 = -entry A 0 2 + entry A 0 1 * entry A 1 2 := by
  have h0 : entry (A * A⁻¹) 0 2 = 0 := by simp
  rw [entry_mul_zero_two, entry_inv_one_two] at h0
  linarith

private theorem entry_conj_zero_one (A B : upperUnitriangularGroup (Fin 3) ℤ) :
    entry (A * B * A⁻¹) 0 1 = entry B 0 1 := by
  rw [entry_mul_zero_one, entry_mul_zero_one, entry_inv_zero_one]
  ring

private theorem entry_conj_one_two (A B : upperUnitriangularGroup (Fin 3) ℤ) :
    entry (A * B * A⁻¹) 1 2 = entry B 1 2 := by
  rw [entry_mul_one_two, entry_mul_one_two, entry_inv_one_two]
  ring

private theorem entry_conj_zero_two (A B : upperUnitriangularGroup (Fin 3) ℤ) :
    entry (A * B * A⁻¹) 0 2 =
      entry B 0 2 + entry A 0 1 * entry B 1 2 - entry A 1 2 * entry B 0 1 := by
  rw [entry_mul_zero_two, entry_mul_zero_two, entry_mul_zero_one, entry_inv_zero_two,
    entry_inv_one_two]
  ring

private theorem entry_inv_conj_zero_one (A B : upperUnitriangularGroup (Fin 3) ℤ) :
    entry (A⁻¹ * B * A) 0 1 = entry B 0 1 := by
  simpa only [inv_inv] using entry_conj_zero_one A⁻¹ B

private theorem entry_inv_conj_one_two (A B : upperUnitriangularGroup (Fin 3) ℤ) :
    entry (A⁻¹ * B * A) 1 2 = entry B 1 2 := by
  simpa only [inv_inv] using entry_conj_one_two A⁻¹ B

private theorem entry_inv_conj_zero_two (A B : upperUnitriangularGroup (Fin 3) ℤ) :
    entry (A⁻¹ * B * A) 0 2 =
      entry B 0 2 + entry A 1 2 * entry B 0 1 - entry A 0 1 * entry B 1 2 := by
  have h := entry_conj_zero_two A⁻¹ B
  simp only [inv_inv, entry_inv_zero_one, entry_inv_one_two] at h
  linarith

private def conjSeq (C X : upperUnitriangularGroup (Fin 3) ℤ) :
    ℕ → upperUnitriangularGroup (Fin 3) ℤ
  | 0 => X
  | k + 1 => C⁻¹ * conjSeq C X k * C

private theorem conjSeq_entry_01 (C X : upperUnitriangularGroup (Fin 3) ℤ) (k : ℕ) :
    entry (conjSeq C X k) 0 1 = entry X 0 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjSeq, entry_inv_conj_zero_one, ih]

private theorem conjSeq_entry_12 (C X : upperUnitriangularGroup (Fin 3) ℤ) (k : ℕ) :
    entry (conjSeq C X k) 1 2 = entry X 1 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [conjSeq, entry_inv_conj_one_two, ih]

private theorem conjSeq_entry_02 (C X : upperUnitriangularGroup (Fin 3) ℤ) (k : ℕ) :
    entry (conjSeq C X k) 0 2 =
      entry X 0 2 + (k : ℤ) * (entry C 1 2 * entry X 0 1 - entry C 0 1 * entry X 1 2) := by
  induction k with
  | zero => simp [conjSeq]
  | succ k ih =>
    rw [conjSeq, entry_inv_conj_zero_two, conjSeq_entry_01, conjSeq_entry_12, ih]
    push_cast
    ring

/-- For `n ≤ 3` and any subgroup `G ≤ U(n, ℤ)`, strong symmetry forces every gap `X` to satisfy
`C * X * C⁻¹ ∈ G(ℕ)`. -/
theorem conj_mem_natPoints_of_isStronglySymmetric_dim3 (hn : n ≤ 3)
    (hSSym : IsStronglySymmetric G S) {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius G (S : Set _)) :
    ∀ X ∈ gaps G S, C * X * C⁻¹ ∈ natPoints G := by
  intro X hX
  have hCN := (mem_twoSidedFrobenius.mp hC).1
  have hXN := (mem_gaps.mp hX).1
  by_cases hn2 : n ≤ 2
  · rw [upperUnitriangular_comm_of_le_two hn2 C X, mul_inv_cancel_right]
    exact hXN
  · have hn3 : n = 3 := by omega
    subst hn3
    refine mem_natPoints.mpr
      ⟨mul_mem (mul_mem (mem_natPoints.mp hCN).1 (mem_natPoints.mp hXN).1)
        (inv_mem (mem_natPoints.mp hCN).1), ?_⟩
    by_contra hnotU
    rw [mem_unipotentNatMonoid_iff_lt] at hnotU
    push Not at hnotU
    rcases hnotU with ⟨i, j, hij, hneg⟩
    have hX01 : 0 ≤ entry X 0 1 := mem_unipotentNatMonoid.mp (mem_natPoints.mp hXN).2 0 1
    have hX12 : 0 ≤ entry X 1 2 := mem_unipotentNatMonoid.mp (mem_natPoints.mp hXN).2 1 2
    have hX02 : 0 ≤ entry X 0 2 := mem_unipotentNatMonoid.mp (mem_natPoints.mp hXN).2 0 2
    have hneg02 : entry (C * X * C⁻¹) 0 2 < 0 := by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · change entry (C * X * C⁻¹) 0 1 < 0 at hneg
        rw [entry_conj_zero_one] at hneg
        linarith
      · exact hneg
      · change entry (C * X * C⁻¹) 1 2 < 0 at hneg
        rw [entry_conj_one_two] at hneg
        linarith
    rw [entry_conj_zero_two] at hneg02
    let d : ℤ := entry C 1 2 * entry X 0 1 - entry C 0 1 * entry X 1 2
    have hd_pos : 0 < d := by dsimp [d]; linarith
    have hFeq := twoSidedFrobenius_eq_singleton_of_mem hSSym.isIrreducible hC
    have hCnotS : C ∉ S := (mem_twoSidedFrobenius.mp hC).2.1
    have hseqG : ∀ k : ℕ, conjSeq C X k ∈ natPoints G := by
      intro k
      refine mem_natPoints.mpr ⟨?_, ?_⟩
      · induction k with
        | zero => exact (mem_natPoints.mp hXN).1
        | succ k ih =>
          exact mul_mem (mul_mem (inv_mem (mem_natPoints.mp hCN).1) ih)
            (mem_natPoints.mp hCN).1
      · rw [mem_unipotentNatMonoid_iff_lt]
        intro r s hrs
        have h01k : 0 ≤ entry (conjSeq C X k) 0 1 := by rw [conjSeq_entry_01]; exact hX01
        have h12k : 0 ≤ entry (conjSeq C X k) 1 2 := by rw [conjSeq_entry_12]; exact hX12
        have h02k : 0 ≤ entry (conjSeq C X k) 0 2 := by
          rw [conjSeq_entry_02]
          have hk : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
          have hkd : 0 ≤ (k : ℤ) * d := mul_nonneg hk hd_pos.le
          linarith
        fin_cases r <;> fin_cases s <;>
          first | exact absurd hrs (by decide) | exact h01k | exact h12k | exact h02k
    have hseqGap : ∀ k : ℕ, conjSeq C X k ∈ gaps G S := by
      intro k
      induction k with
      | zero => exact hX
      | succ k ih =>
        refine mem_gaps.mpr ⟨hseqG (k + 1), fun hmem ↦ ?_⟩
        rcases hSSym.2 (conjSeq C X k) ih with ⟨C', hC'⟩
        have hC'eq : C' = C := Set.mem_singleton_iff.mp (hFeq ▸ hC'.1.1)
        rcases Set.mem_mul.mp hC'.1.2 with ⟨Y', hY', A, hAS, hEq⟩
        rw [Set.mem_singleton_iff] at hY'
        rw [hY', hC'eq] at hEq
        have hinvS : (conjSeq C X k)⁻¹ * C ∈ S :=
          (inv_mul_eq_of_eq_mul hEq.symm) ▸ hAS
        have hprod : ((conjSeq C X k)⁻¹ * C) * conjSeq C X (k + 1) = C := by
          rw [conjSeq]; group
        exact hCnotS (hprod ▸ S.mul_mem hinvS hmem)
    have hinj : Function.Injective (conjSeq C X) := by
      intro k₁ k₂ hEq
      have hent := congrArg (fun M ↦ entry M 0 2) hEq
      rw [conjSeq_entry_02, conjSeq_entry_02] at hent
      have hmul : (k₁ : ℤ) * d = (k₂ : ℤ) * d := by linarith
      exact Int.ofNat.inj (mul_right_cancel₀ hd_pos.ne' hmul)
    have hfin_gaps : (gaps G S).Finite := gaps_eq_sdiff G S ▸ hSSym.isIrreducible.unm.finite_gaps
    exact Set.infinite_range_of_injective hinj
      (hfin_gaps.subset (Set.range_subset_iff.mpr hseqGap))

/-- Theorem `intro:T8` holds unconditionally in dimension `n ≤ 3` for any subgroup
`G ≤ U(n, ℤ)`. -/
theorem theorem_intro_T8_dim3 (hn : n ≤ 3) (hSSym : IsStronglySymmetric G S)
    {C : upperUnitriangularGroup (Fin n) ℤ} (hC : C ∈ twoSidedFrobenius G (S : Set _)) :
    (intervalCount (twoSidedOrder (natPoints G)) (S : Set _) C).ncard =
        (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard ∧
      (gapIntervalCount G (twoSidedOrder (natPoints G)) (S : Set _) C).ncard = genus G S :=
  ⟨(theorem_intro_T8_iff_conj hSSym hC).mpr
      (conj_mem_natPoints_of_isStronglySymmetric_dim3 hn hSSym hC),
    gapIntervalCount_ncard_eq_genus_of_isStronglySymmetric hSSym hC⟩

end IntervalCount

/-! ### Entrywise Intervals and Parabolic Lattice-Point Formula -/

section EntrywiseIntervals

variable {n : ℕ}
variable {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
variable {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}

/-- Proposition (Part 1): for a strongly symmetric unipotent numerical monoid `S` with
`C ∈ F_t(S)`, `|n(G(ℕ), C, ≤_e)| = g(S) + |n(S, C, ≤_e)|`. -/
theorem intervalCount_natPoints_entrywiseLE_ncard_eq
    (hSSym : IsStronglySymmetric G S) {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius G (S : Set _)) :
    (intervalCount entrywiseLE (natPoints G : Set _) C).ncard =
      genus G S + (intervalCount entrywiseLE (S : Set _) C).ncard := by
  have hSle := hSSym.isIrreducible.unm.le_natPoints
  have hpart : intervalCount entrywiseLE (natPoints G : Set _) C =
      intervalCount entrywiseLE (gaps G S) C ∪ intervalCount entrywiseLE (S : Set _) C := by
    ext B
    simp only [mem_intervalCount, Set.mem_union, SetLike.mem_coe, mem_gaps]
    constructor
    · rintro ⟨hBN, h1B, hBC⟩
      by_cases hBS : B ∈ S
      · exact Or.inr ⟨hBS, h1B, hBC⟩
      · exact Or.inl ⟨⟨hBN, hBS⟩, h1B, hBC⟩
    · rintro (⟨⟨hBN, _⟩, h1B, hBC⟩ | ⟨hBS, h1B, hBC⟩)
      · exact ⟨hBN, h1B, hBC⟩
      · exact ⟨hSle hBS, h1B, hBC⟩
  have hdisj : Disjoint (intervalCount entrywiseLE (gaps G S) C)
      (intervalCount entrywiseLE (S : Set _) C) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (mem_gaps.mp h1.1).2 h2.1
  have hgaps_eq : intervalCount entrywiseLE (gaps G S) C = gaps G S := by
    refine Set.Subset.antisymm (fun _ h ↦ h.1) fun X hX ↦ ?_
    have hXN := (mem_gaps.mp hX).1
    have h1X : entrywiseLE 1 X := (entrywiseLE_def 1 X).mpr fun i j ↦ by
      simp only [entry_one]
      split_ifs with hij
      · subst hij; simp
      · exact (mem_unipotentNatMonoid.mp (mem_natPoints.mp hXN).2) i j
    have hXC : twoSidedOrder (natPoints G) X C :=
      (gapIntervalCount_eq_gaps_of_isStronglySymmetric hSSym hC ▸ hX).2.2
    have hG_le : natPoints G ≤ unipotentNatMonoid n := fun _ h ↦ (mem_natPoints.mp h).2
    exact ⟨hX, h1X, entrywiseLE_of_twoSidedOrder hG_le (mem_natPoints.mp hXN).2 hXC⟩
  rw [hpart, Set.ncard_union_eq hdisj (finite_intervalCount_entrywiseLE _ _)
    (finite_intervalCount_entrywiseLE _ _), hgaps_eq, genus_def]

/-- In the commutative parabolic monoid `P(n, ℕ)`, the entrywise order `≤_e` coincides with the
two-sided `P(n, ℕ)`-order `⪯`. -/
theorem parabolic_entrywiseLE_iff_twoSidedOrder
    {A B : upperUnitriangularGroup (Fin n) ℤ}
    (hA : A ∈ natPoints (parabolicSubgroup n)) (hB : B ∈ natPoints (parabolicSubgroup n)) :
    entrywiseLE A B ↔ twoSidedOrder (natPoints (parabolicSubgroup n)) A B := by
  have hP_le : natPoints (parabolicSubgroup n) ≤ unipotentNatMonoid n :=
    fun _ h ↦ (mem_natPoints.mp h).2
  refine ⟨fun hAB ↦ ?_, fun hord ↦
    entrywiseLE_of_twoSidedOrder hP_le (mem_natPoints.mp hA).2 hord⟩
  have hAP := (mem_natPoints.mp hA).1
  have hBP := (mem_natPoints.mp hB).1
  have hcomm : A⁻¹ * B = B * A⁻¹ := parabolicSubgroup_comm (inv_mem hAP) hBP
  have hmem : A⁻¹ * B ∈ natPoints (parabolicSubgroup n) := by
    refine mem_natPoints.mpr ⟨mul_mem (inv_mem hAP) hBP, ?_⟩
    rw [mem_unipotentNatMonoid_iff_lt]
    intro i j hij
    rw [parabolic_mul_entry A⁻¹ hBP hij, parabolic_inv_entry hAP hij]
    have hle := (entrywiseLE_def A B).mp hAB i j
    linarith
  exact twoSidedOrder_iff.mpr ⟨hmem, hcomm ▸ hmem⟩

private noncomputable def parabolicCubeEquiv {n : ℕ}
    {C : upperUnitriangularGroup (Fin n) ℤ} (hC : C ∈ natPoints (parabolicSubgroup n)) :
    {B : upperUnitriangularGroup (Fin n) ℤ //
        B ∈ intervalCount entrywiseLE (natPoints (parabolicSubgroup n) : Set _) C} ≃
      ∀ j : {j : Fin n // 0 < j.1},
        Fin ((entry C ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat + 1) where
  toFun B j :=
    ⟨(entry B.1 ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat, by
      have hBN := B.2.1
      have hBC := (entrywiseLE_def B.1 C).mp B.2.2.2 ⟨0, lt_trans j.2 j.1.2⟩ j.1
      have hBnn := mem_unipotentNatMonoid.mp (mem_natPoints.mp hBN).2
        ⟨0, lt_trans j.2 j.1.2⟩ j.1
      have hCnn := mem_unipotentNatMonoid.mp (mem_natPoints.mp hC).2
        ⟨0, lt_trans j.2 j.1.2⟩ j.1
      omega⟩
  invFun f :=
    let M : Matrix (Fin n) (Fin n) ℤ :=
      Matrix.of fun r s ↦
        if r = s then 1 else if hrs : r.1 = 0 ∧ 0 < s.1 then (f ⟨s, hrs.2⟩).1 else 0
    have hM : M.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨fun r s hsr ↦ ?_, fun r ↦ by simp [M]⟩
      simp only [M, Matrix.of_apply]
      split_ifs with h1 h2
      · exact absurd h1 hsr.ne'
      · have hs_lt : s.1 < r.1 := hsr
        omega
      · rfl
    let B := ofMatrix M hM
    ⟨B, by
      have hBP : B ∈ parabolicSubgroup n := mem_parabolicSubgroup.mpr fun r s hr hrs ↦ by
        simp only [B, M, entry_ofMatrix, Matrix.of_apply]
        have hr0 : r.1 ≠ 0 := Nat.ne_of_gt hr
        simp [hrs.ne, hr0]
      have hBU : B ∈ unipotentNatMonoid n := mem_unipotentNatMonoid.mpr fun r s ↦ by
        simp only [B, M, entry_ofMatrix, Matrix.of_apply]
        split_ifs <;> omega
      refine ⟨mem_natPoints.mpr ⟨hBP, hBU⟩,
        (entrywiseLE_def 1 B).mpr fun r s ↦ ?_,
        (entrywiseLE_def B C).mpr fun r s ↦ ?_⟩
      · simp only [entry_one]
        split_ifs with hrs
        · subst hrs; simp
        · exact mem_unipotentNatMonoid.mp hBU r s
      · rcases lt_trichotomy r s with hrs | rfl | hsr
        · by_cases hr0 : r.1 = 0
          · have hs0 : 0 < s.1 := lt_of_le_of_lt (Nat.zero_le _) hrs
            have hbound := (f ⟨s, hs0⟩).isLt
            dsimp only at hbound
            have hCnn := mem_unipotentNatMonoid.mp (mem_natPoints.mp hC).2
              ⟨0, lt_trans hs0 s.2⟩ s
            have hreq : r = ⟨0, lt_trans hs0 s.2⟩ := Fin.ext hr0
            have hCeq : entry C r s = entry C ⟨0, lt_trans hs0 s.2⟩ s :=
              congrArg (fun x ↦ entry C x s) hreq
            simp only [B, M, entry_ofMatrix, Matrix.of_apply, hrs.ne, ↓reduceIte,
              hr0, hs0, and_self, ↓reduceDIte]
            rw [hCeq]
            omega
          · simp only [B, M, entry_ofMatrix, Matrix.of_apply, hrs.ne, ↓reduceIte,
              hr0, false_and, ↓reduceDIte]
            exact mem_unipotentNatMonoid.mp (mem_natPoints.mp hC).2 r s
        · simp
        · rw [entry_of_gt B hsr, entry_of_gt C hsr]⟩
  left_inv B := by
    ext1
    apply ext_entry
    intro r s hrs
    have hBN := B.2.1
    have hBP := (mem_natPoints.mp hBN).1
    have hBU := (mem_natPoints.mp hBN).2
    simp only [entry_ofMatrix, Matrix.of_apply, hrs.ne, ↓reduceIte]
    split_ifs with h0
    · have hr_eq : r = ⟨0, lt_trans h0.2 s.2⟩ := Fin.ext h0.1
      have hBnn := mem_unipotentNatMonoid.mp hBU ⟨0, lt_trans h0.2 s.2⟩ s
      have hent : entry B.1 r s = entry B.1 ⟨0, lt_trans h0.2 s.2⟩ s :=
        congrArg (fun x ↦ entry B.1 x s) hr_eq
      rw [hent]
      omega
    · have hrpos : 0 < r.1 := by
        have hrs_lt : r.1 < s.1 := hrs
        by_contra hnot
        exact h0 ⟨by omega, by omega⟩
      exact (mem_parabolicSubgroup.mp hBP r s hrpos hrs).symm
  right_inv f := by
    ext j
    simp only [entry_ofMatrix, Matrix.of_apply]
    have hne : (⟨0, lt_trans j.2 j.1.2⟩ : Fin n) ≠ j.1 := fun h ↦
      Nat.ne_of_gt j.2 (congrArg Fin.val h).symm
    simp [hne, j.2]

/-- Repaired Proposition (Part 2): for a strongly symmetric unipotent numerical monoid `S` in
`P(n, ℕ)` with `C ∈ F_t(S)`, `|n(P(n, ℕ), C, ≤_e)| = 2 g(S)` and equals the integer
lattice-point count `∏_{j > 0} ((entry C 0 j).toNat + 1)`. -/
theorem intervalCount_parabolic_entrywiseLE_ncard_eq
    (hSSym : IsStronglySymmetric (parabolicSubgroup n) S)
    {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius (parabolicSubgroup n) (S : Set _)) :
    (intervalCount entrywiseLE (natPoints (parabolicSubgroup n) : Set _) C).ncard =
        2 * genus (parabolicSubgroup n) S ∧
      (intervalCount entrywiseLE (natPoints (parabolicSubgroup n) : Set _) C).ncard =
        ∏ j : {j : Fin n // 0 < j.1},
          ((entry C ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat + 1) := by
  have hCN := (mem_twoSidedFrobenius.mp hC).1
  have h1N : (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ natPoints (parabolicSubgroup n) :=
    one_mem _
  have hSle := hSSym.isIrreducible.unm.le_natPoints
  have hS_int : intervalCount entrywiseLE (S : Set _) C =
      intervalCount (twoSidedOrder (natPoints (parabolicSubgroup n))) (S : Set _) C := by
    ext B
    simp only [mem_intervalCount, SetLike.mem_coe]
    refine and_congr_right fun hBS ↦ ?_
    have hBN := hSle hBS
    rw [parabolic_entrywiseLE_iff_twoSidedOrder h1N hBN,
      parabolic_entrywiseLE_iff_twoSidedOrder hBN hCN]
  refine ⟨?_, ?_⟩
  · rw [intervalCount_natPoints_entrywiseLE_ncard_eq hSSym hC, hS_int,
      (theorem_intro_T8_parabolic hSSym hC).1, (theorem_intro_T8_parabolic hSSym hC).2]
    ring
  · rw [← Nat.card_coe_set_eq, Nat.card_congr (parabolicCubeEquiv hCN), Nat.card_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact Nat.card_fin _

end EntrywiseIntervals

end Papers.arxiv_2407_06319

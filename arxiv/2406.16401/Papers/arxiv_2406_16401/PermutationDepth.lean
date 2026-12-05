module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sen-Peng Eu, Tung-Shan Fu, Yuan-Hsun Lo,
   "Bijective Enumeration and Sign-Imbalance for Permutation Depth and Excedances",
   arXiv:2406.16401, https://arxiv.org/abs/2406.16401v1, DOI:
   https://doi.org/10.4204/EPTCS.403.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import TauCeti.Data.Finset.Inversions

import PaperLib.Combinatorics.Derangements.DerangementPolynomial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Permutation Inversion Number, Depth, Crossing Count, and Biane Decomposition

Foundational permutation statistics on `Equiv.Perm (Fin n)` for the paper *Bijective Enumeration
and Sign-Imbalance for Permutation Depth and Excedances* by Sen-Peng Eu, Tung-Shan Fu, and
Yuan-Hsun Lo (`arXiv:2406.16401v1`):

1. **Inversion number**: `inversionCount`, defined via `Finset.inversions`, together with
   its filter characterization, boundary evaluations, inversion symmetry (`inversionCount_inv`), and
   sign bridge (`neg_one_pow_inversionCount_eq_sign`) via
   `TauCeti.sign_eq_neg_one_pow_card_inversion`.
2. **Permutation depth and total displacement**: reflection-factorization depth
   `factorizationDepth`, excedance-displacement depth `depth`, total
   displacement (Spearman's footrule) `totalDisplacement`, the identity
   `2 * depth σ = totalDisplacement σ`, inversion invariance (`depth_inv`), subadditivity under
   composition (`totalDisplacement_mul_le`, `depth_mul_le`), transposition formulas
   (`totalDisplacement_swap`, `depth_swap`), and the Petersen–Tenner theorem
   (`factorizationDepth_eq_depth`).
3. **Crossing counts and Biane's step-wise inversion decomposition**: `crossingCount`,
   boundary evaluations at `0` and `Fin.last m`, the four-way step transition
   (`crossingCount_succ`), the height/area bridge (`sum_crossingCount_eq_depth`), left and right
   step inversion counts (`leftInv`, `rightInv`) with sharp crossing bounds, and the exact
   step-wise decomposition of `inversionCount` (`bianeInversion`,
   `inversionCount_eq_sum_bianeInversion`, `inversionCount_eq_sum_steps`).

## Main declarations

* `inversionCount`, `inversionCount_def`,
  `inversionCount_eq_card_filter`, `inversionCount_zero`,
  `inversionCount_one`, `inversionCount_fin_one`,
  `sign_eq_neg_one_pow_inversionCount`,
  `neg_one_pow_inversionCount_eq_sign`, `inversionCount_inv`,
  `inversionCount_eq_zero_iff`.
* `factorizationDepth`, `factorizationDepth_def`,
  `depth`, `depth_def`, `depth_eq_sum_ite`,
  `totalDisplacement`, `totalDisplacement_def`,
  `depth_eq_sum_deficiency`, `two_mul_depth_eq_totalDisplacement`,
  `totalDisplacement_inv`, `depth_inv`, `depth_zero`,
  `depth_one`, `depth_fin_one`, `totalDisplacement_zero`,
  `totalDisplacement_one`, `excedanceCount_le_depth`,
  `depth_eq_zero_iff`, `totalDisplacement_eq_zero_iff`,
  `totalDisplacement_mul_le`, `depth_mul_le`,
  `totalDisplacement_swap`, `depth_swap`,
  `exists_factorization_depth_eq`, `factorizationDepth_eq_depth`,
  `factorizationDepth_zero`, `factorizationDepth_one`,
  `factorizationDepth_eq_zero_iff`.
* `crossingCount`, `crossingCount_def`,
  `crossingCount_zero_idx`, `crossingCount_zero`,
  `crossingCount_eq_right`, `crossingCount_succ_add`,
  `one_le_crossingCount_of_inv_lt`, `one_le_crossingCount_of_lt`,
  `one_le_crossingCount_of_down`, `crossingCount_succ`,
  `crossingCount_succ_of_up`, `crossingCount_succ_of_down`,
  `crossingCount_succ_of_horiz`, `crossingCount_last_eq_zero`,
  `inv_last_lt_last_iff`, `crossingCount_last_eq_one`,
  `crossingCount_last`, `sum_crossingCount_eq_depth`,
  `leftInv`, `leftInv_def`,
  `rightInv`, `rightInv_def`, `leftInv_le_crossingCount`,
  `leftInv_lt_crossingCount`, `rightInv_lt_crossingCount`,
  `bianeInversion`, `bianeInversion_def`,
  `bianeInversion_of_up`, `bianeInversion_of_horiz_excedance`,
  `bianeInversion_of_down`, `bianeInversion_of_horiz_deficiency`,
  `bianeInversion_of_fixed`, `inversionCount_eq_sum_bianeInversion`,
  `inversionCount_eq_sum_steps`.

## Source correspondence

- `Bijective-Enumeration-formatted-abstract.tex` (Section 1):
  - Lines 108–109: inversion number (`inversionCount`).
  - Equation (1.1), lines 109–112: reflection-factorization depth (`factorizationDepth`).
  - Equation (1.2), lines 113–116: excedance-displacement depth (`depth`) and
    Petersen–Tenner theorem (`factorizationDepth_eq_depth`).
  - Line 117: total displacement / Spearman's footrule (`totalDisplacement`,
    `two_mul_depth_eq_totalDisplacement`).
  - Equations (1.5)–(1.6), lines 155–182: crossing counts, area-depth bridge, and step-wise
    inversion decomposition (`crossingCount`, `sum_crossingCount_eq_depth`,
    `inversionCount_eq_sum_bianeInversion`, `inversionCount_eq_sum_steps`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_16401

open Equiv (Perm)
open Equiv.Perm (excedanceSet excedanceSet_zero excedanceSet_one mem_excedanceSet_iff
  excedanceCount excedanceCount_def fixedPointFinset mem_fixedPointFinset_iff
  deficiencySet mem_deficiencySet_iff disjoint_excedanceSet_deficiencySet
  disjoint_fixedPointFinset_deficiencySet disjoint_excedanceSet_fixedPointFinset
  excedanceSet_union_fixedPointFinset_union_deficiencySet)

/-! ### Inversion number -/

section InversionNumber

/-- The inversion number $\mathrm{inv}(\sigma)$ of a permutation $\sigma \in \mathfrak{S}_n$,
counting pairs $(i, j)$ with $i < j$ and $\sigma(j) < \sigma(i)$. -/
def inversionCount {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  (Finset.univ.inversions σ).card

/-- Definitional characterization of `inversionCount` via `Finset.inversions`. -/
theorem inversionCount_def {n : ℕ} (σ : Perm (Fin n)) :
    inversionCount σ = (Finset.univ.inversions σ).card :=
  rfl

/-- Filter-cardinality characterization of `inversionCount`. -/
theorem inversionCount_eq_card_filter {n : ℕ} (σ : Perm (Fin n)) :
    inversionCount σ =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [inversionCount_def, Finset.inversions_univ]

/-- Every permutation on `Fin 0` has inversion number `0`. -/
@[simp, grind =]
theorem inversionCount_zero (σ : Perm (Fin 0)) : inversionCount σ = 0 := by
  rw [inversionCount_def, Finset.univ_eq_empty, Finset.inversions_empty, Finset.card_empty]

variable (n) in
/-- The identity permutation on `Fin n` has inversion number `0`. -/
@[simp, grind =]
theorem inversionCount_one : inversionCount (1 : Perm (Fin n)) = 0 := by
  rw [inversionCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  exact lt_asymm hp.1 hp.2

/-- Every permutation on `Fin 1` has inversion number `0`. -/
@[simp, grind =]
theorem inversionCount_fin_one (σ : Perm (Fin 1)) : inversionCount σ = 0 := by
  rw [Subsingleton.elim σ 1, inversionCount_one]

/-- The permutation sign `Perm.sign σ` in `ℤˣ` equals `(-1 : ℤˣ) ^ inversionCount σ`. -/
theorem sign_eq_neg_one_pow_inversionCount {n : ℕ} (σ : Perm (Fin n)) :
    Perm.sign σ = (-1 : ℤˣ) ^ inversionCount σ := by
  rw [inversionCount_def]
  exact TauCeti.sign_eq_neg_one_pow_card_inversion σ

/-- In any ring `R`, `(-1 : R) ^ inversionCount σ` equals the integer cast of `Perm.sign σ`. -/
theorem neg_one_pow_inversionCount_eq_sign {n : ℕ} {R : Type*} [Ring R] (σ : Perm (Fin n)) :
    (-1 : R) ^ inversionCount σ = ((Perm.sign σ : ℤ) : R) := by
  have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) (sign_eq_neg_one_pow_inversionCount σ)
  simpa using h.symm

/-- Group inversion preserves the inversion number: inversionCount `σ⁻¹ = inversionCount σ`. -/
@[simp]
theorem inversionCount_inv {n : ℕ} (σ : Perm (Fin n)) :
    inversionCount σ⁻¹ = inversionCount σ := by
  rw [inversionCount_eq_card_filter, inversionCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (σ⁻¹ p.2, σ⁻¹ p.1)) ?_ ?_ ?_
  · intro ⟨j, k⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, hp.2.2, ?_⟩
    simpa [Equiv.apply_symm_apply] using hp.2.1
  · intro ⟨j₁, k₁⟩ _ ⟨j₂, k₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ⁻¹.injective h.2) (σ⁻¹.injective h.1)
  · intro ⟨a, b⟩ hab
    rw [Finset.mem_filter] at hab
    refine ⟨(σ b, σ a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.2.2, ?_⟩, ?_⟩
    · simpa [Equiv.symm_apply_apply] using hab.2.1
    · simp

end InversionNumber

/-! ### Permutation depth, total displacement, and the Petersen–Tenner theorem -/

section DepthAndDisplacement

/-- The reflection-factorization depth of `σ : Perm (Fin n)`, defined as the minimum of
$\sum_{r=1}^k (j_r - i_r)$ over factorizations of `σ` into transpositions `(i_r, j_r)` with
`i_r < j_r`. -/
noncomputable def factorizationDepth {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  sInf { c : ℕ | ∃ L : List (Fin n × Fin n),
    (∀ p ∈ L, p.1 < p.2) ∧
    (L.map fun p ↦ Equiv.swap p.1 p.2).prod = σ ∧
    (L.map fun p ↦ p.2.val - p.1.val).sum = c }

/-- Definitional characterization of `factorizationDepth`. -/
theorem factorizationDepth_def {n : ℕ} (σ : Perm (Fin n)) :
    factorizationDepth σ =
      sInf { c : ℕ | ∃ L : List (Fin n × Fin n),
        (∀ p ∈ L, p.1 < p.2) ∧
        (L.map fun p ↦ Equiv.swap p.1 p.2).prod = σ ∧
        (L.map fun p ↦ p.2.val - p.1.val).sum = c } :=
  rfl

/-- The excedance-displacement depth of `σ : Perm (Fin n)`, defined as
$\sum_{i < \sigma(i)} (\sigma(i) - i)$. -/
def depth {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  ∑ i ∈ σ.excedanceSet, ((σ i : ℕ) - (i : ℕ))

/-- Definitional characterization of `depth`. -/
theorem depth_def {n : ℕ} (σ : Perm (Fin n)) :
    depth σ = ∑ i ∈ σ.excedanceSet, ((σ i : ℕ) - (i : ℕ)) :=
  rfl

/-- Indicator-sum formula for `depth` over `Fin n`. -/
theorem depth_eq_sum_ite {n : ℕ} (σ : Perm (Fin n)) :
    depth σ = ∑ i : Fin n, if i < σ i then (σ i : ℕ) - (i : ℕ) else 0 := by
  rw [depth_def, ← Finset.sum_filter]
  refine Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl

/-- The total displacement (Spearman's footrule) of `σ : Perm (Fin n)`, defined as
$\sum_{i \in \mathrm{Fin}\ n} |\sigma(i) - i|$. -/
def totalDisplacement {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  ∑ i : Fin n, Int.natAbs ((σ i : ℤ) - (i : ℤ))

/-- Definitional characterization of `totalDisplacement`. -/
theorem totalDisplacement_def {n : ℕ} (σ : Perm (Fin n)) :
    totalDisplacement σ = ∑ i : Fin n, Int.natAbs ((σ i : ℤ) - (i : ℤ)) :=
  rfl

private lemma sum_univ_trichotomy {n : ℕ} {M : Type*} [AddCommMonoid M]
    (σ : Perm (Fin n)) (f : Fin n → M) :
    ∑ i : Fin n, f i =
      (∑ i ∈ σ.excedanceSet, f i) +
      (∑ i ∈ σ.fixedPointFinset, f i) +
      (∑ i ∈ σ.deficiencySet, f i) := by
  have hdisj : _root_.Disjoint (σ.excedanceSet ∪ σ.fixedPointFinset) σ.deficiencySet :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_excedanceSet_deficiencySet σ, disjoint_fixedPointFinset_deficiencySet σ⟩
  rw [← excedanceSet_union_fixedPointFinset_union_deficiencySet σ,
    Finset.sum_union hdisj,
    Finset.sum_union (disjoint_excedanceSet_fixedPointFinset σ)]

/-- The excedance-displacement depth equals the total backward displacement over deficiencies:
$\sum_{i < \sigma(i)} (\sigma(i) - i) = \sum_{\sigma(i) < i} (i - \sigma(i))$. -/
theorem depth_eq_sum_deficiency {n : ℕ} (σ : Perm (Fin n)) :
    depth σ = ∑ i ∈ σ.deficiencySet, ((i : ℕ) - (σ i : ℕ)) := by
  have hzero : ∑ i : Fin n, ((σ i : ℤ) - (i : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i : Fin n ↦ (i : ℤ)), sub_self]
  rw [sum_univ_trichotomy σ (fun i : Fin n ↦ ((σ i : ℤ) - (i : ℤ)))] at hzero
  have hexc :
      (∑ i ∈ σ.excedanceSet, ((σ i : ℤ) - (i : ℤ))) = (depth σ : ℤ) := by
    rw [depth_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : (i : ℕ) < (σ i : ℕ) := Fin.lt_def.mp ((mem_excedanceSet_iff σ i).mp hi)
    exact (Int.ofNat_sub hlt.le).symm
  have hfix : (∑ i ∈ σ.fixedPointFinset, ((σ i : ℤ) - (i : ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [mem_fixedPointFinset_iff.mp hi, sub_self]
  have hdef :
      (∑ i ∈ σ.deficiencySet, ((σ i : ℤ) - (i : ℤ))) =
        -((∑ i ∈ σ.deficiencySet, ((i : ℕ) - (σ i : ℕ)) : ℕ) : ℤ) := by
    rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : (σ i : ℕ) < (i : ℕ) := Fin.lt_def.mp ((mem_deficiencySet_iff σ i).mp hi)
    omega
  rw [hexc, hfix, hdef] at hzero
  omega

/-- The total displacement of `σ : Perm (Fin n)` is twice its depth:
`2 * depth σ = totalDisplacement σ`. -/
theorem two_mul_depth_eq_totalDisplacement {n : ℕ} (σ : Perm (Fin n)) :
    2 * depth σ = totalDisplacement σ := by
  rw [totalDisplacement_def, sum_univ_trichotomy σ]
  have hexc :
      ∑ i ∈ σ.excedanceSet, Int.natAbs ((σ i : ℤ) - (i : ℤ)) = depth σ := by
    rw [depth_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : (i : ℕ) < (σ i : ℕ) := Fin.lt_def.mp ((mem_excedanceSet_iff σ i).mp hi)
    omega
  have hfix :
      ∑ i ∈ σ.fixedPointFinset, Int.natAbs ((σ i : ℤ) - (i : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [mem_fixedPointFinset_iff.mp hi, sub_self, Int.natAbs_zero]
  have hdef :
      ∑ i ∈ σ.deficiencySet, Int.natAbs ((σ i : ℤ) - (i : ℤ)) = depth σ := by
    rw [depth_eq_sum_deficiency]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : (σ i : ℕ) < (i : ℕ) := Fin.lt_def.mp ((mem_deficiencySet_iff σ i).mp hi)
    omega
  rw [hexc, hfix, hdef]
  omega

/-- Group inversion preserves total displacement. -/
@[simp]
theorem totalDisplacement_inv {n : ℕ} (σ : Perm (Fin n)) :
    totalDisplacement σ⁻¹ = totalDisplacement σ := by
  rw [totalDisplacement_def, totalDisplacement_def,
    ← Equiv.sum_comp σ (fun i : Fin n ↦ Int.natAbs ((σ⁻¹ i : ℤ) - (i : ℤ)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
  rw [hinv, ← Int.natAbs_neg, neg_sub]

/-- Group inversion preserves permutation depth: depth `σ⁻¹ = depth σ`. -/
@[simp]
theorem depth_inv {n : ℕ} (σ : Perm (Fin n)) : depth σ⁻¹ = depth σ := by
  have h₁ := two_mul_depth_eq_totalDisplacement σ⁻¹
  have h₂ := two_mul_depth_eq_totalDisplacement σ
  rw [totalDisplacement_inv] at h₁
  omega

/-- Every permutation on `Fin 0` has depth `0`. -/
@[simp, grind =]
theorem depth_zero (σ : Perm (Fin 0)) : depth σ = 0 := by
  rw [depth_def, excedanceSet_zero, Finset.sum_empty]

variable (n) in
/-- The identity permutation on `Fin n` has depth `0`. -/
@[simp, grind =]
theorem depth_one : depth (1 : Perm (Fin n)) = 0 := by
  rw [depth_def, excedanceSet_one, Finset.sum_empty]

/-- Every permutation on `Fin 1` has depth `0`. -/
@[simp, grind =]
theorem depth_fin_one (σ : Perm (Fin 1)) : depth σ = 0 := by
  rw [Subsingleton.elim σ 1, depth_one]

/-- Every permutation on `Fin 0` has total displacement `0`. -/
@[simp, grind =]
theorem totalDisplacement_zero (σ : Perm (Fin 0)) : totalDisplacement σ = 0 := by
  rw [← two_mul_depth_eq_totalDisplacement, depth_zero, mul_zero]

variable (n) in
/-- The identity permutation on `Fin n` has total displacement `0`. -/
@[simp, grind =]
theorem totalDisplacement_one : totalDisplacement (1 : Perm (Fin n)) = 0 := by
  rw [← two_mul_depth_eq_totalDisplacement, depth_one, mul_zero]

/-- The excedance count of a permutation is at most its depth. -/
theorem excedanceCount_le_depth {n : ℕ} (σ : Perm (Fin n)) :
    σ.excedanceCount ≤ depth σ := by
  rw [excedanceCount_def, depth_def, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hlt : (i : ℕ) < (σ i : ℕ) := Fin.lt_def.mp ((mem_excedanceSet_iff σ i).mp hi)
  omega

/-- A permutation has depth `0` if and only if it is the identity permutation `1`. -/
@[simp, grind =]
theorem depth_eq_zero_iff {n : ℕ} {σ : Perm (Fin n)} : depth σ = 0 ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, depth_one]⟩
  have htot : totalDisplacement σ = 0 := by
    rw [← two_mul_depth_eq_totalDisplacement, h, mul_zero]
  rw [totalDisplacement_def, Finset.sum_eq_zero_iff] at htot
  rw [Perm.ext_iff]
  intro i
  have hi := htot i (Finset.mem_univ i)
  rw [Int.natAbs_eq_zero, sub_eq_zero, Int.natCast_inj] at hi
  exact Fin.ext hi

/-- A permutation has total displacement `0` if and only if it is the identity permutation `1`. -/
@[simp, grind =]
theorem totalDisplacement_eq_zero_iff {n : ℕ} {σ : Perm (Fin n)} :
    totalDisplacement σ = 0 ↔ σ = 1 := by
  rw [← two_mul_depth_eq_totalDisplacement]
  simp

/-- Triangle inequality for total displacement under permutation composition. -/
theorem totalDisplacement_mul_le {n : ℕ} (τ σ : Perm (Fin n)) :
    totalDisplacement (τ * σ) ≤ totalDisplacement τ + totalDisplacement σ := by
  rw [totalDisplacement_def, totalDisplacement_def, totalDisplacement_def,
    ← Equiv.sum_comp σ (fun i : Fin n ↦ Int.natAbs ((τ i : ℤ) - (i : ℤ))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Perm.mul_apply]
  have hadd : (τ (σ i) : ℤ) - (i : ℤ) =
      ((τ (σ i) : ℤ) - (σ i : ℤ)) + ((σ i : ℤ) - (i : ℤ)) := by ring
  rw [hadd]
  exact Int.natAbs_add_le _ _

/-- Triangle inequality for permutation depth under composition. -/
theorem depth_mul_le {n : ℕ} (τ σ : Perm (Fin n)) :
    depth (τ * σ) ≤ depth τ + depth σ := by
  have h := totalDisplacement_mul_le τ σ
  rw [← two_mul_depth_eq_totalDisplacement, ← two_mul_depth_eq_totalDisplacement,
    ← two_mul_depth_eq_totalDisplacement] at h
  omega

/-- For `i < j`, the transposition `Equiv.swap i j` has total displacement `2 * (j.val - i.val)`. -/
theorem totalDisplacement_swap {n : ℕ} {i j : Fin n} (hij : i < j) :
    totalDisplacement (Equiv.swap i j) = 2 * (j.val - i.val) := by
  rw [totalDisplacement_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩)]
  have htail :
      ∑ x ∈ (Finset.univ.erase i).erase j,
        Int.natAbs ((Equiv.swap i j x : ℤ) - (x : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    rw [Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1, sub_self, Int.natAbs_zero]
  rw [htail, add_zero, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hij_val : i.val ≤ j.val := hij.le
  omega

/-- For `i < j`, the transposition `Equiv.swap i j` has depth `j.val - i.val`. -/
theorem depth_swap {n : ℕ} {i j : Fin n} (hij : i < j) :
    depth (Equiv.swap i j) = j.val - i.val := by
  have h := two_mul_depth_eq_totalDisplacement (Equiv.swap i j)
  rw [totalDisplacement_swap hij] at h
  omega

private lemma depth_prod_swap_list_le {n : ℕ} (L : List (Fin n × Fin n))
    (hL : ∀ p ∈ L, p.1 < p.2) :
    depth (L.map fun p ↦ Equiv.swap p.1 p.2).prod ≤ (L.map fun p ↦ p.2.val - p.1.val).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hp : p.1 < p.2 := hL p (by simp)
    have ih' := ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
    calc
      depth (Equiv.swap p.1 p.2 * (L.map fun p ↦ Equiv.swap p.1 p.2).prod)
          ≤ depth (Equiv.swap p.1 p.2) + depth (L.map fun p ↦ Equiv.swap p.1 p.2).prod :=
        depth_mul_le _ _
      _ ≤ (p.2.val - p.1.val) + (L.map fun p ↦ p.2.val - p.1.val).sum := by
        rw [depth_swap hp]
        exact Nat.add_le_add_left ih' _

private lemma totalDisplacement_mul_swap_of_chain {n : ℕ} (σ : Perm (Fin n)) {a b : Fin n}
    (h1 : σ b ≤ a) (hab : a < b) (h2 : b ≤ σ a) :
    totalDisplacement (σ * Equiv.swap a b) + 2 * (b.val - a.val) = totalDisplacement σ := by
  rw [totalDisplacement_def, totalDisplacement_def]
  have hba_ne : b ≠ a := hab.ne'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba_ne, Finset.mem_univ b⟩)]
  conv_rhs =>
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hba_ne, Finset.mem_univ b⟩)]
  have htail :
      ∑ x ∈ (Finset.univ.erase a).erase b,
        Int.natAbs (((σ * Equiv.swap a b) x : ℤ) - (x : ℤ)) =
      ∑ x ∈ (Finset.univ.erase a).erase b,
        Int.natAbs ((σ x : ℤ) - (x : ℤ)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]
  rw [htail, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have h1' : (σ b).val ≤ a.val := h1
  have hab' : a.val < b.val := hab
  have h2' : b.val ≤ (σ a).val := h2
  omega

/-- Every permutation `σ : Perm (Fin n)` admits a factorization into transpositions `Equiv.swap i j`
with `i < j` whose total step length $\sum (j - i)$ equals `depth σ`. -/
theorem exists_factorization_depth_eq {n : ℕ} (σ : Perm (Fin n)) :
    ∃ L : List (Fin n × Fin n),
      (∀ p ∈ L, p.1 < p.2) ∧
      (L.map fun p ↦ Equiv.swap p.1 p.2).prod = σ ∧
      (L.map fun p ↦ p.2.val - p.1.val).sum = depth σ := by
  suffices h : ∀ d : ℕ, ∀ σ : Perm (Fin n), depth σ = d →
      ∃ L : List (Fin n × Fin n),
        (∀ p ∈ L, p.1 < p.2) ∧
        (L.map fun p ↦ Equiv.swap p.1 p.2).prod = σ ∧
        (L.map fun p ↦ p.2.val - p.1.val).sum = depth σ from
    h (depth σ) σ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro σ hd
    by_cases hσ1 : σ = 1
    · refine ⟨[], fun _ hp ↦ False.elim (List.not_mem_nil hp), ?_, ?_⟩ <;> simp [hσ1]
    · have hne : σ.deficiencySet.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hdepth0 : depth σ = 0 := by
          rw [depth_eq_sum_deficiency, hemp, Finset.sum_empty]
        exact hσ1 (depth_eq_zero_iff.mp hdepth0)
      let b : Fin n := σ.deficiencySet.min' hne
      have hb_mem : b ∈ σ.deficiencySet := Finset.min'_mem σ.deficiencySet hne
      have hb_lt : σ b < b := (mem_deficiencySet_iff σ b).mp hb_mem
      have hb_min : ∀ x : Fin n, x < b → x ≤ σ x := by
        intro x hxb
        by_contra hnot
        have hx_mem : x ∈ σ.deficiencySet := (mem_deficiencySet_iff σ x).mpr (lt_of_not_ge hnot)
        exact absurd hxb (not_lt_of_ge (Finset.min'_le σ.deficiencySet x hx_mem))
      let I : Finset (Fin n) := Finset.univ.filter fun x ↦ σ b ≤ x ∧ x < b
      let J : Finset (Fin n) := Finset.univ.filter fun y ↦ σ b < y ∧ y < b
      have hIJ : I = insert (σ b) J := by
        ext x
        simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hx1, hx2⟩
          rcases eq_or_lt_of_le hx1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, hx2⟩
        · rintro (rfl | ⟨hx1, hx2⟩)
          · exact ⟨le_rfl, hb_lt⟩
          · exact ⟨hx1.le, hx2⟩
      have hnot_mem : σ b ∉ J := by simp [J]
      have hcard_lt : J.card < I.card := by
        rw [hIJ, Finset.card_insert_of_notMem hnot_mem]
        omega
      have hex_a : ∃ a ∈ I, b ≤ σ a := by
        by_contra hnot
        push Not at hnot
        have hmaps : ∀ x ∈ I, σ x ∈ J := by
          intro x hx
          have hxI : σ b ≤ x ∧ x < b := (Finset.mem_filter.mp hx).2
          have hxb : x ≤ σ x := hb_min x hxI.2
          have hne_sb : σ x ≠ σ b := fun heq ↦ hxI.2.ne (σ.injective heq)
          have hlt_sb : σ b < σ x := lt_of_le_of_ne (hxI.1.trans hxb) hne_sb.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_sb, hnot x hx⟩
        have hle : I.card ≤ J.card :=
          Finset.card_le_card_of_injOn σ (fun x hx ↦ hmaps x hx) σ.injective.injOn
        omega
      obtain ⟨a, haI, hba⟩ := hex_a
      have ha_prop : σ b ≤ a ∧ a < b := (Finset.mem_filter.mp haI).2
      let σ' : Perm (Fin n) := σ * Equiv.swap a b
      have hdisp : totalDisplacement σ' + 2 * (b.val - a.val) = totalDisplacement σ :=
        totalDisplacement_mul_swap_of_chain σ ha_prop.1 ha_prop.2 hba
      have hdepth_drop : depth σ' + (b.val - a.val) = depth σ := by
        have h1 := two_mul_depth_eq_totalDisplacement σ'
        have h2 := two_mul_depth_eq_totalDisplacement σ
        omega
      have hlt_d : depth σ' < d := by
        have hab_val : a.val < b.val := ha_prop.2
        omega
      obtain ⟨L', hL1, hL2, hL3⟩ := ih (depth σ') hlt_d σ' rfl
      refine ⟨L' ++ [(a, b)], ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp' | hp'
        · exact hL1 p hp'
        · rw [List.mem_singleton] at hp'
          rw [hp']
          exact ha_prop.2
      · rw [List.map_append, List.prod_append, hL2]
        simp [σ', mul_assoc]
      · rw [List.map_append, List.sum_append, hL3]
        simp [hdepth_drop]

/-- **Petersen–Tenner theorem**: for every permutation `σ : Perm (Fin n)`, the minimal
reflection-factorization cost `factorizationDepth σ` equals `depth σ`. -/
theorem factorizationDepth_eq_depth {n : ℕ} (σ : Perm (Fin n)) :
    factorizationDepth σ = depth σ := by
  rw [factorizationDepth_def]
  let S : Set ℕ := { c : ℕ | ∃ L : List (Fin n × Fin n),
    (∀ p ∈ L, p.1 < p.2) ∧
    (L.map fun p ↦ Equiv.swap p.1 p.2).prod = σ ∧
    (L.map fun p ↦ p.2.val - p.1.val).sum = c }
  obtain ⟨L, hL1, hL2, hL3⟩ := exists_factorization_depth_eq σ
  have hmem : depth σ ∈ S := ⟨L, hL1, hL2, hL3⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨depth σ, hmem⟩ ?_)
  rintro c ⟨L', h1, rfl, rfl⟩
  exact depth_prod_swap_list_le L' h1

/-- Every permutation on `Fin 0` has reflection-factorization depth `0`. -/
@[simp, grind =]
theorem factorizationDepth_zero (σ : Perm (Fin 0)) : factorizationDepth σ = 0 := by
  rw [factorizationDepth_eq_depth, depth_zero]

variable (n) in
/-- The identity permutation on `Fin n` has reflection-factorization depth `0`. -/
@[simp, grind =]
theorem factorizationDepth_one : factorizationDepth (1 : Perm (Fin n)) = 0 := by
  rw [factorizationDepth_eq_depth, depth_one]

/-- A permutation has reflection-factorization depth `0` if and only if it is `1`. -/
@[simp, grind =]
theorem factorizationDepth_eq_zero_iff {n : ℕ} {σ : Perm (Fin n)} :
    factorizationDepth σ = 0 ↔ σ = 1 := by
  rw [factorizationDepth_eq_depth, depth_eq_zero_iff]

/-- A permutation has inversion number `0` if and only if it is the identity permutation `1`. -/
@[simp, grind =]
theorem inversionCount_eq_zero_iff {n : ℕ} {σ : Perm (Fin n)} :
    inversionCount σ = 0 ↔ σ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inversionCount_one]⟩
  rw [inversionCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have hmono : StrictMono σ := by
    intro j k hjk
    have hnot : ¬ σ k < σ j := fun hlt ↦ h (Finset.mem_univ (j, k)) ⟨hjk, hlt⟩
    exact lt_of_le_of_ne (not_lt.mp hnot) (σ.injective.ne hjk.ne)
  have hle : ∀ x : Fin n, x ≤ σ x := by
    intro x
    let S : Finset (Fin n) := Finset.univ.filter fun y : Fin n ↦ y < x
    let T : Finset (Fin n) := Finset.univ.filter fun z : Fin n ↦ z < σ x
    have hcard : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn σ (fun y hy ↦ ?_) σ.injective.injOn
      rw [Finset.mem_coe, Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, hmono hy.2⟩
    have hS : S.card = x.val := by
      have : S = Finset.Iio x := by ext y; simp [S]
      rw [this, Fin.card_Iio]
    have hT : T.card = (σ x).val := by
      have : T = Finset.Iio (σ x) := by ext z; simp [T]
      rw [this, Fin.card_Iio]
    rw [hS, hT] at hcard
    exact hcard
  have hdef0 : σ.deficiencySet = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact lt_irrefl _ (((mem_deficiencySet_iff σ x).mp hx).trans_le (hle x))
  have hdepth0 : depth σ = 0 := by rw [depth_eq_sum_deficiency, hdef0, Finset.sum_empty]
  exact depth_eq_zero_iff.mp hdepth0

end DepthAndDisplacement

/-! ### Crossing counts and Biane's step-wise inversion decomposition -/

section CrossingAndBiane

/-- The crossing count of `σ : Perm (Fin n)` at index `i : Fin n`, equal to the number of
indices `j < i` with `i ≤ σ j`. -/
def crossingCount {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < i ∧ i ≤ σ j).card

/-- Definitional characterization of `crossingCount`. -/
theorem crossingCount_def {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    crossingCount σ i = (Finset.univ.filter fun j : Fin n ↦ j < i ∧ i ≤ σ j).card :=
  rfl

/-- For `1 ≤ n`, the crossing count of any permutation at index `⟨0, hn⟩` is `0`. -/
theorem crossingCount_zero_idx {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin n)) :
    crossingCount σ ⟨0, hn⟩ = 0 := by
  rw [crossingCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  exact Nat.not_lt_zero j.val (Fin.lt_def.mp hj.1)

/-- On `Fin (n + 1)`, every permutation has crossing count `0` at index `0`. -/
@[simp, grind =]
theorem crossingCount_zero {n : ℕ} (σ : Perm (Fin (n + 1))) :
    crossingCount σ 0 = 0 :=
  crossingCount_zero_idx (Nat.succ_pos n) σ

/-- Dual right-hand representation of `crossingCount`: the number of indices `j < i` with
`i ≤ σ j` equals the number of indices `k ≥ i` with `σ k < i`. -/
theorem crossingCount_eq_right {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    crossingCount σ i = (Finset.univ.filter fun k : Fin n ↦ i ≤ k ∧ σ k < i).card := by
  rw [crossingCount_def]
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun j : Fin n ↦ j < i) (fun j ↦ σ j < i)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun k : Fin n ↦ σ k < i) (fun k ↦ k < i)
  simp only [Finset.filter_filter] at h1 h2
  have hbij :
      (Finset.univ.filter fun j : Fin n ↦ j < i).card =
        (Finset.univ.filter fun k : Fin n ↦ σ k < i).card := by
    refine Finset.card_bij (fun k _ ↦ σ⁻¹ k) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ _, by simpa using hk.2⟩
    · intro k₁ _ k₂ _ h
      exact σ⁻¹.injective h
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact ⟨σ k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2⟩, by simp⟩
  have hnot1 :
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ ¬ σ j < i) =
        Finset.univ.filter fun j : Fin n ↦ j < i ∧ i ≤ σ j := by
    ext j
    simp [not_lt]
  have hnot2 :
      (Finset.univ.filter fun k : Fin n ↦ σ k < i ∧ ¬ k < i) =
        Finset.univ.filter fun k : Fin n ↦ i ≤ k ∧ σ k < i := by
    ext k
    simp [not_lt, and_comm]
  have hboth :
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ j < i) =
        Finset.univ.filter fun k : Fin n ↦ σ k < i ∧ k < i := by
    ext k
    simp [and_comm]
  rw [hnot1] at h1
  rw [hnot2, ← hboth] at h2
  omega

private lemma crossingCount_split_curr {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (h : i + 1 < n) :
    crossingCount σ ⟨i, Nat.lt_of_succ_lt h⟩ =
      (Finset.univ.filter fun j : Fin n ↦
        j < ⟨i, Nat.lt_of_succ_lt h⟩ ∧ ⟨i + 1, h⟩ ≤ σ j).card +
      (if σ⁻¹ ⟨i, Nat.lt_of_succ_lt h⟩ < ⟨i, Nat.lt_of_succ_lt h⟩ then 1 else 0) := by
  let x : Fin n := ⟨i, Nat.lt_of_succ_lt h⟩
  let x' : Fin n := ⟨i + 1, h⟩
  let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < x ∧ x' ≤ σ j
  let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < x ∧ σ j = x
  have hdisj : _root_.Disjoint A B := by
    rw [Finset.disjoint_left]
    intro j hjA hjB
    have hge : i + 1 ≤ (σ j).val := (Finset.mem_filter.mp hjA).2.2
    have heq : (σ j).val = i := congrArg Fin.val (Finset.mem_filter.mp hjB).2.2
    omega
  have hunion : Finset.univ.filter (fun j : Fin n ↦ j < x ∧ x ≤ σ j) = A ∪ B := by
    ext j
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hjx, hle⟩
      have hle' : i ≤ (σ j).val := hle
      rcases eq_or_lt_of_le hle' with heq | hlt
      · exact Or.inr ⟨hjx, Fin.ext heq.symm⟩
      · exact Or.inl ⟨hjx, Nat.succ_le_of_lt hlt⟩
    · rintro (⟨hjx, hge⟩ | ⟨hjx, heq⟩)
      · exact ⟨hjx, Nat.le_trans (Nat.le_succ i) hge⟩
      · exact ⟨hjx, by simp [heq]⟩
  have hB : B.card = if σ⁻¹ x < x then 1 else 0 := by
    split_ifs with hinv
    · have hB_eq : B = {σ⁻¹ x} := by
        ext j
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hj⟩
          exact σ.injective (by simpa using hj)
        · rintro rfl
          exact ⟨hinv, by simp⟩
      rw [hB_eq, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have hj_eq : j = σ⁻¹ x := σ.injective (by simpa using hj.2)
      exact hinv (hj_eq ▸ hj.1)
  rw [crossingCount_def, hunion, Finset.card_union_of_disjoint hdisj, hB]

private lemma crossingCount_split_succ {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (h : i + 1 < n) :
    crossingCount σ ⟨i + 1, h⟩ =
      (Finset.univ.filter fun j : Fin n ↦
        j < ⟨i, Nat.lt_of_succ_lt h⟩ ∧ ⟨i + 1, h⟩ ≤ σ j).card +
      (if ⟨i, Nat.lt_of_succ_lt h⟩ < σ ⟨i, Nat.lt_of_succ_lt h⟩ then 1 else 0) := by
  let x : Fin n := ⟨i, Nat.lt_of_succ_lt h⟩
  let x' : Fin n := ⟨i + 1, h⟩
  let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j < x ∧ x' ≤ σ j
  let C : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j = x ∧ x' ≤ σ j
  have hdisj : _root_.Disjoint A C := by
    rw [Finset.disjoint_left]
    intro j hjA hjC
    exact (Finset.mem_filter.mp hjA).2.1.ne (Finset.mem_filter.mp hjC).2.1
  have hunion : Finset.univ.filter (fun j : Fin n ↦ j < x' ∧ x' ≤ σ j) = A ∪ C := by
    ext j
    simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hjx', hge⟩
      have hj_le : j.val ≤ i := Nat.lt_succ_iff.mp hjx'
      rcases lt_or_eq_of_le hj_le with hlt | heq
      · exact Or.inl ⟨hlt, hge⟩
      · exact Or.inr ⟨Fin.ext heq, hge⟩
    · rintro (⟨hjx, hge⟩ | ⟨rfl, hge⟩)
      · exact ⟨Nat.lt_trans hjx (Nat.lt_succ_self i), hge⟩
      · exact ⟨Nat.lt_succ_self i, hge⟩
  have hC : C.card = if x < σ x then 1 else 0 := by
    split_ifs with hlt
    · have hC_eq : C = {x} := by
        ext j
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, Nat.succ_le_of_lt hlt⟩
      rw [hC_eq, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have hge : i + 1 ≤ (σ x).val := hj.1 ▸ hj.2
      exact hlt (Nat.lt_of_succ_le hge)
  rw [crossingCount_def, hunion, Finset.card_union_of_disjoint hdisj, hC]

/-- Step balance equation relating crossingCount `σ` at `i + 1` and `i`. -/
theorem crossingCount_succ_add {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (h : i + 1 < n) :
    crossingCount σ ⟨i + 1, h⟩ +
        (if σ⁻¹ ⟨i, Nat.lt_of_succ_lt h⟩ < ⟨i, Nat.lt_of_succ_lt h⟩ then 1 else 0) =
      crossingCount σ ⟨i, Nat.lt_of_succ_lt h⟩ +
        (if ⟨i, Nat.lt_of_succ_lt h⟩ < σ ⟨i, Nat.lt_of_succ_lt h⟩ then 1 else 0) := by
  have h1 := crossingCount_split_curr σ h
  have h2 := crossingCount_split_succ σ h
  omega

/-- Whenever `σ⁻¹ x < x`, the crossing count crossingCount `σ x` is at least `1`. -/
theorem one_le_crossingCount_of_inv_lt {n : ℕ} {σ : Perm (Fin n)} {x : Fin n}
    (hinv : σ⁻¹ x < x) : 1 ≤ crossingCount σ x := by
  rw [crossingCount_def, Finset.one_le_card]
  exact ⟨σ⁻¹ x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinv, by simp⟩⟩

/-- Whenever `σ x < x`, the crossing count crossingCount `σ x` is at least `1`. -/
theorem one_le_crossingCount_of_lt {n : ℕ} {σ : Perm (Fin n)} {x : Fin n}
    (hlt : σ x < x) : 1 ≤ crossingCount σ x := by
  rw [crossingCount_eq_right, Finset.one_le_card]
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩⟩

/-- At a down step (`σ x < x` and `σ⁻¹ x < x`), the crossing count is at least `1`. -/
theorem one_le_crossingCount_of_down {n : ℕ} {σ : Perm (Fin n)} {x : Fin n}
    (_ : σ x < x) (hinv : σ⁻¹ x < x) : 1 ≤ crossingCount σ x :=
  one_le_crossingCount_of_inv_lt hinv

private lemma apply_eq_self_iff_inv_eq_self {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    σ x = x ↔ σ⁻¹ x = x :=
  ⟨fun h ↦ by calc σ⁻¹ x = σ⁻¹ (σ x) := by rw [h]
      _ = x := σ.symm_apply_apply x,
   fun h ↦ by calc σ x = σ (σ⁻¹ x) := by rw [h]
      _ = x := σ.apply_symm_apply x⟩

/-- Exact four-way transition formula for crossingCount `σ` from index `i` to `i + 1`. -/
theorem crossingCount_succ {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (h : i + 1 < n) :
    crossingCount σ ⟨i + 1, h⟩ =
      if ⟨i, Nat.lt_of_succ_lt h⟩ < σ ⟨i, Nat.lt_of_succ_lt h⟩ ∧
          ⟨i, Nat.lt_of_succ_lt h⟩ < σ⁻¹ ⟨i, Nat.lt_of_succ_lt h⟩ then
        crossingCount σ ⟨i, Nat.lt_of_succ_lt h⟩ + 1
      else if σ ⟨i, Nat.lt_of_succ_lt h⟩ < ⟨i, Nat.lt_of_succ_lt h⟩ ∧
          σ⁻¹ ⟨i, Nat.lt_of_succ_lt h⟩ < ⟨i, Nat.lt_of_succ_lt h⟩ then
        crossingCount σ ⟨i, Nat.lt_of_succ_lt h⟩ - 1
      else
        crossingCount σ ⟨i, Nat.lt_of_succ_lt h⟩ := by
  set x : Fin n := ⟨i, Nat.lt_of_succ_lt h⟩
  have hbal := crossingCount_succ_add σ h
  change crossingCount σ ⟨i + 1, h⟩ + (if σ⁻¹ x < x then 1 else 0) =
    crossingCount σ x + (if x < σ x then 1 else 0) at hbal
  rcases lt_trichotomy x (σ x) with hlt | heq | hgt <;>
    rcases lt_trichotomy x (σ⁻¹ x) with hinv_lt | hinv_eq | hinv_gt
  · rw [ite_eq_left ⟨hlt, hinv_lt⟩]
    rw [ite_eq_right (not_lt_of_gt hinv_lt), ite_eq_left hlt] at hbal
    omega
  · exfalso; exact hlt.ne' ((apply_eq_self_iff_inv_eq_self σ x).mpr hinv_eq.symm)
  · rw [ite_eq_right (fun h1 ↦ lt_asymm hinv_gt h1.2),
      ite_eq_right (fun h2 ↦ lt_asymm hlt h2.1)]
    rw [ite_eq_left hinv_gt, ite_eq_left hlt] at hbal
    omega
  · exfalso; exact hinv_lt.ne' ((apply_eq_self_iff_inv_eq_self σ x).mp heq.symm)
  · rw [ite_eq_right (fun h1 ↦ h1.1.ne heq), ite_eq_right (fun h2 ↦ h2.1.ne' heq)]
    rw [ite_eq_right (fun h1 ↦ h1.ne' hinv_eq), ite_eq_right (fun h2 ↦ h2.ne heq)] at hbal
    omega
  · exfalso; exact hinv_gt.ne ((apply_eq_self_iff_inv_eq_self σ x).mp heq.symm)
  · rw [ite_eq_right (fun h1 ↦ lt_asymm hgt h1.1),
      ite_eq_right (fun h2 ↦ lt_asymm hinv_lt h2.2)]
    rw [ite_eq_right (not_lt_of_gt hinv_lt), ite_eq_right (not_lt_of_gt hgt)] at hbal
    omega
  · exfalso; exact hgt.ne ((apply_eq_self_iff_inv_eq_self σ x).mpr hinv_eq.symm)
  · have hpos : 1 ≤ crossingCount σ x := one_le_crossingCount_of_inv_lt hinv_gt
    rw [ite_eq_right (fun h1 ↦ lt_asymm hgt h1.1), ite_eq_left ⟨hgt, hinv_gt⟩]
    rw [ite_eq_left hinv_gt, ite_eq_right (not_lt_of_gt hgt)] at hbal
    omega

/-- At an up step (`x < σ x` and `x < σ⁻¹ x`), `crossingCount` increases by `1`. -/
theorem crossingCount_succ_of_up {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (h : i + 1 < n)
    (h1 : ⟨i, Nat.lt_of_succ_lt h⟩ < σ ⟨i, Nat.lt_of_succ_lt h⟩)
    (h2 : ⟨i, Nat.lt_of_succ_lt h⟩ < σ⁻¹ ⟨i, Nat.lt_of_succ_lt h⟩) :
    crossingCount σ ⟨i + 1, h⟩ = crossingCount σ ⟨i, Nat.lt_of_succ_lt h⟩ + 1 := by
  rw [crossingCount_succ σ h, ite_eq_left ⟨h1, h2⟩]

/-- At a down step (`σ x < x` and `σ⁻¹ x < x`), `crossingCount` decreases by `1`. -/
theorem crossingCount_succ_of_down {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (h : i + 1 < n)
    (h1 : σ ⟨i, Nat.lt_of_succ_lt h⟩ < ⟨i, Nat.lt_of_succ_lt h⟩)
    (h2 : σ⁻¹ ⟨i, Nat.lt_of_succ_lt h⟩ < ⟨i, Nat.lt_of_succ_lt h⟩) :
    crossingCount σ ⟨i + 1, h⟩ = crossingCount σ ⟨i, Nat.lt_of_succ_lt h⟩ - 1 := by
  rw [crossingCount_succ σ h, ite_eq_right (fun hup ↦ lt_asymm h1 hup.1), ite_eq_left ⟨h1, h2⟩]

/-- At a horizontal step (neither up nor down), `crossingCount` is unchanged. -/
theorem crossingCount_succ_of_horiz {n : ℕ} (σ : Perm (Fin n)) {i : ℕ} (h : i + 1 < n)
    (hup : ¬ (⟨i, Nat.lt_of_succ_lt h⟩ < σ ⟨i, Nat.lt_of_succ_lt h⟩ ∧
      ⟨i, Nat.lt_of_succ_lt h⟩ < σ⁻¹ ⟨i, Nat.lt_of_succ_lt h⟩))
    (hdown : ¬ (σ ⟨i, Nat.lt_of_succ_lt h⟩ < ⟨i, Nat.lt_of_succ_lt h⟩ ∧
      σ⁻¹ ⟨i, Nat.lt_of_succ_lt h⟩ < ⟨i, Nat.lt_of_succ_lt h⟩)) :
    crossingCount σ ⟨i + 1, h⟩ = crossingCount σ ⟨i, Nat.lt_of_succ_lt h⟩ := by
  rw [crossingCount_succ σ h, ite_eq_right hup, ite_eq_right hdown]

/-- At the last index `Fin.last m`, if `σ (Fin.last m) = Fin.last m` then the crossing count is
`0`. -/
theorem crossingCount_last_eq_zero {m : ℕ} {σ : Perm (Fin (m + 1))}
    (hfix : σ (Fin.last m) = Fin.last m) :
    crossingCount σ (Fin.last m) = 0 := by
  rw [crossingCount_eq_right, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ hk
  have hkeq : k = Fin.last m := le_antisymm (Fin.le_last k) hk.1
  rw [hkeq, hfix] at hk
  exact lt_irrefl _ hk.2

/-- For `σ : Perm (Fin (m + 1))`, `σ⁻¹ (Fin.last m) < Fin.last m` if and only if
`σ (Fin.last m) < Fin.last m`. -/
theorem inv_last_lt_last_iff {m : ℕ} (σ : Perm (Fin (m + 1))) :
    σ⁻¹ (Fin.last m) < Fin.last m ↔ σ (Fin.last m) < Fin.last m := by
  have hne : σ⁻¹ (Fin.last m) ≠ Fin.last m ↔ σ (Fin.last m) ≠ Fin.last m := by
    rw [ne_eq, ne_eq, Perm.inv_eq_iff_eq, eq_comm]
  constructor
  · intro h
    exact lt_of_le_of_ne (Fin.le_last _) (hne.mp h.ne)
  · intro h
    exact lt_of_le_of_ne (Fin.le_last _) (hne.mpr h.ne)

/-- At the last index `Fin.last m`, if `σ (Fin.last m) < Fin.last m` then the crossing count is
`1`. -/
theorem crossingCount_last_eq_one {m : ℕ} {σ : Perm (Fin (m + 1))}
    (hlt : σ (Fin.last m) < Fin.last m) :
    crossingCount σ (Fin.last m) = 1 := by
  rw [crossingCount_eq_right]
  have heq : (Finset.univ.filter fun k : Fin (m + 1) ↦ Fin.last m ≤ k ∧ σ k < Fin.last m) =
      {Fin.last m} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, _⟩
      exact le_antisymm (Fin.le_last k) hk
    · rintro rfl
      exact ⟨le_rfl, hlt⟩
  rw [heq, Finset.card_singleton]

/-- Complete dichotomy for crossingCount `σ (Fin.last m)` on `Fin (m + 1)`. -/
theorem crossingCount_last {m : ℕ} (σ : Perm (Fin (m + 1))) :
    crossingCount σ (Fin.last m) = if σ (Fin.last m) = Fin.last m then 0 else 1 := by
  split_ifs with hfix
  · exact crossingCount_last_eq_zero hfix
  · exact crossingCount_last_eq_one (lt_of_le_of_ne (Fin.le_last _) hfix)

/-- **Area–depth identity**: the sum of crossing counts over `Fin n` equals depth `σ`. -/
theorem sum_crossingCount_eq_depth {n : ℕ} (σ : Perm (Fin n)) :
    ∑ i : Fin n, crossingCount σ i = depth σ := by
  simp_rw [crossingCount_def, Finset.card_filter]
  rw [Finset.sum_comm, depth_eq_sum_ite]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilter :
      (∑ i : Fin n, if j < i ∧ i ≤ σ j then 1 else 0) =
        (Finset.univ.filter fun i : Fin n ↦ j < i ∧ i ≤ σ j).card := by
    rw [Finset.card_filter]
  rw [hfilter]
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦ j < i ∧ i ≤ σ j).card =
        (Finset.Ioc (j : ℕ) (σ j : ℕ)).card := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_Ioc.mpr ⟨Fin.lt_def.mp hi.2.1, Fin.le_def.mp hi.2.2⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      refine ⟨⟨k, lt_of_le_of_lt hk.2 (σ j).isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hk.1, Fin.le_def.mpr hk.2⟩, rfl⟩
  rw [hcard, Nat.card_Ioc]
  split_ifs with hj
  · rfl
  · exact Nat.sub_eq_zero_of_le (Fin.le_def.mp (not_lt.mp hj))

/-- The left inversion count of `σ : Perm (Fin n)` at `i : Fin n`, counting `j < i` with
`σ i < σ j`. -/
def leftInv {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ i < σ j).card

/-- Definitional characterization of `leftInv`. -/
theorem leftInv_def {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    leftInv σ i = (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ i < σ j).card :=
  rfl

/-- The right inversion count of `σ : Perm (Fin n)` at `i : Fin n`, counting `i < k` with
`σ k < σ i`. -/
def rightInv {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ i < k ∧ σ k < σ i).card

/-- Definitional characterization of `rightInv`. -/
theorem rightInv_def {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    rightInv σ i = (Finset.univ.filter fun k : Fin n ↦ i < k ∧ σ k < σ i).card :=
  rfl

/-- At an excedance `i < σ i`, the left inversion count is at most crossingCount `σ i`. -/
theorem leftInv_le_crossingCount {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} (hi : i < σ i) :
    leftInv σ i ≤ crossingCount σ i := by
  rw [leftInv_def, crossingCount_def]
  refine Finset.card_le_card fun j hj ↦ ?_
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨Finset.mem_univ _, hj.2.1, (hi.trans hj.2.2).le⟩

/-- When `i < σ i` and `σ⁻¹ i < i`, the left inversion count is strictly less than
crossingCount `σ i`. -/
theorem leftInv_lt_crossingCount {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (hi : i < σ i) (hinv : σ⁻¹ i < i) :
    leftInv σ i < crossingCount σ i := by
  rw [leftInv_def, crossingCount_def]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨σ⁻¹ i, ?_, ?_⟩)
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hj.2.1, (hi.trans hj.2.2).le⟩
  · rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hinv, (σ.apply_symm_apply i).ge⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt]
    intro _
    rw [show σ (σ⁻¹ i) = i from σ.apply_symm_apply i]
    exact hi.le

/-- At a deficiency `σ i < i`, the right inversion count is strictly less than
crossingCount `σ i`. -/
theorem rightInv_lt_crossingCount {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} (hi : σ i < i) :
    rightInv σ i < crossingCount σ i := by
  rw [rightInv_def, crossingCount_eq_right]
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i, ?_, ?_⟩)
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨Finset.mem_univ _, hk.2.1.le, hk.2.2.trans hi⟩
  · simp [hi]
  · simp

/-- Step-wise inversion contribution at index `i : Fin n` in Biane's 5-step-type decomposition
of inversionCount `σ`. -/
def bianeInversion {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : ℕ :=
  if i < σ i then
    if i < σ⁻¹ i then leftInv σ i else crossingCount σ i + leftInv σ i
  else if σ i < i then
    if σ⁻¹ i < i then 2 * crossingCount σ i - 1 + rightInv σ i
    else crossingCount σ i + rightInv σ i
  else
    2 * crossingCount σ i

/-- Definitional characterization of `bianeInversion`. -/
theorem bianeInversion_def {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    bianeInversion σ i =
      if i < σ i then
        if i < σ⁻¹ i then leftInv σ i else crossingCount σ i + leftInv σ i
      else if σ i < i then
        if σ⁻¹ i < i then 2 * crossingCount σ i - 1 + rightInv σ i
        else crossingCount σ i + rightInv σ i
      else
        2 * crossingCount σ i :=
  rfl

/-- At an up step (`i < σ i` and `i < σ⁻¹ i`), `bianeInversion` equals leftInv `σ i`. -/
theorem bianeInversion_of_up {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (h1 : i < σ i) (h2 : i < σ⁻¹ i) :
    bianeInversion σ i = leftInv σ i := by
  rw [bianeInversion_def, ite_eq_left h1, ite_eq_left h2]

/-- At an excedance horizontal step (`i < σ i` and `σ⁻¹ i < i`), `bianeInversion` equals
crossingCount `σ i + leftInv σ i`. -/
theorem bianeInversion_of_horiz_excedance {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (h1 : i < σ i) (h2 : σ⁻¹ i < i) :
    bianeInversion σ i = crossingCount σ i + leftInv σ i := by
  rw [bianeInversion_def, ite_eq_left h1, ite_eq_right (not_lt_of_gt h2)]

/-- At a down step (`σ i < i` and `σ⁻¹ i < i`), `bianeInversion` equals
`2 * crossingCount σ i - 1 + rightInv σ i`. -/
theorem bianeInversion_of_down {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (h1 : σ i < i) (h2 : σ⁻¹ i < i) :
    bianeInversion σ i = 2 * crossingCount σ i - 1 + rightInv σ i := by
  rw [bianeInversion_def, ite_eq_right (not_lt_of_gt h1), ite_eq_left h1, ite_eq_left h2]

/-- At a deficiency horizontal step (`σ i < i` and `i < σ⁻¹ i`), `bianeInversion` equals
crossingCount `σ i + rightInv σ i`. -/
theorem bianeInversion_of_horiz_deficiency {n : ℕ} {σ : Perm (Fin n)} {i : Fin n}
    (h1 : σ i < i) (h2 : i < σ⁻¹ i) :
    bianeInversion σ i = crossingCount σ i + rightInv σ i := by
  rw [bianeInversion_def, ite_eq_right (not_lt_of_gt h1), ite_eq_left h1,
    ite_eq_right (not_lt_of_gt h2)]

/-- At a fixed point (`σ i = i`), `bianeInversion` equals `2 * crossingCount σ i`. -/
theorem bianeInversion_of_fixed {n : ℕ} {σ : Perm (Fin n)} {i : Fin n} (hfix : σ i = i) :
    bianeInversion σ i = 2 * crossingCount σ i := by
  rw [bianeInversion_def, ite_eq_right (by simp [hfix]), ite_eq_right (by simp [hfix])]

private lemma card_gt_lt_eq_crossingCount_sub {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ i < k ∧ σ k < i).card =
      if σ i < i then crossingCount σ i - 1 else crossingCount σ i := by
  rw [crossingCount_eq_right]
  set S := Finset.univ.filter fun k : Fin n ↦ i < k ∧ σ k < i
  set T := Finset.univ.filter fun k : Fin n ↦ i ≤ k ∧ σ k < i
  split_ifs with hlt
  · have hT : T = insert i S := by
      ext k
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hk1, hk2⟩
        rcases eq_or_lt_of_le hk1 with rfl | hk1'
        · exact Or.inl rfl
        · exact Or.inr ⟨hk1', hk2⟩
      · rintro (rfl | ⟨hk1, hk2⟩)
        · exact ⟨le_rfl, hlt⟩
        · exact ⟨hk1.le, hk2⟩
    have hi_notMem : i ∉ S := by simp [S]
    rw [hT, Finset.card_insert_of_notMem hi_notMem]
    omega
  · have hTS : T = S := by
      ext k
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk1, hk2⟩
        rcases eq_or_lt_of_le hk1 with rfl | hk1'
        · exact absurd hk2 hlt
        · exact ⟨hk1', hk2⟩
      · rintro ⟨hk1, hk2⟩
        exact ⟨hk1.le, hk2⟩
    rw [hTS]

private lemma bianeInversion_eq_four_terms {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    bianeInversion σ i =
      (if i < σ i then leftInv σ i else 0) +
      (if σ i < i then rightInv σ i else 0) +
      (if σ i ≤ i then (Finset.univ.filter fun j : Fin n ↦ j < i ∧ i ≤ σ j).card else 0) +
      (if σ⁻¹ i ≤ i then (Finset.univ.filter fun k : Fin n ↦ i < k ∧ σ k < i).card else 0) := by
  rw [card_gt_lt_eq_crossingCount_sub, ← crossingCount_def]
  rcases lt_trichotomy i (σ i) with hlt | heq | hgt <;>
    rcases lt_trichotomy i (σ⁻¹ i) with hinv_lt | hinv_eq | hinv_gt
  · rw [bianeInversion_of_up hlt hinv_lt, ite_eq_left hlt, ite_eq_right (lt_asymm hlt),
      ite_eq_right (not_le_of_gt hlt), ite_eq_right (not_le_of_gt hinv_lt), add_zero, add_zero,
      add_zero]
  · exfalso; exact hlt.ne' ((apply_eq_self_iff_inv_eq_self σ i).mpr hinv_eq.symm)
  · rw [bianeInversion_of_horiz_excedance hlt hinv_gt, ite_eq_left hlt,
      ite_eq_right (lt_asymm hlt), ite_eq_right (not_le_of_gt hlt), ite_eq_left hinv_gt.le,
      ite_eq_right (lt_asymm hlt), add_zero, add_zero, add_comm]
  · exfalso; exact hinv_lt.ne' ((apply_eq_self_iff_inv_eq_self σ i).mp heq.symm)
  · rw [bianeInversion_of_fixed heq.symm, ite_eq_right (by simp [← heq]),
      ite_eq_right (by simp [← heq]), ite_eq_left (by simp [← heq]),
      ite_eq_left (by simp [← hinv_eq]), ite_eq_right (by simp [← heq]), zero_add, zero_add,
      two_mul]
  · exfalso; exact hinv_gt.ne ((apply_eq_self_iff_inv_eq_self σ i).mp heq.symm)
  · rw [bianeInversion_of_horiz_deficiency hgt hinv_lt, ite_eq_right (lt_asymm hgt),
      ite_eq_left hgt, ite_eq_left hgt.le, ite_eq_right (not_le_of_gt hinv_lt), zero_add,
      add_zero, add_comm]
  · exfalso; exact hgt.ne ((apply_eq_self_iff_inv_eq_self σ i).mpr hinv_eq.symm)
  · have hpos : 1 ≤ crossingCount σ i := one_le_crossingCount_of_down hgt hinv_gt
    rw [bianeInversion_of_down hgt hinv_gt, ite_eq_right (lt_asymm hgt), ite_eq_left hgt,
      ite_eq_left hgt.le, ite_eq_left hinv_gt.le, ite_eq_left hgt, zero_add]
    omega

/-- **Biane's step-wise inversion decomposition**: summing bianeInversion `σ i` over all
`i : Fin n` recovers inversionCount `σ`. -/
theorem inversionCount_eq_sum_bianeInversion {n : ℕ} (σ : Perm (Fin n)) :
    inversionCount σ = ∑ i : Fin n, bianeInversion σ i := by
  simp_rw [bianeInversion_eq_four_terms, Finset.sum_add_distrib]
  have h1 :
      (∑ i : Fin n, if i < σ i then leftInv σ i else 0) =
        ((Finset.univ.inversions σ).filter fun p : Fin n × Fin n ↦ p.2 < σ p.2).card := by
    conv_lhs => simp only [leftInv_def, Finset.card_filter]
    have heq :
        (∑ k : Fin n,
            if k < σ k then ∑ j : Fin n, (if j < k ∧ σ k < σ j then 1 else 0) else 0) =
          ∑ p : Fin n × Fin n,
            if p ∈ Finset.univ.inversions σ ∧ p.2 < σ p.2 then 1 else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hite :
          (if k < σ k then ∑ j : Fin n, (if j < k ∧ σ k < σ j then 1 else 0) else 0) =
            ∑ j : Fin n, if k < σ k then (if j < k ∧ σ k < σ j then 1 else 0) else 0 := by
        split_ifs <;> simp
      rw [hite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mem_inversions, Finset.mem_univ, true_and]
      split_ifs <;> tauto
    rw [heq, ← Finset.card_filter]
    congr 1; ext p; simp
  have h2 :
      (∑ i : Fin n, if σ i < i then rightInv σ i else 0) =
        ((Finset.univ.inversions σ).filter fun p : Fin n × Fin n ↦ σ p.1 < p.1).card := by
    conv_lhs => simp only [rightInv_def, Finset.card_filter]
    have heq :
        (∑ j : Fin n,
            if σ j < j then ∑ k : Fin n, (if j < k ∧ σ k < σ j then 1 else 0) else 0) =
          ∑ p : Fin n × Fin n,
            if p ∈ Finset.univ.inversions σ ∧ σ p.1 < p.1 then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hite :
          (if σ j < j then ∑ k : Fin n, (if j < k ∧ σ k < σ j then 1 else 0) else 0) =
            ∑ k : Fin n, if σ j < j then (if j < k ∧ σ k < σ j then 1 else 0) else 0 := by
        split_ifs <;> simp
      rw [hite]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.mem_inversions, Finset.mem_univ, true_and]
      split_ifs <;> tauto
    rw [heq, ← Finset.card_filter]
    congr 1; ext p; simp
  have h3 :
      (∑ i : Fin n,
          if σ i ≤ i then (Finset.univ.filter fun j : Fin n ↦ j < i ∧ i ≤ σ j).card else 0) =
        ((Finset.univ.inversions σ).filter fun p : Fin n × Fin n ↦
          σ p.2 ≤ p.2 ∧ p.2 ≤ σ p.1).card := by
    conv_lhs => simp only [Finset.card_filter]
    have heq :
        (∑ k : Fin n,
            if σ k ≤ k then ∑ j : Fin n, (if j < k ∧ k ≤ σ j then 1 else 0) else 0) =
          ∑ p : Fin n × Fin n,
            if p ∈ Finset.univ.inversions σ ∧ σ p.2 ≤ p.2 ∧ p.2 ≤ σ p.1 then 1 else 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hite :
          (if σ k ≤ k then ∑ j : Fin n, (if j < k ∧ k ≤ σ j then 1 else 0) else 0) =
            ∑ j : Fin n, if σ k ≤ k then (if j < k ∧ k ≤ σ j then 1 else 0) else 0 := by
        split_ifs <;> simp
      rw [hite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mem_inversions, Finset.mem_univ, true_and]
      have hiff :
          (σ k ≤ k ∧ j < k ∧ k ≤ σ j) ↔ (j < k ∧ σ k < σ j) ∧ σ k ≤ k ∧ k ≤ σ j := by
        refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, ?_⟩, h1, h3⟩, fun ⟨⟨h1, _⟩, h3, h4⟩ ↦ ⟨h3, h1, h4⟩⟩
        exact lt_of_le_of_ne (h1.trans h3) fun hsk ↦ h2.ne (σ.injective hsk).symm
      by_cases h1 : σ k ≤ k <;> by_cases h2 : j < k ∧ k ≤ σ j
      · have hR : (j < k ∧ σ k < σ j) ∧ σ k ≤ k ∧ k ≤ σ j := hiff.mp ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hR]
      · have hR : ¬ ((j < k ∧ σ k < σ j) ∧ σ k ≤ k ∧ k ≤ σ j) := fun hr ↦ h2 (hiff.mpr hr).2
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hR]
      · have hR : ¬ ((j < k ∧ σ k < σ j) ∧ σ k ≤ k ∧ k ≤ σ j) := fun hr ↦ h1 hr.2.1
        rw [ite_eq_right h1, ite_eq_right hR]
      · have hR : ¬ ((j < k ∧ σ k < σ j) ∧ σ k ≤ k ∧ k ≤ σ j) := fun hr ↦ h1 hr.2.1
        rw [ite_eq_right h1, ite_eq_right hR]
    rw [heq, ← Finset.card_filter]
    congr 1; ext p; simp
  have h4 :
      (∑ i : Fin n,
          if σ⁻¹ i ≤ i then (Finset.univ.filter fun k : Fin n ↦ i < k ∧ σ k < i).card else 0) =
        ((Finset.univ.inversions σ).filter fun p : Fin n × Fin n ↦
          p.1 ≤ σ p.1 ∧ σ p.1 < p.2).card := by
    rw [← Equiv.sum_comp σ
      (fun i : Fin n ↦
        if σ⁻¹ i ≤ i then (Finset.univ.filter fun k : Fin n ↦ i < k ∧ σ k < i).card else 0)]
    have hinv_rw : ∀ j : Fin n, σ⁻¹ (σ j) = j := fun j ↦ σ.symm_apply_apply j
    conv_lhs => simp only [hinv_rw, Finset.card_filter]
    have heq :
        (∑ j : Fin n,
            if j ≤ σ j then ∑ k : Fin n, (if σ j < k ∧ σ k < σ j then 1 else 0) else 0) =
          ∑ p : Fin n × Fin n,
            if p ∈ Finset.univ.inversions σ ∧ p.1 ≤ σ p.1 ∧ σ p.1 < p.2 then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hite :
          (if j ≤ σ j then ∑ k : Fin n, (if σ j < k ∧ σ k < σ j then 1 else 0) else 0) =
            ∑ k : Fin n, if j ≤ σ j then (if σ j < k ∧ σ k < σ j then 1 else 0) else 0 := by
        split_ifs <;> simp
      rw [hite]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.mem_inversions, Finset.mem_univ, true_and]
      have hiff :
          (j ≤ σ j ∧ σ j < k ∧ σ k < σ j) ↔ (j < k ∧ σ k < σ j) ∧ j ≤ σ j ∧ σ j < k :=
        ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨lt_of_le_of_lt h1 h2, h3⟩, h1, h2⟩,
         fun ⟨⟨_, h2⟩, h3, h4⟩ ↦ ⟨h3, h4, h2⟩⟩
      by_cases h1 : j ≤ σ j <;> by_cases h2 : σ j < k ∧ σ k < σ j
      · have hR : (j < k ∧ σ k < σ j) ∧ j ≤ σ j ∧ σ j < k := hiff.mp ⟨h1, h2⟩
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hR]
      · have hR : ¬ ((j < k ∧ σ k < σ j) ∧ j ≤ σ j ∧ σ j < k) := fun hr ↦ h2 (hiff.mpr hr).2
        rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hR]
      · have hR : ¬ ((j < k ∧ σ k < σ j) ∧ j ≤ σ j ∧ σ j < k) := fun hr ↦ h1 hr.2.1
        rw [ite_eq_right h1, ite_eq_right hR]
      · have hR : ¬ ((j < k ∧ σ k < σ j) ∧ j ≤ σ j ∧ σ j < k) := fun hr ↦ h1 hr.2.1
        rw [ite_eq_right h1, ite_eq_right hR]
    rw [heq, ← Finset.card_filter]
    congr 1; ext p; simp
  rw [h1, h2, h3, h4, inversionCount_def]
  simp_rw [Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_inversions] at hp
  have h12 : p.1.val < p.2.val := hp.2.2.1
  have h34 : (σ p.2).val < (σ p.1).val := hp.2.2.2
  simp only [Fin.lt_def, Fin.le_def]
  split_ifs <;> omega

/-- Expanded five-case sum formula for inversionCount `σ` across `i : Fin n`. -/
theorem inversionCount_eq_sum_steps {n : ℕ} (σ : Perm (Fin n)) :
    inversionCount σ =
      ∑ i : Fin n,
        if i < σ i then
          if i < σ⁻¹ i then leftInv σ i else crossingCount σ i + leftInv σ i
        else if σ i < i then
          if σ⁻¹ i < i then 2 * crossingCount σ i - 1 + rightInv σ i
          else crossingCount σ i + rightInv σ i
        else
          2 * crossingCount σ i := by
  rw [inversionCount_eq_sum_bianeInversion]
  refine Finset.sum_congr rfl fun i _ ↦ bianeInversion_def σ i

end CrossingAndBiane

end Papers.arxiv_2406_16401

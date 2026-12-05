module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Miklós Bóna and Boris Pittel,
"Counting pairs of cycles whose product is a permutation with restricted cycle lengths",
arXiv:2407.10024 (v1), https://arxiv.org/abs/2407.10024. Original paper copyright (c) 2024
Miklós Bóna, Boris Pittel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2407_10024/README.md.
-/

public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama

import PaperLib.Combinatorics.Young.RimHookRemoval
import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Hook-Shape Specht Characters and Maximal-Cycle Product Distributions

This module formalizes the character-theoretic and combinatorial foundations in Section 2 of
Miklós Bóna and Boris Pittel, *Counting pairs of cycles whose product is a permutation with
restricted cycle lengths* (`arXiv:2407.10024v1`):

1. **Maximal cycles and conjugacy-class Specht characters**: the set `fullCycles N` of maximal
   $N$-cycles in $S_N = \mathrm{Equiv.Perm}(\mathrm{Fin}\, N)$, its cardinality $(N - 1)!$, its
   identification as the conjugacy class of `finRotate N`, and the descent `conjClassSpechtChar`
   of the integer Specht character $\chi^\lambda$ to conjugacy classes.
2. **Frobenius / Pittel--Zagier $k$-class product distribution**: the probability
   `classTupleProductProb C s` that independent uniform elements of conjugacy classes
   $C_1, \dots, C_k$ multiply to $s$, its irreducible character expansion
   `classTupleProductProb_eq_sum_specht`, and the hook-length dimension formula
   `spechtDim_eq_factorial_div_prod_hookLength`.
3. **Hook Specht characters via Murnaghan--Nakayama**: vanishing of non-hook Specht characters on
   maximal $N$-cycles (`spechtCharValue_indiscrete_eq_zero_of_ne_hook`), hook evaluation
   `spechtCharValue_hookPartition_indiscrete`, binomial hook dimensions
   `finrank_spechtModule_hookPartition_arm`, the generating-function formula
   `spechtCharValue_hookPartition_eq_coeff` for arbitrary cycle types via `cycleTypePoly`, the
   two-cycle product distribution `twoCycleProductProb_eq_sum_arm`, and benchmark evaluations on
   $S_3$ (`twoCycleProductProb_three_one`, `twoCycleProductProb_three_of_mem_fullCycles`,
   `twoCycleProductProb_three_finRotate`, `twoCycleProductProb_three_swap`).

## Main declarations

* `Papers.arxiv_2407_10024.fullCycles`, `Papers.arxiv_2407_10024.mem_fullCycles_iff`,
  `Papers.arxiv_2407_10024.mem_fullCycles_iff_isCycle`,
  `Papers.arxiv_2407_10024.finRotate_mem_fullCycles`,
  `Papers.arxiv_2407_10024.card_fullCycles`,
  `Papers.arxiv_2407_10024.isConj_of_mem_fullCycles`,
  `Papers.arxiv_2407_10024.mem_fullCycles_iff_isConj_finRotate`: maximal $N$-cycles
  $\mathcal{C}_N$.
* `Papers.arxiv_2407_10024.conjClassSpechtChar`,
  `Papers.arxiv_2407_10024.conjClassSpechtChar_mk`,
  `Papers.arxiv_2407_10024.conjClassSpechtChar_partitionEquivConjClasses`: Specht character on
  conjugacy classes of $S_N$.
* `Papers.arxiv_2407_10024.classTupleProductProb`,
  `Papers.arxiv_2407_10024.classTupleProductProb_eq_sum_specht`,
  `Papers.arxiv_2407_10024.spechtDim_eq_factorial_div_prod_hookLength`: $k$-fold conjugacy-class
  product distribution and hook-length dimension formula.
* `Papers.arxiv_2407_10024.spechtCharValue_indiscrete_eq_zero_of_ne_hook`,
  `Papers.arxiv_2407_10024.spechtCharValue_hookPartition_indiscrete`,
  `Papers.arxiv_2407_10024.spechtChar_of_mem_fullCycles_hookPartition`,
  `Papers.arxiv_2407_10024.finrank_spechtModule_hookPartition_arm`: maximal-cycle Specht character
  values and hook Specht dimensions.
* `Papers.arxiv_2407_10024.cycleTypePoly`, `Papers.arxiv_2407_10024.permCycleTypePoly`,
  `Papers.arxiv_2407_10024.cycleTypePoly_eq_multiset_prod`,
  `Papers.arxiv_2407_10024.spechtCharValue_hookPartition_eq_coeff`,
  `Papers.arxiv_2407_10024.spechtChar_hookPartition_eq_coeff`,
  `Papers.arxiv_2407_10024.cast_spechtCharValue_hookPartition_eq_coeff`,
  `Papers.arxiv_2407_10024.cast_spechtChar_hookPartition_eq_coeff`,
  `Papers.arxiv_2407_10024.spechtCharValue_hookPartition_eq_sum_range`,
  `Papers.arxiv_2407_10024.spechtChar_hookPartition_eq_sum_range`: generating-function evaluation
  of hook-shape Specht characters on arbitrary cycle types.
* `Papers.arxiv_2407_10024.twoCycleProductProb`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_eq_classTupleProductProb`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_eq_sum_arm`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_eq_sum_arm_inv`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_eq_sum_arm_range`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_three_one`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_three_of_mem_fullCycles`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_three_finRotate`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_three_swap`: distribution of the product of two
  independent uniform maximal $N$-cycles and $S_3$ benchmarks.

## Source correspondence

* Section 2, `\eqref{1}`: `Papers.arxiv_2407_10024.classTupleProductProb`,
  `Papers.arxiv_2407_10024.classTupleProductProb_eq_sum_specht`.
* Section 2, `\eqref{2}`: `Papers.arxiv_2407_10024.spechtDim_eq_factorial_div_prod_hookLength`.
* Section 2, `\eqref{3}`: `TauCeti.spechtCharValue_eq_sum_rimHook`,
  `Papers.arxiv_2407_10024.spechtCharValue_indiscrete_eq_zero_of_ne_hook`,
  `Papers.arxiv_2407_10024.spechtCharValue_hookPartition_indiscrete`,
  `Papers.arxiv_2407_10024.spechtChar_of_mem_fullCycles_hookPartition`.
* Section 2, `\eqref{4}`: `Papers.arxiv_2407_10024.finrank_spechtModule_hookPartition_arm`.
* Section 2, `\label{lem*}` (`\eqref{5}`): `Papers.arxiv_2407_10024.cycleTypePoly`,
  `Papers.arxiv_2407_10024.permCycleTypePoly`,
  `Papers.arxiv_2407_10024.spechtCharValue_hookPartition_eq_coeff`,
  `Papers.arxiv_2407_10024.spechtChar_hookPartition_eq_coeff`,
  `Papers.arxiv_2407_10024.cast_spechtCharValue_hookPartition_eq_coeff`,
  `Papers.arxiv_2407_10024.cast_spechtChar_hookPartition_eq_coeff`,
  `Papers.arxiv_2407_10024.spechtCharValue_hookPartition_eq_sum_range`,
  `Papers.arxiv_2407_10024.spechtChar_hookPartition_eq_sum_range`.
* Section 2, `\eqref{6}`: `Papers.arxiv_2407_10024.twoCycleProductProb`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_eq_classTupleProductProb`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_eq_sum_arm`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_eq_sum_arm_inv`,
  `Papers.arxiv_2407_10024.twoCycleProductProb_eq_sum_arm_range`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10024

open PaperLib

open scoped BigOperators
open YoungDiagram (ofPartition)

/-! ### Maximal cycles $\mathcal{C}_N$ and Specht characters on conjugacy classes -/

/-- The finite set $\mathcal{C}_N$ of maximal cycles in $\mathrm{Equiv.Perm}(\mathrm{Fin}\, N)$
whose full cycle-length partition is the one-part partition $(N)$ (`Nat.Partition.indiscrete N`).
For $N \ge 2$ these are the $N$-cycles; for $N = 1$ this is $\{1\}$. -/
noncomputable def fullCycles (N : ℕ) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter fun σ ↦ σ.partition.parts = (Nat.Partition.indiscrete N).parts

/-- Definitional unfolding of `fullCycles`. -/
theorem fullCycles_def (N : ℕ) :
    fullCycles N =
      Finset.univ.filter fun σ ↦ σ.partition.parts = (Nat.Partition.indiscrete N).parts :=
  (rfl)

/-- Membership in `fullCycles N` holds iff the full cycle-length multiset of `σ` equals that of
`Nat.Partition.indiscrete N`. -/
@[simp, grind =]
theorem mem_fullCycles_iff {N : ℕ} {σ : Equiv.Perm (Fin N)} :
    σ ∈ fullCycles N ↔ σ.partition.parts = (Nat.Partition.indiscrete N).parts := by
  simp [fullCycles_def]

/-- Characterization of `fullCycles N` on bundled partitions of `Fintype.card (Fin N)`. -/
theorem mem_fullCycles_iff_partition_eq {N : ℕ} {σ : Equiv.Perm (Fin N)} :
    σ ∈ fullCycles N ↔ σ.partition = Nat.Partition.indiscrete (Fintype.card (Fin N)) := by
  rw [mem_fullCycles_iff, Nat.Partition.ext_iff,
    congrArg (fun k ↦ (Nat.Partition.indiscrete k).parts) (Fintype.card_fin N)]

/-- For $N \ge 2$, a permutation $\sigma \in S_N$ belongs to `fullCycles N` if and only if
$\sigma$ is a single cycle whose support has cardinality $N$. -/
theorem mem_fullCycles_iff_isCycle {N : ℕ} (hN : 2 ≤ N) {σ : Equiv.Perm (Fin N)} :
    σ ∈ fullCycles N ↔ σ.IsCycle ∧ σ.support.card = N := by
  rw [mem_fullCycles_iff, Nat.Partition.indiscrete_parts (by omega : N ≠ 0)]
  constructor
  · intro hparts
    have hcyc : σ.cycleType = {N} := by
      rw [← Equiv.Perm.filter_parts_partition_eq_cycleType, hparts]
      simp [hN]
    refine ⟨Equiv.Perm.card_cycleType_eq_one.mp (by simp [hcyc]), ?_⟩
    rw [← Equiv.Perm.sum_cycleType, hcyc, Multiset.sum_singleton]
  · rintro ⟨hisc, hcard⟩
    rw [Equiv.Perm.parts_partition_of_isCycle hisc, hcard, Fintype.card_fin, Nat.sub_self,
      Multiset.replicate_zero]
    rfl

/-- For $N \ge 1$, the standard cyclic rotation `finRotate N` is a maximal $N$-cycle in
`fullCycles N`. -/
theorem finRotate_mem_fullCycles {N : ℕ} (hN : 1 ≤ N) : finRotate N ∈ fullCycles N := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · rw [mem_fullCycles_iff, Subsingleton.elim (finRotate 1) 1, Equiv.Perm.parts_partition_one,
      Fintype.card_fin, Nat.Partition.indiscrete_parts one_ne_zero]
    rfl
  · rw [mem_fullCycles_iff_isCycle hN2]
    refine ⟨isCycle_finRotate_of_le hN2, ?_⟩
    rw [support_finRotate_of_le hN2, Finset.card_fin]

/-- For $N \ge 1$, there are $(N - 1)!$ maximal $N$-cycles in $S_N$. -/
theorem card_fullCycles {N : ℕ} (hN : 1 ≤ N) : (fullCycles N).card = (N - 1).factorial := by
  have h := TauCeti.card_partition_parts_div_zPart_fin N (Nat.Partition.indiscrete N)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    TauCeti.zPart_indiscrete (Nat.one_le_iff_ne_zero.mp hN)] at h
  rw [fullCycles_def, h]
  exact Nat.div_eq_of_eq_mul_left hN
    (by rw [mul_comm, Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.mp hN)])

/-- Any two permutations in `fullCycles N` are conjugate in $S_N$. -/
theorem isConj_of_mem_fullCycles {N : ℕ} {σ τ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ fullCycles N) (hτ : τ ∈ fullCycles N) : IsConj σ τ := by
  rw [mem_fullCycles_iff_partition_eq] at hσ hτ
  exact Equiv.Perm.partition_eq_of_isConj.mpr (hσ.trans hτ.symm)

/-- For $N \ge 1$, a permutation belongs to `fullCycles N` if and only if it is conjugate to
`finRotate N`. -/
theorem mem_fullCycles_iff_isConj_finRotate {N : ℕ} (hN : 1 ≤ N) {σ : Equiv.Perm (Fin N)} :
    σ ∈ fullCycles N ↔ IsConj σ (finRotate N) := by
  refine ⟨fun hσ ↦ isConj_of_mem_fullCycles hσ (finRotate_mem_fullCycles hN), fun hconj ↦ ?_⟩
  rw [mem_fullCycles_iff_partition_eq]
  exact (Equiv.Perm.partition_eq_of_isConj.mp hconj).trans
    (mem_fullCycles_iff_partition_eq.mp (finRotate_mem_fullCycles hN))

/-- The conjugacy class of `finRotate N` coincides with `partitionEquivConjClasses N (indiscrete N)`
for $N \ge 1$. -/
theorem mk_finRotate_eq_partitionEquivConjClasses_indiscrete {N : ℕ} (hN : 1 ≤ N) :
    ConjClasses.mk (finRotate N) =
      TauCeti.partitionEquivConjClasses N (Nat.Partition.indiscrete N) := by
  apply (TauCeti.partitionEquivConjClasses N).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Nat.Partition.ext
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk]
  exact mem_fullCycles_iff.mp (finRotate_mem_fullCycles hN)

/-- Value $\chi^\lambda(C) \in \mathbb{Z}$ of the Specht character of shape $\lambda \vdash N$ on a
conjugacy class $C$ of $S_N$, lifted from `TauCeti.spechtChar` via `Quotient.liftOn`. -/
noncomputable def conjClassSpechtChar {N : ℕ} (lam : N.Partition)
    (C : ConjClasses (Equiv.Perm (Fin N))) : ℤ :=
  Quotient.liftOn C (TauCeti.spechtChar lam) fun _ _ h ↦ TauCeti.spechtChar_eq_of_isConj lam h

/-- Definitional unfolding of `conjClassSpechtChar`. -/
theorem conjClassSpechtChar_def {N : ℕ} (lam : N.Partition)
    (C : ConjClasses (Equiv.Perm (Fin N))) :
    conjClassSpechtChar lam C =
      Quotient.liftOn C (TauCeti.spechtChar lam)
        (fun _ _ h ↦ TauCeti.spechtChar_eq_of_isConj lam h) :=
  (rfl)

/-- Evaluating `conjClassSpechtChar lam` on `ConjClasses.mk g` gives `TauCeti.spechtChar lam g`. -/
@[simp, grind =]
theorem conjClassSpechtChar_mk {N : ℕ} (lam : N.Partition) (g : Equiv.Perm (Fin N)) :
    conjClassSpechtChar lam (ConjClasses.mk g) = TauCeti.spechtChar lam g :=
  (rfl)

/-- Evaluating `conjClassSpechtChar lam` on the conjugacy class indexed by $\rho \vdash N$ gives
`TauCeti.spechtCharValue lam ρ`. -/
@[simp, grind =]
theorem conjClassSpechtChar_partitionEquivConjClasses {N : ℕ} (lam ρ : N.Partition) :
    conjClassSpechtChar lam (TauCeti.partitionEquivConjClasses N ρ) =
      TauCeti.spechtCharValue lam ρ := by
  obtain ⟨g, hg⟩ := ConjClasses.exists_rep (TauCeti.partitionEquivConjClasses N ρ)
  rw [← hg, conjClassSpechtChar_mk, ← TauCeti.spechtCharValue_eq_spechtChar lam ρ hg]

/-! ### Frobenius / Pittel--Zagier $k$-class product formula and hook-length formula -/

private theorem monoidAlgebra_eq_sum_coeff {G : Type*} [Fintype G]
    (u : MonoidAlgebra ℚ G) :
    u = ∑ g : G, u.coeff g • MonoidAlgebra.single g (1 : ℚ) := by
  classical
  ext σ
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single σ]
  · simp
  · exact fun τ _ hτ ↦ by simp [hτ]
  · exact fun hσ ↦ False.elim (hσ (Finset.mem_univ σ))

private theorem coeff_mul_monoidAlgebra {G : Type*} [Group G] [Fintype G]
    (a b : MonoidAlgebra ℚ G) (s : G) :
    (a * b).coeff s = ∑ g : G, a.coeff g * b.coeff (g⁻¹ * s) := by
  classical
  conv_lhs => rw [monoidAlgebra_eq_sum_coeff a, monoidAlgebra_eq_sum_coeff b]
  rw [Finset.sum_mul, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_single (g⁻¹ * s)]
  · rw [smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
      mul_inv_cancel_left, smul_smul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro h _ hh
    rw [smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, smul_smul,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne]
    intro heq
    exact hh (eq_inv_mul_iff_mul_eq.mpr heq.symm)
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

private theorem coeff_list_ofFn_prod {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (u : Fin k → MonoidAlgebra ℚ G) (s : G) :
    ((List.ofFn u).prod).coeff s =
      ∑ σ : Fin k → G, if (List.ofFn σ).prod = s then ∏ j : Fin k, (u j).coeff (σ j) else 0 := by
  induction k generalizing s with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, Fintype.sum_unique]
    simp [eq_comm]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, coeff_mul_monoidAlgebra]
    simp_rw [ih, Finset.mul_sum, mul_ite, mul_zero]
    rw [← Fintype.sum_prod_type',
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) ↦ G))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hprod : ((List.ofFn ((Fin.consEquiv (fun _ : Fin (k + 1) ↦ G)) p)).prod = s) ↔
        (List.ofFn p.2).prod = p.1⁻¹ * s := by
      change (List.ofFn (Fin.cons (α := fun _ ↦ G) p.1 p.2)).prod = s ↔ _
      rw [List.ofFn_succ, Fin.cons_zero]
      have htail : (fun i : Fin k ↦ Fin.cons (α := fun _ ↦ G) p.1 p.2 i.succ) = p.2 := by
        ext i; simp
      rw [htail, List.prod_cons, eq_inv_mul_iff_mul_eq]
    by_cases h1 : (List.ofFn p.2).prod = p.1⁻¹ * s
    · rw [ite_eq_left h1, ite_eq_left (hprod.mpr h1), Fin.prod_univ_succ]; simp
    · rw [ite_eq_right h1, ite_eq_right (mt hprod.mp h1)]

private theorem mul_spechtCentralIdempotent_of_asAlgebraHom_eq_smul {N : ℕ} (lam : N.Partition)
    (u : MonoidAlgebra ℚ (Equiv.Perm (Fin N))) (α : ℚ)
    (hu : Representation.asAlgebraHom (TauCeti.spechtModule (R := ℚ) lam).ρ u =
      α • LinearMap.id) :
    u * TauCeti.spechtCentralIdempotent ℚ lam = α • TauCeti.spechtCentralIdempotent ℚ lam := by
  let ρ : Representation ℚ (Equiv.Perm (Fin N)) (TauCeti.spechtModule (R := ℚ) lam) :=
    (TauCeti.spechtModule (R := ℚ) lam).ρ
  rw [TauCeti.spechtCentralIdempotent_def ℚ lam, Algebra.algebraMap_self, RingHom.id_apply,
    mul_smul_comm, smul_comm]
  congr 1
  have hlhs : u * ∑ h : Equiv.Perm (Fin N),
        (TauCeti.spechtChar lam h : ℚ) • MonoidAlgebra.single h (1 : ℚ) =
      ∑ τ : Equiv.Perm (Fin N),
        (∑ g : Equiv.Perm (Fin N),
          u.coeff g * LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) lam) (ρ g ∘ₗ ρ τ⁻¹)) •
          MonoidAlgebra.single τ 1 := by
    conv_lhs => rw [monoidAlgebra_eq_sum_coeff u]
    rw [Finset.sum_mul]
    have hinner : ∀ g : Equiv.Perm (Fin N),
        (u.coeff g • MonoidAlgebra.single g (1 : ℚ)) *
          ∑ h : Equiv.Perm (Fin N),
            (TauCeti.spechtChar lam h : ℚ) • MonoidAlgebra.single h 1 =
        ∑ τ : Equiv.Perm (Fin N),
          (u.coeff g * LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) lam) (ρ g ∘ₗ ρ τ⁻¹)) •
            MonoidAlgebra.single τ 1 := fun g ↦ by
      rw [Finset.mul_sum]
      refine (Equiv.sum_comp (Equiv.mulLeft g⁻¹)
        (fun h ↦ (u.coeff g • MonoidAlgebra.single g (1 : ℚ)) *
          ((TauCeti.spechtChar lam h : ℚ) • MonoidAlgebra.single h 1))).symm.trans
        (Finset.sum_congr rfl fun τ _ ↦ ?_)
      change (u.coeff g • MonoidAlgebra.single g (1 : ℚ)) *
          ((TauCeti.spechtChar lam (g⁻¹ * τ) : ℚ) • MonoidAlgebra.single (g⁻¹ * τ) 1) = _
      rw [smul_mul_assoc, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
        mul_inv_cancel_left, smul_smul]
      congr 1
      have hinv : TauCeti.spechtChar lam (g⁻¹ * τ) = TauCeti.spechtChar lam (g * τ⁻¹) := by
        rw [← TauCeti.spechtChar_inv, mul_inv_rev, inv_inv]
        simpa [mul_assoc] using (TauCeti.spechtChar_conj lam (τ⁻¹ * g) τ).symm
      rw [hinv, TauCeti.spechtChar_cast, ← Module.End.mul_eq_comp, ← map_mul]
      rfl
    simp_rw [hinner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_smul.symm
  rw [hlhs, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [smul_smul]
  congr 1
  have htr : ∑ g : Equiv.Perm (Fin N),
        u.coeff g * LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) lam) (ρ g ∘ₗ ρ τ⁻¹) =
      LinearMap.trace ℚ (TauCeti.spechtModule (R := ℚ) lam) (ρ.asAlgebraHom u ∘ₗ ρ τ⁻¹) := by
    rw [Representation.asAlgebraHom_eq_sum, ← Module.End.mul_eq_comp, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [smul_mul_assoc, Module.End.mul_eq_comp, map_smul, smul_eq_mul]
  rw [htr, hu, LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul,
    ← TauCeti.spechtChar_inv lam τ, TauCeti.spechtChar_cast]
  rfl

private theorem classSum_mul_spechtCentralIdempotent {N : ℕ} (lam : N.Partition)
    (C₀ : ConjClasses (Equiv.Perm (Fin N))) :
    TauCeti.classSum ℚ C₀ * TauCeti.spechtCentralIdempotent ℚ lam =
      ((Nat.card C₀.carrier : ℚ) * (conjClassSpechtChar lam C₀ : ℚ) /
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ)) •
        TauCeti.spechtCentralIdempotent ℚ lam := by
  let V := TauCeti.spechtModule (R := ℚ) lam
  let ρ : Representation ℚ (Equiv.Perm (Fin N)) V := V.ρ
  let f : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := ρ.asAlgebraHom (TauCeti.classSum ℚ C₀)
      isIntertwining' g := by
        have h := congrArg ρ.asAlgebraHom (TauCeti.classSum_commutes (k := ℚ) C₀ g)
        simpa only [map_mul, Module.End.mul_eq_comp, MonoidAlgebra.of_apply,
          Representation.asAlgebraHom_single_one] using h }
  obtain ⟨α, hα⟩ := (TauCeti.algebraMap_intertwiningMap_spechtModule_bijective lam).surjective f
  have hT : ρ.asAlgebraHom (TauCeti.classSum ℚ C₀) = α • LinearMap.id := LinearMap.ext fun v ↦ by
    have hv := DFunLike.congr_fun hα v
    change α • v = ρ.asAlgebraHom (TauCeti.classSum ℚ C₀) v at hv
    simpa only [LinearMap.smul_apply, LinearMap.id_apply] using hv.symm
  have htr1 : LinearMap.trace ℚ V (ρ.asAlgebraHom (TauCeti.classSum ℚ C₀)) =
      α * (Module.finrank ℚ V : ℚ) := by
    rw [hT, map_smul, LinearMap.trace_id, smul_eq_mul]
  have htr2 : LinearMap.trace ℚ V (ρ.asAlgebraHom (TauCeti.classSum ℚ C₀)) =
      (Nat.card C₀.carrier : ℚ) * (conjClassSpechtChar lam C₀ : ℚ) := by
    rw [TauCeti.classSum_eq_sum, map_sum, map_sum]
    have hterm : ∀ x : C₀.carrier,
        LinearMap.trace ℚ V (ρ.asAlgebraHom (MonoidAlgebra.of ℚ (Equiv.Perm (Fin N)) x.1)) =
          (conjClassSpechtChar lam C₀ : ℚ) := fun x ↦ by
      rw [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one]
      have hcast : LinearMap.trace ℚ V (ρ x.1) = (TauCeti.spechtChar lam x.1 : ℚ) :=
        (TauCeti.spechtChar_cast lam x.1).symm
      rw [hcast, ← conjClassSpechtChar_mk, ConjClasses.mem_carrier_iff_mk_eq.mp x.2]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  have hfpos : (Module.finrank ℚ V : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos lam).ne'
  have hα_val : α = (Nat.card C₀.carrier : ℚ) * (conjClassSpechtChar lam C₀ : ℚ) /
      (Module.finrank ℚ V : ℚ) := by
    rw [eq_div_iff hfpos, ← htr1, htr2]
  rw [← hα_val]
  exact mul_spechtCentralIdempotent_of_asAlgebraHom_eq_smul lam _ α hT

private theorem list_prod_classSum_mul_spechtCentralIdempotent {N : ℕ} (lam : N.Partition)
    (cs : List (ConjClasses (Equiv.Perm (Fin N)))) :
    (cs.map (TauCeti.classSum ℚ)).prod * TauCeti.spechtCentralIdempotent ℚ lam =
      (cs.map fun C₀ ↦
        (Nat.card C₀.carrier : ℚ) * (conjClassSpechtChar lam C₀ : ℚ) /
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ)).prod •
        TauCeti.spechtCentralIdempotent ℚ lam := by
  induction cs with
  | nil => simp
  | cons C₀ tail ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_assoc, ih,
      mul_smul_comm, classSum_mul_spechtCentralIdempotent, smul_smul, mul_comm]

/-- Probability $P_\sigma(s) \in \mathbb{Q}$ that independent uniform random elements
$\sigma_1 \in C_1, \dots, \sigma_k \in C_k$ of conjugacy classes in $S_N$ satisfy
$\sigma_1 \cdots \sigma_k = s$. -/
noncomputable def classTupleProductProb {N k : ℕ}
    (C : Fin k → ConjClasses (Equiv.Perm (Fin N))) (s : Equiv.Perm (Fin N)) : ℚ :=
  ((Finset.univ.filter fun σ : Fin k → Equiv.Perm (Fin N) ↦
      (∀ j, ConjClasses.mk (σ j) = C j) ∧ (List.ofFn σ).prod = s).card : ℚ) /
    ∏ j : Fin k, (Nat.card (C j).carrier : ℚ)

/-- Definitional unfolding of `classTupleProductProb`. -/
theorem classTupleProductProb_def {N k : ℕ}
    (C : Fin k → ConjClasses (Equiv.Perm (Fin N))) (s : Equiv.Perm (Fin N)) :
    classTupleProductProb C s =
      ((Finset.univ.filter fun σ : Fin k → Equiv.Perm (Fin N) ↦
          (∀ j, ConjClasses.mk (σ j) = C j) ∧ (List.ofFn σ).prod = s).card : ℚ) /
        ∏ j : Fin k, (Nat.card (C j).carrier : ℚ) :=
  (rfl)

/-- Irreducible Specht character expansion for the product distribution of $k$ independent
uniform conjugacy-class elements in $S_N$:
$$P_\sigma(s) = \frac{1}{N!} \sum_{\lambda \vdash N} (f^\lambda)^{1 - k} \chi^\lambda(s)
  \prod_{j = 1}^k \chi^\lambda(C_j).$$ -/
theorem classTupleProductProb_eq_sum_specht {N k : ℕ}
    (C : Fin k → ConjClasses (Equiv.Perm (Fin N))) (s : Equiv.Perm (Fin N)) :
    classTupleProductProb C s =
      (1 / (N.factorial : ℚ)) * ∑ lam : N.Partition,
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) ^ (1 - (k : ℤ)) *
          (TauCeti.spechtChar lam s : ℚ) *
          ∏ j : Fin k, (conjClassSpechtChar lam (C j) : ℚ) := by
  set L : MonoidAlgebra ℚ (Equiv.Perm (Fin N)) :=
    (List.ofFn fun j : Fin k ↦ TauCeti.classSum ℚ (C j)).prod
  have hL_card : L.coeff s =
      ((Finset.univ.filter fun σ : Fin k → Equiv.Perm (Fin N) ↦
          (∀ j, ConjClasses.mk (σ j) = C j) ∧ (List.ofFn σ).prod = s).card : ℚ) := by
    rw [coeff_list_ofFn_prod]
    have hboole : ∀ σ : Fin k → Equiv.Perm (Fin N),
        (∏ j : Fin k, (TauCeti.classSum ℚ (C j)).coeff (σ j)) =
          if ∀ j, ConjClasses.mk (σ j) = C j then (1 : ℚ) else 0 := fun σ ↦ by
      simp_rw [TauCeti.classSum_coeff]
      by_cases hall : ∀ j, ConjClasses.mk (σ j) = C j
      · rw [ite_eq_left hall]
        exact Finset.prod_eq_one fun j _ ↦ ite_eq_left (hall j)
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)
    simp_rw [hboole]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases h1 : ∀ j, ConjClasses.mk (σ j) = C j <;>
      by_cases h2 : (List.ofFn σ).prod = s <;> simp [h1, h2]
  have hL_specht : L = ∑ lam : N.Partition,
      (∏ j : Fin k,
        ((Nat.card (C j).carrier : ℚ) * (conjClassSpechtChar lam (C j) : ℚ) /
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ))) •
        TauCeti.spechtCentralIdempotent ℚ lam := by
    calc L = L * 1 := (mul_one L).symm
      _ = L * ∑ lam : N.Partition, TauCeti.spechtCentralIdempotent ℚ lam := by
            rw [TauCeti.sum_spechtCentralIdempotent ℚ N]
      _ = ∑ lam : N.Partition, L * TauCeti.spechtCentralIdempotent ℚ lam := Finset.mul_sum _ _ _
      _ = _ := by
            refine Finset.sum_congr rfl fun lam _ ↦ ?_
            have h := list_prod_classSum_mul_spechtCentralIdempotent lam (List.ofFn C)
            simpa only [L, List.map_ofFn, Function.comp_def, List.prod_ofFn] using h
  have hL_coeff : L.coeff s = (∏ j : Fin k, (Nat.card (C j).carrier : ℚ)) *
      ((1 / (N.factorial : ℚ)) * ∑ lam : N.Partition,
        (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) ^ (1 - (k : ℤ)) *
          (TauCeti.spechtChar lam s : ℚ) *
          ∏ j : Fin k, (conjClassSpechtChar lam (C j) : ℚ)) := by
    rw [hL_specht, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [MonoidAlgebra.coeff_smul_apply, smul_eq_mul, TauCeti.spechtCentralIdempotent_coeff,
      Algebra.algebraMap_self, RingHom.id_apply, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin]
    set f := (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ)
    have hf : f ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos lam).ne'
    have hzpow : f ^ (1 - (k : ℤ)) = f / f ^ k := by
      rw [zpow_sub₀ hf, zpow_one, zpow_natCast]
    rw [hzpow]
    ring
  have hden : (∏ j : Fin k, (Nat.card (C j).carrier : ℚ)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (ConjClasses.card_carrier_pos (C j))).ne'
  rw [classTupleProductProb_def, ← hL_card, hL_coeff, mul_div_cancel_left₀ _ hden]

/-- Hook-length formula over $\mathbb{Q}$ for the dimension $f(\lambda)$ of the rational Specht
module $S^\lambda$:
$$f(\lambda) = \frac{N!}{\prod_{c \in \lambda} h_c}.$$ -/
theorem spechtDim_eq_factorial_div_prod_hookLength {N : ℕ} (lam : N.Partition) :
    (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) =
      (N.factorial : ℚ) /
        ∏ c ∈ (ofPartition lam).cells, ((ofPartition lam).hookLength c : ℚ) :=
  TauCeti.cast_finrank_spechtModule_eq_factorial_div_prod_hookLength lam

/-! ### Murnaghan--Nakayama on maximal cycles and hook dimensions -/

private theorem parts_zero_partition (τ : (0 : ℕ).Partition) : τ.parts = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have hpos := τ.parts_pos hx
  have hle := Nat.Partition.le_of_mem_parts hx
  omega

private theorem zero_partition_eq_indiscrete (τ : (0 : ℕ).Partition) :
    τ = Nat.Partition.indiscrete 0 :=
  Nat.Partition.ext ((parts_zero_partition τ).trans (parts_zero_partition _).symm)

private theorem ofPartition_zero (τ : (0 : ℕ).Partition) : ofPartition τ = ⊥ := by
  ext c
  simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
  intro hc
  have hcard : (ofPartition τ).card = 0 := YoungDiagram.card_ofPartition τ
  have hpos : 0 < (ofPartition τ).card :=
    Finset.card_pos.mpr ⟨c, (YoungDiagram.mem_cells _).mpr hc⟩
  omega

private theorem eq_hookPartition_of_isRimHook_bot {N : ℕ} (hN : 1 ≤ N) (lam : N.Partition)
    (hrim : (ofPartition lam).IsRimHook ⊥) :
    ∃ i < N, lam = Nat.Partition.hookPartition N i := by
  set D := ofPartition lam
  have hDcard : D.card = N := YoungDiagram.card_ofPartition lam
  have hcol_pos : 0 < D.colLen 0 := by
    by_contra h0
    have hcard0 : D.card = 0 := by
      rw [YoungDiagram.card_eq_sum_range_rowLen D (not_lt.mp h0),
        Finset.range_zero, Finset.sum_empty]
    omega
  have h00 : (0, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr hcol_pos
  have hrow_pos : 0 < D.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp h00
  have h0_rows : 0 ∈ D.rimHookRows ⊥ := by
    rw [YoungDiagram.mem_rimHookRows, YoungDiagram.rowLen_bot]
    exact hrow_pos
  have hmin : (D.rimHookRows ⊥).min' hrim.rimHookRows_nonempty = 0 :=
    Nat.eq_zero_of_le_zero (Finset.min'_le _ _ h0_rows)
  have htop : (YoungDiagram.rimHookTopLeftCell hrim : ℕ × ℕ) = (0, 0) := by
    rw [YoungDiagram.rimHookTopLeftCell_coe, hmin, YoungDiagram.rowLen_bot]
  have hrem : D.removeRimHook (0, 0) = ⊥ := by
    have h := YoungDiagram.removeRimHook_rimHookTopLeftCell hrim
    rwa [htop] at h
  have hsum_le := YoungDiagram.rowLen_zero_add_colLen_zero_le D
  set i := D.colLen 0 - 1
  have hiN : i < N := by omega
  refine ⟨i, hiN, ?_⟩
  have hrows_pos : ∀ r : ℕ, 1 ≤ r →
      D.rowLen r = (ofPartition (Nat.Partition.hookPartition N i)).rowLen r := fun r hr ↦ by
    rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hiN hr]
    by_cases hri : r ≤ i
    · rw [ite_eq_left hri]
      have hge : 1 ≤ D.rowLen r :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      have hbot := congrArg (fun E : YoungDiagram ↦ E.rowLen (r - 1)) hrem
      rw [YoungDiagram.rowLen_bot, YoungDiagram.rowLen_removeRimHook h00,
        YoungDiagram.removeRimHookRowLen_def] at hbot
      dsimp only at hbot
      rw [ite_eq_right (Nat.not_lt_zero _), ite_eq_left (by omega : r - 1 + 1 < D.colLen 0),
        show r - 1 + 1 = r by omega] at hbot
      omega
    · rw [ite_eq_right hri]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
  have hrow0 : D.rowLen 0 = (ofPartition (Nat.Partition.hookPartition N i)).rowLen 0 := by
    have h1 := YoungDiagram.card_eq_sum_range_rowLen D (by omega : D.colLen 0 ≤ i + 1)
    have h2 := YoungDiagram.card_eq_sum_range_rowLen
      (ofPartition (Nat.Partition.hookPartition N i))
      (by rw [Nat.Partition.colLen_zero_ofPartition_hookPartition hiN])
    rw [hDcard, Finset.sum_range_succ'] at h1
    rw [YoungDiagram.card_ofPartition, Finset.sum_range_succ'] at h2
    have htail : ∑ k ∈ Finset.range i, D.rowLen (k + 1) =
        ∑ k ∈ Finset.range i, (ofPartition (Nat.Partition.hookPartition N i)).rowLen (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ hrows_pos (k + 1) (Nat.succ_pos k)
    omega
  apply YoungDiagram.ofPartition_injective
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact hrow0
  · exact hrows_pos r hr

private theorem removeRimHook_zero_zero_hookPartition {N i : ℕ} (hi : i < N) :
    (ofPartition (Nat.Partition.hookPartition N i)).removeRimHook (0, 0) = ⊥ := by
  set μ := ofPartition (Nat.Partition.hookPartition N i)
  have h00 : (0, 0) ∈ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen, Nat.Partition.rowLen_ofPartition_hookPartition_zero hi]
    omega
  have hcol0 : μ.colLen 0 = i + 1 := Nat.Partition.colLen_zero_ofPartition_hookPartition hi
  refine YoungDiagram.rowLen_injective (funext fun r ↦ ?_)
  rw [YoungDiagram.rowLen_removeRimHook h00, YoungDiagram.removeRimHookRowLen_def,
    YoungDiagram.rowLen_bot]
  dsimp only
  rw [hcol0, ite_eq_right (Nat.not_lt_zero _)]
  by_cases hr1 : r + 1 < i + 1
  · rw [ite_eq_left hr1,
      Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi (Nat.succ_pos r),
      ite_eq_left (by omega)]
  · rw [ite_eq_right hr1]
    by_cases hr2 : r + 1 = i + 1
    · rw [ite_eq_left hr2]
    · rw [ite_eq_right hr2,
        Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi (by omega),
        ite_eq_right (by omega)]

/-- On the conjugacy class of maximal $N$-cycles ($N \ge 1$), the Specht character $\chi^\lambda$
vanishes unless $\lambda$ is a single-hook partition `(N - i, 1^i)` with $0 \le i < N$. -/
theorem spechtCharValue_indiscrete_eq_zero_of_ne_hook {N : ℕ} (hN : 1 ≤ N) (lam : N.Partition)
    (h : ∀ i < N, lam ≠ Nat.Partition.hookPartition N i) :
    TauCeti.spechtCharValue lam (Nat.Partition.indiscrete N) = 0 := by
  classical
  have hparts : (Nat.Partition.indiscrete N).parts =
      N ::ₘ (Nat.Partition.indiscrete 0).parts := by
    rw [Nat.Partition.indiscrete_parts (by omega : N ≠ 0), parts_zero_partition]
    rfl
  rw [TauCeti.spechtCharValue_eq_sum_rimHook lam (Nat.Partition.indiscrete N)
    (Nat.Partition.indiscrete 0) hparts]
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  have hrim : (ofPartition lam).IsRimHook ⊥ := by
    have hmem := (Finset.mem_filter.mp hτ).2
    rwa [ofPartition_zero τ] at hmem
  obtain ⟨i, hiN, rfl⟩ := eq_hookPartition_of_isRimHook_bot hN lam hrim
  exact False.elim (h i hiN rfl)

/-- On the conjugacy class of maximal $N$-cycles, the Specht character of the hook partition
`(N - i, 1^i)` ($i < N$) equals $(-1)^i$. -/
theorem spechtCharValue_hookPartition_indiscrete {N i : ℕ} (hi : i < N) :
    TauCeti.spechtCharValue (Nat.Partition.hookPartition N i) (Nat.Partition.indiscrete N) =
      (-1) ^ i := by
  classical
  have hparts : (Nat.Partition.indiscrete N).parts =
      N ::ₘ (Nat.Partition.indiscrete 0).parts := by
    rw [Nat.Partition.indiscrete_parts (by omega : N ≠ 0), parts_zero_partition]
    rfl
  rw [TauCeti.spechtCharValue_eq_sum_rimHook _ _ (Nat.Partition.indiscrete 0) hparts]
  set μ := ofPartition (Nat.Partition.hookPartition N i)
  have h00 : (0, 0) ∈ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen, Nat.Partition.rowLen_ofPartition_hookPartition_zero hi]
    omega
  have hrem : μ.removeRimHook (0, 0) = ⊥ := removeRimHook_zero_zero_hookPartition hi
  have hrim : μ.IsRimHook (ofPartition (Nat.Partition.indiscrete 0)) := by
    rw [ofPartition_zero]
    exact hrem ▸ YoungDiagram.isRimHook_removeRimHook h00
  rw [Finset.sum_eq_single (Nat.Partition.indiscrete 0)]
  · rw [TauCeti.spechtCharValue_indiscrete, mul_one, ofPartition_zero, ← hrem,
      YoungDiagram.rimHookHeight_removeRimHook h00, YoungDiagram.legLength_def]
    dsimp only
    rw [Nat.Partition.colLen_zero_ofPartition_hookPartition hi, Nat.sub_zero, Nat.add_sub_cancel]
  · exact fun τ _ hne ↦ False.elim (hne (zero_partition_eq_indiscrete τ))
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrim⟩))

/-- For $1 \le \mathrm{arm} \le N$ and every maximal $N$-cycle $g \in \mathcal{C}_N$, the hook
Specht character of arm length $\mathrm{arm}$ (leg length $\lambda^1 = N + 1 - \mathrm{arm}$,
$i = N - \mathrm{arm}$) evaluates to $(-1)^{N - \mathrm{arm}}$. -/
theorem spechtChar_of_mem_fullCycles_hookPartition {N arm : ℕ} (h1 : 1 ≤ arm) (hN : arm ≤ N)
    {g : Equiv.Perm (Fin N)} (hg : g ∈ fullCycles N) :
    TauCeti.spechtChar (Nat.Partition.hookPartition N (N - arm)) g = (-1) ^ (N - arm) := by
  rw [TauCeti.spechtChar_eq_value]
  have hpart : (TauCeti.partitionEquivConjClasses N).symm (ConjClasses.mk g) =
      Nat.Partition.indiscrete N := by
    apply Nat.Partition.ext
    rw [TauCeti.parts_partitionEquivConjClasses_symm_mk]
    exact mem_fullCycles_iff.mp hg
  rw [hpart, spechtCharValue_hookPartition_indiscrete (by omega : N - arm < N)]

/-- Dimension of the rational Specht module of the hook partition $\lambda^*$ of $N$ with arm
length $\lambda_1 = \mathrm{arm}$ ($1 \le \mathrm{arm} \le N$):
$$f(\lambda^*) = \binom{N - 1}{\mathrm{arm} - 1}.$$ -/
theorem finrank_spechtModule_hookPartition_arm {N arm : ℕ} (h1 : 1 ≤ arm) (hN : arm ≤ N) :
    Module.finrank ℚ
        (TauCeti.spechtModule (R := ℚ) (Nat.Partition.hookPartition N (N - arm))) =
      (N - 1).choose (arm - 1) := by
  rw [PaperLib.RepresentationTheory.Symmetric.finrank_spechtModule_hookPartition
      (by omega : N - arm < N),
    show N - arm = (N - 1) - (arm - 1) by omega, Nat.choose_symm (by omega : arm - 1 ≤ N - 1)]

/-! ### Cycle-type polynomials and hook-character generating function -/

/-- Cycle-type polynomial $\prod_{r = 1}^N (X^r - 1)^{\nu_r} \in \mathbb{Z}[X]$ attached to a
partition $\rho \vdash N$, where $\nu_r = \mathrm{partMultiplicity}\, \rho\, r$ is the number of
parts of $\rho$ equal to $r$. -/
noncomputable def cycleTypePoly {N : ℕ} (ρ : N.Partition) : Polynomial ℤ :=
  ∏ r ∈ Finset.Icc 1 N, (Polynomial.X ^ r - 1) ^ TauCeti.partMultiplicity ρ r

/-- Definitional unfolding of `cycleTypePoly`. -/
theorem cycleTypePoly_def {N : ℕ} (ρ : N.Partition) :
    cycleTypePoly ρ =
      ∏ r ∈ Finset.Icc 1 N, (Polynomial.X ^ r - 1) ^ TauCeti.partMultiplicity ρ r :=
  (rfl)

/-- Cycle-type polynomial $\prod_{r \ge 1} (X^r - 1)^{\nu_r(s)} \in \mathbb{Z}[X]$ of a
permutation $s \in S_N$, where $\nu_r(s)$ counts $r$-cycles of $s$ (including fixed points at
$r = 1$). -/
noncomputable def permCycleTypePoly {N : ℕ} (s : Equiv.Perm (Fin N)) : Polynomial ℤ :=
  cycleTypePoly s.partition

/-- Definitional unfolding of `permCycleTypePoly`. -/
theorem permCycleTypePoly_def {N : ℕ} (s : Equiv.Perm (Fin N)) :
    permCycleTypePoly s = cycleTypePoly s.partition :=
  (rfl)

/-- `cycleTypePoly ρ` equals the multiset product $\prod_{r \in \rho.\mathrm{parts}} (X^r - 1)$. -/
theorem cycleTypePoly_eq_multiset_prod {N : ℕ} (ρ : N.Partition) :
    cycleTypePoly ρ = (ρ.parts.map fun r : ℕ ↦ (Polynomial.X ^ r - 1 : Polynomial ℤ)).prod := by
  rw [cycleTypePoly_def, Finset.prod_multiset_map_count]
  have hsub : ρ.parts.toFinset ⊆ Finset.Icc 1 N := fun r hr ↦ by
    have hmem := Multiset.mem_toFinset.mp hr
    exact Finset.mem_Icc.mpr ⟨ρ.parts_pos hmem, Nat.Partition.le_of_mem_parts hmem⟩
  symm
  refine (Finset.prod_subset hsub fun r _ hnot ↦ ?_).trans
    (Finset.prod_congr rfl fun r _ ↦ by rw [TauCeti.partMultiplicity_eq_count])
  rw [Multiset.count_eq_zero_of_notMem (by simpa using hnot), pow_zero]

private theorem cycleTypePoly_partitionEquivConjClasses_symm_mk {N : ℕ}
    (s : Equiv.Perm (Fin N)) :
    cycleTypePoly ((TauCeti.partitionEquivConjClasses N).symm (ConjClasses.mk s)) =
      permCycleTypePoly s := by
  rw [permCycleTypePoly_def, cycleTypePoly_eq_multiset_prod, cycleTypePoly_eq_multiset_prod,
    TauCeti.parts_partitionEquivConjClasses_symm_mk]

private theorem natDegree_multiset_prod_X_pow_sub_one (M : Multiset ℕ) :
    ((M.map fun r : ℕ ↦ (Polynomial.X ^ r - 1 : Polynomial ℤ)).prod).natDegree ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons r M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ?_ ih)
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

private theorem eval_one_cycleTypePoly_of_pos {m : ℕ} (hm : 1 ≤ m) (ν : m.Partition) :
    (cycleTypePoly ν).eval 1 = 0 := by
  have hne : ν.parts ≠ 0 := by
    intro h0
    have hsum := ν.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  rw [cycleTypePoly_eq_multiset_prod, ← Polynomial.coe_evalRingHom, map_multiset_prod]
  apply Multiset.prod_eq_zero
  rw [Multiset.mem_map]
  exact ⟨Polynomial.X ^ r - 1, Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩

private theorem colLen_ofPartition_hookPartition_of_pos {d i c : ℕ} (hi : i < d) (hc1 : 1 ≤ c)
    (hc : c < d - i) :
    (ofPartition (Nat.Partition.hookPartition d i)).colLen c = 1 := by
  set μ := ofPartition (Nat.Partition.hookPartition d i)
  have hmem : (0, c) ∈ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen, Nat.Partition.rowLen_ofPartition_hookPartition_zero hi]
    exact hc
  have hnot : (1, c) ∉ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen,
      Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi le_rfl]
    split_ifs <;> omega
  have h1 : 1 ≤ μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmem
  have h2 : μ.colLen c ≤ 1 := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr hnot)
  omega

private theorem removeRimHook_hookPartition_horiz {m r i : ℕ} (hr : 1 ≤ r) (him : i < m) :
    let μ := ofPartition (Nat.Partition.hookPartition (m + r) i)
    (0, m - i) ∈ μ ∧
      μ.removeRimHook (0, m - i) = ofPartition (Nat.Partition.hookPartition m i) ∧
      μ.rimHookHeight (ofPartition (Nat.Partition.hookPartition m i)) = 0 := by
  have hi_mr : i < m + r := by omega
  set μ := ofPartition (Nat.Partition.hookPartition (m + r) i)
  have hx : (0, m - i) ∈ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen, Nat.Partition.rowLen_ofPartition_hookPartition_zero hi_mr]
    omega
  have hcol : μ.colLen (m - i) = 1 :=
    colLen_ofPartition_hookPartition_of_pos hi_mr (by omega) (by omega)
  have hrem : μ.removeRimHook (0, m - i) = ofPartition (Nat.Partition.hookPartition m i) := by
    refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
    rw [YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
    dsimp only
    rw [hcol, ite_eq_right (Nat.not_lt_zero _), ite_eq_right (by omega : ¬ k + 1 < 1)]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ite_eq_left rfl, Nat.Partition.rowLen_ofPartition_hookPartition_zero him]
    · rw [ite_eq_right (by omega : k + 1 ≠ 1),
        Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi_mr hk,
        Nat.Partition.rowLen_ofPartition_hookPartition_of_pos him hk]
  refine ⟨hx, hrem, ?_⟩
  rw [← hrem, YoungDiagram.rimHookHeight_removeRimHook hx, YoungDiagram.legLength_def]
  dsimp only
  rw [hcol]

private theorem removeRimHook_hookPartition_vert {m r i : ℕ} (hr : 1 ≤ r) (hri : r ≤ i)
    (hi_mr : i < m + r) :
    let μ := ofPartition (Nat.Partition.hookPartition (m + r) i)
    (i + 1 - r, 0) ∈ μ ∧
      μ.removeRimHook (i + 1 - r, 0) = ofPartition (Nat.Partition.hookPartition m (i - r)) ∧
      μ.rimHookHeight (ofPartition (Nat.Partition.hookPartition m (i - r))) = r - 1 := by
  have hir_m : i - r < m := by omega
  set μ := ofPartition (Nat.Partition.hookPartition (m + r) i)
  have hx : (i + 1 - r, 0) ∈ μ := by
    rw [YoungDiagram.mem_iff_lt_rowLen,
      Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi_mr (by omega),
      ite_eq_left (by omega)]
    exact Nat.zero_lt_one
  have hcol0 : μ.colLen 0 = i + 1 := Nat.Partition.colLen_zero_ofPartition_hookPartition hi_mr
  have hrem : μ.removeRimHook (i + 1 - r, 0) =
      ofPartition (Nat.Partition.hookPartition m (i - r)) := by
    refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
    rw [YoungDiagram.rowLen_removeRimHook hx, YoungDiagram.removeRimHookRowLen_def]
    dsimp only
    rw [hcol0]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ite_eq_left (by omega : 0 < i + 1 - r),
        Nat.Partition.rowLen_ofPartition_hookPartition_zero hi_mr,
        Nat.Partition.rowLen_ofPartition_hookPartition_zero hir_m]
      omega
    · rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hir_m hk]
      by_cases hk_lt : k < i + 1 - r
      · rw [ite_eq_left hk_lt, Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi_mr hk,
          ite_eq_left (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right hk_lt, ite_eq_right (by omega : ¬ k ≤ i - r)]
        by_cases hk1 : k + 1 < i + 1
        · rw [ite_eq_left hk1,
            Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi_mr (Nat.succ_pos k),
            ite_eq_left (by omega)]
        · rw [ite_eq_right hk1]
          by_cases hk2 : k + 1 = i + 1
          · rw [ite_eq_left hk2]
          · rw [ite_eq_right hk2, Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi_mr hk,
              ite_eq_right (by omega)]
  refine ⟨hx, hrem, ?_⟩
  rw [← hrem, YoungDiagram.rimHookHeight_removeRimHook hx, YoungDiagram.legLength_def]
  dsimp only
  rw [hcol0]
  omega

private theorem isRimHook_hookPartition_iff {m r i : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hi_mr : i < m + r) (τ : m.Partition) :
    (ofPartition (Nat.Partition.hookPartition (m + r) i)).IsRimHook (ofPartition τ) ↔
      (i < m ∧ τ = Nat.Partition.hookPartition m i) ∨
        (r ≤ i ∧ τ = Nat.Partition.hookPartition m (i - r)) := by
  set μ := ofPartition (Nat.Partition.hookPartition (m + r) i)
  constructor
  · intro hrim
    set x : ℕ × ℕ := (YoungDiagram.rimHookTopLeftCell hrim : ℕ × ℕ)
    have hx : x ∈ μ := (YoungDiagram.mem_cells _).mp (YoungDiagram.rimHookTopLeftCell hrim).2
    have hrem : μ.removeRimHook x = ofPartition τ :=
      YoungDiagram.removeRimHook_rimHookTopLeftCell hrim
    have hcard := YoungDiagram.card_removeRimHook_add_hookLength hx
    rw [hrem, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hcard
    have hhl : μ.hookLength x = r := by omega
    obtain ⟨row, col⟩ := x
    rcases Nat.eq_zero_or_pos row with rfl | hrow
    · rcases Nat.eq_zero_or_pos col with rfl | hcol
      · exfalso
        rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
          at hhl
        dsimp only at hhl
        rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hi_mr,
          Nat.Partition.colLen_zero_ofPartition_hookPartition hi_mr] at hhl
        omega
      · have hcol_lt : col < m + r - i := by
          have := YoungDiagram.mem_iff_lt_rowLen.mp hx
          rwa [Nat.Partition.rowLen_ofPartition_hookPartition_zero hi_mr] at this
        have hcol_len : μ.colLen col = 1 :=
          colLen_ofPartition_hookPartition_of_pos hi_mr hcol hcol_lt
        rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
          at hhl
        dsimp only at hhl
        rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero hi_mr, hcol_len] at hhl
        have him : i < m := by omega
        have hcol_eq : col = m - i := by omega
        subst hcol_eq
        left
        refine ⟨him, YoungDiagram.ofPartition_injective ?_⟩
        rw [← hrem, (removeRimHook_hookPartition_horiz hr him).2.1]
    · have hrow_mem := YoungDiagram.mem_iff_lt_rowLen.mp hx
      rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi_mr hrow] at hrow_mem
      have hri_le : row ≤ i := by by_contra hgt; rw [ite_eq_right hgt] at hrow_mem; omega
      rw [ite_eq_left hri_le] at hrow_mem
      have hcol_zero : col = 0 := by omega
      subst hcol_zero
      rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
        at hhl
      dsimp only at hhl
      rw [Nat.Partition.rowLen_ofPartition_hookPartition_of_pos hi_mr hrow, ite_eq_left hri_le,
        Nat.Partition.colLen_zero_ofPartition_hookPartition hi_mr] at hhl
      have hri : r ≤ i := by omega
      have hrow_eq : row = i + 1 - r := by omega
      subst hrow_eq
      right
      refine ⟨hri, YoungDiagram.ofPartition_injective ?_⟩
      rw [← hrem, (removeRimHook_hookPartition_vert hr hri hi_mr).2.1]
  · rintro (⟨him, rfl⟩ | ⟨hri, rfl⟩)
    · obtain ⟨hx, hrem, -⟩ := removeRimHook_hookPartition_horiz hr him
      exact hrem ▸ YoungDiagram.isRimHook_removeRimHook hx
    · obtain ⟨hx, hrem, -⟩ := removeRimHook_hookPartition_vert hr hri hi_mr
      exact hrem ▸ YoungDiagram.isRimHook_removeRimHook hx

private theorem sum_range_X_pow_sub_one_mul {r arm : ℕ} (P : Polynomial ℤ) :
    (∑ j ∈ Finset.range arm, ((Polynomial.X ^ r - 1) * P).coeff j) =
      (if r < arm then ∑ j ∈ Finset.range (arm - r), P.coeff j else 0) -
        ∑ j ∈ Finset.range arm, P.coeff j := by
  simp_rw [sub_mul, one_mul, Polynomial.coeff_sub, Finset.sum_sub_distrib]
  congr 1
  by_cases hr : r < arm
  · rw [ite_eq_left hr, show arm = r + (arm - r) by omega, Finset.sum_range_add]
    have h0 : ∑ j ∈ Finset.range r, (Polynomial.X ^ r * P).coeff j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Polynomial.coeff_X_pow_mul' P r j ▸
        ite_eq_right (by have := Finset.mem_range.mp hj; omega)
    rw [h0, zero_add, add_tsub_cancel_left]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [add_comm r k, Polynomial.coeff_X_pow_mul]
  · rw [ite_eq_right hr]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Polynomial.coeff_X_pow_mul', ite_eq_right (by have := Finset.mem_range.mp hj; omega)]

private theorem spechtCharValue_hookPartition_step {m r arm : ℕ} (hm : 1 ≤ m) (hr1 : 1 ≤ r)
    (h1 : 1 ≤ arm) (hN : arm ≤ m + r) (ρ : (m + r).Partition) (ν : m.Partition)
    (hρ_parts : ρ.parts = r ::ₘ ν.parts)
    (ih_ν : ∀ {arm' : ℕ}, 1 ≤ arm' → arm' ≤ m →
      TauCeti.spechtCharValue (Nat.Partition.hookPartition m (m - arm')) ν =
        (-1) ^ (m + 1 - arm') * ∑ j ∈ Finset.range arm', (cycleTypePoly ν).coeff j) :
    TauCeti.spechtCharValue (Nat.Partition.hookPartition (m + r) (m + r - arm)) ρ =
      (-1) ^ (m + r + 1 - arm) * ∑ j ∈ Finset.range arm, (cycleTypePoly ρ).coeff j := by
  classical
  set i := m + r - arm
  have hi_mr : i < m + r := by omega
  rw [TauCeti.spechtCharValue_eq_sum_rimHook _ ρ ν hρ_parts]
  set S₁ : Finset m.Partition := if i < m then {Nat.Partition.hookPartition m i} else ∅
  set S₂ : Finset m.Partition :=
    if r ≤ i then {Nat.Partition.hookPartition m (i - r)} else ∅
  have hfilter : Finset.univ.filter
        (fun τ : m.Partition ↦
          (ofPartition (Nat.Partition.hookPartition (m + r) i)).IsRimHook (ofPartition τ)) =
      S₁ ∪ S₂ := by
    ext τ
    rw [Finset.mem_filter, Finset.mem_union]
    simp only [Finset.mem_univ, true_and, isRimHook_hookPartition_iff hm hr1 hi_mr]
    congr! 1
    · by_cases him : i < m <;> simp [S₁, him]
    · by_cases hri : r ≤ i <;> simp [S₂, hri]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro τ hτ1 hτ2
    by_cases him : i < m <;> by_cases hri : r ≤ i
    · simp only [S₁, S₂, ite_eq_left him, ite_eq_left hri, Finset.mem_singleton] at hτ1 hτ2
      have heq := congrArg (fun p ↦ (ofPartition p).rowLen 0) (hτ1.symm.trans hτ2)
      rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero him,
        Nat.Partition.rowLen_ofPartition_hookPartition_zero (by omega : i - r < m)] at heq
      omega
    · simp [S₂, hri] at hτ2
    · simp [S₁, him] at hτ1
    · simp [S₁, him] at hτ1
  rw [hfilter, Finset.sum_union hdisj]
  have hpoly : cycleTypePoly ρ = (Polynomial.X ^ r - 1) * cycleTypePoly ν := by
    rw [cycleTypePoly_eq_multiset_prod, cycleTypePoly_eq_multiset_prod, hρ_parts,
      Multiset.map_cons, Multiset.prod_cons]
  rw [hpoly, sum_range_X_pow_sub_one_mul, mul_sub]
  have hpart1 :
      (∑ τ ∈ S₁,
        (-1) ^ (ofPartition (Nat.Partition.hookPartition (m + r) i)).rimHookHeight
            (ofPartition τ) *
          TauCeti.spechtCharValue τ ν) =
      (-1) ^ (m + r + 1 - arm) *
        if r < arm then ∑ j ∈ Finset.range (arm - r), (cycleTypePoly ν).coeff j else 0 := by
    by_cases him : i < m
    · have hr_lt : r < arm := by omega
      simp only [S₁, ite_eq_left him, ite_eq_left hr_lt, Finset.sum_singleton]
      rw [(removeRimHook_hookPartition_horiz hr1 him).2.2, pow_zero, one_mul,
        show i = m - (arm - r) by omega, ih_ν (by omega) (by omega),
        show m + 1 - (arm - r) = m + r + 1 - arm by omega]
    · have hr_nlt : ¬ r < arm := by omega
      simp [S₁, him, hr_nlt]
  have hpart2 :
      (∑ τ ∈ S₂,
        (-1) ^ (ofPartition (Nat.Partition.hookPartition (m + r) i)).rimHookHeight
            (ofPartition τ) *
          TauCeti.spechtCharValue τ ν) =
      -((-1) ^ (m + r + 1 - arm) * ∑ j ∈ Finset.range arm, (cycleTypePoly ν).coeff j) := by
    by_cases hri : r ≤ i
    · have harm_m : arm ≤ m := by omega
      simp only [S₂, ite_eq_left hri, Finset.sum_singleton]
      rw [(removeRimHook_hookPartition_vert hr1 hri hi_mr).2.2,
        show i - r = m - arm by omega, ih_ν h1 harm_m, ← mul_assoc, ← pow_add,
        show (r - 1) + (m + 1 - arm) = m + r - arm by omega,
        show m + r + 1 - arm = (m + r - arm) + 1 by omega, pow_succ]
      ring
    · have hm_lt : m < arm := by omega
      simp only [S₂, ite_eq_right hri, Finset.sum_empty]
      have hdeg : (cycleTypePoly ν).natDegree < arm := by
        have hd := natDegree_multiset_prod_X_pow_sub_one ν.parts
        rw [← cycleTypePoly_eq_multiset_prod, ν.parts_sum] at hd
        omega
      have heval := Polynomial.eval_eq_sum_range' hdeg (1 : ℤ)
      simp only [one_pow, mul_one, eval_one_cycleTypePoly_of_pos hm ν] at heval
      rw [← heval, mul_zero, neg_zero]
  rw [hpart1, hpart2, sub_eq_add_neg]

/-- Finite-sum form of the hook-shape Specht character formula: for $1 \le \mathrm{arm} \le N$ and
$\rho \vdash N$,
$$\chi^{(N - (N - \mathrm{arm}),\, 1^{N - \mathrm{arm}})}(\rho) =
  (-1)^{N + 1 - \mathrm{arm}} \sum_{j = 0}^{\mathrm{arm} - 1} [X^j]
    \prod_{r = 1}^N (X^r - 1)^{\nu_r}.$$ -/
theorem spechtCharValue_hookPartition_eq_sum_range {N arm : ℕ} (h1 : 1 ≤ arm) (hN : arm ≤ N)
    (ρ : N.Partition) :
    TauCeti.spechtCharValue (Nat.Partition.hookPartition N (N - arm)) ρ =
      (-1) ^ (N + 1 - arm) * ∑ j ∈ Finset.range arm, (cycleTypePoly ρ).coeff j := by
  suffices ∀ (k : ℕ) {N arm : ℕ}, 1 ≤ arm → arm ≤ N → ∀ ρ : N.Partition, ρ.parts.card = k →
      TauCeti.spechtCharValue (Nat.Partition.hookPartition N (N - arm)) ρ =
        (-1) ^ (N + 1 - arm) * ∑ j ∈ Finset.range arm, (cycleTypePoly ρ).coeff j from
    this ρ.parts.card h1 hN ρ rfl
  intro k
  induction k with
  | zero =>
    intro N arm h1 hN ρ hcard
    have h0 : ρ.parts = 0 := Multiset.card_eq_zero.mp hcard
    have hsum := ρ.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega
  | succ k ih =>
    intro N arm h1 hN ρ hcard
    classical
    obtain ⟨r, hr_mem⟩ := Multiset.exists_mem_of_ne_zero
      (Multiset.card_pos.mp (by omega : 0 < ρ.parts.card))
    have hr1 : 1 ≤ r := ρ.parts_pos hr_mem
    have hrN : r ≤ N := Nat.Partition.le_of_mem_parts hr_mem
    rcases eq_or_lt_of_le hrN with rfl | hr_lt_N
    · have hρ_ind : ρ = Nat.Partition.indiscrete r := by
        apply Nat.Partition.ext
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hr_mem
        have hs := ρ.parts_sum
        rw [ht, Multiset.sum_cons] at hs
        have ht0 : t = 0 := by
          by_contra hne
          obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
          have hxp : 0 < x := ρ.parts_pos (ht ▸ Multiset.mem_cons_of_mem hx)
          have hle_t : x ≤ t.sum := Multiset.le_sum_of_mem hx
          omega
        rw [ht, ht0, Nat.Partition.indiscrete_parts (by omega : r ≠ 0)]
        rfl
      rw [hρ_ind, spechtCharValue_hookPartition_indiscrete (by omega : r - arm < r),
        cycleTypePoly_eq_multiset_prod, Nat.Partition.indiscrete_parts (by omega : r ≠ 0),
        Multiset.map_singleton, Multiset.prod_singleton]
      obtain ⟨u, rfl⟩ : ∃ u, arm = u + 1 := ⟨arm - 1, by omega⟩
      rw [Finset.sum_range_succ']
      have htail : ∑ x ∈ Finset.range u, (Polynomial.X ^ r - 1 : Polynomial ℤ).coeff (x + 1) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx_lt := Finset.mem_range.mp hx
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
            ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      have h0 : (Polynomial.X ^ r - 1 : Polynomial ℤ).coeff 0 = -1 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
          ite_eq_right (by omega), ite_eq_left rfl, zero_sub]
      rw [htail, h0, zero_add, show r + 1 - (u + 1) = (r - (u + 1)) + 1 by omega, pow_succ]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, N = m + r := ⟨N - r, by omega⟩
      have hm : 0 < m := by omega
      let ν : m.Partition :=
        { parts := ρ.parts.erase r
          parts_pos := fun hx ↦ ρ.parts_pos (Multiset.mem_of_mem_erase hx)
          parts_sum := by
            have hs := congrArg Multiset.sum (Multiset.cons_erase hr_mem)
            rw [Multiset.sum_cons, ρ.parts_sum] at hs
            omega }
      have hρ_parts : ρ.parts = r ::ₘ ν.parts := (Multiset.cons_erase hr_mem).symm
      have hν_card : ν.parts.card = k := by
        have hc := congrArg Multiset.card hρ_parts
        rw [Multiset.card_cons, hcard] at hc
        omega
      exact spechtCharValue_hookPartition_step hm hr1 h1 hN ρ ν hρ_parts
        (fun h1' hm' ↦ ih h1' hm' ν hν_card)

/-- Finite-sum form of the hook-shape Specht character formula at a permutation $s \in S_N$. -/
theorem spechtChar_hookPartition_eq_sum_range {N arm : ℕ} (h1 : 1 ≤ arm) (hN : arm ≤ N)
    (s : Equiv.Perm (Fin N)) :
    TauCeti.spechtChar (Nat.Partition.hookPartition N (N - arm)) s =
      (-1) ^ (N + 1 - arm) * ∑ j ∈ Finset.range arm, (permCycleTypePoly s).coeff j := by
  rw [TauCeti.spechtChar_eq_value, spechtCharValue_hookPartition_eq_sum_range h1 hN,
    cycleTypePoly_partitionEquivConjClasses_symm_mk]

private theorem invOfUnit_one_sub_X {R : Type*} [CommRing R] :
    PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries R)) 1 =
      PowerSeries.mk fun _ ↦ (1 : R) := by
  set g : PowerSeries R := PowerSeries.mk fun _ ↦ (1 : R)
  have hmul : (1 - (PowerSeries.X : PowerSeries R)) * g = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub]
    rcases n with _ | n
    · simp [g]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_self,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
  calc PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries R)) 1
      = PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries R)) 1 *
          ((1 - (PowerSeries.X : PowerSeries R)) * g) := by rw [hmul, mul_one]
    _ = (PowerSeries.invOfUnit (1 - (PowerSeries.X : PowerSeries R)) 1 *
          (1 - (PowerSeries.X : PowerSeries R))) * g := (mul_assoc _ _ _).symm
    _ = g := by rw [PowerSeries.invOfUnit_mul _ 1 (by simp), one_mul]

private theorem coeff_X_mul_invOfUnit_one_sub_X_mul_poly {R : Type*} [CommRing R] (arm : ℕ)
    (P : Polynomial R) :
    PowerSeries.coeff arm
        (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * (P : PowerSeries R)) =
      ∑ j ∈ Finset.range arm, P.coeff j := by
  rw [invOfUnit_one_sub_X, mul_assoc]
  rcases arm with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk fun _ ↦ (1 : R)) *
          PowerSeries.coeff j (P : PowerSeries R)) m]
    simp only [PowerSeries.coeff_mk, one_mul, Polynomial.coeff_coe]
    rw [← Finset.sum_range_reflect (fun j ↦ P.coeff j) (m + 1)]
    rfl

private theorem coeff_X_mul_inv_one_sub_X_mul_poly_rat (arm : ℕ) (P : Polynomial ℚ) :
    PowerSeries.coeff arm
        (PowerSeries.X * (1 - PowerSeries.X)⁻¹ * (P : PowerSeries ℚ)) =
      ∑ j ∈ Finset.range arm, P.coeff j := by
  rw [← PowerSeries.invOfUnit_eq' (1 - (PowerSeries.X : PowerSeries ℚ)) 1 (by simp),
    coeff_X_mul_invOfUnit_one_sub_X_mul_poly]

/-- Generating-function formula for hook-shape Specht characters on arbitrary cycle types: for
$1 \le \mathrm{arm} \le N$ and $\rho \vdash N$, with $\lambda_1 = \mathrm{arm}$ and
$\lambda^1 = N + 1 - \mathrm{arm}$,
$$\chi^{\lambda^*}(\mathcal{C}_\rho) = (-1)^{\lambda^1} [x^{\lambda_1}]
  \frac{x}{1 - x} \prod_{r = 1}^N (x^r - 1)^{\nu_r},$$
realized over $\mathbb{Z}[\![X]\!]$ via `PowerSeries.invOfUnit (1 - PowerSeries.X) 1`. -/
theorem spechtCharValue_hookPartition_eq_coeff {N arm : ℕ} (h1 : 1 ≤ arm) (hN : arm ≤ N)
    (ρ : N.Partition) :
    TauCeti.spechtCharValue (Nat.Partition.hookPartition N (N - arm)) ρ =
      (-1) ^ (N + 1 - arm) *
        PowerSeries.coeff arm
          (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
            (cycleTypePoly ρ : PowerSeries ℤ)) := by
  rw [coeff_X_mul_invOfUnit_one_sub_X_mul_poly, spechtCharValue_hookPartition_eq_sum_range h1 hN]

/-- Generating-function formula over $\mathbb{Z}[\![X]\!]$ for the hook Specht character evaluated
at a permutation $s \in S_N$ ($1 \le \mathrm{arm} \le N$). -/
theorem spechtChar_hookPartition_eq_coeff {N arm : ℕ} (h1 : 1 ≤ arm) (hN : arm ≤ N)
    (s : Equiv.Perm (Fin N)) :
    TauCeti.spechtChar (Nat.Partition.hookPartition N (N - arm)) s =
      (-1) ^ (N + 1 - arm) *
        PowerSeries.coeff arm
          (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
            (permCycleTypePoly s : PowerSeries ℤ)) := by
  rw [coeff_X_mul_invOfUnit_one_sub_X_mul_poly, spechtChar_hookPartition_eq_sum_range h1 hN]

/-- Generating-function formula over $\mathbb{Q}[\![X]\!]$ (using `(1 - PowerSeries.X)⁻¹`) for
hook-shape Specht character values ($1 \le \mathrm{arm} \le N$). -/
theorem cast_spechtCharValue_hookPartition_eq_coeff {N arm : ℕ} (h1 : 1 ≤ arm) (hN : arm ≤ N)
    (ρ : N.Partition) :
    (TauCeti.spechtCharValue (Nat.Partition.hookPartition N (N - arm)) ρ : ℚ) =
      (-1 : ℚ) ^ (N + 1 - arm) *
        PowerSeries.coeff arm
          (PowerSeries.X * (1 - PowerSeries.X)⁻¹ *
            ((cycleTypePoly ρ).map (Int.castRingHom ℚ) : PowerSeries ℚ)) := by
  rw [coeff_X_mul_inv_one_sub_X_mul_poly_rat, spechtCharValue_hookPartition_eq_sum_range h1 hN]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Generating-function formula over $\mathbb{Q}[\![X]\!]$ (using `(1 - PowerSeries.X)⁻¹`) for the
hook Specht character at a permutation $s \in S_N$ ($1 \le \mathrm{arm} \le N$). -/
theorem cast_spechtChar_hookPartition_eq_coeff {N arm : ℕ} (h1 : 1 ≤ arm) (hN : arm ≤ N)
    (s : Equiv.Perm (Fin N)) :
    (TauCeti.spechtChar (Nat.Partition.hookPartition N (N - arm)) s : ℚ) =
      (-1 : ℚ) ^ (N + 1 - arm) *
        PowerSeries.coeff arm
          (PowerSeries.X * (1 - PowerSeries.X)⁻¹ *
            ((permCycleTypePoly s).map (Int.castRingHom ℚ) : PowerSeries ℚ)) := by
  rw [TauCeti.spechtChar_eq_value, cast_spechtCharValue_hookPartition_eq_coeff h1 hN,
    cycleTypePoly_partitionEquivConjClasses_symm_mk]

/-! ### Product distribution of two maximal $N$-cycles and $S_3$ benchmarks -/

/-- Probability that two independent uniformly chosen maximal cycles in `fullCycles N` multiply
to $s \in S_N$. -/
noncomputable def twoCycleProductProb (N : ℕ) (s : Equiv.Perm (Fin N)) : ℚ :=
  (((fullCycles N ×ˢ fullCycles N).filter fun p ↦ p.1 * p.2 = s).card : ℚ) /
    (((fullCycles N).card : ℚ) ^ 2)

/-- Definitional unfolding of `twoCycleProductProb`. -/
theorem twoCycleProductProb_def (N : ℕ) (s : Equiv.Perm (Fin N)) :
    twoCycleProductProb N s =
      (((fullCycles N ×ˢ fullCycles N).filter fun p ↦ p.1 * p.2 = s).card : ℚ) /
        (((fullCycles N).card : ℚ) ^ 2) :=
  (rfl)

/-- For $N \ge 1$, `twoCycleProductProb N s` coincides with `classTupleProductProb` for two copies
of the maximal-cycle conjugacy class `partitionEquivConjClasses N (indiscrete N)`. -/
theorem twoCycleProductProb_eq_classTupleProductProb {N : ℕ} (hN : 1 ≤ N)
    (s : Equiv.Perm (Fin N)) :
    twoCycleProductProb N s =
      classTupleProductProb
        (fun _ : Fin 2 ↦ TauCeti.partitionEquivConjClasses N (Nat.Partition.indiscrete N)) s := by
  set C₀ := TauCeti.partitionEquivConjClasses N (Nat.Partition.indiscrete N)
  have hmem_iff : ∀ g : Equiv.Perm (Fin N), ConjClasses.mk g = C₀ ↔ g ∈ fullCycles N := fun g ↦ by
    rw [show C₀ = ConjClasses.mk (finRotate N) from
      (mk_finRotate_eq_partitionEquivConjClasses_indiscrete hN).symm,
      ConjClasses.mk_eq_mk_iff_isConj, mem_fullCycles_iff_isConj_finRotate hN]
  have hcard_C₀ : Nat.card C₀.carrier = (fullCycles N).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (fullCycles N)]
    intro g
    rw [ConjClasses.mem_carrier_iff_mk_eq, hmem_iff]
  have hnum :
      (Finset.univ.filter fun σ : Fin 2 → Equiv.Perm (Fin N) ↦
          (∀ j, ConjClasses.mk (σ j) = C₀) ∧ (List.ofFn σ).prod = s).card =
        ((fullCycles N ×ˢ fullCycles N).filter fun p ↦ p.1 * p.2 = s).card := by
    refine Finset.card_bij (fun σ _ ↦ (σ 0, σ 1)) ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨_, hcls, hprod⟩ := Finset.mem_filter.mp hσ
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
        List.prod_nil, mul_one] at hprod
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(hmem_iff _).mp (hcls 0), (hmem_iff _).mp (hcls 1)⟩, hprod⟩
    · intro σ₁ _ σ₂ _ heq
      obtain ⟨h0, h1⟩ := Prod.mk.inj heq
      funext j
      fin_cases j
      · exact h0
      · exact h1
    · intro p hp
      obtain ⟨hmem_p, hprod_p⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem_p
      refine ⟨![p.1, p.2], Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · intro j
        fin_cases j
        · exact (hmem_iff p.1).mpr hp1
        · exact (hmem_iff p.2).mpr hp2
      · simpa [List.ofFn_succ] using hprod_p
  rw [twoCycleProductProb_def, classTupleProductProb_def, hnum, Fin.prod_univ_two, hcard_C₀, sq]

/-- Exact arm-sum formula for the probability that the product of two independent uniform maximal
$N$-cycles ($N \ge 1$) equals $s \in S_N$:
$$\mathbb{P}(\sigma_1 \sigma_2 = s) = \frac{1}{N!} \sum_{\lambda_1 = 1}^N
  \binom{N - 1}{\lambda_1 - 1}^{-1} (-1)^{N + 1 - \lambda_1}
  [x^{\lambda_1}] \frac{x}{1 - x} \prod_{r = 1}^N (x^r - 1)^{\nu_r(s)}.$$ -/
theorem twoCycleProductProb_eq_sum_arm {N : ℕ} (hN : 1 ≤ N) (s : Equiv.Perm (Fin N)) :
    twoCycleProductProb N s =
      (1 / (N.factorial : ℚ)) * ∑ arm ∈ Finset.Icc 1 N,
        (((N - 1).choose (arm - 1) : ℚ))⁻¹ * (-1 : ℚ) ^ (N + 1 - arm) *
          ((PowerSeries.coeff arm
            (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 *
              (permCycleTypePoly s : PowerSeries ℤ)) : ℤ) : ℚ) := by
  rw [twoCycleProductProb_eq_classTupleProductProb hN s, classTupleProductProb_eq_sum_specht]
  congr 1
  let hookMap : ℕ → N.Partition := fun arm ↦ Nat.Partition.hookPartition N (N - arm)
  have hinj : Set.InjOn hookMap (Finset.Icc 1 N : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at ha₁ ha₂
    have hrow := congrArg (fun p ↦ (ofPartition p).rowLen 0) heq
    rw [Nat.Partition.rowLen_ofPartition_hookPartition_zero (by omega : N - a₁ < N),
      Nat.Partition.rowLen_ofPartition_hookPartition_zero (by omega : N - a₂ < N)] at hrow
    omega
  have hsub : (Finset.Icc 1 N).image hookMap ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun arm harm ↦ ?_
    obtain ⟨h1, hN_arm⟩ := Finset.mem_Icc.mp harm
    dsimp only [hookMap]
    rw [finrank_spechtModule_hookPartition_arm h1 hN_arm,
      show (1 : ℤ) - ↑(2 : ℕ) = -1 by norm_num, zpow_neg_one, Fin.prod_univ_two,
      conjClassSpechtChar_partitionEquivConjClasses,
      spechtCharValue_hookPartition_indiscrete (by omega : N - arm < N),
      spechtChar_hookPartition_eq_coeff h1 hN_arm s, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hsq : (-1 : ℚ) ^ (N - arm) * (-1 : ℚ) ^ (N - arm) = 1 := by
      rw [← mul_pow, mul_neg_one, neg_neg, one_pow]
    rw [hsq, mul_one]
    ring
  · intro lam _ hnot
    have hne : ∀ i < N, lam ≠ Nat.Partition.hookPartition N i := by
      intro i hi rfl
      refine hnot (Finset.mem_image.mpr ⟨N - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩)
      dsimp only [hookMap]
      congr 1
      omega
    rw [Fin.prod_univ_two, conjClassSpechtChar_partitionEquivConjClasses,
      spechtCharValue_indiscrete_eq_zero_of_ne_hook hN lam hne, Int.cast_zero, mul_zero, mul_zero]

/-- Two-cycle product distribution over $\mathbb{Q}[\![X]\!]$ using `(1 - PowerSeries.X)⁻¹`
($N \ge 1$). -/
theorem twoCycleProductProb_eq_sum_arm_inv {N : ℕ} (hN : 1 ≤ N) (s : Equiv.Perm (Fin N)) :
    twoCycleProductProb N s =
      (1 / (N.factorial : ℚ)) * ∑ arm ∈ Finset.Icc 1 N,
        (((N - 1).choose (arm - 1) : ℚ))⁻¹ * (-1 : ℚ) ^ (N + 1 - arm) *
          PowerSeries.coeff arm
            (PowerSeries.X * (1 - PowerSeries.X)⁻¹ *
              ((permCycleTypePoly s).map (Int.castRingHom ℚ) : PowerSeries ℚ)) := by
  rw [twoCycleProductProb_eq_sum_arm hN s]
  congr 1
  refine Finset.sum_congr rfl fun arm _ ↦ ?_
  rw [coeff_X_mul_invOfUnit_one_sub_X_mul_poly, coeff_X_mul_inv_one_sub_X_mul_poly_rat,
    Int.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Finite-sum form of the two-cycle product distribution ($N \ge 1$). -/
theorem twoCycleProductProb_eq_sum_arm_range {N : ℕ} (hN : 1 ≤ N) (s : Equiv.Perm (Fin N)) :
    twoCycleProductProb N s =
      (1 / (N.factorial : ℚ)) * ∑ arm ∈ Finset.Icc 1 N,
        (((N - 1).choose (arm - 1) : ℚ))⁻¹ * (-1 : ℚ) ^ (N + 1 - arm) *
          ∑ j ∈ Finset.range arm, ((permCycleTypePoly s).coeff j : ℚ) := by
  rw [twoCycleProductProb_eq_sum_arm hN s]
  congr 1
  refine Finset.sum_congr rfl fun arm _ ↦ ?_
  rw [coeff_X_mul_invOfUnit_one_sub_X_mul_poly, Int.cast_sum]

private theorem sum_Icc_one_three {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ arm ∈ Finset.Icc 1 3, f arm = f 1 + f 2 + f 3 := by
  have hset : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    add_assoc]

/-- Benchmark on $S_3$: two independent uniform $3$-cycles multiply to the identity permutation
with probability $1 / 2$. -/
theorem twoCycleProductProb_three_one :
    twoCycleProductProb 3 (1 : Equiv.Perm (Fin 3)) = 1 / 2 := by
  rw [twoCycleProductProb_eq_sum_arm_range (by omega) 1, sum_Icc_one_three]
  have hp : permCycleTypePoly (1 : Equiv.Perm (Fin 3)) =
      Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 3 * Polynomial.X - 1 := by
    rw [permCycleTypePoly_def, cycleTypePoly_eq_multiset_prod, Equiv.Perm.parts_partition_one,
      Fintype.card_fin]
    simp only [Multiset.map_replicate, Multiset.prod_replicate]
    ring
  have hc0 : (permCycleTypePoly (1 : Equiv.Perm (Fin 3))).coeff 0 = -1 := by
    rw [hp]; simp [Polynomial.coeff_X]
  have hc1 : (permCycleTypePoly (1 : Equiv.Perm (Fin 3))).coeff 1 = 3 := by
    rw [hp]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  have hc2 : (permCycleTypePoly (1 : Equiv.Perm (Fin 3))).coeff 2 = -3 := by
    rw [hp]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hc0, hc1, hc2,
    Nat.factorial]
  norm_num [Nat.choose]

/-- Benchmark on $S_3$: for every $3$-cycle $g \in \mathrm{fullCycles}\, 3$, two independent
uniform $3$-cycles multiply to $g$ with probability $1 / 4$. -/
theorem twoCycleProductProb_three_of_mem_fullCycles {g : Equiv.Perm (Fin 3)}
    (hg : g ∈ fullCycles 3) :
    twoCycleProductProb 3 g = 1 / 4 := by
  rw [twoCycleProductProb_eq_sum_arm_range (by omega) g, sum_Icc_one_three]
  have hp : permCycleTypePoly g = Polynomial.X ^ 3 - 1 := by
    rw [permCycleTypePoly_def, cycleTypePoly_eq_multiset_prod, mem_fullCycles_iff.mp hg,
      Nat.Partition.indiscrete_parts (by decide)]
    simp
  have hc0 : (permCycleTypePoly g).coeff 0 = -1 := by rw [hp]; simp
  have hc1 : (permCycleTypePoly g).coeff 1 = 0 := by rw [hp]; simp [Polynomial.coeff_one]
  have hc2 : (permCycleTypePoly g).coeff 2 = 0 := by rw [hp]; simp [Polynomial.coeff_one]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hc0, hc1, hc2,
    Nat.factorial]
  norm_num [Nat.choose]

/-- Benchmark on $S_3$: two independent uniform $3$-cycles multiply to `finRotate 3` with
probability $1 / 4$. -/
theorem twoCycleProductProb_three_finRotate :
    twoCycleProductProb 3 (finRotate 3) = 1 / 4 :=
  twoCycleProductProb_three_of_mem_fullCycles (finRotate_mem_fullCycles (by omega))

/-- Benchmark on $S_3$: two independent uniform $3$-cycles never multiply to the odd transposition
`Equiv.swap 0 1` (probability $0$). -/
theorem twoCycleProductProb_three_swap :
    twoCycleProductProb 3 (Equiv.swap (0 : Fin 3) 1) = 0 := by
  rw [twoCycleProductProb_eq_sum_arm_range (by omega) _, sum_Icc_one_three]
  have hp : permCycleTypePoly (Equiv.swap (0 : Fin 3) 1) =
      Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X + 1 := by
    rw [permCycleTypePoly_def, cycleTypePoly_eq_multiset_prod,
      Equiv.Perm.parts_partition_swap (by decide), Fintype.card_fin]
    simp only [Nat.reduceSub, Multiset.map_cons, Multiset.replicate_one,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    ring
  have hc0 : (permCycleTypePoly (Equiv.swap (0 : Fin 3) 1)).coeff 0 = 1 := by
    rw [hp]; simp [Polynomial.coeff_X]
  have hc1 : (permCycleTypePoly (Equiv.swap (0 : Fin 3) 1)).coeff 1 = -1 := by
    rw [hp]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  have hc2 : (permCycleTypePoly (Equiv.swap (0 : Fin 3) 1)).coeff 2 = -1 := by
    rw [hp]; simp [Polynomial.coeff_one, Polynomial.coeff_X]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hc0, hc1, hc2,
    Nat.factorial]
  norm_num [Nat.choose]

end Papers.arxiv_2407_10024

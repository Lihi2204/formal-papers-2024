module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Counting of surfaces and computational complexity in column sums of symmetric group
   character tables", arXiv:2406.17613 (v1), https://arxiv.org/abs/2406.17613v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2406_17613.ColumnSum
public import TauCeti.GroupTheory.Perm.SumCongr

import Mathlib.Data.Nat.Choose.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Disjoint Union Bounds and Super-Additivity of Column Sums

This module formalizes Section 7 of `arXiv:2406.17613v1` under standard Lean
axioms on canonical shared carriers (`Nat.Partition`, `Equiv.Perm.finSumPerm`, `TauCeti.zPart`,
`TauCeti.spechtModuleℂ`, `TauCeti.spechtCharValue`, and `Real.log`):

1. **Disjoint union of partitions, block embedding, and centralizer weights**:
   `disjointUnionPartition` ($\lambda^{(1)} \sqcup \lambda^{(2)}$), concrete $[4, 3, 2, 2]$
   decompositions, conjugacy-class preservation under `Equiv.Perm.finSumPerm`, centralizer
   divisibility and super-multiplicativity $z_{\mu^{(1)}} z_{\mu^{(2)}} \mid
   z_{\mu^{(1)} \sqcup \mu^{(2)}}$, and the Orbit-Stabilizer class-size ratio rewrite.
2. **Block-restricted class sums, intermediate-step counterexample, and `\eqref{eq:additive}`**:
   `blockClassSum` ($T_{\mu^{(1)}} \circ T_{\mu^{(2)}}$), non-equality with the full class sum
   $T_{\mu^{(1)} \sqcup \mu^{(2)}}$, the $n_1 = n_2 = 2$ counterexample
   `counterexample_delta_disjointUnion_classSum`, exact block factorization
   `groupAlgebraDelta_blockClassSum_sq_mul_of`, fiberwise disjointness of
   `blockFactorizationPairs`, `factorizedColumnSum` ($G_{\mathrm{fac}}$), and the lower bound
   `\eqref{eq:additive}` on `columnSum`.
3. **Rescaled column sums, Theorem 11, and log super-additivity**:
   `rescaledColumnSum` ($F_\lambda = z_\lambda G_\lambda$), `rescaledColumnSumNat`, character-table
   formula $n! \sum_{R \vdash n} \chi^R_\lambda / d_R$, twisted-conjugation pair count
   $|\{(x, g) \in S_n^2 \mid x (g x g^{-1}) \sigma = 1\}|$, super-multiplicativity of $F_\lambda$
   under disjoint union, logarithmic super-additivity on positive rescaled column sums, and the
   concrete $[1^2] \sqcup [1^2] = [1^4]$ non-vacuity benchmark.

## Main declarations

- `Papers.arxiv_2406_17613.disjointUnionPartition`,
  `Papers.arxiv_2406_17613.finSumPerm_mem_conjClassOfPartition`,
  `Papers.arxiv_2406_17613.zPart_mul_dvd_zPart_disjointUnionPartition`,
  `Papers.arxiv_2406_17613.classSize_disjointUnion_div_eq`.
- `Papers.arxiv_2406_17613.blockClassSum`,
  `Papers.arxiv_2406_17613.blockClassSum_ne_centralClassSum`,
  `Papers.arxiv_2406_17613.counterexample_delta_disjointUnion_classSum`,
  `Papers.arxiv_2406_17613.groupAlgebraDelta_blockClassSum_sq_mul_of`,
  `Papers.arxiv_2406_17613.blockFactorizationPairs`,
  `Papers.arxiv_2406_17613.pairwiseDisjoint_blockFactorizationPairs`,
  `Papers.arxiv_2406_17613.factorizedColumnSum`,
  `Papers.arxiv_2406_17613.factorizedColumnSum_le_columnSum`,
  `Papers.arxiv_2406_17613.zPart_ratio_mul_columnSum_le`.
- `Papers.arxiv_2406_17613.rescaledColumnSum`,
  `Papers.arxiv_2406_17613.rescaledColumnSumNat`,
  `Papers.arxiv_2406_17613.rescaledColumnSum_eq_factorial_mul_sum`,
  `Papers.arxiv_2406_17613.rescaledColumnSumNat_eq_card_twistedConjugator`,
  `Papers.arxiv_2406_17613.rescaledColumnSum_disjointUnionPartition_ge`,
  `Papers.arxiv_2406_17613.rescaledColumnSumNat_disjointUnionPartition_ge`,
  `Papers.arxiv_2406_17613.log_rescaledColumnSum_add_le`,
  `Papers.arxiv_2406_17613.superadditivity_ones_two_benchmark`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`), Section 7
  (`\label{sec:BdDisj}`, lines 2872–3045):
  - Lines 2874–2905: `disjointUnionPartition`, `disjointUnionPartition_four_three_two_two`,
    `finSumPerm_mem_conjClassOfPartition`.
  - Lines 2906–2956: `blockClassSum`, `blockClassSum_ne_centralClassSum`,
    `counterexample_delta_disjointUnion_classSum`, `groupAlgebraDelta_blockClassSum_sq_mul_of`,
    `blockFactorizationPairs`, `pairwiseDisjoint_blockFactorizationPairs`,
    `sum_delta_blockClassSum_le_delta_centralClassSum`, `factorizedColumnSum`,
    `factorizedColumnSum_le_columnSum`.
  - Lines 2957–3016 (`\eqref{eq:additive}`): `zPart_mul_dvd_zPart_disjointUnionPartition`,
    `zPart_mul_le_zPart_disjointUnionPartition`, `classSize_disjointUnion_div_eq`,
    `zPart_ratio_mul_columnSum_le_factorizedColumnSum`, `zPart_ratio_mul_columnSum_le`.
  - Lines 3020–3043 (Theorem 11 `\label{theo:prodpartition}` and line 3039): `rescaledColumnSum`,
    `rescaledColumnSumNat`, `rescaledColumnSum_eq_factorial_mul_sum`,
    `rescaledColumnSumNat_eq_card_twistedConjugator`, `rescaledColumnSum_disjointUnionPartition_ge`,
    `rescaledColumnSumNat_disjointUnionPartition_ge`, `log_rescaledColumnSum_add_le`,
    `superadditivity_ones_two_benchmark`.

## Formalization Notes

In Section 7 (`Column_Sum_CC_V18.tex`, lines 2911–2925, `arXiv:2406.17613v1`), line 2922 states the
factorization display with the full symmetric-group class sum $T_{\mu^{(1)} \circ \mu^{(2)}}$
rather than the block-restricted class sum $T_{\mu^{(1)}} \circ T_{\mu^{(2)}}$ (`blockClassSum`)
introduced on line 2919. As shown in `counterexample_delta_disjointUnion_classSum` ($n_1 = n_2 = 2$,
$\mu^{(1)} = \mu^{(2)} = [2]$, $\sigma_3^{*(1)} = \sigma_3^{*(2)} = (0\,1)$), the literal
full-class display gives $\delta(T_{[2,2]}^2 \sigma_3^*) = 2$ whereas
$\delta(T_{[2]}^2 \sigma_3^{*(1)}) \delta(T_{[2]}^2 \sigma_3^{*(2)}) = 0$. Similarly, summing
$\delta(T_{\mu^{(1)} \circ \mu^{(2)}}^2 \sigma_3^*)$ directly over $(\mu^{(1)}, \mu^{(2)})$ on
line 2914 repeats partitions $\mu = \mu^{(1)} \circ \mu^{(2)}$ arising from distinct ordered pairs
$(\mu^{(1)}, \mu^{(2)})$. Because lines 2927–2939 restrict $\sigma_1, \sigma_2$ to block
permutations $\sigma_i^{*(1)} \circ \sigma_i^{*(2)} \in \mathcal{C}_{\mu^{(1)}} \times
\mathcal{C}_{\mu^{(2)}}$, replacing $T_{\mu^{(1)} \circ \mu^{(2)}}$ by `blockClassSum`
$T_{\mu^{(1)}} \circ T_{\mu^{(2)}}$ yields both the exact factorization
(`groupAlgebraDelta_blockClassSum_sq_mul_of`) and fiberwise disjointness into
$\mathcal{C}_\mu \times \mathcal{C}_\mu$ (`pairwiseDisjoint_blockFactorizationPairs`),
supporting lines 2952–3015 and the disjoint-union product inequality unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2406_17613

open Equiv
open scoped BigOperators MonoidAlgebra Nat

/-! ### 1. Disjoint Union of Partitions, Block Homomorphisms, and Centralizer Weights -/

/-- The **disjoint union** (or sum) $\lambda^{(1)} \sqcup \lambda^{(2)} \vdash (n_1 + n_2)$ of
partitions $\lambda^{(1)} \vdash n_1$ and $\lambda^{(2)} \vdash n_2$, formed by adding their
multisets of parts. -/
def disjointUnionPartition {n₁ n₂ : ℕ} (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    (n₁ + n₂).Partition where
  parts := lam₁.parts + lam₂.parts
  parts_pos hi := (Multiset.mem_add.mp hi).elim lam₁.parts_pos lam₂.parts_pos
  parts_sum := by rw [Multiset.sum_add, lam₁.parts_sum, lam₂.parts_sum]

@[simp, grind =]
theorem disjointUnionPartition_parts {n₁ n₂ : ℕ} (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    (disjointUnionPartition lam₁ lam₂).parts = lam₁.parts + lam₂.parts := rfl

/-- Membership of a part size in $\lambda^{(1)} \sqcup \lambda^{(2)}$. -/
theorem mem_parts_disjointUnionPartition {n₁ n₂ : ℕ} (lam₁ : n₁.Partition) (lam₂ : n₂.Partition)
    (i : ℕ) :
    i ∈ (disjointUnionPartition lam₁ lam₂).parts ↔ i ∈ lam₁.parts ∨ i ∈ lam₂.parts := by
  simp only [disjointUnionPartition_parts, Multiset.mem_add]

/-- Part multiplicities add under disjoint union of partitions. -/
theorem partMultiplicity_disjointUnionPartition {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) (i : ℕ) :
    TauCeti.partMultiplicity (disjointUnionPartition lam₁ lam₂) i =
      TauCeti.partMultiplicity lam₁ i + TauCeti.partMultiplicity lam₂ i := by
  simp [TauCeti.partMultiplicity_eq_count]

/-- Parity of a disjoint union $\lambda^{(1)} \sqcup \lambda^{(2)}$: it is an even partition
iff $\lambda^{(1)}$ and $\lambda^{(2)}$ have the same parity. -/
theorem isEvenPartition_disjointUnionPartition {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    isEvenPartition (disjointUnionPartition lam₁ lam₂) ↔
      (isEvenPartition lam₁ ↔ isEvenPartition lam₂) := by
  rw [isEvenPartition_iff, isEvenPartition_iff, isEvenPartition_iff, disjointUnionPartition_parts,
    Multiset.filter_add, Multiset.card_add, Nat.even_add]

/-- A disjoint union $\lambda^{(1)} \sqcup \lambda^{(2)}$ is of type $[2^*, 1^*]$ iff both
$\lambda^{(1)}$ and $\lambda^{(2)}$ are of type $[2^*, 1^*]$. -/
theorem isTwoOnePartition_disjointUnionPartition {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    isTwoOnePartition (disjointUnionPartition lam₁ lam₂) ↔
      isTwoOnePartition lam₁ ∧ isTwoOnePartition lam₂ := by
  simp only [isTwoOnePartition_iff, mem_parts_disjointUnionPartition]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ hx.elim (h₁ x) (h₂ x)⟩

@[simp, grind =]
theorem disjointUnionPartition_ones (n₁ n₂ : ℕ) :
    disjointUnionPartition (TauCeti.Nat.Partition.ones n₁) (TauCeti.Nat.Partition.ones n₂) =
      TauCeti.Nat.Partition.ones (n₁ + n₂) :=
  Nat.Partition.ext (by simp [Multiset.replicate_add])

/-- Concrete disjoint-union decompositions of $[4, 3, 2, 2] \vdash 11$ into $[4] + [3, 2, 2]$,
$[4, 3] + [2, 2]$, and $[4, 2] + [3, 2]$. -/
theorem disjointUnionPartition_four_three_two_two :
    let lam : (11 : ℕ).Partition := Nat.Partition.ofSums 11 {4, 3, 2, 2} (by decide)
    let lam4 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {4} (by decide)
    let lam322 : (7 : ℕ).Partition := Nat.Partition.ofSums 7 {3, 2, 2} (by decide)
    let lam43 : (7 : ℕ).Partition := Nat.Partition.ofSums 7 {4, 3} (by decide)
    let lam22 : (4 : ℕ).Partition := Nat.Partition.ofSums 4 {2, 2} (by decide)
    let lam42 : (6 : ℕ).Partition := Nat.Partition.ofSums 6 {4, 2} (by decide)
    let lam32 : (5 : ℕ).Partition := Nat.Partition.ofSums 5 {3, 2} (by decide)
    disjointUnionPartition lam4 lam322 = lam ∧
      disjointUnionPartition lam43 lam22 = lam ∧
      disjointUnionPartition lam42 lam32 = lam := by
  intro lam lam4 lam322 lam43 lam22 lam42 lam32
  refine ⟨Nat.Partition.ext ?_, Nat.Partition.ext ?_, Nat.Partition.ext ?_⟩ <;>
    · simp only [disjointUnionPartition_parts, lam, lam4, lam322, lam43, lam22, lam42, lam32,
        Nat.Partition.ofSums_parts]
      decide

/-- The block permutation homomorphism `Perm.finSumPerm` sends
$\mathcal{C}_{\lambda^{(1)}} \times \mathcal{C}_{\lambda^{(2)}}$ into
$\mathcal{C}_{\lambda^{(1)} \sqcup \lambda^{(2)}}$. -/
theorem finSumPerm_mem_conjClassOfPartition {n₁ n₂ : ℕ} {lam₁ : n₁.Partition}
    {lam₂ : n₂.Partition} {σ₁ : Perm (Fin n₁)} {σ₂ : Perm (Fin n₂)}
    (hσ₁ : σ₁ ∈ (conjClassOfPartition lam₁).carrier)
    (hσ₂ : σ₂ ∈ (conjClassOfPartition lam₂).carrier) :
    Perm.finSumPerm σ₁ σ₂ ∈
      (conjClassOfPartition (disjointUnionPartition lam₁ lam₂)).carrier := by
  rw [mem_carrier_conjClassOfPartition_iff] at hσ₁ hσ₂ ⊢
  rw [Perm.parts_partition_finSumPerm, disjointUnionPartition_parts, hσ₁, hσ₂]

private lemma finSumPerm_inj {n₁ n₂ : ℕ} {σ₁ σ₁' : Perm (Fin n₁)} {σ₂ σ₂' : Perm (Fin n₂)}
    (h : Perm.finSumPerm σ₁ σ₂ = Perm.finSumPerm σ₁' σ₂') : σ₁ = σ₁' ∧ σ₂ = σ₂' := by
  refine ⟨Equiv.ext fun i ↦ ?_, Equiv.ext fun j ↦ ?_⟩
  · have hi := congrArg (fun π : Perm (Fin (n₁ + n₂)) ↦ π (Fin.castAdd n₂ i)) h
    rw [Perm.finSumPerm_apply_castAdd, Perm.finSumPerm_apply_castAdd] at hi
    exact Fin.castAdd_injective n₁ n₂ hi
  · have hj := congrArg (fun π : Perm (Fin (n₁ + n₂)) ↦ π (Fin.natAdd n₁ j)) h
    rw [Perm.finSumPerm_apply_natAdd, Perm.finSumPerm_apply_natAdd] at hj
    exact Fin.natAdd_injective n₂ n₁ hj

private lemma finSumPerm_eq_one_iff {n₁ n₂ : ℕ} {σ₁ : Perm (Fin n₁)} {σ₂ : Perm (Fin n₂)} :
    Perm.finSumPerm σ₁ σ₂ = 1 ↔ σ₁ = 1 ∧ σ₂ = 1 :=
  ⟨fun h ↦ finSumPerm_inj (h.trans Perm.finSumPerm_one.symm),
    fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ Perm.finSumPerm_one⟩

/-- Centralizer orders are super-multiplicative with divisibility under disjoint union of
partitions: $z_{\mu^{(1)}} z_{\mu^{(2)}} \mid z_{\mu^{(1)} \sqcup \mu^{(2)}}$. -/
theorem zPart_mul_dvd_zPart_disjointUnionPartition {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) :
    TauCeti.zPart μ₁ * TauCeti.zPart μ₂ ∣ TauCeti.zPart (disjointUnionPartition μ₁ μ₂) := by
  let s : Finset ℕ := μ₁.parts.toFinset ∪ μ₂.parts.toFinset
  have hs₁ : μ₁.parts.toFinset ⊆ s := Finset.subset_union_left
  have hs₂ : μ₂.parts.toFinset ⊆ s := Finset.subset_union_right
  have hs₁₂ : (disjointUnionPartition μ₁ μ₂).parts.toFinset ⊆ s := by
    intro i hi
    simp only [Multiset.mem_toFinset, mem_parts_disjointUnionPartition] at hi
    exact hi.elim (fun h ↦ hs₁ (Multiset.mem_toFinset.mpr h))
      (fun h ↦ hs₂ (Multiset.mem_toFinset.mpr h))
  rw [TauCeti.zPart_eq_prod_of_subset μ₁ hs₁, TauCeti.zPart_eq_prod_of_subset μ₂ hs₂,
    TauCeti.zPart_eq_prod_of_subset _ hs₁₂, ← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  rw [disjointUnionPartition_parts, Multiset.count_add, pow_add]
  have hfac := Nat.factorial_mul_factorial_dvd_factorial_add (μ₁.parts.count i) (μ₂.parts.count i)
  calc i ^ μ₁.parts.count i * (μ₁.parts.count i)! * (i ^ μ₂.parts.count i * (μ₂.parts.count i)!)
    _ = (i ^ μ₁.parts.count i * i ^ μ₂.parts.count i) *
          ((μ₁.parts.count i)! * (μ₂.parts.count i)!) := by ring
    _ ∣ (i ^ μ₁.parts.count i * i ^ μ₂.parts.count i) *
          (μ₁.parts.count i + μ₂.parts.count i)! := mul_dvd_mul_left _ hfac

/-- Centralizer orders satisfy $z_{\mu^{(1)}} z_{\mu^{(2)}} \le
z_{\mu^{(1)} \sqcup \mu^{(2)}}$ under disjoint union of partitions. -/
theorem zPart_mul_le_zPart_disjointUnionPartition {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) :
    TauCeti.zPart μ₁ * TauCeti.zPart μ₂ ≤ TauCeti.zPart (disjointUnionPartition μ₁ μ₂) :=
  Nat.le_of_dvd (TauCeti.zPart_pos _) (zPart_mul_dvd_zPart_disjointUnionPartition μ₁ μ₂)

/-- Rational super-multiplicativity ratio $1 \le
\frac{z_{\mu^{(1)} \sqcup \mu^{(2)}}}{z_{\mu^{(1)}} z_{\mu^{(2)}}}$. -/
theorem one_le_zPart_disjointUnionPartition_div {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) :
    (1 : ℚ) ≤ (TauCeti.zPart (disjointUnionPartition μ₁ μ₂) : ℚ) /
      ((TauCeti.zPart μ₁ : ℚ) * TauCeti.zPart μ₂) := by
  have hz : (0 : ℚ) < (TauCeti.zPart μ₁ : ℚ) * TauCeti.zPart μ₂ :=
    mul_pos (Nat.cast_pos.mpr (TauCeti.zPart_pos _)) (Nat.cast_pos.mpr (TauCeti.zPart_pos _))
  rw [le_div_iff₀ hz, one_mul]
  exact_mod_cast zPart_mul_le_zPart_disjointUnionPartition μ₁ μ₂

private lemma classSize_eq_factorial_div_zPart_rat {n : ℕ} (μ : n.Partition) :
    (classSize μ : ℚ) = (n ! : ℚ) / (TauCeti.zPart μ : ℚ) := by
  have hz : (TauCeti.zPart μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos μ).ne'
  rw [eq_div_iff hz]
  exact_mod_cast classSize_mul_zPart μ

/-- Orbit-stabilizer identity rewriting the disjoint-union class-size ratio
$\frac{\lvert \mathcal{C}_{\lambda^{(1)} \sqcup \lambda^{(2)}} \rvert}
{\lvert \mathcal{C}_{\mu^{(1)} \sqcup \mu^{(2)}} \rvert}$ in terms of centralizer ratios and
block class-size ratios. -/
theorem classSize_disjointUnion_div_eq {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) :
    (classSize (disjointUnionPartition lam₁ lam₂) : ℚ) /
        classSize (disjointUnionPartition μ₁ μ₂) =
      ((TauCeti.zPart lam₁ * TauCeti.zPart lam₂ : ℚ) /
          TauCeti.zPart (disjointUnionPartition lam₁ lam₂)) *
        ((TauCeti.zPart (disjointUnionPartition μ₁ μ₂) : ℚ) /
          (TauCeti.zPart μ₁ * TauCeti.zPart μ₂)) *
        ((classSize lam₁ : ℚ) / classSize μ₁) * ((classSize lam₂ : ℚ) / classSize μ₂) := by
  rw [classSize_eq_factorial_div_zPart_rat (disjointUnionPartition lam₁ lam₂),
    classSize_eq_factorial_div_zPart_rat (disjointUnionPartition μ₁ μ₂),
    classSize_eq_factorial_div_zPart_rat lam₁, classSize_eq_factorial_div_zPart_rat μ₁,
    classSize_eq_factorial_div_zPart_rat lam₂, classSize_eq_factorial_div_zPart_rat μ₂]
  have hf : ((n₁ + n₂)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf₁ : (n₁ ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf₂ : (n₂ ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hzl₁ : (TauCeti.zPart lam₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos _).ne'
  have hzl₂ : (TauCeti.zPart lam₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos _).ne'
  have hzl : (TauCeti.zPart (disjointUnionPartition lam₁ lam₂) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.zPart_pos _).ne'
  have hzm₁ : (TauCeti.zPart μ₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos _).ne'
  have hzm₂ : (TauCeti.zPart μ₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos _).ne'
  have hzm : (TauCeti.zPart (disjointUnionPartition μ₁ μ₂) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.zPart_pos _).ne'
  field_simp

/-! ### 2. Block-Restricted Class Sums, Counterexample, and Disjoint-Union Bound -/

/-- The **block-restricted class sum** $T_{\mu^{(1)}} \circ T_{\mu^{(2)}} \in k[S_{n_1 + n_2}]$,
summing block permutations $\sigma_1 \circ \sigma_2$ over $\sigma_1 \in \mathcal{C}_{\mu^{(1)}}$
and $\sigma_2 \in \mathcal{C}_{\mu^{(2)}}$. -/
noncomputable def blockClassSum (k : Type*) [Semiring k] {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) : MonoidAlgebra k (Perm (Fin (n₁ + n₂))) :=
  ∑ σ₁ : (conjClassOfPartition μ₁).carrier, ∑ σ₂ : (conjClassOfPartition μ₂).carrier,
    MonoidAlgebra.of k (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₁.1 σ₂.1)

theorem blockClassSum_def (k : Type*) [Semiring k] {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) :
    blockClassSum k μ₁ μ₂ =
      ∑ σ₁ : (conjClassOfPartition μ₁).carrier, ∑ σ₂ : (conjClassOfPartition μ₂).carrier,
        MonoidAlgebra.of k (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₁.1 σ₂.1) := rfl

@[simp, grind =]
theorem coeff_blockClassSum_finSumPerm (k : Type*) [Semiring k] {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) (σ₁ : Perm (Fin n₁)) (σ₂ : Perm (Fin n₂)) :
    (blockClassSum k μ₁ μ₂).coeff (Perm.finSumPerm σ₁ σ₂) =
      if σ₁.partition.parts = μ₁.parts ∧ σ₂.partition.parts = μ₂.parts then 1 else 0 := by
  rw [blockClassSum_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h : σ₁.partition.parts = μ₁.parts ∧ σ₂.partition.parts = μ₂.parts
  · have h₁ : σ₁ ∈ (conjClassOfPartition μ₁).carrier :=
      mem_carrier_conjClassOfPartition_iff.mpr h.1
    have h₂ : σ₂ ∈ (conjClassOfPartition μ₂).carrier :=
      mem_carrier_conjClassOfPartition_iff.mpr h.2
    rw [ite_eq_left h, Finset.sum_eq_single ⟨σ₁, h₁⟩]
    · rw [Finset.sum_eq_single ⟨σ₂, h₂⟩]
      · simp
      · exact fun τ₂ _ hτ₂ ↦ ite_eq_right fun heq ↦ hτ₂ (Subtype.ext (finSumPerm_inj heq).2)
      · simp
    · intro τ₁ _ hτ₁
      exact Finset.sum_eq_zero fun τ₂ _ ↦
        ite_eq_right fun heq ↦ hτ₁ (Subtype.ext (finSumPerm_inj heq).1)
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun τ₁ _ ↦ Finset.sum_eq_zero fun τ₂ _ ↦ ite_eq_right fun heq ↦ ?_
    obtain ⟨rfl, rfl⟩ := finSumPerm_inj heq
    exact h ⟨mem_carrier_conjClassOfPartition_iff.mp τ₁.2,
      mem_carrier_conjClassOfPartition_iff.mp τ₂.2⟩

/-- Any permutation outside the image of `Perm.finSumPerm` has coefficient zero in
`blockClassSum`. -/
theorem coeff_blockClassSum_of_not_mem_range (k : Type*) [Semiring k] {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) {π : Perm (Fin (n₁ + n₂))}
    (hπ : ¬ ∃ (σ₁ : Perm (Fin n₁)) (σ₂ : Perm (Fin n₂)), Perm.finSumPerm σ₁ σ₂ = π) :
    (blockClassSum k μ₁ μ₂).coeff π = 0 := by
  rw [blockClassSum_def, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact Finset.sum_eq_zero fun τ₁ _ ↦ Finset.sum_eq_zero fun τ₂ _ ↦
    ite_eq_right fun heq ↦ hπ ⟨τ₁.1, τ₂.1, heq⟩

private lemma parts_partition_eq_two_two_iff (τ : Perm (Fin 4)) :
    τ.partition.parts = {2, 2} ↔ τ * τ = 1 ∧ ∀ x : Fin 4, τ x ≠ x := by
  constructor
  · intro h
    have hmem : τ ∈ (conjClassOfPartition (disjointUnionPartition
        (Nat.Partition.indiscrete 2) (Nat.Partition.indiscrete 2))).carrier := by
      rw [mem_carrier_conjClassOfPartition_iff, disjointUnionPartition_parts,
        Nat.Partition.indiscrete_parts (by decide), h]
      rfl
    refine ⟨(mul_self_eq_one_iff_isTwoOnePartition hmem).mpr ?_, fun x hx ↦ ?_⟩
    · rw [isTwoOnePartition_iff, disjointUnionPartition_parts,
        Nat.Partition.indiscrete_parts (by decide)]
      intro y hy
      rcases Multiset.mem_add.mp hy with h' | h' <;> rw [Multiset.mem_singleton.mp h']
    · have hc1 : τ.partition.parts.count 1 = 0 := by rw [h]; decide
      rw [Perm.count_one_parts_partition, Fintype.card_fin] at hc1
      have hle := τ.support.card_le_univ
      rw [Fintype.card_fin] at hle
      have hsupp : τ.support = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; omega)
      exact (Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)) hx
  · rintro ⟨hsq, hfix⟩
    have hsupp : τ.support = Finset.univ := by ext x; simp [Perm.mem_support, hfix x]
    have hord : orderOf τ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by simpa [sq] using hsq)
    have hct : τ.cycleType = Multiset.replicate τ.cycleType.card 2 :=
      Multiset.eq_replicate_card.mpr fun x hx ↦ by
        have h2 := Perm.two_le_of_mem_cycleType hx
        have hd := Nat.le_of_dvd (by decide) ((Perm.dvd_of_mem_cycleType hx).trans hord)
        omega
    have hsum := τ.sum_cycleType
    rw [hct, Multiset.sum_replicate, smul_eq_mul, hsupp, Finset.card_univ, Fintype.card_fin] at hsum
    have hcard : τ.cycleType.card = 2 := by omega
    rw [Perm.parts_partition_eq_cycleType hsupp, hct, hcard]
    rfl

/-- Concrete witness showing `blockClassSum k [2] [2] ≠ centralClassSum k [2, 2]` in
$k[S_4]$ over any nontrivial semiring $k$. -/
theorem blockClassSum_ne_centralClassSum (k : Type*) [Semiring k] [Nontrivial k] :
    let μ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    blockClassSum k μ μ ≠ centralClassSum k (disjointUnionPartition μ μ) := by
  intro μ h
  let π : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hcoeff := congrArg (fun a : MonoidAlgebra k (Perm (Fin 4)) ↦ a.coeff π) h
  have hleft : (blockClassSum k μ μ).coeff π = 0 := by
    refine coeff_blockClassSum_of_not_mem_range k μ μ ?_
    rintro ⟨σ₁, σ₂, hσ⟩
    have h0 := congrArg (fun ρ : Perm (Fin 4) ↦ ρ (Fin.castAdd 2 0)) hσ
    rw [Perm.finSumPerm_apply_castAdd] at h0
    have hlt : (Fin.castAdd 2 (σ₁ 0)).val < 2 := (σ₁ 0).isLt
    have hπ0 : (π (Fin.castAdd 2 0)).val = 2 := by decide
    omega
  have hright : (centralClassSum k (disjointUnionPartition μ μ)).coeff π = 1 := by
    rw [coeff_centralClassSum, disjointUnionPartition_parts,
      Nat.Partition.indiscrete_parts (by decide)]
    rw [(parts_partition_eq_two_two_iff π).mpr ⟨by decide, by decide⟩]
    simp [Multiset.insert_eq_cons]
  rw [hleft, hright] at hcoeff
  exact zero_ne_one hcoeff

/-- Expanding $\delta(T_\mu^2 \sigma_3)$ as the number of pairs $(\tau, \rho) \in
\mathcal{C}_\mu \times \mathcal{C}_\mu$ with $\tau \rho \sigma_3 = 1$. -/
theorem groupAlgebraDelta_centralClassSum_sq_mul_of (k : Type*) [Semiring k] {n : ℕ}
    (μ : n.Partition) (σ₃ : Perm (Fin n)) :
    groupAlgebraDelta (centralClassSum k μ * centralClassSum k μ *
        MonoidAlgebra.of k (Perm (Fin n)) σ₃) =
      ((by classical exact (Finset.univ.filter fun p : Perm (Fin n) × Perm (Fin n) ↦
          p.1 ∈ (conjClassOfPartition μ).carrier ∧
            p.2 ∈ (conjClassOfPartition μ).carrier ∧ p.1 * p.2 * σ₃ = 1).card : ℕ) : k) := by
  classical
  rw [centralClassSum_def, TauCeti.classSum_eq_sum, Finset.sum_mul, Finset.sum_mul,
    groupAlgebraDelta_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul, groupAlgebraDelta_sum, ← map_mul,
    groupAlgebraDelta_of]
  have hcard :
      (Finset.univ.filter fun p : Perm (Fin n) × Perm (Fin n) ↦
          p.1 ∈ (conjClassOfPartition μ).carrier ∧
            p.2 ∈ (conjClassOfPartition μ).carrier ∧ p.1 * p.2 * σ₃ = 1).card =
        ∑ x : (conjClassOfPartition μ).carrier, ∑ y : (conjClassOfPartition μ).carrier,
          if x.1 * y.1 * σ₃ = 1 then 1 else 0 := by
    have heq :
        ((Finset.univ : Finset ((conjClassOfPartition μ).carrier ×
            (conjClassOfPartition μ).carrier)).filter
          fun q ↦ q.1.1 * q.2.1 * σ₃ = 1).card =
          ∑ x : (conjClassOfPartition μ).carrier, ∑ y : (conjClassOfPartition μ).carrier,
            if x.1 * y.1 * σ₃ = 1 then 1 else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [← heq]
    refine Finset.card_bij (fun p hp ↦
        (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩, ⟨p.2, (Finset.mem_filter.mp hp).2.2.1⟩))
      ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2.2.2⟩
    · intro p₁ _ p₂ _ h
      rw [Prod.mk.injEq, Subtype.mk.injEq, Subtype.mk.injEq] at h
      exact Prod.ext h.1 h.2
    · intro q hq
      rw [Finset.mem_filter] at hq
      exact ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2, q.2.2, hq.2⟩, rfl⟩
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

/-- For $\sigma_3 \in \mathcal{C}_\lambda$, $\delta(T_\mu^2 \sigma_3)$ equals the structure
constant $C_{\mu \mu}^{\;\;\;\lambda}$. -/
theorem groupAlgebraDelta_centralClassSum_sq_mul_of_mem (k : Type*) [Semiring k] {n : ℕ}
    {lam : n.Partition} (μ : n.Partition) {σ₃ : Perm (Fin n)}
    (hσ₃ : σ₃ ∈ (conjClassOfPartition lam).carrier) :
    groupAlgebraDelta (centralClassSum k μ * centralClassSum k μ *
        MonoidAlgebra.of k (Perm (Fin n)) σ₃) = (classStructureConstant μ μ lam : k) := by
  classical
  rw [groupAlgebraDelta_centralClassSum_sq_mul_of, classStructureConstant_def]
  rw [← inv_mem_carrier_conjClassOfPartition_iff] at hσ₃
  rw [← ConjClasses.mem_carrier_iff_mk_eq.mp hσ₃, TauCeti.structureConstant_mk_eq_card_filter]
  congr 1
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ConjClasses.mem_carrier_iff_mk_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ eq_inv_of_mul_eq_one_left h, fun h ↦ by rw [h, inv_mul_cancel]⟩

/-- Concrete $n_1 = n_2 = 2$ counterexample to the literal full-class factorization identity:
for $\mu^{(1)} = \mu^{(2)} = [2]$ and $\sigma_3^{*(1)} = \sigma_3^{*(2)} = \mathrm{finRotate}\,2$,
the full class sum $T_{[2,2]}$ satisfies $\delta(T_{[2,2]}^2 \sigma_3^*) = 2$, whereas the product
on the two blocks is $\delta(T_{[2]}^2 \sigma_3^{*(1)}) \delta(T_{[2]}^2 \sigma_3^{*(2)}) = 0$. -/
theorem counterexample_delta_disjointUnion_classSum :
    let μ₁ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    let μ₂ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    let σ₃₁ : Perm (Fin 2) := finRotate 2
    let σ₃₂ : Perm (Fin 2) := finRotate 2
    let σ₃ : Perm (Fin 4) := Perm.finSumPerm σ₃₁ σ₃₂
    groupAlgebraDelta (centralClassSum ℕ (disjointUnionPartition μ₁ μ₂) *
        centralClassSum ℕ (disjointUnionPartition μ₁ μ₂) * MonoidAlgebra.of ℕ _ σ₃) = 2 ∧
      groupAlgebraDelta (centralClassSum ℕ μ₁ * centralClassSum ℕ μ₁ * MonoidAlgebra.of ℕ _ σ₃₁) *
        groupAlgebraDelta (centralClassSum ℕ μ₂ * centralClassSum ℕ μ₂ *
          MonoidAlgebra.of ℕ _ σ₃₂) = 0 ∧
      (2 : ℕ) ≠ 0 := by
  intro μ₁ μ₂ σ₃₁ σ₃₂ σ₃
  have hlhs :
      groupAlgebraDelta (centralClassSum ℕ (disjointUnionPartition μ₁ μ₂) *
          centralClassSum ℕ (disjointUnionPartition μ₁ μ₂) * MonoidAlgebra.of ℕ _ σ₃) = 2 := by
    classical
    rw [groupAlgebraDelta_centralClassSum_sq_mul_of, Nat.cast_id]
    have hpart : ∀ π : Perm (Fin 4),
        π ∈ (conjClassOfPartition (disjointUnionPartition μ₁ μ₂)).carrier ↔
          π * π = 1 ∧ ∀ x : Fin 4, π x ≠ x := fun π ↦ by
      rw [mem_carrier_conjClassOfPartition_iff, disjointUnionPartition_parts,
        Nat.Partition.indiscrete_parts (by decide)]
      exact parts_partition_eq_two_two_iff π
    have hbij :
        (Finset.univ.filter fun p : Perm (Fin 4) × Perm (Fin 4) ↦
            p.1 ∈ (conjClassOfPartition (disjointUnionPartition μ₁ μ₂)).carrier ∧
              p.2 ∈ (conjClassOfPartition (disjointUnionPartition μ₁ μ₂)).carrier ∧
              p.1 * p.2 * σ₃ = 1).card =
          (Finset.univ.filter fun τ : Perm (Fin 4) ↦
            (τ * τ = 1 ∧ ∀ x : Fin 4, τ x ≠ x) ∧
              ((σ₃ * τ) * (σ₃ * τ) = 1 ∧ ∀ x : Fin 4, (σ₃ * τ) x ≠ x)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, (hpart p.1).mp hp.2.1, ?_⟩
        have hinv : p.2 = (σ₃ * p.1)⁻¹ :=
          calc p.2 = p.1⁻¹ * (p.1 * p.2 * σ₃) * σ₃⁻¹ := by group
            _ = (σ₃ * p.1)⁻¹ := by rw [hp.2.2.2]; group
        have hmem : σ₃ * p.1 ∈ (conjClassOfPartition (disjointUnionPartition μ₁ μ₂)).carrier := by
          rw [← inv_mem_carrier_conjClassOfPartition_iff, ← hinv]; exact hp.2.2.1
        exact (hpart (σ₃ * p.1)).mp hmem
      · intro p₁ hp₁ p₂ hp₂ h1
        rw [Finset.mem_filter] at hp₁ hp₂
        have h21 : p₁.2 = (σ₃ * p₁.1)⁻¹ :=
          calc p₁.2 = p₁.1⁻¹ * (p₁.1 * p₁.2 * σ₃) * σ₃⁻¹ := by group
            _ = (σ₃ * p₁.1)⁻¹ := by rw [hp₁.2.2.2]; group
        have h22 : p₂.2 = (σ₃ * p₂.1)⁻¹ :=
          calc p₂.2 = p₂.1⁻¹ * (p₂.1 * p₂.2 * σ₃) * σ₃⁻¹ := by group
            _ = (σ₃ * p₂.1)⁻¹ := by rw [hp₂.2.2.2]; group
        exact Prod.ext h1 (by rw [h21, h22, h1])
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        refine ⟨(τ, (σ₃ * τ)⁻¹), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hpart τ).mpr hτ.2.1, ?_, by group⟩, rfl⟩
        rw [inv_mem_carrier_conjClassOfPartition_iff]
        exact (hpart (σ₃ * τ)).mpr hτ.2.2
    have hσ₃ : σ₃ = Equiv.swap 0 1 * Equiv.swap 2 3 := by
      refine Equiv.ext fun x ↦ ?_
      fin_cases x <;> dsimp only
      · exact (Perm.finSumPerm_apply_castAdd σ₃₁ σ₃₂ 0).trans (by decide)
      · exact (Perm.finSumPerm_apply_castAdd σ₃₁ σ₃₂ 1).trans (by decide)
      · exact (Perm.finSumPerm_apply_natAdd σ₃₁ σ₃₂ 0).trans (by decide)
      · exact (Perm.finSumPerm_apply_natAdd σ₃₁ σ₃₂ 1).trans (by decide)
    let τ₁ : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let τ₂ : Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
    have hset :
        (Finset.univ.filter fun τ : Perm (Fin 4) ↦
          (τ * τ = 1 ∧ ∀ x : Fin 4, τ x ≠ x) ∧
            ((σ₃ * τ) * (σ₃ * τ) = 1 ∧ ∀ x : Fin 4, (σ₃ * τ) x ≠ x)) = {τ₁, τ₂} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hsq, hfix⟩, ⟨_, hfix'⟩⟩
        have hinv : ∀ x : Fin 4, τ (τ x) = x := fun x ↦ by
          simpa [Perm.mul_apply] using congrArg (fun ρ : Perm (Fin 4) ↦ ρ x) hsq
        obtain ⟨v0, h0⟩ : ∃ v0 : Fin 4, τ 0 = v0 := ⟨τ 0, rfl⟩
        fin_cases v0
        · exact absurd h0 (hfix 0)
        · exfalso; apply hfix' 0; rw [Perm.mul_apply, h0, hσ₃]; decide
        · have h0' : τ 0 = 2 := h0
          have h2 : τ 2 = 0 := h0' ▸ hinv 0
          obtain ⟨v1, h1⟩ : ∃ v1 : Fin 4, τ 1 = v1 := ⟨τ 1, rfl⟩
          fin_cases v1
          · exact absurd (τ.injective (h1.trans h2.symm)) (by decide)
          · exact absurd h1 (hfix 1)
          · exact absurd (τ.injective (h1.trans h0'.symm)) (by decide)
          · have h1' : τ 1 = 3 := h1
            have h3 : τ 3 = 1 := h1' ▸ hinv 1
            left; refine Equiv.ext fun x ↦ ?_
            fin_cases x
            · exact h0'.trans (by decide)
            · exact h1'.trans (by decide)
            · exact h2.trans (by decide)
            · exact h3.trans (by decide)
        · have h0' : τ 0 = 3 := h0
          have h3 : τ 3 = 0 := h0' ▸ hinv 0
          obtain ⟨v1, h1⟩ : ∃ v1 : Fin 4, τ 1 = v1 := ⟨τ 1, rfl⟩
          fin_cases v1
          · exact absurd (τ.injective (h1.trans h3.symm)) (by decide)
          · exact absurd h1 (hfix 1)
          · have h1' : τ 1 = 2 := h1
            have h2 : τ 2 = 1 := h1' ▸ hinv 1
            right; refine Equiv.ext fun x ↦ ?_
            fin_cases x
            · exact h0'.trans (by decide)
            · exact h1'.trans (by decide)
            · exact h2.trans (by decide)
            · exact h3.trans (by decide)
          · exact absurd (τ.injective (h1.trans h0'.symm)) (by decide)
      · rintro (rfl | rfl) <;> rw [hσ₃] <;> dsimp only [τ₁, τ₂] <;>
          exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    have hne : τ₁ ≠ τ₂ := by decide
    rw [hbij, hset, Finset.card_pair hne]
  have hblock :
      groupAlgebraDelta (centralClassSum ℕ μ₁ * centralClassSum ℕ μ₁ *
          MonoidAlgebra.of ℕ _ σ₃₁) = 0 := by
    classical
    rw [groupAlgebraDelta_centralClassSum_sq_mul_of, Nat.cast_id, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro ⟨τ, ρ⟩ _ ⟨hτ, hρ, hprod⟩
    have hnot : ¬ isEvenPartition μ₁ := by
      rw [isEvenPartition_iff, Nat.Partition.indiscrete_parts (by decide)]; decide
    have hσ : σ₃₁ ∈ (conjClassOfPartition μ₁).carrier := by
      rw [mem_carrier_conjClassOfPartition_iff, TauCeti.parts_partition_finRotate (by decide),
        Nat.Partition.indiscrete_parts (by decide)]
    have hsign := congrArg Perm.sign hprod
    simp only [map_mul, map_one, (sign_eq_neg_one_iff_not_isEvenPartition hτ).mpr hnot,
      (sign_eq_neg_one_iff_not_isEvenPartition hρ).mpr hnot,
      (sign_eq_neg_one_iff_not_isEvenPartition hσ).mpr hnot] at hsign
    revert hsign; decide
  exact ⟨hlhs, by rw [hblock, zero_mul], by decide⟩

/-- Exact block factorization for the square of the block-restricted class sum:
$\delta((T_{\mu^{(1)}} \circ T_{\mu^{(2)}})^2 (\sigma_3^{(1)} \circ \sigma_3^{(2)})) =
\delta(T_{\mu^{(1)}}^2 \sigma_3^{(1)}) \delta(T_{\mu^{(2)}}^2 \sigma_3^{(2)})$. -/
theorem groupAlgebraDelta_blockClassSum_sq_mul_of (k : Type*) [Semiring k] {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) (σ₃₁ : Perm (Fin n₁)) (σ₃₂ : Perm (Fin n₂)) :
    groupAlgebraDelta (blockClassSum k μ₁ μ₂ * blockClassSum k μ₁ μ₂ *
        MonoidAlgebra.of k (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) =
      groupAlgebraDelta (centralClassSum k μ₁ * centralClassSum k μ₁ *
          MonoidAlgebra.of k (Perm (Fin n₁)) σ₃₁) *
        groupAlgebraDelta (centralClassSum k μ₂ * centralClassSum k μ₂ *
          MonoidAlgebra.of k (Perm (Fin n₂)) σ₃₂) := by
  classical
  rw [blockClassSum_def, centralClassSum_def, centralClassSum_def, TauCeti.classSum_eq_sum,
    TauCeti.classSum_eq_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_mul, groupAlgebraDelta_sum, ← map_mul, Perm.finSumPerm_mul,
    groupAlgebraDelta_of, finSumPerm_eq_one_iff]
  have hsplit : ∀ (x₁ y₁ : (conjClassOfPartition μ₁).carrier)
      (x₂ y₂ : (conjClassOfPartition μ₂).carrier),
      (if x₁.1 * y₁.1 * σ₃₁ = 1 ∧ x₂.1 * y₂.1 * σ₃₂ = 1 then (1 : k) else 0) =
        (if x₁.1 * y₁.1 * σ₃₁ = 1 then (1 : k) else 0) *
          (if x₂.1 * y₂.1 * σ₃₂ = 1 then (1 : k) else 0) := fun x₁ y₁ x₂ y₂ ↦ by
    by_cases h₁ : x₁.1 * y₁.1 * σ₃₁ = 1 <;> by_cases h₂ : x₂.1 * y₂.1 * σ₃₂ = 1 <;> simp [h₁, h₂]
  simp_rw [hsplit]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_mul]
  calc ∑ x₂ : (conjClassOfPartition μ₂).carrier,
        ∑ y₁ : (conjClassOfPartition μ₁).carrier,
        ∑ y₂ : (conjClassOfPartition μ₂).carrier,
          (if x₁.1 * y₁.1 * σ₃₁ = 1 then (1 : k) else 0) *
            (if x₂.1 * y₂.1 * σ₃₂ = 1 then (1 : k) else 0)
    _ = ∑ y₁ : (conjClassOfPartition μ₁).carrier,
        ∑ x₂ : (conjClassOfPartition μ₂).carrier,
        ∑ y₂ : (conjClassOfPartition μ₂).carrier,
          (if x₁.1 * y₁.1 * σ₃₁ = 1 then (1 : k) else 0) *
            (if x₂.1 * y₂.1 * σ₃₂ = 1 then (1 : k) else 0) := Finset.sum_comm
    _ = ∑ y₁ : (conjClassOfPartition μ₁).carrier,
          (if x₁.1 * y₁.1 * σ₃₁ = 1 then (1 : k) else 0) *
            ∑ x₂ : (conjClassOfPartition μ₂).carrier,
              ∑ y₂ : (conjClassOfPartition μ₂).carrier,
                (if x₂.1 * y₂.1 * σ₃₂ = 1 then (1 : k) else 0) := by
          refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x₂ _ ↦ by rw [Finset.mul_sum]

/-- Set of block-factorization pairs $(\tau_1 \circ \tau_2, \rho_1 \circ \rho_2)$ with
$\tau_i, \rho_i \in \mathcal{C}_{\mu^{(i)}}$ and product with $\sigma_3$ equal to $1$. -/
noncomputable def blockFactorizationPairs {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) (σ₃ : Perm (Fin (n₁ + n₂))) :
    Finset (Perm (Fin (n₁ + n₂)) × Perm (Fin (n₁ + n₂))) := by
  classical
  exact Finset.univ.filter fun p ↦
    (∃ (τ₁ : Perm (Fin n₁)) (τ₂ : Perm (Fin n₂)),
      τ₁ ∈ (conjClassOfPartition μ₁).carrier ∧ τ₂ ∈ (conjClassOfPartition μ₂).carrier ∧
        p.1 = Perm.finSumPerm τ₁ τ₂) ∧
    (∃ (ρ₁ : Perm (Fin n₁)) (ρ₂ : Perm (Fin n₂)),
      ρ₁ ∈ (conjClassOfPartition μ₁).carrier ∧ ρ₂ ∈ (conjClassOfPartition μ₂).carrier ∧
        p.2 = Perm.finSumPerm ρ₁ ρ₂) ∧
    p.1 * p.2 * σ₃ = 1

theorem blockFactorizationPairs_def {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) (σ₃ : Perm (Fin (n₁ + n₂))) :
    blockFactorizationPairs μ₁ μ₂ σ₃ = (by classical exact Finset.univ.filter fun p ↦
      (∃ (τ₁ : Perm (Fin n₁)) (τ₂ : Perm (Fin n₂)),
        τ₁ ∈ (conjClassOfPartition μ₁).carrier ∧ τ₂ ∈ (conjClassOfPartition μ₂).carrier ∧
          p.1 = Perm.finSumPerm τ₁ τ₂) ∧
      (∃ (ρ₁ : Perm (Fin n₁)) (ρ₂ : Perm (Fin n₂)),
        ρ₁ ∈ (conjClassOfPartition μ₁).carrier ∧ ρ₂ ∈ (conjClassOfPartition μ₂).carrier ∧
          p.2 = Perm.finSumPerm ρ₁ ρ₂) ∧
      p.1 * p.2 * σ₃ = 1) := rfl

@[simp, grind =]
theorem mem_blockFactorizationPairs {n₁ n₂ : ℕ}
    {μ₁ : n₁.Partition} {μ₂ : n₂.Partition} {σ₃ : Perm (Fin (n₁ + n₂))}
    {p : Perm (Fin (n₁ + n₂)) × Perm (Fin (n₁ + n₂))} :
    p ∈ blockFactorizationPairs μ₁ μ₂ σ₃ ↔
      (∃ (τ₁ : Perm (Fin n₁)) (τ₂ : Perm (Fin n₂)),
        τ₁ ∈ (conjClassOfPartition μ₁).carrier ∧ τ₂ ∈ (conjClassOfPartition μ₂).carrier ∧
          p.1 = Perm.finSumPerm τ₁ τ₂) ∧
      (∃ (ρ₁ : Perm (Fin n₁)) (ρ₂ : Perm (Fin n₂)),
        ρ₁ ∈ (conjClassOfPartition μ₁).carrier ∧ ρ₂ ∈ (conjClassOfPartition μ₂).carrier ∧
          p.2 = Perm.finSumPerm ρ₁ ρ₂) ∧
      p.1 * p.2 * σ₃ = 1 := by
  classical simp [blockFactorizationPairs_def]

/-- When $\mu^{(1)} \sqcup \mu^{(2)} = \mu$, `blockFactorizationPairs` embeds inside the full
square-factorization pairs for $\mathcal{C}_\mu$. -/
theorem blockFactorizationPairs_subset {n₁ n₂ : ℕ}
    {μ₁ : n₁.Partition} {μ₂ : n₂.Partition} {μ : (n₁ + n₂).Partition}
    (hμ : disjointUnionPartition μ₁ μ₂ = μ) (σ₃ : Perm (Fin (n₁ + n₂))) :
    blockFactorizationPairs μ₁ μ₂ σ₃ ⊆
      (by classical exact Finset.univ.filter fun p : Perm (Fin (n₁ + n₂)) × Perm (Fin (n₁ + n₂)) ↦
        p.1 ∈ (conjClassOfPartition μ).carrier ∧
          p.2 ∈ (conjClassOfPartition μ).carrier ∧ p.1 * p.2 * σ₃ = 1) := by
  classical
  intro p hp
  obtain ⟨⟨τ₁, τ₂, hτ₁, hτ₂, hp₁⟩, ⟨ρ₁, ρ₂, hρ₁, hρ₂, hp₂⟩, hprod⟩ :=
    mem_blockFactorizationPairs.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hprod⟩
  · rw [hp₁, ← hμ]; exact finSumPerm_mem_conjClassOfPartition hτ₁ hτ₂
  · rw [hp₂, ← hμ]; exact finSumPerm_mem_conjClassOfPartition hρ₁ hρ₂

/-- Across distinct ordered pairs $(\mu^{(1)}, \mu^{(2)}) \in \mathrm{Partition}(n_1) \times
\mathrm{Partition}(n_2)$ (in particular, across any fiber $\mu^{(1)} \sqcup \mu^{(2)} = \mu$),
the sets `blockFactorizationPairs` are pairwise disjoint because `Perm.finSumPerm` uniquely
determines both block components and hence their cycle types. -/
theorem pairwiseDisjoint_blockFactorizationPairs {n₁ n₂ : ℕ}
    (μ : (n₁ + n₂).Partition) (σ₃ : Perm (Fin (n₁ + n₂))) :
    Set.PairwiseDisjoint
      ((Finset.univ.filter fun q : n₁.Partition × n₂.Partition ↦
        disjointUnionPartition q.1 q.2 = μ : Finset _) : Set (n₁.Partition × n₂.Partition))
      fun q ↦ blockFactorizationPairs q.1 q.2 σ₃ := by
  intro q₁ _ q₂ _ hne
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
  obtain ⟨⟨τ₁, τ₂, hτ₁, hτ₂, hp₁1⟩, _, _⟩ := mem_blockFactorizationPairs.mp hp₁
  obtain ⟨⟨τ₁', τ₂', hτ₁', hτ₂', hp₂1⟩, _, _⟩ := mem_blockFactorizationPairs.mp hp₂
  obtain ⟨rfl, rfl⟩ := finSumPerm_inj (hp₁1.symm.trans hp₂1)
  exact Prod.ext
    (conjClassOfPartition_inj.mp ((ConjClasses.mem_carrier_iff_mk_eq.mp hτ₁).symm.trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hτ₁')))
    (conjClassOfPartition_inj.mp ((ConjClasses.mem_carrier_iff_mk_eq.mp hτ₂).symm.trans
      (ConjClasses.mem_carrier_iff_mk_eq.mp hτ₂')))

/-- Cardinality of `blockFactorizationPairs` equals the block class-sum delta count. -/
theorem card_blockFactorizationPairs {n₁ n₂ : ℕ}
    (μ₁ : n₁.Partition) (μ₂ : n₂.Partition) (σ₃₁ : Perm (Fin n₁)) (σ₃₂ : Perm (Fin n₂)) :
    (blockFactorizationPairs μ₁ μ₂ (Perm.finSumPerm σ₃₁ σ₃₂)).card =
      groupAlgebraDelta (blockClassSum ℕ μ₁ μ₂ * blockClassSum ℕ μ₁ μ₂ *
        MonoidAlgebra.of ℕ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) := by
  classical
  rw [groupAlgebraDelta_blockClassSum_sq_mul_of, groupAlgebraDelta_centralClassSum_sq_mul_of,
    groupAlgebraDelta_centralClassSum_sq_mul_of, Nat.cast_id, Nat.cast_id, ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun p _ ↦ (Perm.finSumPerm p.1.1 p.2.1, Perm.finSumPerm p.1.2 p.2.2)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine mem_blockFactorizationPairs.mpr ⟨⟨p.1.1, p.2.1, hp.1.2.1, hp.2.2.1, rfl⟩,
      ⟨p.1.2, p.2.2, hp.1.2.2.1, hp.2.2.2.1, rfl⟩, ?_⟩
    rw [Perm.finSumPerm_mul, Perm.finSumPerm_mul, hp.1.2.2.2, hp.2.2.2.2, Perm.finSumPerm_one]
  · intro p q _ _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (finSumPerm_inj h.1).1 (finSumPerm_inj h.2).1)
      (Prod.ext (finSumPerm_inj h.1).2 (finSumPerm_inj h.2).2)
  · intro p hp
    obtain ⟨⟨τ₁, τ₂, hτ₁, hτ₂, hp₁⟩, ⟨ρ₁, ρ₂, hρ₁, hρ₂, hp₂⟩, hprod⟩ :=
      mem_blockFactorizationPairs.mp hp
    rw [hp₁, hp₂, Perm.finSumPerm_mul, Perm.finSumPerm_mul, finSumPerm_eq_one_iff] at hprod
    exact ⟨((τ₁, ρ₁), (τ₂, ρ₂)), Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₁, hρ₁, hprod.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ₂, hρ₂, hprod.2⟩⟩,
      Prod.ext hp₁.symm hp₂.symm⟩

/-- Summing block-restricted square counts over the fiber $\mu^{(1)} \sqcup \mu^{(2)} = \mu$
is bounded above by the full class-sum square count at $\mu$. -/
theorem sum_delta_blockClassSum_le_delta_centralClassSum {n₁ n₂ : ℕ}
    (μ : (n₁ + n₂).Partition) (σ₃₁ : Perm (Fin n₁)) (σ₃₂ : Perm (Fin n₂)) :
    ∑ q ∈ Finset.univ.filter (fun q : n₁.Partition × n₂.Partition ↦
        disjointUnionPartition q.1 q.2 = μ),
      groupAlgebraDelta (blockClassSum ℕ q.1 q.2 * blockClassSum ℕ q.1 q.2 *
        MonoidAlgebra.of ℕ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) ≤
      groupAlgebraDelta (centralClassSum ℕ μ * centralClassSum ℕ μ *
        MonoidAlgebra.of ℕ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) := by
  classical
  have hcard :
      ∑ q ∈ Finset.univ.filter (fun q : n₁.Partition × n₂.Partition ↦
          disjointUnionPartition q.1 q.2 = μ),
        groupAlgebraDelta (blockClassSum ℕ q.1 q.2 * blockClassSum ℕ q.1 q.2 *
          MonoidAlgebra.of ℕ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) =
      ((Finset.univ.filter (fun q : n₁.Partition × n₂.Partition ↦
          disjointUnionPartition q.1 q.2 = μ)).biUnion
        fun q ↦ blockFactorizationPairs q.1 q.2 (Perm.finSumPerm σ₃₁ σ₃₂)).card := by
    rw [Finset.card_biUnion (pairwiseDisjoint_blockFactorizationPairs μ (Perm.finSumPerm σ₃₁ σ₃₂))]
    exact Finset.sum_congr rfl fun q _ ↦ (card_blockFactorizationPairs q.1 q.2 σ₃₁ σ₃₂).symm
  rw [hcard, groupAlgebraDelta_centralClassSum_sq_mul_of, Nat.cast_id]
  refine Finset.card_le_card ?_
  rw [Finset.biUnion_subset_iff_forall_subset]
  exact fun q hq ↦
    blockFactorizationPairs_subset (Finset.mem_filter.mp hq).2 (Perm.finSumPerm σ₃₁ σ₃₂)

/-- The factorized lower-bound sum $G_{\mathrm{fac}}$ associated with a decomposition
$\lambda^{(1)} \sqcup \lambda^{(2)}$:
$$\sum_{\mu^{(1)} \vdash n_1} \sum_{\mu^{(2)} \vdash n_2}
\frac{\lvert \mathcal{C}_{\lambda^{(1)} \sqcup \lambda^{(2)}} \rvert}
{\lvert \mathcal{C}_{\mu^{(1)} \sqcup \mu^{(2)}} \rvert}
C_{\mu^{(1)} \mu^{(1)}}^{\;\;\;\lambda^{(1)}} C_{\mu^{(2)} \mu^{(2)}}^{\;\;\;\lambda^{(2)}}.$$
-/
noncomputable def factorizedColumnSum {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) : ℚ :=
  ∑ μ₁ : n₁.Partition, ∑ μ₂ : n₂.Partition,
    ((classSize (disjointUnionPartition lam₁ lam₂) : ℚ) /
        classSize (disjointUnionPartition μ₁ μ₂)) *
      (classStructureConstant μ₁ μ₁ lam₁ : ℚ) * (classStructureConstant μ₂ μ₂ lam₂ : ℚ)

theorem factorizedColumnSum_def {n₁ n₂ : ℕ} (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    factorizedColumnSum lam₁ lam₂ =
      ∑ μ₁ : n₁.Partition, ∑ μ₂ : n₂.Partition,
        ((classSize (disjointUnionPartition lam₁ lam₂) : ℚ) /
            classSize (disjointUnionPartition μ₁ μ₂)) *
          (classStructureConstant μ₁ μ₁ lam₁ : ℚ) *
          (classStructureConstant μ₂ μ₂ lam₂ : ℚ) := rfl

/-- Kronecker-delta expansion of `factorizedColumnSum` at block representatives
$\sigma_3^{(1)} \in \mathcal{C}_{\lambda^{(1)}}$ and
$\sigma_3^{(2)} \in \mathcal{C}_{\lambda^{(2)}}$. -/
theorem factorizedColumnSum_eq_sum_delta {n₁ n₂ : ℕ}
    {lam₁ : n₁.Partition} {lam₂ : n₂.Partition} {σ₃₁ : Perm (Fin n₁)} {σ₃₂ : Perm (Fin n₂)}
    (hσ₃₁ : σ₃₁ ∈ (conjClassOfPartition lam₁).carrier)
    (hσ₃₂ : σ₃₂ ∈ (conjClassOfPartition lam₂).carrier) :
    factorizedColumnSum lam₁ lam₂ =
      ∑ μ₁ : n₁.Partition, ∑ μ₂ : n₂.Partition,
        ((classSize (disjointUnionPartition lam₁ lam₂) : ℚ) /
            classSize (disjointUnionPartition μ₁ μ₂)) *
          groupAlgebraDelta (centralClassSum ℚ μ₁ * centralClassSum ℚ μ₁ *
            MonoidAlgebra.of ℚ (Perm (Fin n₁)) σ₃₁) *
          groupAlgebraDelta (centralClassSum ℚ μ₂ * centralClassSum ℚ μ₂ *
            MonoidAlgebra.of ℚ (Perm (Fin n₂)) σ₃₂) := by
  rw [factorizedColumnSum_def]
  refine Finset.sum_congr rfl fun μ₁ _ ↦ Finset.sum_congr rfl fun μ₂ _ ↦ ?_
  rw [groupAlgebraDelta_centralClassSum_sq_mul_of_mem ℚ μ₁ hσ₃₁,
    groupAlgebraDelta_centralClassSum_sq_mul_of_mem ℚ μ₂ hσ₃₂]

/-- Repaired block-class-sum expression of `factorizedColumnSum` in terms of `blockClassSum`. -/
theorem factorizedColumnSum_eq_sum_delta_blockClassSum {n₁ n₂ : ℕ}
    {lam₁ : n₁.Partition} {lam₂ : n₂.Partition} {σ₃₁ : Perm (Fin n₁)} {σ₃₂ : Perm (Fin n₂)}
    (hσ₃₁ : σ₃₁ ∈ (conjClassOfPartition lam₁).carrier)
    (hσ₃₂ : σ₃₂ ∈ (conjClassOfPartition lam₂).carrier) :
    factorizedColumnSum lam₁ lam₂ =
      ∑ μ₁ : n₁.Partition, ∑ μ₂ : n₂.Partition,
        ((classSize (disjointUnionPartition lam₁ lam₂) : ℚ) /
            classSize (disjointUnionPartition μ₁ μ₂)) *
          groupAlgebraDelta (blockClassSum ℚ μ₁ μ₂ * blockClassSum ℚ μ₁ μ₂ *
            MonoidAlgebra.of ℚ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) := by
  rw [factorizedColumnSum_eq_sum_delta hσ₃₁ hσ₃₂]
  refine Finset.sum_congr rfl fun μ₁ _ ↦ Finset.sum_congr rfl fun μ₂ _ ↦ ?_
  rw [groupAlgebraDelta_blockClassSum_sq_mul_of, mul_assoc]

/-- Lower bound $G_{\mathrm{fac}} \le G_{\lambda^{(1)} \sqcup \lambda^{(2)}}$ proved by grouping
block-factorization pairs fiberwise over $\mu = \mu^{(1)} \sqcup \mu^{(2)}$. -/
theorem factorizedColumnSum_le_columnSum {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    factorizedColumnSum lam₁ lam₂ ≤ columnSum (disjointUnionPartition lam₁ lam₂) := by
  obtain ⟨σ₃₁, hσ₃₁⟩ := ConjClasses.exists_rep (conjClassOfPartition lam₁)
  obtain ⟨σ₃₂, hσ₃₂⟩ := ConjClasses.exists_rep (conjClassOfPartition lam₂)
  have hσ₃₁' := ConjClasses.mem_carrier_iff_mk_eq.mpr hσ₃₁
  have hσ₃₂' := ConjClasses.mem_carrier_iff_mk_eq.mpr hσ₃₂
  have hσ₃' := finSumPerm_mem_conjClassOfPartition hσ₃₁' hσ₃₂'
  rw [factorizedColumnSum_eq_sum_delta_blockClassSum hσ₃₁' hσ₃₂', ← Fintype.sum_prod_type']
  have hcast : ∀ (μ₁ : n₁.Partition) (μ₂ : n₂.Partition),
      groupAlgebraDelta (blockClassSum ℚ μ₁ μ₂ * blockClassSum ℚ μ₁ μ₂ *
        MonoidAlgebra.of ℚ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) =
        ((groupAlgebraDelta (blockClassSum ℕ μ₁ μ₂ * blockClassSum ℕ μ₁ μ₂ *
          MonoidAlgebra.of ℕ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) : ℕ) : ℚ) := by
    intro μ₁ μ₂
    rw [groupAlgebraDelta_blockClassSum_sq_mul_of, groupAlgebraDelta_blockClassSum_sq_mul_of,
      groupAlgebraDelta_centralClassSum_sq_mul_of_mem ℚ _ hσ₃₁',
      groupAlgebraDelta_centralClassSum_sq_mul_of_mem ℚ _ hσ₃₂',
      groupAlgebraDelta_centralClassSum_sq_mul_of_mem ℕ _ hσ₃₁',
      groupAlgebraDelta_centralClassSum_sq_mul_of_mem ℕ _ hσ₃₂', Nat.cast_mul, Nat.cast_id,
      Nat.cast_id]
  simp_rw [hcast]
  rw [← Finset.sum_fiberwise Finset.univ
    (fun q : n₁.Partition × n₂.Partition ↦ disjointUnionPartition q.1 q.2)]
  have hfib :
      ∑ μ : (n₁ + n₂).Partition,
          ∑ q ∈ Finset.univ.filter (fun q : n₁.Partition × n₂.Partition ↦
              disjointUnionPartition q.1 q.2 = μ),
            ((classSize (disjointUnionPartition lam₁ lam₂) : ℚ) /
                classSize (disjointUnionPartition q.1 q.2)) *
              ((groupAlgebraDelta (blockClassSum ℕ q.1 q.2 * blockClassSum ℕ q.1 q.2 *
                MonoidAlgebra.of ℕ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) : ℕ) : ℚ) ≤
        ∑ μ : (n₁ + n₂).Partition,
          ((classSize (disjointUnionPartition lam₁ lam₂) : ℚ) / classSize μ) *
            (classStructureConstant μ μ (disjointUnionPartition lam₁ lam₂) : ℚ) := by
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    have hcongr :
        ∑ q ∈ Finset.univ.filter (fun q : n₁.Partition × n₂.Partition ↦
            disjointUnionPartition q.1 q.2 = μ),
          ((classSize (disjointUnionPartition lam₁ lam₂) : ℚ) /
              classSize (disjointUnionPartition q.1 q.2)) *
            ((groupAlgebraDelta (blockClassSum ℕ q.1 q.2 * blockClassSum ℕ q.1 q.2 *
              MonoidAlgebra.of ℕ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) : ℕ) : ℚ) =
          ((classSize (disjointUnionPartition lam₁ lam₂) : ℚ) / classSize μ) *
            ∑ q ∈ Finset.univ.filter (fun q : n₁.Partition × n₂.Partition ↦
                disjointUnionPartition q.1 q.2 = μ),
              ((groupAlgebraDelta (blockClassSum ℕ q.1 q.2 * blockClassSum ℕ q.1 q.2 *
                MonoidAlgebra.of ℕ (Perm (Fin (n₁ + n₂))) (Perm.finSumPerm σ₃₁ σ₃₂)) : ℕ) :
                  ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hnat := sum_delta_blockClassSum_le_delta_centralClassSum μ σ₃₁ σ₃₂
    rw [groupAlgebraDelta_centralClassSum_sq_mul_of_mem ℕ μ hσ₃', Nat.cast_id] at hnat
    exact_mod_cast hnat
  refine hfib.trans_eq ?_
  rw [columnSum_eq_sum_classStructureConstant]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [classStructureConstant_eq_mul_div_classSize μ μ (disjointUnionPartition lam₁ lam₂)]
  have hμ : (classSize μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos μ).ne'
  field_simp

/-- Lower bound on `factorizedColumnSum` in terms of $G_{\lambda^{(1)}} G_{\lambda^{(2)}}$
weighted by the centralizer ratio
$\frac{z_{\lambda^{(1)}} z_{\lambda^{(2)}}}{z_{\lambda^{(1)} \sqcup \lambda^{(2)}}}$. -/
theorem zPart_ratio_mul_columnSum_le_factorizedColumnSum {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    ((TauCeti.zPart lam₁ * TauCeti.zPart lam₂ : ℚ) /
        TauCeti.zPart (disjointUnionPartition lam₁ lam₂)) *
      columnSum lam₁ * columnSum lam₂ ≤
      factorizedColumnSum lam₁ lam₂ := by
  have hrw :
      factorizedColumnSum lam₁ lam₂ =
        ((TauCeti.zPart lam₁ * TauCeti.zPart lam₂ : ℚ) /
            TauCeti.zPart (disjointUnionPartition lam₁ lam₂)) *
          ∑ μ₁ : n₁.Partition, ∑ μ₂ : n₂.Partition,
            ((TauCeti.zPart (disjointUnionPartition μ₁ μ₂) : ℚ) /
                (TauCeti.zPart μ₁ * TauCeti.zPart μ₂)) *
              (classStructureConstant μ₁ lam₁ μ₁ : ℚ) *
              (classStructureConstant μ₂ lam₂ μ₂ : ℚ) := by
    rw [factorizedColumnSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ₂ _ ↦ ?_
    rw [classStructureConstant_eq_mul_div_classSize lam₁ μ₁ μ₁,
      classStructureConstant_eq_mul_div_classSize lam₂ μ₂ μ₂,
      classSize_disjointUnion_div_eq lam₁ lam₂ μ₁ μ₂,
      classStructureConstant_comm lam₁ μ₁, classStructureConstant_comm lam₂ μ₂]
    have hcl₁ : (classSize lam₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos _).ne'
    have hcl₂ : (classSize lam₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos _).ne'
    have hcm₁ : (classSize μ₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos _).ne'
    have hcm₂ : (classSize μ₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos _).ne'
    field_simp
  rw [hrw, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [columnSum_eq_sum_classStructureConstant, columnSum_eq_sum_classStructureConstant,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun μ₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun μ₂ _ ↦ ?_
  have h1 := one_le_zPart_disjointUnionPartition_div μ₁ μ₂
  have hc1 : (0 : ℚ) ≤ (classStructureConstant μ₁ lam₁ μ₁ : ℚ) := Nat.cast_nonneg _
  have hc2 : (0 : ℚ) ≤ (classStructureConstant μ₂ lam₂ μ₂ : ℚ) := Nat.cast_nonneg _
  simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right h1 (mul_nonneg hc1 hc2)

/-- Disjoint-union lower bound on `columnSum`:
$\frac{z_{\lambda^{(1)}} z_{\lambda^{(2)}}}{z_{\lambda^{(1)} \sqcup \lambda^{(2)}}}
G_{\lambda^{(1)}} G_{\lambda^{(2)}} \le G_{\lambda^{(1)} \sqcup \lambda^{(2)}}$. -/
theorem zPart_ratio_mul_columnSum_le {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    ((TauCeti.zPart lam₁ * TauCeti.zPart lam₂ : ℚ) /
        TauCeti.zPart (disjointUnionPartition lam₁ lam₂)) *
      columnSum lam₁ * columnSum lam₂ ≤
      columnSum (disjointUnionPartition lam₁ lam₂) :=
  (zPart_ratio_mul_columnSum_le_factorizedColumnSum lam₁ lam₂).trans
    (factorizedColumnSum_le_columnSum lam₁ lam₂)

/-! ### 3. Rescaled Column Sum, Super-Multiplicativity, and Log Super-Additivity -/

/-- The **rescaled column sum** $F_\lambda := z_\lambda G_\lambda \in \mathbb{Q}$ of a partition
$\lambda \vdash n$. -/
noncomputable def rescaledColumnSum {n : ℕ} (lam : n.Partition) : ℚ :=
  (TauCeti.zPart lam : ℚ) * columnSum lam

theorem rescaledColumnSum_def {n : ℕ} (lam : n.Partition) :
    rescaledColumnSum lam = (TauCeti.zPart lam : ℚ) * columnSum lam := rfl

/-- Natural-number form $z_\lambda \sum_{\mu \vdash n} C_{\mu \lambda}^{\;\;\;\mu} \in
\mathbb{N}$ of the rescaled column sum. -/
noncomputable def rescaledColumnSumNat {n : ℕ} (lam : n.Partition) : ℕ :=
  TauCeti.zPart lam * columnSumNat lam

theorem rescaledColumnSumNat_def {n : ℕ} (lam : n.Partition) :
    rescaledColumnSumNat lam = TauCeti.zPart lam * columnSumNat lam := rfl

@[simp, grind =]
theorem cast_rescaledColumnSumNat {n : ℕ} (lam : n.Partition) :
    (rescaledColumnSumNat lam : ℚ) = rescaledColumnSum lam := by
  rw [rescaledColumnSumNat_def, rescaledColumnSum_def, Nat.cast_mul, cast_columnSumNat]

/-- Character-table expression $F_\lambda = n! \sum_{R \vdash n} \frac{\chi^R_\lambda}{d_R}$
for the rescaled column sum. -/
theorem rescaledColumnSum_eq_factorial_mul_sum {n : ℕ} (lam : n.Partition) :
    rescaledColumnSum lam =
      (n ! : ℚ) * ∑ R : n.Partition,
        (TauCeti.spechtCharValue R lam : ℚ) /
          (Module.finrank ℂ (TauCeti.spechtModuleℂ R) : ℚ) := by
  rw [rescaledColumnSum_def, columnSum_def, Finset.mul_sum]
  have hsum :
      ∑ R : n.Partition, (TauCeti.zPart lam : ℚ) * normalizedCentralChar R lam =
        ∑ R : n.Partition, (n ! : ℚ) *
          ((TauCeti.spechtCharValue R lam : ℚ) /
            (Module.finrank ℂ (TauCeti.spechtModuleℂ R) : ℚ)) := by
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [normalizedCentralChar_def]
    have hdeg : (Module.finrank ℂ (TauCeti.spechtModuleℂ R) : ℚ) =
        (TauCeti.spechtChar R 1 : ℚ) := by
      rw [TauCeti.finrank_spechtModuleℂ, TauCeti.spechtChar_one]; norm_cast
    have hcz : (TauCeti.zPart lam : ℚ) * (classSize lam : ℚ) = (n ! : ℚ) := by
      exact_mod_cast (mul_comm _ _).trans (classSize_mul_zPart lam)
    rw [hdeg]
    calc (TauCeti.zPart lam : ℚ) *
          ((classSize lam : ℚ) * (TauCeti.spechtCharValue R lam : ℚ) /
            (TauCeti.spechtChar R 1 : ℚ))
      _ = ((TauCeti.zPart lam : ℚ) * (classSize lam : ℚ)) *
            ((TauCeti.spechtCharValue R lam : ℚ) / (TauCeti.spechtChar R 1 : ℚ)) := by ring
      _ = (n ! : ℚ) *
            ((TauCeti.spechtCharValue R lam : ℚ) / (TauCeti.spechtChar R 1 : ℚ)) := by rw [hcz]
  rw [hsum, ← Finset.mul_sum]

/-- Twisted-conjugation combinatorial interpretation: for any $\sigma \in \mathcal{C}_\lambda$,
$F_\lambda$ counts pairs $(x, g) \in S_n \times S_n$ satisfying $x (g x g^{-1}) \sigma = 1$. -/
theorem rescaledColumnSumNat_eq_card_twistedConjugator {n : ℕ} (lam : n.Partition)
    {σ : Perm (Fin n)} (hσ : σ ∈ (conjClassOfPartition lam).carrier) :
    rescaledColumnSumNat lam =
      Nat.card {p : Perm (Fin n) × Perm (Fin n) // p.1 * (p.2 * p.1 * p.2⁻¹) * σ = 1} := by
  classical
  let S : Finset (Perm (Fin n) × Perm (Fin n)) :=
    Finset.univ.filter fun p ↦ p.1 * (p.2 * p.1 * p.2⁻¹) * σ = 1
  have hS : Nat.card {p : Perm (Fin n) × Perm (Fin n) //
      p.1 * (p.2 * p.1 * p.2⁻¹) * σ = 1} = S.card := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_of_subtype S (by simp [S])
  let pairSet : n.Partition → Finset (Perm (Fin n) × Perm (Fin n)) := fun μ ↦
    Finset.univ.filter fun q ↦
      q.1 ∈ (conjClassOfPartition μ).carrier ∧
        q.2 ∈ (conjClassOfPartition μ).carrier ∧ q.1 * q.2 * σ = 1
  let T : Finset (Σ μ : n.Partition, Perm (Fin n) × Perm (Fin n)) := Finset.univ.sigma pairSet
  let proj : Perm (Fin n) × Perm (Fin n) → Σ μ : n.Partition, Perm (Fin n) × Perm (Fin n) :=
    fun p ↦ ⟨(TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk p.1),
      (p.1, p.2 * p.1 * p.2⁻¹)⟩
  have hmaps : ∀ p ∈ S, proj p ∈ T := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_sigma]
    refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, hp.2⟩⟩
    · rw [ConjClasses.mem_carrier_iff_mk_eq, conjClassOfPartition_def, Equiv.apply_symm_apply]
    · rw [ConjClasses.mem_carrier_iff_mk_eq, conjClassOfPartition_def, Equiv.apply_symm_apply]
      exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨p.2, rfl⟩)).symm
  have hfib : ∀ t ∈ T, {p ∈ S | proj p = t}.card = TauCeti.zPart t.1 := by
    rintro ⟨μ, x, y⟩ ht
    rw [Finset.mem_sigma, Finset.mem_filter] at ht
    obtain ⟨_, hx, hy, hprod⟩ := ht.2
    obtain ⟨g₀, hg₀⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hx).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hy).symm))
    have hcent : Fintype.card (Subgroup.centralizer {x}) = TauCeti.zPart μ := by
      rw [Fintype.card_eq_nat_card, TauCeti.nat_card_centralizer_eq_zPart]
      exact TauCeti.zPart_congr (mem_carrier_conjClassOfPartition_iff.mp hx)
    rw [← hcent, ← Finset.card_univ]
    refine Finset.card_bij (fun p hp ↦ ⟨g₀⁻¹ * p.2, by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz; rw [Set.mem_singleton_iff.mp hz]
      have hp' := (Finset.mem_filter.mp hp).2
      have hx' : p.1 = x := congrArg (fun q ↦ q.snd.1) hp'
      have hy' : p.2 * x * p.2⁻¹ = y := hx' ▸ congrArg (fun q ↦ q.snd.2) hp'
      calc x * (g₀⁻¹ * p.2) = g₀⁻¹ * (g₀ * x * g₀⁻¹) * p.2 := by group
        _ = g₀⁻¹ * (p.2 * x * p.2⁻¹) * p.2 := by rw [hg₀, hy']
        _ = (g₀⁻¹ * p.2) * x := by group⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 : p₁.1 = x := congrArg (fun q ↦ q.snd.1) (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 = x := congrArg (fun q ↦ q.snd.1) (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h2.symm) (mul_left_cancel (congrArg Subtype.val h))
    · rintro ⟨c, hc⟩ _
      have hcx : c * x = x * c := (Subgroup.mem_centralizer_iff.mp hc x (Set.mem_singleton _)).symm
      have hconj_gc : (g₀ * c) * x * (g₀ * c)⁻¹ = y := by
        calc (g₀ * c) * x * (g₀ * c)⁻¹ = g₀ * (c * x) * c⁻¹ * g₀⁻¹ := by group
          _ = g₀ * (x * c) * c⁻¹ * g₀⁻¹ := by rw [hcx]
          _ = g₀ * x * g₀⁻¹ := by group
          _ = y := hg₀
      refine ⟨(x, g₀ * c), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hconj_gc, hprod]⟩, ?_⟩, Subtype.ext (by group)⟩
      have hmk : (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk x) = μ := by
        rw [ConjClasses.mem_carrier_iff_mk_eq.mp hx, conjClassOfPartition_def,
          Equiv.symm_apply_apply]
      dsimp only [proj]; rw [hmk, hconj_gc]
  rw [hS, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib]
  dsimp only [T]
  rw [Finset.sum_sigma, rescaledColumnSumNat_def, columnSumNat_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  dsimp only
  rw [Finset.sum_const, smul_eq_mul]
  have hpair : (pairSet μ).card = classStructureConstant μ μ lam := by
    have h := groupAlgebraDelta_centralClassSum_sq_mul_of_mem ℕ μ hσ
    rw [groupAlgebraDelta_centralClassSum_sq_mul_of, Nat.cast_id, Nat.cast_id] at h
    rw [← h]
  rw [hpair]
  symm
  refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) ?_
  calc (classStructureConstant μ μ lam * TauCeti.zPart μ) * (n !)
    _ = (classStructureConstant μ μ lam * classSize lam) * TauCeti.zPart μ * TauCeti.zPart lam := by
        rw [← classSize_mul_zPart lam]; ring
    _ = (TauCeti.zPart lam * classStructureConstant μ lam μ) * (classSize μ * TauCeti.zPart μ) := by
        rw [← classStructureConstant_mul_classSize μ μ lam]; ring
    _ = (TauCeti.zPart lam * classStructureConstant μ lam μ) * (n !) := by
        rw [classSize_mul_zPart μ]

/-- Super-multiplicativity of the rescaled column sum under disjoint union of partitions:
$F_{\lambda^{(1)}} F_{\lambda^{(2)}} \le F_{\lambda^{(1)} \sqcup \lambda^{(2)}}$. -/
theorem rescaledColumnSum_disjointUnionPartition_ge {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    rescaledColumnSum lam₁ * rescaledColumnSum lam₂ ≤
      rescaledColumnSum (disjointUnionPartition lam₁ lam₂) := by
  have hz : (0 : ℚ) < TauCeti.zPart (disjointUnionPartition lam₁ lam₂) :=
    Nat.cast_pos.mpr (TauCeti.zPart_pos _)
  have h := mul_le_mul_of_nonneg_left (zPart_ratio_mul_columnSum_le lam₁ lam₂) hz.le
  rw [rescaledColumnSum_def, rescaledColumnSum_def, rescaledColumnSum_def]
  refine le_trans (le_of_eq ?_) h
  field_simp [hz.ne']

/-- Natural-number super-multiplicativity of the rescaled column sum under disjoint union of
partitions. -/
theorem rescaledColumnSumNat_disjointUnionPartition_ge {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition) :
    rescaledColumnSumNat lam₁ * rescaledColumnSumNat lam₂ ≤
      rescaledColumnSumNat (disjointUnionPartition lam₁ lam₂) := by
  rw [← Nat.cast_le (α := ℚ), Nat.cast_mul, cast_rescaledColumnSumNat,
    cast_rescaledColumnSumNat, cast_rescaledColumnSumNat]
  exact rescaledColumnSum_disjointUnionPartition_ge lam₁ lam₂

/-- Logarithmic super-additivity of the rescaled column sum under disjoint union of partitions,
for partitions with strictly positive rescaled column sums:
$\log F_{\lambda^{(1)}} + \log F_{\lambda^{(2)}} \le
\log F_{\lambda^{(1)} \sqcup \lambda^{(2)}}$. -/
theorem log_rescaledColumnSum_add_le {n₁ n₂ : ℕ}
    (lam₁ : n₁.Partition) (lam₂ : n₂.Partition)
    (h₁ : 0 < rescaledColumnSum lam₁) (h₂ : 0 < rescaledColumnSum lam₂) :
    Real.log (rescaledColumnSum lam₁ : ℝ) + Real.log (rescaledColumnSum lam₂ : ℝ) ≤
      Real.log (rescaledColumnSum (disjointUnionPartition lam₁ lam₂) : ℝ) := by
  have hr₁ : (0 : ℝ) < (rescaledColumnSum lam₁ : ℝ) := by exact_mod_cast h₁
  have hr₂ : (0 : ℝ) < (rescaledColumnSum lam₂ : ℝ) := by exact_mod_cast h₂
  rw [← Real.log_mul hr₁.ne' hr₂.ne']
  refine Real.log_le_log (mul_pos hr₁ hr₂) ?_
  exact_mod_cast rescaledColumnSum_disjointUnionPartition_ge lam₁ lam₂

/-- Centralizer order $z_{[1^n]} = n!$ of the identity partition $[1^n]$. -/
theorem zPart_ones (n : ℕ) : TauCeti.zPart (TauCeti.Nat.Partition.ones n) = n ! := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [TauCeti.zPart_def]
  · have hsub : (TauCeti.Nat.Partition.ones n).parts.toFinset ⊆ ({1} : Finset ℕ) := by
      intro x hx
      rw [Multiset.mem_toFinset, TauCeti.Nat.Partition.ones_parts] at hx
      exact Finset.mem_singleton.mpr (Multiset.eq_of_mem_replicate hx)
    rw [TauCeti.zPart_eq_prod_of_subset _ hsub, Finset.prod_singleton,
      TauCeti.Nat.Partition.ones_parts, Multiset.count_replicate_self, one_pow, one_mul]

/-- Exact evaluation $F_{[1^n]} = n! \cdot p(n)$ at the identity partition $[1^n]$. -/
theorem rescaledColumnSumNat_ones (n : ℕ) :
    rescaledColumnSumNat (TauCeti.Nat.Partition.ones n) = n ! * Fintype.card n.Partition := by
  rw [rescaledColumnSumNat_def, zPart_ones, columnSumNat_ones]

private lemma card_partition_two : Fintype.card (2 : ℕ).Partition = 2 := by
  let p₂ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
  let p₁₁ : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
  have hne : p₂ ≠ p₁₁ := fun h ↦ by
    have hc := congrArg (fun p : (2 : ℕ).Partition ↦ p.parts.count 2) h
    simp [p₂, p₁₁] at hc
  have huniv : (Finset.univ : Finset (2 : ℕ).Partition) = {p₂, p₁₁} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsum := p.sum_sort_parts
    have hpos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun x hx ↦
      p.parts_pos ((Multiset.mem_sort _).mp hx)
    rcases hp : p.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · simp [hp] at hsum
    · simp only [hp, List.sum_cons, List.sum_nil, add_zero] at hsum
      exact Or.inl (Nat.Partition.ext (by
        rw [← Multiset.sort_eq p.parts (· ≥ ·), hp, hsum,
          Nat.Partition.indiscrete_parts (by decide : (2 : ℕ) ≠ 0)]; rfl))
    · simp only [hp, List.sum_cons, List.sum_nil, add_zero] at hsum
      have ha : 0 < a := hpos a (by simp [hp]); have hb : 0 < b := hpos b (by simp [hp])
      have hab : a = 1 ∧ b = 1 := by omega
      rcases hab with ⟨rfl, rfl⟩
      exact Or.inr (Nat.Partition.ext (by
        rw [← Multiset.sort_eq p.parts (· ≥ ·), hp, TauCeti.Nat.Partition.ones_parts]; rfl))
    · simp only [hp, List.sum_cons] at hsum
      have ha : 0 < a := hpos a (by simp [hp]); have hb : 0 < b := hpos b (by simp [hp])
      have hc : 0 < c := hpos c (by simp [hp]); omega
  rw [← Finset.card_univ, huniv, Finset.card_pair hne]

private lemma card_partition_four : Fintype.card (4 : ℕ).Partition = 5 := by
  let p₄ : (4 : ℕ).Partition := Nat.Partition.indiscrete 4
  let p₃₁ : (4 : ℕ).Partition := TauCeti.Nat.Partition.singletonSecondRow 2
  let p₂₂ : (4 : ℕ).Partition := twoOnePartition 4 2 (by decide)
  let p₂₁₁ : (4 : ℕ).Partition := twoOnePartition 4 1 (by decide)
  let p₁ : (4 : ℕ).Partition := TauCeti.Nat.Partition.ones 4
  have huniv : (Finset.univ : Finset (4 : ℕ).Partition) = {p₄, p₃₁, p₂₂, p₂₁₁, p₁} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hsum := p.sum_sort_parts
    have hpos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun x hx ↦
      p.parts_pos ((Multiset.mem_sort _).mp hx)
    have hsorted := (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE
    rcases hp : p.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tl⟩⟩⟩⟩⟩
    · simp [hp] at hsum
    · simp only [hp, List.sum_cons, List.sum_nil, add_zero] at hsum
      exact Or.inl (Nat.Partition.ext (by
        rw [← Multiset.sort_eq p.parts (· ≥ ·), hp, hsum,
          Nat.Partition.indiscrete_parts (by decide : (4 : ℕ) ≠ 0)]; rfl))
    · simp only [hp, List.sum_cons, List.sum_nil, add_zero] at hsum
      have ha : 0 < a := hpos a (by simp [hp]); have hb : 0 < b := hpos b (by simp [hp])
      rw [hp] at hsorted
      have hba : b ≤ a := List.Pairwise.rel_head_tail hsorted.pairwise (by simp)
      rcases (by omega : a = 3 ∧ b = 1 ∨ a = 2 ∧ b = 2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl (Nat.Partition.ext (by
          rw [← Multiset.sort_eq p.parts (· ≥ ·), hp,
            TauCeti.Nat.Partition.singletonSecondRow_parts]; rfl)))
      · exact Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by
          rw [← Multiset.sort_eq p.parts (· ≥ ·), hp, twoOnePartition_parts]; rfl))))
    · simp only [hp, List.sum_cons, List.sum_nil, add_zero] at hsum
      have ha : 0 < a := hpos a (by simp [hp]); have hb : 0 < b := hpos b (by simp [hp])
      have hc : 0 < c := hpos c (by simp [hp]); rw [hp] at hsorted
      have hba : b ≤ a := List.Pairwise.rel_head_tail hsorted.pairwise (by simp)
      have hcb : c ≤ b := List.Pairwise.rel_head_tail hsorted.pairwise.tail (by simp)
      obtain ⟨rfl, rfl, rfl⟩ : a = 2 ∧ b = 1 ∧ c = 1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.Partition.ext (by
        rw [← Multiset.sort_eq p.parts (· ≥ ·), hp, twoOnePartition_parts]; rfl)))))
    · simp only [hp, List.sum_cons, List.sum_nil, add_zero] at hsum
      have ha : 0 < a := hpos a (by simp [hp]); have hb : 0 < b := hpos b (by simp [hp])
      have hc : 0 < c := hpos c (by simp [hp]); have hd : 0 < d := hpos d (by simp [hp])
      obtain ⟨rfl, rfl, rfl, rfl⟩ : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.Partition.ext (by
        rw [← Multiset.sort_eq p.parts (· ≥ ·), hp, TauCeti.Nat.Partition.ones_parts]; rfl)))))
    · simp only [hp, List.sum_cons] at hsum
      have ha : 0 < a := hpos a (by simp [hp]); have hb : 0 < b := hpos b (by simp [hp])
      have hc : 0 < c := hpos c (by simp [hp]); have hd : 0 < d := hpos d (by simp [hp])
      have he : 0 < e := hpos e (by simp [hp]); omega
  have hnot1 : p₄ ∉ ({p₃₁, p₂₂, p₂₁₁, p₁} : Finset (4 : ℕ).Partition) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;>
      have hc := congrArg (fun q : (4 : ℕ).Partition ↦ q.parts.count 4) h
    · simp [p₄, p₃₁] at hc
    · simp [p₄, p₂₂] at hc
    · simp [p₄, p₂₁₁] at hc
    · simp [p₄, p₁] at hc
  have hnot2 : p₃₁ ∉ ({p₂₂, p₂₁₁, p₁} : Finset (4 : ℕ).Partition) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;>
      have hc := congrArg (fun q : (4 : ℕ).Partition ↦ q.parts.count 3) h
    · simp [p₃₁, p₂₂] at hc
    · simp [p₃₁, p₂₁₁] at hc
    · simp [p₃₁, p₁] at hc
  have hnot3 : p₂₂ ∉ ({p₂₁₁, p₁} : Finset (4 : ℕ).Partition) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> have hc := congrArg (fun q : (4 : ℕ).Partition ↦ q.parts.count 2) h
    · simp [p₂₂, p₂₁₁] at hc
    · simp [p₂₂, p₁] at hc
  have hnot4 : p₂₁₁ ≠ p₁ := fun h ↦ by
    have hc := congrArg (fun q : (4 : ℕ).Partition ↦ q.parts.count 2) h
    simp [p₂₁₁, p₁] at hc
  rw [← Finset.card_univ, huniv, Finset.card_insert_of_notMem hnot1,
    Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot3,
    Finset.card_pair hnot4]

/-- Concrete non-vacuity benchmark for super-multiplicativity and logarithmic super-additivity:
at $\lambda^{(1)} = \lambda^{(2)} = [1^2]$ we have $F_{[1^2]} = 4 > 0$,
$F_{[1^4]} = 120 \ge 16 = F_{[1^2]}^2$, and $\log 4 + \log 4 \le \log 120$. -/
theorem superadditivity_ones_two_benchmark :
    let lam : (2 : ℕ).Partition := TauCeti.Nat.Partition.ones 2
    0 < rescaledColumnSum lam ∧
      rescaledColumnSumNat lam = 4 ∧
      rescaledColumnSumNat (disjointUnionPartition lam lam) = 120 ∧
      4 * 4 ≤ 120 ∧
      Real.log (rescaledColumnSum lam : ℝ) + Real.log (rescaledColumnSum lam : ℝ) ≤
        Real.log (rescaledColumnSum (disjointUnionPartition lam lam) : ℝ) := by
  intro lam
  have h2 : rescaledColumnSumNat lam = 4 := by
    rw [rescaledColumnSumNat_ones, card_partition_two]; decide
  have hpos : 0 < rescaledColumnSum lam := by
    rw [← cast_rescaledColumnSumNat, h2]; norm_num
  have h4 : rescaledColumnSumNat (disjointUnionPartition lam lam) = 120 := by
    rw [disjointUnionPartition_ones, rescaledColumnSumNat_ones, card_partition_four]; decide
  exact ⟨hpos, h2, h4, by decide, log_rescaledColumnSum_add_le lam lam hpos hpos⟩

end Papers.arxiv_2406_17613

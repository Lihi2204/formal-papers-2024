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

public import Papers.arxiv_2406_17613.DihedralFactorizations
public import Papers.arxiv_2406_17613.FactorizationComplexity

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import TauCeti.GroupTheory.Perm.Partition

/-!
# Vanishing/Non-Vanishing of Column Sums, Polynomial-Time Decision, and Scaling

This module formalizes Section 5 (`\label{sec:nonvanishing}`, lines 1178–1417) of
`arXiv:2406.17613v1` under standard Lean axioms on canonical shared carriers (`Equiv.Perm`,
`Nat.Partition`, `TauCeti.partMultiplicity`, `Computability.encodeBinaryNatList`,
`Computability.ComputableInPolyTime`, and `Computability.InP`):

1. **Explicit cycle splittings and Lemma 3 (`\label{lem:evenfactor}`, Figures 3–5)**:
   - Odd-length cycle splitting $[2k + 1] \to [2^k, 1] \circ [2^k, 1]$ (`finRotate_odd_splitting`).
   - Both even-length cycle splittings `\eqref{decomeven1}` (`finRotate_even_splitting_left`) and
     `\eqref{decomeven2}` (`finRotate_even_splitting_right`).
   - Paired even-cycle splitting $[2k_1, 2k_2] \to [2^{k_1 + k_2 - 1}, 1^2] \circ
     [2^{k_1 + k_2 - 1}, 1^2]$ (`twoBlockCycle_even_splitting`).
   - General involutive factorization of every even permutation and every even-parity cycle into
     two $[2^*, 1^*]$ involutions of identical cycle structure (`even_perm_factor_twoOne`,
     `even_perm_factor_twoOne_trans`, `even_partition_factor_twoOne`,
     `cycle_even_sign_factor_twoOne`, `indiscrete_odd_factor_twoOne`).
2. **Vanishing and positivity of column sums (Theorem 5 `\label{lamEven}`)**:
   Characterization `columnSum_pos_iff_isEvenPartition` ($G_\lambda > 0 \iff \lambda$ is even) and
   `columnSum_eq_zero_iff_not_isEvenPartition` ($G_\lambda = 0 \iff \lambda$ is odd), via
   `exists_twoOne_classStructureConstant_pos_of_isEvenPartition` and
   `classStructureConstant_eq_zero_of_not_isEvenPartition`.
3. **Polynomial-time decision complexity (Theorem 6 `\label{coro:RIBn}`)**:
   - Unary partition presentation: `inP_columnSum_pos_unary` and `inP_columnSumNat_pos_unary` on
     `UnaryPartitionInput` under `encodeUnaryPartition`.
   - Binary part-multiplicity presentation: `BinaryMultiplicityPartition`
     ($[(c_1, k_1), \dots, (c_L, k_L)]$), canonical round-trip `toBinaryMultiplicity`, prefix-free
     binary encoding `encodeBinaryMultiplicity`, the Step 3 parity product formula
     `columnSum_pos_toPartition_iff_parity_prod`, and `inP_columnSum_pos_binary` /
     `inP_columnSumNat_pos_binary`, together with concrete `[4, 3, 2]`, `[4, 3]`, and `[4, 2]`
     non-vacuity witnesses.
4. **Partition scaling and Corollary 1**:
   `scalePartition` ($\alpha \lambda \vdash \alpha n$ with multiplicities $\alpha k_i$), parity
   criterion `isEvenPartition_scalePartition_iff`, Corollary 1
   (`columnSum_eq_zero_of_scalePartition_eq_zero`, `columnSum_pos_of_scalePartition_pos_of_odd`),
   even-$\alpha$ positivity `columnSum_scalePartition_pos_of_even`, and an $\alpha = 2$ sharpness
   witness (`scalePartition_two_sharpness_witness`).

## Main declarations

- `Papers.arxiv_2406_17613.finRotate_odd_splitting`,
  `Papers.arxiv_2406_17613.finRotate_even_splitting_left`,
  `Papers.arxiv_2406_17613.finRotate_even_splitting_right`,
  `Papers.arxiv_2406_17613.twoBlockCycle_even_splitting`,
  `Papers.arxiv_2406_17613.even_perm_factor_twoOne`,
  `Papers.arxiv_2406_17613.cycle_even_sign_factor_twoOne`.
- `Papers.arxiv_2406_17613.exists_twoOne_classStructureConstant_pos_of_isEvenPartition`,
  `Papers.arxiv_2406_17613.classStructureConstant_eq_zero_of_not_isEvenPartition`,
  `Papers.arxiv_2406_17613.columnSum_pos_iff_isEvenPartition`,
  `Papers.arxiv_2406_17613.columnSum_eq_zero_iff_not_isEvenPartition`.
- `Papers.arxiv_2406_17613.inP_columnSum_pos_unary`,
  `Papers.arxiv_2406_17613.BinaryMultiplicityPartition`,
  `Papers.arxiv_2406_17613.toBinaryMultiplicity`,
  `Papers.arxiv_2406_17613.encodeBinaryMultiplicity`,
  `Papers.arxiv_2406_17613.columnSum_pos_toPartition_iff_parity_prod`,
  `Papers.arxiv_2406_17613.inP_columnSum_pos_binary`.
- `Papers.arxiv_2406_17613.scalePartition`,
  `Papers.arxiv_2406_17613.isEvenPartition_scalePartition_iff`,
  `Papers.arxiv_2406_17613.columnSum_eq_zero_of_scalePartition_eq_zero`,
  `Papers.arxiv_2406_17613.columnSum_pos_of_scalePartition_pos_of_odd`,
  `Papers.arxiv_2406_17613.scalePartition_two_sharpness_witness`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`, Section 5):
  - Section 5.1, Figures 3–5, `\eqref{decomeven1}`, `\eqref{decomeven2}`, Lemma 3, and lines
    1291–1301:
    `finRotate_odd_splitting`, `finRotate_even_splitting_left`, `finRotate_even_splitting_right`,
    `twoBlockCycle_even_splitting`, `even_perm_factor_twoOne`, `even_perm_factor_twoOne_trans`,
    `even_partition_factor_twoOne`, `cycle_even_sign_factor_twoOne`, `indiscrete_odd_factor_twoOne`.
  - Section 5.1, Theorem 5:
    `exists_twoOne_classStructureConstant_pos_of_isEvenPartition`,
    `columnSumNat_pos_of_isEvenPartition`, `columnSum_pos_of_isEvenPartition`,
    `classStructureConstant_eq_zero_of_not_isEvenPartition`,
    `columnSumNat_eq_zero_of_not_isEvenPartition`, `columnSum_eq_zero_of_not_isEvenPartition`,
    `columnSum_pos_iff_isEvenPartition`, `columnSumNat_pos_iff_isEvenPartition`.
  - Section 5.2, Theorem 6:
    `inP_columnSum_pos_unary`, `inP_columnSumNat_pos_unary`, `BinaryMultiplicityPartition`,
    `toBinaryMultiplicity`, `encodeBinaryMultiplicity`,
    `columnSum_pos_toPartition_iff_parity_prod`, `inP_columnSum_pos_binary`,
    `inP_columnSumNat_pos_binary`.
  - Section 5.2, Corollary 1:
    `scalePartition`, `partMultiplicity_scalePartition`, `isEvenPartition_scalePartition_iff`,
    `columnSum_eq_zero_of_scalePartition_eq_zero`, `columnSum_pos_of_scalePartition_pos_of_odd`,
    `columnSum_scalePartition_pos_of_even`, `scalePartition_two_sharpness_witness`.

## Formalization Notes

In `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`), Step 3 of Theorem 6 (lines 1368 and 1373) writes
`(-1)^{p(k_i)} (-1)^{p(c_i)+1}` for the individual factor in place of
`(-1)^{p(k_i)(p(c_i)+1)}` (which differs when $p(k_i) = p(c_i) = 0$);
`columnSum_pos_toPartition_iff_parity_prod` formalizes the exact product
$\prod_i (-1)^{p(k_i)(p(c_i)+1)}$, and `counterexample_theorem6_step3_printed_factor` exhibits the
$[2^2] \vdash 4$ counterexample. In Corollary 1 (line 1401), the subscript $R \vdash n$ on
$T_{\alpha\lambda}$ is normalized to $R \vdash \alpha n$ in `columnSum (scalePartition α lam)`.
-/

@[expose] public section

namespace Papers.arxiv_2406_17613

open Computability Equiv
open scoped BigOperators Nat

/-! ### 1. Explicit Cycle Splittings and Involutive Factorizations of Even Permutations -/

private lemma finRotate_val {n : ℕ} (x : Fin n) :
    (finRotate n x).val = if x.val + 1 = n then 0 else x.val + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := x.isLt; omega⟩
  rw [coe_finRotate]; simp only [Fin.ext_iff, Fin.val_last]; split_ifs <;> omega

private lemma finRotate_last_eq_zero (n : ℕ) (hn : 0 < n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, hn⟩ := by
  ext; rw [finRotate_val]; simp only [Nat.sub_add_cancel hn, ↓reduceIte]

private lemma finRotate_pred_last_eq_last {k : ℕ} (hk : 0 < k) :
    finRotate (2 * k) ⟨2 * k - 2, by omega⟩ = ⟨2 * k - 1, by omega⟩ := by
  ext; rw [finRotate_val]; dsimp only
  rw [ite_eq_right (by omega : 2 * k - 2 + 1 ≠ 2 * k)]; omega

/-- Explicit odd-length cycle splitting $[2k + 1] \to [2^k, 1] \circ [2^k, 1]$ on
`finRotate (2 * k + 1)`. -/
theorem finRotate_odd_splitting (k : ℕ) :
    let m : Fin (2 * k + 1) := ⟨2 * k, by omega⟩
    let σ₁ := cycleSpiralFactor1 m
    let σ₂ := cycleSpiralFactor2 m
    let μ := twoOnePartition (2 * k + 1) k (by omega)
    σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧
      σ₁.trans σ₂ = finRotate (2 * k + 1) ∧ σ₂ * σ₁ = finRotate (2 * k + 1) ∧
      σ₁ ∈ (conjClassOfPartition μ).carrier ∧ σ₂ ∈ (conjClassOfPartition μ).carrier := by
  intro m σ₁ σ₂ μ
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have h1 : σ₁ ∈ (conjClassOfPartition μ).carrier := mem_carrier_twoOnePartition_iff.mpr
    ⟨cycleSpiralFactor1_mul_self m, by
      rw [fixedPointCount_cycleSpiralFactor1, ite_eq_left hodd]; omega⟩
  have h2 : σ₂ ∈ (conjClassOfPartition μ).carrier := by
    change cycleSpiralFactor1 (finRotate (2 * k + 1) m) ∈ (conjClassOfPartition μ).carrier
    exact mem_carrier_twoOnePartition_iff.mpr ⟨cycleSpiralFactor1_mul_self _, by
      rw [fixedPointCount_cycleSpiralFactor1, ite_eq_left hodd]; omega⟩
  have htr : σ₁.trans σ₂ = finRotate (2 * k + 1) := cycleSpiralFactor1_trans_cycleSpiralFactor2 m
  exact ⟨cycleSpiralFactor1_mul_self m, cycleSpiralFactor2_mul_self m, htr, htr, h1, h2⟩

/-- First even-length cycle splitting $[2k] \to [2^k] \circ [2^{k-1}, 1^2]$ on
`finRotate (2 * k)` for $k > 0$. -/
theorem finRotate_even_splitting_left {k : ℕ} (hk : 0 < k) :
    let m : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
    let σ₁ := cycleSpiralFactor1 m
    let σ₂ := cycleSpiralFactor2 m
    let μ₀ := twoOnePartition (2 * k) k (by omega)
    let μ₂ := twoOnePartition (2 * k) (k - 1) (by omega)
    σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧
      σ₁.trans σ₂ = finRotate (2 * k) ∧ σ₂ * σ₁ = finRotate (2 * k) ∧
      σ₁ ∈ (conjClassOfPartition μ₀).carrier ∧ σ₂ ∈ (conjClassOfPartition μ₂).carrier := by
  intro m σ₁ σ₂ μ₀ μ₂
  have hno : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
  have hnod : ¬ Even m.val := by
    rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by dsimp only [m]; omega⟩
  have hm_rot : finRotate (2 * k) m = ⟨0, by omega⟩ := finRotate_last_eq_zero (2 * k) (by omega)
  have h1 : σ₁ ∈ (conjClassOfPartition μ₀).carrier := mem_carrier_twoOnePartition_iff.mpr
    ⟨cycleSpiralFactor1_mul_self m, by
      rw [fixedPointCount_cycleSpiralFactor1, ite_eq_right hno, ite_eq_right hnod]; omega⟩
  have h2 : σ₂ ∈ (conjClassOfPartition μ₂).carrier := by
    change cycleSpiralFactor1 (finRotate (2 * k) m) ∈ (conjClassOfPartition μ₂).carrier
    rw [hm_rot]
    exact mem_carrier_twoOnePartition_iff.mpr ⟨cycleSpiralFactor1_mul_self _, by
      rw [fixedPointCount_cycleSpiralFactor1, ite_eq_right hno, ite_eq_left Even.zero]; omega⟩
  have htr : σ₁.trans σ₂ = finRotate (2 * k) := cycleSpiralFactor1_trans_cycleSpiralFactor2 m
  exact ⟨cycleSpiralFactor1_mul_self m, cycleSpiralFactor2_mul_self m, htr, htr, h1, h2⟩

/-- Second even-length cycle splitting $[2k] \to [2^{k-1}, 1^2] \circ [2^k]$ on
`finRotate (2 * k)` for $k > 0$. -/
theorem finRotate_even_splitting_right {k : ℕ} (hk : 0 < k) :
    let m : Fin (2 * k) := ⟨2 * k - 2, by omega⟩
    let σ₁ := cycleSpiralFactor1 m
    let σ₂ := cycleSpiralFactor2 m
    let μ₂ := twoOnePartition (2 * k) (k - 1) (by omega)
    let μ₀ := twoOnePartition (2 * k) k (by omega)
    σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧
      σ₁.trans σ₂ = finRotate (2 * k) ∧ σ₂ * σ₁ = finRotate (2 * k) ∧
      σ₁ ∈ (conjClassOfPartition μ₂).carrier ∧ σ₂ ∈ (conjClassOfPartition μ₀).carrier := by
  intro m σ₁ σ₂ μ₂ μ₀
  have hno : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr ⟨k, by omega⟩
  have hevm : Even m.val := ⟨k - 1, by dsimp only [m]; omega⟩
  have hm_rot : finRotate (2 * k) m = ⟨2 * k - 1, by omega⟩ := finRotate_pred_last_eq_last hk
  have h1 : σ₁ ∈ (conjClassOfPartition μ₂).carrier := mem_carrier_twoOnePartition_iff.mpr
    ⟨cycleSpiralFactor1_mul_self m, by
      rw [fixedPointCount_cycleSpiralFactor1, ite_eq_right hno, ite_eq_left hevm]; omega⟩
  have h2 : σ₂ ∈ (conjClassOfPartition μ₀).carrier := by
    change cycleSpiralFactor1 (finRotate (2 * k) m) ∈ (conjClassOfPartition μ₀).carrier
    rw [hm_rot]
    have hnod : ¬ Even (2 * k - 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩
    exact mem_carrier_twoOnePartition_iff.mpr ⟨cycleSpiralFactor1_mul_self _, by
      rw [fixedPointCount_cycleSpiralFactor1, ite_eq_right hno, ite_eq_right hnod]; omega⟩
  have htr : σ₁.trans σ₂ = finRotate (2 * k) := cycleSpiralFactor1_trans_cycleSpiralFactor2 m
  exact ⟨cycleSpiralFactor1_mul_self m, cycleSpiralFactor2_mul_self m, htr, htr, h1, h2⟩

/-- Paired even-cycle splitting $[2k_1, 2k_2] \to [2^{k_1 + k_2 - 1}, 1^2] \circ
[2^{k_1 + k_2 - 1}, 1^2]$ for `twoBlockCycle (2 * k₁) (2 * k₂)` when $k_1, k_2 > 0$. -/
theorem twoBlockCycle_even_splitting {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    let a₁ := cycleSpiralFactor1 (⟨2 * k₁ - 1, by omega⟩ : Fin (2 * k₁))
    let a₂ := cycleSpiralFactor2 (⟨2 * k₁ - 1, by omega⟩ : Fin (2 * k₁))
    let b₁ := cycleSpiralFactor1 (⟨2 * k₂ - 2, by omega⟩ : Fin (2 * k₂))
    let b₂ := cycleSpiralFactor2 (⟨2 * k₂ - 2, by omega⟩ : Fin (2 * k₂))
    let σ₁ := Perm.finSumPerm a₁ b₁
    let σ₂ := Perm.finSumPerm a₂ b₂
    let μ := twoOnePartition (2 * k₁ + 2 * k₂) (k₁ + k₂ - 1) (by omega)
    σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧
      σ₁.trans σ₂ = twoBlockCycle (2 * k₁) (2 * k₂) ∧
      σ₂ * σ₁ = twoBlockCycle (2 * k₁) (2 * k₂) ∧
      σ₁ ∈ (conjClassOfPartition μ).carrier ∧ σ₂ ∈ (conjClassOfPartition μ).carrier := by
  intro a₁ a₂ b₁ b₂ σ₁ σ₂ μ
  obtain ⟨ha1, ha2, _, ha_mul, ham1, ham2⟩ := finRotate_even_splitting_left hk₁
  obtain ⟨hb1, hb2, _, hb_mul, hbm1, hbm2⟩ := finRotate_even_splitting_right hk₂
  have h1 : σ₁ * σ₁ = 1 := by
    change Perm.finSumPerm a₁ b₁ * Perm.finSumPerm a₁ b₁ = 1
    rw [Perm.finSumPerm_mul, ha1, hb1, Perm.finSumPerm_one]
  have h2 : σ₂ * σ₂ = 1 := by
    change Perm.finSumPerm a₂ b₂ * Perm.finSumPerm a₂ b₂ = 1
    rw [Perm.finSumPerm_mul, ha2, hb2, Perm.finSumPerm_one]
  have hmul : σ₂ * σ₁ = twoBlockCycle (2 * k₁) (2 * k₂) := by
    refine Perm.ext fun x ↦ ?_
    induction x using Fin.addCases with
    | left i =>
      rw [Perm.mul_apply, Perm.finSumPerm_apply_castAdd, Perm.finSumPerm_apply_castAdd,
        ← Perm.mul_apply, ha_mul, twoBlockCycle_apply_castAdd]
    | right j =>
      rw [Perm.mul_apply, Perm.finSumPerm_apply_natAdd, Perm.finSumPerm_apply_natAdd,
        ← Perm.mul_apply, hb_mul, twoBlockCycle_apply_natAdd]
  have hm1 : σ₁ ∈ (conjClassOfPartition μ).carrier := by
    rw [mem_carrier_conjClassOfPartition_iff, Perm.parts_partition_finSumPerm,
      mem_carrier_conjClassOfPartition_iff.mp ham1,
      mem_carrier_conjClassOfPartition_iff.mp hbm1, twoOnePartition_parts, twoOnePartition_parts,
      twoOnePartition_parts]
    refine Multiset.ext.mpr fun x ↦ ?_
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  have hm2 : σ₂ ∈ (conjClassOfPartition μ).carrier := by
    rw [mem_carrier_conjClassOfPartition_iff, Perm.parts_partition_finSumPerm,
      mem_carrier_conjClassOfPartition_iff.mp ham2,
      mem_carrier_conjClassOfPartition_iff.mp hbm2, twoOnePartition_parts, twoOnePartition_parts,
      twoOnePartition_parts]
    refine Multiset.ext.mpr fun x ↦ ?_
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  exact ⟨h1, h2, hmul, hmul, hm1, hm2⟩

private lemma parts_eq_map_cycleLength {n : ℕ} (σ : Perm (Fin n))
    [Fintype (Quotient (Perm.SameCycle.setoid σ))] :
    σ.partition.parts =
      (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid σ))).val.map (cycleLength σ) :=
  (Perm.fullCycleType_def σ).symm.trans
    (Perm.fullCycleType_eq_map_univ σ (Equiv.refl _) fun _ ↦ rfl)

private def permPartitionNat {n : ℕ} (σ : Perm (Fin n)) : n.Partition :=
  ⟨σ.partition.parts, σ.partition.parts_pos,
    by simpa [Fintype.card_fin] using σ.partition.parts_sum⟩

private lemma permPartitionNat_parts {n : ℕ} (σ : Perm (Fin n)) :
    (permPartitionNat σ).parts = σ.partition.parts := rfl

private lemma even_card_even_cycles_of_sign_eq_one {n : ℕ} {σ : Perm (Fin n)}
    (hσ : Perm.sign σ = 1) :
    Even (Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // Even (cycleLength σ c)}) := by
  classical
  let C := Quotient (Perm.SameCycle.setoid σ)
  have hpart : isEvenPartition (permPartitionNat σ) :=
    (sign_eq_one_iff_isEvenPartition (mem_carrier_conjClassOfPartition_iff.mpr rfl)).mp hσ
  rw [isEvenPartition_iff, permPartitionNat_parts, parts_eq_map_cycleLength σ,
    Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, ← Finset.card_def] at hpart
  have hcard : Nat.card {c : C // Even (cycleLength σ c)} =
      (Finset.filter (Even ∘ cycleLength σ) (Finset.univ : Finset C)).card := by
    rw [← Fintype.card_eq_nat_card]
    exact Fintype.card_of_subtype _ (fun _ ↦ by simp)
  rw [hcard]
  exact hpart

/-- Every even permutation $\sigma \in S_n$ ($\mathrm{sign}(\sigma) = 1$) factors as
$\sigma = \sigma_1 \sigma_2$ with both involutions $\sigma_1, \sigma_2$ in the same $[2^*, 1^*]$
conjugacy class $[2^{(n - \ell(\sigma))/2}, 1^{\ell(\sigma)}]$. -/
theorem even_perm_factor_twoOne {n : ℕ} {σ : Perm (Fin n)} (hσ : Perm.sign σ = 1) :
    have hk : 2 * ((n - σ.partition.parts.card) / 2) ≤ n := by omega
    let μ := twoOnePartition n ((n - σ.partition.parts.card) / 2) hk
    ∃ σ₁ σ₂ : Perm (Fin n),
      σ₁ ∈ (conjClassOfPartition μ).carrier ∧ σ₂ ∈ (conjClassOfPartition μ).carrier ∧
        σ₁ * σ₂ = σ := by
  classical
  intro hk μ
  let C := Quotient (Perm.SameCycle.setoid σ)
  let E : Finset C := Finset.univ.filter fun c ↦ Even (cycleLength σ c)
  have hE_even : Even E.card := by
    rw [← Fintype.card_of_subtype E (fun _ ↦ Finset.mem_filter_univ _), Fintype.card_eq_nat_card]
    exact even_card_even_cycles_of_sign_eq_one hσ
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq (Nat.div_le_self E.card 2)
  let S : Set C := ↑S₀
  have hS : S ⊆ {c : C | (1 : Perm C) c = c ∧ Even (cycleLength σ c)} := fun c hc ↦
    ⟨rfl, (Finset.mem_filter.mp (hS₀_sub hc)).2⟩
  have hfib := card_isDihedralFactor_fiber σ (1 : Perm C) (mul_one 1) (fun _ ↦ rfl) S hS
  have hpos : 0 < Nat.card {σ₁ : Perm (Fin n) // ∃ h : IsDihedralFactor σ σ₁,
      dihedralCyclePerm h = 1 ∧ dihedralEvenSignSet h = S} := by
    rw [hfib]
    refine Finset.prod_pos fun m hm ↦ mul_pos (pow_pos ?_ _) (pow_pos ?_ _)
    · have hm_pos : 0 < m := σ.partition.parts_pos (Multiset.mem_toFinset.mp hm)
      split_ifs with hev
      · rcases hev with ⟨k, hk⟩; omega
      · exact hm_pos
    · exact σ.partition.parts_pos (Multiset.mem_toFinset.mp hm)
  obtain ⟨⟨σ₁, hhd, hπ, hS_eq⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  obtain ⟨hf1, hf2⟩ := fixedPointCount_of_isDihedralFactor hhd
  rw [hπ, hS_eq] at hf1 hf2
  have hcardC : Nat.card C = σ.partition.parts.card := by
    rw [← Fintype.card_eq_nat_card, parts_eq_map_cycleLength σ, Multiset.card_map,
      Finset.card_val, Finset.card_univ]
  have hodd_add_E : Nat.card {c : C // (1 : Perm C) c = c ∧ Odd (cycleLength σ c)} + E.card =
      Nat.card C := by
    have hcard_odd : Nat.card {c : C // (1 : Perm C) c = c ∧ Odd (cycleLength σ c)} =
        (Finset.univ.filter fun c : C ↦ ¬ Even (cycleLength σ c)).card := by
      rw [← Fintype.card_eq_nat_card]
      exact Fintype.card_of_subtype _ fun c ↦ by simp [Nat.not_even_iff_odd]
    rw [hcard_odd, ← Fintype.card_eq_nat_card, add_comm]
    exact Finset.card_filter_add_card_filter_not fun c : C ↦ Even (cycleLength σ c)
  have hS_nat : Nat.card S = S₀.card := by
    rw [← Fintype.card_eq_nat_card]; exact Fintype.card_coe S₀
  have hES_nat : Nat.card {c : C // ((1 : Perm C) c = c ∧ Even (cycleLength σ c)) ∧ c ∉ S} =
      E.card - S₀.card := by
    rw [← Fintype.card_eq_nat_card,
      Fintype.card_of_subtype (E \ S₀) (fun c ↦ by simp [E, S])]
    exact Finset.card_sdiff_of_subset hS₀_sub
  have h2S : 2 * S₀.card = E.card := by
    rcases hE_even with ⟨r, hr⟩; rw [hS₀_card]; omega
  have hfix1 : fixedPointCount σ₁ = σ.partition.parts.card := by
    rw [hf1, hS_nat, h2S, hodd_add_E, hcardC]
  have hfix2 : fixedPointCount (σ₁ * σ) = σ.partition.parts.card := by
    rw [hf2, hES_nat, ← h2S, show 2 * (2 * S₀.card - S₀.card) = E.card by omega, hodd_add_E,
      hcardC]
  have hev_sub : Even (n - σ.partition.parts.card) := by
    rw [← permPartitionNat_parts σ, ← isEvenPartition_iff_even_sub_card_parts]
    exact (sign_eq_one_iff_isEvenPartition (mem_carrier_conjClassOfPartition_iff.mpr rfl)).mp hσ
  have hle_parts : σ.partition.parts.card ≤ n := by
    have hs : σ.partition.parts.sum = n := σ.partition.parts_sum.trans (Fintype.card_fin n)
    have hle := Multiset.card_nsmul_le_sum (s := σ.partition.parts) (a := 1)
      fun m hm ↦ σ.partition.parts_pos hm
    simp only [smul_eq_mul, mul_one] at hle; omega
  have hsub_eq : n - 2 * ((n - σ.partition.parts.card) / 2) = σ.partition.parts.card := by
    rcases hev_sub with ⟨r, hr⟩; omega
  obtain ⟨hi1, hi2, hmul⟩ := mul_eq_and_involutive_iff_isDihedralFactor.mpr ⟨hhd, rfl⟩
  exact ⟨σ₁, σ₁ * σ, mem_carrier_twoOnePartition_iff.mpr ⟨hi1, hfix1.trans hsub_eq.symm⟩,
    mem_carrier_twoOnePartition_iff.mpr ⟨hi2, hfix2.trans hsub_eq.symm⟩, hmul⟩

/-- Transposition-order (`Equiv.trans`) form of involutive factorization for any even permutation
$\sigma \in S_n$. -/
theorem even_perm_factor_twoOne_trans {n : ℕ} {σ : Perm (Fin n)} (hσ : Perm.sign σ = 1) :
    have hk : 2 * ((n - σ.partition.parts.card) / 2) ≤ n := by omega
    let μ := twoOnePartition n ((n - σ.partition.parts.card) / 2) hk
    ∃ σ₁ σ₂ : Perm (Fin n),
      σ₁ ∈ (conjClassOfPartition μ).carrier ∧ σ₂ ∈ (conjClassOfPartition μ).carrier ∧
        σ₁.trans σ₂ = σ := by
  obtain ⟨σ₁, σ₂, h1, h2, hmul⟩ := even_perm_factor_twoOne hσ
  exact ⟨σ₂, σ₁, h2, h1, hmul⟩

/-- Any permutation $\sigma \in \mathcal{C}_\lambda$ of an even partition $\lambda \vdash n$
factors into two $[2^{(n - \ell(\lambda))/2}, 1^{\ell(\lambda)}]$ involutions. -/
theorem even_partition_factor_twoOne {n : ℕ} {lam : n.Partition} (hlam : isEvenPartition lam)
    {σ : Perm (Fin n)} (hσ : σ ∈ (conjClassOfPartition lam).carrier) :
    have hk : 2 * ((n - lam.parts.card) / 2) ≤ n := by omega
    let μ := twoOnePartition n ((n - lam.parts.card) / 2) hk
    ∃ σ₁ σ₂ : Perm (Fin n),
      σ₁ ∈ (conjClassOfPartition μ).carrier ∧ σ₂ ∈ (conjClassOfPartition μ).carrier ∧
        σ₁ * σ₂ = σ := by
  have hcards : σ.partition.parts.card = lam.parts.card :=
    congrArg Multiset.card (mem_carrier_conjClassOfPartition_iff.mp hσ)
  simpa [hcards] using even_perm_factor_twoOne ((sign_eq_one_iff_isEvenPartition hσ).mpr hlam)

/-- A single cycle $\sigma \in S_n$ has even parity iff its support length is odd. -/
theorem isCycle_sign_eq_one_iff_odd_support {n : ℕ} {σ : Perm (Fin n)} (hcyc : σ.IsCycle) :
    Perm.sign σ = 1 ↔ Odd σ.support.card := by
  rw [hcyc.sign, ← Units.val_eq_one, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one]
  rcases Nat.even_or_odd σ.support.card with h | h
  · rw [h.neg_one_pow]
    exact iff_of_false (by decide) (Nat.not_odd_iff_even.mpr h)
  · rw [h.neg_one_pow]
    exact iff_of_true (by decide) h

/-- Every single cycle $\sigma \in S_n$ of even parity ($\mathrm{sign}(\sigma) = 1$, i.e., odd
length $l$) factors into two $[2^{(l-1)/2}, 1^{n-l+1}]$ involutions of identical cycle
structure. -/
theorem cycle_even_sign_factor_twoOne {n : ℕ} {σ : Perm (Fin n)} (hcyc : σ.IsCycle)
    (hsign : Perm.sign σ = 1) :
    have hk : 2 * ((σ.support.card - 1) / 2) ≤ n := by
      have h2 : 2 ≤ σ.support.card :=
        Perm.two_le_of_mem_cycleType (by rw [hcyc.cycleType]; simp)
      have hle : σ.support.card ≤ n := σ.support.card_le_univ.trans_eq (Fintype.card_fin n)
      omega
    let μ := twoOnePartition n ((σ.support.card - 1) / 2) hk
    ∃ σ₁ σ₂ : Perm (Fin n),
      σ₁.partition = σ₂.partition ∧ isTwoOnePartition σ₁.partition ∧
        σ₁ ∈ (conjClassOfPartition μ).carrier ∧ σ₂ ∈ (conjClassOfPartition μ).carrier ∧
        σ₁ * σ₂ = σ := by
  intro hk μ
  have hle : σ.support.card ≤ n := σ.support.card_le_univ.trans_eq (Fintype.card_fin n)
  have hcards : σ.partition.parts.card = 1 + (n - σ.support.card) := by
    rw [Perm.parts_partition, hcyc.cycleType, Fintype.card_fin, Multiset.card_add,
      Multiset.card_singleton, Multiset.card_replicate]
  have hsub_eq : (n - σ.partition.parts.card) / 2 = (σ.support.card - 1) / 2 := by
    rw [hcards]; omega
  obtain ⟨σ₁, σ₂, h1, h2, hmul⟩ := even_perm_factor_twoOne hsign
  have h1' : σ₁ ∈ (conjClassOfPartition μ).carrier := by simpa only [μ, hsub_eq] using h1
  have h2' : σ₂ ∈ (conjClassOfPartition μ).carrier := by simpa only [μ, hsub_eq] using h2
  have hp1 := mem_carrier_conjClassOfPartition_iff.mp h1'
  have hp2 := mem_carrier_conjClassOfPartition_iff.mp h2'
  refine ⟨σ₁, σ₂, Nat.Partition.ext (hp1.trans hp2.symm), ?_, h1', h2', hmul⟩
  rw [isTwoOnePartition_iff, hp1]
  exact isTwoOnePartition_iff.mp (isTwoOnePartition_twoOnePartition n _ hk)

/-- Every odd-length $n$-cycle $\sigma \in \mathcal{C}_{[n]}$ factors into two $[2^{(n-1)/2}, 1]$
involutions of identical cycle structure. -/
theorem indiscrete_odd_factor_twoOne {n : ℕ} (hodd : Odd n) {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition (Nat.Partition.indiscrete n)).carrier) :
    let μ := twoOnePartition n ((n - 1) / 2) (by omega)
    ∃ σ₁ σ₂ : Perm (Fin n),
      σ₁ ∈ (conjClassOfPartition μ).carrier ∧ σ₂ ∈ (conjClassOfPartition μ).carrier ∧
        σ₁ * σ₂ = σ := by
  have hcards : (Nat.Partition.indiscrete n).parts.card = 1 := by
    rw [Nat.Partition.indiscrete_parts hodd.pos.ne', Multiset.card_singleton]
  have hev : isEvenPartition (Nat.Partition.indiscrete n) := by
    rw [isEvenPartition_iff_even_sub_card_parts, hcards]
    rcases hodd with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  simpa [hcards] using even_partition_factor_twoOne hev hσ

/-! ### 2. Vanishing and Non-Vanishing of Column Sums -/

/-- For an even partition $\lambda \vdash n$, taking $\mu = [2^{(n - \ell(\lambda))/2},
1^{\ell(\lambda)}]$ gives $C_{\mu \mu}^{\;\;\;\lambda} > 0$ and $C_{\mu \lambda}^{\;\;\;\mu} >
0$. -/
theorem classStructureConstant_twoOne_pos_of_isEvenPartition {n : ℕ} {lam : n.Partition}
    (hlam : isEvenPartition lam) :
    have hk : 2 * ((n - lam.parts.card) / 2) ≤ n := by omega
    let μ := twoOnePartition n ((n - lam.parts.card) / 2) hk
    isTwoOnePartition μ ∧ 0 < classStructureConstant μ μ lam ∧
      0 < classStructureConstant μ lam μ := by
  intro hk μ
  let σ := (canonicalClassRep lam).1
  have hσ : σ ∈ (conjClassOfPartition lam).carrier := canonicalClassRep_mem lam
  obtain ⟨σ₁, σ₂, h1, h2, hmul⟩ := even_partition_factor_twoOne hlam hσ
  have hc1 : 0 < classStructureConstant μ μ lam := by
    rw [classStructureConstant_eq_card_mul_eq μ μ hσ]
    exact @Nat.card_pos _ ⟨⟨(σ₁, σ₂), h1, h2, hmul⟩⟩ _
  have hc2 : 0 < classStructureConstant μ lam μ := by
    have hraise := classStructureConstant_mul_classSize μ μ lam
    have hpos : 0 < classStructureConstant μ lam μ * classSize μ := by
      rw [hraise]; exact mul_pos hc1 (classSize_pos lam)
    exact Nat.pos_of_mul_pos_right hpos
  exact ⟨isTwoOnePartition_twoOnePartition n _ hk, hc1, hc2⟩

/-- For every even partition $\lambda \vdash n$, there exists a $[2^*, 1^*]$ partition $\mu \vdash
n$ with $C_{\mu \lambda}^{\;\;\;\mu} > 0$. -/
theorem exists_twoOne_classStructureConstant_pos_of_isEvenPartition {n : ℕ} {lam : n.Partition}
    (hlam : isEvenPartition lam) :
    ∃ μ : n.Partition, isTwoOnePartition μ ∧ 0 < classStructureConstant μ lam μ :=
  let ⟨ht, _, hc⟩ := classStructureConstant_twoOne_pos_of_isEvenPartition hlam
  ⟨_, ht, hc⟩

/-- For every even partition $\lambda \vdash n$, `columnSumNat lam > 0`. -/
theorem columnSumNat_pos_of_isEvenPartition {n : ℕ} {lam : n.Partition}
    (hlam : isEvenPartition lam) : 0 < columnSumNat lam := by
  obtain ⟨μ, _, hμ⟩ := exists_twoOne_classStructureConstant_pos_of_isEvenPartition hlam
  rw [columnSumNat_def]
  exact hμ.trans_le (Finset.single_le_sum (f := fun ν ↦ classStructureConstant ν lam ν)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ μ))

/-- For every even partition $\lambda \vdash n$, the column sum of normalized central characters is
strictly positive (`0 < columnSum lam`). -/
theorem columnSum_pos_of_isEvenPartition {n : ℕ} {lam : n.Partition}
    (hlam : isEvenPartition lam) : (0 : ℚ) < columnSum lam := by
  rw [← cast_columnSumNat]
  exact Nat.cast_pos.mpr (columnSumNat_pos_of_isEvenPartition hlam)

/-- For every odd partition $\lambda \vdash n$ (`¬ isEvenPartition lam`), all structure constants
$C_{\mu \lambda}^{\;\;\;\mu}$ and $C_{\mu \mu}^{\;\;\;\lambda}$ vanish. -/
theorem classStructureConstant_eq_zero_of_not_isEvenPartition {n : ℕ} {lam : n.Partition}
    (hlam : ¬ isEvenPartition lam) (μ : n.Partition) :
    classStructureConstant μ lam μ = 0 ∧ classStructureConstant μ μ lam = 0 := by
  let σ := (canonicalClassRep lam).1
  have hσ : σ ∈ (conjClassOfPartition lam).carrier := canonicalClassRep_mem lam
  have hsσ : Perm.sign σ = -1 := (sign_eq_neg_one_iff_not_isEvenPartition hσ).mpr hlam
  have hz : classStructureConstant μ μ lam = 0 := by
    rw [classStructureConstant_eq_card_mul_eq μ μ hσ, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨⟨σ₁, σ₂⟩, h1, h2, hmul⟩ ↦ ?_⟩
    have hsign : Perm.sign σ = 1 := by
      rw [← hmul, map_mul]
      by_cases hμ : isEvenPartition μ
      · rw [(sign_eq_one_iff_isEvenPartition h1).mpr hμ,
          (sign_eq_one_iff_isEvenPartition h2).mpr hμ, mul_one]
      · rw [(sign_eq_neg_one_iff_not_isEvenPartition h1).mpr hμ,
          (sign_eq_neg_one_iff_not_isEvenPartition h2).mpr hμ]; decide
    rw [hsσ] at hsign; cases hsign
  have hraise := classStructureConstant_mul_classSize μ μ lam
  rw [hz, zero_mul] at hraise
  exact ⟨(Nat.mul_eq_zero.mp hraise).resolve_right (classSize_pos μ).ne', hz⟩

/-- For every odd partition $\lambda \vdash n$, `columnSumNat lam = 0`. -/
theorem columnSumNat_eq_zero_of_not_isEvenPartition {n : ℕ} {lam : n.Partition}
    (hlam : ¬ isEvenPartition lam) : columnSumNat lam = 0 := by
  rw [columnSumNat_def]
  exact Finset.sum_eq_zero fun μ _ ↦
    (classStructureConstant_eq_zero_of_not_isEvenPartition hlam μ).1

/-- For every odd partition $\lambda \vdash n$, `columnSum lam = 0`. -/
theorem columnSum_eq_zero_of_not_isEvenPartition {n : ℕ} {lam : n.Partition}
    (hlam : ¬ isEvenPartition lam) : columnSum lam = 0 := by
  rw [← cast_columnSumNat, columnSumNat_eq_zero_of_not_isEvenPartition hlam, Nat.cast_zero]

/-- Positivity characterization for `columnSumNat`:
`0 < columnSumNat lam ↔ isEvenPartition lam`. -/
theorem columnSumNat_pos_iff_isEvenPartition {n : ℕ} (lam : n.Partition) :
    0 < columnSumNat lam ↔ isEvenPartition lam := by
  by_cases h : isEvenPartition lam
  · exact iff_of_true (columnSumNat_pos_of_isEvenPartition h) h
  · exact iff_of_false
      (by rw [columnSumNat_eq_zero_of_not_isEvenPartition h]; exact Nat.not_lt_zero 0) h

/-- Positivity characterization for `columnSum`:
`(0 : ℚ) < columnSum lam ↔ isEvenPartition lam`. -/
theorem columnSum_pos_iff_isEvenPartition {n : ℕ} (lam : n.Partition) :
    (0 : ℚ) < columnSum lam ↔ isEvenPartition lam := by
  rw [← cast_columnSumNat, Nat.cast_pos, columnSumNat_pos_iff_isEvenPartition]

/-- Vanishing characterization for `columnSumNat`:
`columnSumNat lam = 0 ↔ ¬ isEvenPartition lam`. -/
theorem columnSumNat_eq_zero_iff_not_isEvenPartition {n : ℕ} (lam : n.Partition) :
    columnSumNat lam = 0 ↔ ¬ isEvenPartition lam := by
  by_cases h : isEvenPartition lam
  · exact iff_of_false (columnSumNat_pos_of_isEvenPartition h).ne' (not_not.mpr h)
  · exact iff_of_true (columnSumNat_eq_zero_of_not_isEvenPartition h) h

/-- Vanishing characterization for `columnSum`:
`columnSum lam = 0 ↔ ¬ isEvenPartition lam`. -/
theorem columnSum_eq_zero_iff_not_isEvenPartition {n : ℕ} (lam : n.Partition) :
    columnSum lam = 0 ↔ ¬ isEvenPartition lam := by
  rw [← cast_columnSumNat, Nat.cast_eq_zero, columnSumNat_eq_zero_iff_not_isEvenPartition]

/-! ### 3. Polynomial-Time Decision Complexity (Unary and Binary Presentations) -/

/-- Under the unary presentation `encodeUnaryPartition`, positivity of the column sum reduces to
evenness of the encoding length $n + \ell(\lambda)$. -/
theorem columnSum_pos_iff_length_encodeUnaryPartition_mod_two (x : UnaryPartitionInput) :
    (0 : ℚ) < columnSum x.2 ↔ (encodeUnaryPartition x).length % 2 = 0 := by
  have hc : x.2.parts.card ≤ x.1 := by
    have hle := Multiset.card_nsmul_le_sum (s := x.2.parts) (a := 1) fun m hm ↦ x.2.parts_pos hm
    simpa [x.2.parts_sum] using hle
  rw [columnSum_pos_iff_isEvenPartition, isEvenPartition_iff_even_sub_card_parts,
    length_encodeUnaryPartition, Nat.even_iff]
  omega

/-- The Boolean decider for column-sum positivity on `UnaryPartitionInput` is computable in
polynomial time. -/
theorem computableInPolyTime_columnSum_pos_unary :
    ComputableInPolyTime encodeUnaryPartition encodeBool
      (fun x ↦ decide ((encodeUnaryPartition x).length % 2 = 0)) :=
  ((((computableInPolyTime_length encodeUnaryPartition).prodMk
      (computableInPolyTime_const encodeUnaryPartition unaryUnit 2)).comp
    computableInPolyTime_mod_unary).prodMk
      (computableInPolyTime_const encodeUnaryPartition unaryUnit 0)).comp
    computableInPolyTime_eq_unary

/-- Deciding positivity `(0 : ℚ) < columnSum x.2` in the unary partition presentation belongs to
`InP`. -/
theorem inP_columnSum_pos_unary :
    InP encodeUnaryPartition {x : UnaryPartitionInput | (0 : ℚ) < columnSum x.2} := by
  have heq : {x : UnaryPartitionInput | (0 : ℚ) < columnSum x.2} =
      {x : UnaryPartitionInput | decide ((encodeUnaryPartition x).length % 2 = 0) = true} := by
    ext x; simp [columnSum_pos_iff_length_encodeUnaryPartition_mod_two]
  rw [heq]
  exact InP.of_bool_computableInPolyTime _ computableInPolyTime_columnSum_pos_unary

/-- Deciding positivity `0 < columnSumNat x.2` in the unary partition presentation belongs to
`InP`. -/
theorem inP_columnSumNat_pos_unary :
    InP encodeUnaryPartition {x : UnaryPartitionInput | 0 < columnSumNat x.2} := by
  simpa [← cast_columnSumNat] using inP_columnSum_pos_unary

/-- Part-multiplicity representation $[(c_1, k_1), \dots, (c_L, k_L)]$ of an integer partition
with positive parts $c_i > 0$, positive multiplicities $k_i > 0$, and pairwise distinct $c_i$. -/
@[ext]
structure BinaryMultiplicityPartition where
  /-- List of `(part, multiplicity)` pairs `[(c₁, k₁), ..., (c_L, k_L)]`. -/
  entries : List (ℕ × ℕ)
  /-- Every part size $c_i$ is positive. -/
  part_pos : ∀ p ∈ entries, 0 < p.1
  /-- Every multiplicity $k_i$ is positive. -/
  mult_pos : ∀ p ∈ entries, 0 < p.2
  /-- Part sizes $c_i$ are pairwise distinct across entries. -/
  nodup_parts : (entries.map Prod.fst).Nodup

/-- Ambient integer $n = \sum_{i=1}^L c_i k_i$ partitioned by `x : BinaryMultiplicityPartition`. -/
def BinaryMultiplicityPartition.degree (x : BinaryMultiplicityPartition) : ℕ :=
  (x.entries.map fun p ↦ p.1 * p.2).sum

/-- Definitional equation for `BinaryMultiplicityPartition.degree`. -/
theorem BinaryMultiplicityPartition.degree_def (x : BinaryMultiplicityPartition) :
    x.degree = (x.entries.map fun p ↦ p.1 * p.2).sum := rfl

/-- Underlying `Nat.Partition` of `x.degree` defined by `x.entries`. -/
def BinaryMultiplicityPartition.toPartition (x : BinaryMultiplicityPartition) :
    x.degree.Partition :=
  Nat.Partition.ofSums x.degree (x.entries.flatMap fun p ↦ List.replicate p.2 p.1) (by
    have hsum : ∀ L : List (ℕ × ℕ),
        ((L.flatMap fun p ↦ List.replicate p.2 p.1) : Multiset ℕ).sum =
          (L.map fun p ↦ p.1 * p.2).sum := fun L ↦ by
      induction L with
      | nil => simp
      | cons p ps ih =>
        rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.sum_add, Multiset.sum_coe,
          List.sum_replicate, smul_eq_mul, mul_comm, List.map_cons, List.sum_cons, ih]
    exact hsum x.entries)

/-- The multiset of parts of `x.toPartition` is the expanded list `x.entries.flatMap ...`. -/
@[grind =]
theorem BinaryMultiplicityPartition.parts_toPartition (x : BinaryMultiplicityPartition) :
    x.toPartition.parts = ↑(x.entries.flatMap fun p ↦ List.replicate p.2 p.1) := by
  rw [toPartition, Nat.Partition.ofSums_parts]
  refine Multiset.filter_eq_self.mpr fun m hm ↦ ?_
  rw [Multiset.mem_coe, List.mem_flatMap] at hm
  rcases hm with ⟨p, hp, hm⟩
  rw [(List.mem_replicate.mp hm).2]
  exact (x.part_pos p hp).ne'

private lemma count_flatMap_replicate_of_nodup (L : List (ℕ × ℕ)) (hnodup : (L.map Prod.fst).Nodup)
    (c : ℕ) :
    (L.flatMap fun p ↦ List.replicate p.2 p.1).count c =
      match L.find? fun p ↦ decide (p.1 = c) with
      | some p => p.2
      | none => 0 := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    rw [List.flatMap_cons, List.count_append, List.find?_cons]
    by_cases hpc : p.1 = c
    · subst hpc
      have h0 : (ps.flatMap fun q ↦ List.replicate q.2 q.1).count p.1 = 0 := by
        rw [List.count_eq_zero, List.mem_flatMap]
        rintro ⟨q, hq, hm⟩
        exact hnodup.1 ⟨q, hq, (List.mem_replicate.mp hm).2.symm⟩
      simp [h0]
    · simp [List.count_replicate, ih hnodup.2, hpc]

private lemma eq_of_mem_nodup_fst {L : List (ℕ × ℕ)} (hnd : (L.map Prod.fst).Nodup)
    {p q : ℕ × ℕ} (hp : p ∈ L) (hq : q ∈ L) (hfst : p.1 = q.1) : p = q := by
  induction L with
  | nil => cases hp
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd ⟨q, hq', hfst.symm⟩ hnd.1
    · exact absurd ⟨p, hp', hfst⟩ hnd.1
    · exact ih hnd.2 hp' hq'

/-- When `(c, k) ∈ x.entries`, `TauCeti.partMultiplicity x.toPartition c = k`. -/
theorem BinaryMultiplicityPartition.partMultiplicity_toPartition_of_mem
    (x : BinaryMultiplicityPartition) {c k : ℕ} (hmem : (c, k) ∈ x.entries) :
    TauCeti.partMultiplicity x.toPartition c = k := by
  rw [TauCeti.partMultiplicity_eq_count, parts_toPartition, Multiset.coe_count,
    count_flatMap_replicate_of_nodup x.entries x.nodup_parts]
  cases hf : x.entries.find? (fun p ↦ decide (p.1 = c)) with
  | none =>
    exact absurd (List.find?_eq_none.mp hf (c, k) hmem) (by simp)
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hf
    have hp_eq : p.1 = c :=
      of_decide_eq_true (List.find?_some (p := fun q : ℕ × ℕ ↦ decide (q.1 = c)) hf)
    rw [eq_of_mem_nodup_fst x.nodup_parts hp_mem hmem hp_eq]

/-- When `c` does not occur as a part in `x.entries`,
`TauCeti.partMultiplicity x.toPartition c = 0`. -/
theorem BinaryMultiplicityPartition.partMultiplicity_toPartition_of_not_mem
    (x : BinaryMultiplicityPartition) {c : ℕ} (hnot : c ∉ x.entries.map Prod.fst) :
    TauCeti.partMultiplicity x.toPartition c = 0 := by
  rw [TauCeti.partMultiplicity_eq_count, parts_toPartition, Multiset.coe_count,
    count_flatMap_replicate_of_nodup x.entries x.nodup_parts]
  rw [List.find?_eq_none.mpr fun p hp ↦ by
    simp only [decide_eq_true_eq]
    exact fun h ↦ hnot (List.mem_map.mpr ⟨p, hp, h⟩)]

/-- Canonical conversion from any `(n, lam : n.Partition)` to `BinaryMultiplicityPartition`. -/
def toBinaryMultiplicity {n : ℕ} (lam : n.Partition) : BinaryMultiplicityPartition where
  entries := (List.range n).filterMap fun r ↦
    if 0 < lam.parts.count (n - r) then some (n - r, lam.parts.count (n - r)) else none
  part_pos p hp := by
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨r, hr, hsome⟩
    have hrn := List.mem_range.mp hr
    split_ifs at hsome with hk
    · cases hsome; dsimp only; omega
  mult_pos p hp := by
    rw [List.mem_filterMap] at hp
    rcases hp with ⟨r, _, hsome⟩
    split_ifs at hsome with hk
    · cases hsome; exact hk
  nodup_parts := by
    have hmap : ((List.range n).filterMap fun r ↦
        if 0 < lam.parts.count (n - r) then some (n - r, lam.parts.count (n - r)) else none).map
          Prod.fst =
        ((List.range n).map (n - ·)).filter (fun c ↦ decide (0 < lam.parts.count c)) := by
      induction (List.range n) with
      | nil => simp
      | cons r rs ih =>
        dsimp only [List.filterMap_cons, List.map_cons, List.filter_cons]
        by_cases hk : 0 < lam.parts.count (n - r)
        · simp [hk, ih]
        · simp [hk, ih]
    rw [hmap]
    refine List.Nodup.filter _ (List.Nodup.map_on ?_ List.nodup_range)
    intro a ha b hb hab
    have := List.mem_range.mp ha
    have := List.mem_range.mp hb
    omega

/-- Round-trip multiset identity: `(toBinaryMultiplicity lam).toPartition.parts = lam.parts`. -/
@[simp, grind =]
theorem parts_toPartition_toBinaryMultiplicity {n : ℕ} (lam : n.Partition) :
    (toBinaryMultiplicity lam).toPartition.parts = lam.parts := by
  refine Multiset.ext.mpr fun c ↦ ?_
  rw [BinaryMultiplicityPartition.parts_toPartition, Multiset.coe_count,
    count_flatMap_replicate_of_nodup _ (toBinaryMultiplicity lam).nodup_parts]
  by_cases hc : c ∈ lam.parts
  · have hc_pos : 0 < c := lam.parts_pos hc
    have hc_le : c ≤ n := (Multiset.le_sum_of_mem hc).trans_eq lam.parts_sum
    have hk_pos : 0 < lam.parts.count c := Multiset.count_pos.mpr hc
    have hmem : (c, lam.parts.count c) ∈ (toBinaryMultiplicity lam).entries := by
      change (c, lam.parts.count c) ∈ (List.range n).filterMap _
      rw [List.mem_filterMap]
      refine ⟨n - c, List.mem_range.mpr (by omega), ?_⟩
      simp only [show n - (n - c) = c by omega, hk_pos, ↓reduceIte]
    have hcnt := (toBinaryMultiplicity lam).partMultiplicity_toPartition_of_mem hmem
    rw [TauCeti.partMultiplicity_eq_count, BinaryMultiplicityPartition.parts_toPartition,
      Multiset.coe_count, count_flatMap_replicate_of_nodup _
        (toBinaryMultiplicity lam).nodup_parts] at hcnt
    exact hcnt
  · have hnot : c ∉ (toBinaryMultiplicity lam).entries.map Prod.fst := by
      rw [List.mem_map]
      rintro ⟨p, hp, rfl⟩
      change p ∈ (List.range n).filterMap _ at hp
      rw [List.mem_filterMap] at hp
      rcases hp with ⟨r, _, hsome⟩
      split_ifs at hsome with hk
      · cases hsome; exact hc (Multiset.count_pos.mp hk)
    have hcnt := (toBinaryMultiplicity lam).partMultiplicity_toPartition_of_not_mem hnot
    rw [TauCeti.partMultiplicity_eq_count, BinaryMultiplicityPartition.parts_toPartition,
      Multiset.coe_count, count_flatMap_replicate_of_nodup _
        (toBinaryMultiplicity lam).nodup_parts] at hcnt
    rw [hcnt, Multiset.count_eq_zero.mpr hc]

/-- Round-trip degree identity: `(toBinaryMultiplicity lam).degree = n`. -/
@[simp, grind =]
theorem degree_toBinaryMultiplicity {n : ℕ} (lam : n.Partition) :
    (toBinaryMultiplicity lam).degree = n := by
  have hs := (toBinaryMultiplicity lam).toPartition.parts_sum
  rw [parts_toPartition_toBinaryMultiplicity, lam.parts_sum] at hs
  exact hs.symm

/-- Canonical round-trip preserves column-sum positivity. -/
theorem columnSum_pos_toPartition_toBinaryMultiplicity_iff {n : ℕ} (lam : n.Partition) :
    (0 : ℚ) < columnSum (toBinaryMultiplicity lam).toPartition ↔ (0 : ℚ) < columnSum lam := by
  rw [columnSum_pos_iff_isEvenPartition, columnSum_pos_iff_isEvenPartition,
    isEvenPartition_iff, isEvenPartition_iff, parts_toPartition_toBinaryMultiplicity]

/-- Canonical round-trip preserves `columnSumNat` positivity. -/
theorem columnSumNat_pos_toPartition_toBinaryMultiplicity_iff {n : ℕ} (lam : n.Partition) :
    0 < columnSumNat (toBinaryMultiplicity lam).toPartition ↔ 0 < columnSumNat lam := by
  rw [columnSumNat_pos_iff_isEvenPartition, columnSumNat_pos_iff_isEvenPartition,
    isEvenPartition_iff, isEvenPartition_iff, parts_toPartition_toBinaryMultiplicity]

/-- Prefix-free binary encoding of `BinaryMultiplicityPartition` via
`Computability.encodeBinaryNatList`. -/
def encodeBinaryMultiplicity (x : BinaryMultiplicityPartition) : List Bool :=
  encodeBinaryNatList (x.entries.flatMap fun p ↦ [p.1, p.2])

/-- Definitional equation for `encodeBinaryMultiplicity`. -/
theorem encodeBinaryMultiplicity_def (x : BinaryMultiplicityPartition) :
    encodeBinaryMultiplicity x = encodeBinaryNatList (x.entries.flatMap fun p ↦ [p.1, p.2]) :=
  rfl

private lemma flatMap_pair_injective :
    Function.Injective (fun L : List (ℕ × ℕ) ↦ L.flatMap fun p ↦ [p.1, p.2]) := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ h; cases L₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons p₁ ps₁ ih =>
    intro L₂ h; cases L₂ with
    | nil => simp at h
    | cons p₂ ps₂ =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨h1, h2, htl⟩ := h
      exact congrArg₂ List.cons (Prod.ext h1 h2) (ih htl)

/-- `encodeBinaryMultiplicity` is injective on `BinaryMultiplicityPartition`. -/
theorem encodeBinaryMultiplicity_injective : Function.Injective encodeBinaryMultiplicity :=
  fun _ _ h ↦ BinaryMultiplicityPartition.ext
    (flatMap_pair_injective (encodeBinaryNatList_injective h))

/-- Binary representation length bound $D = \mathcal{O}(\sum_i (\log_2 c_i + \log_2 k_i + 1))$. -/
theorem length_encodeBinaryMultiplicity_le (x : BinaryMultiplicityPartition) :
    (encodeBinaryMultiplicity x).length ≤
      (x.entries.map fun p ↦ 2 * (Nat.log 2 p.1 + Nat.log 2 p.2) + 8).sum := by
  rw [encodeBinaryMultiplicity_def]
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
    intro bs; induction bs with | nil => rfl | cons _ _ ih => simp; omega
  induction x.entries with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, encodeBinaryNatList_cons,
      List.length_append, hfm, List.length_cons, List.length_nil, List.map_cons, List.sum_cons]
    have h1 := length_encodeBinaryNat_le p.1
    have h2 := length_encodeBinaryNat_le p.2
    omega

private lemma card_filter_even_parts_toPartition (x : BinaryMultiplicityPartition) :
    (x.toPartition.parts.filter Even).card =
      ((x.entries.filter fun p ↦ decide (Even p.1)).map Prod.snd).sum := by
  rw [x.parts_toPartition]
  induction x.entries with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.filter_add, Multiset.card_add,
      List.filter_cons]
    by_cases hev : Even p.1
    · have hf : (↑(List.replicate p.2 p.1) : Multiset ℕ).filter Even =
          ↑(List.replicate p.2 p.1) := Multiset.filter_eq_self.mpr fun m hm ↦ by
        rw [Multiset.mem_coe, List.mem_replicate] at hm; exact hm.2 ▸ hev
      rw [hf, ih]
      simp [hev]
    · have hf : (↑(List.replicate p.2 p.1) : Multiset ℕ).filter Even = 0 :=
        Multiset.filter_eq_nil.mpr fun m hm ↦ by
          rw [Multiset.mem_coe, List.mem_replicate] at hm; exact hm.2 ▸ hev
      rw [hf, Multiset.card_zero, zero_add, ih]
      simp [hev]

/-- Column-sum positivity on `x : BinaryMultiplicityPartition` holds iff the sum of multiplicities
$k_i$ over even parts $c_i$ is even. -/
theorem columnSum_pos_toPartition_iff_even_sum (x : BinaryMultiplicityPartition) :
    (0 : ℚ) < columnSum x.toPartition ↔
      Even ((x.entries.filter fun p ↦ decide (Even p.1)).map Prod.snd).sum := by
  rw [columnSum_pos_iff_isEvenPartition, isEvenPartition_iff, card_filter_even_parts_toPartition]

/-- Parity product equivalence: $(-1)^{\sum_i p(k_i)(p(c_i) + 1)} = \prod_i
(-1)^{p(k_i)(p(c_i)+1)} = 1$ iff `(0 : ℚ) < columnSum x.toPartition`. -/
theorem columnSum_pos_toPartition_iff_parity_prod (x : BinaryMultiplicityPartition) :
    (-1 : ℤ) ^ (x.entries.map fun p ↦ (p.2 % 2) * (p.1 % 2 + 1)).sum =
      (x.entries.map fun p ↦ (-1 : ℤ) ^ ((p.2 % 2) * (p.1 % 2 + 1))).prod ∧
    ((0 : ℚ) < columnSum x.toPartition ↔
      (x.entries.map fun p ↦ (-1 : ℤ) ^ ((p.2 % 2) * (p.1 % 2 + 1))).prod = 1) := by
  have hpow : ∀ L : List ℕ, (-1 : ℤ) ^ L.sum = (L.map fun m ↦ (-1 : ℤ) ^ m).prod := by
    intro L; induction L with
    | nil => simp
    | cons a as ih => simp [pow_add, ih]
  have heq_prod := hpow (x.entries.map fun p ↦ (p.2 % 2) * (p.1 % 2 + 1))
  simp only [List.map_map, Function.comp_def] at heq_prod
  refine ⟨heq_prod, ?_⟩
  rw [← heq_prod, columnSum_pos_toPartition_iff_even_sum]
  have hmod : (x.entries.map fun p ↦ (p.2 % 2) * (p.1 % 2 + 1)).sum % 2 =
      ((x.entries.filter fun p ↦ decide (Even p.1)).map Prod.snd).sum % 2 := by
    induction x.entries with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hev : Even p.1
      · rcases hev with ⟨r, hr⟩
        simp only [show Even p.1 from ⟨r, hr⟩, decide_true, ↓reduceIte, List.map_cons,
          List.sum_cons]
        have hm1 : p.1 % 2 = 0 := by omega
        rw [hm1, zero_add, mul_one]; omega
      · rcases Nat.not_even_iff_odd.mp hev with ⟨r, hr⟩
        simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hm1 : p.1 % 2 = 1 := by omega
        rw [hm1]; simp only [Nat.reduceAdd]; omega
  have hiff : ∀ m : ℕ, ((-1 : ℤ) ^ m = 1) ↔ Even m := fun m ↦ by
    rcases Nat.even_or_odd m with h | h
    · rw [h.neg_one_pow]; simp [h]
    · rw [h.neg_one_pow]; simp [Nat.not_even_iff_odd.mpr h]
  rw [hiff, Nat.even_iff, Nat.even_iff, hmod]

/-- Concrete witness on $\lambda = [2^2] \vdash 4$ showing that replacing
$(-1)^{p(k_i)(p(c_i)+1)}$ by $(-1)^{p(k_i)} (-1)^{p(c_i)+1}$ in the parity product fails when
$c_i$ and $k_i$ are both even. -/
theorem counterexample_theorem6_step3_printed_factor :
    let x : BinaryMultiplicityPartition := ⟨[(2, 2)], by decide, by decide, by decide⟩
    (0 : ℚ) < columnSum x.toPartition ∧
      (x.entries.map fun p ↦ (-1 : ℤ) ^ ((p.2 % 2) * (p.1 % 2 + 1))).prod = 1 ∧
      (x.entries.map fun p ↦ (-1 : ℤ) ^ (p.2 % 2) * (-1 : ℤ) ^ (p.1 % 2 + 1)).prod ≠ 1 := by
  intro x
  have hev : isEvenPartition x.toPartition := by
    rw [isEvenPartition_iff, x.parts_toPartition]
    decide
  refine ⟨columnSum_pos_of_isEvenPartition hev, ?_, by decide⟩
  exact (columnSum_pos_toPartition_iff_parity_prod x).2.mp (columnSum_pos_of_isEvenPartition hev)

private lemma encodeBinaryNat_eq_cons {n : ℕ} (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private def binStepPair (b₀ b₁ : Bool) (st : List Bool) : List Bool :=
  let atStart := st.getD 0 false
  let expectK := st.getD 1 false
  let cEven := st.getD 2 false
  let accOdd := st.getD 3 false
  [ !b₀,
    if b₀ then expectK else !expectK,
    if b₀ && atStart && !expectK then !b₁ else cEven,
    if b₀ && atStart && expectK && cEven && b₁ then !accOdd else accOdd ]

private def binStep (q : (List Bool × ℕ) × List Bool) : List Bool :=
  let W := q.1.1
  let idx := q.1.2
  binStepPair (W.getD (2 * idx) false) (W.getD (2 * idx + 1) false) q.2

private def binIterPairs (W : List Bool) (off : ℕ) (st : List Bool) : ℕ → List Bool
  | 0 => st
  | n + 1 =>
    binStepPair (W.getD (2 * (off + n)) false) (W.getD (2 * (off + n) + 1) false)
      (binIterPairs W off st n)

private lemma binIterPairs_zero_eq_iterUnary (W : List Bool) (init : List Bool) (k : ℕ) :
    binIterPairs W 0 init k = iterUnary binStep (fun _ ↦ init) W k := by
  induction k with
  | zero => rw [binIterPairs, iterUnary_zero]
  | succ k ih => rw [binIterPairs, iterUnary_succ, ← ih, zero_add]; rfl

private lemma binIterPairs_add (W : List Bool) (off : ℕ) (st : List Bool) (a b : ℕ) :
    binIterPairs W off st (a + b) = binIterPairs W (off + a) (binIterPairs W off st a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← add_assoc, binIterPairs, binIterPairs, ih, add_assoc]

private lemma binIterPairs_append (W₁ W₂ : List Bool) (m : ℕ) (hW : W₁.length = 2 * m)
    (st : List Bool) (k : ℕ) :
    binIterPairs (W₁ ++ W₂) m st k = binIterPairs W₂ 0 st k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [binIterPairs, binIterPairs, ih, zero_add]
    have h1 : (W₁ ++ W₂).getD (2 * (m + k)) false = W₂.getD (2 * k) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), show 2 * (m + k) - W₁.length = 2 * k by omega]
    have h2 : (W₁ ++ W₂).getD (2 * (m + k) + 1) false = W₂.getD (2 * k + 1) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega),
        show 2 * (m + k) + 1 - W₁.length = 2 * k + 1 by omega]
    rw [h1, h2]

private lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := by
  induction bs with | nil => rfl | cons _ _ ih => simp; omega

private lemma getD_flatMap_pair {bs rest : List Bool} {j : ℕ} (hj : j < bs.length) :
    (bs.flatMap (fun b ↦ [true, b]) ++ rest).getD (2 * j) false = true ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ rest).getD (2 * j + 1) false = bs.getD j false := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simpa [show 2 * (j + 1) = 2 * j + 2 by omega,
        show 2 * (j + 1) + 1 = 2 * j + 3 by omega] using ih (by simpa using hj)

private lemma binIterPairs_single_pos (d : ℕ) (hd : 0 < d) (rest : List Bool)
    (exp cEv acc : Bool) :
    let enc := (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) ++ [false, false]
    binIterPairs (enc ++ rest) 0 [true, exp, cEv, acc] ((encodeBinaryNat d).length + 1) =
      [true, !exp,
        if !exp then decide (Even d) else cEv,
        if exp && cEv && decide (d % 2 = 1) then !acc else acc] := by
  intro enc
  have hcons := encodeBinaryNat_eq_cons hd.ne'
  let bs := encodeBinaryNat d
  have hbs_pos : 0 < bs.length := by simp [bs, hcons]
  have hstep0 : binIterPairs (enc ++ rest) 0 [true, exp, cEv, acc] 1 =
      [false, exp, if !exp then !decide (d % 2 = 1) else cEv,
        if exp && cEv && decide (d % 2 = 1) then !acc else acc] := by
    rw [binIterPairs, binIterPairs, zero_add, mul_zero, zero_add]
    have hg := getD_flatMap_pair (bs := bs) (rest := [false, false] ++ rest) hbs_pos
    have h0' : (enc ++ rest).getD 0 false = true := by
      have hsub : enc ++ rest = (bs.flatMap fun b ↦ [true, b]) ++ ([false, false] ++ rest) :=
        List.append_assoc _ _ _
      rw [hsub, show (0 : ℕ) = 2 * 0 by rfl, hg.1]
    have h1' : (enc ++ rest).getD 1 false = decide (d % 2 = 1) := by
      have hsub : enc ++ rest = (bs.flatMap fun b ↦ [true, b]) ++ ([false, false] ++ rest) :=
        List.append_assoc _ _ _
      rw [hsub, show (1 : ℕ) = 2 * 0 + 1 by rfl, hg.2]
      dsimp only [bs]
      rw [hcons, List.getD_cons_zero]
    rw [h0', h1']
    cases exp <;> cases cEv <;> cases acc <;> simp [binStepPair]
  have hmid : ∀ r ≤ bs.length - 1,
      binIterPairs (enc ++ rest) 1
        [false, exp, if !exp then !decide (d % 2 = 1) else cEv,
          if exp && cEv && decide (d % 2 = 1) then !acc else acc] r =
        [false, exp, if !exp then !decide (d % 2 = 1) else cEv,
          if exp && cEv && decide (d % 2 = 1) then !acc else acc] := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [binIterPairs, ih (by omega)]
      have hlt : 1 + r < bs.length := by omega
      have hg := getD_flatMap_pair (bs := bs) (rest := [false, false] ++ rest) hlt
      have hg1 : (enc ++ rest).getD (2 * (1 + r)) false = true := by
        simpa [enc, bs, List.append_assoc] using hg.1
      rw [hg1]
      simp [binStepPair]
  have hsplit : bs.length + 1 = 1 + (bs.length - 1) + 1 := by omega
  change binIterPairs (enc ++ rest) 0 [true, exp, cEv, acc] (bs.length + 1) = _
  rw [hsplit, binIterPairs_add, binIterPairs_add, hstep0, hmid _ le_rfl, binIterPairs]
  have hdelim : (enc ++ rest).getD (2 * (1 + (bs.length - 1))) false = false := by
    have hlen : 2 * (1 + (bs.length - 1)) = (bs.flatMap fun b ↦ [true, b]).length := by
      rw [flatMap_pair_length]; omega
    rw [show enc ++ rest = (bs.flatMap fun b ↦ [true, b]) ++ (false :: false :: rest) by
      simp [enc, bs, List.append_assoc],
      List.getD_eq_getElem?_getD, hlen, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  simp only [Nat.zero_add, Nat.add_zero]
  rw [hdelim]
  have hev_eq : (!decide (d % 2 = 1)) = decide (Even d) := by
    rcases Nat.mod_two_eq_zero_or_one d with hm | hm <;> simp [Nat.even_iff, hm]
  rw [hev_eq]
  cases exp <;> simp [binStepPair, binIterPairs]

private lemma binIterPairs_entries (L : List (ℕ × ℕ)) (hpos : ∀ p ∈ L, 0 < p.1 ∧ 0 < p.2)
    (cEv acc : Bool) :
    let W := encodeBinaryNatList (L.flatMap fun p ↦ [p.1, p.2])
    binIterPairs W 0 [true, false, cEv, acc] (W.length / 2) =
      [true, false, if L.isEmpty then cEv else decide (Even L.getLast!.1),
        xor acc (decide (Odd ((L.filter fun p ↦ decide (Even p.1)).map Prod.snd).sum))] := by
  induction L generalizing cEv acc with
  | nil => simp [encodeBinaryNatList_nil, binIterPairs]
  | cons p ps ih =>
    obtain ⟨hp1, hp2⟩ := hpos p List.mem_cons_self
    let enc1 := (encodeBinaryNat p.1).flatMap (fun b ↦ [true, b]) ++ [false, false]
    let enc2 := (encodeBinaryNat p.2).flatMap (fun b ↦ [true, b]) ++ [false, false]
    let Wrest := encodeBinaryNatList (ps.flatMap fun q ↦ [q.1, q.2])
    have henc1 : enc1.length = 2 * ((encodeBinaryNat p.1).length + 1) := by simp [enc1]; omega
    have henc2 : enc2.length = 2 * ((encodeBinaryNat p.2).length + 1) := by simp [enc2]; omega
    have hW : encodeBinaryNatList ((p :: ps).flatMap fun q ↦ [q.1, q.2]) =
        enc1 ++ (enc2 ++ Wrest) := by
      simp [List.flatMap_cons, encodeBinaryNatList_cons, enc1, enc2, Wrest, List.append_assoc]
    have hWlen : (enc1 ++ (enc2 ++ Wrest)).length / 2 =
        ((encodeBinaryNat p.1).length + 1) + (((encodeBinaryNat p.2).length + 1) +
          Wrest.length / 2) := by
      simp only [List.length_append, henc1, henc2]; omega
    change binIterPairs (encodeBinaryNatList ((p :: ps).flatMap fun q ↦ [q.1, q.2])) 0
        [true, false, cEv, acc] _ = _
    rw [hW, hWlen, binIterPairs_add]
    have h1 := binIterPairs_single_pos p.1 hp1 (enc2 ++ Wrest) false cEv acc
    dsimp only [enc1] at h1
    simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h1
    rw [h1, Nat.zero_add,
      binIterPairs_append enc1 (enc2 ++ Wrest) ((encodeBinaryNat p.1).length + 1) henc1,
      binIterPairs_add]
    have h2 := binIterPairs_single_pos p.2 hp2 Wrest true (decide (Even p.1)) acc
    dsimp only [enc2] at h2
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at h2
    rw [h2, Nat.zero_add,
      binIterPairs_append enc2 Wrest ((encodeBinaryNat p.2).length + 1) henc2]
    have hih := ih (fun q hq ↦ hpos q (List.mem_cons_of_mem p hq)) (decide (Even p.1))
      (if decide (Even p.1) && decide (p.2 % 2 = 1) then !acc else acc)
    rw [hih]
    have hacc : xor (if decide (Even p.1) && decide (p.2 % 2 = 1) then !acc else acc)
          (decide (Odd ((ps.filter fun q ↦ decide (Even q.1)).map Prod.snd).sum)) =
        xor acc
          (decide (Odd (((p :: ps).filter fun q ↦ decide (Even q.1)).map Prod.snd).sum)) := by
      rw [List.filter_cons]
      by_cases hev : Even p.1
      · simp only [hev, decide_true, ↓reduceIte, Bool.true_and, List.map_cons, List.sum_cons]
        rcases Nat.mod_two_eq_zero_or_one p.2 with hm | hm
        · have hs : Odd (p.2 + ((ps.filter fun q ↦ decide (Even q.1)).map Prod.snd).sum) ↔
              Odd ((ps.filter fun q ↦ decide (Even q.1)).map Prod.snd).sum := by
            rw [Nat.odd_iff, Nat.odd_iff]; omega
          simp [hm, hs]
        · have hs : Odd (p.2 + ((ps.filter fun q ↦ decide (Even q.1)).map Prod.snd).sum) ↔
              ¬ Odd ((ps.filter fun q ↦ decide (Even q.1)).map Prod.snd).sum := by
            rw [Nat.odd_iff, Nat.odd_iff]; omega
          simp only [hm, decide_true, ↓reduceIte, hs, decide_not]
          cases acc <;>
            cases decide (Odd ((ps.filter fun q ↦ decide (Even q.1)).map Prod.snd).sum) <;> rfl
      · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    have hlast : (if ps.isEmpty then decide (Even p.1) else decide (Even ps.getLast!.1)) =
        decide (Even (p :: ps).getLast!.1) := by
      cases ps with
      | nil => simp
      | cons q qs => simp
    rw [hacc, hlast]; rfl

private lemma binParityDecider_spec (x : BinaryMultiplicityPartition) :
    let W := encodeBinaryMultiplicity x;
    !(iterUnary binStep (fun _ ↦ [true, false, false, false]) W (W.length / 2)).getD 3 false =
        true ↔
      (0 : ℚ) < columnSum x.toPartition := by
  intro W
  rw [← binIterPairs_zero_eq_iterUnary]
  have hres := binIterPairs_entries x.entries (fun p hp ↦ ⟨x.part_pos p hp, x.mult_pos p hp⟩)
    false false
  dsimp only at hres
  change binIterPairs W 0 [true, false, false, false] (W.length / 2) = _ at hres
  rw [hres, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero,
    Bool.false_xor, columnSum_pos_toPartition_iff_even_sum]
  by_cases h : Odd ((x.entries.filter fun p ↦ decide (Even p.1)).map Prod.snd).sum
  · simp [h, Nat.not_even_iff_odd.mpr h]
  · simp [h, Nat.not_odd_iff_even.mp h]

private lemma computableInPolyTime_binStep :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) binStep := by
  let idB : List Bool → List Bool := id
  let encS := encodeProdList (encodeProdList idB unaryUnit) idB
  have hW : ComputableInPolyTime encS idB (fun q ↦ q.1.1) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)
  have hidx : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  have hst : ComputableInPolyTime encS idB (fun q ↦ q.2) := computableInPolyTime_snd _ _
  have h2idx : ComputableInPolyTime encS unaryUnit (fun q ↦ 2 * q.1.2) :=
    ((computableInPolyTime_const encS unaryUnit 2).prodMk hidx).comp computableInPolyTime_mul_unary
  have hb0 : ComputableInPolyTime encS encodeBool (fun q ↦ q.1.1.getD (2 * q.1.2) false) :=
    (hW.prodMk h2idx).comp computableInPolyTime_list_getD
  have hb1 : ComputableInPolyTime encS encodeBool (fun q ↦ q.1.1.getD (2 * q.1.2 + 1) false) :=
    (hW.prodMk ((h2idx.prodMk (computableInPolyTime_const encS unaryUnit 1)).comp
      computableInPolyTime_add_unary)).comp computableInPolyTime_list_getD
  have hs0 : ComputableInPolyTime encS encodeBool (fun q ↦ q.2.getD 0 false) :=
    (hst.prodMk (computableInPolyTime_const encS unaryUnit 0)).comp computableInPolyTime_list_getD
  have hs1 : ComputableInPolyTime encS encodeBool (fun q ↦ q.2.getD 1 false) :=
    (hst.prodMk (computableInPolyTime_const encS unaryUnit 1)).comp computableInPolyTime_list_getD
  have hs2 : ComputableInPolyTime encS encodeBool (fun q ↦ q.2.getD 2 false) :=
    (hst.prodMk (computableInPolyTime_const encS unaryUnit 2)).comp computableInPolyTime_list_getD
  have hs3 : ComputableInPolyTime encS encodeBool (fun q ↦ q.2.getD 3 false) :=
    (hst.prodMk (computableInPolyTime_const encS unaryUnit 3)).comp computableInPolyTime_list_getD
  have hb0' := hb0.not
  have hexp' := ComputableInPolyTime.ite hb0 hs1 hs1.not
  have hcEv' := ComputableInPolyTime.ite ((hb0.and hs0).and hs1.not) hb1.not hs2
  have hacc' :=
    ComputableInPolyTime.ite ((((hb0.and hs0).and hs1).and hs2).and hb1) hs3.not hs3
  have pcons {f : ((List Bool × ℕ) × List Bool) → Bool}
      {g : ((List Bool × ℕ) × List Bool) → List Bool}
      (hf : ComputableInPolyTime encS encodeBool f)
      (hg : ComputableInPolyTime encS idB g) :
      ComputableInPolyTime encS idB (fun q ↦ f q :: g q) :=
    (hf.prodMk hg).comp computableInPolyTime_list_cons
  exact (pcons hb0' (pcons hexp' (pcons hcEv'
    (pcons hacc' (computableInPolyTime_const encS idB []))))).of_eq fun _ ↦ rfl

/-- Deciding positivity `(0 : ℚ) < columnSum x.toPartition` in the binary part-multiplicity
presentation `encodeBinaryMultiplicity` belongs to `InP`. -/
theorem inP_columnSum_pos_binary :
    InP encodeBinaryMultiplicity
      {x : BinaryMultiplicityPartition | (0 : ℚ) < columnSum x.toPartition} := by
  let idB : List Bool → List Bool := id
  have hbound : ComputableInPolyTime idB unaryUnit (fun W : List Bool ↦ W.length / 2) :=
    ((computableInPolyTime_length idB).prodMk
      (computableInPolyTime_const idB unaryUnit 2)).comp computableInPolyTime_div_unary
  have hinit : ComputableInPolyTime idB idB (fun _ : List Bool ↦ [true, false, false, false]) :=
    computableInPolyTime_const idB idB [true, false, false, false]
  have hlen : ∀ (W : List Bool) (j : ℕ), j ≤ W.length / 2 →
      (iterUnary binStep (fun _ ↦ [true, false, false, false]) W j).length ≤
        (Polynomial.C 4).eval W.length := fun W j _ ↦ by
    cases j with
    | zero => simp [iterUnary_zero]
    | succ j => simp [iterUnary_succ, binStep, binStepPair]
  have hiter := hbound.iterate_unary hinit computableInPolyTime_binStep (Polynomial.C 4) hlen
  have hdBits : ComputableInPolyTime idB encodeBool
      (fun W : List Bool ↦
        !(iterUnary binStep (fun _ ↦ [true, false, false, false]) W (W.length / 2)).getD 3 false) :=
    ((hiter.prodMk (computableInPolyTime_const idB unaryUnit 3)).comp
      computableInPolyTime_list_getD).not
  have henc : ComputableInPolyTime encodeBinaryMultiplicity idB encodeBinaryMultiplicity :=
    (computableInPolyTime_id idB).reencode fun _ ↦ rfl
  exact inP_iff.mpr ⟨_, fun x ↦ (binParityDecider_spec x).symm, henc.comp hdBits⟩

/-- Deciding positivity `0 < columnSumNat x.toPartition` in the binary part-multiplicity
presentation `encodeBinaryMultiplicity` belongs to `InP`. -/
theorem inP_columnSumNat_pos_binary :
    InP encodeBinaryMultiplicity
      {x : BinaryMultiplicityPartition | 0 < columnSumNat x.toPartition} := by
  simpa [← cast_columnSumNat] using inP_columnSum_pos_binary

/-- Non-vacuity benchmark on $[4, 3, 2] \vdash 9$: two even parts (`4`, `2`) give `0 < columnSum`
and membership in the positive unary and binary decision sets. -/
theorem columnSum_pos_four_three_two :
    let x : BinaryMultiplicityPartition :=
      ⟨[(4, 1), (3, 1), (2, 1)], by decide, by decide, by decide⟩
    (0 : ℚ) < columnSum x.toPartition ∧ 0 < columnSumNat x.toPartition := by
  intro x
  have hev : isEvenPartition x.toPartition := by
    rw [isEvenPartition_iff, x.parts_toPartition]
    decide
  exact ⟨columnSum_pos_of_isEvenPartition hev, columnSumNat_pos_of_isEvenPartition hev⟩

/-- Non-vacuity benchmark on $[4, 3] \vdash 7$: one even part (`4`) gives `columnSum = 0` and
non-membership in the positive unary and binary decision sets. -/
theorem columnSum_zero_four_three :
    let y : BinaryMultiplicityPartition := ⟨[(4, 1), (3, 1)], by decide, by decide, by decide⟩
    columnSum y.toPartition = 0 ∧ columnSumNat y.toPartition = 0 := by
  intro y
  have hnev : ¬ isEvenPartition y.toPartition := by
    rw [isEvenPartition_iff, y.parts_toPartition]
    decide
  exact ⟨columnSum_eq_zero_of_not_isEvenPartition hnev,
    columnSumNat_eq_zero_of_not_isEvenPartition hnev⟩

/-- Non-vacuity benchmark for paired even-cycle splitting on $[4, 2] \vdash 6$: `twoBlockCycle 4 2`
splits into two $[2^2, 1^2]$ involutions. -/
theorem twoBlockCycle_four_two_splitting :
    let a₁ := cycleSpiralFactor1 (⟨3, by decide⟩ : Fin 4)
    let a₂ := cycleSpiralFactor2 (⟨3, by decide⟩ : Fin 4)
    let b₁ := cycleSpiralFactor1 (⟨0, by decide⟩ : Fin 2)
    let b₂ := cycleSpiralFactor2 (⟨0, by decide⟩ : Fin 2)
    let σ₁ := Perm.finSumPerm a₁ b₁
    let σ₂ := Perm.finSumPerm a₂ b₂
    let μ := twoOnePartition 6 2 (by decide)
    σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧ σ₂ * σ₁ = twoBlockCycle 4 2 ∧
      σ₁ ∈ (conjClassOfPartition μ).carrier ∧ σ₂ ∈ (conjClassOfPartition μ).carrier := by
  have hs := twoBlockCycle_even_splitting (k₁ := 2) (k₂ := 1) (by decide) (by decide)
  exact ⟨hs.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩

/-! ### 4. Partition Scaling and Scaling Monotonicity -/

/-- Scaled partition $\alpha \lambda \vdash \alpha n$ obtained by multiplying the multiplicity of
every part of $\lambda \vdash n$ by $\alpha \in \mathbb{N}$. -/
def scalePartition {n : ℕ} (α : ℕ) (lam : n.Partition) : (α * n).Partition :=
  Nat.Partition.ofSums (α * n) (α • lam.parts)
    (by rw [Multiset.sum_nsmul, lam.parts_sum, smul_eq_mul])

/-- Parts multiset of `scalePartition α lam` is `α • lam.parts`. -/
@[simp, grind =]
theorem scalePartition_parts {n : ℕ} (α : ℕ) (lam : n.Partition) :
    (scalePartition α lam).parts = α • lam.parts := by
  rw [scalePartition, Nat.Partition.ofSums_parts]
  refine Multiset.filter_eq_self.mpr fun m hm ↦ ?_
  rcases Multiset.mem_nsmul.mp hm with ⟨_, hm'⟩
  exact (lam.parts_pos hm').ne'

private lemma multiset_count_nsmul {β : Type*} [DecidableEq β] (α : ℕ) (s : Multiset β) (b : β) :
    (α • s).count b = α * s.count b := by
  induction α with
  | zero => simp
  | succ α ih => rw [succ_nsmul, Multiset.count_add, ih, Nat.succ_mul]

/-- Scaling multiplies every part multiplicity by $\alpha$. -/
@[grind =]
theorem partMultiplicity_scalePartition {n : ℕ} (α : ℕ) (lam : n.Partition) (c : ℕ) :
    TauCeti.partMultiplicity (scalePartition α lam) c = α * TauCeti.partMultiplicity lam c := by
  rw [TauCeti.partMultiplicity_eq_count, TauCeti.partMultiplicity_eq_count, scalePartition_parts,
    multiset_count_nsmul]

private lemma multiset_filter_nsmul {β : Type*} (p : β → Prop) [DecidablePred p]
    (α : ℕ) (s : Multiset β) :
    (α • s).filter p = α • (s.filter p) := by
  induction α with
  | zero => simp
  | succ α ih => rw [succ_nsmul, Multiset.filter_add, ih, succ_nsmul]

/-- The scaled partition $\alpha \lambda$ is even iff $\alpha$ is even or $\lambda$ is even. -/
theorem isEvenPartition_scalePartition_iff {n : ℕ} (α : ℕ) (lam : n.Partition) :
    isEvenPartition (scalePartition α lam) ↔ Even α ∨ isEvenPartition lam := by
  rw [isEvenPartition_iff, isEvenPartition_iff, scalePartition_parts, multiset_filter_nsmul,
    Multiset.card_nsmul, Nat.even_mul]

/-- Vanishing scaling property: if `columnSum (scalePartition α lam) = 0`, then
`columnSum lam = 0`. -/
theorem columnSum_eq_zero_of_scalePartition_eq_zero {n : ℕ} (α : ℕ) (lam : n.Partition)
    (h : columnSum (scalePartition α lam) = 0) : columnSum lam = 0 := by
  rw [columnSum_eq_zero_iff_not_isEvenPartition, isEvenPartition_scalePartition_iff, not_or] at h
  exact columnSum_eq_zero_of_not_isEvenPartition h.2

/-- Natural-number vanishing scaling property: if `columnSumNat (scalePartition α lam) = 0`, then
`columnSumNat lam = 0`. -/
theorem columnSumNat_eq_zero_of_scalePartition_eq_zero {n : ℕ} (α : ℕ) (lam : n.Partition)
    (h : columnSumNat (scalePartition α lam) = 0) : columnSumNat lam = 0 := by
  rw [columnSumNat_eq_zero_iff_not_isEvenPartition, isEvenPartition_scalePartition_iff, not_or] at h
  exact columnSumNat_eq_zero_of_not_isEvenPartition h.2

/-- Odd scaling positivity property: if `0 < columnSum (scalePartition α lam)` and `Odd α`, then
`0 < columnSum lam`. -/
theorem columnSum_pos_of_scalePartition_pos_of_odd {n : ℕ} {α : ℕ} {lam : n.Partition}
    (h : (0 : ℚ) < columnSum (scalePartition α lam)) (hodd : Odd α) :
    (0 : ℚ) < columnSum lam := by
  rw [columnSum_pos_iff_isEvenPartition, isEvenPartition_scalePartition_iff] at h
  exact columnSum_pos_of_isEvenPartition (h.resolve_left (Nat.not_even_iff_odd.mpr hodd))

/-- Natural-number odd scaling positivity property: if `0 < columnSumNat (scalePartition α lam)`
and `Odd α`, then `0 < columnSumNat lam`. -/
theorem columnSumNat_pos_of_scalePartition_pos_of_odd {n : ℕ} {α : ℕ} {lam : n.Partition}
    (h : 0 < columnSumNat (scalePartition α lam)) (hodd : Odd α) :
    0 < columnSumNat lam := by
  rw [columnSumNat_pos_iff_isEvenPartition, isEvenPartition_scalePartition_iff] at h
  exact columnSumNat_pos_of_isEvenPartition (h.resolve_left (Nat.not_even_iff_odd.mpr hodd))

/-- Even scaling always yields a positive column sum: if `Even α`, then
`0 < columnSum (scalePartition α lam)`. -/
theorem columnSum_scalePartition_pos_of_even {n : ℕ} {α : ℕ} (hα : Even α) (lam : n.Partition) :
    (0 : ℚ) < columnSum (scalePartition α lam) :=
  columnSum_pos_of_isEvenPartition ((isEvenPartition_scalePartition_iff α lam).mpr (Or.inl hα))

/-- Even scaling always yields `0 < columnSumNat (scalePartition α lam)`. -/
theorem columnSumNat_scalePartition_pos_of_even {n : ℕ} {α : ℕ} (hα : Even α) (lam : n.Partition) :
    0 < columnSumNat (scalePartition α lam) :=
  columnSumNat_pos_of_isEvenPartition ((isEvenPartition_scalePartition_iff α lam).mpr (Or.inl hα))

/-- Sharpness witness for the odd-$\alpha$ hypothesis in scaling positivity: with positive even
factor $\alpha = 2$ and $\lambda = [2] \vdash 2$, `columnSum lam = 0` while
`0 < columnSum (scalePartition 2 lam)`. -/
theorem scalePartition_two_sharpness_witness :
    let lam : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    0 < (2 : ℕ) ∧ columnSum lam = 0 ∧ (0 : ℚ) < columnSum (scalePartition 2 lam) := by
  intro lam
  have hnev : ¬ isEvenPartition lam := by
    rw [isEvenPartition_iff_even_sub_card_parts, Nat.Partition.indiscrete_parts (by decide)]
    decide
  exact ⟨by decide, columnSum_eq_zero_of_not_isEvenPartition hnev,
    columnSum_scalePartition_pos_of_even (⟨1, rfl⟩ : Even 2) lam⟩

end Papers.arxiv_2406_17613

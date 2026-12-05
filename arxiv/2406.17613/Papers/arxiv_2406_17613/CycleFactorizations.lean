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

public import Papers.arxiv_2406_17613.Defs
public import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Involutive Segment and Single-Cycle Factorizations

This module formalizes Section 6.1 of `arXiv:2406.17613v1` under
standard Lean axioms on canonical shared carriers (`Equiv.Perm`, `Nat.Partition`, and `finRotate`):

1. **Involutions, fixed points, and dihedral factorizations**: `fixedPointCount`, cycle-partition
   characterizations of involutions, structure-constant pair counting, and `IsDihedralFactor`.
2. **Two-spiral and segment factorizations**: `cycleSpiralFactor1`, `cycleSpiralFactor2`,
   `segmentFactor1`, `segmentFactor2`, `segmentFactor2Ext`, unique involutive factorization of
   $[1 \to \dots \to p]$ ($p > 1$, Lemma 4 `\label{facto21}`, Figure 6), concrete $p = 6, 7$
   evaluations, cycle-type formulas on both $\{2, \dots, p\}$ and $S_p$ (Proposition 2
   `\label{enumFacto21}`), and counterexamples at $p = 3$ and $p = 4$ showing the domain split in
   Proposition 2.
3. **Single-cycle splittings**: `existsUnique_cycle_involution_splitting`, count $n$ of
   $[2^{(n-1)/2}, 1]$ splittings for odd $n$ (Theorem 7 `\label{factoP21}`, Figure 7 $n = 7$
   benchmark), and $n = n/2 + n/2$ splittings (with $0$ same-class splittings) for even $n \ge 2$
   (Theorem 8 `\label{factoP21Even}`).

## Main declarations

- `Papers.arxiv_2406_17613.fixedPointCount`,
  `Papers.arxiv_2406_17613.IsDihedralFactor`,
  `Papers.arxiv_2406_17613.classStructureConstant_twoOne_eq_card_isDihedralFactor`.
- `Papers.arxiv_2406_17613.cycleSpiralFactor1`,
  `Papers.arxiv_2406_17613.cycleSpiralFactor2`,
  `Papers.arxiv_2406_17613.segmentFactor1`,
  `Papers.arxiv_2406_17613.segmentFactor2`,
  `Papers.arxiv_2406_17613.segmentFactor2Ext`,
  `Papers.arxiv_2406_17613.existsUnique_segment_factorization`,
  `Papers.arxiv_2406_17613.counterexample_enumFacto21_odd_on_tail`,
  `Papers.arxiv_2406_17613.counterexample_enumFacto21_even_extended`.
- `Papers.arxiv_2406_17613.existsUnique_cycle_involution_splitting`,
  `Papers.arxiv_2406_17613.classStructureConstant_twoOne_indiscrete_odd`,
  `Papers.arxiv_2406_17613.card_odd_cycle_splittings`,
  `Papers.arxiv_2406_17613.card_cycle_involution_splittings`,
  `Papers.arxiv_2406_17613.even_cycle_splittings_summary`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`):
  - Section 6.1, Lemma 4 (`\label{facto21}`, Figure 6) and Proposition 2:
    `segmentFactor1`, `segmentFactor2`, `segmentFactor2Ext`, `existsUnique_segment_factorization`,
    `segmentFactor_six`, `segmentFactor_seven`, `parts_partition_segmentFactor1_of_even`,
    `parts_partition_segmentFactor1_of_odd`, `parts_partition_segmentFactor2_of_even`,
    `parts_partition_segmentFactor2_of_odd`, `parts_partition_segmentFactor2Ext_of_even`,
    `parts_partition_segmentFactor2Ext_of_odd`.
  - Section 6.1, Theorem 7 (`\label{factoP21}`, Figure 7) and Theorem 8:
    `existsUnique_cycle_involution_splitting`, `classStructureConstant_twoOne_indiscrete_odd`,
    `card_odd_cycle_splittings`, `card_odd_cycle_splittings_seven`,
    `card_cycle_involution_splittings`, `card_even_cycle_splittings_left`,
    `card_even_cycle_splittings_right`, `card_even_cycle_splittings_same_class_eq_zero`,
    `even_cycle_splittings_summary`.

## Formalization Notes

In Proposition 2 (`Column_Sum_CC_V18.tex`, lines 1633–1647), $\sigma_2$ is
the unique involutive factor acting on $\{2, \dots, p\}$ from Lemma 4 (line 1628 notes extension to
$S_p$ via $\sigma_2(1) = 1$). Bullet 1 states cycle structure $[2^{p/2 - 1}, 1]$ for even $p$ (its
cycle type on $\{2, \dots, p\}$; extended to $S_p$ it has cycle type $[2^{p/2 - 1}, 1^2]$), whereas
bullet 2 states $[2^{(p-1)/2}, 1]$ for odd $p$ (its cycle type on $S_p$; on $\{2, \dots, p\}$ it
has cycle type $[2^{(p-1)/2}]$, as used in lines 1769, 1827, and 1950). See
`counterexample_enumFacto21_odd_on_tail`, `counterexample_enumFacto21_even_extended`, and
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2406_17613

open Equiv
open scoped BigOperators Nat

/-! ### 1. Involutions, Fixed-Point Counts, and Dihedral Factorizations -/

/-- Number of fixed points $\lvert \{x \in \alpha \mid \sigma(x) = x\} \rvert$ of $\sigma$,
guarded by `[Finite α]` in finite-set applications. -/
noncomputable def fixedPointCount {α : Type*} (σ : Perm α) : ℕ :=
  Nat.card {x : α // σ x = x}

theorem fixedPointCount_def {α : Type*} (σ : Perm α) :
    fixedPointCount σ = Nat.card {x : α // σ x = x} := rfl

/-- `fixedPointCount` as a `Finset.filter` cardinality over `Fintype`. -/
theorem fixedPointCount_eq_card_filter {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    fixedPointCount σ = (Finset.univ.filter fun x : α ↦ σ x = x).card := by
  rw [fixedPointCount, ← Fintype.card_eq_nat_card]
  exact Fintype.card_of_subtype (Finset.univ.filter fun x : α ↦ σ x = x) (by simp)

/-- `fixedPointCount σ` equals `Fintype.card α - σ.support.card`. -/
theorem fixedPointCount_eq_sub_support {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    fixedPointCount σ = Fintype.card α - σ.support.card := by
  rw [fixedPointCount, ← Fintype.card_eq_nat_card, Perm.card_subtype_apply_eq]

@[simp, grind =]
theorem fixedPointCount_permCongr {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    fixedPointCount (e.permCongr σ) = fixedPointCount σ :=
  Nat.card_congr ⟨fun x ↦ ⟨e.symm x.1, by simpa [Equiv.permCongr_apply] using congrArg e.symm x.2⟩,
    fun x ↦ ⟨e x.1, by simp [Equiv.permCongr_apply, x.2]⟩,
    fun x ↦ Subtype.ext (e.apply_symm_apply x.1), fun x ↦ Subtype.ext (e.symm_apply_apply x.1)⟩

@[simp, grind =]
theorem fixedPointCount_conj {α : Type*} (γ σ : Perm α) :
    fixedPointCount (γ * σ * γ⁻¹) = fixedPointCount σ := fixedPointCount_permCongr γ σ

/-- Cycle-partition multiset of any involution $\sigma^2 = 1$ in terms of `fixedPointCount σ`. -/
theorem parts_partition_of_mul_self_eq_one {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α}
    (hσ : σ * σ = 1) :
    2 * ((Fintype.card α - fixedPointCount σ) / 2) + fixedPointCount σ = Fintype.card α ∧
      σ.partition.parts = Multiset.replicate ((Fintype.card α - fixedPointCount σ) / 2) 2 +
        Multiset.replicate (fixedPointCount σ) 1 := by
  have hord : orderOf σ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr (by rwa [sq])
  have hct : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
    Multiset.eq_replicate_card.mpr fun x hx ↦ by
      have := Perm.two_le_of_mem_cycleType hx
      have := Nat.le_of_dvd (by decide) ((Perm.dvd_of_mem_cycleType hx).trans hord); omega
  have hs := σ.sum_cycleType; rw [hct, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hs
  have hfix := fixedPointCount_eq_sub_support σ; have := Finset.card_le_univ σ.support
  exact ⟨by omega, by rw [Perm.parts_partition, hct,
    (by omega : (Fintype.card α - fixedPointCount σ) / 2 = σ.cycleType.card), ← hfix]⟩

/-- Membership in $\mathcal{C}_{[2^k, 1^{n-2k}]}$ is characterized by $\sigma^2 = 1$ and
`fixedPointCount σ = n - 2 * k`. -/
theorem mem_carrier_twoOnePartition_iff {n k : ℕ} {hk : 2 * k ≤ n} {σ : Perm (Fin n)} :
    σ ∈ (conjClassOfPartition (twoOnePartition n k hk)).carrier ↔
      σ * σ = 1 ∧ fixedPointCount σ = n - 2 * k := by
  refine ⟨fun hmem ↦ ?_, fun ⟨hinv, hfix⟩ ↦ ?_⟩
  · have hinv := (mul_self_eq_one_iff_isTwoOnePartition hmem).mpr
      (isTwoOnePartition_twoOnePartition n k hk)
    have hc1 := congrArg (Multiset.count 1) (mem_carrier_conjClassOfPartition_iff.mp hmem)
    have hfix : fixedPointCount σ = n - σ.support.card := by
      simpa [Fintype.card_fin] using fixedPointCount_eq_sub_support σ
    rw [Perm.count_one_parts_partition, Fintype.card_fin, ← hfix, twoOnePartition_parts] at hc1
    simpa [Multiset.count_replicate] using And.intro hinv hc1
  · obtain ⟨_, hp⟩ := parts_partition_of_mul_self_eq_one hinv
    rw [mem_carrier_conjClassOfPartition_iff, hp, Fintype.card_fin, hfix, twoOnePartition_parts,
      (by omega : (n - (n - 2 * k)) / 2 = k)]

/-- A permutation $\sigma \in S_n$ is an involution iff `σ.partition` has type $[2^*, 1^*]$. -/
theorem mul_self_eq_one_iff_isTwoOnePartition_partition {n : ℕ} {σ : Perm (Fin n)} :
    σ * σ = 1 ↔ isTwoOnePartition σ.partition :=
  mul_self_eq_one_iff_isTwoOnePartition (μ := ⟨σ.partition.parts, σ.partition.parts_pos,
    by simpa [Fintype.card_fin] using σ.partition.parts_sum⟩)
    (mem_carrier_conjClassOfPartition_iff.mpr rfl)

/-- Structure constant $C_{\mu \nu}^{\;\;\;\lambda}$ as the number of pairs
$(\sigma_1, \sigma_2) \in \mathcal{C}_\mu \times \mathcal{C}_\nu$ with $\sigma_1 \sigma_2 = \sigma$
for a fixed $\sigma \in \mathcal{C}_\lambda$. -/
theorem classStructureConstant_eq_card_mul_eq {n : ℕ} (μ ν : n.Partition) {lam : n.Partition}
    {σ : Perm (Fin n)} (hσ : σ ∈ (conjClassOfPartition lam).carrier) :
    classStructureConstant μ ν lam = Nat.card {q : Perm (Fin n) × Perm (Fin n) //
      q.1 ∈ (conjClassOfPartition μ).carrier ∧ q.2 ∈ (conjClassOfPartition ν).carrier ∧
        q.1 * q.2 = σ} := by
  classical
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hσ
  rw [classStructureConstant_def, ← hσ, TauCeti.structureConstant_mk_eq_card_filter,
    ← Fintype.card_eq_nat_card]
  exact (Fintype.card_of_subtype _ (fun _ ↦ by simp [ConjClasses.mem_carrier_iff_mk_eq])).symm

/-- Structure constant $C_{\mu \nu}^{\;\;\;\lambda}$ as the number of pairs
$(\sigma_1, \sigma_2) \in \mathcal{C}_\mu \times \mathcal{C}_\nu$ with
$\sigma_1.\mathrm{trans}\,\sigma_2 = \sigma$ for a fixed $\sigma \in \mathcal{C}_\lambda$. -/
theorem classStructureConstant_eq_card_trans_eq {n : ℕ} (μ ν : n.Partition) {lam : n.Partition}
    {σ : Perm (Fin n)} (hσ : σ ∈ (conjClassOfPartition lam).carrier) :
    classStructureConstant μ ν lam = Nat.card {q : Perm (Fin n) × Perm (Fin n) //
      q.1 ∈ (conjClassOfPartition μ).carrier ∧ q.2 ∈ (conjClassOfPartition ν).carrier ∧
        q.1.trans q.2 = σ} := by
  rw [classStructureConstant_comm, classStructureConstant_eq_card_mul_eq ν μ hσ]
  exact Nat.card_congr ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, p.2.2.2⟩,
    fun p ↦ ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, p.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Dihedral involution relation $\sigma_1^2 = 1 \wedge \sigma_1 \sigma \sigma_1 = \sigma^{-1}$. -/
def IsDihedralFactor {α : Type*} (σ σ₁ : Perm α) : Prop :=
  σ₁ * σ₁ = 1 ∧ σ₁ * σ * σ₁ = σ⁻¹

@[simp, grind =] theorem isDihedralFactor_iff {α : Type*} {σ σ₁ : Perm α} :
    IsDihedralFactor σ σ₁ ↔ σ₁ * σ₁ = 1 ∧ σ₁ * σ * σ₁ = σ⁻¹ := Iff.rfl

/-- Factorizing $\sigma = \sigma_1 \sigma_2$ into involutions is equivalent to
`IsDihedralFactor σ σ₁` with $\sigma_2 = \sigma_1 \sigma$. -/
theorem mul_eq_and_involutive_iff_isDihedralFactor {α : Type*} {σ σ₁ σ₂ : Perm α} :
    (σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧ σ₁ * σ₂ = σ) ↔ IsDihedralFactor σ σ₁ ∧ σ₂ = σ₁ * σ := by
  refine ⟨fun ⟨h1, h2, hm⟩ ↦ ⟨⟨h1, ?_⟩, by rw [← hm, ← mul_assoc, h1, one_mul]⟩,
    fun ⟨⟨h1, hc⟩, h2eq⟩ ↦ by
      subst h2eq
      exact ⟨h1, by rw [← mul_assoc, hc, inv_mul_cancel], by rw [← mul_assoc, h1, one_mul]⟩⟩
  have hσ₂ : σ₂ = σ₁ * σ := by rw [← hm, ← mul_assoc, h1, one_mul]
  rw [← hσ₂, ← inv_eq_iff_mul_eq_one.mpr h2, ← inv_eq_iff_mul_eq_one.mpr h1, ← mul_inv_rev, hm]

/-- Factorizing $\sigma = \sigma_1.\mathrm{trans}\,\sigma_2$ into involutions is equivalent to
`IsDihedralFactor σ σ₁` with $\sigma_2 = \sigma \sigma_1$. -/
theorem trans_eq_and_involutive_iff_isDihedralFactor {α : Type*} {σ σ₁ σ₂ : Perm α} :
    (σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧ σ₁.trans σ₂ = σ) ↔ IsDihedralFactor σ σ₁ ∧ σ₂ = σ * σ₁ := by
  change (σ₁ * σ₁ = 1 ∧ σ₂ * σ₂ = 1 ∧ σ₂ * σ₁ = σ) ↔ _
  refine ⟨fun ⟨h1, h2, hm⟩ ↦ ⟨⟨h1, ?_⟩, by rw [← hm, mul_assoc, h1, mul_one]⟩,
    fun ⟨⟨h1, hc⟩, h2eq⟩ ↦ ?_⟩
  · calc σ₁ * σ * σ₁ = σ₁ * σ₂ * (σ₁ * σ₁) := by rw [← hm]; simp [mul_assoc]
      _ = σ⁻¹ := by rw [h1, mul_one, ← inv_eq_iff_mul_eq_one.mpr h1,
        ← inv_eq_iff_mul_eq_one.mpr h2, ← mul_inv_rev, hm]
  · subst h2eq
    have hinv : σ * σ₁ = σ₁ * σ⁻¹ := by
      calc σ * σ₁ = σ₁ * (σ₁ * σ * σ₁) := by rw [← mul_assoc, ← mul_assoc, h1, one_mul]
        _ = σ₁ * σ⁻¹ := by rw [hc]
    refine ⟨h1, ?_, by rw [mul_assoc, h1, mul_one]⟩
    calc (σ * σ₁) * (σ * σ₁) = σ * σ₁ * (σ₁ * σ⁻¹) := by rw [← hinv]
      _ = σ * (σ₁ * σ₁) * σ⁻¹ := by simp [mul_assoc]
      _ = 1 := by rw [h1, mul_one, mul_inv_cancel]

/-- Left multiplication by $\sigma$ preserves `IsDihedralFactor σ`. -/
theorem IsDihedralFactor.mul_left {α : Type*} {σ σ₁ : Perm α} (h : IsDihedralFactor σ σ₁) :
    IsDihedralFactor σ (σ * σ₁) := by
  have hinv : σ₁ * σ = σ⁻¹ * σ₁ := by
    calc σ₁ * σ = (σ₁ * σ * σ₁) * σ₁ := by rw [mul_assoc, h.1, mul_one]
      _ = σ⁻¹ * σ₁ := by rw [h.2]
  refine ⟨(trans_eq_and_involutive_iff_isDihedralFactor.mpr ⟨h, rfl⟩).2.1, ?_⟩
  calc (σ * σ₁) * σ * (σ * σ₁) = (σ * (σ₁ * σ)) * (σ * σ₁) := by simp only [mul_assoc]
    _ = (σ * σ⁻¹) * (σ₁ * σ * σ₁) := by nth_rw 1 [hinv]; simp only [mul_assoc]
    _ = σ⁻¹ := by rw [mul_inv_cancel, one_mul, h.2]

/-- Dihedral commutation $\sigma_1(\sigma^k(x)) = \sigma^{-k}(\sigma_1(x))$ for all
$k \in \mathbb{Z}$. -/
theorem IsDihedralFactor.apply_zpow_apply {α : Type*} {σ σ₁ : Perm α}
    (h : IsDihedralFactor σ σ₁) (k : ℤ) (x : α) : σ₁ ((σ ^ k) x) = (σ ^ (-k)) (σ₁ x) := by
  have hk : σ₁ * σ ^ k * σ₁⁻¹ = σ ^ (-k) := by
    simpa [conj_zpow, inv_zpow', zpow_neg] using
      congrArg (· ^ k) (by rw [inv_eq_iff_mul_eq_one.mpr h.1, h.2] : σ₁ * σ * σ₁⁻¹ = σ⁻¹)
  rw [← hk]; simp [Perm.mul_apply]

/-- Structure constants between $[2^*, 1^*]$ classes count dihedral factors $\sigma_1$ of a fixed
representative $\sigma \in \mathcal{C}_\lambda$ with prescribed fixed-point counts. -/
theorem classStructureConstant_twoOne_eq_card_isDihedralFactor {n k₁ k₂ : ℕ} {hk₁ : 2 * k₁ ≤ n}
    {hk₂ : 2 * k₂ ≤ n} {lam : n.Partition} {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition lam).carrier) :
    classStructureConstant (twoOnePartition n k₁ hk₁) (twoOnePartition n k₂ hk₂) lam =
      Nat.card {σ₁ : Perm (Fin n) // IsDihedralFactor σ σ₁ ∧
        fixedPointCount σ₁ = n - 2 * k₁ ∧ fixedPointCount (σ₁ * σ) = n - 2 * k₂} := by
  rw [classStructureConstant_eq_card_mul_eq _ _ hσ]
  exact Nat.card_congr
    { toFun := fun ⟨⟨σ₁, σ₂⟩, h1, h2, hm⟩ ↦
        let ⟨h1i, h1f⟩ := mem_carrier_twoOnePartition_iff.mp h1
        let ⟨h2i, h2f⟩ := mem_carrier_twoOnePartition_iff.mp h2
        let ⟨hhd, h2eq⟩ := mul_eq_and_involutive_iff_isDihedralFactor.mp ⟨h1i, h2i, hm⟩
        ⟨σ₁, hhd, h1f, h2eq ▸ h2f⟩
      invFun := fun ⟨σ₁, hhd, h1f, h2f⟩ ↦
        let ⟨h1i, h2i, hm⟩ := mul_eq_and_involutive_iff_isDihedralFactor.mpr ⟨hhd, rfl⟩
        ⟨(σ₁, σ₁ * σ), mem_carrier_twoOnePartition_iff.mpr ⟨h1i, h1f⟩,
          mem_carrier_twoOnePartition_iff.mpr ⟨h2i, h2f⟩, hm⟩
      left_inv := fun ⟨⟨σ₁, σ₂⟩, h1, h2, hm⟩ ↦ Subtype.ext (Prod.ext rfl
        (mul_eq_and_involutive_iff_isDihedralFactor.mp
          ⟨(mem_carrier_twoOnePartition_iff.mp h1).1,
            (mem_carrier_twoOnePartition_iff.mp h2).1, hm⟩).2.symm)
      right_inv := fun _ ↦ rfl }

/-! ### 2. Two-Spiral and Segment Factorizations -/

/-- Two-spiral involutive factor on `Fin n` sending $x \le m \mapsto m - x$ and
$x > m \mapsto n + m - x$. -/
def cycleSpiralFactor1 {n : ℕ} (m : Fin n) : Perm (Fin n) :=
  let fn (x : Fin n) : Fin n := ⟨if x.val ≤ m.val then m.val - x.val else n + m.val - x.val,
    by have := x.isLt; have := m.isLt; split_ifs <;> omega⟩
  have hinv : ∀ x, fn (fn x) = x := fun x ↦ by
    ext; dsimp [fn]; have := x.isLt; have := m.isLt; split_ifs <;> omega
  { toFun := fn, invFun := fn, left_inv := hinv, right_inv := hinv }

@[simp, grind =] theorem val_cycleSpiralFactor1_apply {n : ℕ} (m x : Fin n) :
    (cycleSpiralFactor1 m x).val = if x.val ≤ m.val then m.val - x.val else n + m.val - x.val := rfl

@[simp] theorem cycleSpiralFactor1_zero {n : ℕ} (m : Fin n) :
    cycleSpiralFactor1 m ⟨0, m.pos⟩ = m := by ext; simp

@[simp] theorem cycleSpiralFactor1_mul_self {n : ℕ} (m : Fin n) :
    cycleSpiralFactor1 m * cycleSpiralFactor1 m = 1 := Perm.ext (cycleSpiralFactor1 m).left_inv

/-- Companion two-spiral involutive factor on `Fin n`. -/
def cycleSpiralFactor2 {n : ℕ} (m : Fin n) : Perm (Fin n) := cycleSpiralFactor1 (finRotate n m)

@[simp] theorem cycleSpiralFactor2_mul_self {n : ℕ} (m : Fin n) :
    cycleSpiralFactor2 m * cycleSpiralFactor2 m = 1 := cycleSpiralFactor1_mul_self (finRotate n m)

/-- Composition `(cycleSpiralFactor1 m).trans (cycleSpiralFactor2 m)` equals `finRotate n`. -/
theorem cycleSpiralFactor1_trans_cycleSpiralFactor2 {n : ℕ} (m : Fin n) :
    (cycleSpiralFactor1 m).trans (cycleSpiralFactor2 m) = finRotate n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := m.pos; omega⟩
  ext x; have := x.isLt; have := m.isLt
  change (cycleSpiralFactor1 (finRotate (k + 1) m) (cycleSpiralFactor1 m x)).val =
    (finRotate (k + 1) x).val
  rw [val_cycleSpiralFactor1_apply, val_cycleSpiralFactor1_apply, coe_finRotate, coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]; split_ifs <;> omega

/-- `cycleSpiralFactor1 m` is a dihedral factor of `finRotate n`. -/
theorem isDihedralFactor_finRotate_cycleSpiralFactor1 {n : ℕ} (m : Fin n) :
    IsDihedralFactor (finRotate n) (cycleSpiralFactor1 m) :=
  (trans_eq_and_involutive_iff_isDihedralFactor.mp
    ⟨cycleSpiralFactor1_mul_self m, cycleSpiralFactor2_mul_self m,
      cycleSpiralFactor1_trans_cycleSpiralFactor2 m⟩).1

/-- Number of fixed points of `cycleSpiralFactor1 m` on `Fin n` ($1$ if $n$ is odd; $2$ if $n$ and
$m$ are even; $0$ if $n$ is even and $m$ is odd). -/
theorem fixedPointCount_cycleSpiralFactor1 {n : ℕ} (m : Fin n) :
    fixedPointCount (cycleSpiralFactor1 m) =
      if Odd n then 1 else if Even m.val then 2 else 0 := by
  rw [fixedPointCount_eq_card_filter]; have hm := m.isLt; split_ifs with hodd hevm
  · rcases hodd with ⟨r, rfl⟩; rcases Nat.even_or_odd m.val with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Finset.card_eq_one.mpr ⟨⟨k, by omega⟩, ?_⟩; ext x; have := x.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        val_cycleSpiralFactor1_apply]; split_ifs <;> omega
    · refine Finset.card_eq_one.mpr ⟨⟨r + k + 1, by omega⟩, ?_⟩; ext x; have := x.isLt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        val_cycleSpiralFactor1_apply]; split_ifs <;> omega
  · rcases Nat.not_odd_iff_even.mp hodd with ⟨r, rfl⟩; rcases hevm with ⟨k, hk⟩
    have hne : (⟨k, by omega⟩ : Fin (r + r)) ≠ ⟨r + k, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [← Finset.card_pair hne]; congr 1; ext x; have := x.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, val_cycleSpiralFactor1_apply]; split_ifs <;> omega
  · rcases Nat.not_odd_iff_even.mp hodd with ⟨r, rfl⟩
    rcases Nat.not_even_iff_odd.mp hevm with ⟨k, hk⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _ hx
    have hval := congrArg Fin.val hx; have := x.isLt
    simp only [val_cycleSpiralFactor1_apply] at hval; split_ifs at hval <;> omega

/-- First involutive factor $\sigma_1 \in S_p$ of $[1 \to \dots \to p]$, swapping
$k \leftrightarrow p - 1 - k$. -/
def segmentFactor1 (p : ℕ) (hp : 1 < p) : Perm (Fin p) := cycleSpiralFactor1 ⟨p - 1, by omega⟩

@[simp, grind =] theorem val_segmentFactor1_apply (p : ℕ) (hp : 1 < p) (i : Fin p) :
    (segmentFactor1 p hp i).val = p - 1 - i.val := by
  rw [segmentFactor1, val_cycleSpiralFactor1_apply]; dsimp; have := i.isLt; split_ifs <;> omega

@[simp] theorem segmentFactor1_mul_self (p : ℕ) (hp : 1 < p) :
    segmentFactor1 p hp * segmentFactor1 p hp = 1 := cycleSpiralFactor1_mul_self ⟨p - 1, by omega⟩

/-- Second involutive factor $\sigma_2$ of $[1 \to \dots \to p]$ on
$\{x \in \mathrm{Fin}\,p \mid x \ne 0\}$, swapping $k \leftrightarrow p - k$. -/
def segmentFactor2 (p : ℕ) (hp : 1 < p) : Perm {x : Fin p // x.val ≠ 0} :=
  let fn (x : {x : Fin p // x.val ≠ 0}) : {x : Fin p // x.val ≠ 0} :=
    ⟨⟨p - x.1.val, Nat.sub_lt (Nat.zero_lt_of_lt hp) (Nat.pos_of_ne_zero x.2)⟩,
      Nat.sub_ne_zero_of_lt x.1.isLt⟩
  have hinv : ∀ x, fn (fn x) = x := fun x ↦ by ext; dsimp [fn]; have := x.1.isLt; have := x.2; omega
  { toFun := fn, invFun := fn, left_inv := hinv, right_inv := hinv }

@[simp, grind =] theorem val_segmentFactor2_apply (p : ℕ) (hp : 1 < p)
    (x : {x : Fin p // x.val ≠ 0}) : (segmentFactor2 p hp x).1.val = p - x.1.val := rfl

@[simp] theorem segmentFactor2_mul_self (p : ℕ) (hp : 1 < p) :
    segmentFactor2 p hp * segmentFactor2 p hp = 1 := Perm.ext (segmentFactor2 p hp).left_inv

/-- Extension of `segmentFactor2 p hp` to `Perm (Fin p)` fixing $0$. -/
def segmentFactor2Ext (p : ℕ) (hp : 1 < p) : Perm (Fin p) := cycleSpiralFactor1 ⟨0, by omega⟩

@[simp, grind =] theorem val_segmentFactor2Ext_apply (p : ℕ) (hp : 1 < p) (i : Fin p) :
    (segmentFactor2Ext p hp i).val = if i.val = 0 then 0 else p - i.val := by
  rw [segmentFactor2Ext, val_cycleSpiralFactor1_apply]; dsimp; split_ifs <;> omega

@[simp] theorem segmentFactor2Ext_mul_self (p : ℕ) (hp : 1 < p) :
    segmentFactor2Ext p hp * segmentFactor2Ext p hp = 1 := cycleSpiralFactor1_mul_self ⟨0, by omega⟩

/-- Extended segment factors compose to `finRotate p` on `Fin p`. -/
theorem segmentFactor1_trans_segmentFactor2Ext (p : ℕ) (hp : 1 < p) :
    (segmentFactor1 p hp).trans (segmentFactor2Ext p hp) = finRotate p := by
  have h0 : finRotate p ⟨p - 1, by omega⟩ = ⟨0, by omega⟩ := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩; ext; rw [coe_finRotate]; simp [Fin.last]
  simpa [segmentFactor1, segmentFactor2Ext, cycleSpiralFactor2, h0] using
    cycleSpiralFactor1_trans_cycleSpiralFactor2 (⟨p - 1, by omega⟩ : Fin p)

/-- Existence and uniqueness of the involutive segment factorization of $[1 \to 2 \to \dots \to p]$
for $p > 1$. -/
theorem existsUnique_segment_factorization (p : ℕ) (hp : 1 < p) :
    ∃! pair : Perm (Fin p) × Perm {x : Fin p // x.val ≠ 0},
      pair.1 * pair.1 = 1 ∧ pair.2 * pair.2 = 1 ∧ pair.1 ⟨0, by omega⟩ = ⟨p - 1, by omega⟩ ∧
        ∀ i : Fin p, i.val + 1 < p →
          ∃ hne : (pair.1 i).val ≠ 0, (pair.2 ⟨pair.1 i, hne⟩).1.val = i.val + 1 := by
  refine ⟨(segmentFactor1 p hp, segmentFactor2 p hp),
    ⟨segmentFactor1_mul_self p hp, segmentFactor2_mul_self p hp, by ext; simp,
      fun i hi ↦ ⟨by simp; omega, by simp; omega⟩⟩, fun ⟨σ₁, σ₂⟩ ⟨h1, h2, h0, hstep⟩ ↦ ?_⟩
  dsimp only at h1 h2 h0 hstep
  have h1a : ∀ x, σ₁ (σ₁ x) = x := Perm.ext_iff.mp h1
  have h2a : ∀ x, σ₂ (σ₂ x) = x := Perm.ext_iff.mp h2
  have hσ₁_val : ∀ (k : ℕ) (hk : k < p), (σ₁ ⟨k, hk⟩).val = p - 1 - k := by
    intro k; induction k with
    | zero => exact fun _ ↦ congrArg Fin.val h0
    | succ k ih =>
      intro hk; obtain ⟨hne_k, h2k⟩ := hstep ⟨k, by omega⟩ hk
      have hy : σ₂ ⟨σ₁ ⟨k, by omega⟩, hne_k⟩ = ⟨⟨k + 1, hk⟩, Nat.succ_ne_zero k⟩ :=
        Subtype.ext (Fin.ext h2k)
      have h2_inv : (σ₂ ⟨⟨k + 1, hk⟩, Nat.succ_ne_zero k⟩).1.val = p - 1 - k := by
        rw [← hy, h2a]; exact ih (by omega)
      let x := σ₁ ⟨k + 1, hk⟩; have hx_inv : σ₁ x = ⟨k + 1, hk⟩ := h1a _
      have hx_lt : x.val + 1 < p := by
        by_contra hge; have hxeq : x = ⟨p - 1, by omega⟩ := by ext; dsimp; have := x.isLt; omega
        exact absurd (congrArg Fin.val (hx_inv.symm.trans (by rw [hxeq, ← h0, h1a])))
          (by dsimp; omega)
      obtain ⟨hne_x, h2x⟩ := hstep x hx_lt
      rw [show (⟨σ₁ x, hne_x⟩ : {z : Fin p // z.val ≠ 0}) = ⟨⟨k + 1, hk⟩, Nat.succ_ne_zero k⟩ from
        Subtype.ext hx_inv, h2_inv] at h2x; omega
  have rfl_eq : σ₁ = segmentFactor1 p hp := Perm.ext fun i ↦ Fin.ext
    ((hσ₁_val i.val i.isLt).trans (val_segmentFactor1_apply p hp i).symm)
  subst rfl_eq; refine Prod.ext rfl (Perm.ext fun z ↦ ?_)
  have := Nat.pos_of_ne_zero z.2; have := z.1.isLt
  obtain ⟨hne_i, hi_eq⟩ := hstep ⟨p - 1 - z.1.val, by omega⟩ (by dsimp; omega)
  rw [show (⟨segmentFactor1 p hp ⟨p - 1 - z.1.val, by omega⟩, hne_i⟩ : {x : Fin p // x.val ≠ 0}) =
    z by ext; rw [val_segmentFactor1_apply]; dsimp; omega] at hi_eq
  dsimp at hi_eq; apply Subtype.ext; apply Fin.ext
  rw [hi_eq, val_segmentFactor2_apply]; omega

/-- Explicit check of the Figure 6 (left) segment factorization at $p = 6$. -/
theorem segmentFactor_six :
    (List.ofFn (segmentFactor1 6 (by decide))).map Fin.val = [5, 4, 3, 2, 1, 0] ∧
      (List.ofFn (segmentFactor2Ext 6 (by decide))).map Fin.val = [0, 5, 4, 3, 2, 1] := by decide

/-- Explicit check of the Figure 6 (right) segment factorization at $p = 7$. -/
theorem segmentFactor_seven :
    (List.ofFn (segmentFactor1 7 (by decide))).map Fin.val = [6, 5, 4, 3, 2, 1, 0] ∧
      (List.ofFn (segmentFactor2Ext 7 (by decide))).map Fin.val = [0, 6, 5, 4, 3, 2, 1] := by decide

private lemma parts_cycleSpiralFactor1 {p k : ℕ} {hk : 2 * k ≤ p} (m : Fin p)
    (hf : fixedPointCount (cycleSpiralFactor1 m) = p - 2 * k) :
    (cycleSpiralFactor1 m).partition.parts = (twoOnePartition p k hk).parts :=
  mem_carrier_conjClassOfPartition_iff.mp
    (mem_carrier_twoOnePartition_iff.mpr ⟨cycleSpiralFactor1_mul_self m, hf⟩)

/-- For even $p > 1$, `segmentFactor1 p hp` has cycle structure $[2^{p/2}]$. -/
theorem parts_partition_segmentFactor1_of_even {p : ℕ} (hp : 1 < p) (hev : Even p) :
    (segmentFactor1 p hp).partition.parts = (twoOnePartition p (p / 2) (by omega)).parts := by
  have hne : ¬ Even (p - 1) := by
    rcases hev with ⟨k, rfl⟩; rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩
  refine parts_cycleSpiralFactor1 _ ?_
  rw [fixedPointCount_cycleSpiralFactor1, ite_eq_right (Nat.not_odd_iff_even.mpr hev),
    ite_eq_right hne]; rcases hev with ⟨k, rfl⟩; omega

/-- For odd $p > 1$, `segmentFactor1 p hp` has cycle structure $[2^{(p-1)/2}, 1]$. -/
theorem parts_partition_segmentFactor1_of_odd {p : ℕ} (hp : 1 < p) (hodd : Odd p) :
    (segmentFactor1 p hp).partition.parts =
      (twoOnePartition p ((p - 1) / 2) (by omega)).parts := by
  refine parts_cycleSpiralFactor1 _ ?_
  rw [fixedPointCount_cycleSpiralFactor1, ite_eq_left hodd]; rcases hodd with ⟨k, rfl⟩; omega

private lemma card_tail_and_fixed_segmentFactor2 (p : ℕ) (hp : 1 < p) :
    Fintype.card {x : Fin p // x.val ≠ 0} = p - 1 ∧
      fixedPointCount (segmentFactor2 p hp) = if Even p then 1 else 0 := by
  refine ⟨(Fintype.card_congr ({
    toFun := fun i ↦ ⟨⟨i.val + 1, by have := i.isLt; omega⟩, Nat.succ_ne_zero _⟩
    invFun := fun x ↦ ⟨x.1.val - 1, by have := x.1.isLt; have := x.2; omega⟩
    left_inv := fun _ ↦ by ext; rfl
    right_inv := fun x ↦ by ext; dsimp; have := x.2; omega } :
    Fin (p - 1) ≃ {x : Fin p // x.val ≠ 0})).symm.trans (Fintype.card_fin _), ?_⟩
  rw [fixedPointCount_eq_card_filter]; split_ifs with hev
  · rcases hev with ⟨k, rfl⟩; refine Finset.card_eq_one.mpr ⟨⟨⟨k, by omega⟩, by dsimp; omega⟩, ?_⟩
    ext x; have := x.1.isLt; have := x.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff,
      Fin.ext_iff, val_segmentFactor2_apply]; dsimp; omega
  · rcases Nat.not_even_iff_odd.mp hev with ⟨k, rfl⟩
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro x _ hx
    have hval := congrArg (fun y : {z : Fin (2 * k + 1) // z.val ≠ 0} ↦ y.1.val) hx
    simp only [val_segmentFactor2_apply] at hval; have := x.1.isLt; omega

/-- For even $p > 1$, `segmentFactor2 p hp` on $\{2, \dots, p\}$ has cycle structure
$[2^{p/2 - 1}, 1]$. -/
theorem parts_partition_segmentFactor2_of_even {p : ℕ} (hp : 1 < p) (hev : Even p) :
    (segmentFactor2 p hp).partition.parts =
      (twoOnePartition (p - 1) (p / 2 - 1) (by rcases hev with ⟨k, rfl⟩; omega)).parts := by
  obtain ⟨_, hparts⟩ := parts_partition_of_mul_self_eq_one (segmentFactor2_mul_self p hp)
  obtain ⟨hc, hf⟩ := card_tail_and_fixed_segmentFactor2 p hp
  rw [hparts, hc, hf, ite_eq_left hev, twoOnePartition_parts]
  rcases hev with ⟨k, rfl⟩; congr 2 <;> omega

/-- For odd $p > 1$, `segmentFactor2 p hp` on $\{2, \dots, p\}$ has cycle structure
$[2^{(p-1)/2}]$. -/
theorem parts_partition_segmentFactor2_of_odd {p : ℕ} (hp : 1 < p) (hodd : Odd p) :
    (segmentFactor2 p hp).partition.parts = Multiset.replicate ((p - 1) / 2) 2 := by
  obtain ⟨_, hparts⟩ := parts_partition_of_mul_self_eq_one (segmentFactor2_mul_self p hp)
  obtain ⟨hc, hf⟩ := card_tail_and_fixed_segmentFactor2 p hp
  rw [hparts, hc, hf, ite_eq_right (Nat.not_even_iff_odd.mpr hodd), Nat.sub_zero,
    Multiset.replicate_zero, add_zero]

/-- For even $p > 1$, `segmentFactor2Ext p hp` on $S_p$ has cycle structure
$[2^{p/2 - 1}, 1^2]$. -/
theorem parts_partition_segmentFactor2Ext_of_even {p : ℕ} (hp : 1 < p) (hev : Even p) :
    (segmentFactor2Ext p hp).partition.parts =
      (twoOnePartition p (p / 2 - 1) (by rcases hev with ⟨k, rfl⟩; omega)).parts := by
  refine parts_cycleSpiralFactor1 _ ?_
  rw [fixedPointCount_cycleSpiralFactor1, ite_eq_right (Nat.not_odd_iff_even.mpr hev),
    ite_eq_left Even.zero]; rcases hev with ⟨k, rfl⟩; omega

/-- For odd $p > 1$, `segmentFactor2Ext p hp` on $S_p$ has cycle structure $[2^{(p-1)/2}, 1]$. -/
theorem parts_partition_segmentFactor2Ext_of_odd {p : ℕ} (hp : 1 < p) (hodd : Odd p) :
    (segmentFactor2Ext p hp).partition.parts =
      (twoOnePartition p ((p - 1) / 2) (by omega)).parts := by
  refine parts_cycleSpiralFactor1 _ ?_
  rw [fixedPointCount_cycleSpiralFactor1, ite_eq_left hodd]; rcases hodd with ⟨k, rfl⟩; omega

/-- Counterexample at $p = 3$ showing `segmentFactor2` on $\{2, 3\}$ has cycle type $[2]$, not
$[2, 1]$. -/
theorem counterexample_enumFacto21_odd_on_tail :
    (segmentFactor2 3 (by decide)).partition.parts ≠ ({2, 1} : Multiset ℕ) := by
  rw [parts_partition_segmentFactor2_of_odd (by decide) (by decide)]; decide

/-- Counterexample at $p = 4$ showing `segmentFactor2Ext` on $S_4$ has cycle type $[2, 1^2]$, not
$[2, 1]$. -/
theorem counterexample_enumFacto21_even_extended :
    (segmentFactor2Ext 4 (by decide)).partition.parts ≠ ({2, 1} : Multiset ℕ) := by
  rw [parts_partition_segmentFactor2Ext_of_even (by decide) (by decide), twoOnePartition_parts]
  decide

/-! ### 3. Full Cycle Factorizations into $[2^*, 1^*]$ Involutions -/

/-- `finRotate n` lies in the single-cycle conjugacy class $\mathcal{C}_{[n]}$ for $n > 0$. -/
theorem finRotate_mem_indiscrete {n : ℕ} (hn : 0 < n) :
    finRotate n ∈ (conjClassOfPartition (Nat.Partition.indiscrete n)).carrier := by
  rw [mem_carrier_conjClassOfPartition_iff, TauCeti.parts_partition_finRotate hn.ne',
    Nat.Partition.indiscrete_parts hn.ne']

/-- Iterating `finRotate n` $k < n$ times on $0 \in \mathrm{Fin}\,n$ yields
$\langle k, hk\rangle$. -/
theorem finRotate_pow_zero {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (hk : k < n), (finRotate n ^ k) ⟨0, hn⟩ = ⟨k, hk⟩
  | 0, _ => rfl
  | k + 1, hk => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', Perm.mul_apply, finRotate_pow_zero hn k (by omega)]
    ext; rw [coe_finRotate]; simp only [Fin.ext_iff, Fin.val_last]; split_ifs <;> omega

/-- Transitivity of powers of `finRotate n` on `Fin n`. -/
theorem forall_exists_pow_finRotate {n : ℕ} (a x : Fin n) :
    ∃ k : ℕ, (finRotate n ^ k) a = x := by
  have hn := a.pos; have hn1 : finRotate n ^ n = 1 := by
    simpa [TauCeti.orderOf_finRotate hn.ne'] using pow_orderOf_eq_one (finRotate n)
  refine ⟨x.val + (n - a.val), ?_⟩
  have ha : (finRotate n ^ a.val) ⟨0, hn⟩ = a := finRotate_pow_zero hn a.val a.isLt
  have hx : (finRotate n ^ x.val) ⟨0, hn⟩ = x := finRotate_pow_zero hn x.val x.isLt
  calc (finRotate n ^ (x.val + (n - a.val))) a
      = (finRotate n ^ (x.val + (n - a.val))) ((finRotate n ^ a.val) ⟨0, hn⟩) := by rw [ha]
    _ = (finRotate n ^ (x.val + n)) ⟨0, hn⟩ := by
        rw [← Perm.mul_apply, ← pow_add,
          (by have := a.isLt; omega : x.val + (n - a.val) + a.val = x.val + n)]
    _ = x := by rw [pow_add, hn1, mul_one, hx]

/-- For any $n$-cycle $\sigma \in \mathcal{C}_{[n]}$ and $a, b \in \mathrm{Fin}\,n$, there is a
unique pair of involutions $(\sigma_1, \sigma_2)$ with $\sigma_1.\mathrm{trans}\,\sigma_2 = \sigma$
and $\sigma_1(a) = b$. -/
theorem existsUnique_cycle_involution_splitting {n : ℕ} {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition (Nat.Partition.indiscrete n)).carrier) (a b : Fin n) :
    ∃! pair : Perm (Fin n) × Perm (Fin n),
      pair.1 * pair.1 = 1 ∧ pair.2 * pair.2 = 1 ∧ pair.1.trans pair.2 = σ ∧ pair.1 a = b := by
  rw [mem_carrier_conjClassOfPartition_iff, Nat.Partition.indiscrete_parts a.pos.ne'] at hσ
  obtain ⟨γ, rfl⟩ := isConj_iff.mp (Perm.partition_eq_of_isConj.mpr
    (Nat.Partition.ext ((TauCeti.parts_partition_finRotate a.pos.ne').trans hσ.symm)))
  obtain ⟨k, hk⟩ := forall_exists_pow_finRotate ⟨0, a.pos⟩ (γ⁻¹ a)
  let m : Fin n := (finRotate n ^ k) (γ⁻¹ b); let ϕ := Equiv.permCongrHom γ
  let τ₁ := ϕ (cycleSpiralFactor1 m); let τ₂ := ϕ (cycleSpiralFactor2 m)
  have hτa : τ₁ a = b := by
    have hp := (isDihedralFactor_finRotate_cycleSpiralFactor1 m).apply_zpow_apply (k : ℤ) ⟨0, a.pos⟩
    rw [zpow_natCast, cycleSpiralFactor1_zero] at hp
    calc τ₁ a = γ (cycleSpiralFactor1 m ((finRotate n ^ k) ⟨0, a.pos⟩)) := by
          simp only [τ₁, ϕ, Equiv.permCongrHom_coe, Equiv.permCongr_def, Equiv.trans_apply, hk]; rfl
      _ = b := by rw [hp]; simp [m, zpow_neg, zpow_natCast]
  have hspec : τ₁ * τ₁ = 1 ∧ τ₂ * τ₂ = 1 ∧ τ₁.trans τ₂ = γ * finRotate n * γ⁻¹ ∧ τ₁ a = b :=
    ⟨by rw [← map_mul, cycleSpiralFactor1_mul_self, map_one],
     by rw [← map_mul, cycleSpiralFactor2_mul_self, map_one],
     by change ϕ (cycleSpiralFactor2 m) * ϕ (cycleSpiralFactor1 m) = ϕ (finRotate n)
        rw [← map_mul, ← cycleSpiralFactor1_trans_cycleSpiralFactor2 m]; rfl, hτa⟩
  refine ⟨(τ₁, τ₂), hspec, fun ⟨σ₁, σ₂⟩ ⟨h1, h2, htr, hab⟩ ↦ ?_⟩
  dsimp only at h1 h2 htr hab
  obtain ⟨hhd, h2eq⟩ := trans_eq_and_involutive_iff_isDihedralFactor.mp ⟨h1, h2, htr⟩
  obtain ⟨hhd_τ, hτ2eq⟩ := trans_eq_and_involutive_iff_isDihedralFactor.mp
    ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
  have h1eq : σ₁ = τ₁ := Perm.ext fun x ↦ by
    obtain ⟨j, hj⟩ := forall_exists_pow_finRotate (γ⁻¹ a) (γ⁻¹ x)
    have hx : x = ((γ * finRotate n * γ⁻¹) ^ j) a := by
      rw [conj_pow, Perm.mul_apply, Perm.mul_apply, hj]; exact (γ.apply_symm_apply x).symm
    rw [hx, ← zpow_natCast, hhd.apply_zpow_apply, hhd_τ.apply_zpow_apply, hab, hτa]
  exact Prod.ext h1eq (by rw [h2eq, hτ2eq, h1eq])

private def finRotateSplittingEquiv {n : ℕ} (hn : 0 < n) (P : Perm (Fin n) × Perm (Fin n) → Prop)
    (hP : ∀ q, P q → q.1 * q.1 = 1 ∧ q.2 * q.2 = 1) :
    {q : Perm (Fin n) × Perm (Fin n) // P q ∧ q.1.trans q.2 = finRotate n} ≃
      {m : Fin n // P (cycleSpiralFactor1 m, cycleSpiralFactor2 m)} where
  toFun q := ⟨q.1.1 ⟨0, hn⟩, by
    have hu := (existsUnique_cycle_involution_splitting (finRotate_mem_indiscrete hn)
      ⟨0, hn⟩ (q.1.1 ⟨0, hn⟩)).unique (y₁ := (cycleSpiralFactor1 _, cycleSpiralFactor2 _))
      (y₂ := q.1) ⟨cycleSpiralFactor1_mul_self _, cycleSpiralFactor2_mul_self _,
        cycleSpiralFactor1_trans_cycleSpiralFactor2 _, cycleSpiralFactor1_zero _⟩
      ⟨(hP q.1 q.2.1).1, (hP q.1 q.2.1).2, q.2.2, rfl⟩
    exact hu.symm ▸ q.2.1⟩
  invFun m := ⟨(cycleSpiralFactor1 m.1, cycleSpiralFactor2 m.1), m.2,
    cycleSpiralFactor1_trans_cycleSpiralFactor2 m.1⟩
  left_inv q := Subtype.ext ((existsUnique_cycle_involution_splitting (finRotate_mem_indiscrete hn)
    ⟨0, hn⟩ (q.1.1 ⟨0, hn⟩)).unique (y₁ := (cycleSpiralFactor1 _, cycleSpiralFactor2 _))
    (y₂ := q.1) ⟨cycleSpiralFactor1_mul_self _, cycleSpiralFactor2_mul_self _,
      cycleSpiralFactor1_trans_cycleSpiralFactor2 _, cycleSpiralFactor1_zero _⟩
    ⟨(hP q.1 q.2.1).1, (hP q.1 q.2.1).2, q.2.2, rfl⟩)
  right_inv m := Subtype.ext (cycleSpiralFactor1_zero m.1)

/-- Structure constant $C_{[2^{(n-1)/2}, 1], [2^{(n-1)/2}, 1]}^{\;\;\;[n]} = n$ for odd $n$. -/
theorem classStructureConstant_twoOne_indiscrete_odd {n : ℕ} (hodd : Odd n) :
    let μ := twoOnePartition n ((n - 1) / 2) (by omega)
    classStructureConstant μ μ (Nat.Partition.indiscrete n) = n := by
  intro μ; rw [classStructureConstant_eq_card_trans_eq μ μ (finRotate_mem_indiscrete hodd.pos)]
  have hall : ∀ m : Fin n, cycleSpiralFactor1 m ∈ (conjClassOfPartition μ).carrier := fun m ↦
    mem_carrier_twoOnePartition_iff.mpr ⟨cycleSpiralFactor1_mul_self m, by
      rw [fixedPointCount_cycleSpiralFactor1, ite_eq_left hodd]; rcases hodd with ⟨k, rfl⟩; omega⟩
  refine (Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ and_assoc.symm).trans
    (finRotateSplittingEquiv hodd.pos _ fun _ h ↦
      ⟨(mem_carrier_twoOnePartition_iff.mp h.1).1,
       (mem_carrier_twoOnePartition_iff.mp h.2).1⟩))).trans ?_
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun m ↦ ⟨hall m, hall (finRotate n m)⟩)).trans
    (Nat.card_fin n)

/-- Every odd-length $n$-cycle $\sigma \in \mathcal{C}_{[n]}$ has exactly $n$ splittings into pairs
of involutions of cycle structure $[2^{(n-1)/2}, 1]$. -/
theorem card_odd_cycle_splittings {n : ℕ} (hodd : Odd n) {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition (Nat.Partition.indiscrete n)).carrier) :
    let μ := twoOnePartition n ((n - 1) / 2) (by omega)
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ).carrier ∧
      q.2 ∈ (conjClassOfPartition μ).carrier ∧ q.1.trans q.2 = σ} = n ∧
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ).carrier ∧
      q.2 ∈ (conjClassOfPartition μ).carrier ∧ q.1 * q.2 = σ} = n := by
  intro μ; rw [← classStructureConstant_eq_card_trans_eq μ μ hσ,
    ← classStructureConstant_eq_card_mul_eq μ μ hσ]
  exact ⟨classStructureConstant_twoOne_indiscrete_odd hodd,
    classStructureConstant_twoOne_indiscrete_odd hodd⟩

/-- Concrete Figure 7 benchmark: a $7$-cycle has $7$ splittings into $[2^3, 1]$ involutions. -/
theorem card_odd_cycle_splittings_seven :
    Nat.card {q : Perm (Fin 7) × Perm (Fin 7) //
      q.1 ∈ (conjClassOfPartition (twoOnePartition 7 3 (by decide))).carrier ∧
        q.2 ∈ (conjClassOfPartition (twoOnePartition 7 3 (by decide))).carrier ∧
          q.1.trans q.2 = finRotate 7} = 7 :=
  (card_odd_cycle_splittings (by decide) (finRotate_mem_indiscrete (by decide))).1

/-- Every $n$-cycle $\sigma \in \mathcal{C}_{[n]}$ ($n > 0$) has exactly $n$ splittings into pairs
of $[2^*, 1^*]$ involutions. -/
theorem card_cycle_involution_splittings {n : ℕ} (hn : 0 < n) {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition (Nat.Partition.indiscrete n)).carrier) :
    Nat.card {q : Perm (Fin n) × Perm (Fin n) //
      isTwoOnePartition q.1.partition ∧ isTwoOnePartition q.2.partition ∧ q.1.trans q.2 = σ} = n ∧
    Nat.card {q : Perm (Fin n) × Perm (Fin n) //
      isTwoOnePartition q.1.partition ∧ isTwoOnePartition q.2.partition ∧ q.1 * q.2 = σ} = n := by
  classical
  have htr : Nat.card {q : Perm (Fin n) × Perm (Fin n) //
      isTwoOnePartition q.1.partition ∧ isTwoOnePartition q.2.partition ∧ q.1.trans q.2 = σ} = n :=
    (Nat.card_congr ({
      toFun := fun q ↦ q.1.1 ⟨0, hn⟩
      invFun := fun b ↦
        let eu := existsUnique_cycle_involution_splitting hσ ⟨0, hn⟩ b
        ⟨eu.choose, mul_self_eq_one_iff_isTwoOnePartition_partition.mp eu.choose_spec.1.1,
          mul_self_eq_one_iff_isTwoOnePartition_partition.mp eu.choose_spec.1.2.1,
          eu.choose_spec.1.2.2.1⟩
      left_inv := fun ⟨⟨σ₁, σ₂⟩, h1, h2, ht⟩ ↦ Subtype.ext
        ((existsUnique_cycle_involution_splitting hσ ⟨0, hn⟩ (σ₁ ⟨0, hn⟩)).choose_spec.2 (σ₁, σ₂)
          ⟨mul_self_eq_one_iff_isTwoOnePartition_partition.mpr h1,
            mul_self_eq_one_iff_isTwoOnePartition_partition.mpr h2, ht, rfl⟩).symm
      right_inv := fun b ↦
        (existsUnique_cycle_involution_splitting hσ ⟨0, hn⟩ b).choose_spec.1.2.2.2 } :
      _ ≃ Fin n)).trans (Nat.card_fin n)
  exact ⟨htr, (Nat.card_congr ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, p.2.2.2⟩,
    fun p ↦ ⟨(p.1.2, p.1.1), p.2.2.1, p.2.1, p.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans htr⟩

private lemma even_val_finRotate_iff {n : ℕ} (hn : 0 < n) (hev : Even n) (m : Fin n) :
    Even (finRotate n m).val ↔ Odd m.val := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [coe_finRotate]; rcases hev with ⟨r, hr⟩; have := m.isLt
  simp only [Fin.ext_iff, Fin.val_last]; split_ifs
  · exact ⟨fun _ ↦ ⟨r - 1, by omega⟩, fun _ ↦ Even.zero⟩
  · rw [Nat.even_add_one, Nat.not_even_iff_odd]

private lemma classStructureConstant_even_left {n : ℕ} (hn : 0 < n) (hev : Even n) :
    classStructureConstant (twoOnePartition n (n / 2) (by rcases hev with ⟨k, rfl⟩; omega))
      (twoOnePartition n (n / 2 - 1) (by rcases hev with ⟨k, rfl⟩; omega))
      (Nat.Partition.indiscrete n) = n / 2 := by
  let μ₀ := twoOnePartition n (n / 2) (by rcases hev with ⟨k, rfl⟩; omega)
  let μ₂ := twoOnePartition n (n / 2 - 1) (by rcases hev with ⟨k, rfl⟩; omega)
  have hno := Nat.not_odd_iff_even.mpr hev
  rw [classStructureConstant_eq_card_trans_eq μ₀ μ₂ (finRotate_mem_indiscrete hn)]
  refine (Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ and_assoc.symm).trans
    (finRotateSplittingEquiv hn _ fun _ h ↦
      ⟨(mem_carrier_twoOnePartition_iff.mp h.1).1,
       (mem_carrier_twoOnePartition_iff.mp h.2).1⟩))).trans ?_
  have hiff : ∀ m : Fin n, (cycleSpiralFactor1 m ∈ (conjClassOfPartition μ₀).carrier ∧
      cycleSpiralFactor2 m ∈ (conjClassOfPartition μ₂).carrier) ↔ Odd m.val := fun m ↦ by
    rw [mem_carrier_twoOnePartition_iff, mem_carrier_twoOnePartition_iff, cycleSpiralFactor2,
      fixedPointCount_cycleSpiralFactor1, fixedPointCount_cycleSpiralFactor1, ite_eq_right hno,
      ite_eq_right hno]
    simp only [even_val_finRotate_iff hn hev m, cycleSpiralFactor1_mul_self, true_and]
    rcases hev with ⟨k, rfl⟩
    by_cases ho : Odd m.val
    · simp [ho, Nat.not_even_iff_odd.mpr ho]; omega
    · simp [ho, Nat.not_odd_iff_even.mp ho]; omega
  have heq_odd : {m : Fin n // Odd m.val} ≃ Fin (n / 2) :=
    { toFun := fun m ↦ ⟨m.1.val / 2, by rcases hev with ⟨k, hk⟩; have := m.1.isLt; omega⟩
      invFun := fun j ↦ ⟨⟨2 * j.val + 1, by have := j.isLt; omega⟩, ⟨j.val, rfl⟩⟩
      left_inv := fun ⟨m, r, hr⟩ ↦ by ext; change 2 * (m.val / 2) + 1 = m.val; omega
      right_inv := fun j ↦ by ext; change (2 * j.val + 1) / 2 = j.val; omega }
  exact (Nat.card_congr ((Equiv.subtypeEquivRight hiff).trans heq_odd)).trans (Nat.card_fin _)

/-- For even $n > 0$, an $n$-cycle has $n / 2$ splittings into
$[2^{n/2}] \circ [2^{n/2 - 1}, 1^2]$. -/
theorem card_even_cycle_splittings_left {n : ℕ} (hn : 0 < n) (hev : Even n) {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition (Nat.Partition.indiscrete n)).carrier) :
    let μ₀ := twoOnePartition n (n / 2) (by rcases hev with ⟨k, rfl⟩; omega)
    let μ₂ := twoOnePartition n (n / 2 - 1) (by rcases hev with ⟨k, rfl⟩; omega)
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ₀).carrier ∧
      q.2 ∈ (conjClassOfPartition μ₂).carrier ∧ q.1.trans q.2 = σ} = n / 2 ∧
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ₀).carrier ∧
      q.2 ∈ (conjClassOfPartition μ₂).carrier ∧ q.1 * q.2 = σ} = n / 2 := by
  intro μ₀ μ₂; rw [← classStructureConstant_eq_card_trans_eq μ₀ μ₂ hσ,
    ← classStructureConstant_eq_card_mul_eq μ₀ μ₂ hσ]
  exact ⟨classStructureConstant_even_left hn hev, classStructureConstant_even_left hn hev⟩

/-- For even $n > 0$, an $n$-cycle has $n / 2$ splittings into
$[2^{n/2 - 1}, 1^2] \circ [2^{n/2}]$. -/
theorem card_even_cycle_splittings_right {n : ℕ} (hn : 0 < n) (hev : Even n) {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition (Nat.Partition.indiscrete n)).carrier) :
    let μ₀ := twoOnePartition n (n / 2) (by rcases hev with ⟨k, rfl⟩; omega)
    let μ₂ := twoOnePartition n (n / 2 - 1) (by rcases hev with ⟨k, rfl⟩; omega)
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ₂).carrier ∧
      q.2 ∈ (conjClassOfPartition μ₀).carrier ∧ q.1.trans q.2 = σ} = n / 2 ∧
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ₂).carrier ∧
      q.2 ∈ (conjClassOfPartition μ₀).carrier ∧ q.1 * q.2 = σ} = n / 2 := by
  intro μ₀ μ₂; rw [← classStructureConstant_eq_card_trans_eq μ₂ μ₀ hσ,
    ← classStructureConstant_eq_card_mul_eq μ₂ μ₀ hσ, classStructureConstant_comm]
  exact ⟨classStructureConstant_even_left hn hev, classStructureConstant_even_left hn hev⟩

/-- For even $n > 0$, an $n$-cycle has $0$ splittings into two permutations of identical cycle
structure $\mu \vdash n$. -/
theorem card_even_cycle_splittings_same_class_eq_zero {n : ℕ} (hn : 0 < n) (hev : Even n)
    (μ : n.Partition) {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition (Nat.Partition.indiscrete n)).carrier) :
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ).carrier ∧
      q.2 ∈ (conjClassOfPartition μ).carrier ∧ q.1.trans q.2 = σ} = 0 ∧
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ).carrier ∧
      q.2 ∈ (conjClassOfPartition μ).carrier ∧ q.1 * q.2 = σ} = 0 := by
  have hz : classStructureConstant μ μ (Nat.Partition.indiscrete n) = 0 := by
    rw [classStructureConstant_eq_card_trans_eq μ μ hσ, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨⟨σ₁, σ₂⟩, h1, h2, htr⟩ ↦ ?_⟩
    have hs1 : Perm.sign σ = 1 := by
      change σ₂ * σ₁ = σ at htr; rw [← htr, map_mul]
      by_cases hμ : isEvenPartition μ
      · rw [(sign_eq_one_iff_isEvenPartition h2).mpr hμ,
          (sign_eq_one_iff_isEvenPartition h1).mpr hμ, mul_one]
      · rw [(sign_eq_neg_one_iff_not_isEvenPartition h2).mpr hμ,
          (sign_eq_neg_one_iff_not_isEvenPartition h1).mpr hμ]; decide
    have hnev : ¬ isEvenPartition (Nat.Partition.indiscrete n) := by
      rw [isEvenPartition_iff_even_sub_card_parts, Nat.Partition.indiscrete_parts hn.ne',
        Multiset.card_singleton, Nat.not_even_iff_odd]
      rcases hev with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
    exact hnev ((sign_eq_one_iff_isEvenPartition hσ).mp hs1)
  rw [← classStructureConstant_eq_card_trans_eq μ μ hσ,
    ← classStructureConstant_eq_card_mul_eq μ μ hσ]
  exact ⟨hz, hz⟩

/-- For even $n > 0$, any $n$-cycle $\sigma \in \mathcal{C}_{[n]}$ has $n$ splittings into
$[2^*, 1^*]$ involutions, consisting of $n / 2$ of type $([2^{n/2}], [2^{n/2 - 1}, 1^2])$ and
$n / 2$ of type $([2^{n/2 - 1}, 1^2], [2^{n/2}])$. -/
theorem even_cycle_splittings_summary {n : ℕ} (hn : 0 < n) (hev : Even n) {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition (Nat.Partition.indiscrete n)).carrier) :
    let μ₀ := twoOnePartition n (n / 2) (by rcases hev with ⟨k, rfl⟩; omega)
    let μ₂ := twoOnePartition n (n / 2 - 1) (by rcases hev with ⟨k, rfl⟩; omega)
    Nat.card {q : Perm (Fin n) × Perm (Fin n) //
      isTwoOnePartition q.1.partition ∧ isTwoOnePartition q.2.partition ∧ q.1.trans q.2 = σ} = n ∧
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ₀).carrier ∧
      q.2 ∈ (conjClassOfPartition μ₂).carrier ∧ q.1.trans q.2 = σ} = n / 2 ∧
    Nat.card {q : Perm (Fin n) × Perm (Fin n) // q.1 ∈ (conjClassOfPartition μ₂).carrier ∧
      q.2 ∈ (conjClassOfPartition μ₀).carrier ∧ q.1.trans q.2 = σ} = n / 2 :=
  ⟨(card_cycle_involution_splittings hn hσ).1,
    (card_even_cycle_splittings_left hn hev hσ).1,
    (card_even_cycle_splittings_right hn hev hσ).1⟩

end Papers.arxiv_2406_17613

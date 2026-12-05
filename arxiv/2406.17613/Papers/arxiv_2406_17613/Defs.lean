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

public import PaperLib.Combinatorics.PermutationTriple.Ramification
public import TauCeti.RepresentationTheory.CharacterTable.ProductOne
public import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Conjugacy Class Algebra, Triple Structure Constants, and Involutive Partitions

This module formalizes Section 2.1–2.2, the class-algebra and Kronecker-delta
identities of Appendix A, and the shared parity and $[2^*, 1^*]$
partition carriers of `arXiv:2406.17613v1` under standard Lean axioms on canonical shared carriers
(`Equiv.Perm (Fin n)`, `Nat.Partition`, `TauCeti.classSum`, `TauCeti.classSumCenter`,
`TauCeti.structureConstant`, and `TauCeti.zPart`):

1. **Conjugacy classes, centralizer weights, and central class sums**:
   `conjClassOfPartition`, `classSize`, `centralClassSum` ($T_\mu$), `centralClassSumCenter`,
   conjugation invariance $\gamma T_\mu \gamma^{-1} = T_\mu$, the partition-indexed basis
   `partitionCenterBasis` of $\mathcal{Z}(k[S_n])$, structure constants `classStructureConstant`
   ($C_{\mu \nu}^{\;\;\;\lambda}$), and multiplication matrix `classMultiplicationMatrix`.
2. **Kronecker delta on group algebras and symmetric triple constants**:
   `groupAlgebraDelta` ($\delta : k[G] \to k$), character expansion of $\delta(\sigma)$,
   evaluation $\delta(T_\mu T_\nu T_\lambda) = \lvert \mathcal{C}_\lambda \rvert
   C_{\mu \nu}^{\;\;\;\lambda}$, cyclic and full $S_3$ symmetry of `tripleStructureConstant`
   ($C_{\mu \nu \lambda}$), the index-raising identity
   $C_{\nu \lambda}^{\;\;\;\mu} \lvert \mathcal{C}_\mu \rvert =
   C_{\mu \nu}^{\;\;\;\lambda} \lvert \mathcal{C}_\lambda \rvert$
   (`classStructureConstant_mul_classSize` and `classStructureConstant_eq_mul_div_classSize`),
   and a counterexample at $n = 3$ to the printed $\lvert \mathcal{C}_\nu \rvert$ denominator in
   Appendix A (`\eqref{craising}`).
3. **Partition parity and $[2^*, 1^*]$ involutive partitions**:
   `isEvenPartition` (characterized by permutation sign $\mathrm{sign}(\sigma) = 1$ on
   $\mathcal{C}_\mu$ and by evenness of $n - \ell(\mu)$), `isTwoOnePartition` (characterized by
   involutions $\sigma^2 = 1$ on $\mathcal{C}_\mu$), and the explicit $[2^k, 1^{n - 2k}]$
   constructor `twoOnePartition` together with its centralizer order
   $z_{[2^k, 1^{n-2k}]} = 2^k k! (n - 2k)!$ and conjugacy-class size.

## Main declarations

- `Papers.arxiv_2406_17613.conjClassOfPartition`,
  `Papers.arxiv_2406_17613.classSize`,
  `Papers.arxiv_2406_17613.centralClassSum`,
  `Papers.arxiv_2406_17613.centralClassSumCenter`,
  `Papers.arxiv_2406_17613.partitionCenterBasis`,
  `Papers.arxiv_2406_17613.classStructureConstant`,
  `Papers.arxiv_2406_17613.classMultiplicationMatrix`.
- `Papers.arxiv_2406_17613.groupAlgebraDelta`,
  `Papers.arxiv_2406_17613.groupAlgebraDelta_triple_centralClassSum`,
  `Papers.arxiv_2406_17613.tripleStructureConstant`,
  `Papers.arxiv_2406_17613.classStructureConstant_mul_classSize`,
  `Papers.arxiv_2406_17613.classStructureConstant_eq_mul_div_classSize`,
  `Papers.arxiv_2406_17613.counterexample_craising_printed_denominator`.
- `Papers.arxiv_2406_17613.isEvenPartition`,
  `Papers.arxiv_2406_17613.sign_eq_one_iff_isEvenPartition`,
  `Papers.arxiv_2406_17613.isTwoOnePartition`,
  `Papers.arxiv_2406_17613.twoOnePartition`,
  `Papers.arxiv_2406_17613.zPart_twoOnePartition`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`):
  - Section 2.1–2.2 (`\label{sec:basics}`, `\eqref{Tmu}`, `\eqref{tmutnu}`):
    `conjClassOfPartition`, `classSize`, `centralClassSum`, `centralClassSumCenter`,
    `partitionCenterBasis`, `classStructureConstant`, `centralClassSum_mul`,
    `centralClassSumCenter_mul`, `classMultiplicationMatrix`.
  - Appendix A (`\label{app:proofcolumnsum}`, `\eqref{deltaTTT}`, `\eqref{cmunulamabove}`,
    `\eqref{craising}`, and line 3147):
    `groupAlgebraDelta`, `groupAlgebraDelta_of_eq_sum_spechtChar`,
    `groupAlgebraDelta_triple_centralClassSum`, `tripleStructureConstant`,
    `tripleStructureConstant_rotate`, `classStructureConstant_mul_classSize`,
    `classStructureConstant_eq_mul_div_classSize`.
  - Sections 4.3, 5, and 6 (`[2^*, 1^*]` and partition parity):
    `isEvenPartition`, `sign_eq_one_iff_isEvenPartition`, `isTwoOnePartition`,
    `mul_self_eq_one_iff_isTwoOnePartition`, `twoOnePartition`, `zPart_twoOnePartition`,
    `classSize_twoOnePartition`.

## Formalization Notes

In Appendix A (`Column_Sum_CC_V18.tex`, lines 3138–3139, `\eqref{craising}`), dividing
$C_{\nu \lambda}^{\;\;\;\mu} \lvert \mathcal{C}_\mu \rvert =
C_{\mu \nu}^{\;\;\;\lambda} \lvert \mathcal{C}_\lambda \rvert$ (line 3134) by
$\lvert \mathcal{C}_\mu \rvert$ gives denominator $\lvert \mathcal{C}_\mu \rvert$, whereas line 3139
writes $\lvert \mathcal{C}_\nu \rvert$. See `counterexample_craising_printed_denominator` ($n = 3$,
$\mu = [2, 1]$, $\nu = [1^3]$, $\lambda = [2, 1]$) and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2406_17613

open Equiv Module
open scoped BigOperators MonoidAlgebra Nat

/-! ### 1. Conjugacy Classes, Class Sizes, and Central Class Sums -/

/-- The conjugacy class $\mathcal{C}_\mu \subset S_n$ labeled by a partition $\mu \vdash n$,
defined via `TauCeti.partitionEquivConjClasses`. -/
noncomputable def conjClassOfPartition {n : ℕ} (μ : n.Partition) :
    ConjClasses (Perm (Fin n)) :=
  TauCeti.partitionEquivConjClasses n μ

theorem conjClassOfPartition_def {n : ℕ} (μ : n.Partition) :
    conjClassOfPartition μ = TauCeti.partitionEquivConjClasses n μ := rfl

/-- Injective equality for `conjClassOfPartition`. -/
@[simp, grind =]
theorem conjClassOfPartition_inj {n : ℕ} {μ ν : n.Partition} :
    conjClassOfPartition μ = conjClassOfPartition ν ↔ μ = ν :=
  (TauCeti.partitionEquivConjClasses n).injective.eq_iff

/-- A permutation $\sigma \in S_n$ represents `conjClassOfPartition μ` iff its cycle partition has
parts `μ.parts`. -/
theorem mk_eq_conjClassOfPartition_iff {n : ℕ} {σ : Perm (Fin n)} {μ : n.Partition} :
    ConjClasses.mk σ = conjClassOfPartition μ ↔ σ.partition.parts = μ.parts := by
  rw [conjClassOfPartition_def, ← (TauCeti.partitionEquivConjClasses n).symm_apply_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.Partition.ext ?_⟩
  · rw [← h, TauCeti.parts_partitionEquivConjClasses_symm_mk]
  · rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, h]

/-- Membership in the carrier of $\mathcal{C}_\mu$ holds iff $\sigma$'s cycle partition has parts
`μ.parts`. -/
@[simp, grind =]
theorem mem_carrier_conjClassOfPartition_iff {n : ℕ} {σ : Perm (Fin n)} {μ : n.Partition} :
    σ ∈ (conjClassOfPartition μ).carrier ↔ σ.partition.parts = μ.parts := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, mk_eq_conjClassOfPartition_iff]

/-- Every conjugacy class in $S_n$ is inverse-closed ($\mathcal{C}_\mu^{-1} = \mathcal{C}_\mu$),
because $\sigma$ and $\sigma^{-1}$ have the same cycle type. -/
@[simp, grind =]
theorem conjClassOfPartition_inv {n : ℕ} (μ : n.Partition) :
    (conjClassOfPartition μ)⁻¹ = conjClassOfPartition μ := by
  obtain ⟨σ, hσ⟩ := ConjClasses.exists_rep (conjClassOfPartition μ)
  rw [← hσ, ConjClasses.inv_mk, ConjClasses.mk_eq_mk_iff_isConj]
  exact Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv σ)

/-- Inverse-closure of the carrier of $\mathcal{C}_\mu$. -/
theorem inv_mem_carrier_conjClassOfPartition_iff {n : ℕ} {σ : Perm (Fin n)} {μ : n.Partition} :
    σ⁻¹ ∈ (conjClassOfPartition μ).carrier ↔ σ ∈ (conjClassOfPartition μ).carrier := by
  rw [mem_carrier_conjClassOfPartition_iff, mem_carrier_conjClassOfPartition_iff,
    Perm.parts_partition, Perm.parts_partition, Perm.cycleType_inv, Perm.support_inv]

/-- The conjugacy class of $[1^n]$ is the identity class $\{1\}$. -/
@[simp, grind =]
theorem conjClassOfPartition_ones (n : ℕ) :
    conjClassOfPartition (TauCeti.Nat.Partition.ones n) = ConjClasses.mk (1 : Perm (Fin n)) := by
  symm
  rw [mk_eq_conjClassOfPartition_iff, TauCeti.Nat.Partition.ones_parts, Perm.parts_partition]
  simp

/-- Cardinality $\lvert \mathcal{C}_\mu \rvert$ of the conjugacy class labeled by $\mu \vdash n$. -/
noncomputable def classSize {n : ℕ} (μ : n.Partition) : ℕ :=
  Nat.card (conjClassOfPartition μ).carrier

theorem classSize_def {n : ℕ} (μ : n.Partition) :
    classSize μ = Nat.card (conjClassOfPartition μ).carrier := rfl

/-- Every conjugacy class $\mathcal{C}_\mu$ is nonempty, so $0 < \lvert \mathcal{C}_\mu \rvert$. -/
theorem classSize_pos {n : ℕ} (μ : n.Partition) : 0 < classSize μ :=
  ConjClasses.card_carrier_pos (conjClassOfPartition μ)

/-- Orbit-stabilizer identity $\lvert \mathcal{C}_\mu \rvert \cdot \lvert \mathrm{Aut}(\mu) \rvert
= n!$ where $\lvert \mathrm{Aut}(\mu) \rvert = z_\mu$ (`TauCeti.zPart μ`). -/
theorem classSize_mul_zPart {n : ℕ} (μ : n.Partition) :
    classSize μ * TauCeti.zPart μ = n ! := by
  rw [classSize_def, conjClassOfPartition_def]
  exact TauCeti.card_carrier_partitionEquivConjClasses_mul_zPart μ

/-- Quotient formula $\lvert \mathcal{C}_\mu \rvert = n! / z_\mu$. -/
theorem classSize_eq_div_zPart {n : ℕ} (μ : n.Partition) :
    classSize μ = n ! / TauCeti.zPart μ := by
  rw [classSize_def, conjClassOfPartition_def, TauCeti.card_carrier_partitionEquivConjClasses]

/-- The identity conjugacy class $\mathcal{C}_{[1^n]}$ has size $1$. -/
@[simp, grind =]
theorem classSize_ones (n : ℕ) : classSize (TauCeti.Nat.Partition.ones n) = 1 := by
  rw [classSize_def, conjClassOfPartition_ones]
  have h1 : (ConjClasses.mk (1 : Perm (Fin n))).carrier = {(1 : Perm (Fin n))} := by
    ext σ; simp
  rw [h1]
  exact Nat.card_unique

/-- The single-part conjugacy class $\mathcal{C}_{[n]}$ has size $(n - 1)!$. -/
theorem classSize_indiscrete (n : ℕ) :
    classSize (Nat.Partition.indiscrete n) = (n - 1)! := by
  rw [classSize_eq_div_zPart]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [TauCeti.zPart_def]
  · rw [TauCeti.zPart_indiscrete hn]
    exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hn)
      (by rw [mul_comm, Nat.mul_factorial_pred hn])

/-- The central class-sum element $T_\mu = \sum_{\sigma \in \mathcal{C}_\mu} \sigma \in k[S_n]$. -/
noncomputable def centralClassSum (k : Type*) [Semiring k] {n : ℕ} (μ : n.Partition) :
    MonoidAlgebra k (Perm (Fin n)) :=
  TauCeti.classSum k (conjClassOfPartition μ)

theorem centralClassSum_def (k : Type*) [Semiring k] {n : ℕ} (μ : n.Partition) :
    centralClassSum k μ = TauCeti.classSum k (conjClassOfPartition μ) := rfl

/-- Coefficient of $\sigma \in S_n$ in $T_\mu$. -/
@[simp, grind =]
theorem coeff_centralClassSum (k : Type*) [Semiring k] {n : ℕ} (μ : n.Partition)
    (σ : Perm (Fin n)) :
    (centralClassSum k μ).coeff σ = if σ.partition.parts = μ.parts then 1 else 0 := by
  rw [centralClassSum_def, TauCeti.classSum_coeff]
  by_cases h : σ.partition.parts = μ.parts <;> simp [mk_eq_conjClassOfPartition_iff, h]

/-- The class sum $T_{[1^n]}$ of the identity partition is $1 \in k[S_n]$. -/
@[simp, grind =]
theorem centralClassSum_ones (k : Type*) [Semiring k] (n : ℕ) :
    centralClassSum k (TauCeti.Nat.Partition.ones n) = 1 := by
  rw [centralClassSum_def, conjClassOfPartition_ones, TauCeti.classSum_mk_one]

/-- Conjugation invariance $\gamma T_\mu \gamma^{-1} = T_\mu$ in $k[S_n]$. -/
theorem conj_centralClassSum (k : Type*) [Semiring k] {n : ℕ} (μ : n.Partition)
    (γ : Perm (Fin n)) :
    MonoidAlgebra.of k (Perm (Fin n)) γ * centralClassSum k μ *
        MonoidAlgebra.of k (Perm (Fin n)) γ⁻¹ =
      centralClassSum k μ := by
  rw [centralClassSum_def, ← TauCeti.classSum_commutes, mul_assoc,
    ← (MonoidAlgebra.of k (Perm (Fin n))).map_mul, mul_inv_cancel, map_one, mul_one]

/-- $T_\mu$ viewed as an element of the center $\mathcal{Z}(k[S_n])$. -/
noncomputable def centralClassSumCenter (k : Type*) [CommSemiring k] {n : ℕ} (μ : n.Partition) :
    Subalgebra.center k (MonoidAlgebra k (Perm (Fin n))) :=
  TauCeti.classSumCenter (conjClassOfPartition μ)

theorem centralClassSumCenter_def (k : Type*) [CommSemiring k] {n : ℕ} (μ : n.Partition) :
    centralClassSumCenter k μ = TauCeti.classSumCenter (conjClassOfPartition μ) := rfl

@[simp, grind =]
theorem coe_centralClassSumCenter (k : Type*) [CommSemiring k] {n : ℕ} (μ : n.Partition) :
    (centralClassSumCenter k μ : MonoidAlgebra k (Perm (Fin n))) = centralClassSum k μ :=
  TauCeti.classSumCenter_coe (conjClassOfPartition μ)

/-- The family $(T_\mu)_{\mu \vdash n}$ forms a $k$-module basis of $\mathcal{Z}(k[S_n])$. -/
noncomputable def partitionCenterBasis (k : Type*) [CommSemiring k] (n : ℕ) :
    Basis n.Partition k (Subalgebra.center k (MonoidAlgebra k (Perm (Fin n)))) :=
  (TauCeti.classSumBasis (k := k)).reindex (TauCeti.partitionEquivConjClasses n).symm

theorem partitionCenterBasis_def (k : Type*) [CommSemiring k] (n : ℕ) :
    partitionCenterBasis k n =
      (TauCeti.classSumBasis (k := k)).reindex (TauCeti.partitionEquivConjClasses n).symm := rfl

@[simp, grind =]
theorem partitionCenterBasis_apply (k : Type*) [CommSemiring k] {n : ℕ} (μ : n.Partition) :
    partitionCenterBasis k n μ = centralClassSumCenter k μ := by
  rw [partitionCenterBasis_def, Basis.reindex_apply, Equiv.symm_symm,
    TauCeti.classSumBasis_apply, centralClassSumCenter_def, conjClassOfPartition_def]

/-- Integer structure constant $C_{\mu \nu}^{\;\;\;\lambda}$ of multiplication in
$\mathcal{Z}(\mathbb{C}[S_n])$ in the conjugacy-class basis $(T_\mu)_{\mu \vdash n}$. -/
noncomputable def classStructureConstant {n : ℕ} (μ ν lam : n.Partition) : ℕ :=
  TauCeti.structureConstant (conjClassOfPartition μ) (conjClassOfPartition ν)
    (conjClassOfPartition lam)

theorem classStructureConstant_def {n : ℕ} (μ ν lam : n.Partition) :
    classStructureConstant μ ν lam =
      TauCeti.structureConstant (conjClassOfPartition μ) (conjClassOfPartition ν)
        (conjClassOfPartition lam) := rfl

/-- Commutativity $C_{\mu \nu}^{\;\;\;\lambda} = C_{\nu \mu}^{\;\;\;\lambda}$. -/
theorem classStructureConstant_comm {n : ℕ} (μ ν lam : n.Partition) :
    classStructureConstant μ ν lam = classStructureConstant ν μ lam :=
  TauCeti.structureConstant_comm _ _ _

/-- Right unit law $C_{\mu, [1^n]}^{\;\;\;\lambda} = \delta_{\lambda, \mu}$. -/
@[simp, grind =]
theorem classStructureConstant_ones_right {n : ℕ} (μ lam : n.Partition) :
    classStructureConstant μ (TauCeti.Nat.Partition.ones n) lam = if lam = μ then 1 else 0 := by
  rw [classStructureConstant_def, conjClassOfPartition_ones, TauCeti.structureConstant_mk_one_right]
  by_cases h : lam = μ <;> simp [h]

/-- Left unit law $C_{[1^n], \nu}^{\;\;\;\lambda} = \delta_{\lambda, \nu}$. -/
@[simp, grind =]
theorem classStructureConstant_ones_left {n : ℕ} (ν lam : n.Partition) :
    classStructureConstant (TauCeti.Nat.Partition.ones n) ν lam = if lam = ν then 1 else 0 := by
  rw [classStructureConstant_comm, classStructureConstant_ones_right]

/-- Class-sum multiplication law $T_\mu T_\nu = \sum_{\lambda \vdash n}
C_{\mu \nu}^{\;\;\;\lambda} T_\lambda$ in $k[S_n]$. -/
theorem centralClassSum_mul (k : Type*) [Semiring k] {n : ℕ} (μ ν : n.Partition) :
    centralClassSum k μ * centralClassSum k ν =
      ∑ lam : n.Partition, (classStructureConstant μ ν lam : k) • centralClassSum k lam := by
  rw [centralClassSum_def, centralClassSum_def, TauCeti.classSum_mul,
    ← Equiv.sum_comp (TauCeti.partitionEquivConjClasses n)]
  rfl

/-- Class-sum multiplication law $T_\mu T_\nu = \sum_{\lambda \vdash n}
C_{\mu \nu}^{\;\;\;\lambda} T_\lambda$ in the center $\mathcal{Z}(k[S_n])$. -/
theorem centralClassSumCenter_mul (k : Type*) [CommSemiring k] {n : ℕ} (μ ν : n.Partition) :
    centralClassSumCenter k μ * centralClassSumCenter k ν =
      ∑ lam : n.Partition, (classStructureConstant μ ν lam : k) • centralClassSumCenter k lam := by
  apply Subtype.ext
  push_cast [coe_centralClassSumCenter]
  exact centralClassSum_mul k μ ν

/-- Matrix $(C_\mu)_\nu^\lambda = C_{\mu \nu}^{\;\;\;\lambda}$ of multiplication by $T_\mu$ in the
conjugacy-class basis, indexed with row `lam` and column `ν`. -/
noncomputable def classMultiplicationMatrix {n : ℕ} (μ : n.Partition) :
    Matrix n.Partition n.Partition ℕ :=
  Matrix.of fun lam ν ↦ classStructureConstant μ ν lam

theorem classMultiplicationMatrix_def {n : ℕ} (μ : n.Partition) :
    classMultiplicationMatrix μ = Matrix.of fun lam ν ↦ classStructureConstant μ ν lam := rfl

@[simp, grind =]
theorem classMultiplicationMatrix_apply {n : ℕ} (μ lam ν : n.Partition) :
    classMultiplicationMatrix μ lam ν = classStructureConstant μ ν lam := rfl

/-! ### 2. Kronecker Delta on Group Algebras and Triple Structure Constants -/

/-- The Kronecker delta functional $\delta : k[G] \to k$ extracting the identity coefficient
($\delta(\sigma) = 1$ if $\sigma = 1$ and $0$ otherwise, extended linearly). -/
def groupAlgebraDelta {k G : Type*} [Semiring k] [One G] (a : MonoidAlgebra k G) : k :=
  a.coeff 1

theorem groupAlgebraDelta_def {k G : Type*} [Semiring k] [One G] (a : MonoidAlgebra k G) :
    groupAlgebraDelta a = a.coeff 1 := rfl

@[simp, grind =]
theorem groupAlgebraDelta_zero {k G : Type*} [Semiring k] [One G] :
    groupAlgebraDelta (0 : MonoidAlgebra k G) = 0 := rfl

@[simp, grind =]
theorem groupAlgebraDelta_one {k G : Type*} [Semiring k] [One G] :
    groupAlgebraDelta (1 : MonoidAlgebra k G) = 1 := by
  classical
  simp [groupAlgebraDelta, MonoidAlgebra.one_def]

/-- Evaluation of `groupAlgebraDelta` on a group basis element $\sigma \in G$. -/
theorem groupAlgebraDelta_of {k G : Type*} [Semiring k] [Monoid G] [DecidableEq G] (g : G) :
    groupAlgebraDelta (MonoidAlgebra.of k G g) = if g = 1 then 1 else 0 := by
  simp [groupAlgebraDelta, MonoidAlgebra.of_apply, Finsupp.single_apply]

@[simp, grind =]
theorem groupAlgebraDelta_add {k G : Type*} [Semiring k] [One G] (a b : MonoidAlgebra k G) :
    groupAlgebraDelta (a + b) = groupAlgebraDelta a + groupAlgebraDelta b := rfl

@[simp, grind =]
theorem groupAlgebraDelta_smul {k G : Type*} [Semiring k] [One G] (c : k)
    (a : MonoidAlgebra k G) :
    groupAlgebraDelta (c • a) = c * groupAlgebraDelta a := by
  simp [groupAlgebraDelta, smul_eq_mul]

theorem groupAlgebraDelta_sum {ι k G : Type*} [Semiring k] [One G] (s : Finset ι)
    (f : ι → MonoidAlgebra k G) :
    groupAlgebraDelta (∑ i ∈ s, f i) = ∑ i ∈ s, groupAlgebraDelta (f i) := by
  simp [groupAlgebraDelta, MonoidAlgebra.coeff_sum]

/-- Trace-like symmetry $\delta(A B) = \delta(B A)$ in a group algebra over a commutative
semiring, since $g h = 1 \iff h g = 1$. -/
theorem groupAlgebraDelta_mul_comm {k G : Type*} [CommSemiring k] [Group G]
    (a b : MonoidAlgebra k G) :
    groupAlgebraDelta (a * b) = groupAlgebraDelta (b * a) := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h =>
      rw [← map_mul, ← map_mul, groupAlgebraDelta_of, groupAlgebraDelta_of]
      have heq : (g * h = 1) ↔ (h * g = 1) :=
        ⟨fun hgh ↦ by rw [eq_inv_of_mul_eq_one_left hgh, mul_inv_cancel],
         fun hhg ↦ by rw [eq_inv_of_mul_eq_one_left hhg, mul_inv_cancel]⟩
      by_cases h1 : g * h = 1
      · have h2 : h * g = 1 := heq.mp h1; simp [h1, h2]
      · have h2 : h * g ≠ 1 := mt heq.mpr h1; simp [h1, h2]
    | add x y hx hy => rw [mul_add, add_mul, groupAlgebraDelta_add, groupAlgebraDelta_add, hx, hy]
    | smul c x hx =>
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, groupAlgebraDelta_smul,
        groupAlgebraDelta_smul, hx]
  | add x y hx hy => rw [add_mul, mul_add, groupAlgebraDelta_add, groupAlgebraDelta_add, hx, hy]
  | smul c x hx =>
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, groupAlgebraDelta_smul,
      groupAlgebraDelta_smul, hx]

/-- Character expansion $\delta(\sigma) = \sum_{R \vdash n} \frac{d_R}{n!} \chi^R(\sigma)$ over
$\mathbb{Q}$ for $\sigma \in S_n$. -/
theorem groupAlgebraDelta_of_eq_sum_spechtChar {n : ℕ} (σ : Perm (Fin n)) :
    groupAlgebraDelta (MonoidAlgebra.of ℚ (Perm (Fin n)) σ) =
      ∑ R : n.Partition,
        (TauCeti.spechtChar R 1 : ℚ) / (n ! : ℚ) * (TauCeti.spechtChar R σ : ℚ) := by
  have hfac : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have horth := congrArg (Int.cast : ℤ → ℚ) (TauCeti.sum_finrank_spechtModule_mul_spechtChar σ)
  push_cast at horth
  have hsum :
      (∑ R : n.Partition,
        (TauCeti.spechtChar R 1 : ℚ) / (n ! : ℚ) * (TauCeti.spechtChar R σ : ℚ)) =
        (∑ R : n.Partition,
          (finrank ℚ (TauCeti.spechtModule (R := ℚ) R) : ℚ) * (TauCeti.spechtChar R σ : ℚ)) /
          (n ! : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [TauCeti.spechtChar_one]; push_cast; ring
  rw [hsum, horth, groupAlgebraDelta_of]
  split_ifs with hσ
  · exact (div_self hfac).symm
  · simp

/-- Pairing identity $\delta(T_\rho T_\lambda) = \lvert \mathcal{C}_\lambda \rvert
\delta_{\rho, \lambda}$ in $k[S_n]$. -/
theorem groupAlgebraDelta_mul_centralClassSum (k : Type*) [Semiring k] {n : ℕ}
    (ρ lam : n.Partition) :
    groupAlgebraDelta (centralClassSum k ρ * centralClassSum k lam) =
      if ρ = lam then (classSize lam : k) else 0 := by
  rw [centralClassSum_mul, groupAlgebraDelta_sum]
  simp only [groupAlgebraDelta_smul]
  have hterm : ∀ κ : n.Partition,
      groupAlgebraDelta (centralClassSum k κ) =
        if κ = TauCeti.Nat.Partition.ones n then 1 else 0 := fun κ ↦ by
    rw [groupAlgebraDelta_def, coeff_centralClassSum]
    have h1 : (1 : Perm (Fin n)).partition.parts = (TauCeti.Nat.Partition.ones n).parts := by
      rw [TauCeti.Nat.Partition.ones_parts, Perm.parts_partition]; simp
    by_cases hκ : κ = TauCeti.Nat.Partition.ones n
    · subst hκ; simp [h1]
    · split_ifs with hp
      · exact absurd (Nat.Partition.ext (h1.symm.trans hp)).symm hκ
      · simp
  simp_rw [hterm]
  rw [Finset.sum_eq_single (TauCeti.Nat.Partition.ones n)]
  · simp only [↓reduceIte, mul_one]
    rw [classStructureConstant_def, conjClassOfPartition_ones,
      TauCeti.structureConstant_mk_eq_card_filter]
    by_cases hρ : ρ = lam
    · subst hρ
      simp only [↓reduceIte]
      congr 1
      rw [classSize_def, ← Fintype.card_eq_nat_card, Fintype.card_of_subtype
        ((Finset.univ : Finset (Perm (Fin n))).filter
          fun x ↦ ConjClasses.mk x = conjClassOfPartition ρ)
        (by simp [ConjClasses.mem_carrier_iff_mk_eq])]
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, hp.2.2.1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        rw [Finset.mem_filter] at hp₁ hp₂
        have h1 : p₁.1 = p₁.2⁻¹ := eq_inv_of_mul_eq_one_left hp₁.2.2.2
        have h2 : p₂.1 = p₂.2⁻¹ := eq_inv_of_mul_eq_one_left hp₂.2.2.2
        exact Prod.ext (by rw [h1, h2, heq]) heq
      · intro τ hτ
        rw [Finset.mem_filter] at hτ
        have hinv : ConjClasses.mk τ⁻¹ = conjClassOfPartition ρ := by
          rw [← ConjClasses.inv_mk, hτ.2, conjClassOfPartition_inv]
        exact ⟨(τ⁻¹, τ), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hinv, hτ.2, inv_mul_cancel τ⟩, rfl⟩
    · simp only [hρ, ↓reduceIte]
      suffices hemp :
          ({q ∈ (Finset.univ : Finset (Perm (Fin n) × Perm (Fin n))) |
            ConjClasses.mk q.1 = conjClassOfPartition ρ ∧
              ConjClasses.mk q.2 = conjClassOfPartition lam ∧ q.1 * q.2 = 1}).card = 0 by
        rw [hemp, Nat.cast_zero]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ _ ⟨hx, hy, hxy⟩
      have hinv : x = y⁻¹ := eq_inv_of_mul_eq_one_left hxy
      rw [hinv, ← ConjClasses.inv_mk, hy, conjClassOfPartition_inv, conjClassOfPartition_inj] at hx
      exact hρ hx.symm
  · intro κ _ hκ; simp [hκ]
  · simp

/-- Triple class-sum evaluation $\delta(T_\mu T_\nu T_\lambda) = \lvert \mathcal{C}_\lambda \rvert
C_{\mu \nu}^{\;\;\;\lambda}$ in $k[S_n]$. -/
theorem groupAlgebraDelta_triple_centralClassSum (k : Type*) [CommSemiring k] {n : ℕ}
    (μ ν lam : n.Partition) :
    groupAlgebraDelta (centralClassSum k μ * centralClassSum k ν * centralClassSum k lam) =
      (classSize lam : k) * (classStructureConstant μ ν lam : k) := by
  rw [centralClassSum_mul, Finset.sum_mul, groupAlgebraDelta_sum]
  simp_rw [Algebra.smul_mul_assoc, groupAlgebraDelta_smul, groupAlgebraDelta_mul_centralClassSum]
  rw [Finset.sum_eq_single lam]
  · simp [mul_comm]
  · intro ρ _ hρ; simp [hρ]
  · simp

/-- Symmetric triple structure constant $C_{\mu \nu \lambda} :=
C_{\mu \nu}^{\;\;\;\lambda} \lvert \mathcal{C}_\lambda \rvert$. -/
noncomputable def tripleStructureConstant {n : ℕ} (μ ν lam : n.Partition) : ℕ :=
  classStructureConstant μ ν lam * classSize lam

theorem tripleStructureConstant_def {n : ℕ} (μ ν lam : n.Partition) :
    tripleStructureConstant μ ν lam = classStructureConstant μ ν lam * classSize lam := rfl

/-- $C_{\mu \nu \lambda}$ equals $\delta(T_\mu T_\nu T_\lambda)$ in $k[S_n]$. -/
theorem cast_tripleStructureConstant_eq_delta (k : Type*) [CommSemiring k] {n : ℕ}
    (μ ν lam : n.Partition) :
    (tripleStructureConstant μ ν lam : k) =
      groupAlgebraDelta (centralClassSum k μ * centralClassSum k ν * centralClassSum k lam) := by
  rw [tripleStructureConstant_def, groupAlgebraDelta_triple_centralClassSum, Nat.cast_mul,
    mul_comm]

/-- $C_{\mu \nu \lambda}$ equals the cardinality of `TauCeti.productOneTriples` for
$(\mathcal{C}_\mu, \mathcal{C}_\nu, \mathcal{C}_\lambda)$. -/
theorem tripleStructureConstant_eq_card_productOneTriples {n : ℕ} (μ ν lam : n.Partition) :
    tripleStructureConstant μ ν lam =
      (TauCeti.productOneTriples (conjClassOfPartition μ) (conjClassOfPartition ν)
        (conjClassOfPartition lam)).card := by
  rw [TauCeti.card_productOneTriples, conjClassOfPartition_inv, TauCeti.structureConstant_comm,
    ← classSize_def, ← classStructureConstant_def, tripleStructureConstant_def, mul_comm]

/-- Left-two-argument symmetry $C_{\mu \nu \lambda} = C_{\nu \mu \lambda}$. -/
theorem tripleStructureConstant_comm_left {n : ℕ} (μ ν lam : n.Partition) :
    tripleStructureConstant μ ν lam = tripleStructureConstant ν μ lam := by
  rw [tripleStructureConstant_def, tripleStructureConstant_def, classStructureConstant_comm]

/-- Cyclic rotation symmetry $C_{\mu \nu \lambda} = C_{\nu \lambda \mu}$. -/
theorem tripleStructureConstant_rotate {n : ℕ} (μ ν lam : n.Partition) :
    tripleStructureConstant μ ν lam = tripleStructureConstant ν lam μ := by
  have h := groupAlgebraDelta_mul_comm (centralClassSum ℕ μ)
    (centralClassSum ℕ ν * centralClassSum ℕ lam)
  rw [← mul_assoc] at h
  rw [← cast_tripleStructureConstant_eq_delta ℕ, ← cast_tripleStructureConstant_eq_delta ℕ,
    Nat.cast_id, Nat.cast_id] at *
  exact h

/-- Right-two-argument symmetry $C_{\mu \nu \lambda} = C_{\mu \lambda \nu}$. -/
theorem tripleStructureConstant_comm_right {n : ℕ} (μ ν lam : n.Partition) :
    tripleStructureConstant μ ν lam = tripleStructureConstant μ lam ν :=
  calc tripleStructureConstant μ ν lam
    _ = tripleStructureConstant ν lam μ := tripleStructureConstant_rotate μ ν lam
    _ = tripleStructureConstant lam ν μ := tripleStructureConstant_comm_left ν lam μ
    _ = tripleStructureConstant ν μ lam := tripleStructureConstant_rotate lam ν μ
    _ = tripleStructureConstant μ lam ν := tripleStructureConstant_rotate ν μ lam

/-- Division-free index-raising identity $C_{\nu \lambda}^{\;\;\;\mu} \lvert \mathcal{C}_\mu \rvert
= C_{\mu \nu}^{\;\;\;\lambda} \lvert \mathcal{C}_\lambda \rvert$. -/
theorem classStructureConstant_mul_classSize {n : ℕ} (μ ν lam : n.Partition) :
    classStructureConstant ν lam μ * classSize μ =
      classStructureConstant μ ν lam * classSize lam := by
  rw [← tripleStructureConstant_def, ← tripleStructureConstant_def,
    tripleStructureConstant_rotate, tripleStructureConstant_rotate]

/-- Quotient index-raising identity
$C_{\nu \lambda}^{\;\;\;\mu} = C_{\mu \nu}^{\;\;\;\lambda}
\frac{\lvert \mathcal{C}_\lambda \rvert}{\lvert \mathcal{C}_\mu \rvert}$ over $\mathbb{Q}$. -/
theorem classStructureConstant_eq_mul_div_classSize {n : ℕ} (μ ν lam : n.Partition) :
    (classStructureConstant ν lam μ : ℚ) =
      (classStructureConstant μ ν lam : ℚ) * (classSize lam : ℚ) / (classSize μ : ℚ) := by
  have hμ : (classSize μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos μ).ne'
  rw [eq_div_iff hμ]
  exact_mod_cast classStructureConstant_mul_classSize μ ν lam

/-- Concrete $n = 3$ counterexample showing that replacing the denominator
$\lvert \mathcal{C}_\mu \rvert$ by $\lvert \mathcal{C}_\nu \rvert$ in the quotient index-raising
identity fails: for $\mu = [2, 1]$, $\nu = [1^3]$, and $\lambda = [2, 1]$, the left-hand side is
$1$ while the right-hand side with denominator $\lvert \mathcal{C}_\nu \rvert$ is $3$. -/
theorem counterexample_craising_printed_denominator :
    let μ : (3 : ℕ).Partition := TauCeti.Nat.Partition.singletonSecondRow 1
    let ν : (3 : ℕ).Partition := TauCeti.Nat.Partition.ones 3
    let lam : (3 : ℕ).Partition := TauCeti.Nat.Partition.singletonSecondRow 1
    (classStructureConstant ν lam μ : ℚ) ≠
      (classStructureConstant μ ν lam : ℚ) * (classSize lam : ℚ) / (classSize ν : ℚ) := by
  intro μ ν lam
  have hν_size : classSize ν = 1 := classSize_ones 3
  have hμ_size : classSize μ = 3 := by
    rw [classSize_eq_div_zPart]
    have hz : TauCeti.zPart μ = 2 := by
      have hsub : μ.parts.toFinset ⊆ ({1, 2} : Finset ℕ) := by
        intro x hx
        rw [Multiset.mem_toFinset, TauCeti.Nat.Partition.singletonSecondRow_parts] at hx
        simpa [Finset.mem_insert, Finset.mem_singleton, or_comm] using hx
      rw [TauCeti.zPart_eq_prod_of_subset μ hsub,
        TauCeti.Nat.Partition.singletonSecondRow_parts]
      decide
    rw [hz]; decide
  have hlhs : classStructureConstant ν lam μ = 1 := by simp [ν, μ, lam]
  have hrhs_c : classStructureConstant μ ν lam = 1 := by simp [ν, μ, lam]
  rw [hlhs, hrhs_c, hμ_size, hν_size]
  norm_num

/-! ### 3. Partition Parity and $[2^*, 1^*]$ Involutive Partitions -/

/-- A partition $\mu \vdash n$ is **even** (`isEvenPartition μ`) if it contains an even number of
even parts, equivalently if the conjugacy class $\mathcal{C}_\mu$ consists of even permutations. -/
def isEvenPartition {n : ℕ} (μ : n.Partition) : Prop :=
  Even (μ.parts.filter Even).card

theorem isEvenPartition_def {n : ℕ} (μ : n.Partition) :
    isEvenPartition μ = Even (μ.parts.filter Even).card := rfl

@[simp, grind =]
theorem isEvenPartition_iff {n : ℕ} {μ : n.Partition} :
    isEvenPartition μ ↔ Even (μ.parts.filter Even).card := Iff.rfl

instance instDecidableIsEvenPartition {n : ℕ} (μ : n.Partition) : Decidable (isEvenPartition μ) :=
  inferInstanceAs (Decidable (Even (μ.parts.filter Even).card))

private lemma even_sum_pred_multiset {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) :
    Even (s.map (· - 1)).sum ↔ Even (s.filter Even).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 0 < a := hpos a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 0 < x := fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
    by_cases he : Even a
    · simp only [he, ↓reduceIte, Multiset.card_add, Multiset.card_singleton]
      rcases he with ⟨k, rfl⟩
      have ih' := ih hs
      rw [Nat.even_iff, Nat.even_iff] at ih' ⊢
      omega
    · simp only [he, ↓reduceIte, zero_add]
      rcases Nat.even_or_odd a with h | ⟨k, rfl⟩
      · exact absurd h he
      · have ih' := ih hs
        rw [Nat.even_iff, Nat.even_iff] at ih' ⊢
        omega

private lemma sum_pred_multiset (s : Multiset ℕ) (hpos : ∀ x ∈ s, 1 ≤ x) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := hpos a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, 1 ≤ x := fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons]
    have ih' := ih hs
    omega

private lemma sum_pred_parts_eq {n : ℕ} (μ : n.Partition) :
    (μ.parts.map (· - 1)).sum = n - μ.parts.card := by
  have hadd := sum_pred_multiset μ.parts (fun x hx ↦ μ.parts_pos hx)
  rw [μ.parts_sum] at hadd
  omega

/-- A partition $\mu \vdash n$ is even iff its branching $n - \ell(\mu)$ is even. -/
theorem isEvenPartition_iff_even_sub_card_parts {n : ℕ} (μ : n.Partition) :
    isEvenPartition μ ↔ Even (n - μ.parts.card) := by
  rw [isEvenPartition_iff, ← even_sum_pred_multiset (fun x hx ↦ μ.parts_pos hx),
    sum_pred_parts_eq]

/-- For any $\sigma \in \mathcal{C}_\mu$, $\mathrm{sign}(\sigma) = 1$ iff $\mu$ is an even
partition. -/
theorem sign_eq_one_iff_isEvenPartition {n : ℕ} {σ : Perm (Fin n)} {μ : n.Partition}
    (hσ : σ ∈ (conjClassOfPartition μ).carrier) :
    Perm.sign σ = 1 ↔ isEvenPartition μ := by
  rw [mem_carrier_conjClassOfPartition_iff] at hσ
  rw [← Perm.even_reflectionLength_iff_sign_eq_one, Perm.reflectionLength_def,
    Perm.orbitCount_eq_card_parts_partition, hσ, isEvenPartition_iff_even_sub_card_parts]

/-- For any $\sigma \in \mathcal{C}_\mu$, $\mathrm{sign}(\sigma) = -1$ iff $\mu$ is not an even
partition. -/
theorem sign_eq_neg_one_iff_not_isEvenPartition {n : ℕ} {σ : Perm (Fin n)} {μ : n.Partition}
    (hσ : σ ∈ (conjClassOfPartition μ).carrier) :
    Perm.sign σ = -1 ↔ ¬ isEvenPartition μ := by
  rw [← sign_eq_one_iff_isEvenPartition hσ]
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

/-- The identity partition $[1^n]$ is always even. -/
theorem isEvenPartition_ones (n : ℕ) : isEvenPartition (TauCeti.Nat.Partition.ones n) := by
  rw [isEvenPartition_iff, TauCeti.Nat.Partition.ones_parts]
  have hf : (Multiset.replicate n 1).filter Even = 0 :=
    Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; decide
  rw [hf]; simp

/-- A partition $\mu \vdash n$ is of type $[2^*, 1^*]$ (`isTwoOnePartition μ`) if all of its parts
are at most $2$ (hence equal to $1$ or $2$). -/
def isTwoOnePartition {n : ℕ} (μ : n.Partition) : Prop :=
  ∀ x ∈ μ.parts, x ≤ 2

theorem isTwoOnePartition_def {n : ℕ} (μ : n.Partition) :
    isTwoOnePartition μ = (∀ x ∈ μ.parts, x ≤ 2) := rfl

@[simp, grind =]
theorem isTwoOnePartition_iff {n : ℕ} {μ : n.Partition} :
    isTwoOnePartition μ ↔ ∀ x ∈ μ.parts, x ≤ 2 := Iff.rfl

instance instDecidableIsTwoOnePartition {n : ℕ} (μ : n.Partition) :
    Decidable (isTwoOnePartition μ) :=
  inferInstanceAs (Decidable (∀ x ∈ μ.parts, x ≤ 2))

/-- For any $\sigma \in \mathcal{C}_\mu$, $\sigma$ is an involution ($\sigma^2 = 1$) iff $\mu$ is
of type $[2^*, 1^*]$. -/
theorem mul_self_eq_one_iff_isTwoOnePartition {n : ℕ} {σ : Perm (Fin n)} {μ : n.Partition}
    (hσ : σ ∈ (conjClassOfPartition μ).carrier) :
    σ * σ = 1 ↔ isTwoOnePartition μ := by
  rw [mem_carrier_conjClassOfPartition_iff] at hσ
  rw [isTwoOnePartition_iff, ← hσ, Perm.parts_partition, ← sq, ← orderOf_dvd_iff_pow_eq_one,
    ← σ.lcm_cycleType, Multiset.lcm_dvd]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact Nat.le_of_dvd (by decide) (h x hx)
    · rw [Multiset.eq_of_mem_replicate hx]; decide
  · have hge : 2 ≤ x := Perm.two_le_of_mem_cycleType hx
    have hle : x ≤ 2 := h x (Multiset.mem_add.mpr (Or.inl hx))
    obtain rfl : x = 2 := by omega
    exact dvd_refl 2

/-- The partition $[2^k, 1^{n - 2k}] \vdash n$ for $2k \le n$. -/
def twoOnePartition (n k : ℕ) (hk : 2 * k ≤ n) : n.Partition :=
  Nat.Partition.ofSums n (Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1)
    (by simp; omega)

@[simp, grind =]
theorem twoOnePartition_parts (n k : ℕ) (hk : 2 * k ≤ n) :
    (twoOnePartition n k hk).parts =
      Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1 := by
  simp only [twoOnePartition, Nat.Partition.ofSums_parts]
  refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
  rw [Multiset.mem_add] at hx
  rcases hx with hx | hx
  · rw [Multiset.eq_of_mem_replicate hx]; decide
  · rw [Multiset.eq_of_mem_replicate hx]; decide

/-- `twoOnePartition n k hk` has type $[2^*, 1^*]$. -/
theorem isTwoOnePartition_twoOnePartition (n k : ℕ) (hk : 2 * k ≤ n) :
    isTwoOnePartition (twoOnePartition n k hk) := by
  rw [isTwoOnePartition_iff, twoOnePartition_parts]
  intro x hx
  rw [Multiset.mem_add] at hx
  rcases hx with hx | hx
  · rw [Multiset.eq_of_mem_replicate hx]
  · rw [Multiset.eq_of_mem_replicate hx]; decide

/-- Every partition $\mu \vdash n$ of type $[2^*, 1^*]$ has the form `twoOnePartition n k hk`
with $k = m_2(\mu)$. -/
theorem exists_eq_twoOnePartition_of_isTwoOnePartition {n : ℕ} {μ : n.Partition}
    (hμ : isTwoOnePartition μ) :
    ∃ (k : ℕ) (hk : 2 * k ≤ n), μ = twoOnePartition n k hk := by
  let k := μ.parts.count 2
  have hparts : μ.parts = Multiset.replicate k 2 + Multiset.replicate (μ.parts.count 1) 1 := by
    apply Multiset.ext.mpr
    intro m
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    rcases m with _ | _ | _ | m
    · simp
    · simp
    · simp [k]
    · simp only [Nat.reduceEqDiff, ↓reduceIte, add_zero]
      exact Multiset.count_eq_zero.mpr fun hm ↦ by have := hμ _ hm; omega
  have hsum : 2 * k + μ.parts.count 1 = n := by
    have hs := μ.parts_sum
    rw [hparts, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at hs
    simpa [mul_comm] using hs
  refine ⟨k, by omega, Nat.Partition.ext ?_⟩
  rw [twoOnePartition_parts, hparts]
  congr 2
  omega

/-- Two `twoOnePartition`s of $n$ are equal iff their numbers of $2$-cycles coincide. -/
@[simp, grind =]
theorem twoOnePartition_inj {n k₁ k₂ : ℕ} {hk₁ : 2 * k₁ ≤ n} {hk₂ : 2 * k₂ ≤ n} :
    twoOnePartition n k₁ hk₁ = twoOnePartition n k₂ hk₂ ↔ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hc := congrArg (fun p : n.Partition ↦ p.parts.count 2) h
  simpa [twoOnePartition_parts, Multiset.count_replicate] using hc

/-- Centralizer order $z_{[2^k, 1^{n - 2k}]} = 2^k k! (n - 2k)!$. -/
theorem zPart_twoOnePartition (n k : ℕ) (hk : 2 * k ≤ n) :
    TauCeti.zPart (twoOnePartition n k hk) = 2 ^ k * k ! * (n - 2 * k)! := by
  have hsub : (twoOnePartition n k hk).parts.toFinset ⊆ ({1, 2} : Finset ℕ) := by
    intro x hx
    rw [Multiset.mem_toFinset, twoOnePartition_parts, Multiset.mem_add] at hx
    rcases hx with hx | hx
    · rw [Multiset.eq_of_mem_replicate hx]; simp
    · rw [Multiset.eq_of_mem_replicate hx]; simp
  rw [TauCeti.zPart_eq_prod_of_subset _ hsub, Finset.prod_pair (by decide),
    twoOnePartition_parts]
  simp [Multiset.count_replicate, mul_comm]

/-- Conjugacy-class size $\lvert \mathcal{C}_{[2^k, 1^{n - 2k}]} \rvert =
\frac{n!}{2^k k! (n - 2k)!}$. -/
theorem classSize_twoOnePartition (n k : ℕ) (hk : 2 * k ≤ n) :
    classSize (twoOnePartition n k hk) = n ! / (2 ^ k * k ! * (n - 2 * k)!) := by
  rw [classSize_eq_div_zPart, zPart_twoOnePartition]

end Papers.arxiv_2406_17613

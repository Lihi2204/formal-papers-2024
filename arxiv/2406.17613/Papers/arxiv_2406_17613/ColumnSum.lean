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

public import PaperLib.RepresentationTheory.SymmetricGroup.CharacterBounds
public import Papers.arxiv_2406_17613.Defs
public import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Normalized Central Characters and the Column-Sum Identity

This module formalizes Section 2.3 and the character-theoretic proof of
Proposition 1 in Appendix A of `arXiv:2406.17613v1` under standard
Lean axioms on canonical shared carriers (`TauCeti.spechtModuleℂ`, `TauCeti.spechtChar`,
`TauCeti.spechtCharValue`, `TauCeti.normalizedSpechtChar`, and
`TauCeti.Representation.centralCharacter`):

1. **Linear extension of Specht characters and central character factorization**:
   `spechtAlgChar` ($\chi^R : k[S_n] \to k$), agreement with the complex trace on
   `TauCeti.spechtModuleℂ`, central factorization
   $\chi^R(A B) = \frac{1}{d_R} \chi^R(A) \chi^R(B)$ (`spechtAlgChar_mul_center`), and the
   Appendix A normalization identity
   $\frac{d_R}{n!} \sum_{\mu \vdash n} \frac{1}{\lvert \mathcal{C}_\mu \rvert}
   \chi^R(T_\mu T_\mu) = 1$ (`sum_inv_classSize_mul_spechtAlgChar_sq`).
2. **Normalized central characters, integrality, and the eigenrow equation**:
   `normalizedCentralChar` ($\widehat{\chi}^R(T_\lambda) = \lvert \mathcal{C}_\lambda \rvert
   \chi^R_\lambda / d_R \in \mathbb{Q}$), bridges to `TauCeti.normalizedSpechtChar` over
   $\mathbb{R}$ and `TauCeti.Representation.centralCharacter` over $\mathbb{C}$, integrality in
   $\mathbb{Z}$ (`isIntegral_normalizedCentralChar`), and the matrix eigenvalue/eigenrow equation
   for `classMultiplicationMatrix` (`classMultiplicationMatrix_vecMul_normalizedCentralChar`).
3. **Column sums of normalized central characters**:
   `columnSum` ($G_\lambda = \sum_{R \vdash n} \widehat{\chi}^R(T_\lambda)$), `columnSumNat`
   ($\sum_{\mu \vdash n} C_{\mu \lambda}^{\;\;\;\mu}$), the column-sum identity
   `columnSum_eq_sum_classStructureConstant`, and its specialization at $[1^n]$ to the partition
   number $p(n)$ (`columnSumNat_ones`, `columnSum_ones`).

## Main declarations

- `Papers.arxiv_2406_17613.spechtAlgChar`,
  `Papers.arxiv_2406_17613.spechtAlgChar_mul_center`,
  `Papers.arxiv_2406_17613.sum_inv_classSize_mul_spechtAlgChar_sq`.
- `Papers.arxiv_2406_17613.normalizedCentralChar`,
  `Papers.arxiv_2406_17613.isIntegral_normalizedCentralChar`,
  `Papers.arxiv_2406_17613.sum_classStructureConstant_mul_normalizedCentralChar`,
  `Papers.arxiv_2406_17613.classMultiplicationMatrix_vecMul_normalizedCentralChar`.
- `Papers.arxiv_2406_17613.columnSum`,
  `Papers.arxiv_2406_17613.columnSumNat`,
  `Papers.arxiv_2406_17613.columnSum_eq_sum_classStructureConstant`,
  `Papers.arxiv_2406_17613.columnSumNat_ones`,
  `Papers.arxiv_2406_17613.columnSum_ones`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`):
  - Section 2.2, line 442 (eigenvalues of $(C_\mu)_\nu^\lambda$):
    `sum_classStructureConstant_mul_normalizedCentralChar`,
    `classMultiplicationMatrix_vecMul_normalizedCentralChar`.
  - Section 2.3, Proposition 1 (`\label{columnsum}`, `\eqref{sumC=sumR}`) and Section 3.1, line 572
    ($\lambda = [1^n]$):
    `normalizedCentralChar`, `columnSum`, `columnSumNat`,
    `columnSum_eq_sum_classStructureConstant`, `columnSumNat_ones`, `columnSum_ones`.
  - Appendix A (`\label{app:proofcolumnsum}`, `\eqref{chiAB0}`, `\eqref{app:sumC3}`, and Lemma 5 at
    lines 3182–3188):
    `spechtAlgChar`, `spechtAlgChar_mul_center`, `sum_inv_classSize_mul_spechtAlgChar_sq`.

## Formalization Notes

None in this module (see `Papers.arxiv_2406_17613.Defs` and `README.md#formalization-notes`
for the Appendix A `\eqref{craising}` denominator note).
-/

@[expose] public section

namespace Papers.arxiv_2406_17613

open Equiv Module
open scoped BigOperators MonoidAlgebra Nat

/-! ### 1. Linear Extension of Specht Characters and Central Factorization -/

/-- Linear extension of the integer Specht character $\chi^R$ to the group algebra $k[S_n]$. -/
noncomputable def spechtAlgChar (k : Type*) [CommRing k] {n : ℕ} (R : n.Partition) :
    MonoidAlgebra k (Perm (Fin n)) →ₗ[k] k where
  toFun a := ∑ σ : Perm (Fin n), a.coeff σ * (TauCeti.spechtChar R σ : k)
  map_add' a b := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ add_mul (a.coeff σ) (b.coeff σ) _
  map_smul' c a := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (c • a).coeff σ * _ = _
    simp [smul_eq_mul, mul_assoc]

theorem spechtAlgChar_apply (k : Type*) [CommRing k] {n : ℕ} (R : n.Partition)
    (a : MonoidAlgebra k (Perm (Fin n))) :
    spechtAlgChar k R a = ∑ σ : Perm (Fin n), a.coeff σ * (TauCeti.spechtChar R σ : k) := rfl

/-- Evaluation of `spechtAlgChar` on a basis permutation $\sigma \in S_n$. -/
theorem spechtAlgChar_of (k : Type*) [CommRing k] {n : ℕ} (R : n.Partition)
    (σ : Perm (Fin n)) :
    spechtAlgChar k R (MonoidAlgebra.of k (Perm (Fin n)) σ) = (TauCeti.spechtChar R σ : k) := by
  rw [spechtAlgChar_apply]
  rw [Finset.sum_eq_single σ]
  · simp [MonoidAlgebra.of_apply]
  · intro τ _ hτ
    simp [MonoidAlgebra.of_apply, hτ.symm]
  · simp

/-- Over $\mathbb{C}$, `spechtAlgChar ℂ R` agrees with the trace of the complex Specht
representation `Representation.asAlgebraHom (TauCeti.spechtModuleℂ R).ρ`. -/
theorem spechtAlgChar_complex_eq_trace {n : ℕ} (R : n.Partition)
    (a : MonoidAlgebra ℂ (Perm (Fin n))) :
    spechtAlgChar ℂ R a =
      LinearMap.trace ℂ (TauCeti.spechtModuleℂ R)
        (Representation.asAlgebraHom (TauCeti.spechtModuleℂ R).ρ a) := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    rw [spechtAlgChar_of, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
    exact (TauCeti.character_spechtModuleℂ_intCast R σ).symm
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, map_smul, hx]

/-- Value of `spechtAlgChar` on the central class sum $T_\lambda$:
$\chi^R(T_\lambda) = \lvert \mathcal{C}_\lambda \rvert \chi^R_\lambda$. -/
@[simp, grind =]
theorem spechtAlgChar_centralClassSum (k : Type*) [CommRing k] {n : ℕ} (R lam : n.Partition) :
    spechtAlgChar k R (centralClassSum k lam) =
      (classSize lam : k) * (TauCeti.spechtCharValue R lam : k) := by
  rw [centralClassSum_def, TauCeti.classSum_eq_sum, map_sum]
  have hconst : ∀ x : (conjClassOfPartition lam).carrier,
      spechtAlgChar k R (MonoidAlgebra.of k (Perm (Fin n)) x.1) =
        (TauCeti.spechtCharValue R lam : k) := fun x ↦ by
    rw [spechtAlgChar_of, TauCeti.spechtCharValue_eq_spechtChar R lam
      (ConjClasses.mem_carrier_iff_mk_eq.mp x.2)]
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, ← classSize_def]

scoped instance instIsIrreducibleSpechtModuleℂ {n : ℕ} (R : n.Partition) :
    Representation.IsIrreducible (TauCeti.spechtModuleℂ R).ρ :=
  FDRep.isIrreducible_of_simple (TauCeti.spechtModuleℂ R)

/-- Central character factorization $\chi^R(A B) = \frac{1}{d_R} \chi^R(A) \chi^R(B)$ for any
$A \in \mathbb{C}[S_n]$ and $B \in \mathcal{Z}(\mathbb{C}[S_n])$. -/
theorem spechtAlgChar_mul_center {n : ℕ} (R : n.Partition)
    (A : MonoidAlgebra ℂ (Perm (Fin n)))
    (B : Subalgebra.center ℂ (MonoidAlgebra ℂ (Perm (Fin n)))) :
    spechtAlgChar ℂ R (A * B.1) =
      (1 / (TauCeti.spechtChar R 1 : ℂ)) * spechtAlgChar ℂ R A * spechtAlgChar ℂ R B.1 := by
  have hd : (TauCeti.spechtChar R 1 : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (TauCeti.spechtChar_one_pos R).ne'
  have hdeg : (finrank ℂ (TauCeti.spechtModuleℂ R) : ℂ) = (TauCeti.spechtChar R 1 : ℂ) := by
    rw [TauCeti.finrank_spechtModuleℂ, TauCeti.spechtChar_one]; norm_cast
  rw [spechtAlgChar_complex_eq_trace, spechtAlgChar_complex_eq_trace,
    spechtAlgChar_complex_eq_trace, map_mul,
    TauCeti.Representation.asAlgebraHom_center (TauCeti.spechtModuleℂ R).ρ B,
    Algebra.mul_smul_comm, ← Module.End.one_eq_id, mul_one, map_smul, map_smul,
    Module.End.one_eq_id, LinearMap.trace_id, smul_eq_mul, smul_eq_mul, hdeg]
  field_simp

/-- Class-sum orthogonality normalization identity
$\frac{d_R}{n!} \sum_{\mu \vdash n} \frac{1}{\lvert \mathcal{C}_\mu \rvert}
\chi^R(T_\mu T_\mu) = 1$ for every irreducible representation $R \vdash n$. -/
theorem sum_inv_classSize_mul_spechtAlgChar_sq {n : ℕ} (R : n.Partition) :
    ((TauCeti.spechtChar R 1 : ℂ) / (n ! : ℂ)) *
        ∑ μ : n.Partition,
          (1 / (classSize μ : ℂ)) *
            spechtAlgChar ℂ R (centralClassSum ℂ μ * centralClassSum ℂ μ) = 1 := by
  have hd : (TauCeti.spechtChar R 1 : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (TauCeti.spechtChar_one_pos R).ne'
  have hsum :
      ∑ μ : n.Partition,
          (1 / (classSize μ : ℂ)) *
            spechtAlgChar ℂ R (centralClassSum ℂ μ * centralClassSum ℂ μ) =
        (1 / (TauCeti.spechtChar R 1 : ℂ)) *
          ∑ μ : n.Partition,
            (classSize μ : ℂ) * (TauCeti.spechtCharValue R μ : ℂ) *
              (TauCeti.spechtCharValue R μ : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hcs : (classSize μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos μ).ne'
    have hmul := spechtAlgChar_mul_center R (centralClassSum ℂ μ) (centralClassSumCenter ℂ μ)
    rw [coe_centralClassSumCenter, spechtAlgChar_centralClassSum] at hmul
    rw [hmul]
    field_simp
  rw [hsum]
  have horth := TauCeti.symmetricCharacterTable_row_orthogonality R R
  simp only [↓reduceIte, TauCeti.symmetricCharacterTable_apply, ← classSize_eq_div_zPart] at horth
  have horthℂ := congrArg (Int.cast : ℤ → ℂ) horth
  push_cast at horthℂ
  rw [horthℂ]
  have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  field_simp

/-! ### 2. Normalized Central Characters, Integrality, and Eigenvalue Equation -/

/-- The **normalized central character**
$\widehat{\chi}^R(T_\lambda) = \frac{\chi^R(T_\lambda)}{d_R} =
\frac{\lvert \mathcal{C}_\lambda \rvert \chi^R_\lambda}{d_R}$ for an irreducible representation
$R \vdash n$ and conjugacy class $\lambda \vdash n$. -/
noncomputable def normalizedCentralChar {n : ℕ} (R lam : n.Partition) : ℚ :=
  (classSize lam : ℚ) * (TauCeti.spechtCharValue R lam : ℚ) / (TauCeti.spechtChar R 1 : ℚ)

theorem normalizedCentralChar_def {n : ℕ} (R lam : n.Partition) :
    normalizedCentralChar R lam =
      (classSize lam : ℚ) * (TauCeti.spechtCharValue R lam : ℚ) / (TauCeti.spechtChar R 1 : ℚ) :=
  rfl

/-- Expressing `normalizedCentralChar` via `spechtAlgChar ℚ R (centralClassSum ℚ lam) / d_R`. -/
theorem normalizedCentralChar_eq_spechtAlgChar_div {n : ℕ} (R lam : n.Partition) :
    normalizedCentralChar R lam =
      spechtAlgChar ℚ R (centralClassSum ℚ lam) / (TauCeti.spechtChar R 1 : ℚ) := by
  rw [normalizedCentralChar_def, spechtAlgChar_centralClassSum]

/-- At $[1^n]$, $\widehat{\chi}^R(T_{[1^n]}) = 1$ for every $R \vdash n$. -/
@[simp, grind =]
theorem normalizedCentralChar_ones {n : ℕ} (R : n.Partition) :
    normalizedCentralChar R (TauCeti.Nat.Partition.ones n) = 1 := by
  have hd : (TauCeti.spechtChar R 1 : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (TauCeti.spechtChar_one_pos R).ne'
  rw [normalizedCentralChar_def, classSize_ones, Nat.cast_one, one_mul,
    TauCeti.spechtCharValue_eq_spechtChar R _ (conjClassOfPartition_ones n).symm, div_self hd]

/-- Bridge to `TauCeti.normalizedSpechtChar` over $\mathbb{R}$ at any representative
$\sigma \in \mathcal{C}_\lambda$:
$\widehat{\chi}^R(T_\lambda) = \lvert \mathcal{C}_\lambda \rvert \widehat{\chi}^R(\sigma)$. -/
theorem cast_real_normalizedCentralChar_eq {n : ℕ} (R lam : n.Partition) {σ : Perm (Fin n)}
    (hσ : σ ∈ (conjClassOfPartition lam).carrier) :
    (normalizedCentralChar R lam : ℝ) =
      (classSize lam : ℝ) * TauCeti.normalizedSpechtChar R σ := by
  rw [normalizedCentralChar_def, TauCeti.normalizedSpechtChar_def,
    TauCeti.spechtCharValue_eq_spechtChar R lam (ConjClasses.mem_carrier_iff_mk_eq.mp hσ)]
  push_cast
  ring

/-- Bridge to `TauCeti.Representation.centralCharacter` on $\mathcal{Z}(\mathbb{C}[S_n])$. -/
theorem cast_complex_normalizedCentralChar_eq {n : ℕ} (R lam : n.Partition) :
    (normalizedCentralChar R lam : ℂ) =
      TauCeti.Representation.centralCharacter (TauCeti.spechtModuleℂ R).ρ
        (centralClassSumCenter ℂ lam) := by
  obtain ⟨σ, hσ⟩ := ConjClasses.exists_rep (conjClassOfPartition lam)
  have hc1 : Representation.character (TauCeti.spechtModuleℂ R).ρ 1 =
      (TauCeti.spechtChar R 1 : ℂ) := TauCeti.character_spechtModuleℂ_intCast R 1
  have hcσ : Representation.character (TauCeti.spechtModuleℂ R).ρ σ =
      (TauCeti.spechtChar R σ : ℂ) := TauCeti.character_spechtModuleℂ_intCast R σ
  have hd1 : Representation.character (TauCeti.spechtModuleℂ R).ρ 1 ≠ 0 := by
    rw [hc1]
    exact Int.cast_ne_zero.mpr (TauCeti.spechtChar_one_pos R).ne'
  rw [centralClassSumCenter_def,
    TauCeti.Representation.centralCharacter_classSumCenter (TauCeti.spechtModuleℂ R).ρ hσ hd1,
    ← classSize_def, normalizedCentralChar_def,
    TauCeti.spechtCharValue_eq_spechtChar R lam hσ, hcσ, hc1]
  push_cast
  rfl

/-- Every normalized central character $\widehat{\chi}^R(T_\lambda) \in \mathbb{Q}$ is an
integer. -/
theorem isIntegral_normalizedCentralChar {n : ℕ} (R lam : n.Partition) :
    ∃ z : ℤ, (z : ℚ) = normalizedCentralChar R lam := by
  have hintℂ : IsIntegral ℤ (normalizedCentralChar R lam : ℂ) := by
    rw [cast_complex_normalizedCentralChar_eq]
    exact TauCeti.Representation.isIntegral_centralCharacter_classSumCenter
      (TauCeti.spechtModuleℂ R).ρ (conjClassOfPartition lam)
  have hintℚ : IsIntegral ℤ (normalizedCentralChar R lam) := by
    have heq : algebraMap ℚ ℂ (normalizedCentralChar R lam) = (normalizedCentralChar R lam : ℂ) :=
      eq_ratCast (algebraMap ℚ ℂ) _
    rw [← heq] at hintℂ
    exact isIntegral_algebraMap_iff.mp hintℂ
  exact IsIntegrallyClosed.isIntegral_iff.mp hintℚ

/-- Multiplicative eigenrow identity for normalized central characters:
$\sum_{\lambda \vdash n} C_{\mu \nu}^{\;\;\;\lambda} \widehat{\chi}^R(T_\lambda) =
\widehat{\chi}^R(T_\mu) \widehat{\chi}^R(T_\nu)$. -/
theorem sum_classStructureConstant_mul_normalizedCentralChar {n : ℕ} (R μ ν : n.Partition) :
    ∑ lam : n.Partition, (classStructureConstant μ ν lam : ℚ) * normalizedCentralChar R lam =
      normalizedCentralChar R μ * normalizedCentralChar R ν := by
  refine Rat.cast_injective (α := ℂ) ?_
  push_cast
  simp_rw [cast_complex_normalizedCentralChar_eq]
  rw [← map_mul, centralClassSumCenter_mul, map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Matrix eigenrow equation for `classMultiplicationMatrix μ` over $\mathbb{Q}$: the nonzero
vector $\lambda \mapsto \widehat{\chi}^R(T_\lambda)$ (having entry $1$ at $[1^n]$) is a left
eigenvector of `classMultiplicationMatrix μ` with eigenvalue $\widehat{\chi}^R(T_\mu)$. -/
theorem classMultiplicationMatrix_vecMul_normalizedCentralChar {n : ℕ} (R μ : n.Partition) :
    Matrix.vecMul (normalizedCentralChar R) ((classMultiplicationMatrix μ).map (Nat.cast : ℕ → ℚ)) =
      normalizedCentralChar R μ • normalizedCentralChar R ∧
      normalizedCentralChar R (TauCeti.Nat.Partition.ones n) = 1 := by
  refine ⟨funext fun ν ↦ ?_, normalizedCentralChar_ones R⟩
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, classMultiplicationMatrix_apply,
    Pi.smul_apply, smul_eq_mul]
  calc ∑ lam : n.Partition, normalizedCentralChar R lam * (classStructureConstant μ ν lam : ℚ)
    _ = ∑ lam : n.Partition, (classStructureConstant μ ν lam : ℚ) * normalizedCentralChar R lam :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ = normalizedCentralChar R μ * normalizedCentralChar R ν :=
        sum_classStructureConstant_mul_normalizedCentralChar R μ ν

/-! ### 3. Column Sums of Normalized Central Characters -/

/-- The **column sum of normalized central characters**
$G_\lambda := \sum_{R \vdash n} \widehat{\chi}^R(T_\lambda) \in \mathbb{Q}$. -/
noncomputable def columnSum {n : ℕ} (lam : n.Partition) : ℚ :=
  ∑ R : n.Partition, normalizedCentralChar R lam

theorem columnSum_def {n : ℕ} (lam : n.Partition) :
    columnSum lam = ∑ R : n.Partition, normalizedCentralChar R lam := rfl

/-- The natural-number sum of diagonal structure constants
$\sum_{\mu \vdash n} C_{\mu \lambda}^{\;\;\;\mu} \in \mathbb{N}$. -/
noncomputable def columnSumNat {n : ℕ} (lam : n.Partition) : ℕ :=
  ∑ μ : n.Partition, classStructureConstant μ lam μ

theorem columnSumNat_def {n : ℕ} (lam : n.Partition) :
    columnSumNat lam = ∑ μ : n.Partition, classStructureConstant μ lam μ := rfl

/-- For every $\lambda \vdash n$, the column sum of normalized central characters equals the sum of
diagonal class-algebra structure constants:
$\sum_{R \vdash n} \widehat{\chi}^R(T_\lambda) =
\sum_{\mu \vdash n} C_{\mu \lambda}^{\;\;\;\mu}$. -/
theorem columnSum_eq_sum_classStructureConstant {n : ℕ} (lam : n.Partition) :
    columnSum lam = ∑ μ : n.Partition, (classStructureConstant μ lam μ : ℚ) := by
  refine Rat.cast_injective (α := ℂ) ?_
  rw [columnSum_def]
  push_cast
  have hrhs :
      (∑ μ : n.Partition, (classStructureConstant μ lam μ : ℂ)) =
        ∑ R : n.Partition,
          (((TauCeti.spechtChar R 1 : ℂ) / (n ! : ℂ)) *
            ∑ μ : n.Partition,
              (1 / (classSize μ : ℂ)) *
                spechtAlgChar ℂ R (centralClassSum ℂ μ * centralClassSum ℂ μ)) *
            (normalizedCentralChar R lam : ℂ) := by
    have hstep1 : ∀ μ : n.Partition,
        (classStructureConstant μ lam μ : ℂ) =
          (1 / (classSize μ : ℂ)) *
            groupAlgebraDelta
              (centralClassSum ℂ μ * centralClassSum ℂ μ * centralClassSum ℂ lam) := fun μ ↦ by
      have hcs : (classSize μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (classSize_pos μ).ne'
      have hcent := Subalgebra.mem_center_iff.mp (centralClassSumCenter ℂ lam).2
        (centralClassSum ℂ μ)
      rw [coe_centralClassSumCenter] at hcent
      have hcomm : centralClassSum ℂ μ * centralClassSum ℂ μ * centralClassSum ℂ lam =
          centralClassSum ℂ μ * centralClassSum ℂ lam * centralClassSum ℂ μ := by
        conv_lhs => rw [mul_assoc, hcent, ← mul_assoc]
      rw [hcomm, groupAlgebraDelta_triple_centralClassSum]
      field_simp
    have hdelta_alg : ∀ a : MonoidAlgebra ℂ (Perm (Fin n)),
        groupAlgebraDelta a =
          ∑ R : n.Partition, ((TauCeti.spechtChar R 1 : ℂ) / (n ! : ℂ)) * spechtAlgChar ℂ R a := by
      intro a
      induction a using MonoidAlgebra.induction_on with
      | of σ =>
        have hq := congrArg (Rat.cast : ℚ → ℂ) (groupAlgebraDelta_of_eq_sum_spechtChar σ)
        rw [groupAlgebraDelta_of] at hq
        rw [groupAlgebraDelta_of]
        push_cast at hq
        by_cases hσ : σ = 1 <;> simp only [hσ, ↓reduceIte, Rat.cast_one, Rat.cast_zero] at hq ⊢ <;>
          rw [hq] <;> refine Finset.sum_congr rfl fun R _ ↦ by rw [spechtAlgChar_of]
      | add x y hx hy =>
        rw [groupAlgebraDelta_add, hx, hy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun R _ ↦ by rw [map_add, mul_add]
      | smul c x hx =>
        rw [groupAlgebraDelta_smul, hx, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R _ ↦ by rw [map_smul, smul_eq_mul]; ring
    simp_rw [hstep1, hdelta_alg, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hfac := spechtAlgChar_mul_center R
      (centralClassSum ℂ μ * centralClassSum ℂ μ) (centralClassSumCenter ℂ lam)
    rw [coe_centralClassSumCenter, spechtAlgChar_centralClassSum] at hfac
    rw [hfac, normalizedCentralChar_def]
    push_cast
    ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [sum_inv_classSize_mul_spechtAlgChar_sq R, one_mul]

/-- `columnSumNat` casts directly to `columnSum`. -/
@[simp, grind =]
theorem cast_columnSumNat {n : ℕ} (lam : n.Partition) :
    (columnSumNat lam : ℚ) = columnSum lam := by
  rw [columnSum_eq_sum_classStructureConstant, columnSumNat_def, Nat.cast_sum]

/-- Real-valued column-sum identity matching `TauCeti.normalizedSpechtChar`. -/
theorem sum_real_normalizedSpechtChar_eq_columnSumNat {n : ℕ} (lam : n.Partition)
    {σ : Perm (Fin n)} (hσ : σ ∈ (conjClassOfPartition lam).carrier) :
    (∑ R : n.Partition, (classSize lam : ℝ) * TauCeti.normalizedSpechtChar R σ) =
      (columnSumNat lam : ℝ) := by
  simp_rw [← cast_real_normalizedCentralChar_eq _ lam hσ]
  rw [← Rat.cast_sum, ← columnSum_def, ← cast_columnSumNat, Rat.cast_natCast]

/-- Evaluating the column sum at $\lambda = [1^n]$ yields the partition number $p(n)$. -/
@[simp, grind =]
theorem columnSumNat_ones (n : ℕ) :
    columnSumNat (TauCeti.Nat.Partition.ones n) = Fintype.card n.Partition := by
  rw [columnSumNat_def]
  simp

/-- Rational form of the $[1^n]$ column-sum identity: $\sum_{R \vdash n}
\widehat{\chi}^R(T_{[1^n]}) = p(n)$. -/
@[simp, grind =]
theorem columnSum_ones (n : ℕ) :
    columnSum (TauCeti.Nat.Partition.ones n) = (Fintype.card n.Partition : ℚ) := by
  rw [← cast_columnSumNat, columnSumNat_ones]

end Papers.arxiv_2406_17613

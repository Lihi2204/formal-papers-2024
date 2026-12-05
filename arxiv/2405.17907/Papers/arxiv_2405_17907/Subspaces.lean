module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Biunits of ternary algebra
   of hypermatrices", arXiv:2405.17907v1, https://arxiv.org/abs/2405.17907v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17907.TensorInvariants
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.LinearMap.Star
public import Mathlib.RepresentationTheory.Irreducible

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Spectral Projections and $\mathrm{SO}(3)$ Weight Subspaces on $\mathfrak{T}^3$

Formalizes the cyclic substitution decomposition, $\mathrm{SO}(3)$-invariant weight subspaces,
internal direct-sum decompositions, and antilinear conjugation between $\mathfrak{T}^{3,q}_2$
and $\mathfrak{T}^{3,\bar q}_2$:

* **Cyclic substitution and spectral projections**: `substCyclic`, orthogonal projections
  `projOne`, `projQ`, `projQConj`, and `DirectSum.IsInternal` eigenspace decomposition.
* **Weight subspaces and decompositions**: `IsTotallySymm`, `IsWeightOneTensor` ($\dim = 9$),
  `IsSingleVectorWeightOne` ($\dim = 3$), subrepresentations `subspaceW0`, `subspaceW1`,
  `subspaceW1Single`, `subspaceTraceless`, `subspaceW2`, `subspaceW3`, `subspaceW2Q`,
  `subspaceW2QConj`, mutual orthogonalities, `DirectSum.IsInternal weightSubspace`, splitting of
  `subspaceW2` into `subspaceW2Q ⊕ subspaceW2QConj`, and `conjW2QEquivW2QConj`.

## Source correspondence

* `Abramov_hypermatrices.tex`:
  - Invariants and irreducible representations (weight decomposition, cyclic substitution operator,
    spectral projections, $q$-cyclic and $\bar q$-cyclic traceless subspaces, conjugation)

## Formalization Notes

* For the weight-$1$ subspace $\mathfrak{T}^3_1$, the source writes the single-vector ansatz
  $T_{ijk} = \delta_{ij} T_k + \delta_{ik} T_j + \delta_{jk} T_i$ (`IsSingleVectorWeightOne`,
  $\dim = 3$), which does not complement `subspaceTraceless` ($\delta_{ij} \delta_{k,0}$ lies
  outside their sum). The $9$-dimensional weight-$1$ subspace is `IsWeightOneTensor`
  ($\delta_{ij} u_k + \delta_{ik} v_j + \delta_{jk} w_i$).
-/

@[expose] public section

namespace Papers.arxiv_2405_17907

open scoped BigOperators Matrix DirectSum

/-! ### 1. Cyclic Substitution Operator and Spectral Projections -/

section CyclicAndProjections

private lemma sum3RotRight {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ j : α, ∑ k : α, ∑ i : α, f i j k := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma sum3RotLeft {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ k : α, ∑ i : α, ∑ j : α, f i j k := by
  rw [sum3RotRight f, sum3RotRight (fun j k i ↦ f i j k)]
private lemma sum3Swap12 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ j : α, ∑ i : α, ∑ k : α, f i j k :=
  Finset.sum_comm
private lemma sum3Swap23 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ i : α, ∑ k : α, ∑ j : α, f i j k :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma sum3Swap13 {α M : Type*} [Fintype α] [AddCommMonoid M] (f : α → α → α → M) :
    (∑ i : α, ∑ j : α, ∑ k : α, f i j k) = ∑ k : α, ∑ j : α, ∑ i : α, f i j k := by
  rw [sum3Swap12 f, sum3Swap23 (fun j i k ↦ f i j k), sum3Swap12 (fun j k i ↦ f i j k)]
private lemma qRoot_mul_qRoot : qRoot * qRoot = qConj := by rw [← pow_two, qRoot_sq_eq_qConj]
private lemma qConj_mul_qConj : qConj * qConj = qRoot := by rw [← pow_two, qConj_sq_eq_qRoot]

/-- Cyclic index-substitution operator $\mathtt{L}_\varsigma(T)_{ijk} = T_{jki}$ on `T3`. -/
def substCyclic : T3 →ₗ[ℂ] T3 where
  toFun T m := entry T (m 1) (m 2) (m 0)
  map_add' _ _ := by funext m; simp [entry_add]
  map_smul' _ _ := by funext m; simp [entry_smul]

theorem substCyclic_def (T : T3) (m : Fin 3 → Fin 3) :
    substCyclic T m = entry T (m 1) (m 2) (m 0) := rfl
@[simp, grind =] theorem substCyclic_apply (T : T3) (i j k : Fin 3) :
    entry (substCyclic T) i j k = entry T j k i := by
  rw [entry_def, substCyclic_def, triIdx_zero, triIdx_one, triIdx_two]
@[simp] theorem substCyclic_pow_three (T : T3) :
    substCyclic (substCyclic (substCyclic T)) = T := hypermatrix3_ext fun _ _ _ ↦ by simp
theorem substCyclic_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    substCyclic (so3TensorRep g T) = so3TensorRep g (substCyclic T) := by
  apply hypermatrix3_ext; intro p r s; simp only [substCyclic_apply, so3TensorRep_entry]
  rw [sum3RotLeft]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
theorem IsTraceless.substCyclic {T : T3} (h : IsTraceless T) : IsTraceless (substCyclic T) := by
  rw [isTraceless_iff] at h ⊢
  refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;> simp only [substCyclic_apply]
  exacts [h.2.1 k, h.2.2 j, h.1 i]
theorem hermMetric_substCyclic (T U : T3) :
    hermMetric (substCyclic T) (substCyclic U) = hermMetric T U := by
  simp only [hermMetric_def, substCyclic_apply]
  exact (sum3RotLeft fun i j k ↦ entry T i j k * starRingEnd ℂ (entry U i j k)).symm
theorem hermMetric_substCyclic_left (T U : T3) :
    hermMetric (substCyclic T) U = hermMetric T (substCyclic (substCyclic U)) := by
  conv_lhs => rw [← substCyclic_pow_three U]
  exact hermMetric_substCyclic T _

/-- Spectral projection $\xi_1 = \tfrac{1}{3}(\mathrm{Id} + \mathtt{L}_\varsigma +
\mathtt{L}_\varsigma^2)$ onto the eigenvalue-$1$ subspace of `substCyclic`. -/
noncomputable def projOne : T3 →ₗ[ℂ] T3 :=
  (1 / 3 : ℂ) • (LinearMap.id + substCyclic + substCyclic ∘ₗ substCyclic)
/-- Spectral projection $\xi_q = \tfrac{1}{3}(\mathrm{Id} + \bar q\,\mathtt{L}_\varsigma +
q\,\mathtt{L}_\varsigma^2)$ onto the eigenvalue-$q$ subspace of `substCyclic`. -/
noncomputable def projQ : T3 →ₗ[ℂ] T3 :=
  (1 / 3 : ℂ) • (LinearMap.id + qConj • substCyclic + qRoot • (substCyclic ∘ₗ substCyclic))
/-- Spectral projection $\xi_{\bar q} = \tfrac{1}{3}(\mathrm{Id} + q\,\mathtt{L}_\varsigma +
\bar q\,\mathtt{L}_\varsigma^2)$ onto the eigenvalue-$\bar q$ subspace of `substCyclic`. -/
noncomputable def projQConj : T3 →ₗ[ℂ] T3 :=
  (1 / 3 : ℂ) • (LinearMap.id + qRoot • substCyclic + qConj • (substCyclic ∘ₗ substCyclic))

theorem projOne_def :
    projOne = (1 / 3 : ℂ) • (LinearMap.id + substCyclic + substCyclic ∘ₗ substCyclic) := rfl
theorem projQ_def :
    projQ = (1 / 3 : ℂ) •
      (LinearMap.id + qConj • substCyclic + qRoot • (substCyclic ∘ₗ substCyclic)) := rfl
theorem projQConj_def :
    projQConj = (1 / 3 : ℂ) •
      (LinearMap.id + qRoot • substCyclic + qConj • (substCyclic ∘ₗ substCyclic)) := rfl
theorem projOne_apply (T : T3) :
    projOne T = (1 / 3 : ℂ) • (T + substCyclic T + substCyclic (substCyclic T)) := rfl
theorem projQ_apply (T : T3) :
    projQ T =
      (1 / 3 : ℂ) • (T + qConj • substCyclic T + qRoot • substCyclic (substCyclic T)) := rfl
theorem projQConj_apply (T : T3) :
    projQConj T =
      (1 / 3 : ℂ) • (T + qRoot • substCyclic T + qConj • substCyclic (substCyclic T)) := rfl
@[simp, grind =] theorem projOne_entry (T : T3) (i j k : Fin 3) :
    entry (projOne T) i j k = (1 / 3 : ℂ) * (entry T i j k + entry T j k i + entry T k i j) := by
  rw [projOne_apply, entry_smul, entry_add, entry_add, substCyclic_apply, substCyclic_apply,
    substCyclic_apply, smul_eq_mul]
@[simp, grind =] theorem projQ_entry (T : T3) (i j k : Fin 3) :
    entry (projQ T) i j k =
      (1 / 3 : ℂ) * (entry T i j k + qConj * entry T j k i + qRoot * entry T k i j) := by
  rw [projQ_apply, entry_smul, entry_add, entry_add, entry_smul, entry_smul,
    substCyclic_apply, substCyclic_apply, substCyclic_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
@[simp, grind =] theorem projQConj_entry (T : T3) (i j k : Fin 3) :
    entry (projQConj T) i j k =
      (1 / 3 : ℂ) * (entry T i j k + qRoot * entry T j k i + qConj * entry T k i j) := by
  rw [projQConj_apply, entry_smul, entry_add, entry_add, entry_smul, entry_smul,
    substCyclic_apply, substCyclic_apply, substCyclic_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]

theorem projOne_add_projQ_add_projQConj (T : T3) : projOne T + projQ T + projQConj T = T := by
  apply hypermatrix3_ext; intro i j k
  simp only [entry_add, projOne_entry, projQ_entry, projQConj_entry]
  linear_combination (1 / 3 : ℂ) * (entry T j k i + entry T k i j) * one_add_qRoot_add_qConj

private lemma substCyclic_projLin {a b : ℂ} (hab : a * b = 1) (hbb : b * b = a) (T : T3) :
    substCyclic ((1 / 3 : ℂ) • (T + b • substCyclic T + a • substCyclic (substCyclic T))) =
      a • ((1 / 3 : ℂ) • (T + b • substCyclic T + a • substCyclic (substCyclic T))) := by
  apply hypermatrix3_ext; intro i j k
  simp only [substCyclic_apply, entry_smul, entry_add, smul_eq_mul]
  calc (1 / 3 : ℂ) * (entry T j k i + b * entry T k i j + a * entry T i j k)
      = (1 / 3 : ℂ) * (a * b * entry T j k i + a * (b * b) * entry T k i j +
          a * entry T i j k) := by
        rw [hab, ← mul_assoc a b b, hab]; ring
    _ = a * ((1 / 3 : ℂ) * (entry T i j k + b * entry T j k i + a * entry T k i j)) := by
        rw [hbb]; ring

private lemma projLin_comm_substCyclic (a b : ℂ) (T : T3) :
    (1 / 3 : ℂ) • (substCyclic T + b • substCyclic (substCyclic T) +
        a • substCyclic (substCyclic (substCyclic T))) =
      substCyclic ((1 / 3 : ℂ) • (T + b • substCyclic T + a • substCyclic (substCyclic T))) := by
  apply hypermatrix3_ext; intro i j k
  simp only [substCyclic_apply, entry_smul, entry_add, smul_eq_mul]

@[simp] theorem substCyclic_projOne (T : T3) : substCyclic (projOne T) = projOne T :=
  hypermatrix3_ext fun _ _ _ ↦ by simp only [substCyclic_apply, projOne_entry]; ring
@[simp] theorem projOne_substCyclic (T : T3) : projOne (substCyclic T) = projOne T :=
  hypermatrix3_ext fun _ _ _ ↦ by simp only [projOne_entry, substCyclic_apply]; ring
@[simp] theorem substCyclic_projQ (T : T3) : substCyclic (projQ T) = qRoot • projQ T :=
  substCyclic_projLin qRoot_mul_qConj qConj_mul_qConj T
@[simp] theorem projQ_substCyclic (T : T3) : projQ (substCyclic T) = qRoot • projQ T := by
  rw [projQ_apply, projLin_comm_substCyclic]; exact substCyclic_projQ T
@[simp] theorem substCyclic_projQConj (T : T3) :
    substCyclic (projQConj T) = qConj • projQConj T :=
  substCyclic_projLin qConj_mul_qRoot qRoot_mul_qRoot T
@[simp] theorem projQConj_substCyclic (T : T3) :
    projQConj (substCyclic T) = qConj • projQConj T := by
  rw [projQConj_apply, projLin_comm_substCyclic]; exact substCyclic_projQConj T

private lemma projLin_apply_of_substCyclic {a b c : ℂ} {T : T3} (h : substCyclic T = c • T) :
    (1 / 3 : ℂ) • (T + a • substCyclic T + b • substCyclic (substCyclic T)) =
      ((1 / 3 : ℂ) * (1 + a * c + b * (c * c))) • T := by
  rw [h, map_smul, h, smul_smul]; module

@[simp] theorem projOne_projOne (T : T3) : projOne (projOne T) = projOne T := by
  rw [projOne_apply, substCyclic_projOne, substCyclic_projOne]; module
@[simp] theorem projQ_projQ (T : T3) : projQ (projQ T) = projQ T := by
  rw [projQ_apply, projLin_apply_of_substCyclic (substCyclic_projQ T), qConj_mul_qRoot,
    qRoot_mul_qRoot, qRoot_mul_qConj]; norm_num
@[simp] theorem projQConj_projQConj (T : T3) : projQConj (projQConj T) = projQConj T := by
  rw [projQConj_apply, projLin_apply_of_substCyclic (substCyclic_projQConj T), qRoot_mul_qConj,
    qConj_mul_qConj, qConj_mul_qRoot]; norm_num
@[simp] theorem projOne_projQ (T : T3) : projOne (projQ T) = 0 := by
  rw [projOne_apply, substCyclic_projQ, map_smul, substCyclic_projQ, smul_smul, qRoot_mul_qRoot,
    show (1 / 3 : ℂ) • (projQ T + qRoot • projQ T + qConj • projQ T) =
      ((1 / 3 : ℂ) * (1 + qRoot + qConj)) • projQ T by module,
    one_add_qRoot_add_qConj, mul_zero, zero_smul]
@[simp] theorem projOne_projQConj (T : T3) : projOne (projQConj T) = 0 := by
  rw [projOne_apply, substCyclic_projQConj, map_smul, substCyclic_projQConj, smul_smul,
    qConj_mul_qConj, show (1 / 3 : ℂ) • (projQConj T + qConj • projQConj T + qRoot • projQConj T) =
      ((1 / 3 : ℂ) * (1 + qRoot + qConj)) • projQConj T by module,
    one_add_qRoot_add_qConj, mul_zero, zero_smul]
@[simp] theorem projQ_projOne (T : T3) : projQ (projOne T) = 0 := by
  rw [projQ_apply, substCyclic_projOne, substCyclic_projOne,
    show (1 / 3 : ℂ) • (projOne T + qConj • projOne T + qRoot • projOne T) =
      ((1 / 3 : ℂ) * (1 + qRoot + qConj)) • projOne T by module,
    one_add_qRoot_add_qConj, mul_zero, zero_smul]
@[simp] theorem projQ_projQConj (T : T3) : projQ (projQConj T) = 0 := by
  rw [projQ_apply, projLin_apply_of_substCyclic (substCyclic_projQConj T), qConj_mul_qConj,
    qRoot_mul_qRoot, one_add_qRoot_add_qConj, mul_zero, zero_smul]
@[simp] theorem projQConj_projOne (T : T3) : projQConj (projOne T) = 0 := by
  rw [projQConj_apply, substCyclic_projOne, substCyclic_projOne,
    show (1 / 3 : ℂ) • (projOne T + qRoot • projOne T + qConj • projOne T) =
      ((1 / 3 : ℂ) * (1 + qRoot + qConj)) • projOne T by module,
    one_add_qRoot_add_qConj, mul_zero, zero_smul]
@[simp] theorem projQConj_projQ (T : T3) : projQConj (projQ T) = 0 := by
  rw [projQConj_apply, projLin_apply_of_substCyclic (substCyclic_projQ T), qRoot_mul_qRoot,
    qConj_mul_qConj, show (1 : ℂ) + qConj + qRoot = 1 + qRoot + qConj by ring,
    one_add_qRoot_add_qConj, mul_zero, zero_smul]

theorem projOne_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    projOne (so3TensorRep g T) = so3TensorRep g (projOne T) := by
  simp only [projOne_apply, substCyclic_so3TensorRep, map_smul, map_add]
theorem projQ_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    projQ (so3TensorRep g T) = so3TensorRep g (projQ T) := by
  simp only [projQ_apply, substCyclic_so3TensorRep, map_smul, map_add]
theorem projQConj_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    projQConj (so3TensorRep g T) = so3TensorRep g (projQConj T) := by
  simp only [projQConj_apply, substCyclic_so3TensorRep, map_smul, map_add]

theorem IsTraceless.projOne {T : T3} (h : IsTraceless T) : IsTraceless (projOne T) := by
  rw [projOne_apply]; exact ((h.add h.substCyclic).add h.substCyclic.substCyclic).smul _
theorem IsTraceless.projQ {T : T3} (h : IsTraceless T) : IsTraceless (projQ T) := by
  rw [projQ_apply]
  exact ((h.add (h.substCyclic.smul qConj)).add (h.substCyclic.substCyclic.smul qRoot)).smul _
theorem IsTraceless.projQConj {T : T3} (h : IsTraceless T) : IsTraceless (projQConj T) := by
  rw [projQConj_apply]
  exact ((h.add (h.substCyclic.smul qRoot)).add (h.substCyclic.substCyclic.smul qConj)).smul _

theorem hermMetric_sum_left {ι : Type*} (s : Finset ι) (f : ι → T3) (U : T3) :
    hermMetric (∑ i ∈ s, f i) U = ∑ i ∈ s, hermMetric (f i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hermMetric_add_left, ih]
theorem hermMetric_sum_right {ι : Type*} (s : Finset ι) (T : T3) (f : ι → T3) :
    hermMetric T (∑ i ∈ s, f i) = ∑ i ∈ s, hermMetric T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hermMetric_add_right, ih]

private lemma hermMetric_eq_zero_of_substCyclic {X Y : T3} {μ ν : ℂ}
    (hX : substCyclic X = μ • X) (hY : substCyclic Y = ν • Y)
    (hμν : μ * starRingEnd ℂ ν ≠ 1) : hermMetric X Y = 0 := by
  have h1 := hermMetric_substCyclic X Y
  rw [hX, hY, hermMetric_smul_left, hermMetric_smul_right] at h1
  exact (mul_eq_zero.mp (by linear_combination -h1 :
    (1 - μ * starRingEnd ℂ ν) * hermMetric X Y = 0)).resolve_left (sub_ne_zero.mpr (Ne.symm hμν))

theorem hermMetric_projOne_projQ (T U : T3) : hermMetric (projOne T) (projQ U) = 0 :=
  hermMetric_eq_zero_of_substCyclic (by simp : substCyclic (projOne T) = (1 : ℂ) • projOne T)
    (substCyclic_projQ U) (by simp [qConj_ne_one])
theorem hermMetric_projQ_projOne (T U : T3) : hermMetric (projQ T) (projOne U) = 0 := by
  rw [← hermMetric_conj_symm, hermMetric_projOne_projQ U T, map_zero]
theorem hermMetric_projOne_projQConj (T U : T3) : hermMetric (projOne T) (projQConj U) = 0 :=
  hermMetric_eq_zero_of_substCyclic (by simp : substCyclic (projOne T) = (1 : ℂ) • projOne T)
    (substCyclic_projQConj U) (by simp [qRoot_ne_one])
theorem hermMetric_projQConj_projOne (T U : T3) : hermMetric (projQConj T) (projOne U) = 0 := by
  rw [← hermMetric_conj_symm, hermMetric_projOne_projQConj U T, map_zero]
theorem hermMetric_projQ_projQConj (T U : T3) : hermMetric (projQ T) (projQConj U) = 0 :=
  hermMetric_eq_zero_of_substCyclic (substCyclic_projQ T) (substCyclic_projQConj U)
    (by simp [qRoot_mul_qRoot, qConj_ne_one])
theorem hermMetric_projQConj_projQ (T U : T3) : hermMetric (projQConj T) (projQ U) = 0 := by
  rw [← hermMetric_conj_symm, hermMetric_projQ_projQConj U T, map_zero]

/-- Eigenvalue-`μ` subrepresentation `{T : T3 | substCyclic T = μ • T}` of `so3TensorRep`. -/
def eigenspaceSub (μ : ℂ) : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | substCyclic T = μ • T}
      zero_mem' := by change substCyclic 0 = μ • 0; simp
      add_mem' := fun ha hb ↦ by change substCyclic _ = _; rw [map_add, ha, hb, smul_add]
      smul_mem' := fun c _ ha ↦ by change substCyclic _ = _; rw [map_smul, ha, smul_comm] }
  apply_mem_toSubmodule g _ hT := by
    change substCyclic _ = _; rw [substCyclic_so3TensorRep, hT, map_smul]

/-- Eigenvalue-$1$ subrepresentation $\mathfrak{T}^{3,1} = \ker(\mathtt{L}_\varsigma - \mathrm{Id})$
of `so3TensorRep`. -/
def eigenspaceOne : Subrepresentation so3TensorRep := eigenspaceSub 1
/-- Eigenvalue-$q$ subrepresentation $\mathfrak{T}^{3,q}$ of `so3TensorRep`. -/
noncomputable def eigenspaceQ : Subrepresentation so3TensorRep := eigenspaceSub qRoot
/-- Eigenvalue-$\bar q$ subrepresentation $\mathfrak{T}^{3,\bar q}$ of `so3TensorRep`. -/
noncomputable def eigenspaceQConj : Subrepresentation so3TensorRep := eigenspaceSub qConj

@[simp] theorem mem_eigenspaceOne_iff (T : T3) :
    T ∈ eigenspaceOne.toSubmodule ↔ substCyclic T = T := by
  change substCyclic T = (1 : ℂ) • T ↔ _; rw [one_smul]
@[simp] theorem mem_eigenspaceQ_iff (T : T3) :
    T ∈ eigenspaceQ.toSubmodule ↔ substCyclic T = qRoot • T := Iff.rfl
@[simp] theorem mem_eigenspaceQConj_iff (T : T3) :
    T ∈ eigenspaceQConj.toSubmodule ↔ substCyclic T = qConj • T := Iff.rfl

private lemma substCyclic_eq_iff_mul {μ ν : ℂ} (hμν : μ * ν = 1) (T : T3) :
    substCyclic T = μ • T ↔ ∀ i j k, entry T i j k = ν * entry T j k i := by
  refine ⟨fun h i j k ↦ ?_, fun h ↦ hypermatrix3_ext fun i j k ↦ ?_⟩
  · have hij := congrArg (fun X : T3 ↦ entry X i j k) h
    rw [substCyclic_apply, entry_smul, smul_eq_mul] at hij
    calc entry T i j k = ν * (μ * entry T i j k) := by rw [← mul_assoc, mul_comm ν μ, hμν, one_mul]
      _ = ν * entry T j k i := by rw [← hij]
  · rw [substCyclic_apply, entry_smul, smul_eq_mul]
    calc entry T j k i = μ * (ν * entry T j k i) := by rw [← mul_assoc, hμν, one_mul]
      _ = μ * entry T i j k := by rw [← h i j k]

theorem mem_eigenspaceQ_iff_isQConjCyclic (T : T3) :
    T ∈ eigenspaceQ.toSubmodule ↔ IsQConjCyclic T :=
  (substCyclic_eq_iff_mul qRoot_mul_qConj T).trans (isQConjCyclic_iff T).symm
theorem mem_eigenspaceQConj_iff_isQCyclic (T : T3) :
    T ∈ eigenspaceQConj.toSubmodule ↔ IsQCyclic T :=
  (substCyclic_eq_iff_mul qConj_mul_qRoot T).trans (isQCyclic_iff T).symm

theorem eigenspaceOne_toSubmodule_eq_range :
    eigenspaceOne.toSubmodule = LinearMap.range projOne := by
  ext T; refine ⟨fun hT ↦ ⟨T, ?_⟩, fun ⟨U, hU⟩ ↦ hU ▸ by simp⟩
  rw [mem_eigenspaceOne_iff] at hT; rw [projOne_apply, hT, hT]; module
theorem eigenspaceQ_toSubmodule_eq_range : eigenspaceQ.toSubmodule = LinearMap.range projQ := by
  ext T; refine ⟨fun hT ↦ ⟨T, ?_⟩, fun ⟨U, hU⟩ ↦ hU ▸ substCyclic_projQ U⟩
  rw [mem_eigenspaceQ_iff] at hT
  rw [projQ_apply, projLin_apply_of_substCyclic hT, qConj_mul_qRoot, qRoot_mul_qRoot,
    qRoot_mul_qConj]; norm_num
theorem eigenspaceQConj_toSubmodule_eq_range :
    eigenspaceQConj.toSubmodule = LinearMap.range projQConj := by
  ext T; refine ⟨fun hT ↦ ⟨T, ?_⟩, fun ⟨U, hU⟩ ↦ hU ▸ substCyclic_projQConj U⟩
  rw [mem_eigenspaceQConj_iff] at hT
  rw [projQConj_apply, projLin_apply_of_substCyclic hT, qRoot_mul_qConj, qConj_mul_qConj,
    qConj_mul_qRoot]; norm_num

theorem hermMetric_eigenspaceOne_eigenspaceQ {T U : T3}
    (hT : T ∈ eigenspaceOne.toSubmodule) (hU : U ∈ eigenspaceQ.toSubmodule) :
    hermMetric T U = 0 :=
  hermMetric_eq_zero_of_substCyclic (by simpa using hT : substCyclic T = (1 : ℂ) • T) hU
    (by simp [qConj_ne_one])
theorem hermMetric_eigenspaceOne_eigenspaceQConj {T U : T3}
    (hT : T ∈ eigenspaceOne.toSubmodule) (hU : U ∈ eigenspaceQConj.toSubmodule) :
    hermMetric T U = 0 :=
  hermMetric_eq_zero_of_substCyclic (by simpa using hT : substCyclic T = (1 : ℂ) • T) hU
    (by simp [qRoot_ne_one])
theorem hermMetric_eigenspaceQ_eigenspaceQConj {T U : T3}
    (hT : T ∈ eigenspaceQ.toSubmodule) (hU : U ∈ eigenspaceQConj.toSubmodule) :
    hermMetric T U = 0 :=
  hermMetric_eq_zero_of_substCyclic hT hU (by simp [qRoot_mul_qRoot, qConj_ne_one])

private lemma iSupIndep_of_hermOrth {ι : Type*} (A : ι → Submodule ℂ T3)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, hermMetric x y = 0) : iSupIndep A := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hv0 j hj
  have h0 : hermMetric (v j) (∑ i ∈ s, v i) = 0 := by rw [hv0, hermMetric_zero_right]
  rw [hermMetric_sum_right, Finset.sum_eq_single j
    (fun i hi hij ↦ horth j i hij.symm (v j) (hv j hj) (v i) (hv i hi))
    (fun hnot ↦ absurd hj hnot), hermMetric_self_eq_zero_iff] at h0
  exact h0

/-- Three-component family of cyclic-substitution eigenspaces `(T^{3,1}, T^{3,q}, T^{3,\bar q})`.
-/
noncomputable def eigenspaceFamily : Fin 3 → Submodule ℂ T3
  | 0 => eigenspaceOne.toSubmodule | 1 => eigenspaceQ.toSubmodule | 2 => eigenspaceQConj.toSubmodule
theorem eigenspaceFamily_def (i : Fin 3) :
    eigenspaceFamily i = match i with
      | 0 => eigenspaceOne.toSubmodule | 1 => eigenspaceQ.toSubmodule
      | 2 => eigenspaceQConj.toSubmodule := rfl
@[simp] theorem eigenspaceFamily_zero : eigenspaceFamily 0 = eigenspaceOne.toSubmodule := rfl
@[simp] theorem eigenspaceFamily_one : eigenspaceFamily 1 = eigenspaceQ.toSubmodule := rfl
@[simp] theorem eigenspaceFamily_two : eigenspaceFamily 2 = eigenspaceQConj.toSubmodule := rfl

/-- Internal direct sum decomposition $\mathfrak{T}^3 = \mathfrak{T}^{3,1} \oplus
\mathfrak{T}^{3,q} \oplus \mathfrak{T}^{3,\bar q}$. -/
theorem isInternal_eigenspaces : DirectSum.IsInternal eigenspaceFamily := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_of_hermOrth eigenspaceFamily fun i j hij x hx y hy ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hermMetric_eigenspaceOne_eigenspaceQ hx hy
      | exact hermMetric_eigenspaceOne_eigenspaceQConj hx hy
      | exact hermMetric_eigenspaceQ_eigenspaceQConj hx hy
      | (rw [← hermMetric_conj_symm]; first
          | rw [hermMetric_eigenspaceOne_eigenspaceQ hy hx, map_zero]
          | rw [hermMetric_eigenspaceOne_eigenspaceQConj hy hx, map_zero]
          | rw [hermMetric_eigenspaceQ_eigenspaceQConj hy hx, map_zero])
  · rw [eq_top_iff]; intro T _; rw [← projOne_add_projQ_add_projQConj T]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 (by simp))
      (Submodule.mem_iSup_of_mem 1 (substCyclic_projQ T)))
      (Submodule.mem_iSup_of_mem 2 (substCyclic_projQConj T))

end CyclicAndProjections

/-! ### 2. Symmetry Predicates and Weight-One Tensor Spaces -/

section SymmetryAndWeightOne

/-- Total symmetry of a third-order hypermatrix `T : T3` under adjacent index swaps. -/
def IsTotallySymm (T : T3) : Prop :=
  ∀ i j k, entry T i j k = entry T j i k ∧ entry T i j k = entry T i k j
theorem isTotallySymm_def (T : T3) :
    IsTotallySymm T = (∀ i j k, entry T i j k = entry T j i k ∧ entry T i j k = entry T i k j) :=
  rfl
@[simp, grind =] theorem isTotallySymm_iff (T : T3) :
    IsTotallySymm T ↔ ∀ i j k, entry T i j k = entry T j i k ∧ entry T i j k = entry T i k j :=
  Iff.rfl
theorem isTotallySymm_zero : IsTotallySymm (0 : T3) := fun _ _ _ ↦ by simp
theorem IsTotallySymm.add {T U : T3} (hT : IsTotallySymm T) (hU : IsTotallySymm U) :
    IsTotallySymm (T + U) := fun i j k ↦
  ⟨by simp [(hT i j k).1, (hU i j k).1], by simp [(hT i j k).2, (hU i j k).2]⟩
theorem IsTotallySymm.smul (c : ℂ) {T : T3} (hT : IsTotallySymm T) : IsTotallySymm (c • T) :=
  fun i j k ↦ ⟨by simp [(hT i j k).1], by simp [(hT i j k).2]⟩
theorem IsTotallySymm.swap_left {T : T3} (h : IsTotallySymm T) (i j k : Fin 3) :
    entry T i j k = entry T j i k := (h i j k).1
theorem IsTotallySymm.swap_right {T : T3} (h : IsTotallySymm T) (i j k : Fin 3) :
    entry T i j k = entry T i k j := (h i j k).2
theorem IsTotallySymm.swap_outer {T : T3} (h : IsTotallySymm T) (i j k : Fin 3) :
    entry T i j k = entry T k j i := by
  rw [h.swap_left i j k, h.swap_right j i k, h.swap_left j k i]
theorem IsTotallySymm.cyclic {T : T3} (h : IsTotallySymm T) (i j k : Fin 3) :
    entry T j k i = entry T i j k := by rw [h.swap_left j k i, h.swap_outer k j i]

theorem isTotallySymm_iff_perm (T : T3) :
    IsTotallySymm T ↔ ∀ (σ : Equiv.Perm (Fin 3)) (m : Fin 3 → Fin 3), T (m ∘ σ) = T m := by
  refine ⟨fun hT σ m ↦ ?_, fun h i j k ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨a, ha⟩ : ∃ a, σ 0 = a := ⟨σ 0, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, σ 1 = b := ⟨σ 1, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, σ 2 = c := ⟨σ 2, rfl⟩
    have hab : a ≠ b := ha ▸ hb ▸ σ.injective.ne (by decide)
    have hac : a ≠ c := ha ▸ hc ▸ σ.injective.ne (by decide)
    have hbc : b ≠ c := hb ▸ hc ▸ σ.injective.ne (by decide)
    have hm : T (m ∘ σ) = entry T (m a) (m b) (m c) := by
      rw [entry_def]; congr 1; funext t; fin_cases t <;> simp [ha, hb, hc]
    have hm0 : T m = entry T (m 0) (m 1) (m 2) := by
      rw [entry_def]; congr 1; funext t; fin_cases t <;> rfl
    rw [hm, hm0]; fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all only [ne_eq, not_true_eq_false]
    · rfl
    · exact (hT.swap_right (m 0) (m 1) (m 2)).symm
    · exact (hT.swap_left (m 0) (m 1) (m 2)).symm
    · exact hT.cyclic (m 0) (m 1) (m 2)
    · exact (hT.cyclic (m 2) (m 0) (m 1)).symm
    · exact (hT.swap_outer (m 0) (m 1) (m 2)).symm
  · rw [entry_def, entry_def, show triIdx j i k = triIdx i j k ∘ ⇑(Equiv.swap 0 1) by
      funext t; fin_cases t <;> rfl]; exact (h (Equiv.swap 0 1) (triIdx i j k)).symm
  · rw [entry_def, entry_def, show triIdx i k j = triIdx i j k ∘ ⇑(Equiv.swap 1 2) by
      funext t; fin_cases t <;> rfl]; exact (h (Equiv.swap 1 2) (triIdx i j k)).symm

theorem IsTotallySymm.map_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : T3}
    (hT : IsTotallySymm T) : IsTotallySymm (so3TensorRep g T) := by
  intro p r s; refine ⟨?_, ?_⟩
  · simp only [so3TensorRep_entry]; rw [sum3Swap12]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [hT.swap_left]; ring
  · simp only [so3TensorRep_entry]; rw [sum3Swap23]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by rw [hT.swap_right]; ring

/-- Weight-one third-order hypermatrices, spanned by three vectors $u, v, w \in \mathbb{C}^3$ via
$T_{ijk} = \delta_{ij} u_k + \delta_{ik} v_j + \delta_{jk} w_i$. -/
def IsWeightOneTensor (T : T3) : Prop :=
  ∃ u v w : Fin 3 → ℂ, ∀ i j k,
    entry T i j k = (if i = j then (1 : ℂ) else 0) * u k +
      (if i = k then (1 : ℂ) else 0) * v j + (if j = k then (1 : ℂ) else 0) * w i
theorem isWeightOneTensor_def (T : T3) :
    IsWeightOneTensor T =
      (∃ u v w : Fin 3 → ℂ, ∀ i j k,
        entry T i j k = (if i = j then (1 : ℂ) else 0) * u k +
          (if i = k then (1 : ℂ) else 0) * v j + (if j = k then (1 : ℂ) else 0) * w i) := rfl
@[simp, grind =] theorem isWeightOneTensor_iff (T : T3) :
    IsWeightOneTensor T ↔
      ∃ u v w : Fin 3 → ℂ, ∀ i j k,
        entry T i j k = (if i = j then (1 : ℂ) else 0) * u k +
          (if i = k then (1 : ℂ) else 0) * v j + (if j = k then (1 : ℂ) else 0) * w i :=
  Iff.rfl
theorem isWeightOneTensor_zero : IsWeightOneTensor (0 : T3) := ⟨0, 0, 0, fun _ _ _ ↦ by simp⟩
theorem IsWeightOneTensor.add {T U : T3} (hT : IsWeightOneTensor T) (hU : IsWeightOneTensor U) :
    IsWeightOneTensor (T + U) := by
  rcases hT with ⟨u₁, v₁, w₁, h1⟩; rcases hU with ⟨u₂, v₂, w₂, h2⟩
  exact ⟨u₁ + u₂, v₁ + v₂, w₁ + w₂, fun i j k ↦ by
    simp only [entry_add, Pi.add_apply, h1 i j k, h2 i j k]; ring⟩
theorem IsWeightOneTensor.smul (c : ℂ) {T : T3} (hT : IsWeightOneTensor T) :
    IsWeightOneTensor (c • T) := by
  rcases hT with ⟨u, v, w, h⟩
  exact ⟨c • u, c • v, c • w, fun i j k ↦ by
    simp only [entry_smul, smul_eq_mul, Pi.smul_apply, h i j k]; ring⟩

/-- Single-vector weight-one subspace $T_{ijk} = \delta_{ij} u_k + \delta_{ik} u_j +
\delta_{jk} u_i$ ($\dim = 3$). -/
def IsSingleVectorWeightOne (T : T3) : Prop :=
  ∃ u : Fin 3 → ℂ, ∀ i j k,
    entry T i j k = (if i = j then (1 : ℂ) else 0) * u k +
      (if i = k then (1 : ℂ) else 0) * u j + (if j = k then (1 : ℂ) else 0) * u i
theorem isSingleVectorWeightOne_def (T : T3) :
    IsSingleVectorWeightOne T =
      (∃ u : Fin 3 → ℂ, ∀ i j k,
        entry T i j k = (if i = j then (1 : ℂ) else 0) * u k +
          (if i = k then (1 : ℂ) else 0) * u j + (if j = k then (1 : ℂ) else 0) * u i) := rfl
@[simp, grind =] theorem isSingleVectorWeightOne_iff (T : T3) :
    IsSingleVectorWeightOne T ↔
      ∃ u : Fin 3 → ℂ, ∀ i j k,
        entry T i j k = (if i = j then (1 : ℂ) else 0) * u k +
          (if i = k then (1 : ℂ) else 0) * u j + (if j = k then (1 : ℂ) else 0) * u i :=
  Iff.rfl
theorem isSingleVectorWeightOne_zero : IsSingleVectorWeightOne (0 : T3) :=
  ⟨0, fun _ _ _ ↦ by simp⟩
theorem IsSingleVectorWeightOne.add {T U : T3} (hT : IsSingleVectorWeightOne T)
    (hU : IsSingleVectorWeightOne U) : IsSingleVectorWeightOne (T + U) := by
  rcases hT with ⟨u₁, h1⟩; rcases hU with ⟨u₂, h2⟩
  exact ⟨u₁ + u₂, fun i j k ↦ by simp only [entry_add, Pi.add_apply, h1 i j k, h2 i j k]; ring⟩
theorem IsSingleVectorWeightOne.smul (c : ℂ) {T : T3} (hT : IsSingleVectorWeightOne T) :
    IsSingleVectorWeightOne (c • T) := by
  rcases hT with ⟨u, h⟩
  exact ⟨c • u, fun i j k ↦ by simp only [entry_smul, smul_eq_mul, Pi.smul_apply, h i j k]; ring⟩
theorem IsSingleVectorWeightOne.isWeightOneTensor {T : T3} (h : IsSingleVectorWeightOne T) :
    IsWeightOneTensor T := let ⟨u, hu⟩ := h; ⟨u, u, u, hu⟩

private lemma sum_so3_row_orth (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p r : Fin 3) :
    ∑ i, (g.1 p i : ℂ) * (g.1 r i : ℂ) = if p = r then 1 else 0 := by
  have horth := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).1
  have hpr : ∑ i, g.1 p i * g.1 r i = if p = r then (1 : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M p r) horth
  simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal] using
    congrArg (Complex.ofReal : ℝ → ℂ) hpr

private lemma sum_so3_delta_last (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p r s : Fin 3) (u : Fin 3 → ℂ) :
    (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
      ((if i = j then (1 : ℂ) else 0) * u k)) =
      (if p = r then (1 : ℂ) else 0) * (∑ k, (g.1 s k : ℂ) * u k) := by
  rw [sum3RotLeft]
  calc ∑ k, ∑ i, ∑ j, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
          ((if i = j then (1 : ℂ) else 0) * u k)
      = ∑ k, (∑ i, (g.1 p i : ℂ) * (g.1 r i : ℂ)) * ((g.1 s k : ℂ) * u k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp only [↓reduceIte, one_mul]; ring
    _ = _ := by simp_rw [sum_so3_row_orth, ← Finset.mul_sum]

private lemma so3_action_weightOne_formula (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {T : T3} {u v w : Fin 3 → ℂ}
    (hT : ∀ i j k, entry T i j k = (if i = j then (1 : ℂ) else 0) * u k +
      (if i = k then (1 : ℂ) else 0) * v j + (if j = k then (1 : ℂ) else 0) * w i)
    (p r s : Fin 3) :
    entry (so3TensorRep g T) p r s =
      (if p = r then (1 : ℂ) else 0) * (∑ k, (g.1 s k : ℂ) * u k) +
      (if p = s then (1 : ℂ) else 0) * (∑ j, (g.1 r j : ℂ) * v j) +
      (if r = s then (1 : ℂ) else 0) * (∑ i, (g.1 p i : ℂ) * w i) := by
  rw [so3TensorRep_entry]; simp_rw [hT, mul_add, Finset.sum_add_distrib]
  have h2 : (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
      ((if i = k then (1 : ℂ) else 0) * v j)) =
      (if p = s then (1 : ℂ) else 0) * (∑ j, (g.1 r j : ℂ) * v j) := by
    rw [sum3Swap23]; simpa [mul_comm, mul_left_comm, mul_assoc] using sum_so3_delta_last g p s r v
  have h3 : (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) *
      ((if j = k then (1 : ℂ) else 0) * w i)) =
      (if r = s then (1 : ℂ) else 0) * (∑ i, (g.1 p i : ℂ) * w i) := by
    rw [sum3RotRight]; simpa [mul_comm, mul_left_comm, mul_assoc] using sum_so3_delta_last g r s p w
  rw [sum_so3_delta_last, h2, h3]

theorem IsWeightOneTensor.map_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {T : T3}
    (hT : IsWeightOneTensor T) : IsWeightOneTensor (so3TensorRep g T) := by
  rcases hT with ⟨u, v, w, h⟩
  exact ⟨fun s ↦ ∑ k, (g.1 s k : ℂ) * u k, fun r ↦ ∑ j, (g.1 r j : ℂ) * v j,
    fun p ↦ ∑ i, (g.1 p i : ℂ) * w i, fun p r s ↦ so3_action_weightOne_formula g h p r s⟩
theorem IsSingleVectorWeightOne.map_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {T : T3} (hT : IsSingleVectorWeightOne T) : IsSingleVectorWeightOne (so3TensorRep g T) := by
  rcases hT with ⟨u, h⟩
  exact ⟨fun p ↦ ∑ i, (g.1 p i : ℂ) * u i, fun p r s ↦ so3_action_weightOne_formula g h p r s⟩

end SymmetryAndWeightOne

/-! ### 3. Weight Subrepresentations, Orthogonalities, Direct Sums, and Conjugation -/

section WeightSubspaces

/-- Weight-$0$ subrepresentation $\mathfrak{T}^3_0$ of totally skew-symmetric hypermatrices. -/
def subspaceW0 : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | IsTotallySkewSymm T}, zero_mem' := by exact isTotallySkewSymm_zero
      add_mem' := fun ha hb ↦ by exact ha.add hb, smul_mem' := fun c _ ha ↦ by exact ha.smul c }
  apply_mem_toSubmodule g _ ha := by exact ha.map_so3TensorRep g
/-- Weight-$1$ subrepresentation $\mathfrak{T}^3_1$ spanned by three-vector delta contractions. -/
def subspaceW1 : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | IsWeightOneTensor T}, zero_mem' := by exact isWeightOneTensor_zero
      add_mem' := fun ha hb ↦ by exact ha.add hb, smul_mem' := fun c _ ha ↦ by exact ha.smul c }
  apply_mem_toSubmodule g _ ha := by exact ha.map_so3TensorRep g
/-- Single-vector weight-$1$ subrepresentation ($\dim = 3$). -/
def subspaceW1Single : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | IsSingleVectorWeightOne T}
      zero_mem' := by exact isSingleVectorWeightOne_zero
      add_mem' := fun ha hb ↦ by exact ha.add hb, smul_mem' := fun c _ ha ↦ by exact ha.smul c }
  apply_mem_toSubmodule g _ ha := by exact ha.map_so3TensorRep g
/-- Subrepresentation $\mathfrak{T}^3_{\mathrm{tr}}$ of traceless hypermatrices ($\dim = 18$). -/
def subspaceTraceless : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | IsTraceless T}, zero_mem' := by exact isTraceless_zero
      add_mem' := fun ha hb ↦ by exact ha.add hb, smul_mem' := fun c _ ha ↦ by exact ha.smul c }
  apply_mem_toSubmodule g _ ha := by exact ha.map_so3TensorRep g
/-- Weight-$2$ subrepresentation $\mathfrak{T}^3_2$ of traceless cyclic-sum-zero hypermatrices. -/
def subspaceW2 : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | IsTraceless T ∧ IsCyclicSumZero T}
      zero_mem' := by exact ⟨isTraceless_zero, isCyclicSumZero_zero⟩
      add_mem' := fun ha hb ↦ by exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩
      smul_mem' := fun c _ ha ↦ by exact ⟨ha.1.smul c, ha.2.smul c⟩ }
  apply_mem_toSubmodule g _ ha := by exact ⟨ha.1.map_so3TensorRep g, ha.2.map_so3TensorRep g⟩
/-- Weight-$3$ subrepresentation $\mathfrak{T}^3_3$ of traceless totally symmetric hypermatrices. -/
def subspaceW3 : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | IsTraceless T ∧ IsTotallySymm T}
      zero_mem' := by exact ⟨isTraceless_zero, isTotallySymm_zero⟩
      add_mem' := fun ha hb ↦ by exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩
      smul_mem' := fun c _ ha ↦ by exact ⟨ha.1.smul c, ha.2.smul c⟩ }
  apply_mem_toSubmodule g _ ha := by exact ⟨ha.1.map_so3TensorRep g, ha.2.map_so3TensorRep g⟩
/-- Subrepresentation $\mathfrak{T}^{3,q}_2$ of traceless $\bar q$-cyclic hypermatrices
($T_{ijk} = \bar q\,T_{jki}$). -/
def subspaceW2Q : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | IsTraceless T ∧ IsQConjCyclic T}
      zero_mem' := by exact ⟨isTraceless_zero, isQConjCyclic_zero⟩
      add_mem' := fun ha hb ↦ by exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩
      smul_mem' := fun c _ ha ↦ by exact ⟨ha.1.smul c, ha.2.smul c⟩ }
  apply_mem_toSubmodule g _ ha := by exact ⟨ha.1.map_so3TensorRep g, ha.2.map_so3TensorRep g⟩
/-- Subrepresentation $\mathfrak{T}^{3,\bar q}_2$ of traceless $q$-cyclic hypermatrices
($T_{ijk} = q\,T_{jki}$). -/
def subspaceW2QConj : Subrepresentation so3TensorRep where
  toSubmodule :=
    { carrier := {T : T3 | IsTraceless T ∧ IsQCyclic T}
      zero_mem' := by exact ⟨isTraceless_zero, isQCyclic_zero⟩
      add_mem' := fun ha hb ↦ by exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩
      smul_mem' := fun c _ ha ↦ by exact ⟨ha.1.smul c, ha.2.smul c⟩ }
  apply_mem_toSubmodule g _ ha := by exact ⟨ha.1.map_so3TensorRep g, ha.2.map_so3TensorRep g⟩

@[simp] theorem mem_subspaceW0_iff (T : T3) :
    T ∈ subspaceW0.toSubmodule ↔ IsTotallySkewSymm T := Iff.rfl
@[simp] theorem mem_subspaceW1_iff (T : T3) :
    T ∈ subspaceW1.toSubmodule ↔ IsWeightOneTensor T := Iff.rfl
@[simp] theorem mem_subspaceW1Single_iff (T : T3) :
    T ∈ subspaceW1Single.toSubmodule ↔ IsSingleVectorWeightOne T := Iff.rfl
@[simp] theorem mem_subspaceTraceless_iff (T : T3) :
    T ∈ subspaceTraceless.toSubmodule ↔ IsTraceless T := Iff.rfl
@[simp] theorem mem_subspaceW2_iff (T : T3) :
    T ∈ subspaceW2.toSubmodule ↔ IsTraceless T ∧ IsCyclicSumZero T := Iff.rfl
@[simp] theorem mem_subspaceW3_iff (T : T3) :
    T ∈ subspaceW3.toSubmodule ↔ IsTraceless T ∧ IsTotallySymm T := Iff.rfl
@[simp] theorem mem_subspaceW2Q_iff (T : T3) :
    T ∈ subspaceW2Q.toSubmodule ↔ IsTraceless T ∧ IsQConjCyclic T := Iff.rfl
@[simp] theorem mem_subspaceW2QConj_iff (T : T3) :
    T ∈ subspaceW2QConj.toSubmodule ↔ IsTraceless T ∧ IsQCyclic T := Iff.rfl

theorem subspaceW2_eq_ker_projOne_inf_traceless :
    subspaceW2.toSubmodule = LinearMap.ker projOne ⊓ subspaceTraceless.toSubmodule := by
  ext T; simp only [mem_subspaceW2_iff, Submodule.mem_inf, LinearMap.mem_ker,
    mem_subspaceTraceless_iff, isCyclicSumZero_iff]
  rw [and_comm]; refine and_congr_left fun _ ↦ ?_
  refine ⟨fun h ↦ hypermatrix3_ext fun i j k ↦ by rw [projOne_entry, entry_zero, h i j k, mul_zero],
    fun h i j k ↦ ?_⟩
  have hij := congrArg (fun X : T3 ↦ entry X i j k) h
  rw [projOne_entry, entry_zero] at hij; exact (mul_eq_zero.mp hij).resolve_left (by norm_num)

theorem subspaceW2Q_eq_eigenspaceQ_inf_W2 : subspaceW2Q = eigenspaceQ ⊓ subspaceW2 := by
  apply Subrepresentation.toSubmodule_injective; ext T
  simp only [Subrepresentation.toSubmodule_inf, Submodule.mem_inf, mem_subspaceW2Q_iff,
    mem_eigenspaceQ_iff_isQConjCyclic, mem_subspaceW2_iff]
  exact ⟨fun ⟨htr, hqc⟩ ↦ ⟨hqc, htr, hqc.isCyclicSumZero⟩, fun ⟨hqc, htr, _⟩ ↦ ⟨htr, hqc⟩⟩
theorem subspaceW2QConj_eq_eigenspaceQConj_inf_W2 :
    subspaceW2QConj = eigenspaceQConj ⊓ subspaceW2 := by
  apply Subrepresentation.toSubmodule_injective; ext T
  simp only [Subrepresentation.toSubmodule_inf, Submodule.mem_inf, mem_subspaceW2QConj_iff,
    mem_eigenspaceQConj_iff_isQCyclic, mem_subspaceW2_iff]
  exact ⟨fun ⟨htr, hqc⟩ ↦ ⟨hqc, htr, hqc.isCyclicSumZero⟩, fun ⟨hqc, htr, _⟩ ↦ ⟨htr, hqc⟩⟩

theorem eigenspaceOne_inf_subspaceW2_eq_bot :
    eigenspaceOne.toSubmodule ⊓ subspaceW2.toSubmodule = ⊥ := by
  rw [eq_bot_iff]; intro T ⟨h1, h2⟩
  rw [SetLike.mem_coe, mem_eigenspaceOne_iff] at h1
  rw [SetLike.mem_coe, mem_subspaceW2_iff] at h2
  rw [Submodule.mem_bot]; apply hypermatrix3_ext; intro i j k
  have hjki : entry T j k i = entry T i j k := by
    simpa [substCyclic_apply] using congrArg (fun X : T3 ↦ entry X i j k) h1
  have hkij : entry T k i j = entry T i j k := by
    simpa [substCyclic_apply, hjki] using congrArg (fun X : T3 ↦ entry X j k i) h1
  have hsum := h2.2 i j k; rw [hjki, hkij] at hsum
  exact (mul_eq_zero.mp (by linear_combination hsum : (3 : ℂ) * entry T i j k = 0)).resolve_left
    (by norm_num)

/-- Partial trace $T_{iik}$ over the first two indices. -/
def tr01 (T : T3) (k : Fin 3) : ℂ := ∑ i, entry T i i k
/-- Partial trace $T_{iji}$ over the outer two indices. -/
def tr02 (T : T3) (j : Fin 3) : ℂ := ∑ i, entry T i j i
/-- Partial trace $T_{ijj}$ over the last two indices. -/
def tr12 (T : T3) (i : Fin 3) : ℂ := ∑ j, entry T i j j

theorem tr01_def (T : T3) (k : Fin 3) : tr01 T k = ∑ i, entry T i i k := rfl
theorem tr02_def (T : T3) (j : Fin 3) : tr02 T j = ∑ i, entry T i j i := rfl
theorem tr12_def (T : T3) (i : Fin 3) : tr12 T i = ∑ j, entry T i j j := rfl

/-- Linear parameterization $(u, v, w) \mapsto \delta_{ij} u_k + \delta_{ik} v_j + \delta_{jk} w_i$
onto the $9$-dimensional weight-$1$ subspace $\mathfrak{T}^3_1$. -/
def weightOneLin : ((Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ)) →ₗ[ℂ] T3 where
  toFun p m := (if m 0 = m 1 then (1 : ℂ) else 0) * p.1 (m 2) +
    (if m 0 = m 2 then (1 : ℂ) else 0) * p.2.1 (m 1) +
    (if m 1 = m 2 then (1 : ℂ) else 0) * p.2.2 (m 0)
  map_add' _ _ := by funext m; simp; split_ifs <;> ring
  map_smul' _ _ := by funext m; simp; split_ifs <;> ring

lemma weightOneLin_entry (u v w : Fin 3 → ℂ) (i j k : Fin 3) :
    entry (weightOneLin (u, v, w)) i j k = (if i = j then (1 : ℂ) else 0) * u k +
      (if i = k then (1 : ℂ) else 0) * v j + (if j = k then (1 : ℂ) else 0) * w i := rfl

private lemma tr_weightOneLin (u v w : Fin 3 → ℂ) (k : Fin 3) :
    tr01 (weightOneLin (u, v, w)) k = 3 * u k + v k + w k ∧
    tr02 (weightOneLin (u, v, w)) k = u k + 3 * v k + w k ∧
    tr12 (weightOneLin (u, v, w)) k = u k + v k + 3 * w k := by
  simp only [tr01, tr02, tr12, weightOneLin_entry]
  refine ⟨?_, ?_, ?_⟩ <;> fin_cases k <;> simp [Fin.sum_univ_three] <;> ring

lemma weightOneLin_injective : Function.Injective weightOneLin := by
  rw [injective_iff_map_eq_zero]; rintro ⟨u, v, w⟩ h
  have h1 : ∀ k, 3 * u k + v k + w k = 0 := fun k ↦
    (tr_weightOneLin u v w k).1.symm.trans ((congrArg (fun X ↦ tr01 X k) h).trans (by simp [tr01]))
  have h2 : ∀ k, u k + 3 * v k + w k = 0 := fun k ↦
    (tr_weightOneLin u v w k).2.1.symm.trans
      ((congrArg (fun X ↦ tr02 X k) h).trans (by simp [tr02]))
  have h3 : ∀ k, u k + v k + 3 * w k = 0 := fun k ↦
    (tr_weightOneLin u v w k).2.2.symm.trans
      ((congrArg (fun X ↦ tr12 X k) h).trans (by simp [tr12]))
  refine Prod.ext (funext fun k ↦ ?_) (Prod.ext (funext fun k ↦ ?_) (funext fun k ↦ ?_)) <;>
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
  · linear_combination (2 / 5 : ℂ) * h1 k - (1 / 10 : ℂ) * h2 k - (1 / 10 : ℂ) * h3 k
  · linear_combination -(1 / 10 : ℂ) * h1 k + (2 / 5 : ℂ) * h2 k - (1 / 10 : ℂ) * h3 k
  · linear_combination -(1 / 10 : ℂ) * h1 k - (1 / 10 : ℂ) * h2 k + (2 / 5 : ℂ) * h3 k

lemma range_weightOneLin : LinearMap.range weightOneLin = subspaceW1.toSubmodule := by
  ext T; simp only [LinearMap.mem_range, mem_subspaceW1_iff, isWeightOneTensor_iff]
  exact ⟨fun ⟨⟨u, v, w⟩, h⟩ ↦ h ▸ ⟨u, v, w, weightOneLin_entry u v w⟩,
    fun ⟨u, v, w, h⟩ ↦ ⟨(u, v, w), hypermatrix3_ext fun i j k ↦ (h i j k).symm⟩⟩

private noncomputable def projW1 (T : T3) : T3 :=
  weightOneLin
    (fun k ↦ (1 / 10 : ℂ) * (4 * tr01 T k - tr02 T k - tr12 T k),
     fun k ↦ (1 / 10 : ℂ) * (4 * tr02 T k - tr01 T k - tr12 T k),
     fun k ↦ (1 / 10 : ℂ) * (4 * tr12 T k - tr01 T k - tr02 T k))

private lemma sub_projW1_mem_traceless (T : T3) : T - projW1 T ∈ subspaceTraceless.toSubmodule := by
  rw [mem_subspaceTraceless_iff, isTraceless_iff]
  refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;> simp only [entry_sub, Finset.sum_sub_distrib]
  · change tr01 T k - tr01 (projW1 T) k = 0; rw [projW1, (tr_weightOneLin _ _ _ k).1]; ring
  · change tr02 T j - tr02 (projW1 T) j = 0; rw [projW1, (tr_weightOneLin _ _ _ j).2.1]; ring
  · change tr12 T i - tr12 (projW1 T) i = 0; rw [projW1, (tr_weightOneLin _ _ _ i).2.2]; ring

private lemma sum3_delta_last_conj_zero (u : Fin 3 → ℂ) (g : Fin 3 → Fin 3 → Fin 3 → ℂ)
    (hg : ∀ k, ∑ i, g i i k = 0) :
    (∑ k, ∑ i, ∑ j, (if i = j then (1 : ℂ) else 0) * u k * starRingEnd ℂ (g i j k)) = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  calc ∑ i, ∑ j, (if i = j then (1 : ℂ) else 0) * u k * starRingEnd ℂ (g i j k)
      = u k * ∑ i, starRingEnd ℂ (g i i k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp only [↓reduceIte, one_mul]
    _ = 0 := by rw [← map_sum, hg k, map_zero, mul_zero]

theorem hermMetric_subspaceW1_traceless {X Y : T3}
    (hX : X ∈ subspaceW1.toSubmodule) (hY : Y ∈ subspaceTraceless.toSubmodule) :
    hermMetric X Y = 0 := by
  rw [mem_subspaceW1_iff, isWeightOneTensor_iff] at hX
  rw [mem_subspaceTraceless_iff, isTraceless_iff] at hY
  rcases hX with ⟨u, v, w, hX⟩; rw [hermMetric_def]; simp_rw [hX, add_mul, Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, ∑ k, (if i = j then (1 : ℂ) else 0) * u k *
      starRingEnd ℂ (entry Y i j k)) = 0 := by
    rw [sum3RotLeft]; exact sum3_delta_last_conj_zero u (fun i j k ↦ entry Y i j k) hY.1
  have h2 : (∑ i, ∑ j, ∑ k, (if i = k then (1 : ℂ) else 0) * v j *
      starRingEnd ℂ (entry Y i j k)) = 0 := by
    rw [sum3Swap12]; exact sum3_delta_last_conj_zero v (fun i k j ↦ entry Y i j k) hY.2.1
  have h3 : (∑ i, ∑ j, ∑ k, (if j = k then (1 : ℂ) else 0) * w i *
      starRingEnd ℂ (entry Y i j k)) = 0 :=
    sum3_delta_last_conj_zero w (fun j k i ↦ entry Y i j k) hY.2.2
  rw [h1, h2, h3, add_zero, add_zero]

theorem isCompl_subspaceW1_traceless :
    IsCompl subspaceW1.toSubmodule subspaceTraceless.toSubmodule := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro X hX1 hX2
    rw [← hermMetric_self_eq_zero_iff]; exact hermMetric_subspaceW1_traceless hX1 hX2
  · rw [codisjoint_iff, eq_top_iff]; intro T _; rw [← add_sub_cancel (projW1 T) T]
    exact Submodule.add_mem_sup (range_weightOneLin ▸ ⟨_, rfl⟩) (sub_projW1_mem_traceless T)

/-- Counterexample tensor $\delta_{ij}\delta_{k,0}$ witnessing that the single-vector weight-one
subspace does not complement `subspaceTraceless`. -/
def weightOneSingleCounterexample : T3 := fun m ↦
  (if m 0 = m 1 then (1 : ℂ) else 0) * (if m 2 = 0 then (1 : ℂ) else 0)
theorem weightOneSingleCounterexample_def (m : Fin 3 → Fin 3) :
    weightOneSingleCounterexample m =
      (if m 0 = m 1 then (1 : ℂ) else 0) * (if m 2 = 0 then (1 : ℂ) else 0) := rfl
@[simp, grind =] theorem weightOneSingleCounterexample_entry (i j k : Fin 3) :
    entry weightOneSingleCounterexample i j k =
      (if i = j then (1 : ℂ) else 0) * (if k = 0 then (1 : ℂ) else 0) := rfl

theorem weightOneSingleCounterexample_not_mem_sup :
    weightOneSingleCounterexample ∉
      subspaceW1Single.toSubmodule ⊔ subspaceTraceless.toSubmodule := by
  intro hmem; rcases Submodule.mem_sup.mp hmem with ⟨A, hA, B, hB, hAB⟩
  rw [mem_subspaceW1Single_iff, isSingleVectorWeightOne_iff] at hA
  rw [mem_subspaceTraceless_iff, isTraceless_iff] at hB; rcases hA with ⟨u, hu⟩
  have htr01 : tr01 weightOneSingleCounterexample 0 = tr01 A 0 + tr01 B 0 := by
    simp only [tr01, ← hAB, entry_add, Finset.sum_add_distrib]
  have htr02 : tr02 weightOneSingleCounterexample 0 = tr02 A 0 + tr02 B 0 := by
    simp only [tr02, ← hAB, entry_add, Finset.sum_add_distrib]
  have hAeq : A = weightOneLin (u, u, u) := hypermatrix3_ext fun i j k ↦ by
    rw [hu i j k, weightOneLin_entry]
  rw [hAeq, (tr_weightOneLin u u u 0).1, show tr01 B 0 = 0 from hB.1 0, add_zero] at htr01
  rw [hAeq, (tr_weightOneLin u u u 0).2.1, show tr02 B 0 = 0 from hB.2.1 0, add_zero] at htr02
  rw [show tr01 weightOneSingleCounterexample 0 = 3 by simp [tr01]] at htr01
  rw [show tr02 weightOneSingleCounterexample 0 = 1 by simp [tr02]] at htr02
  have hcontra : (3 : ℂ) = 1 := by linear_combination htr01 - htr02
  norm_num at hcontra

theorem not_isCompl_subspaceW1Single_traceless :
    ¬ IsCompl subspaceW1Single.toSubmodule subspaceTraceless.toSubmodule := fun h ↦
  weightOneSingleCounterexample_not_mem_sup (h.codisjoint.eq_top ▸ Submodule.mem_top)

/-- Total symmetrization projection onto totally symmetric hypermatrices. -/
noncomputable def symmOp : T3 →ₗ[ℂ] T3 where
  toFun T m := (1 / 6 : ℂ) * (entry T (m 0) (m 1) (m 2) + entry T (m 1) (m 2) (m 0) +
    entry T (m 2) (m 0) (m 1) + entry T (m 1) (m 0) (m 2) + entry T (m 0) (m 2) (m 1) +
    entry T (m 2) (m 1) (m 0))
  map_add' _ _ := by funext m; simp [entry_add]; ring
  map_smul' _ _ := by funext m; simp [entry_smul]; ring

theorem symmOp_def (T : T3) (m : Fin 3 → Fin 3) :
    symmOp T m = (1 / 6 : ℂ) * (entry T (m 0) (m 1) (m 2) + entry T (m 1) (m 2) (m 0) +
      entry T (m 2) (m 0) (m 1) + entry T (m 1) (m 0) (m 2) + entry T (m 0) (m 2) (m 1) +
      entry T (m 2) (m 1) (m 0)) := rfl
@[simp, grind =] theorem symmOp_entry (T : T3) (i j k : Fin 3) :
    entry (symmOp T) i j k = (1 / 6 : ℂ) * (entry T i j k + entry T j k i + entry T k i j +
      entry T j i k + entry T i k j + entry T k j i) := by
  rw [entry_def, symmOp_def, triIdx_zero, triIdx_one, triIdx_two]
theorem symmOp_isTotallySymm (T : T3) : IsTotallySymm (symmOp T) := by
  intro i j k; simp only [symmOp_entry]; constructor <;> ring
theorem symmOp_eq_of_isTotallySymm {T : T3} (h : IsTotallySymm T) : symmOp T = T := by
  apply hypermatrix3_ext; intro i j k
  rw [symmOp_entry, h.cyclic i j k, h.cyclic j k i, h.cyclic i j k, ← h.swap_left i j k,
    ← h.swap_right i j k, ← h.swap_outer i j k]; ring
theorem IsTraceless.symmOp {T : T3} (h : IsTraceless T) : IsTraceless (symmOp T) := by
  rw [isTraceless_iff] at h ⊢
  refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [symmOp_entry, ← Finset.mul_sum, Finset.sum_add_distrib]
  · rw [h.1 k, h.2.1 k, h.2.2 k]; ring
  · rw [h.2.1 j, h.2.2 j, h.1 j]; ring
  · rw [h.2.2 i, h.1 i, h.2.1 i]; ring

theorem symmOp_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    symmOp (so3TensorRep g T) = so3TensorRep g (symmOp T) := by
  apply hypermatrix3_ext; intro p r s
  have hc (a b c : Fin 3) (f : Fin 3 → Fin 3 → Fin 3 → ℂ) :
      (∑ i, ∑ j, ∑ k, (g.1 a i : ℂ) * (g.1 b j : ℂ) * (g.1 c k : ℂ) * f i j k) =
      ∑ i, ∑ j, ∑ k, (g.1 a i : ℂ) * (g.1 b j : ℂ) * (g.1 c k : ℂ) * f i j k := rfl
  have h2 : (∑ i, ∑ j, ∑ k, (g.1 r i : ℂ) * (g.1 s j : ℂ) * (g.1 p k : ℂ) * entry T i j k) =
      ∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) * entry T j k i := by
    rw [sum3RotLeft]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ i, ∑ j, ∑ k, (g.1 s i : ℂ) * (g.1 p j : ℂ) * (g.1 r k : ℂ) * entry T i j k) =
      ∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) * entry T k i j := by
    rw [sum3RotRight]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : (∑ i, ∑ j, ∑ k, (g.1 r i : ℂ) * (g.1 p j : ℂ) * (g.1 s k : ℂ) * entry T i j k) =
      ∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) * entry T j i k := by
    rw [sum3Swap12]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h5 : (∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 s j : ℂ) * (g.1 r k : ℂ) * entry T i j k) =
      ∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) * entry T i k j := by
    rw [sum3Swap23]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have h6 : (∑ i, ∑ j, ∑ k, (g.1 s i : ℂ) * (g.1 r j : ℂ) * (g.1 p k : ℂ) * entry T i j k) =
      ∑ i, ∑ j, ∑ k, (g.1 p i : ℂ) * (g.1 r j : ℂ) * (g.1 s k : ℂ) * entry T k j i := by
    rw [sum3Swap13]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [symmOp_entry, so3TensorRep_entry, mul_add, mul_left_comm _ (1 / 6 : ℂ),
    Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← h2, ← h3, ← h4, ← h5, ← h6]

theorem hermMetric_symmOp_left (T U : T3) : hermMetric (symmOp T) U = hermMetric T (symmOp U) := by
  have hcyc2 : hermMetric (substCyclic (substCyclic T)) U = hermMetric T (substCyclic U) := by
    rw [hermMetric_substCyclic_left (substCyclic T) U, hermMetric_substCyclic_left T,
      substCyclic_pow_three]
  simp only [hermMetric_def, symmOp_entry, mul_add, add_mul, map_add, map_mul, map_div₀, map_one,
    map_ofNat, mul_assoc, mul_left_comm _ (1 / 6 : ℂ), Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ i, ∑ j, ∑ k, entry T j k i * starRingEnd ℂ (entry U i j k)) =
      ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry U k i j) := by
    simpa [hermMetric_def, substCyclic_apply] using hermMetric_substCyclic_left T U
  have h2 : (∑ i, ∑ j, ∑ k, entry T k i j * starRingEnd ℂ (entry U i j k)) =
      ∑ i, ∑ j, ∑ k, entry T i j k * starRingEnd ℂ (entry U j k i) := by
    simpa [hermMetric_def, substCyclic_apply] using hcyc2
  rw [h1, h2, sum3Swap12 fun i j k ↦ entry T j i k * starRingEnd ℂ (entry U i j k),
    sum3Swap23 fun i j k ↦ entry T i k j * starRingEnd ℂ (entry U i j k),
    sum3Swap13 fun i j k ↦ entry T k j i * starRingEnd ℂ (entry U i j k)]; ring

private lemma sub_symmOp_mem_W0 {T : T3} (h : T ∈ eigenspaceOne.toSubmodule) :
    T - symmOp T ∈ subspaceW0.toSubmodule := by
  rw [mem_eigenspaceOne_iff] at h
  have hc : ∀ i j k, entry T j k i = entry T i j k := fun i j k ↦ by
    simpa [substCyclic_apply] using congrArg (fun X : T3 ↦ entry X i j k) h
  have hform : ∀ a b c,
      entry (T - symmOp T) a b c = (1 / 2 : ℂ) * (entry T a b c - entry T b a c) :=
    fun a b c ↦ by
      simp only [entry_sub, symmOp_entry]; rw [hc a b c, hc b c a, hc a b c, hc b a c, ← hc c b a]
      ring
  rw [mem_subspaceW0_iff, isTotallySkewSymm_iff]; intro i j k
  rw [hform i j k, hform j i k, hform i k j, hc j i k, ← hc k i j]; constructor <;> ring

private lemma hermMetric_eigenspaceOne_W2 {X Y : T3}
    (hX : X ∈ eigenspaceOne.toSubmodule) (hY : Y ∈ subspaceW2.toSubmodule) :
    hermMetric X Y = 0 := by
  rw [subspaceW2_eq_ker_projOne_inf_traceless, Submodule.mem_inf, LinearMap.mem_ker] at hY
  have hYsplit : Y = projQ Y + projQConj Y := by
    have := projOne_add_projQ_add_projQConj Y; rw [hY.1, zero_add] at this; exact this.symm
  rw [hYsplit, hermMetric_add_right,
    hermMetric_eigenspaceOne_eigenspaceQ hX ((mem_eigenspaceQ_iff _).mpr (substCyclic_projQ Y)),
    hermMetric_eigenspaceOne_eigenspaceQConj hX
      ((mem_eigenspaceQConj_iff _).mpr (substCyclic_projQConj Y)), add_zero]

theorem hermMetric_subspaceW0_W1 {X Y : T3}
    (hX : X ∈ subspaceW0.toSubmodule) (hY : Y ∈ subspaceW1.toSubmodule) : hermMetric X Y = 0 := by
  rw [← hermMetric_conj_symm, hermMetric_subspaceW1_traceless hY ((mem_subspaceTraceless_iff X).mpr
    ((mem_subspaceW0_iff X).mp hX).isTraceless), map_zero]
theorem hermMetric_subspaceW1_W2 {X Y : T3}
    (hX : X ∈ subspaceW1.toSubmodule) (hY : Y ∈ subspaceW2.toSubmodule) : hermMetric X Y = 0 :=
  hermMetric_subspaceW1_traceless hX ((mem_subspaceTraceless_iff Y).mpr
    ((mem_subspaceW2_iff Y).mp hY).1)
theorem hermMetric_subspaceW1_W3 {X Y : T3}
    (hX : X ∈ subspaceW1.toSubmodule) (hY : Y ∈ subspaceW3.toSubmodule) : hermMetric X Y = 0 :=
  hermMetric_subspaceW1_traceless hX ((mem_subspaceTraceless_iff Y).mpr
    ((mem_subspaceW3_iff Y).mp hY).1)
theorem hermMetric_subspaceW0_W2 {X Y : T3}
    (hX : X ∈ subspaceW0.toSubmodule) (hY : Y ∈ subspaceW2.toSubmodule) : hermMetric X Y = 0 :=
  hermMetric_eigenspaceOne_W2 (by
    rw [mem_eigenspaceOne_iff]; exact hypermatrix3_ext fun i j k ↦ by
      rw [substCyclic_apply]; exact ((mem_subspaceW0_iff X).mp hX).cyclic i j k) hY
theorem hermMetric_subspaceW2_W3 {X Y : T3}
    (hX : X ∈ subspaceW2.toSubmodule) (hY : Y ∈ subspaceW3.toSubmodule) : hermMetric X Y = 0 := by
  rw [← hermMetric_conj_symm, hermMetric_eigenspaceOne_W2 (by
    rw [mem_eigenspaceOne_iff]; exact hypermatrix3_ext fun i j k ↦ by
      rw [substCyclic_apply]; exact ((mem_subspaceW3_iff Y).mp hY).2.cyclic i j k) hX, map_zero]
theorem hermMetric_subspaceW0_W3 {X Y : T3}
    (hX : X ∈ subspaceW0.toSubmodule) (hY : Y ∈ subspaceW3.toSubmodule) : hermMetric X Y = 0 := by
  rw [mem_subspaceW0_iff] at hX; rw [mem_subspaceW3_iff] at hY
  have hneg : hermMetric X Y = -hermMetric X Y := by
    calc hermMetric X Y
        = ∑ j, ∑ i, ∑ k, (-entry X j i k) * starRingEnd ℂ (entry Y j i k) := by
          rw [hermMetric_def, sum3Swap12]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by rw [hX.swap_left, hY.2.swap_left]
      _ = -hermMetric X Y := by simp_rw [neg_mul, Finset.sum_neg_distrib]; rw [hermMetric_def]
  exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * hermMetric X Y = 0)).resolve_left
    (by norm_num)

/-- Four-weight subspace family `(W_0, W_1, W_2, W_3)` of `T3`. -/
def weightSubspace : Fin 4 → Submodule ℂ T3
  | 0 => subspaceW0.toSubmodule | 1 => subspaceW1.toSubmodule
  | 2 => subspaceW2.toSubmodule | 3 => subspaceW3.toSubmodule
theorem weightSubspace_def (w : Fin 4) :
    weightSubspace w = match w with
      | 0 => subspaceW0.toSubmodule | 1 => subspaceW1.toSubmodule
      | 2 => subspaceW2.toSubmodule | 3 => subspaceW3.toSubmodule := rfl
@[simp] theorem weightSubspace_zero : weightSubspace 0 = subspaceW0.toSubmodule := rfl
@[simp] theorem weightSubspace_one : weightSubspace 1 = subspaceW1.toSubmodule := rfl
@[simp] theorem weightSubspace_two : weightSubspace 2 = subspaceW2.toSubmodule := rfl
@[simp] theorem weightSubspace_three : weightSubspace 3 = subspaceW3.toSubmodule := rfl

/-- Internal direct sum decomposition $\mathfrak{T}^3 = \bigoplus_{w=0}^3 \mathfrak{T}^3_w$. -/
theorem isInternal_weightSubspaces : DirectSum.IsInternal weightSubspace := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_of_hermOrth weightSubspace fun i j hij x hx y hy ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hermMetric_subspaceW0_W1 hx hy | exact hermMetric_subspaceW0_W2 hx hy
      | exact hermMetric_subspaceW0_W3 hx hy | exact hermMetric_subspaceW1_W2 hx hy
      | exact hermMetric_subspaceW1_W3 hx hy | exact hermMetric_subspaceW2_W3 hx hy
      | (rw [← hermMetric_conj_symm]; first
          | rw [hermMetric_subspaceW0_W1 hy hx, map_zero]
          | rw [hermMetric_subspaceW0_W2 hy hx, map_zero]
          | rw [hermMetric_subspaceW0_W3 hy hx, map_zero]
          | rw [hermMetric_subspaceW1_W2 hy hx, map_zero]
          | rw [hermMetric_subspaceW1_W3 hy hx, map_zero]
          | rw [hermMetric_subspaceW2_W3 hy hx, map_zero])
  · rw [eq_top_iff]; intro T _
    let T₀ := T - projW1 T
    have hT₀ : IsTraceless T₀ := (mem_subspaceTraceless_iff _).mp (sub_projW1_mem_traceless T)
    have hsum : T = (projOne T₀ - symmOp (projOne T₀)) + projW1 T +
        (projQ T₀ + projQConj T₀) + symmOp (projOne T₀) := by
      have hp := projOne_add_projQ_add_projQConj T₀
      calc T = projW1 T + T₀ := by simp [T₀]
        _ = projW1 T + (projOne T₀ + projQ T₀ + projQConj T₀) := by rw [hp]
        _ = _ := by abel
    rw [hsum]; refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.mem_iSup_of_mem 0
        (sub_symmOp_mem_W0 ((mem_eigenspaceOne_iff _).mpr (substCyclic_projOne T₀)))
    · exact Submodule.mem_iSup_of_mem 1
        (by rw [weightSubspace_one, ← range_weightOneLin]; exact ⟨_, rfl⟩)
    · refine Submodule.mem_iSup_of_mem 2 ?_
      rw [weightSubspace_two, subspaceW2_eq_ker_projOne_inf_traceless, Submodule.mem_inf,
        LinearMap.mem_ker, mem_subspaceTraceless_iff]
      exact ⟨by rw [map_add, projOne_projQ, projOne_projQConj, add_zero],
        hT₀.projQ.add hT₀.projQConj⟩
    · exact Submodule.mem_iSup_of_mem 3
        ((mem_subspaceW3_iff _).mpr ⟨hT₀.projOne.symmOp, symmOp_isTotallySymm _⟩)

theorem hermMetric_subspaceW2Q_W2QConj {X Y : T3}
    (hX : X ∈ subspaceW2Q.toSubmodule) (hY : Y ∈ subspaceW2QConj.toSubmodule) :
    hermMetric X Y = 0 := by
  rw [subspaceW2Q_eq_eigenspaceQ_inf_W2, Subrepresentation.toSubmodule_inf, Submodule.mem_inf] at hX
  rw [subspaceW2QConj_eq_eigenspaceQConj_inf_W2, Subrepresentation.toSubmodule_inf,
    Submodule.mem_inf] at hY
  exact hermMetric_eigenspaceQ_eigenspaceQConj hX.1 hY.1

theorem disjoint_subspaceW2Q_W2QConj :
    Disjoint subspaceW2Q.toSubmodule subspaceW2QConj.toSubmodule := by
  rw [Submodule.disjoint_def]; intro X hX1 hX2
  rw [← hermMetric_self_eq_zero_iff]; exact hermMetric_subspaceW2Q_W2QConj hX1 hX2

theorem subspaceW2Q_sup_W2QConj :
    subspaceW2Q.toSubmodule ⊔ subspaceW2QConj.toSubmodule = subspaceW2.toSubmodule := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [subspaceW2Q_eq_eigenspaceQ_inf_W2, Subrepresentation.toSubmodule_inf]; exact inf_le_right
    · rw [subspaceW2QConj_eq_eigenspaceQConj_inf_W2, Subrepresentation.toSubmodule_inf]
      exact inf_le_right
  · intro T hT
    have hTker : projOne T = 0 := by
      have hT' := hT
      rw [subspaceW2_eq_ker_projOne_inf_traceless, Submodule.mem_inf, LinearMap.mem_ker] at hT'
      exact hT'.1
    have hTtr : IsTraceless T := ((mem_subspaceW2_iff T).mp hT).1
    have hsplit : T = projQ T + projQConj T := by
      have := projOne_add_projQ_add_projQConj T; rw [hTker, zero_add] at this; exact this.symm
    rw [hsplit]; exact Submodule.add_mem_sup
      ((mem_subspaceW2Q_iff _).mpr ⟨hTtr.projQ, (mem_eigenspaceQ_iff_isQConjCyclic _).mp
        ((mem_eigenspaceQ_iff _).mpr (substCyclic_projQ T))⟩)
      ((mem_subspaceW2QConj_iff _).mpr ⟨hTtr.projQConj, (mem_eigenspaceQConj_iff_isQCyclic _).mp
        ((mem_eigenspaceQConj_iff _).mpr (substCyclic_projQConj T))⟩)

theorem isCompl_subspaceW2Q_W2QConj :
    IsCompl (subspaceW2Q.toSubmodule.comap subspaceW2.toSubmodule.subtype)
      (subspaceW2QConj.toSubmodule.comap subspaceW2.toSubmodule.subtype) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro x hx1 hx2
    rw [Submodule.mem_comap, Submodule.coe_subtype] at hx1 hx2
    exact Subtype.ext (Submodule.disjoint_def.mp disjoint_subspaceW2Q_W2QConj x.1 hx1 hx2)
  · rw [codisjoint_iff, eq_top_iff]; rintro ⟨T, hT⟩ _
    rcases Submodule.mem_sup.mp (subspaceW2Q_sup_W2QConj ▸ hT) with ⟨A, hA, B, hB, hAB⟩
    have hAW2 : A ∈ subspaceW2.toSubmodule := (mem_subspaceW2_iff A).mpr
      ⟨((mem_subspaceW2Q_iff A).mp hA).1, ((mem_subspaceW2Q_iff A).mp hA).2.isCyclicSumZero⟩
    have hBW2 : B ∈ subspaceW2.toSubmodule := (mem_subspaceW2_iff B).mpr
      ⟨((mem_subspaceW2QConj_iff B).mp hB).1,
        ((mem_subspaceW2QConj_iff B).mp hB).2.isCyclicSumZero⟩
    rw [show (⟨T, hT⟩ : subspaceW2.toSubmodule) = ⟨A, hAW2⟩ + ⟨B, hBW2⟩ from
      Subtype.ext hAB.symm]
    exact Submodule.add_mem_sup hA hB

/-- Antilinear complex-conjugation equivalence $\overline{(\cdot)} : \mathfrak{T}^3 \simeq^\ast
\mathfrak{T}^3$. -/
def conjTensorSemilinear : T3 ≃ₗ⋆[ℂ] T3 where
  toFun T m := starRingEnd ℂ (T m)
  invFun T m := starRingEnd ℂ (T m)
  left_inv T := funext fun m ↦ starRingEnd_self_apply (T m)
  right_inv T := funext fun m ↦ starRingEnd_self_apply (T m)
  map_add' T U := funext fun m ↦ map_add (starRingEnd ℂ) (T m) (U m)
  map_smul' c T := funext fun m ↦ map_mul (starRingEnd ℂ) c (T m)
theorem conjTensorSemilinear_apply (T : T3) (m : Fin 3 → Fin 3) :
    conjTensorSemilinear T m = starRingEnd ℂ (T m) := rfl
@[simp, grind =] theorem conjTensorSemilinear_entry (T : T3) (i j k : Fin 3) :
    entry (conjTensorSemilinear T) i j k = starRingEnd ℂ (entry T i j k) := rfl
theorem conjTensorSemilinear_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (T : T3) :
    conjTensorSemilinear (so3TensorRep g T) = so3TensorRep g (conjTensorSemilinear T) := by
  apply hypermatrix3_ext; intro p r s
  simp only [conjTensorSemilinear_entry, so3TensorRep_entry, map_sum, map_mul, Complex.conj_ofReal]

/-- Entrywise complex conjugation preserves the tracelessness of an order-3 tensor. -/
theorem isTraceless_conjTensorSemilinear {T : T3} (h : IsTraceless T) :
    IsTraceless (conjTensorSemilinear T) := by
  rw [isTraceless_iff] at h ⊢
  refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [conjTensorSemilinear_entry, ← map_sum]
  · rw [h.1 k, map_zero]
  · rw [h.2.1 j, map_zero]
  · rw [h.2.2 i, map_zero]

/-- Antilinear conjugation isomorphism $\mathfrak{T}^{3,q}_2 \simeq^\ast
\mathfrak{T}^{3,\bar q}_2$. -/
def conjW2QEquivW2QConj : subspaceW2Q.toSubmodule ≃ₗ⋆[ℂ] subspaceW2QConj.toSubmodule where
  toFun x := ⟨conjTensorSemilinear x.1, (mem_subspaceW2QConj_iff _).mpr
    ⟨isTraceless_conjTensorSemilinear ((mem_subspaceW2Q_iff x.1).mp x.2).1, fun i j k ↦ by
      simp only [conjTensorSemilinear_entry, ((mem_subspaceW2Q_iff x.1).mp x.2).2 i j k,
        map_mul, star_qConj]⟩⟩
  invFun y := ⟨conjTensorSemilinear y.1, (mem_subspaceW2Q_iff _).mpr
    ⟨isTraceless_conjTensorSemilinear ((mem_subspaceW2QConj_iff y.1).mp y.2).1, fun i j k ↦ by
      simp only [conjTensorSemilinear_entry, ((mem_subspaceW2QConj_iff y.1).mp y.2).2 i j k,
        map_mul, star_qRoot]⟩⟩
  left_inv x := Subtype.ext (conjTensorSemilinear.left_inv x.1)
  right_inv y := Subtype.ext (conjTensorSemilinear.right_inv y.1)
  map_add' x y := Subtype.ext (conjTensorSemilinear.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (map_smulₛₗ conjTensorSemilinear c x.1)

theorem conjW2QEquivW2QConj_apply (x : subspaceW2Q.toSubmodule) :
    (conjW2QEquivW2QConj x).1 = conjTensorSemilinear x.1 := rfl
theorem conjW2QEquivW2QConj_so3TensorRep (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : subspaceW2Q.toSubmodule) :
    conjW2QEquivW2QConj (subspaceW2Q.toRepresentation g x) =
      subspaceW2QConj.toRepresentation g (conjW2QEquivW2QConj x) :=
  Subtype.ext (conjTensorSemilinear_so3TensorRep g x.1)

theorem finrank_subspaceW0 : Module.finrank ℂ subspaceW0.toSubmodule = 1 := by
  have hspan : subspaceW0.toSubmodule = Submodule.span ℂ {leviCivita} := by
    ext T; rw [mem_subspaceW0_iff, Submodule.mem_span_singleton]
    refine ⟨fun hT ↦ ⟨entry T 0 1 2, hypermatrix3_ext fun i j k ↦ ?_⟩,
      fun ⟨c, hc⟩ ↦ hc ▸ leviCivita_isTotallySkewSymm.smul c⟩
    have h120 := hT.cyclic 0 1 2; have h201 := (hT.cyclic 1 2 0).trans h120
    have h021 : entry T 0 2 1 = -entry T 0 1 2 := by rw [hT.swap_right 0 1 2]; ring
    have h102 : entry T 1 0 2 = -entry T 0 1 2 := by rw [hT.swap_left 0 1 2]; ring
    have h210 : entry T 2 1 0 = -entry T 0 1 2 := by rw [hT.swap_outer 0 1 2]; ring
    rw [entry_smul, smul_eq_mul]; fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals first
      | (rw [hT.eq_zero_of_eq_left, leviCivita_isTotallySkewSymm.eq_zero_of_eq_left, mul_zero])
      | (rw [hT.eq_zero_of_eq_right, leviCivita_isTotallySkewSymm.eq_zero_of_eq_right, mul_zero])
      | (rw [hT.eq_zero_of_eq_outer, leviCivita_isTotallySkewSymm.eq_zero_of_eq_outer, mul_zero])
      | (simp [leviCivita_012, leviCivita_120, leviCivita_201, leviCivita_021, leviCivita_210,
          leviCivita_102, h120, h201, h021, h102, h210])
  have hne : leviCivita ≠ 0 := fun h ↦ by
    have := congrArg (fun X : T3 ↦ entry X 0 1 2) h
    rw [leviCivita_012, entry_zero] at this; exact one_ne_zero this
  rw [hspan, finrank_span_singleton hne]

theorem finrank_subspaceW1 : Module.finrank ℂ subspaceW1.toSubmodule = 9 := by
  let e : ((Fin 3 → ℂ) × (Fin 3 → ℂ) × (Fin 3 → ℂ)) ≃ₗ[ℂ] subspaceW1.toSubmodule :=
    (LinearEquiv.ofInjective weightOneLin weightOneLin_injective).trans
      (LinearEquiv.ofEq _ _ range_weightOneLin)
  rw [← e.finrank_eq]; simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]

theorem finrank_subspaceW1Single : Module.finrank ℂ subspaceW1Single.toSubmodule = 3 := by
  let f : (Fin 3 → ℂ) →ₗ[ℂ] T3 :=
    { toFun := fun u ↦ weightOneLin (u, u, u)
      map_add' := fun _ _ ↦ hypermatrix3_ext fun _ _ _ ↦ by
        simp [weightOneLin_entry]; split_ifs <;> ring
      map_smul' := fun _ _ ↦ hypermatrix3_ext fun _ _ _ ↦ by
        simp [weightOneLin_entry]; split_ifs <;> ring }
  have hrange : LinearMap.range f = subspaceW1Single.toSubmodule := by
    ext T; simp only [LinearMap.mem_range, mem_subspaceW1Single_iff, isSingleVectorWeightOne_iff]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, hu ▸ weightOneLin_entry u u u⟩,
      fun ⟨u, h⟩ ↦ ⟨u, hypermatrix3_ext fun i j k ↦ (h i j k).symm⟩⟩
  let e : (Fin 3 → ℂ) ≃ₗ[ℂ] subspaceW1Single.toSubmodule :=
    (LinearEquiv.ofInjective f fun _ _ h ↦ (Prod.mk.inj (weightOneLin_injective h)).1).trans
      (LinearEquiv.ofEq _ _ hrange)
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem finrank_subspaceTraceless : Module.finrank ℂ subspaceTraceless.toSubmodule = 18 := by
  have h := Submodule.finrank_add_eq_of_isCompl isCompl_subspaceW1_traceless
  rw [finrank_subspaceW1, finrank_T3] at h; omega

end WeightSubspaces


end Papers.arxiv_2405_17907

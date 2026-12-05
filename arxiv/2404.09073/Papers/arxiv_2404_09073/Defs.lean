module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Popescu, "Noncommutative domains,
   universal operator models, and operator algebras, II", arXiv:2404.09073,
   https://arxiv.org/abs/2404.09073. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Algebra.StarSubalgebra
public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology.Compact

/-!
# Core Definitions for Noncommutative Domains and Universal Operator Models

Foundational definitions and API from Section 1 of Gelu Popescu,
*Noncommutative domains, universal operator models, and operator algebras, II* (`arXiv:2404.09073`),
verified under standard Lean axioms: full Fock space, creation operators, word operators,
noncommutative formal power series and formal inverse, free holomorphicity, weighted left
creation operators, admissible/regular functions, noncommutative domains, Berezin kernels,
domain algebras, Hilbert dimension, and jointly invariant/co-invariant subspaces.
-/

public section

namespace Papers.arxiv_2404_09073

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexConjugate ComplexOrder ENNReal NNReal

universe u v

/-- Computable decidable equality on `FreeMonoid (Fin n)` via `FreeMonoid.toListEquiv`. -/
scoped instance instDecidableEqFreeMonoidFin (n : ℕ) : DecidableEq (FreeMonoid (Fin n)) :=
  FreeMonoid.toListEquiv.decidableEq

/-! ### Full Fock Space $F^2(H_n)$ -/

/-- The full Fock space $F^2(H_n) = \ell^2(\mathbb{F}_n^+, \mathbb{C})$. -/
abbrev FullFockSpace (n : ℕ) : Type :=
  lp (fun _ : FreeMonoid (Fin n) ↦ ℂ) 2

/-- The canonical orthonormal basis vector $e_\alpha \in F^2(H_n)$ indexed by a word $\alpha$. -/
noncomputable def fockBasisVec (n : ℕ) (α : FreeMonoid (Fin n)) : FullFockSpace n :=
  lp.single 2 α (1 : ℂ)

theorem fockBasisVec_def (n : ℕ) (α : FreeMonoid (Fin n)) :
    fockBasisVec n α = lp.single 2 α (1 : ℂ) := by rfl

/-- The canonical Hilbert basis $\{e_\alpha\}_{\alpha \in \mathbb{F}_n^+}$ of $F^2(H_n)$. -/
noncomputable def fockHilbertBasis (n : ℕ) :
    HilbertBasis (FreeMonoid (Fin n)) ℂ (FullFockSpace n) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (FullFockSpace n))

theorem fockHilbertBasis_def (n : ℕ) :
    fockHilbertBasis n = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (FullFockSpace n)) := by
  rfl

@[simp] theorem fockHilbertBasis_repr (n : ℕ) :
    (fockHilbertBasis n).repr = LinearIsometryEquiv.refl ℂ (FullFockSpace n) := by rfl

@[simp] theorem fockHilbertBasis_apply (n : ℕ) (α : FreeMonoid (Fin n)) :
    fockHilbertBasis n α = fockBasisVec n α := by
  rw [fockHilbertBasis_def, fockBasisVec_def]
  exact (HilbertBasis.repr_symm_single (fockHilbertBasis n) α).symm

@[simp] theorem fockBasisVec_apply (n : ℕ) (α β : FreeMonoid (Fin n)) :
    fockBasisVec n α β = if β = α then 1 else 0 := by
  rw [fockBasisVec_def, lp.single_apply, Pi.single_apply]

@[simp] theorem inner_fockBasisVec_left (n : ℕ) (α : FreeMonoid (Fin n)) (x : FullFockSpace n) :
    ⟪fockBasisVec n α, x⟫_ℂ = x α := by
  rw [fockBasisVec_def, lp.inner_single_left]; simp

theorem inner_fockBasisVec (n : ℕ) (α β : FreeMonoid (Fin n)) :
    ⟪fockBasisVec n α, fockBasisVec n β⟫_ℂ = if α = β then 1 else 0 := by
  rw [inner_fockBasisVec_left, fockBasisVec_apply, eq_comm]

@[simp] theorem norm_fockBasisVec (n : ℕ) (α : FreeMonoid (Fin n)) :
    ‖fockBasisVec n α‖ = 1 := by
  rw [fockBasisVec_def, lp.norm_single (by norm_num), norm_one]

@[simp] theorem fockBasisVec_ne_zero (n : ℕ) (α : FreeMonoid (Fin n)) :
    fockBasisVec n α ≠ 0 := fun h ↦ by simpa using congrArg norm h

theorem fockSpace_nontrivial (n : ℕ) : Nontrivial (FullFockSpace n) :=
  ⟨⟨fockBasisVec n 1, 0, fockBasisVec_ne_zero n 1⟩⟩

theorem fockSpace_not_finiteDimensional (n : ℕ) [NeZero n] :
    ¬ FiniteDimensional ℂ (FullFockSpace n) := by
  intro hfd
  let g : ℕ → FreeMonoid (Fin n) := fun k ↦ FreeMonoid.of (0 : Fin n) ^ k
  have hlen : ∀ k, (g k).toList.length = k := fun k ↦ by
    induction k with
    | zero => simp [g]
    | succ k ih => simp [g, pow_succ, ih]
  have hginj : Function.Injective g := fun a b h ↦ by
    simpa [hlen] using congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) h
  have horth : Orthonormal ℂ (fun k : ℕ ↦ fockBasisVec n (g k)) :=
    orthonormal_iff_ite.mpr fun a b ↦ by
      rw [inner_fockBasisVec]; by_cases h : a = b <;> simp [h, hginj.eq_iff]
  have hcard : Cardinal.aleph0 ≤ Module.rank ℂ (FullFockSpace n) := by
    simpa using horth.linearIndependent.cardinal_lift_le_rank
  exact (Module.rank_lt_aleph0 ℂ (FullFockSpace n)).not_ge hcard

/-- The vacuum vector $e_1 \in F^2(H_n)$. -/
noncomputable def fockVac (n : ℕ) : FullFockSpace n := fockBasisVec n 1

theorem fockVac_def (n : ℕ) : fockVac n = fockBasisVec n 1 := by rfl

/-- The rank-one orthogonal projection onto $\mathbb{C} e_1 \subseteq F^2(H_n)$. -/
noncomputable def vacProj (n : ℕ) : FullFockSpace n →L[ℂ] FullFockSpace n :=
  InnerProductSpace.rankOne ℂ (fockVac n) (fockVac n)

theorem vacProj_def (n : ℕ) :
    vacProj n = InnerProductSpace.rankOne ℂ (fockVac n) (fockVac n) := by rfl

@[simp] theorem vacProj_apply (n : ℕ) (x : FullFockSpace n) :
    vacProj n x = x 1 • fockVac n := by
  rw [vacProj_def, InnerProductSpace.rankOne_apply, fockVac_def, inner_fockBasisVec_left]

theorem vacProj_apply_fockBasisVec (n : ℕ) (α : FreeMonoid (Fin n)) :
    vacProj n (fockBasisVec n α) = if α = 1 then fockVac n else 0 := by
  rw [vacProj_apply, fockBasisVec_apply]; by_cases h : α = 1 <;> simp [h, eq_comm]

theorem vacProj_isStarProjection (n : ℕ) : IsStarProjection (vacProj n) := by
  rw [vacProj_def]
  exact InnerProductSpace.isStarProjection_rankOne_self (by rw [fockVac_def, norm_fockBasisVec])

theorem vacProj_selfAdjoint (n : ℕ) : IsSelfAdjoint (vacProj n) :=
  (vacProj_isStarProjection n).isSelfAdjoint

@[simp] theorem vacProj_mul_self (n : ℕ) : vacProj n * vacProj n = vacProj n :=
  (vacProj_isStarProjection n).isIdempotentElem

/-! ### Left and Right Creation Operators $S_i, R_i$ -/

private theorem orthonormal_leftShift (n : ℕ) (i : Fin n) :
    Orthonormal ℂ (fun α : FreeMonoid (Fin n) ↦ fockBasisVec n (FreeMonoid.of i * α)) :=
  orthonormal_iff_ite.mpr fun _ _ ↦ by simp

private theorem orthonormal_rightShift (n : ℕ) (i : Fin n) :
    Orthonormal ℂ (fun α : FreeMonoid (Fin n) ↦ fockBasisVec n (α * FreeMonoid.of i)) :=
  orthonormal_iff_ite.mpr fun _ _ ↦ by simp

/-- Left creation operator $S_i$ on $F^2(H_n)$, sending $e_\alpha$ to $e_{g_i \alpha}$. -/
noncomputable def leftCreation (n : ℕ) (i : Fin n) : FullFockSpace n →L[ℂ] FullFockSpace n :=
  (orthonormal_leftShift n i).orthogonalFamily.linearIsometry.toContinuousLinearMap

/-- Right creation operator $R_i$ on $F^2(H_n)$, sending $e_\alpha$ to $e_{\alpha g_i}$. -/
noncomputable def rightCreation (n : ℕ) (i : Fin n) : FullFockSpace n →L[ℂ] FullFockSpace n :=
  (orthonormal_rightShift n i).orthogonalFamily.linearIsometry.toContinuousLinearMap

@[simp] theorem leftCreation_apply_basis (n : ℕ) (i : Fin n) (α : FreeMonoid (Fin n)) :
    leftCreation n i (fockBasisVec n α) = fockBasisVec n (FreeMonoid.of i * α) := by
  change (orthonormal_leftShift n i).orthogonalFamily.linearIsometry (lp.single 2 α 1) = _
  rw [OrthogonalFamily.linearIsometry_apply_single]; simp [LinearIsometry.toSpanSingleton_apply]

theorem leftCreation_isometry (n : ℕ) (i : Fin n) : Isometry (leftCreation n i) :=
  (orthonormal_leftShift n i).orthogonalFamily.linearIsometry.isometry

@[simp] theorem rightCreation_apply_basis (n : ℕ) (i : Fin n) (α : FreeMonoid (Fin n)) :
    rightCreation n i (fockBasisVec n α) = fockBasisVec n (α * FreeMonoid.of i) := by
  change (orthonormal_rightShift n i).orthogonalFamily.linearIsometry (lp.single 2 α 1) = _
  rw [OrthogonalFamily.linearIsometry_apply_single]; simp [LinearIsometry.toSpanSingleton_apply]

theorem rightCreation_isometry (n : ℕ) (i : Fin n) : Isometry (rightCreation n i) :=
  (orthonormal_rightShift n i).orthogonalFamily.linearIsometry.isometry

private theorem fock_ext_inner {n : ℕ} {x y : FullFockSpace n}
    (h : ∀ α : FreeMonoid (Fin n), ⟪fockBasisVec n α, x⟫_ℂ = ⟪fockBasisVec n α, y⟫_ℂ) :
    x = y := by ext α; simpa only [inner_fockBasisVec_left] using h α

private theorem fock_clm_ext {n : ℕ} {A B : FullFockSpace n →L[ℂ] FullFockSpace n}
    (h : ∀ α : FreeMonoid (Fin n), A (fockBasisVec n α) = B (fockBasisVec n α)) : A = B :=
  HilbertBasis.ext_inner_apply (fockHilbertBasis n) (fockHilbertBasis n) fun _ _ ↦ by simp [h]

@[simp] theorem leftCreation_adjoint_apply_basis (n : ℕ) (i : Fin n) (α : FreeMonoid (Fin n)) :
    (leftCreation n i).adjoint (fockBasisVec n (FreeMonoid.of i * α)) = fockBasisVec n α := by
  refine fock_ext_inner fun β ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, leftCreation_apply_basis]; simp

@[simp] theorem leftCreation_adjoint_apply_basis_of_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j)
    (α : FreeMonoid (Fin n)) :
    (leftCreation n i).adjoint (fockBasisVec n (FreeMonoid.of j * α)) = 0 := by
  refine fock_ext_inner fun β ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, leftCreation_apply_basis, inner_fockBasisVec,
    inner_zero_right]
  exact ite_eq_right_iff.mpr fun h ↦
    False.elim (hij ((by simpa using congrArg FreeMonoid.toList h : i = j ∧ _).1))

@[simp] theorem leftCreation_adjoint_apply_one (n : ℕ) (i : Fin n) :
    (leftCreation n i).adjoint (fockBasisVec n 1) = 0 := by
  refine fock_ext_inner fun β ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, leftCreation_apply_basis, inner_fockBasisVec,
    inner_zero_right]
  exact ite_eq_right_iff.mpr fun h ↦ by
    have := congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) h; simp at this

@[simp] theorem leftCreation_adjoint_comp_self (n : ℕ) (i : Fin n) :
    (leftCreation n i)† ∘L leftCreation n i = .id ℂ (FullFockSpace n) :=
  fock_clm_ext fun _ ↦ by simp

@[simp] theorem leftCreation_adjoint_comp_of_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (leftCreation n i)† ∘L leftCreation n j = 0 :=
  fock_clm_ext fun _ ↦ by simp [hij]

@[simp] theorem rightCreation_adjoint_comp_self (n : ℕ) (i : Fin n) :
    (rightCreation n i)† ∘L rightCreation n i = .id ℂ (FullFockSpace n) := by
  refine fock_clm_ext fun α ↦ fock_ext_inner fun β ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    rightCreation_apply_basis, rightCreation_apply_basis, ContinuousLinearMap.id_apply]; simp

theorem rightCreation_comm_leftCreation (n : ℕ) (i j : Fin n) :
    rightCreation n j ∘L leftCreation n i = leftCreation n i ∘L rightCreation n j :=
  fock_clm_ext fun _ ↦ by simp [mul_assoc]

/-! ### Word Operators $T_\alpha$ and Words of Fixed Length -/

section WordOp

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The word operator $T_\alpha = T_{i_1} \cdots T_{i_k}$ associated with an $n$-tuple $T$. -/
def wordOp (T : Fin n → (H →L[ℂ] H)) (α : FreeMonoid (Fin n)) : H →L[ℂ] H :=
  FreeMonoid.lift T α

theorem wordOp_def (T : Fin n → (H →L[ℂ] H)) (α : FreeMonoid (Fin n)) :
    wordOp T α = FreeMonoid.lift T α := by rfl

@[simp] theorem wordOp_one (T : Fin n → (H →L[ℂ] H)) : wordOp T 1 = 1 :=
  map_one (FreeMonoid.lift T)

@[simp] theorem wordOp_of (T : Fin n → (H →L[ℂ] H)) (i : Fin n) :
    wordOp T (FreeMonoid.of i) = T i := FreeMonoid.lift_eval_of T i

@[simp] theorem wordOp_mul (T : Fin n → (H →L[ℂ] H)) (α β : FreeMonoid (Fin n)) :
    wordOp T (α * β) = wordOp T α * wordOp T β := map_mul (FreeMonoid.lift T) α β

@[simp] theorem wordOp_smul (T : Fin n → (H →L[ℂ] H)) (c : ℂ) (α : FreeMonoid (Fin n)) :
    wordOp (fun i ↦ c • T i) α = c ^ α.toList.length • wordOp T α := by
  induction α using FreeMonoid.mulRecOn with
  | one => simp
  | of_mul i α ih =>
    rw [wordOp_mul, wordOp_of, ih, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ']
    simp

end WordOp

theorem wordOp_adjoint_mul {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : Fin n → (H →L[ℂ] H)) (α β : FreeMonoid (Fin n)) :
    (wordOp T (α * β))† = (wordOp T β)† * (wordOp T α)† := by
  rw [wordOp_mul, ← ContinuousLinearMap.star_eq_adjoint, star_mul]; rfl

@[simp] theorem wordOp_mapL_id {n : ℕ} {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T : Fin n → (H →L[ℂ] H)) (α : FreeMonoid (Fin n)) :
    wordOp (fun i ↦ HilbertTensor.mapL (T i) (.id ℂ G)) α =
      HilbertTensor.mapL (wordOp T α) (.id ℂ G) := by
  induction α using FreeMonoid.mulRecOn with
  | one => simp [ContinuousLinearMap.one_def, HilbertTensor.mapL_id_id]
  | of_mul i α ih =>
    rw [wordOp_mul, wordOp_of, ih, wordOp_mul, wordOp_of, ← HilbertTensor.mapL_mul]
    simp [ContinuousLinearMap.mul_def]

@[simp] theorem wordOp_starAlgHom {n : ℕ} {H G : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (π : (H →L[ℂ] H) →⋆ₐ[ℂ] (G →L[ℂ] G)) (T : Fin n → (H →L[ℂ] H))
    (α : FreeMonoid (Fin n)) :
    wordOp (fun i ↦ π (T i)) α = π (wordOp T α) := by
  rw [wordOp_def, wordOp_def]
  exact (FreeMonoid.hom_map_lift π.toMonoidHom T α).symm

/-- The finite set of all words of length `k` in `FreeMonoid (Fin n)`. -/
def wordsOfLength (n k : ℕ) : Finset (FreeMonoid (Fin n)) :=
  Finset.univ.image fun f : Fin k → Fin n ↦ FreeMonoid.ofList (List.ofFn f)

theorem wordsOfLength_def (n k : ℕ) :
    wordsOfLength n k =
      Finset.univ.image (fun f : Fin k → Fin n ↦ FreeMonoid.ofList (List.ofFn f)) := by rfl

@[simp] theorem mem_wordsOfLength_iff {n k : ℕ} {α : FreeMonoid (Fin n)} :
    α ∈ wordsOfLength n k ↔ α.toList.length = k := by
  rw [wordsOfLength_def, Finset.mem_image]
  refine ⟨by rintro ⟨f, -, rfl⟩; simp, fun h ↦
    ⟨fun i ↦ α.toList[i.1]'(by omega), Finset.mem_univ _,
      FreeMonoid.ext_iff.mpr (List.ext_getElem (by simp [h]) fun i hi _ ↦ by simp)⟩⟩

@[simp] theorem wordsOfLength_zero (n : ℕ) : wordsOfLength n 0 = {1} := by
  ext α; simp [FreeMonoid.ext_iff]

theorem wordsOfLength_succ (n k : ℕ) :
    wordsOfLength n (k + 1) =
      Finset.univ.biUnion fun i : Fin n ↦ (wordsOfLength n k).image (FreeMonoid.of i * ·) := by
  ext α
  simp only [mem_wordsOfLength_iff, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
    true_and]
  refine ⟨fun h ↦ ?_, by rintro ⟨i, β, hβ, rfl⟩; simp [hβ]⟩
  cases hα : α.toList with
  | nil => simp [hα] at h
  | cons i rest =>
    exact ⟨i, FreeMonoid.ofList rest, by simp [hα] at h; omega, by ext; simp [hα]⟩

@[simp] theorem card_wordsOfLength (n k : ℕ) : (wordsOfLength n k).card = n ^ k := by
  have hinj : Function.Injective (fun f : Fin k → Fin n ↦ FreeMonoid.ofList (List.ofFn f)) :=
    fun f g h ↦ List.ofFn_injective (congrArg FreeMonoid.toList h)
  rw [wordsOfLength_def, Finset.card_image_of_injective _ hinj]
  simp

/-! ### Noncommutative Formal Power Series, Formal Inverse, and Free Holomorphicity -/

section Series

variable {n : ℕ}

/-- Cauchy product of two noncommutative formal power series over `FreeMonoid (Fin n)`. -/
def seriesMul (a b : FreeMonoid (Fin n) → ℝ) (γ : FreeMonoid (Fin n)) : ℝ :=
  ∑ j ∈ Finset.range (γ.toList.length + 1),
    a (FreeMonoid.ofList (γ.toList.take j)) * b (FreeMonoid.ofList (γ.toList.drop j))

theorem seriesMul_def (a b : FreeMonoid (Fin n) → ℝ) (γ : FreeMonoid (Fin n)) :
    seriesMul a b γ = ∑ j ∈ Finset.range (γ.toList.length + 1),
      a (FreeMonoid.ofList (γ.toList.take j)) * b (FreeMonoid.ofList (γ.toList.drop j)) := by rfl

theorem seriesMul_assoc (a b c : FreeMonoid (Fin n) → ℝ) (γ : FreeMonoid (Fin n)) :
    seriesMul (seriesMul a b) c γ = seriesMul a (seriesMul b c) γ := by
  set l := γ.toList
  have h1 : ∀ j ∈ Finset.range (l.length + 1),
      seriesMul a b (FreeMonoid.ofList (l.take j)) * c (FreeMonoid.ofList (l.drop j)) =
      ∑ i ∈ Finset.range (j + 1), a (FreeMonoid.ofList (l.take i)) *
        b (FreeMonoid.ofList ((l.drop i).take (j - i))) * c (FreeMonoid.ofList (l.drop j)) :=
    fun j hj ↦ by
      have hjl : j ≤ l.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [seriesMul_def, FreeMonoid.toList_ofList, List.length_take_of_le hjl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [List.take_take, Nat.min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
        List.drop_take]
  have h2 : ∀ i ∈ Finset.range (l.length + 1),
      a (FreeMonoid.ofList (l.take i)) * seriesMul b c (FreeMonoid.ofList (l.drop i)) =
      ∑ k ∈ Finset.range (l.length - i + 1), a (FreeMonoid.ofList (l.take i)) *
        b (FreeMonoid.ofList ((l.drop i).take k)) * c (FreeMonoid.ofList (l.drop (i + k))) :=
    fun i _ ↦ by
      rw [seriesMul_def, FreeMonoid.toList_ofList, List.length_drop, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [List.drop_drop, mul_assoc]
  rw [seriesMul_def, seriesMul_def, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩)
    (fun ⟨j, i⟩ hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; exact ⟨by omega, by omega⟩)
    (fun ⟨i, k⟩ hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; exact ⟨by omega, by omega⟩)
    (fun ⟨j, i⟩ hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
    (fun ⟨i, k⟩ hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
    (fun ⟨j, i⟩ hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_range] at hp; simp [show i + (j - i) = j by omega])

/-- Formal inverse $g^{-1}$ of $g = 1 + \sum_{|\alpha| \ge 1} b_\alpha Z_\alpha$,
defined recursively by word length. -/
def formalInv (b : FreeMonoid (Fin n) → ℝ) (γ : FreeMonoid (Fin n)) : ℝ :=
  if γ.toList.length = 0 then 1
  else -∑ j : Fin γ.toList.length,
    formalInv b (FreeMonoid.ofList (γ.toList.take j.1)) *
      b (FreeMonoid.ofList (γ.toList.drop j.1))
termination_by γ.toList.length
decreasing_by
  simp only [List.length_take]
  exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) j.2

@[simp] theorem formalInv_one (b : FreeMonoid (Fin n) → ℝ) : formalInv b 1 = 1 := by
  rw [formalInv]; simp

theorem formalInv_eq_neg_sum (b : FreeMonoid (Fin n) → ℝ) {γ : FreeMonoid (Fin n)} (hγ : γ ≠ 1) :
    formalInv b γ = -∑ j ∈ Finset.range γ.toList.length,
      formalInv b (FreeMonoid.ofList (γ.toList.take j)) *
        b (FreeMonoid.ofList (γ.toList.drop j)) := by
  have hlen : γ.toList.length ≠ 0 := fun h ↦
    hγ (FreeMonoid.ext_iff.mpr (List.eq_nil_of_length_eq_zero h))
  conv_lhs => rw [formalInv]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlen,
    Fin.sum_univ_eq_sum_range fun j ↦
      formalInv b (FreeMonoid.ofList (γ.toList.take j)) *
        b (FreeMonoid.ofList (γ.toList.drop j))]

theorem formalInv_of (b : FreeMonoid (Fin n) → ℝ) (i : Fin n) :
    formalInv b (FreeMonoid.of i) = -b (FreeMonoid.of i) := by
  rw [formalInv_eq_neg_sum b (FreeMonoid.of_ne_one i)]; simp

theorem seriesMul_formalInv_left {b : FreeMonoid (Fin n) → ℝ} (hb : b 1 = 1)
    (γ : FreeMonoid (Fin n)) :
    seriesMul (formalInv b) b γ = if γ = 1 then 1 else 0 := by
  by_cases hγ : γ = 1
  · subst hγ; simp [seriesMul_def, hb]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hγ, seriesMul_def, Finset.sum_range_succ,
      List.take_length, List.drop_length, FreeMonoid.ofList_toList, FreeMonoid.ofList_nil, hb,
      mul_one, formalInv_eq_neg_sum b hγ, add_neg_cancel]

private theorem seriesMul_delta_left (a : FreeMonoid (Fin n) → ℝ) (γ : FreeMonoid (Fin n)) :
    seriesMul (fun α ↦ if α = 1 then 1 else 0) a γ = a γ := by
  rw [seriesMul_def, Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    have hjl : j ≤ γ.toList.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : FreeMonoid.ofList (γ.toList.take j) ≠ 1 := fun h ↦ by
      have hlen := congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) h
      simp only [List.length_take_of_le hjl, FreeMonoid.toList_one, List.length_nil] at hlen; omega
    simp [hne]
  · simp

private theorem seriesMul_delta_right (a : FreeMonoid (Fin n) → ℝ) (γ : FreeMonoid (Fin n)) :
    seriesMul a (fun α ↦ if α = 1 then 1 else 0) γ = a γ := by
  rw [seriesMul_def, Finset.sum_eq_single γ.toList.length]
  · simp
  · intro j hj hne
    have hlt : j < γ.toList.length := by have := Finset.mem_range.mp hj; omega
    have hne' : FreeMonoid.ofList (γ.toList.drop j) ≠ 1 := fun h ↦ by
      have hlen := congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) h
      simp only [List.length_drop, FreeMonoid.toList_one, List.length_nil] at hlen; omega
    simp [hne']
  · simp

theorem formalInv_formalInv {b : FreeMonoid (Fin n) → ℝ} (hb : b 1 = 1) (γ : FreeMonoid (Fin n)) :
    formalInv (formalInv b) γ = b γ := by
  have h1 : seriesMul (formalInv (formalInv b)) (seriesMul (formalInv b) b) γ =
      formalInv (formalInv b) γ := by
    rw [show seriesMul (formalInv b) b = fun α ↦ if α = 1 then 1 else 0 from
      funext (seriesMul_formalInv_left hb), seriesMul_delta_right]
  have h2 : seriesMul (seriesMul (formalInv (formalInv b)) (formalInv b)) b γ = b γ := by
    rw [show seriesMul (formalInv (formalInv b)) (formalInv b) = fun α ↦ if α = 1 then 1 else 0
      from funext (seriesMul_formalInv_left (formalInv_one b)), seriesMul_delta_left]
  rw [← h1, ← seriesMul_assoc, h2]

theorem seriesMul_formalInv_right {b : FreeMonoid (Fin n) → ℝ} (hb : b 1 = 1)
    (γ : FreeMonoid (Fin n)) :
    seriesMul b (formalInv b) γ = if γ = 1 then 1 else 0 := by
  have h := seriesMul_formalInv_left (formalInv_one b) γ
  rwa [show formalInv (formalInv b) = b from funext (formalInv_formalInv hb)] at h

theorem formalInv_unique_left {a b : FreeMonoid (Fin n) → ℝ} (hb : b 1 = 1)
    (h : ∀ γ, seriesMul a b γ = if γ = 1 then 1 else 0) (γ : FreeMonoid (Fin n)) :
    a γ = formalInv b γ := by
  have h1 : seriesMul a (seriesMul b (formalInv b)) γ = a γ := by
    rw [show seriesMul b (formalInv b) = fun α ↦ if α = 1 then 1 else 0 from
      funext (seriesMul_formalInv_right hb), seriesMul_delta_right]
  have h2 : seriesMul (seriesMul a b) (formalInv b) γ = formalInv b γ := by
    rw [show seriesMul a b = fun α ↦ if α = 1 then 1 else 0 from funext h, seriesMul_delta_left]
  rw [← h1, ← seriesMul_assoc, h2]

theorem formalInv_unique_right {a b : FreeMonoid (Fin n) → ℝ} (hb : b 1 = 1)
    (h : ∀ γ, seriesMul b a γ = if γ = 1 then 1 else 0) (γ : FreeMonoid (Fin n)) :
    a γ = formalInv b γ := by
  have h1 : seriesMul (seriesMul (formalInv b) b) a γ = a γ := by
    rw [show seriesMul (formalInv b) b = fun α ↦ if α = 1 then 1 else 0 from
      funext (seriesMul_formalInv_left hb), seriesMul_delta_left]
  have h2 : seriesMul (formalInv b) (seriesMul b a) γ = formalInv b γ := by
    rw [show seriesMul b a = fun α ↦ if α = 1 then 1 else 0 from funext h, seriesMul_delta_right]
  rw [← h1, seriesMul_assoc, h2]

/-- A formal power series with real coefficients `b` is free holomorphic near the origin. -/
def IsFreeHolomorphic (b : FreeMonoid (Fin n) → ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ k : ℕ, 1 ≤ k → ∑ α ∈ wordsOfLength n k, (b α) ^ 2 ≤ R ^ (2 * k)

theorem isFreeHolomorphic_iff (b : FreeMonoid (Fin n) → ℝ) :
    IsFreeHolomorphic b ↔
      ∃ R : ℝ, 0 < R ∧ ∀ k : ℕ, 1 ≤ k → ∑ α ∈ wordsOfLength n k, (b α) ^ 2 ≤ R ^ (2 * k) := by
  rfl

theorem isFreeHolomorphic_iff_limsup_lt_top (b : FreeMonoid (Fin n) → ℝ) :
    IsFreeHolomorphic b ↔
      Filter.limsup (fun k : ℕ ↦
        ENNReal.ofReal ((∑ α ∈ wordsOfLength n k, (b α) ^ 2) ^ ((1 : ℝ) / (2 * k))))
        Filter.atTop < ⊤ := by
  let s : ℕ → ℝ := fun k ↦ ∑ α ∈ wordsOfLength n k, (b α) ^ 2
  have hs0 : ∀ k, 0 ≤ s k := fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · rintro ⟨R, hR, hbound⟩
    refine (Filter.limsup_le_of_le (a := ENNReal.ofReal R) (by isBoundedDefault) ?_).trans_lt
      ENNReal.ofReal_lt_top
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    refine ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow (hs0 k) (hbound k hk) (by positivity)).trans_eq ?_)
    have hkpos : (0 : ℝ) < 2 * k := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le,
      show ((2 * k : ℕ) : ℝ) * ((1 : ℝ) / (2 * k)) = 1 by have := hkpos.ne'; push_cast; field_simp,
      Real.rpow_one]
  · intro hlt
    set L := Filter.limsup (fun k : ℕ ↦ ENNReal.ofReal (s k ^ ((1 : ℝ) / (2 * k)))) Filter.atTop
    let R₁ : ℝ := L.toReal + 1
    have hR₁ : 0 < R₁ := by positivity
    have hLlt : L < ENNReal.ofReal R₁ := by
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hR₁).mpr (by linarith)
    rcases Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hLlt) with ⟨N, hN⟩
    let f : ℕ → ℝ := fun k ↦ s k ^ ((1 : ℝ) / (2 * k))
    have hf0 : ∀ k, 0 ≤ f k := fun k ↦ Real.rpow_nonneg (hs0 k) _
    let R : ℝ := R₁ + ∑ k ∈ Finset.Ico 1 (max N 1), f k
    refine ⟨R, add_pos_of_pos_of_nonneg hR₁ (Finset.sum_nonneg fun k _ ↦ hf0 k), fun k hk ↦ ?_⟩
    have hbase : f k ≤ R := by
      by_cases hkm : k < max N 1
      · have := Finset.single_le_sum (f := f) (fun j _ ↦ hf0 j) (Finset.mem_Ico.mpr ⟨hk, hkm⟩)
        linarith
      · have := ((ENNReal.ofReal_lt_ofReal_iff hR₁).mp
          (hN k (le_trans (le_max_left N 1) (not_lt.mp hkm)))).le
        have := Finset.sum_nonneg (s := Finset.Ico 1 (max N 1)) fun j _ ↦ hf0 j; linarith
    have hpow := Real.rpow_le_rpow (hf0 k) hbase (show (0 : ℝ) ≤ (2 * k : ℕ) by positivity)
    rw [← Real.rpow_mul (hs0 k), Real.rpow_natCast,
      show (1 : ℝ) / (2 * k) * ((2 * k : ℕ) : ℝ) = 1 by
        have : (2 * (k : ℝ)) ≠ 0 := by positivity
        push_cast; field_simp,
      Real.rpow_one] at hpow
    exact hpow

end Series

/-! ### Weighted Left Creation Operators, Admissible and Regular Functions -/

section Weights

variable {n : ℕ}

/-- A weight sequence `b : FreeMonoid (Fin n) → ℝ` is positive with bounded step ratios. -/
def HasPositiveBoundedWeights (b : FreeMonoid (Fin n) → ℝ) : Prop :=
  b 1 = 1 ∧ (∀ α, 0 < b α) ∧
    ∀ i : Fin n, BddAbove (Set.range fun α ↦ b α / b (FreeMonoid.of i * α))

theorem hasPositiveBoundedWeights_iff (b : FreeMonoid (Fin n) → ℝ) :
    HasPositiveBoundedWeights b ↔ b 1 = 1 ∧ (∀ α, 0 < b α) ∧
      ∀ i : Fin n, BddAbove (Set.range fun α ↦ b α / b (FreeMonoid.of i * α)) := by rfl

private noncomputable def diagOp (d : FreeMonoid (Fin n) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ α, ‖d α‖ ≤ C) : FullFockSpace n →L[ℂ] FullFockSpace n :=
  let toFun : FullFockSpace n → FullFockSpace n := fun x ↦
    ⟨fun α ↦ d α * x α, (lp.memℓp ((C : ℂ) • x)).mono' fun α ↦ by
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hd α) (norm_nonneg _)⟩
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun x y ↦ by ext α; change d α * (x α + y α) = d α * x α + d α * y α; ring
      map_smul' := fun c x ↦ by ext α; change d α * (c * x α) = c * (d α * x α); ring }
    C fun x ↦ by
      change ‖toFun x‖ ≤ C * ‖x‖
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      have hsq : ‖toFun x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        have h1 := lp.norm_rpow_eq_tsum h2 (toFun x)
        have hx := lp.norm_rpow_eq_tsum h2 x
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 hx
        rw [h1, mul_pow, hx, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun α ↦ ?_)
          (by simpa using (lp.hasSum_norm h2 (toFun x)).summable)
          (((lp.hasSum_norm h2 x).summable.mul_left (C ^ 2)).congr fun α ↦ by simp)
        change ‖d α * x α‖ ^ 2 ≤ C ^ 2 * ‖x α‖ ^ 2
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq' (by linarith [norm_nonneg (d α)]) (hd α)) (sq_nonneg _)
      nlinarith [norm_nonneg (toFun x), mul_nonneg hC (norm_nonneg x)]

private theorem diagOp_apply_basis (d : FreeMonoid (Fin n) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ α, ‖d α‖ ≤ C) (α : FreeMonoid (Fin n)) :
    diagOp d C hC hd (fockBasisVec n α) = d α • fockBasisVec n α := by
  ext β
  change d β * fockBasisVec n α β = (d α • fockBasisVec n α) β
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockBasisVec_apply]
  split_ifs with h
  · subst h; simp
  · simp

private theorem diagOp_norm_le (d : FreeMonoid (Fin n) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ α, ‖d α‖ ≤ C) : ‖diagOp d C hC hd‖ ≤ C := by
  unfold diagOp; exact LinearMap.mkContinuous_norm_le _ hC _

/-- The diagonal weight operator $D_i e_\alpha = \sqrt{b_\alpha / b_{g_i \alpha}} e_\alpha$. -/
noncomputable def weightDiag (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (i : Fin n) : FullFockSpace n →L[ℂ] FullFockSpace n :=
  diagOp (fun α ↦ (Real.sqrt (b α / b (FreeMonoid.of i * α)) : ℂ))
    (Real.sqrt (sSup (Set.range fun α ↦ b α / b (FreeMonoid.of i * α))))
    (Real.sqrt_nonneg _)
    (fun α ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (le_csSup (hb.2.2 i) ⟨α, rfl⟩))

@[simp] theorem weightDiag_apply_basis (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (i : Fin n) (α : FreeMonoid (Fin n)) :
    weightDiag b hb i (fockBasisVec n α) =
      (Real.sqrt (b α / b (FreeMonoid.of i * α)) : ℂ) • fockBasisVec n α :=
  diagOp_apply_basis _ _ _ _ α

theorem weightDiag_selfAdjoint (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (i : Fin n) : IsSelfAdjoint (weightDiag b hb i) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine fock_clm_ext fun α ↦ fock_ext_inner fun β ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, weightDiag_apply_basis, weightDiag_apply_basis,
    inner_smul_left, inner_smul_right, inner_fockBasisVec, Complex.conj_ofReal]
  split_ifs with h
  · subst h; rfl
  · simp

theorem weightDiag_norm_le (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (i : Fin n) :
    ‖weightDiag b hb i‖ ≤ Real.sqrt (sSup (Set.range fun α ↦ b α / b (FreeMonoid.of i * α))) :=
  diagOp_norm_le _ _ _ _

/-- The $i$-th weighted left creation operator $W_i = S_i D_i$ on $F^2(H_n)$. -/
noncomputable def weightedLeftCreation (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (i : Fin n) : FullFockSpace n →L[ℂ] FullFockSpace n :=
  leftCreation n i ∘L weightDiag b hb i

theorem weightedLeftCreation_def (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (i : Fin n) : weightedLeftCreation b hb i = leftCreation n i ∘L weightDiag b hb i := by rfl

@[simp] theorem weightedLeftCreation_apply_basis (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (i : Fin n) (α : FreeMonoid (Fin n)) :
    weightedLeftCreation b hb i (fockBasisVec n α) =
      (Real.sqrt (b α / b (FreeMonoid.of i * α)) : ℂ) • fockBasisVec n (FreeMonoid.of i * α) := by
  rw [weightedLeftCreation_def, ContinuousLinearMap.comp_apply, weightDiag_apply_basis,
    map_smul, leftCreation_apply_basis]

@[simp] theorem weightedLeftCreation_adjoint_apply_basis (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (i : Fin n) (α : FreeMonoid (Fin n)) :
    (weightedLeftCreation b hb i).adjoint (fockBasisVec n (FreeMonoid.of i * α)) =
      (Real.sqrt (b α / b (FreeMonoid.of i * α)) : ℂ) • fockBasisVec n α := by
  rw [weightedLeftCreation_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    leftCreation_adjoint_apply_basis,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (weightDiag_selfAdjoint b hb i),
    weightDiag_apply_basis]

@[simp] theorem weightedLeftCreation_adjoint_apply_basis_of_ne (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) {i j : Fin n} (hij : i ≠ j) (α : FreeMonoid (Fin n)) :
    (weightedLeftCreation b hb i).adjoint (fockBasisVec n (FreeMonoid.of j * α)) = 0 := by
  rw [weightedLeftCreation_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    leftCreation_adjoint_apply_basis_of_ne n hij, map_zero]

@[simp] theorem weightedLeftCreation_adjoint_apply_one (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (i : Fin n) :
    (weightedLeftCreation b hb i).adjoint (fockBasisVec n 1) = 0 := by
  rw [weightedLeftCreation_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    leftCreation_adjoint_apply_one, map_zero]

@[simp] theorem wordOp_weightedLeftCreation_apply_basis (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (α β : FreeMonoid (Fin n)) :
    wordOp (weightedLeftCreation b hb) α (fockBasisVec n β) =
      (Real.sqrt (b β / b (α * β)) : ℂ) • fockBasisVec n (α * β) := by
  induction α using FreeMonoid.mulRecOn with
  | one => simp [div_self (hb.2.1 β).ne']
  | of_mul i α ih =>
    rw [wordOp_mul, wordOp_of, mul_apply_eq_comp, ih, map_smul,
      weightedLeftCreation_apply_basis, smul_smul, mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg (hb.2.1 _).le (hb.2.1 _).le)]
    have hne : b (α * β) ≠ 0 := (hb.2.1 (α * β)).ne'
    congr 2; field_simp

theorem wordOp_weightedLeftCreation_apply_vac (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (α : FreeMonoid (Fin n)) :
    wordOp (weightedLeftCreation b hb) α (fockVac n) =
      (((Real.sqrt (b α))⁻¹ : ℝ) : ℂ) • fockBasisVec n α := by
  rw [fockVac_def, wordOp_weightedLeftCreation_apply_basis, mul_one, hb.1, one_div, Real.sqrt_inv]

@[simp] theorem wordOp_weightedLeftCreation_adjoint_apply_basis (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (α β : FreeMonoid (Fin n)) :
    (wordOp (weightedLeftCreation b hb) α).adjoint (fockBasisVec n (α * β)) =
      (Real.sqrt (b β / b (α * β)) : ℂ) • fockBasisVec n β := by
  refine fock_ext_inner fun δ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, wordOp_weightedLeftCreation_apply_basis,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  by_cases h : δ = β <;> simp [h]

theorem wordOp_weightedLeftCreation_adjoint_apply_of_not_prefix (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) {α γ : FreeMonoid (Fin n)} (h : ∀ β, γ ≠ α * β) :
    (wordOp (weightedLeftCreation b hb) α).adjoint (fockBasisVec n γ) = 0 := by
  refine fock_ext_inner fun δ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, wordOp_weightedLeftCreation_apply_basis,
    inner_smul_left, inner_fockBasisVec, inner_zero_right,
    ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm (h δ), mul_zero]

theorem wordOp_weightedLeftCreation_mul_adjoint_apply_basis (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (α β : FreeMonoid (Fin n)) :
    (wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) α)†)
      (fockBasisVec n (α * β)) =
      ((b β / b (α * β) : ℝ) : ℂ) • fockBasisVec n (α * β) := by
  rw [mul_apply_eq_comp, wordOp_weightedLeftCreation_adjoint_apply_basis, map_smul,
    wordOp_weightedLeftCreation_apply_basis, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (hb.2.1 _).le (hb.2.1 _).le)]

theorem wordOp_weightedLeftCreation_mul_adjoint_apply_of_not_prefix (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) {α γ : FreeMonoid (Fin n)} (h : ∀ β, γ ≠ α * β) :
    (wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) α)†)
      (fockBasisVec n γ) = 0 := by
  rw [mul_apply_eq_comp, wordOp_weightedLeftCreation_adjoint_apply_of_not_prefix b hb h, map_zero]

@[simp] theorem weightedLeftCreation_adjoint_comp_of_ne (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) {i j : Fin n} (hij : i ≠ j) :
    (weightedLeftCreation b hb i)† ∘L weightedLeftCreation b hb j = 0 :=
  fock_clm_ext fun _ ↦ by simp [hij]

theorem weightedLeftCreation_norm_le (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (i : Fin n) :
    ‖weightedLeftCreation b hb i‖ ≤
      Real.sqrt (sSup (Set.range fun α ↦ b α / b (FreeMonoid.of i * α))) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ by
    rw [weightedLeftCreation_def, ContinuousLinearMap.comp_apply,
      (leftCreation_isometry n i).norm_map_of_map_zero (map_zero _)]
    exact (weightDiag b hb i).le_of_opNorm_le (weightDiag_norm_le b hb i) x

/-- The $k$-th partial sum $\sum_{p=0}^k \sum_{|\alpha|=p} a_\alpha T_\alpha T_\alpha^*$. -/
noncomputable def defectPartialSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) (k : ℕ) :
    H →L[ℂ] H :=
  ∑ p ∈ Finset.range (k + 1),
    ∑ α ∈ wordsOfLength n p, (a α : ℂ) • (wordOp T α * (wordOp T α)†)

theorem defectPartialSum_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) (k : ℕ) :
    defectPartialSum a T k = ∑ p ∈ Finset.range (k + 1),
      ∑ α ∈ wordsOfLength n p, (a α : ℂ) • (wordOp T α * (wordOp T α)†) := by rfl

theorem defectPartialSum_selfAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (a : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) (k : ℕ) :
    IsSelfAdjoint (defectPartialSum a T k) := by
  rw [defectPartialSum_def, IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [star_smul, star_mul, ContinuousLinearMap.star_eq_adjoint]

theorem defectPartialSum_weightedLeftCreation_apply_basis (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (a : FreeMonoid (Fin n) → ℝ) (k : ℕ)
    (γ : FreeMonoid (Fin n)) :
    defectPartialSum a (weightedLeftCreation b hb) k (fockBasisVec n γ) =
      (((∑ p ∈ Finset.range (min (k + 1) (γ.toList.length + 1)),
        a (FreeMonoid.ofList (γ.toList.take p)) *
          b (FreeMonoid.ofList (γ.toList.drop p))) / b γ : ℝ) : ℂ) • fockBasisVec n γ := by
  rw [defectPartialSum_def, sum_apply]
  have hterm : ∀ p ∈ Finset.range (k + 1),
      (∑ α ∈ wordsOfLength n p, (a α : ℂ) •
        (wordOp (weightedLeftCreation b hb) α * (wordOp (weightedLeftCreation b hb) α)†))
        (fockBasisVec n γ) =
      if p ≤ γ.toList.length then
        ((a (FreeMonoid.ofList (γ.toList.take p)) *
          (b (FreeMonoid.ofList (γ.toList.drop p)) / b γ) : ℝ) : ℂ) • fockBasisVec n γ
      else 0 := by
    intro p _
    rw [sum_apply]
    split_ifs with hp
    · let α₀ : FreeMonoid (Fin n) := FreeMonoid.ofList (γ.toList.take p)
      let β₀ : FreeMonoid (Fin n) := FreeMonoid.ofList (γ.toList.drop p)
      have hγ : γ = α₀ * β₀ := by ext; simp [α₀, β₀, List.take_append_drop]
      rw [Finset.sum_eq_single α₀]
      · rw [smul_apply, hγ, wordOp_weightedLeftCreation_mul_adjoint_apply_basis, ← hγ, smul_smul,
          Complex.ofReal_mul]
      · intro α hα hne
        rw [smul_apply, wordOp_weightedLeftCreation_mul_adjoint_apply_of_not_prefix b hb, smul_zero]
        intro β hEq; apply hne; ext
        have hlist := congrArg FreeMonoid.toList hEq
        simp [α₀, hlist, mem_wordsOfLength_iff.mp hα]
      · intro hnot; exact absurd (mem_wordsOfLength_iff.mpr (by simp [α₀, hp])) hnot
    · refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [smul_apply, wordOp_weightedLeftCreation_mul_adjoint_apply_of_not_prefix b hb, smul_zero]
      intro β hEq
      have hlist := congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) hEq
      simp only [FreeMonoid.toList_mul, List.length_append, mem_wordsOfLength_iff.mp hα] at hlist
      omega
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilt : (Finset.range (k + 1)).filter (· ≤ γ.toList.length) =
      Finset.range (min (k + 1) (γ.toList.length + 1)) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_min]; omega
  rw [hfilt, ← Finset.sum_smul]
  congr 1; rw [← Complex.ofReal_sum]; congr 1
  simp only [← mul_div_assoc, ← Finset.sum_div]

/-- A formal power series $g$ with coefficients `b` is admissible for operator model theory. -/
def IsAdmissible (b : FreeMonoid (Fin n) → ℝ) : Prop :=
  ∃ hb : HasPositiveBoundedWeights b, IsFreeHolomorphic b ∧
    BddAbove (Set.range fun k : ℕ ↦
      ‖defectPartialSum (formalInv b) (weightedLeftCreation b hb) k‖)

theorem isAdmissible_iff (b : FreeMonoid (Fin n) → ℝ) :
    IsAdmissible b ↔ ∃ hb : HasPositiveBoundedWeights b, IsFreeHolomorphic b ∧
      BddAbove (Set.range fun k : ℕ ↦
        ‖defectPartialSum (formalInv b) (weightedLeftCreation b hb) k‖) := by rfl

/-- A formal power series $g$ with coefficients `b` defines a regular noncommutative domain. -/
def IsRegular (b : FreeMonoid (Fin n) → ℝ) : Prop :=
  HasPositiveBoundedWeights b ∧ IsFreeHolomorphic b ∧
    (∀ α, α ≠ 1 → formalInv b α ≤ 0) ∧ ∀ i : Fin n, formalInv b (FreeMonoid.of i) < 0

theorem isRegular_iff (b : FreeMonoid (Fin n) → ℝ) :
    IsRegular b ↔ HasPositiveBoundedWeights b ∧ IsFreeHolomorphic b ∧
      (∀ α, α ≠ 1 → formalInv b α ≤ 0) ∧ ∀ i : Fin n, formalInv b (FreeMonoid.of i) < 0 := by rfl

theorem IsRegular.isAdmissible {b : FreeMonoid (Fin n) → ℝ} (h : IsRegular b) :
    IsAdmissible b := by
  rcases h with ⟨hb, hhol, hnonpos, -⟩
  refine ⟨hb, hhol, 1, ?_⟩
  rintro _ ⟨k, rfl⟩
  let f : FreeMonoid (Fin n) → ℕ → ℝ := fun γ p ↦
    formalInv b (FreeMonoid.ofList (γ.toList.take p)) * b (FreeMonoid.ofList (γ.toList.drop p))
  let d : FreeMonoid (Fin n) → ℝ := fun γ ↦
    (∑ p ∈ Finset.range (min (k + 1) (γ.toList.length + 1)), f γ p) / b γ
  have hd_bounds : ∀ γ, 0 ≤ d γ ∧ d γ ≤ 1 := fun γ ↦ by
    have htail : ∀ p, 1 ≤ p → p ≤ γ.toList.length → f γ p ≤ 0 := fun p hp1 hplen ↦
      mul_nonpos_of_nonpos_of_nonneg (hnonpos _ fun h1 ↦ by
        have := congrArg (fun w : FreeMonoid (Fin n) ↦ w.toList.length) h1
        simp only [List.length_take_of_le hplen, FreeMonoid.toList_one, List.length_nil] at this
        omega) (hb.2.1 _).le
    refine ⟨div_nonneg ?_ (hb.2.1 γ).le, (div_le_one (hb.2.1 γ)).mpr ?_⟩
    · have hfull : 0 ≤ ∑ p ∈ Finset.range (γ.toList.length + 1), f γ p := by
        have h0 := seriesMul_formalInv_left hb.1 γ
        rw [seriesMul_def] at h0; rw [h0]; split_ifs <;> norm_num
      have hsub := Finset.range_mono (Nat.min_le_right (k + 1) (γ.toList.length + 1))
      have hsp := (Finset.sum_sdiff hsub (f := f γ)).symm
      have hsdiff : ∑ p ∈ Finset.range (γ.toList.length + 1) \
          Finset.range (min (k + 1) (γ.toList.length + 1)), f γ p ≤ 0 :=
        Finset.sum_nonpos fun p hp ↦ by
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hp
          exact htail p (by omega) (by omega)
      linarith
    · have h0 : 0 ∈ Finset.range (min (k + 1) (γ.toList.length + 1)) := by simp
      rw [← Finset.add_sum_erase _ _ h0, show f γ 0 = b γ by simp [f]]
      have hrest : ∑ p ∈ (Finset.range (min (k + 1) (γ.toList.length + 1))).erase 0, f γ p ≤ 0 :=
        Finset.sum_nonpos fun p hp ↦ by
          have hp0 := (Finset.mem_erase.mp hp).1
          have hplt := (Nat.lt_min.mp (Finset.mem_range.mp (Finset.mem_erase.mp hp).2)).2
          exact htail p (by omega) (by omega)
      linarith
  have heq : defectPartialSum (formalInv b) (weightedLeftCreation b hb) k =
      diagOp (fun γ ↦ (d γ : ℂ)) 1 zero_le_one (fun γ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hd_bounds γ).1]; exact (hd_bounds γ).2) :=
    fock_clm_ext fun γ ↦ by
      rw [defectPartialSum_weightedLeftCreation_apply_basis, diagOp_apply_basis]
  dsimp only; rw [heq]; exact diagOp_norm_le _ 1 zero_le_one _

end Weights

/-! ### Noncommutative Domains $\mathcal{D}_{g^{-1}}(\mathcal{H})$, Berezin Kernel, and Algebras -/

section NoncommDomain

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `Δ` is the weak-operator-topology defect operator $\Delta_{g^{-1}}(T, T^*)$ of `T`. -/
def HasDefectOp (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) (Δ : H →L[ℂ] H) : Prop :=
  Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (defectPartialSum (formalInv b) T k))
    atTop (𝓝 (ContinuousLinearMapWOT.ofCLM Δ))

theorem hasDefectOp_iff_inner (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H))
    (Δ : H →L[ℂ] H) :
    HasDefectOp b T Δ ↔
      ∀ x y : H, Tendsto (fun k ↦ ⟪x, defectPartialSum (formalInv b) T k y⟫_ℂ)
        atTop (𝓝 ⟪x, Δ y⟫_ℂ) := by
  change Tendsto _ _ _ ↔ _
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto, forall_comm]; rfl

theorem HasDefectOp.unique {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    {Δ₁ Δ₂ : H →L[ℂ] H} (h₁ : HasDefectOp b T Δ₁) (h₂ : HasDefectOp b T Δ₂) : Δ₁ = Δ₂ := by
  ext y; refine ext_inner_left ℂ fun x ↦ ?_
  exact tendsto_nhds_unique ((hasDefectOp_iff_inner b T Δ₁).mp h₁ x y)
    ((hasDefectOp_iff_inner b T Δ₂).mp h₂ x y)

theorem HasDefectOp.isSelfAdjoint {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    {Δ : H →L[ℂ] H} (h : HasDefectOp b T Δ) : IsSelfAdjoint Δ := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have h1 : Tendsto (fun k ↦ conj ⟪y, defectPartialSum (formalInv b) T k x⟫_ℂ) atTop
      (𝓝 (conj ⟪y, Δ x⟫_ℂ)) :=
    Complex.continuous_conj.continuousAt.tendsto.comp ((hasDefectOp_iff_inner b T Δ).mp h y x)
  simp only [inner_conj_symm] at h1
  have h1' : Tendsto (fun k ↦ ⟪x, defectPartialSum (formalInv b) T k y⟫_ℂ) atTop
      (𝓝 ⟪Δ x, y⟫_ℂ) :=
    h1.congr fun k ↦ (defectPartialSum_selfAdjoint (formalInv b) T k).isSymmetric x y
  exact (tendsto_nhds_unique ((hasDefectOp_iff_inner b T Δ).mp h x y) h1').symm

/-- The canonical defect operator $\Delta_{g^{-1}}(T, T^*)$, equal to `0` if the WOT limit
does not exist. -/
noncomputable def defectOp (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) : H →L[ℂ] H :=
  let _ := Classical.propDecidable (∃ Δ, HasDefectOp b T Δ)
  if h : ∃ Δ, HasDefectOp b T Δ then h.choose else 0

theorem defectOp_spec {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    (h : ∃ Δ, HasDefectOp b T Δ) : HasDefectOp b T (defectOp b T) := by
  unfold defectOp; dsimp only; split_ifs; exact h.choose_spec

theorem defectOp_eq_of_hasDefectOp {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    {Δ : H →L[ℂ] H} (h : HasDefectOp b T Δ) : defectOp b T = Δ :=
  (defectOp_spec ⟨Δ, h⟩).unique h

/-- Membership $T \in \mathcal{D}_{g^{-1}}(\mathcal{H})$ in the noncommutative domain. -/
def InNoncommDomain (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) : Prop :=
  ∃ Δ : H →L[ℂ] H, HasDefectOp b T Δ ∧ 0 ≤ Δ ∧
    ∃ S : H →L[ℂ] H, S ≤ 1 ∧
      HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
        ((b α : ℂ) • (wordOp T α * Δ * (wordOp T α)†)))
        (ContinuousLinearMapWOT.ofCLM S)

theorem inNoncommDomain_iff (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) :
    InNoncommDomain b T ↔ ∃ Δ : H →L[ℂ] H, HasDefectOp b T Δ ∧ 0 ≤ Δ ∧
      ∃ S : H →L[ℂ] H, S ≤ 1 ∧
        HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
          ((b α : ℂ) • (wordOp T α * Δ * (wordOp T α)†)))
          (ContinuousLinearMapWOT.ofCLM S) := by rfl

theorem InNoncommDomain.hasDefectOp {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    (hT : InNoncommDomain b T) : HasDefectOp b T (defectOp b T) := by
  rcases hT with ⟨Δ, hΔ, -⟩; exact defectOp_spec ⟨Δ, hΔ⟩

theorem InNoncommDomain.defectOp_nonneg {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    (hT : InNoncommDomain b T) : 0 ≤ defectOp b T := by
  rcases hT with ⟨Δ, hΔ, hΔ0, -⟩; rwa [defectOp_eq_of_hasDefectOp hΔ]

omit [CompleteSpace H] in
private theorem re_inner_self_sq (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

private theorem norm_sqrt_apply_sq {Δ : H →L[ℂ] H} (hΔ : 0 ≤ Δ) (y : H) :
    ‖CFC.sqrt Δ y‖ ^ 2 = (⟪y, Δ y⟫_ℂ).re := by
  have hsq : IsSelfAdjoint (CFC.sqrt Δ) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg Δ)).isSelfAdjoint
  have h1 : ⟪CFC.sqrt Δ y, CFC.sqrt Δ y⟫_ℂ = ⟪y, Δ y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp hsq, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, CFC.sqrt_mul_sqrt_self Δ hΔ]
  rw [← h1, re_inner_self_sq]

private theorem berezinTerm_inner_re (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H))
    {Δ : H →L[ℂ] H} (hΔ : 0 ≤ Δ) (α : FreeMonoid (Fin n)) (x : H) :
    (⟪x, ((b α : ℂ) • (wordOp T α * Δ * (wordOp T α)†)) x⟫_ℂ).re =
      b α * ‖CFC.sqrt Δ ((wordOp T α).adjoint x)‖ ^ 2 := by
  rw [smul_apply, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_apply_eq_comp, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_left, norm_sqrt_apply_sq hΔ]

private theorem berezinTerm_nonneg {b : FreeMonoid (Fin n) → ℝ} (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) {Δ : H →L[ℂ] H} (hΔ : 0 ≤ Δ) (α : FreeMonoid (Fin n)) :
    0 ≤ (b α : ℂ) • (wordOp T α * Δ * (wordOp T α)†) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have h1 : (wordOp T α * Δ * (wordOp T α)†).IsPositive := by
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hΔ).conj_adjoint (wordOp T α)
  exact h1.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (hb α))

omit [CompleteSpace H] in
private theorem ofCLM_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) :
    ContinuousLinearMapWOT.ofCLM (∑ i ∈ s, f i) = ∑ i ∈ s, ContinuousLinearMapWOT.ofCLM (f i) :=
  map_sum ContinuousLinearMapWOT.addEquiv.symm f s

theorem inNoncommDomain_iff_finset_sum_le {b : FreeMonoid (Fin n) → ℝ} (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) :
    InNoncommDomain b T ↔
      ∃ Δ : H →L[ℂ] H, HasDefectOp b T Δ ∧ 0 ≤ Δ ∧
        ∀ (x : H) (s : Finset (FreeMonoid (Fin n))),
          ∑ α ∈ s, b α * ‖CFC.sqrt Δ ((wordOp T α).adjoint x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  constructor
  · rintro ⟨Δ, hΔ, hΔ0, S, hS, hsum⟩
    refine ⟨Δ, hΔ, hΔ0, fun x s ↦ ?_⟩
    have hinner : HasSum (fun α ↦ ⟪x, ((b α : ℂ) • (wordOp T α * Δ * (wordOp T α)†)) x⟫_ℂ)
        ⟪x, S x⟫_ℂ :=
      ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hsum) x x).congr
        fun t ↦ by rw [← ofCLM_sum]; simp [sum_apply, inner_sum]
    have hre := Complex.reCLM.hasSum hinner
    simp only [Complex.reCLM_apply, berezinTerm_inner_re b T hΔ0] at hre
    have h1S : 0 ≤ (⟪x, (1 - S) x⟫_ℂ).re :=
      (ContinuousLinearMap.le_def.mp hS).re_inner_nonneg_right x
    simp only [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re,
      re_inner_self_sq, sub_nonneg] at h1S
    exact (hre.tsum_eq ▸ hre.summable.sum_le_tsum s fun α _ ↦
      mul_nonneg (hb α) (sq_nonneg _)).trans h1S
  · rintro ⟨Δ, hΔ, hΔ0, hbound⟩
    refine ⟨Δ, hΔ, hΔ0, ?_⟩
    let P : FreeMonoid (Fin n) → (H →L[ℂ] H) :=
      fun α ↦ (b α : ℂ) • (wordOp T α * Δ * (wordOp T α)†)
    let A : Finset (FreeMonoid (Fin n)) → (H →L[ℂ] H) := fun s ↦ ∑ α ∈ s, P α
    have hP0 : ∀ α, 0 ≤ P α := fun α ↦ berezinTerm_nonneg hb T hΔ0 α
    have hA0 : ∀ s, 0 ≤ A s := fun s ↦ ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_sum s fun α _ ↦
        ContinuousLinearMap.nonneg_iff_isPositive.mp (hP0 α))
    have hA1 : ∀ s, A s ≤ 1 := fun s ↦ by
      rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
      refine ⟨(IsSelfAdjoint.one _).sub
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (hA0 s)).isSelfAdjoint, fun x ↦ ?_⟩
      change 0 ≤ RCLike.re ⟪(1 - A s) x, x⟫_ℂ
      rw [inner_re_symm, RCLike.re_to_complex, sub_apply, one_apply_eq_self, inner_sub_right,
        Complex.sub_re, re_inner_self_sq, sub_nonneg, sum_apply, inner_sum, Complex.re_sum]
      simpa only [P, berezinTerm_inner_re b T hΔ0] using hbound x s
    have hAnorm : ∀ s, ‖A s‖ ≤ 1 := fun s ↦
      (CStarAlgebra.norm_le_norm_of_le_of_nonneg (hA1 s) (hA0 s)).trans
        ContinuousLinearMap.norm_id_le
    have hsumm_diag : ∀ u : H, Summable fun α ↦ ⟪u, P α u⟫_ℂ := fun u ↦ by
      have hsr := summable_of_sum_le (fun α ↦ mul_nonneg (hb α) (sq_nonneg _)) (hbound u)
      have hcoe : (fun α ↦ ⟪u, P α u⟫_ℂ) =
          fun α ↦ ((b α * ‖CFC.sqrt Δ ((wordOp T α).adjoint u)‖ ^ 2 : ℝ) : ℂ) := by
        ext α
        have hsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp (hP0 α)).isSymmetric
        have hsym_u : ⟪P α u, u⟫_ℂ = ⟪u, P α u⟫_ℂ := hsym u u
        have hre_eq : ⟪u, P α u⟫_ℂ = ((⟪u, P α u⟫_ℂ).re : ℂ) := by
          have h1 : ((⟪P α u, u⟫_ℂ).re : ℂ) = ⟪P α u, u⟫_ℂ := by
            simpa using hsym.coe_re_inner_apply_self u
          rw [← hsym_u]; exact h1.symm
        rw [hre_eq, berezinTerm_inner_re b T hΔ0]
      rw [hcoe]; exact Complex.ofRealCLM.summable hsr
    have hlim : ∀ x y : H, ∃ c : ℂ, Tendsto (fun s ↦ ⟪y, A s x⟫_ℂ) atTop (𝓝 c) := fun x y ↦ by
      have hsumm : Summable fun α ↦ ⟪y, P α x⟫_ℂ := by
        have hpol : ∀ α, ⟪y, P α x⟫_ℂ =
            (⟪y + x, P α (y + x)⟫_ℂ - ⟪y - x, P α (y - x)⟫_ℂ -
              Complex.I * ⟪y + Complex.I • x, P α (y + Complex.I • x)⟫_ℂ +
              Complex.I * ⟪y - Complex.I • x, P α (y - Complex.I • x)⟫_ℂ) / 4 := fun α ↦ by
          have hsym := (ContinuousLinearMap.nonneg_iff_isPositive.mp (hP0 α)).isSymmetric
          have hp := inner_map_polarization' (P α).toLinearMap y x
          have hsym' : ∀ u v, ⟪P α u, v⟫_ℂ = ⟪u, P α v⟫_ℂ := fun u v ↦ hsym u v
          simpa only [ContinuousLinearMap.coe_coe, hsym'] using hp
        simp_rw [hpol]
        exact ((((hsumm_diag (y + x)).sub (hsumm_diag (y - x))).sub
          ((hsumm_diag (y + Complex.I • x)).mul_left Complex.I)).add
          ((hsumm_diag (y - Complex.I • x)).mul_left Complex.I)).div_const 4
      exact ⟨∑' α, ⟪y, P α x⟫_ℂ,
        hsumm.hasSum.congr fun s ↦ by simp [A, sum_apply, inner_sum]⟩
    obtain ⟨S, -, hStend⟩ := ContinuousLinearMapWOT.exists_norm_le_tendsto_of_tendsto_inner
      (Eventually.of_forall hAnorm) hlim
    have hS1 : S ≤ 1 := by
      rcases ContinuousLinearMapWOT.isClosed_image_ofCLM_Iic.mem_of_tendsto hStend
          (Eventually.of_forall fun s ↦ ⟨A s, hA1 s, rfl⟩) with ⟨S', hS'1, hS'eq⟩
      rwa [← ContinuousLinearMapWOT.ofCLM_injective hS'eq]
    exact ⟨S, hS1, hStend.congr fun s ↦ by rw [ofCLM_sum]⟩

theorem InNoncommDomain.summable_berezin_norm_sq {b : FreeMonoid (Fin n) → ℝ}
    (hb : ∀ α, 0 ≤ b α) {T : Fin n → (H →L[ℂ] H)} (hT : InNoncommDomain b T) (x : H) :
    Summable (fun α ↦ b α * ‖CFC.sqrt (defectOp b T) ((wordOp T α).adjoint x)‖ ^ 2) ∧
      ∑' α, b α * ‖CFC.sqrt (defectOp b T) ((wordOp T α).adjoint x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨Δ, hΔ, _, hbound⟩ := (inNoncommDomain_iff_finset_sum_le hb T).mp hT
  rw [defectOp_eq_of_hasDefectOp hΔ]
  have hsum := summable_of_sum_le (fun α ↦ mul_nonneg (hb α) (sq_nonneg _)) (hbound x)
  exact ⟨hsum, hsum.tsum_le_of_sum_le (hbound x)⟩

/-- A Cuntz tuple in $\mathcal{D}_{g^{-1}}(\mathcal{H})$ has vanishing defect operator. -/
def IsCuntzTuple (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) : Prop :=
  InNoncommDomain b T ∧ defectOp b T = 0

theorem isCuntzTuple_iff (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) :
    IsCuntzTuple b T ↔ InNoncommDomain b T ∧ defectOp b T = 0 := by rfl

theorem IsCuntzTuple.inNoncommDomain {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    (h : IsCuntzTuple b T) : InNoncommDomain b T := ((isCuntzTuple_iff b T).mp h).1

/-- A pure tuple in $\mathcal{D}_{g^{-1}}(\mathcal{H})$. -/
def IsPureTuple (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) : Prop :=
  InNoncommDomain b T ∧
    HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
      ((b α : ℂ) • (wordOp T α * defectOp b T * (wordOp T α)†)))
      (ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H))

theorem isPureTuple_iff (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) :
    IsPureTuple b T ↔ InNoncommDomain b T ∧
      HasSum (fun α ↦ ContinuousLinearMapWOT.ofCLM
        ((b α : ℂ) • (wordOp T α * defectOp b T * (wordOp T α)†)))
        (ContinuousLinearMapWOT.ofCLM (1 : H →L[ℂ] H)) := by rfl

theorem IsPureTuple.inNoncommDomain {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    (h : IsPureTuple b T) : InNoncommDomain b T := ((isPureTuple_iff b T).mp h).1

theorem isPureTuple_iff_tsum_norm_sq {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    (hT : InNoncommDomain b T) :
    IsPureTuple b T ↔
      ∀ x : H, HasSum (fun α ↦ b α * ‖CFC.sqrt (defectOp b T) ((wordOp T α).adjoint x)‖ ^ 2)
        (‖x‖ ^ 2) := by
  have hΔ0 : 0 ≤ defectOp b T := hT.defectOp_nonneg
  constructor
  · rintro ⟨-, hsum⟩ x
    have hinner : HasSum
        (fun α ↦ ⟪x, ((b α : ℂ) • (wordOp T α * defectOp b T * (wordOp T α)†)) x⟫_ℂ)
        ⟪x, (1 : H →L[ℂ] H) x⟫_ℂ :=
      ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hsum) x x).congr
        fun t ↦ by rw [← ofCLM_sum]; simp [sum_apply, inner_sum]
    simpa only [Complex.reCLM_apply, berezinTerm_inner_re b T hΔ0, one_apply_eq_self,
      re_inner_self_sq] using Complex.reCLM.hasSum hinner
  · intro htsum
    refine ⟨hT, ?_⟩
    rcases hT with ⟨Δ, hΔ, _, S, hS1, hSsum⟩
    have heq : defectOp b T = Δ := defectOp_eq_of_hasDefectOp hΔ
    rw [heq]
    suffices hSeq : S = 1 by rwa [← hSeq]
    have hpos : (1 - S).IsPositive := ContinuousLinearMap.le_def.mp hS1
    suffices h0 : 1 - S = 0 from (sub_eq_zero.mp h0).symm
    refine ContinuousLinearMap.coe_inj.mp ?_
    rw [ContinuousLinearMap.toLinearMap_zero, ← hpos.isSymmetric.inner_map_self_eq_zero]
    intro x
    have hinner : HasSum
        (fun α ↦ ⟪x, ((b α : ℂ) • (wordOp T α * Δ * (wordOp T α)†)) x⟫_ℂ) ⟪x, S x⟫_ℂ :=
      ((ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hSsum) x x).congr
        fun t ↦ by rw [← ofCLM_sum]; simp [sum_apply, inner_sum]
    have hre1 := Complex.reCLM.hasSum hinner
    simp only [Complex.reCLM_apply, berezinTerm_inner_re b T (heq ▸ hΔ0)] at hre1
    have hre_eq : (⟪x, S x⟫_ℂ).re = ‖x‖ ^ 2 := hre1.unique (by simpa [heq] using htsum x)
    rw [← hpos.isSymmetric.coe_re_inner_apply_self, RCLike.ofReal_eq_zero, inner_re_symm,
      RCLike.re_to_complex, ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self,
      inner_sub_right, Complex.sub_re, re_inner_self_sq, hre_eq, sub_self]

/-- Radial tuple with respect to $\mathcal{D}_{g^{-1}}(\mathcal{H})$. -/
def IsRadialTuple (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, δ < r → r < 1 → InNoncommDomain b (fun i ↦ (r : ℂ) • T i)

theorem isRadialTuple_iff (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) :
    IsRadialTuple b T ↔ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ r : ℝ, δ < r → r < 1 → InNoncommDomain b (fun i ↦ (r : ℂ) • T i) := by rfl

/-- Radially pure tuple with respect to $\mathcal{D}_{g^{-1}}(\mathcal{H})$. -/
def IsRadiallyPureTuple (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, δ < r → r < 1 → IsPureTuple b (fun i ↦ (r : ℂ) • T i)

theorem isRadiallyPureTuple_iff (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) :
    IsRadiallyPureTuple b T ↔ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ r : ℝ, δ < r → r < 1 → IsPureTuple b (fun i ↦ (r : ℂ) • T i) := by rfl

/-- The defect space $\overline{\Delta_{g^{-1}}(T, T^*) \mathcal{H}} \subseteq \mathcal{H}$. -/
noncomputable def defectSpace (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) :
    Submodule ℂ H :=
  (LinearMap.range (defectOp b T).toLinearMap).topologicalClosure

theorem defectSpace_def (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) :
    defectSpace b T = (LinearMap.range (defectOp b T).toLinearMap).topologicalClosure := by rfl

theorem isClosed_defectSpace (b : FreeMonoid (Fin n) → ℝ) (T : Fin n → (H →L[ℂ] H)) :
    IsClosed (defectSpace b T : Set H) := Submodule.isClosed_topologicalClosure _

theorem mem_defectSpace_sqrt {b : FreeMonoid (Fin n) → ℝ} {T : Fin n → (H →L[ℂ] H)}
    (hT : InNoncommDomain b T) (y : H) : CFC.sqrt (defectOp b T) y ∈ defectSpace b T := by
  have hΔ0 : 0 ≤ defectOp b T := hT.defectOp_nonneg
  rw [defectSpace_def, ← Submodule.orthogonal_orthogonal_eq_closure]
  intro w hw
  have hw0 : ⟪w, defectOp b T w⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hw (defectOp b T w) ⟨w, rfl⟩, map_zero]
  have hsqrtw : CFC.sqrt (defectOp b T) w = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [norm_sqrt_apply_sq hΔ0 w, hw0, Complex.zero_re]))
  have hsym : ⟪CFC.sqrt (defectOp b T) w, y⟫_ℂ = ⟪w, CFC.sqrt (defectOp b T) y⟫_ℂ :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg (defectOp b T))).isSymmetric w y
  rw [← hsym, hsqrtw, inner_zero_left]

private noncomputable def fockTensorSlice (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (α : FreeMonoid (Fin n)) :
    E →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E where
  toLinearMap := (HilbertTensor.tmulRight ℂ (fockBasisVec n α)).toLinearMap
  norm_map' y := by
    change ‖HilbertTensor.tmulRight ℂ (fockBasisVec n α) y‖ = ‖y‖
    rw [HilbertTensor.tmulRight_apply, HilbertTensor.norm_tmul, norm_fockBasisVec, one_mul]

private theorem orthogonalFamily_fockTensorSlice (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    OrthogonalFamily ℂ (fun _ : FreeMonoid (Fin n) ↦ E) (fockTensorSlice n E) :=
  fun α β hne x y ↦ by
    change ⟪HilbertTensor.tmulRight ℂ (fockBasisVec n α) x,
      HilbertTensor.tmulRight ℂ (fockBasisVec n β) y⟫_ℂ = 0
    rw [HilbertTensor.tmulRight_apply, HilbertTensor.tmulRight_apply, HilbertTensor.inner_tmul,
      inner_fockBasisVec, ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_mul]

private noncomputable def berezinCoord (b : FreeMonoid (Fin n) → ℝ) (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) (hT : InNoncommDomain b T) :
    H →ₗ[ℂ] lp (fun _ : FreeMonoid (Fin n) ↦ defectSpace b T) 2 where
  toFun h := ⟨fun α ↦ (Real.sqrt (b α) : ℂ) •
      ⟨CFC.sqrt (defectOp b T) ((wordOp T α).adjoint h), mem_defectSpace_sqrt hT _⟩, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine (hT.summable_berezin_norm_sq hb h).1.congr fun α ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hb α)]; rfl⟩
  map_add' x y := by
    ext α
    change ((Real.sqrt (b α) : ℂ) • CFC.sqrt (defectOp b T) ((wordOp T α).adjoint (x + y))) =
      (Real.sqrt (b α) : ℂ) • CFC.sqrt (defectOp b T) ((wordOp T α).adjoint x) +
      (Real.sqrt (b α) : ℂ) • CFC.sqrt (defectOp b T) ((wordOp T α).adjoint y)
    simp only [map_add, smul_add]
  map_smul' c x := by
    ext α
    change ((Real.sqrt (b α) : ℂ) • CFC.sqrt (defectOp b T) ((wordOp T α).adjoint (c • x))) =
      c • ((Real.sqrt (b α) : ℂ) • CFC.sqrt (defectOp b T) ((wordOp T α).adjoint x))
    rw [map_smul, map_smul, smul_comm]

private theorem norm_berezinCoord_sq (b : FreeMonoid (Fin n) → ℝ) (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) (hT : InNoncommDomain b T) (h : H) :
    ‖berezinCoord b hb T hT h‖ ^ 2 =
      ∑' α, b α * ‖CFC.sqrt (defectOp b T) ((wordOp T α).adjoint h)‖ ^ 2 := by
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (berezinCoord b hb T hT h)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  rw [h1]; refine tsum_congr fun α ↦ ?_
  change ‖(Real.sqrt (b α) : ℂ) •
    (⟨CFC.sqrt (defectOp b T) ((wordOp T α).adjoint h), mem_defectSpace_sqrt hT _⟩ :
      defectSpace b T)‖ ^ 2 = _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hb α)]; rfl

/-- The noncommutative Berezin kernel $K_{g, T}$ from $\mathcal{H}$ into the Hilbert tensor
product $F^2(H_n) \widehat{\otimes} \overline{\Delta_{g^{-1}}(T, T^*) \mathcal{H}}$. -/
noncomputable def berezinKernel (b : FreeMonoid (Fin n) → ℝ) (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) (hT : InNoncommDomain b T) :
    H →L[ℂ] HilbertTensor ℂ (FullFockSpace n) (defectSpace b T) :=
  let V := (orthogonalFamily_fockTensorSlice n (defectSpace b T)).linearIsometry
  LinearMap.mkContinuous (V.toLinearMap.comp (berezinCoord b hb T hT)) 1 fun h ↦ by
    rw [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, V.norm_map, one_mul]
    have hsq : ‖berezinCoord b hb T hT h‖ ^ 2 ≤ ‖h‖ ^ 2 :=
      (norm_berezinCoord_sq b hb T hT h).le.trans (hT.summable_berezin_norm_sq hb h).2
    nlinarith [norm_nonneg (berezinCoord b hb T hT h), norm_nonneg h]

theorem hasSum_berezinKernel (b : FreeMonoid (Fin n) → ℝ) (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) (hT : InNoncommDomain b T) (h : H) :
    HasSum (fun α ↦ (Real.sqrt (b α) : ℂ) •
      HilbertTensor.tmul ℂ (fockBasisVec n α)
        (⟨CFC.sqrt (defectOp b T) ((wordOp T α).adjoint h), mem_defectSpace_sqrt hT _⟩ :
          defectSpace b T))
      (berezinKernel b hb T hT h) := by
  have hs := (orthogonalFamily_fockTensorSlice n (defectSpace b T)).hasSum_linearIsometry
    (berezinCoord b hb T hT h)
  refine hs.congr_fun fun α ↦ ?_
  change _ = HilbertTensor.tmulRight ℂ (fockBasisVec n α)
    ((Real.sqrt (b α) : ℂ) •
      (⟨CFC.sqrt (defectOp b T) ((wordOp T α).adjoint h), mem_defectSpace_sqrt hT _⟩ :
        defectSpace b T))
  rw [map_smul, HilbertTensor.tmulRight_apply]

theorem inner_berezinKernel_tmul (b : FreeMonoid (Fin n) → ℝ) (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) (hT : InNoncommDomain b T) (α : FreeMonoid (Fin n))
    (d : defectSpace b T) (h : H) :
    ⟪HilbertTensor.tmul ℂ (fockBasisVec n α) d, berezinKernel b hb T hT h⟫_ℂ =
      (Real.sqrt (b α) : ℂ) * ⟪(d : H), CFC.sqrt (defectOp b T) ((wordOp T α).adjoint h)⟫_ℂ := by
  have hs := (innerSL ℂ (HilbertTensor.tmul ℂ (fockBasisVec n α) d)).hasSum
    (hasSum_berezinKernel b hb T hT h)
  have hsingle : HasSum (fun β ↦ ⟪HilbertTensor.tmul ℂ (fockBasisVec n α) d,
      (Real.sqrt (b β) : ℂ) • HilbertTensor.tmul ℂ (fockBasisVec n β)
        (⟨CFC.sqrt (defectOp b T) ((wordOp T β).adjoint h), mem_defectSpace_sqrt hT _⟩ :
          defectSpace b T)⟫_ℂ)
      ⟪HilbertTensor.tmul ℂ (fockBasisVec n α) d,
        (Real.sqrt (b α) : ℂ) • HilbertTensor.tmul ℂ (fockBasisVec n α)
          (⟨CFC.sqrt (defectOp b T) ((wordOp T α).adjoint h), mem_defectSpace_sqrt hT _⟩ :
            defectSpace b T)⟫_ℂ :=
    hasSum_single α fun β hne ↦ by
      rw [inner_smul_right, HilbertTensor.inner_tmul, inner_fockBasisVec,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_mul, mul_zero]
  simpa only [innerSL_apply_apply, inner_smul_right, HilbertTensor.inner_tmul,
    inner_fockBasisVec, ite_true, one_mul, Submodule.coe_inner] using hs.unique hsingle

theorem norm_berezinKernel_apply_sq (b : FreeMonoid (Fin n) → ℝ) (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) (hT : InNoncommDomain b T) (h : H) :
    ‖berezinKernel b hb T hT h‖ ^ 2 =
      ∑' α, b α * ‖CFC.sqrt (defectOp b T) ((wordOp T α).adjoint h)‖ ^ 2 := by
  change ‖(orthogonalFamily_fockTensorSlice n (defectSpace b T)).linearIsometry
    (berezinCoord b hb T hT h)‖ ^ 2 = _
  rw [LinearIsometry.norm_map, norm_berezinCoord_sq]

theorem norm_berezinKernel_le_one (b : FreeMonoid (Fin n) → ℝ) (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) (hT : InNoncommDomain b T) :
    ‖berezinKernel b hb T hT‖ ≤ 1 := by
  unfold berezinKernel; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem norm_berezinKernel_apply_of_isPure (b : FreeMonoid (Fin n) → ℝ) (hb : ∀ α, 0 ≤ b α)
    (T : Fin n → (H →L[ℂ] H)) (hT : IsPureTuple b T) (h : H) :
    ‖berezinKernel b hb T hT.inNoncommDomain h‖ = ‖h‖ := by
  have hsq : ‖berezinKernel b hb T hT.inNoncommDomain h‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [norm_berezinKernel_apply_sq]
    exact ((isPureTuple_iff_tsum_norm_sq hT.inNoncommDomain).mp hT h).tsum_eq
  nlinarith [norm_nonneg (berezinKernel b hb T hT.inNoncommDomain h), norm_nonneg h]

end NoncommDomain

/-- $\mathcal{D}_{g^{-1}}(\mathcal{H})$ is radially pure if every tuple in it is radially pure. -/
def IsRadiallyPureDomain {n : ℕ} (b : FreeMonoid (Fin n) → ℝ) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Prop :=
  ∀ T : Fin n → (H →L[ℂ] H), InNoncommDomain b T → IsRadiallyPureTuple b T

theorem isRadiallyPureDomain_iff {n : ℕ} (b : FreeMonoid (Fin n) → ℝ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    IsRadiallyPureDomain b H ↔
      ∀ T : Fin n → (H →L[ℂ] H), InNoncommDomain b T → IsRadiallyPureTuple b T := by rfl

/-- The weighted left creation tuple $\mathbf{W}$ is a universal model for $T$. -/
def HasUniversalModel {n : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)
    (T : Fin n → (H →L[ℂ] H)) : Prop :=
  ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
    (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E),
    ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
      HilbertTensor.mapL (weightedLeftCreation b hb i).adjoint (.id ℂ E) ∘L
        V.toContinuousLinearMap

theorem hasUniversalModel_iff {n : ℕ} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : FreeMonoid (Fin n) → ℝ)
    (hb : HasPositiveBoundedWeights b) (T : Fin n → (H →L[ℂ] H)) :
    HasUniversalModel b hb T ↔
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E)
        (V : H →ₗᵢ[ℂ] HilbertTensor ℂ (FullFockSpace n) E),
        ∀ i : Fin n, V.toContinuousLinearMap ∘L (T i)† =
          HilbertTensor.mapL (weightedLeftCreation b hb i).adjoint (.id ℂ E) ∘L
            V.toContinuousLinearMap := by rfl

/-! ### Domain Algebras $\mathcal{A}(g)$ and $C^*(\mathbf{W})$ -/

section Algebras

variable {n : ℕ} (b : FreeMonoid (Fin n) → ℝ) (hb : HasPositiveBoundedWeights b)

/-- The noncommutative domain algebra $\mathcal{A}(g)$, the norm-closed unital subalgebra
generated by $W_1, \dots, W_n$. -/
noncomputable def domainAlg : Subalgebra ℂ (FullFockSpace n →L[ℂ] FullFockSpace n) :=
  (Algebra.adjoin ℂ (Set.range (weightedLeftCreation b hb))).topologicalClosure

theorem domainAlg_def :
    domainAlg b hb =
      (Algebra.adjoin ℂ (Set.range (weightedLeftCreation b hb))).topologicalClosure := by rfl

/-- The $C^*$-algebra $C^*(\mathbf{W})$ generated by $W_1, \dots, W_n$ and the identity. -/
noncomputable def modelCStarAlg : StarSubalgebra ℂ (FullFockSpace n →L[ℂ] FullFockSpace n) :=
  (StarAlgebra.adjoin ℂ (Set.range (weightedLeftCreation b hb))).topologicalClosure

theorem modelCStarAlg_def :
    modelCStarAlg b hb =
      (StarAlgebra.adjoin ℂ (Set.range (weightedLeftCreation b hb))).topologicalClosure := by rfl

theorem isClosed_domainAlg :
    IsClosed (domainAlg b hb : Set (FullFockSpace n →L[ℂ] FullFockSpace n)) :=
  Subalgebra.isClosed_topologicalClosure _

theorem isClosed_modelCStarAlg :
    IsClosed (modelCStarAlg b hb : Set (FullFockSpace n →L[ℂ] FullFockSpace n)) :=
  StarSubalgebra.isClosed_topologicalClosure _

theorem weightedLeftCreation_mem_domainAlg (i : Fin n) :
    weightedLeftCreation b hb i ∈ domainAlg b hb :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem weightedLeftCreation_mem_modelCStarAlg (i : Fin n) :
    weightedLeftCreation b hb i ∈ modelCStarAlg b hb :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)

theorem domainAlg_le_modelCStarAlg :
    domainAlg b hb ≤ (modelCStarAlg b hb).toSubalgebra := by
  refine Subalgebra.topologicalClosure_minimal ?_ (isClosed_modelCStarAlg b hb)
  rw [Algebra.adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact weightedLeftCreation_mem_modelCStarAlg b hb i

end Algebras

/-! ### Hilbert Dimension -/

/-- The Hilbert dimension of a complex Hilbert space `H`: the cardinality of an orthonormal
Hilbert basis. -/
noncomputable def hilbertDim (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Cardinal.{u} :=
  Cardinal.mk (exists_hilbertBasis ℂ H).choose

theorem hilbertDim_def (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    hilbertDim H = Cardinal.mk (exists_hilbertBasis ℂ H).choose := by rfl

private theorem cardinal_le_of_injective_clm_basis {H₁ : Type u} {H₂ : Type v}
    {ι₁ : Type u} {ι₂ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    (T : H₁ →L[ℂ] H₂) (hT : Function.Injective T) :
    Cardinal.lift.{v} (Cardinal.mk ι₁) ≤ Cardinal.lift.{u} (Cardinal.mk ι₂) := by
  classical
  by_cases hfin : Finite ι₂
  · have : Fintype ι₂ := Fintype.ofFinite ι₂
    have : FiniteDimensional ℂ H₂ := Module.Finite.of_basis b₂.toOrthonormalBasis.toBasis
    have : FiniteDimensional ℂ H₁ := Module.Finite.of_injective T.toLinearMap hT
    have hcard : Cardinal.mk ι₁ ≤ Module.rank ℂ H₁ := by
      simpa using b₁.orthonormal.linearIndependent.cardinal_lift_le_rank
    have hfin_le : Module.finrank ℂ H₁ ≤ Fintype.card ι₂ :=
      (LinearMap.finrank_le_finrank_of_injective hT).trans_eq
        (Module.finrank_eq_card_basis b₂.toOrthonormalBasis.toBasis)
    rw [← Module.finrank_eq_rank ℂ H₁] at hcard
    simpa [Cardinal.mk_fintype] using
      Cardinal.lift_le.{v}.mpr (hcard.trans (by exact_mod_cast hfin_le))
  · have : Infinite ι₂ := not_finite_iff_infinite.mp hfin
    let S : ι₂ → Set ι₁ := fun j ↦ {i : ι₁ | ⟪b₂ j, T (b₁ i)⟫_ℂ ≠ 0}
    have hcov : (Set.univ : Set ι₁) ⊆ ⋃ j : ι₂, S j := fun i _ ↦ by
      by_contra hnot
      simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, not_exists, not_not] at hnot
      have hzero : T (b₁ i) = 0 := b₂.repr.injective (by
        ext j; rw [b₂.repr_apply_apply, map_zero]; exact hnot j)
      have hnorm := b₁.orthonormal.1 i
      rw [hT (hzero.trans (map_zero T).symm), norm_zero] at hnorm; exact zero_ne_one hnorm
    have hcnt : ∀ j : ι₂, (S j).Countable := fun j ↦ by
      have hsumm : Summable fun i : ι₁ ↦ ‖b₁.repr (T.adjoint (b₂ j)) i‖ ^ 2 := by
        simpa using (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (b₁.repr (T.adjoint (b₂ j)))).summable
      refine hsumm.countable_support.mono fun i hi ↦ ?_
      simp only [Function.mem_support, ne_eq, sq_eq_zero_iff, norm_eq_zero]
      rw [b₁.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
      intro h0; exact hi (by simpa using congrArg conj h0)
    let S' : ULift.{u} ι₂ → Set (ULift.{v} ι₁) := fun j ↦ ULift.down ⁻¹' S j.down
    have hcov' : (Set.univ : Set (ULift.{v} ι₁)) ⊆ ⋃ j : ULift.{u} ι₂, S' j := fun ⟨i⟩ _ ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ i))
      exact Set.mem_iUnion.mpr ⟨⟨j⟩, hj⟩
    have hle1 : Cardinal.lift.{v} (Cardinal.mk ι₁) ≤ Cardinal.mk (⋃ j : ULift.{u} ι₂, S' j) := by
      rw [← Cardinal.mk_uLift, ← Cardinal.mk_univ]; exact Cardinal.mk_le_mk_of_subset hcov'
    have hcnt' : ∀ j : ULift.{u} ι₂, Cardinal.mk (S' j) ≤ Cardinal.aleph0.{max u v} := fun ⟨j⟩ ↦ by
      have heq : Cardinal.mk (S' ⟨j⟩) = Cardinal.lift.{v} (Cardinal.mk (S j)) := by
        rw [← Cardinal.mk_uLift]
        exact Cardinal.mk_congr
          ⟨fun ⟨⟨i⟩, hi⟩ ↦ ⟨⟨i, hi⟩⟩, fun ⟨⟨i, hi⟩⟩ ↦ ⟨⟨i⟩, hi⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [heq]; simpa using Cardinal.lift_le.{v}.mpr (hcnt j).le_aleph0
    have hle2 : Cardinal.mk (⋃ j : ULift.{u} ι₂, S' j) ≤
        Cardinal.lift.{u} (Cardinal.mk ι₂) * Cardinal.aleph0.{max u v} := by
      refine (Cardinal.mk_iUnion_le S').trans ?_
      rw [Cardinal.mk_uLift]; exact mul_le_mul_right (ciSup_le' hcnt') _
    exact (hle1.trans hle2).trans_eq
      (Cardinal.mul_eq_left (by simp) (by simp) Cardinal.aleph0_ne_zero)

theorem cardinal_eq_hilbertDim {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type u} (b : HilbertBasis ι ℂ H) : Cardinal.mk ι = hilbertDim H := by
  let b0 := (exists_hilbertBasis ℂ H).choose_spec.choose
  have h1 := cardinal_le_of_injective_clm_basis b b0 (.id ℂ H) Function.injective_id
  have h2 := cardinal_le_of_injective_clm_basis b0 b (.id ℂ H) Function.injective_id
  simp only [Cardinal.lift_id] at h1 h2; exact le_antisymm h1 h2

theorem hilbertDim_le_of_injective_clm {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) (hT : Function.Injective T) :
    Cardinal.lift.{v} (hilbertDim H₁) ≤ Cardinal.lift.{u} (hilbertDim H₂) :=
  cardinal_le_of_injective_clm_basis (exists_hilbertBasis ℂ H₁).choose_spec.choose
    (exists_hilbertBasis ℂ H₂).choose_spec.choose T hT

theorem hilbertDim_eq_of_linearIsometryEquiv {H₁ : Type u} {H₂ : Type v}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (e : H₁ ≃ₗᵢ[ℂ] H₂) :
    Cardinal.lift.{v} (hilbertDim H₁) = Cardinal.lift.{u} (hilbertDim H₂) :=
  le_antisymm
    (hilbertDim_le_of_injective_clm e.toContinuousLinearEquiv.toContinuousLinearMap e.injective)
    (hilbertDim_le_of_injective_clm e.symm.toContinuousLinearEquiv.toContinuousLinearMap
      e.symm.injective)

/-! ### Jointly Invariant and Co-Invariant Subspaces -/

section Subspaces

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A closed subspace $M \subseteq \mathcal{H}$ is jointly invariant under $T_1, \dots, T_n$. -/
def IsJointInvariant (T : Fin n → (H →L[ℂ] H)) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ ∀ i : Fin n, ∀ x ∈ M, T i x ∈ M

theorem isJointInvariant_iff (T : Fin n → (H →L[ℂ] H)) (M : Submodule ℂ H) :
    IsJointInvariant T M ↔ IsClosed (M : Set H) ∧ ∀ i : Fin n, ∀ x ∈ M, T i x ∈ M := by rfl

variable [CompleteSpace H]

/-- A closed subspace $M \subseteq \mathcal{H}$ is jointly co-invariant under $T_1, \dots, T_n$. -/
def IsJointCoinvariant (T : Fin n → (H →L[ℂ] H)) (M : Submodule ℂ H) : Prop :=
  IsClosed (M : Set H) ∧ ∀ i : Fin n, ∀ x ∈ M, (T i).adjoint x ∈ M

theorem isJointCoinvariant_iff (T : Fin n → (H →L[ℂ] H)) (M : Submodule ℂ H) :
    IsJointCoinvariant T M ↔ IsClosed (M : Set H) ∧ ∀ i : Fin n, ∀ x ∈ M, (T i).adjoint x ∈ M := by
  rfl

theorem isJointCoinvariant_iff_orthogonal_invariant (T : Fin n → (H →L[ℂ] H)) {M : Submodule ℂ H}
    (hM : IsClosed (M : Set H)) :
    IsJointCoinvariant T M ↔ IsJointInvariant T Mᗮ := by
  constructor
  · rintro ⟨-, hinv⟩
    refine ⟨M.isClosed_orthogonal, fun i y hy x hx ↦ ?_⟩
    rw [← ContinuousLinearMap.adjoint_inner_left]; exact hy _ (hinv i x hx)
  · rintro ⟨-, hinv⟩
    refine ⟨hM, fun i x hx ↦ ?_⟩
    have hmem : (T i).adjoint x ∈ Mᗮᗮ := fun y hy ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hinv i y hy x hx, map_zero]
    rwa [M.orthogonal_orthogonal_eq_closure, hM.submodule_topologicalClosure_eq] at hmem

end Subspaces

end Papers.arxiv_2404_09073

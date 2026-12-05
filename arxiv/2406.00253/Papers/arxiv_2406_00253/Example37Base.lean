module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Guo, "Symmetry of Derived Delooping
   Level", arXiv:2406.00253 (v2), https://arxiv.org/abs/2406.00253v2, DOI:
   https://doi.org/10.1007/s10468-025-10355-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00253.BoundsAndGlobalDim
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation
public import TauCeti.RingTheory.Jacobson.Semiprimary

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
import TauCeti.RepresentationTheory.Quiver.SemisimpleQuotient

/-!
# Example 3.7 Base: Linear `A_n` Quiver and Radical-Square-Zero Algebra

This module defines the `n`-vertex linear quiver `A_n` and its radical-square-zero quotient
algebra `Example37Alg K n = K A_n / arrowIdeal²` used in Example 3.7
(`Submission_v3.tex:457-488`) of Ruoyu Guo's *Symmetry of Derived Delooping Level*
(`arXiv:2406.00253v2`).

## Main declarations

* `Example37Vertex`, `Example37Arrow`, `example37Horiz`: the `n`-vertex linear quiver `A_n`.
* `Example37Alg`, `example37Idem`, `example37ArrowElem`, `example37Basis`: `K A_n / rad²` and its
  vertex-and-arrow `K`-basis.
* `jacobson_example37Alg_eq_map`, `jacobson_example37Alg_sq_eq_bot`,
  `mem_jacobson_example37Alg_iff`, `isSemiprimaryRing_example37Alg`: radical and Artin/semiprimary
  properties of `Example37Alg K n`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_00253

open MulOpposite TauCeti TauCeti.PathAlgebra

universe u

/-! ### 1. Linear Quiver `A_n` and Radical-Square-Zero Quotient `Example37Alg K n` -/

section QuiverDef

/-- Vertices `{0, ..., n - 1}` of the linear `A_n` quiver in Example 3.7. -/
@[ext]
structure Example37Vertex (n : ℕ) : Type where
  /-- Index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

/-- Equivalence between `Example37Vertex n` and `Fin n`. -/
def example37VertexEquiv (n : ℕ) : Example37Vertex n ≃ Fin n where
  toFun := Example37Vertex.val
  invFun := Example37Vertex.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeExample37Vertex (n : ℕ) : Fintype (Example37Vertex n) :=
  Fintype.ofEquiv (Fin n) (example37VertexEquiv n).symm

/-- `Example37Vertex n` has `n` vertices. -/
lemma card_example37Vertex (n : ℕ) : Fintype.card (Example37Vertex n) = n := by
  rw [Fintype.card_congr (example37VertexEquiv n), Fintype.card_fin]

/-- Arrows of the linear `A_n` quiver in `TauCeti.pathAlgebra` composition order:
`a : u ⟶ v` iff `u.val = v.val + 1`, so `e_v * bar a = bar a = bar a * e_u`. -/
def Example37Arrow (n : ℕ) (a b : Example37Vertex n) : Type :=
  PLift (a.val.val = b.val.val + 1)

instance instQuiverExample37Vertex (n : ℕ) : Quiver.{0} (Example37Vertex n) :=
  ⟨Example37Arrow n⟩

instance instFintypeExample37Arrow (n : ℕ) : ∀ u v : Example37Vertex n, Fintype (u ⟶ v) :=
  fun _ _ ↦ inferInstanceAs (Fintype (PLift _))

/-- Arrow `⟨k + 1, hk⟩ ⟶ ⟨k, _⟩` for `k + 1 < n`. -/
def example37Horiz {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    (Example37Vertex.mk ⟨k + 1, hk⟩ : Example37Vertex n) ⟶
      Example37Vertex.mk ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  ⟨rfl⟩

/-- The algebra `A = K A_n / arrowIdeal²` of Example 3.7. -/
abbrev Example37Alg (K : Type u) [Field K] (n : ℕ) : Type u :=
  TauCeti.pathAlgebra K (Example37Vertex n) ⧸ TauCeti.arrowIdeal K (Example37Vertex n) ^ 2

/-- Vertex idempotent `e_v` in `Example37Alg K n`. -/
def example37Idem (K : Type u) [Field K] (n : ℕ) (v : Example37Vertex n) : Example37Alg K n :=
  Ideal.Quotient.mk _ (TauCeti.PathAlgebra.vertexIdempotent K v)

/-- Arrow element `bar a` in `Example37Alg K n`. -/
def example37ArrowElem (K : Type u) [Field K] (n : ℕ) {u v : Example37Vertex n} (a : u ⟶ v) :
    Example37Alg K n :=
  Ideal.Quotient.mk _ (TauCeti.PathAlgebra.ofArrow a)

/-- Basis of `Example37Alg K n` indexed by vertices and arrows. -/
def example37Basis (K : Type u) [Field K] (n : ℕ) :
    Module.Basis (Example37Vertex n ⊕ Σ u v : Example37Vertex n, u ⟶ v) K
      (Example37Alg K n) :=
  (TauCeti.arrowIdealQuotientBasis K (Example37Vertex n) 2).reindex TauCeti.shortPathTwoEquiv.symm

@[simp]
lemma example37Basis_inl (K : Type u) [Field K] (n : ℕ) (v : Example37Vertex n) :
    example37Basis K n (Sum.inl v) = example37Idem K n v := by
  simp [example37Basis, example37Idem, TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]

@[simp]
lemma example37Basis_inr (K : Type u) [Field K] (n : ℕ)
    (e : Σ u v : Example37Vertex n, u ⟶ v) :
    example37Basis K n (Sum.inr e) = example37ArrowElem K n e.2.2 := by
  simp [example37Basis, example37ArrowElem, TauCeti.PathAlgebra.ofArrow_eq_ofPath]

end QuiverDef

/-! ### 2. Multiplication Rules and Jacobson Radical of `Example37Alg` -/

section AlgebraStructure

variable (K : Type u) [Field K] (n : ℕ)

private lemma ideal_pow_two_37 {R : Type*} [Ring R] (J : Ideal R) : J ^ 2 = J * J := by
  rw [Submodule.pow_succ, Submodule.pow_one]

lemma example37Idem_mul_self (v : Example37Vertex n) :
    example37Idem K n v * example37Idem K n v = example37Idem K n v := by
  simp only [example37Idem, ← map_mul, TauCeti.PathAlgebra.vertexIdempotent_mul_self]

lemma example37Idem_mul_of_ne {u v : Example37Vertex n} (h : u ≠ v) :
    example37Idem K n u * example37Idem K n v = 0 := by
  simp only [example37Idem, ← map_mul,
    TauCeti.PathAlgebra.vertexIdempotent_mul_vertexIdempotent_of_ne h, map_zero]

lemma sum_example37Idem :
    ∑ v : Example37Vertex n, example37Idem K n v = 1 := by
  simp only [example37Idem, ← map_sum, ← TauCeti.PathAlgebra.one_def, map_one]

lemma example37Idem_mul_example37ArrowElem_self {u v : Example37Vertex n} (a : u ⟶ v) :
    example37Idem K n v * example37ArrowElem K n a = example37ArrowElem K n a := by
  simp only [example37Idem, example37ArrowElem, ← map_mul,
    TauCeti.PathAlgebra.ofArrow_eq_ofPath, TauCeti.PathAlgebra.vertexIdempotent_mul_ofPath]

lemma example37Idem_mul_example37ArrowElem_of_ne {w u v : Example37Vertex n} (a : u ⟶ v)
    (h : w ≠ v) :
    example37Idem K n w * example37ArrowElem K n a = 0 := by
  simp only [example37Idem, example37ArrowElem, ← map_mul,
    TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.vertexIdempotent_mul_ofPath_of_ne ⟨u, v, a.toPath⟩ h, map_zero]

lemma example37ArrowElem_mul_example37Idem_self {u v : Example37Vertex n} (a : u ⟶ v) :
    example37ArrowElem K n a * example37Idem K n u = example37ArrowElem K n a := by
  simp only [example37Idem, example37ArrowElem, ← map_mul,
    TauCeti.PathAlgebra.ofArrow_eq_ofPath, TauCeti.PathAlgebra.ofPath_mul_vertexIdempotent]

lemma example37ArrowElem_mul_example37Idem_of_ne {u v w : Example37Vertex n} (a : u ⟶ v)
    (h : w ≠ u) :
    example37ArrowElem K n a * example37Idem K n w = 0 := by
  simp only [example37Idem, example37ArrowElem, ← map_mul,
    TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.ofPath_mul_vertexIdempotent_of_ne ⟨u, v, a.toPath⟩ h, map_zero]

lemma example37ArrowElem_mul_example37ArrowElem {u₁ v₁ u₂ v₂ : Example37Vertex n}
    (a : u₁ ⟶ v₁) (b : u₂ ⟶ v₂) :
    example37ArrowElem K n a * example37ArrowElem K n b = 0 := by
  simp only [example37ArrowElem, ← map_mul]
  rw [Ideal.Quotient.eq_zero_iff_mem, ideal_pow_two_37]
  exact Ideal.mul_mem_mul (TauCeti.ofArrow_mem_arrowIdeal a) (TauCeti.ofArrow_mem_arrowIdeal b)

lemma jacobson_example37Alg_eq_map :
    Ring.jacobson (Example37Alg K n) =
      (TauCeti.arrowIdeal K (Example37Vertex n)).map
        (Ideal.Quotient.mk (TauCeti.arrowIdeal K (Example37Vertex n) ^ 2)) :=
  (TauCeti.isAdmissibleIdeal_arrowIdeal_pow K (Example37Vertex n)
    (by norm_num)).jacobson_eq_map_arrowIdeal

lemma jacobson_example37Alg_sq_eq_bot :
    Ring.jacobson (Example37Alg K n) ^ 2 = ⊥ := by
  rw [ideal_pow_two_37 (Ring.jacobson (Example37Alg K n)), eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [jacobson_example37Alg_eq_map,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx hy
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  rw [Submodule.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    ideal_pow_two_37 (TauCeti.arrowIdeal K (Example37Vertex n))]
  exact Ideal.mul_mem_mul hf hg

lemma example37ArrowElem_mem_jacobson {u v : Example37Vertex n} (a : u ⟶ v) :
    example37ArrowElem K n a ∈ Ring.jacobson (Example37Alg K n) := by
  rw [jacobson_example37Alg_eq_map]
  exact Ideal.mem_map_of_mem _ (TauCeti.ofArrow_mem_arrowIdeal a)

lemma example37Idem_notMem_jacobson (v : Example37Vertex n) :
    example37Idem K n v ∉ Ring.jacobson (Example37Alg K n) := by
  rw [jacobson_example37Alg_eq_map, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  rintro ⟨f, hf, hfeq⟩
  have hsub : f - TauCeti.PathAlgebra.vertexIdempotent K v ∈
      TauCeti.arrowIdeal K (Example37Vertex n) ^ 2 :=
    Ideal.Quotient.eq.mp hfeq
  have hle : TauCeti.arrowIdeal K (Example37Vertex n) ^ 2 ≤
      TauCeti.arrowIdeal K (Example37Vertex n) :=
    Ideal.pow_le_self (by norm_num)
  have hmem : TauCeti.PathAlgebra.vertexIdempotent K v ∈
      TauCeti.arrowIdeal K (Example37Vertex n) := by
    have := Submodule.sub_mem _ hf (hle hsub)
    simpa using this
  exact TauCeti.vertexIdempotent_notMem_arrowIdeal v hmem

lemma decompose_example37Alg (x : Example37Alg K n) :
    x = (∑ v : Example37Vertex n, (example37Basis K n).repr x (Sum.inl v) •
          example37Idem K n v) +
      ∑ e : Σ u v : Example37Vertex n, u ⟶ v,
        (example37Basis K n).repr x (Sum.inr e) • example37ArrowElem K n e.2.2 := by
  conv_lhs => rw [← (example37Basis K n).sum_repr x]
  rw [Fintype.sum_sum_type]
  simp only [example37Basis_inl, example37Basis_inr]

lemma mem_jacobson_example37Alg_iff (x : Example37Alg K n) :
    x ∈ Ring.jacobson (Example37Alg K n) ↔
      ∀ v : Example37Vertex n, (example37Basis K n).repr x (Sum.inl v) = 0 := by
  constructor
  · intro hx v
    by_contra hv
    have hrad : ∑ e : Σ u v : Example37Vertex n, u ⟶ v,
        (example37Basis K n).repr x (Sum.inr e) • example37ArrowElem K n e.2.2 ∈
        Ring.jacobson (Example37Alg K n) :=
      Submodule.sum_mem _ fun e _ ↦
        (Ring.jacobson (Example37Alg K n)).smul_of_tower_mem _
          (example37ArrowElem_mem_jacobson K n e.2.2)
    have hsum_mem : (∑ w : Example37Vertex n,
        (example37Basis K n).repr x (Sum.inl w) • example37Idem K n w) ∈
        Ring.jacobson (Example37Alg K n) := by
      have heq : (∑ w : Example37Vertex n,
          (example37Basis K n).repr x (Sum.inl w) • example37Idem K n w) =
          x - ∑ e : Σ u v : Example37Vertex n, u ⟶ v,
            (example37Basis K n).repr x (Sum.inr e) • example37ArrowElem K n e.2.2 :=
        (sub_eq_iff_eq_add.mpr (decompose_example37Alg K n x)).symm
      rw [heq]
      exact (Ring.jacobson (Example37Alg K n)).sub_mem hx hrad
    have hmul := (Ring.jacobson (Example37Alg K n)).mul_mem_left (example37Idem K n v) hsum_mem
    rw [Finset.mul_sum, Finset.sum_eq_single v] at hmul
    · rw [Algebra.mul_smul_comm, example37Idem_mul_self] at hmul
      have hunit := (Ring.jacobson (Example37Alg K n)).smul_of_tower_mem
        ((example37Basis K n).repr x (Sum.inl v))⁻¹ hmul
      rw [smul_smul, inv_mul_cancel₀ hv, one_smul] at hunit
      exact example37Idem_notMem_jacobson K n v hunit
    · intro w _ hw
      rw [Algebra.mul_smul_comm, example37Idem_mul_of_ne K n hw.symm, smul_zero]
    · intro hv_not
      exact absurd (Finset.mem_univ v) hv_not
  · intro hzero
    rw [decompose_example37Alg K n x]
    simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add]
    exact Submodule.sum_mem _ fun e _ ↦
      (Ring.jacobson (Example37Alg K n)).smul_of_tower_mem _
        (example37ArrowElem_mem_jacobson K n e.2.2)

lemma example37ArrowElem_ne_zero {u v : Example37Vertex n} (a : u ⟶ v) :
    example37ArrowElem K n a ≠ 0 := by
  rw [← example37Basis_inr K n ⟨u, v, a⟩]
  exact (example37Basis K n).ne_zero _

lemma example37Idem_ne_zero (v : Example37Vertex n) :
    example37Idem K n v ≠ 0 := by
  rw [← example37Basis_inl K n v]
  exact (example37Basis K n).ne_zero _

lemma moduleFinite_example37Alg : Module.Finite K (Example37Alg K n) :=
  Module.Finite.of_basis (example37Basis K n)

lemma isSemiprimaryRing_example37Alg : IsSemiprimaryRing (Example37Alg K n) :=
  have _ : Module.Finite K (Example37Alg K n) := moduleFinite_example37Alg K n
  have hart : IsArtinian K (Example37Alg K n) := isArtinian_of_fg_of_artinian'
  have hArt := isArtinian_of_tower K (S := Example37Alg K n) hart
  have _ : IsArtinianRing (Example37Alg K n) := ⟨hArt.apply⟩
  inferInstance

lemma finsupp_sum_apply_37 {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha => simp

lemma example37Basis_repr_mul_inl (v : Example37Vertex n) (x y : Example37Alg K n) :
    (example37Basis K n).repr (x * y) (Sum.inl v) =
      (example37Basis K n).repr x (Sum.inl v) * (example37Basis K n).repr y (Sum.inl v) := by
  let x₀ : Example37Alg K n :=
    ∑ w : Example37Vertex n, (example37Basis K n).repr x (Sum.inl w) • example37Idem K n w
  let x₁ : Example37Alg K n :=
    ∑ e : Σ u z : Example37Vertex n, u ⟶ z,
      (example37Basis K n).repr x (Sum.inr e) • example37ArrowElem K n e.2.2
  let y₀ : Example37Alg K n :=
    ∑ w : Example37Vertex n, (example37Basis K n).repr y (Sum.inl w) • example37Idem K n w
  let y₁ : Example37Alg K n :=
    ∑ e : Σ u z : Example37Vertex n, u ⟶ z,
      (example37Basis K n).repr y (Sum.inr e) • example37ArrowElem K n e.2.2
  have hx : x = x₀ + x₁ := decompose_example37Alg K n x
  have hy : y = y₀ + y₁ := decompose_example37Alg K n y
  have hy₁ : y₁ ∈ Ring.jacobson (Example37Alg K n) :=
    Submodule.sum_mem _ fun e _ ↦
      (Ring.jacobson (Example37Alg K n)).smul_of_tower_mem _
        (example37ArrowElem_mem_jacobson K n e.2.2)
  have hx₁y₀ : x₁ * y₀ ∈ Ring.jacobson (Example37Alg K n) := by
    dsimp only [x₁, y₀]
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    by_cases hw : w = e.1
    · subst hw
      rw [example37ArrowElem_mul_example37Idem_self]
      exact (Ring.jacobson (Example37Alg K n)).smul_of_tower_mem _
        ((Ring.jacobson (Example37Alg K n)).smul_of_tower_mem _
          (example37ArrowElem_mem_jacobson K n e.2.2))
    · rw [example37ArrowElem_mul_example37Idem_of_ne K n e.2.2 hw, smul_zero, smul_zero]
      exact (Ring.jacobson (Example37Alg K n)).zero_mem
  have hjac : x₀ * y₁ + (x₁ * y₀ + x₁ * y₁) ∈ Ring.jacobson (Example37Alg K n) :=
    (Ring.jacobson (Example37Alg K n)).add_mem
      ((Ring.jacobson (Example37Alg K n)).mul_mem_left x₀ hy₁)
      ((Ring.jacobson (Example37Alg K n)).add_mem hx₁y₀
        ((Ring.jacobson (Example37Alg K n)).mul_mem_left x₁ hy₁))
  have hxy : x * y = x₀ * y₀ + (x₀ * y₁ + (x₁ * y₀ + x₁ * y₁)) := by
    rw [hx, hy, add_mul, mul_add, mul_add, add_assoc]
  have h00 : x₀ * y₀ = ∑ w : Example37Vertex n,
      ((example37Basis K n).repr x (Sum.inl w) * (example37Basis K n).repr y (Sum.inl w)) •
        example37Idem K n w := by
    dsimp only [x₀, y₀]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single w]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, example37Idem_mul_self, smul_smul,
        mul_comm]
    · intro u _ hu
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        example37Idem_mul_of_ne K n hu.symm, smul_zero, smul_zero]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  rw [hxy, map_add, Finsupp.add_apply, (mem_jacobson_example37Alg_iff K n _).mp hjac v, add_zero,
    h00, map_sum, finsupp_sum_apply_37, Finset.sum_eq_single v]
  · rw [map_smul, Finsupp.smul_apply, ← example37Basis_inl, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro w _ hw
    rw [map_smul, Finsupp.smul_apply, ← example37Basis_inl, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (Sum.inl_injective.ne hw.symm), smul_zero]
  · intro hv; exact absurd (Finset.mem_univ v) hv

end AlgebraStructure

end Papers.arxiv_2406_00253

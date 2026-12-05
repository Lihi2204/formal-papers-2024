module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SubspaceGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bitvector Bridges and $\mathrm{GL}(n, 2)$ Row-Vector Action

This module provides shared $\mathbb{F}_2$-linear subspace lemmas, little-endian bitvector
equivalences on $\mathbb{F}_2^6$ and $\mathbb{F}_2^5$ (and their projective points), and the
right action of $\mathrm{GL}(n, 2)$ on row vectors together with projective stabilizers for
Crnković, De Boeck, Pavese, and Švob, *$q$-Analogs of divisible design graphs and Deza graphs*
(`main.tex`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_13230.zmod_two_eq_zero_or_one`,
  `Papers.arxiv_2405_13230.mem_span_singleton_zmod_two`,
  `Papers.arxiv_2405_13230.lineVertex_eq_iff_zmod_two`,
  `Papers.arxiv_2405_13230.mem_span_pair_zmod_two`,
  `Papers.arxiv_2405_13230.span_pair_eq_sup_zmod_two`: elementary $\mathbb{F}_2$-subspace lemmas.
- `Papers.arxiv_2405_13230.vec6Equiv`, `Papers.arxiv_2405_13230.vec5Equiv`,
  `Papers.arxiv_2405_13230.nonzeroVec6EquivVertex`,
  `Papers.arxiv_2405_13230.nonzeroVec5EquivVertex`: bitvector and projective point encodings.
- `Papers.arxiv_2405_13230.rowEquiv`, `Papers.arxiv_2405_13230.stabilizerGL`,
  `Papers.arxiv_2405_13230.ProjEquiv.stabilizerGL_nonempty_mulEquiv`,
  `Papers.arxiv_2405_13230.linearEquiv_iff_exists_rowEquiv`,
  `Papers.arxiv_2405_13230.matrix6ToBit`, `Papers.arxiv_2405_13230.bitVec6Mul`,
  `Papers.arxiv_2405_13230.bitMatMul6`: right $\mathrm{GL}(n, 2)$ action and bit-matrix helpers.
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph
open scoped Matrix

section F2Subspaces

/-- Every element of $\mathbb{F}_2$ is `0` or `1`. -/
lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

/-- Addition with oneself vanishes in $\mathbb{F}_2$. -/
lemma zmod_two_add_self (c : ZMod 2) : c + c = 0 := by revert c; decide

/-- Every element of $\mathbb{F}_2$ is idempotent under multiplication. -/
lemma zmod_two_mul_self (c : ZMod 2) : c * c = c := by revert c; decide

/-- Membership in the $\mathbb{F}_2$-span of a single vector `x`. -/
lemma mem_span_singleton_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} : y ∈ (ZMod 2) ∙ x ↔ y = 0 ∨ y = x := by
  rw [Submodule.mem_span_singleton]
  refine ⟨?_, fun h ↦ h.elim (fun hy ↦ ⟨0, by simp [hy]⟩) (fun hy ↦ ⟨1, by simp [hy]⟩)⟩
  rintro ⟨c, rfl⟩
  rcases zmod_two_eq_zero_or_one c with rfl | rfl <;> simp

/-- Two `ZMod 2` line vertices are equal iff their nonzero generators are equal. -/
lemma lineVertex_eq_iff_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    lineVertex (ZMod 2) hx = lineVertex (ZMod 2) hy ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hm : x ∈ (lineVertex (ZMod 2) hy).1 := by
    rw [← congrArg (fun Z : Vertex (ZMod 2) V ↦ Z.1) h, coe_lineVertex]
    exact Submodule.mem_span_singleton_self x
  rw [coe_lineVertex, mem_span_singleton_zmod_two] at hm
  exact hm.resolve_left hx

/-- Membership in a `ZMod 2` line vertex. -/
lemma mem_lineVertex_iff_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x : V} (hx : x ≠ 0) {y : V} : y ∈ (lineVertex (ZMod 2) hx).1 ↔ y = 0 ∨ y = x := by
  rw [coe_lineVertex, mem_span_singleton_zmod_two]

/-- Inclusion of a `ZMod 2` line vertex in a submodule `U`. -/
lemma lineVertex_le_iff_mem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x : V} (hx : x ≠ 0) {U : Submodule (ZMod 2) V} : (lineVertex (ZMod 2) hx).1 ≤ U ↔ x ∈ U := by
  rw [coe_lineVertex, Submodule.span_le, Set.singleton_subset_iff]; rfl

/-- Membership in the $\mathbb{F}_2$-span of two vectors `x` and `y`. -/
lemma mem_span_pair_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y z : V} : z ∈ Submodule.span (ZMod 2) {x, y} ↔ z = 0 ∨ z = x ∨ z = y ∨ z = x + y := by
  rw [Submodule.mem_span_pair]; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, b, rfl⟩
    rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp
  · rcases h with rfl | rfl | rfl | rfl
    exacts [⟨0, 0, by simp⟩, ⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, 1, by simp⟩]

/-- The join of two `ZMod 2` line vertices equals the span of their generators. -/
lemma span_pair_eq_sup_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    (lineVertex (ZMod 2) hx).1 ⊔ (lineVertex (ZMod 2) hy).1 = Submodule.span (ZMod 2) {x, y} := by
  rw [coe_lineVertex, coe_lineVertex, ← Submodule.span_union, Set.singleton_union]

end F2Subspaces

section BitVecEncodings

/-- Explicit equivalence between $\mathbb{F}_2^6$ and `Fin 64` via little-endian bit encoding. -/
@[expose] def vec6Equiv : (Fin 6 → ZMod 2) ≃ Fin 64 where
  toFun v := ⟨∑ i : Fin 6, (v i).val * 2 ^ i.1, by revert v; decide⟩
  invFun k i := ((k.1 / 2 ^ i.1) % 2 : ℕ)
  left_inv := by decide
  right_inv := by decide

lemma vec6Equiv_def (v : Fin 6 → ZMod 2) :
    (vec6Equiv v : ℕ) = ∑ i : Fin 6, (v i).val * 2 ^ i.1 := rfl
@[simp, grind =] lemma vec6Equiv_apply (v : Fin 6 → ZMod 2) :
    (vec6Equiv v : ℕ) = ∑ i : Fin 6, (v i).val * 2 ^ i.1 := rfl
@[simp, grind =] lemma vec6Equiv_symm_apply (k : Fin 64) (i : Fin 6) :
    vec6Equiv.symm k i = ((k.1 / 2 ^ i.1) % 2 : ℕ) := rfl
lemma vec6Equiv_zero : vec6Equiv 0 = 0 := by decide
@[simp, grind =] lemma vec6Equiv_eq_zero_iff (v : Fin 6 → ZMod 2) : vec6Equiv v = 0 ↔ v = 0 :=
  ⟨fun h ↦ vec6Equiv.injective (h.trans vec6Equiv_zero.symm), fun h ↦ h ▸ vec6Equiv_zero⟩

/-- Explicit equivalence between $\mathbb{F}_2^5$ and `Fin 32` via little-endian bit encoding. -/
@[expose] def vec5Equiv : (Fin 5 → ZMod 2) ≃ Fin 32 where
  toFun v := ⟨∑ i : Fin 5, (v i).val * 2 ^ i.1, by revert v; decide⟩
  invFun k i := ((k.1 / 2 ^ i.1) % 2 : ℕ)
  left_inv := by decide
  right_inv := by decide

lemma vec5Equiv_def (v : Fin 5 → ZMod 2) :
    (vec5Equiv v : ℕ) = ∑ i : Fin 5, (v i).val * 2 ^ i.1 := rfl
@[simp, grind =] lemma vec5Equiv_apply (v : Fin 5 → ZMod 2) :
    (vec5Equiv v : ℕ) = ∑ i : Fin 5, (v i).val * 2 ^ i.1 := rfl
@[simp, grind =] lemma vec5Equiv_symm_apply (k : Fin 32) (i : Fin 5) :
    vec5Equiv.symm k i = ((k.1 / 2 ^ i.1) % 2 : ℕ) := rfl
lemma vec5Equiv_zero : vec5Equiv 0 = 0 := by decide
@[simp, grind =] lemma vec5Equiv_eq_zero_iff (v : Fin 5 → ZMod 2) : vec5Equiv v = 0 ↔ v = 0 :=
  ⟨fun h ↦ vec5Equiv.injective (h.trans vec5Equiv_zero.symm), fun h ↦ h ▸ vec5Equiv_zero⟩

/-- Canonical bijection between nonzero vectors in $\mathbb{F}_2^6$ and $\mathrm{PG}(5, 2)$
vertices. -/
@[expose] noncomputable def nonzeroVec6EquivVertex :
    {x : Fin 6 → ZMod 2 // x ≠ 0} ≃ Vertex (ZMod 2) (Fin 6 → ZMod 2) where
  toFun x := lineVertex (ZMod 2) x.2
  invFun X := ⟨(exists_span_singleton_eq X).choose, (exists_span_singleton_eq X).choose_spec.1⟩
  left_inv x := by
    ext1
    have hs := (exists_span_singleton_eq (lineVertex (ZMod 2) x.2)).choose_spec
    have hm := Submodule.mem_span_singleton_self (R := ZMod 2)
      (exists_span_singleton_eq (lineVertex (ZMod 2) x.2)).choose
    rw [hs.2] at hm; simp only [mem_lineVertex_iff_zmod_two] at hm; exact hm.resolve_left hs.1
  right_inv X := Subtype.ext ((coe_lineVertex (K := ZMod 2) _).trans
    (exists_span_singleton_eq X).choose_spec.2)

lemma nonzeroVec6EquivVertex_def :
    (nonzeroVec6EquivVertex :
      {x : Fin 6 → ZMod 2 // x ≠ 0} → Vertex (ZMod 2) (Fin 6 → ZMod 2)) =
      fun x ↦ lineVertex (ZMod 2) x.2 := rfl
@[simp, grind =] lemma nonzeroVec6EquivVertex_apply (x : {x : Fin 6 → ZMod 2 // x ≠ 0}) :
    nonzeroVec6EquivVertex x = lineVertex (ZMod 2) x.2 := rfl
lemma span_nonzeroVec6EquivVertex_symm (X : Vertex (ZMod 2) (Fin 6 → ZMod 2)) :
    (ZMod 2) ∙ (nonzeroVec6EquivVertex.symm X).1 = X.1 := by
  have h := congrArg (fun Y : Vertex (ZMod 2) (Fin 6 → ZMod 2) ↦ Y.1)
    (nonzeroVec6EquivVertex.apply_symm_apply X)
  rw [nonzeroVec6EquivVertex_apply, coe_lineVertex] at h; exact h
lemma mem_vertex_iff_eq_zero_or_nonzeroVec6 (X : Vertex (ZMod 2) (Fin 6 → ZMod 2))
    (w : Fin 6 → ZMod 2) : w ∈ X.1 ↔ w = 0 ∨ w = (nonzeroVec6EquivVertex.symm X).1 := by
  rw [← span_nonzeroVec6EquivVertex_symm X, mem_span_singleton_zmod_two]
lemma vertex_le_iff_nonzeroVec6_mem (X : Vertex (ZMod 2) (Fin 6 → ZMod 2))
    (U : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
    X.1 ≤ U ↔ (nonzeroVec6EquivVertex.symm X).1 ∈ U := by
  rw [← span_nonzeroVec6EquivVertex_symm X, Submodule.span_le, Set.singleton_subset_iff]; rfl
@[simp, grind =] lemma nonzeroVec6EquivVertex_symm_lineVertex {x : Fin 6 → ZMod 2} (hx : x ≠ 0) :
    (nonzeroVec6EquivVertex.symm (lineVertex (ZMod 2) hx)).1 = x :=
  congrArg Subtype.val (nonzeroVec6EquivVertex.left_inv ⟨x, hx⟩)
lemma nonzeroVec6_inj {X Y : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (h : (nonzeroVec6EquivVertex.symm X).1 = (nonzeroVec6EquivVertex.symm Y).1) : X = Y :=
  nonzeroVec6EquivVertex.symm.injective (Subtype.ext h)

/-- Canonical bijection between nonzero vectors in $\mathbb{F}_2^5$ and $\mathrm{PG}(4, 2)$
vertices. -/
@[expose] noncomputable def nonzeroVec5EquivVertex :
    {x : Fin 5 → ZMod 2 // x ≠ 0} ≃ Vertex (ZMod 2) (Fin 5 → ZMod 2) where
  toFun x := lineVertex (ZMod 2) x.2
  invFun X := ⟨(exists_span_singleton_eq X).choose, (exists_span_singleton_eq X).choose_spec.1⟩
  left_inv x := by
    ext1
    have hs := (exists_span_singleton_eq (lineVertex (ZMod 2) x.2)).choose_spec
    have hm := Submodule.mem_span_singleton_self (R := ZMod 2)
      (exists_span_singleton_eq (lineVertex (ZMod 2) x.2)).choose
    rw [hs.2] at hm; simp only [mem_lineVertex_iff_zmod_two] at hm; exact hm.resolve_left hs.1
  right_inv X := Subtype.ext ((coe_lineVertex (K := ZMod 2) _).trans
    (exists_span_singleton_eq X).choose_spec.2)

lemma nonzeroVec5EquivVertex_def :
    (nonzeroVec5EquivVertex :
      {x : Fin 5 → ZMod 2 // x ≠ 0} → Vertex (ZMod 2) (Fin 5 → ZMod 2)) =
      fun x ↦ lineVertex (ZMod 2) x.2 := rfl
@[simp, grind =] lemma nonzeroVec5EquivVertex_apply (x : {x : Fin 5 → ZMod 2 // x ≠ 0}) :
    nonzeroVec5EquivVertex x = lineVertex (ZMod 2) x.2 := rfl
lemma span_nonzeroVec5EquivVertex_symm (X : Vertex (ZMod 2) (Fin 5 → ZMod 2)) :
    (ZMod 2) ∙ (nonzeroVec5EquivVertex.symm X).1 = X.1 := by
  have h := congrArg (fun Y : Vertex (ZMod 2) (Fin 5 → ZMod 2) ↦ Y.1)
    (nonzeroVec5EquivVertex.apply_symm_apply X)
  rw [nonzeroVec5EquivVertex_apply, coe_lineVertex] at h; exact h
lemma mem_vertex_iff_eq_zero_or_nonzeroVec5 (X : Vertex (ZMod 2) (Fin 5 → ZMod 2))
    (w : Fin 5 → ZMod 2) : w ∈ X.1 ↔ w = 0 ∨ w = (nonzeroVec5EquivVertex.symm X).1 := by
  rw [← span_nonzeroVec5EquivVertex_symm X, mem_span_singleton_zmod_two]
lemma vertex_le_iff_nonzeroVec5_mem (X : Vertex (ZMod 2) (Fin 5 → ZMod 2))
    (U : Submodule (ZMod 2) (Fin 5 → ZMod 2)) :
    X.1 ≤ U ↔ (nonzeroVec5EquivVertex.symm X).1 ∈ U := by
  rw [← span_nonzeroVec5EquivVertex_symm X, Submodule.span_le, Set.singleton_subset_iff]; rfl
@[simp, grind =] lemma nonzeroVec5EquivVertex_symm_lineVertex {x : Fin 5 → ZMod 2} (hx : x ≠ 0) :
    (nonzeroVec5EquivVertex.symm (lineVertex (ZMod 2) hx)).1 = x :=
  congrArg Subtype.val (nonzeroVec5EquivVertex.left_inv ⟨x, hx⟩)
lemma nonzeroVec5_inj {X Y : Vertex (ZMod 2) (Fin 5 → ZMod 2)}
    (h : (nonzeroVec5EquivVertex.symm X).1 = (nonzeroVec5EquivVertex.symm Y).1) : X = Y :=
  nonzeroVec5EquivVertex.symm.injective (Subtype.ext h)

end BitVecEncodings

section GLRowAction

/-- Right action of `g : GL (Fin n) (ZMod 2)` on row vectors `Fin n → ZMod 2` via `v ᵥ* g.1`. -/
@[expose] def rowEquiv {n : ℕ} (g : GL (Fin n) (ZMod 2)) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun v := v ᵥ* g.1
  map_add' u v := Matrix.add_vecMul g.1 u v
  map_smul' c v := Matrix.smul_vecMul c v g.1
  invFun v := v ᵥ* (g⁻¹ : GL (Fin n) (ZMod 2)).1
  left_inv v := by
    dsimp only
    rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]
  right_inv v := by
    dsimp only
    rw [Matrix.vecMul_vecMul, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]

lemma rowEquiv_def {n : ℕ} (g : GL (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :
    rowEquiv g v = v ᵥ* g.1 := rfl
@[simp, grind =] lemma rowEquiv_apply {n : ℕ} (g : GL (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :
    rowEquiv g v = v ᵥ* g.1 := rfl
@[simp, grind =] lemma rowEquiv_symm_apply {n : ℕ} (g : GL (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :
    (rowEquiv g).symm v = v ᵥ* (g⁻¹ : GL (Fin n) (ZMod 2)).1 := rfl
lemma rowEquiv_one {n : ℕ} :
    rowEquiv (1 : GL (Fin n) (ZMod 2)) = LinearEquiv.refl (ZMod 2) (Fin n → ZMod 2) := by
  ext1 v; rw [rowEquiv_apply, Matrix.GeneralLinearGroup.coe_one, Matrix.vecMul_one]; rfl
lemma rowEquiv_mul {n : ℕ} (g h : GL (Fin n) (ZMod 2)) (v : Fin n → ZMod 2) :
    rowEquiv (g * h) v = rowEquiv h (rowEquiv g v) := by
  rw [rowEquiv_apply, Matrix.GeneralLinearGroup.coe_mul, ← Matrix.vecMul_vecMul]; rfl
lemma rowEquiv_inv {n : ℕ} (g : GL (Fin n) (ZMod 2)) :
    rowEquiv g⁻¹ = (rowEquiv g).symm := by
  ext1 v; rw [rowEquiv_apply, rowEquiv_symm_apply]
lemma rowEquiv_injective {n : ℕ} : Function.Injective (rowEquiv (n := n)) := by
  intro g h hgh; apply Matrix.GeneralLinearGroup.ext; intro i j
  have hi := congrArg (fun e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) ↦
    e (Pi.single i 1) j) hgh
  rwa [rowEquiv_apply, rowEquiv_apply, Matrix.single_one_vecMul, Matrix.single_one_vecMul] at hi

/-- Every `ZMod 2`-linear equivalence on `Fin n → ZMod 2` arises as `rowEquiv g` for a unique
element `g : GL (Fin n) (ZMod 2)`. -/
theorem linearEquiv_iff_exists_rowEquiv {n : ℕ}
    (e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ∃! g : GL (Fin n) (ZMod 2), rowEquiv g = e := by
  let M : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j ↦ e (Pi.single i 1) j
  let N : Matrix (Fin n) (Fin n) (ZMod 2) := fun i j ↦ e.symm (Pi.single i 1) j
  have hmat : ∀ (f : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (v : Fin n → ZMod 2),
      v ᵥ* (fun i j ↦ f (Pi.single i 1) j) = f v := fun f v ↦ by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul]; ext j; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  have hM := hmat e; have hN := hmat e.symm
  have hMN : M * N = 1 := Matrix.ext_of_single_vecMul fun i ↦ by
    rw [← Matrix.vecMul_vecMul, hM, hN, e.symm_apply_apply, Matrix.vecMul_one]
  have hNM : N * M = 1 := Matrix.ext_of_single_vecMul fun i ↦ by
    rw [← Matrix.vecMul_vecMul, hN, hM, e.apply_symm_apply, Matrix.vecMul_one]
  refine ⟨⟨M, N, hMN, hNM⟩, ?_, fun h hh ↦ rowEquiv_injective (hh.trans ?_)⟩
  · ext1 v; exact hM v
  · ext1 v; exact (hM v).symm

private lemma map_linearEquiv_image_comp {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (e₁ e₂ : V ≃ₗ[K] V) (E : Set (Submodule K V)) :
    (Submodule.map (e₁.trans e₂).toLinearMap) '' E =
      (Submodule.map e₂.toLinearMap) '' ((Submodule.map e₁.toLinearMap) '' E) := by
  ext U; simp only [Set.mem_image]
  refine ⟨fun ⟨W, hW, hWU⟩ ↦ ⟨W.map e₁.toLinearMap, ⟨W, hW, rfl⟩, ?_⟩,
    fun ⟨_, ⟨W, hW, rfl⟩, hWU⟩ ↦ ⟨W, hW, ?_⟩⟩
  · rw [← hWU]; ext z; simp
  · rw [← hWU]; ext z; simp

private lemma map_linearEquiv_symm_image {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {E₁ E₂ : Set (Submodule K V)} (e : V ≃ₗ[K] V)
    (he : (Submodule.map e.toLinearMap) '' E₁ = E₂) :
    (Submodule.map e.symm.toLinearMap) '' E₂ = E₁ := by
  rw [← he, ← map_linearEquiv_image_comp]; ext U; simp

private lemma rowEquiv_mul_eq_trans {n : ℕ} (x y : GL (Fin n) (ZMod 2)) :
    rowEquiv (x * y) = (rowEquiv x).trans (rowEquiv y) := by
  ext1 v; rw [LinearEquiv.trans_apply, rowEquiv_mul]

/-- Stabilizer in `GL (Fin n) (ZMod 2)` of a set `E` of submodules under the right row-vector
action. -/
def stabilizerGL {n : ℕ} (E : Set (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    Subgroup (GL (Fin n) (ZMod 2)) where
  carrier := {g | (Submodule.map (rowEquiv g).toLinearMap) '' E = E}
  one_mem' := by ext U; simp [rowEquiv_one]
  mul_mem' {a b} ha hb := by
    change (Submodule.map (rowEquiv (a * b)).toLinearMap) '' E = E
    change (Submodule.map (rowEquiv a).toLinearMap) '' E = E at ha
    change (Submodule.map (rowEquiv b).toLinearMap) '' E = E at hb
    rw [rowEquiv_mul_eq_trans, map_linearEquiv_image_comp, ha, hb]
  inv_mem' {a} ha := by
    change (Submodule.map (rowEquiv a⁻¹).toLinearMap) '' E = E
    change (Submodule.map (rowEquiv a).toLinearMap) '' E = E at ha
    rw [rowEquiv_inv]; exact map_linearEquiv_symm_image (rowEquiv a) ha

lemma stabilizerGL_def {n : ℕ} (E : Set (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    (stabilizerGL E : Set (GL (Fin n) (ZMod 2))) =
      {g | (Submodule.map (rowEquiv g).toLinearMap) '' E = E} := by ext g; rfl

@[simp, grind =] lemma mem_stabilizerGL_iff {n : ℕ}
    {E : Set (Submodule (ZMod 2) (Fin n → ZMod 2))} {g : GL (Fin n) (ZMod 2)} :
    g ∈ stabilizerGL E ↔ (Submodule.map (rowEquiv g).toLinearMap) '' E = E := Iff.rfl

/-- Projectively equivalent sets of subspaces on $\mathbb{F}_2^n$ have isomorphic stabilizers
in $\mathrm{GL}(n, 2)$. -/
theorem ProjEquiv.stabilizerGL_nonempty_mulEquiv {n : ℕ}
    {E₁ E₂ : Set (Submodule (ZMod 2) (Fin n → ZMod 2))} (h : ProjEquiv E₁ E₂) :
    Nonempty (stabilizerGL E₁ ≃* stabilizerGL E₂) := by
  obtain ⟨e, he⟩ := projEquiv_iff.mp h
  obtain ⟨a, ha, -⟩ := linearEquiv_iff_exists_rowEquiv e; subst ha
  have he_inv : (Submodule.map (rowEquiv a⁻¹).toLinearMap) '' E₂ = E₁ := by
    rw [rowEquiv_inv]; exact map_linearEquiv_symm_image (rowEquiv a) he
  have hconj : ∀ {A B : Set (Submodule (ZMod 2) (Fin n → ZMod 2))} (u : GL (Fin n) (ZMod 2))
      (hu : (Submodule.map (rowEquiv u).toLinearMap) '' A = B) {g : GL (Fin n) (ZMod 2)},
      g ∈ stabilizerGL A → u⁻¹ * g * u ∈ stabilizerGL B := fun {A B} u hu {g} hg ↦ by
    have hu_inv : (Submodule.map (rowEquiv u⁻¹).toLinearMap) '' B = A := by
      rw [rowEquiv_inv]; exact map_linearEquiv_symm_image (rowEquiv u) hu
    rw [mem_stabilizerGL_iff] at hg ⊢
    rw [rowEquiv_mul_eq_trans, map_linearEquiv_image_comp, rowEquiv_mul_eq_trans,
      map_linearEquiv_image_comp, hu_inv, hg, hu]
  refine ⟨{
    toFun := fun g ↦ ⟨a⁻¹ * g.1 * a, hconj a he g.2⟩
    invFun := fun h ↦ ⟨a * h.1 * a⁻¹, hconj a⁻¹ he_inv h.2⟩
    left_inv := fun g ↦ Subtype.ext (by group)
    right_inv := fun h ↦ Subtype.ext (by group)
    map_mul' := fun g₁ g₂ ↦ Subtype.ext (by
      change a⁻¹ * (g₁.1 * g₂.1) * a = (a⁻¹ * g₁.1 * a) * (a⁻¹ * g₂.1 * a); group) }⟩

end GLRowAction

section BitMatrixHelpers

/-- Bitwise addition (XOR) on `Fin 64` corresponding to vector addition in $\mathbb{F}_2^6$. -/
@[expose] def bitAdd6 (a b : Fin 64) : Fin 64 :=
  ⟨a.1 ^^^ b.1, by simpa using Nat.xor_lt_two_pow (n := 6) a.2 b.2⟩

/-- Bitwise addition (XOR) on `Fin 32` corresponding to vector addition in $\mathbb{F}_2^5$. -/
@[expose] def bitAdd5 (a b : Fin 32) : Fin 32 :=
  ⟨a.1 ^^^ b.1, by simpa using Nat.xor_lt_two_pow (n := 5) a.2 b.2⟩

private lemma vec6Equiv_symm_add (a b : Fin 64) :
    vec6Equiv (vec6Equiv.symm a + vec6Equiv.symm b) = bitAdd6 a b := by revert a b; decide
private lemma vec5Equiv_symm_add (a b : Fin 32) :
    vec5Equiv (vec5Equiv.symm a + vec5Equiv.symm b) = bitAdd5 a b := by revert a b; decide

@[simp, grind =] lemma vec6Equiv_add (x y : Fin 6 → ZMod 2) :
    vec6Equiv (x + y) = bitAdd6 (vec6Equiv x) (vec6Equiv y) := by
  simpa [vec6Equiv.symm_apply_apply] using vec6Equiv_symm_add (vec6Equiv x) (vec6Equiv y)
@[simp, grind =] lemma vec5Equiv_add (x y : Fin 5 → ZMod 2) :
    vec5Equiv (x + y) = bitAdd5 (vec5Equiv x) (vec5Equiv y) := by
  simpa [vec5Equiv.symm_apply_apply] using vec5Equiv_symm_add (vec5Equiv x) (vec5Equiv y)

/-- Encode a $6 \times 6$ matrix over $\mathbb{F}_2$ as `Fin 6 → Fin 64` row bitvectors. -/
@[expose] def matrix6ToBit (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) : Fin 6 → Fin 64 :=
  fun i ↦ vec6Equiv (M i)
lemma matrix6ToBit_def (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    matrix6ToBit M = fun i ↦ vec6Equiv (M i) := rfl
@[simp, grind =] lemma matrix6ToBit_apply (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) (i : Fin 6) :
    matrix6ToBit M i = vec6Equiv (M i) := rfl
lemma matrix6ToBit_injective : Function.Injective matrix6ToBit := fun _ _ h ↦
  Matrix.ext fun i j ↦ congrFun (vec6Equiv.injective (congrFun h i)) j

@[simp, grind =] lemma bitAdd6_val (a b : Fin 64) : (bitAdd6 a b).1 = a.1 ^^^ b.1 := rfl

/-- Bitwise row-vector-matrix product on `Fin 64` and `Fin 6 → Fin 64`. -/
@[expose] def bitVec6Mul (k : Fin 64) (B : Fin 6 → Fin 64) : Fin 64 :=
  let b : Fin 6 → Fin 64 := fun i ↦ if (k.1 / 2 ^ i.1) % 2 = 1 then B i else 0
  bitAdd6 (bitAdd6 (b 0) (b 1)) (bitAdd6 (bitAdd6 (b 2) (b 3)) (bitAdd6 (b 4) (b 5)))

lemma bitVec6Mul_val (k : Fin 64) (B : Fin 6 → Fin 64) :
    (bitVec6Mul k B).1 =
      (if k.1 % 2 = 1 then (B 0).1 else 0) ^^^
      ((if (k.1 / 2) % 2 = 1 then (B 1).1 else 0) ^^^
      ((if (k.1 / 4) % 2 = 1 then (B 2).1 else 0) ^^^
      ((if (k.1 / 8) % 2 = 1 then (B 3).1 else 0) ^^^
      ((if (k.1 / 16) % 2 = 1 then (B 4).1 else 0) ^^^
      (if (k.1 / 32) % 2 = 1 then (B 5).1 else 0))))) := by
  simp only [bitVec6Mul, bitAdd6_val, Fin.isValue, Fin.val_zero, Fin.val_one,
    pow_zero, Nat.div_one, pow_one, Nat.xor_assoc, apply_ite Fin.val]
  norm_num

/-- Bitwise matrix multiplication on `(Fin 6 → Fin 64)`. -/
@[expose] def bitMatMul6 (A B : Fin 6 → Fin 64) : Fin 6 → Fin 64 :=
  fun i ↦ bitVec6Mul (A i) B

@[simp, grind =] lemma bitMatMul6_apply (A B : Fin 6 → Fin 64) (i : Fin 6) :
    bitMatMul6 A B i = bitVec6Mul (A i) B := rfl

lemma vec6Equiv_vecMul (v : Fin 6 → ZMod 2) (M : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    vec6Equiv (v ᵥ* M) = bitVec6Mul (vec6Equiv v) (matrix6ToBit M) := by
  have hterm : ∀ i : Fin 6,
      vec6Equiv (v i • M i) =
        if ((vec6Equiv v).1 / 2 ^ i.1) % 2 = 1 then matrix6ToBit M i else 0 := by
    intro i
    have hbit : ((vec6Equiv v).1 / 2 ^ i.1) % 2 = (v i).val := by
      have h := vec6Equiv_symm_apply (vec6Equiv v) i
      rw [vec6Equiv.symm_apply_apply] at h; simpa using (congrArg ZMod.val h).symm
    rw [hbit]; have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod_two_eq_zero_or_one (v i) with h0 | h1
    · simp [h0, vec6Equiv_zero]
    · simp [h1, hv1]
  have hreassoc : ∀ a0 a1 a2 a3 a4 a5 : Fin 6 → ZMod 2,
      vec6Equiv (a0 + a1 + a2 + a3 + a4 + a5) =
        bitAdd6 (bitAdd6 (vec6Equiv a0) (vec6Equiv a1))
          (bitAdd6 (bitAdd6 (vec6Equiv a2) (vec6Equiv a3))
            (bitAdd6 (vec6Equiv a4) (vec6Equiv a5))) := by
    intro a0 a1 a2 a3 a4 a5
    have heq : a0 + a1 + a2 + a3 + a4 + a5 = (a0 + a1) + ((a2 + a3) + (a4 + a5)) := by ac_rfl
    rw [heq]; simp only [vec6Equiv_add]
  rw [Matrix.vecMul_eq_sum v M, Fin.sum_univ_six, hreassoc,
    hterm 0, hterm 1, hterm 2, hterm 3, hterm 4, hterm 5]
  rfl

lemma matrix6ToBit_mul (A B : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    matrix6ToBit (A * B) = bitMatMul6 (matrix6ToBit A) (matrix6ToBit B) := by
  ext i; exact congrArg Fin.val (by
    change vec6Equiv ((A * B) i) = bitVec6Mul (vec6Equiv (A i)) (matrix6ToBit B)
    rw [Matrix.mul_apply_eq_vecMul, vec6Equiv_vecMul])

/-- Encode a $5 \times 5$ matrix over $\mathbb{F}_2$ as `Fin 5 → Fin 32` row bitvectors. -/
@[expose] def matrix5ToBit (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) : Fin 5 → Fin 32 :=
  fun i ↦ vec5Equiv (M i)
lemma matrix5ToBit_def (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) :
    matrix5ToBit M = fun i ↦ vec5Equiv (M i) := rfl
@[simp, grind =] lemma matrix5ToBit_apply (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) (i : Fin 5) :
    matrix5ToBit M i = vec5Equiv (M i) := rfl
lemma matrix5ToBit_injective : Function.Injective matrix5ToBit := fun _ _ h ↦
  Matrix.ext fun i j ↦ congrFun (vec5Equiv.injective (congrFun h i)) j

/-- Bitwise row-vector-matrix product on `Fin 32` and `Fin 5 → Fin 32`. -/
@[expose] def bitVec5Mul (k : Fin 32) (B : Fin 5 → Fin 32) : Fin 32 :=
  let b : Fin 5 → Fin 32 := fun i ↦ if (k.1 / 2 ^ i.1) % 2 = 1 then B i else 0
  bitAdd5 (bitAdd5 (b 0) (b 1)) (bitAdd5 (b 2) (bitAdd5 (b 3) (b 4)))

/-- Bitwise matrix multiplication on `(Fin 5 → Fin 32)`. -/
@[expose] def bitMatMul5 (A B : Fin 5 → Fin 32) : Fin 5 → Fin 32 :=
  fun i ↦ bitVec5Mul (A i) B

lemma vec5Equiv_vecMul (v : Fin 5 → ZMod 2) (M : Matrix (Fin 5) (Fin 5) (ZMod 2)) :
    vec5Equiv (v ᵥ* M) = bitVec5Mul (vec5Equiv v) (matrix5ToBit M) := by
  have hterm : ∀ i : Fin 5,
      vec5Equiv (v i • M i) =
        if ((vec5Equiv v).1 / 2 ^ i.1) % 2 = 1 then matrix5ToBit M i else 0 := by
    intro i
    have hbit : ((vec5Equiv v).1 / 2 ^ i.1) % 2 = (v i).val := by
      have h := vec5Equiv_symm_apply (vec5Equiv v) i
      rw [vec5Equiv.symm_apply_apply] at h; simpa using (congrArg ZMod.val h).symm
    rw [hbit]; have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod_two_eq_zero_or_one (v i) with h0 | h1
    · simp [h0, vec5Equiv_zero]
    · simp [h1, hv1]
  have hreassoc : ∀ a0 a1 a2 a3 a4 : Fin 5 → ZMod 2,
      vec5Equiv (a0 + a1 + a2 + a3 + a4) =
        bitAdd5 (bitAdd5 (vec5Equiv a0) (vec5Equiv a1))
          (bitAdd5 (vec5Equiv a2) (bitAdd5 (vec5Equiv a3) (vec5Equiv a4))) := by
    intro a0 a1 a2 a3 a4
    have heq : a0 + a1 + a2 + a3 + a4 = (a0 + a1) + (a2 + (a3 + a4)) := by ac_rfl
    rw [heq]; simp only [vec5Equiv_add]
  rw [Matrix.vecMul_eq_sum v M, Fin.sum_univ_five, hreassoc,
    hterm 0, hterm 1, hterm 2, hterm 3, hterm 4]
  rfl

lemma matrix5ToBit_mul (A B : Matrix (Fin 5) (Fin 5) (ZMod 2)) :
    matrix5ToBit (A * B) = bitMatMul5 (matrix5ToBit A) (matrix5ToBit B) := by
  ext i; exact congrArg Fin.val (by
    change vec5Equiv ((A * B) i) = bitVec5Mul (vec5Equiv (A i)) (matrix5ToBit B)
    rw [Matrix.mul_apply_eq_vecMul, vec5Equiv_vecMul])

end BitMatrixHelpers

section PGLBridge

/-- Over $\mathbb{F}_2$, the scalar unit group `(ZMod 2)ˣ` is trivial, so the quotient projection
`GL n (ZMod 2) →* PGL(n, ZMod 2)` is a group isomorphism. -/
noncomputable def glZMod2EquivPGL (n : Type*) [Fintype n] [DecidableEq n] :
    GL n (ZMod 2) ≃* Matrix.ProjGenLinGroup n (ZMod 2) :=
  MulEquiv.ofBijective Matrix.ProjGenLinGroup.mk ⟨fun g₁ g₂ h ↦ by
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
    have hu1 : u = 1 := Units.ext <| by
      rcases zmod_two_eq_zero_or_one u.1 with h0 | h1
      · have h01 : (0 : ZMod 2) ≠ 1 := by decide
        exact absurd (by simpa [h0] using u.mul_inv) h01
      · exact h1
    simpa [hu1] using hu, Matrix.ProjGenLinGroup.mk_surjective⟩

lemma glZMod2EquivPGL_def (n : Type*) [Fintype n] [DecidableEq n] :
    (glZMod2EquivPGL n : GL n (ZMod 2) → Matrix.ProjGenLinGroup n (ZMod 2)) =
      Matrix.ProjGenLinGroup.mk := by
  unfold glZMod2EquivPGL; rfl

@[simp, grind =] lemma glZMod2EquivPGL_apply {n : Type*} [Fintype n] [DecidableEq n]
    (g : GL n (ZMod 2)) : glZMod2EquivPGL n g = Matrix.ProjGenLinGroup.mk g := by
  unfold glZMod2EquivPGL; rfl

/-- Projective stabilizer in `PGL(Fin n, ZMod 2)` of a set of subspaces `E` of $\mathbb{F}_2^n$.
-/
noncomputable def stabilizerPGL {n : ℕ} (E : Set (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    Subgroup (Matrix.ProjGenLinGroup (Fin n) (ZMod 2)) :=
  (stabilizerGL E).map (glZMod2EquivPGL (Fin n)).toMonoidHom

lemma stabilizerPGL_def {n : ℕ} (E : Set (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    stabilizerPGL E = (stabilizerGL E).map (glZMod2EquivPGL (Fin n)).toMonoidHom := by
  unfold stabilizerPGL; rfl

@[simp, grind =] lemma mem_stabilizerPGL_mk_iff {n : ℕ}
    {E : Set (Submodule (ZMod 2) (Fin n → ZMod 2))} {g : GL (Fin n) (ZMod 2)} :
    Matrix.ProjGenLinGroup.mk g ∈ stabilizerPGL E ↔ g ∈ stabilizerGL E := by
  rw [stabilizerPGL_def, Subgroup.mem_map]
  refine ⟨fun ⟨x, hx, hxg⟩ ↦ ?_, fun hg ↦ ⟨g, hg, glZMod2EquivPGL_apply g⟩⟩
  rw [MulEquiv.coe_toMonoidHom, glZMod2EquivPGL_apply] at hxg
  exact (glZMod2EquivPGL (Fin n)).injective (by simpa using hxg) ▸ hx

/-- Canonical group isomorphism between `stabilizerGL E` and `stabilizerPGL E`. -/
noncomputable def stabilizerGL_mulEquiv_stabilizerPGL {n : ℕ}
    (E : Set (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    stabilizerGL E ≃* stabilizerPGL E :=
  (glZMod2EquivPGL (Fin n)).subgroupMap (stabilizerGL E)

/-- Over $\mathbb{F}_2$, the projective stabilizer has the same cardinality as `stabilizerGL E`.
-/
theorem natCard_stabilizerPGL {n : ℕ}
    (E : Set (Submodule (ZMod 2) (Fin n → ZMod 2))) :
    Nat.card (stabilizerPGL E) = Nat.card (stabilizerGL E) :=
  (Nat.card_congr (stabilizerGL_mulEquiv_stabilizerPGL E).toEquiv).symm

end PGLBridge

end Papers.arxiv_2405_13230

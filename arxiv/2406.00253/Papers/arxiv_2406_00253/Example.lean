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

public import Papers.arxiv_2406_00253.Defs
public import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import TauCeti.RingTheory.Jacobson.Semiprimary

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Artinian.Ring
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic
import TauCeti.RepresentationTheory.Quiver.SemisimpleQuotient

/-!
# Example of Arbitrarily Different Opposite Finitistic Dimensions (Example 2.5)

This module formalizes Example 2.5 (`ex:findim and op arbitrarily different`) of Ruoyu Guo's
*Symmetry of Derived Delooping Level* (`arXiv:2406.00253v2`, `Submission_v3.tex`).

For any field `K` and `n : ℕ`, let `ExampleVertex n` be the `(n + 1)`-vertex quiver with upper row
`top i` (`i : Fin n`, corresponding to `1, ..., n`) and bottom vertex `bot` (`1'`), equipped (in
`TauCeti.pathAlgebra` composition order) with horizontal arrows `top (k + 1) ⟶ top k`, vertical
arrow `top 0 ⟶ bot` (for `1 ≤ n`), and loop `bot ⟶ bot`, and let `ExampleAlg K n = KQ / rad² KQ`.
Then:
* `gldimRight (ExampleAlg K n) = ⊤` (for `1 ≤ n`);
* `findimRight (ExampleAlg K n) = FindimRight (ExampleAlg K n) = n` (for `1 ≤ n`);
* `findimLeft (ExampleAlg K n) = FindimLeft (ExampleAlg K n) = 0`.

## Main results

* `exampleAlg_findimRight_ge`: `n ≤ findim Λ` (for `1 ≤ n`).
* `exampleAlg_findimLeft_eq_zero`: `findim Λᵒᵖ = 0`.
* `exampleAlg_FindimLeft_eq_zero`: `Findim Λᵒᵖ = 0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_00253

open CategoryTheory CategoryTheory.Abelian MulOpposite TauCeti TauCeti.PathAlgebra

universe u

/-! ### 1. Quiver and Radical-Square-Zero Quotient Algebra -/

section QuiverDef

/-- The `n + 1` vertices `{top 0, ..., top (n - 1), bot}` (corresponding to `1, ..., n, 1'`) of
the `(n + 1)`-vertex quiver. -/
inductive ExampleVertex (n : ℕ) : Type
  | top (i : Fin n) : ExampleVertex n
  | bot : ExampleVertex n
  deriving DecidableEq

/-- Equivalence between `ExampleVertex n` and `Fin n ⊕ Unit`. -/
def exampleVertexEquiv (n : ℕ) : ExampleVertex n ≃ Fin n ⊕ Unit where
  toFun
    | .top i => Sum.inl i
    | .bot => Sum.inr ()
  invFun
    | Sum.inl i => .top i
    | Sum.inr () => .bot
  left_inv
    | .top _ => rfl
    | .bot => rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr () => rfl

/-- Finite type instance on `ExampleVertex n`. -/
instance instFintypeExampleVertex (n : ℕ) : Fintype (ExampleVertex n) :=
  Fintype.ofEquiv (Fin n ⊕ Unit) (exampleVertexEquiv n).symm

/-- `ExampleVertex n` has exactly `n + 1` vertices. -/
lemma card_exampleVertex (n : ℕ) : Fintype.card (ExampleVertex n) = n + 1 := by
  rw [Fintype.card_congr (exampleVertexEquiv n)]
  simp

/-- Arrows of the `(n + 1)`-vertex quiver (oriented in `TauCeti.pathAlgebra` composition order,
so `a : u ⟶ v` means `e_v * bar a = bar a = bar a * e_u`):
horizontal arrows `top (k + 1) ⟶ top k`, vertical arrow `top 0 ⟶ bot`, and loop `bot ⟶ bot`. -/
def ExampleArrow (n : ℕ) : ExampleVertex n → ExampleVertex n → Type
  | .top a, .top b => PLift (a.val = b.val + 1)
  | .top a, .bot => PLift (a.val = 0)
  | .bot, .bot => PUnit
  | .bot, .top _ => PEmpty

/-- Quiver instance on `ExampleVertex n` given by `ExampleArrow n`. -/
instance instQuiverExampleVertex (n : ℕ) : Quiver.{0} (ExampleVertex n) := ⟨ExampleArrow n⟩

/-- Fintype instance on hom-sets of `ExampleVertex n`. -/
instance instFintypeExampleArrow (n : ℕ) : ∀ u v : ExampleVertex n, Fintype (u ⟶ v)
  | .top _, .top _ => inferInstanceAs (Fintype (PLift _))
  | .top _, .bot => inferInstanceAs (Fintype (PLift _))
  | .bot, .bot => inferInstanceAs (Fintype PUnit)
  | .bot, .top _ => inferInstanceAs (Fintype PEmpty)

/-- Horizontal arrow `top ⟨k + 1, hk⟩ ⟶ top ⟨k, _⟩` for `k + 1 < n`. -/
def exampleHoriz {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    (ExampleVertex.top ⟨k + 1, hk⟩ : ExampleVertex n) ⟶
      ExampleVertex.top ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  ⟨rfl⟩

/-- Vertical arrow `top ⟨0, hn⟩ ⟶ bot` for `1 ≤ n`. -/
def exampleVert {n : ℕ} (hn : 1 ≤ n) :
    (ExampleVertex.top ⟨0, hn⟩ : ExampleVertex n) ⟶ ExampleVertex.bot :=
  ⟨rfl⟩

/-- Loop arrow `bot ⟶ bot`. -/
def exampleLoop {n : ℕ} :
    (ExampleVertex.bot : ExampleVertex n) ⟶ ExampleVertex.bot :=
  PUnit.unit

/-- Every vertex has a canonical outgoing arrow target. -/
def exampleOutgoingTarget {n : ℕ} : ExampleVertex n → ExampleVertex n
  | .top ⟨0, _⟩ => .bot
  | .top ⟨k + 1, hk⟩ => .top ⟨k, Nat.lt_of_succ_lt hk⟩
  | .bot => .bot

/-- Every vertex `v` admits an outgoing arrow `v ⟶ exampleOutgoingTarget v`. -/
def exampleOutgoingArrow {n : ℕ} : (v : ExampleVertex n) → (v ⟶ exampleOutgoingTarget v)
  | .top ⟨0, hk⟩ => exampleVert hk
  | .top ⟨k + 1, hk⟩ => exampleHoriz k hk
  | .bot => exampleLoop

/-- The finite-dimensional radical-square-zero algebra `Λ = KQ / rad² KQ`. -/
abbrev ExampleAlg (K : Type u) [Field K] (n : ℕ) : Type u :=
  TauCeti.pathAlgebra K (ExampleVertex n) ⧸ TauCeti.arrowIdeal K (ExampleVertex n) ^ 2

/-- Image of the vertex idempotent `e_v` in `ExampleAlg K n`. -/
def exampleIdem (K : Type u) [Field K] (n : ℕ) (v : ExampleVertex n) : ExampleAlg K n :=
  Ideal.Quotient.mk _ (TauCeti.PathAlgebra.vertexIdempotent K v)

/-- Image of an arrow `a : u ⟶ v` in `ExampleAlg K n`. -/
def exampleArrowElem (K : Type u) [Field K] (n : ℕ) {u v : ExampleVertex n} (a : u ⟶ v) :
    ExampleAlg K n :=
  Ideal.Quotient.mk _ (TauCeti.PathAlgebra.ofArrow a)

/-- Basis of `ExampleAlg K n` indexed by vertices and arrows. -/
def exampleBasis (K : Type u) [Field K] (n : ℕ) :
    Module.Basis (ExampleVertex n ⊕ Σ u v : ExampleVertex n, u ⟶ v) K (ExampleAlg K n) :=
  (TauCeti.arrowIdealQuotientBasis K (ExampleVertex n) 2).reindex TauCeti.shortPathTwoEquiv.symm

@[simp]
lemma exampleBasis_inl (K : Type u) [Field K] (n : ℕ) (v : ExampleVertex n) :
    exampleBasis K n (Sum.inl v) = exampleIdem K n v := by
  simp [exampleBasis, exampleIdem, TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath]

@[simp]
lemma exampleBasis_inr (K : Type u) [Field K] (n : ℕ) (e : Σ u v : ExampleVertex n, u ⟶ v) :
    exampleBasis K n (Sum.inr e) = exampleArrowElem K n e.2.2 := by
  simp [exampleBasis, exampleArrowElem, TauCeti.PathAlgebra.ofArrow_eq_ofPath]

end QuiverDef

/-! ### 2. Multiplication Rules and Jacobson Radical -/

section AlgebraStructure

variable (K : Type u) [Field K] (n : ℕ)

lemma exampleIdem_mul_self (v : ExampleVertex n) :
    exampleIdem K n v * exampleIdem K n v = exampleIdem K n v := by
  simp only [exampleIdem, ← map_mul, TauCeti.PathAlgebra.vertexIdempotent_mul_self]

lemma exampleIdem_mul_of_ne {u v : ExampleVertex n} (h : u ≠ v) :
    exampleIdem K n u * exampleIdem K n v = 0 := by
  simp only [exampleIdem, ← map_mul,
    TauCeti.PathAlgebra.vertexIdempotent_mul_vertexIdempotent_of_ne h, map_zero]

lemma sum_exampleIdem :
    ∑ v : ExampleVertex n, exampleIdem K n v = 1 := by
  simp only [exampleIdem, ← map_sum, ← TauCeti.PathAlgebra.one_def, map_one]

lemma exampleIdem_mul_exampleArrowElem_self {u v : ExampleVertex n} (a : u ⟶ v) :
    exampleIdem K n v * exampleArrowElem K n a = exampleArrowElem K n a := by
  simp only [exampleIdem, exampleArrowElem, ← map_mul, TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.vertexIdempotent_mul_ofPath]

lemma exampleIdem_mul_exampleArrowElem_of_ne {w u v : ExampleVertex n} (a : u ⟶ v)
    (h : w ≠ v) :
    exampleIdem K n w * exampleArrowElem K n a = 0 := by
  simp only [exampleIdem, exampleArrowElem, ← map_mul, TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.vertexIdempotent_mul_ofPath_of_ne ⟨u, v, a.toPath⟩ h, map_zero]

lemma exampleArrowElem_mul_exampleIdem_self {u v : ExampleVertex n} (a : u ⟶ v) :
    exampleArrowElem K n a * exampleIdem K n u = exampleArrowElem K n a := by
  simp only [exampleIdem, exampleArrowElem, ← map_mul, TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.ofPath_mul_vertexIdempotent]

lemma exampleArrowElem_mul_exampleIdem_of_ne {u v w : ExampleVertex n} (a : u ⟶ v)
    (h : w ≠ u) :
    exampleArrowElem K n a * exampleIdem K n w = 0 := by
  simp only [exampleIdem, exampleArrowElem, ← map_mul, TauCeti.PathAlgebra.ofArrow_eq_ofPath,
    TauCeti.PathAlgebra.ofPath_mul_vertexIdempotent_of_ne ⟨u, v, a.toPath⟩ h, map_zero]

private lemma ideal_pow_two {R : Type*} [Ring R] (J : Ideal R) : J ^ 2 = J * J := by
  rw [Submodule.pow_succ, Submodule.pow_one]

lemma exampleArrowElem_mul_exampleArrowElem {u₁ v₁ u₂ v₂ : ExampleVertex n}
    (a : u₁ ⟶ v₁) (b : u₂ ⟶ v₂) :
    exampleArrowElem K n a * exampleArrowElem K n b = 0 := by
  simp only [exampleArrowElem, ← map_mul]
  rw [Ideal.Quotient.eq_zero_iff_mem, ideal_pow_two]
  exact Ideal.mul_mem_mul (TauCeti.ofArrow_mem_arrowIdeal a) (TauCeti.ofArrow_mem_arrowIdeal b)

lemma jacobson_exampleAlg_eq_map :
    Ring.jacobson (ExampleAlg K n) =
      (TauCeti.arrowIdeal K (ExampleVertex n)).map
        (Ideal.Quotient.mk (TauCeti.arrowIdeal K (ExampleVertex n) ^ 2)) :=
  (TauCeti.isAdmissibleIdeal_arrowIdeal_pow K (ExampleVertex n)
    (by norm_num)).jacobson_eq_map_arrowIdeal

lemma jacobson_exampleAlg_sq_eq_bot :
    Ring.jacobson (ExampleAlg K n) ^ 2 = ⊥ := by
  rw [ideal_pow_two (Ring.jacobson (ExampleAlg K n)), eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [jacobson_exampleAlg_eq_map,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx hy
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  rw [Submodule.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    ideal_pow_two (TauCeti.arrowIdeal K (ExampleVertex n))]
  exact Ideal.mul_mem_mul hf hg

lemma exampleArrowElem_mem_jacobson {u v : ExampleVertex n} (a : u ⟶ v) :
    exampleArrowElem K n a ∈ Ring.jacobson (ExampleAlg K n) := by
  rw [jacobson_exampleAlg_eq_map]
  exact Ideal.mem_map_of_mem _ (TauCeti.ofArrow_mem_arrowIdeal a)

lemma exampleIdem_notMem_jacobson (v : ExampleVertex n) :
    exampleIdem K n v ∉ Ring.jacobson (ExampleAlg K n) := by
  rw [jacobson_exampleAlg_eq_map, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  rintro ⟨f, hf, hfeq⟩
  have hsub : f - TauCeti.PathAlgebra.vertexIdempotent K v ∈
      TauCeti.arrowIdeal K (ExampleVertex n) ^ 2 :=
    Ideal.Quotient.eq.mp hfeq
  have hle : TauCeti.arrowIdeal K (ExampleVertex n) ^ 2 ≤
      TauCeti.arrowIdeal K (ExampleVertex n) :=
    Ideal.pow_le_self (by norm_num)
  have hmem : TauCeti.PathAlgebra.vertexIdempotent K v ∈
      TauCeti.arrowIdeal K (ExampleVertex n) := by
    have := Submodule.sub_mem _ hf (hle hsub)
    simpa using this
  exact TauCeti.vertexIdempotent_notMem_arrowIdeal v hmem

lemma decompose_exampleAlg (x : ExampleAlg K n) :
    x = (∑ v : ExampleVertex n, (exampleBasis K n).repr x (Sum.inl v) • exampleIdem K n v) +
      ∑ e : Σ u v : ExampleVertex n, u ⟶ v,
        (exampleBasis K n).repr x (Sum.inr e) • exampleArrowElem K n e.2.2 := by
  conv_lhs => rw [← (exampleBasis K n).sum_repr x]
  rw [Fintype.sum_sum_type]
  simp only [exampleBasis_inl, exampleBasis_inr]

lemma mem_jacobson_exampleAlg_iff (x : ExampleAlg K n) :
    x ∈ Ring.jacobson (ExampleAlg K n) ↔
      ∀ v : ExampleVertex n, (exampleBasis K n).repr x (Sum.inl v) = 0 := by
  constructor
  · intro hx v
    by_contra hv_not_eq
    have hv : (exampleBasis K n).repr x (Sum.inl v) ≠ 0 := hv_not_eq
    have hrad : ∑ e : Σ u v : ExampleVertex n, u ⟶ v,
        (exampleBasis K n).repr x (Sum.inr e) • exampleArrowElem K n e.2.2 ∈
        Ring.jacobson (ExampleAlg K n) :=
      Submodule.sum_mem _ fun e _ ↦
        (Ring.jacobson (ExampleAlg K n)).smul_of_tower_mem _
          (exampleArrowElem_mem_jacobson K n e.2.2)
    have hsum_mem : (∑ w : ExampleVertex n,
        (exampleBasis K n).repr x (Sum.inl w) • exampleIdem K n w) ∈
        Ring.jacobson (ExampleAlg K n) := by
      have heq : (∑ w : ExampleVertex n,
          (exampleBasis K n).repr x (Sum.inl w) • exampleIdem K n w) =
          x - ∑ e : Σ u v : ExampleVertex n, u ⟶ v,
            (exampleBasis K n).repr x (Sum.inr e) • exampleArrowElem K n e.2.2 :=
        (sub_eq_iff_eq_add.mpr (decompose_exampleAlg K n x)).symm
      rw [heq]
      exact (Ring.jacobson (ExampleAlg K n)).sub_mem hx hrad
    have hmul := (Ring.jacobson (ExampleAlg K n)).mul_mem_left (exampleIdem K n v) hsum_mem
    rw [Finset.mul_sum, Finset.sum_eq_single v] at hmul
    · rw [Algebra.mul_smul_comm, exampleIdem_mul_self] at hmul
      have hunit := (Ring.jacobson (ExampleAlg K n)).smul_of_tower_mem
        ((exampleBasis K n).repr x (Sum.inl v))⁻¹ hmul
      rw [smul_smul, inv_mul_cancel₀ hv, one_smul] at hunit
      exact exampleIdem_notMem_jacobson K n v hunit
    · intro w _ hw
      rw [Algebra.mul_smul_comm, exampleIdem_mul_of_ne K n hw.symm, smul_zero]
    · intro hv_not
      exact absurd (Finset.mem_univ v) hv_not
  · intro hzero
    rw [decompose_exampleAlg K n x]
    simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add]
    exact Submodule.sum_mem _ fun e _ ↦
      (Ring.jacobson (ExampleAlg K n)).smul_of_tower_mem _
        (exampleArrowElem_mem_jacobson K n e.2.2)

lemma exampleArrowElem_ne_zero {u v : ExampleVertex n} (a : u ⟶ v) :
    exampleArrowElem K n a ≠ 0 := by
  rw [← exampleBasis_inr K n ⟨u, v, a⟩]
  exact (exampleBasis K n).ne_zero _

lemma exampleIdem_ne_zero (v : ExampleVertex n) :
    exampleIdem K n v ≠ 0 := by
  rw [← exampleBasis_inl K n v]
  exact (exampleBasis K n).ne_zero _

/-- `ExampleAlg K n` is a semiprimary ring. -/
lemma isSemiprimaryRing_exampleAlg : IsSemiprimaryRing (ExampleAlg K n) :=
  have hart : IsArtinian K (ExampleAlg K n) := isArtinian_of_fg_of_artinian'
  have hArt := isArtinian_of_tower K (S := ExampleAlg K n) hart
  have _ : IsArtinianRing (ExampleAlg K n) := ⟨hArt.apply⟩
  inferInstance

end AlgebraStructure

/-! ### 3. Left Finitistic Dimensions `findim Λᵒᵖ = Findim Λᵒᵖ = 0` -/

section LeftFinitistic

variable (K : Type u) [Field K] (n : ℕ)

private lemma exists_jacobson_mul_ne_zero_of_notMem {x : ExampleAlg K n}
    (hx : x ∉ Ring.jacobson (ExampleAlg K n)) :
    ∃ j ∈ Ring.jacobson (ExampleAlg K n), j * x ≠ 0 := by
  rw [mem_jacobson_exampleAlg_iff] at hx
  push Not at hx
  obtain ⟨v, hv⟩ := hx
  let a := exampleOutgoingArrow v
  refine ⟨exampleArrowElem K n a, exampleArrowElem_mem_jacobson K n a, ?_⟩
  have hmul : exampleArrowElem K n a * x =
      (exampleBasis K n).repr x (Sum.inl v) • exampleArrowElem K n a := by
    conv_lhs => rw [decompose_exampleAlg K n x]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsum1 : ∑ w : ExampleVertex n,
        exampleArrowElem K n a * ((exampleBasis K n).repr x (Sum.inl w) • exampleIdem K n w) =
        (exampleBasis K n).repr x (Sum.inl v) • exampleArrowElem K n a := by
      rw [Finset.sum_eq_single v]
      · rw [Algebra.mul_smul_comm, exampleArrowElem_mul_exampleIdem_self]
      · intro w _ hw
        rw [Algebra.mul_smul_comm, exampleArrowElem_mul_exampleIdem_of_ne K n a hw, smul_zero]
      · intro hv_not
        exact absurd (Finset.mem_univ v) hv_not
    have hsum2 : ∑ e : Σ u w : ExampleVertex n, u ⟶ w,
        exampleArrowElem K n a *
          ((exampleBasis K n).repr x (Sum.inr e) • exampleArrowElem K n e.2.2) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Algebra.mul_smul_comm, exampleArrowElem_mul_exampleArrowElem, smul_zero]
    rw [hsum1, hsum2, add_zero]
  rw [hmul]
  exact smul_ne_zero hv (exampleArrowElem_ne_zero K n a)

private lemma mem_jacobson_smul_top_of_annihilated_projective
    {P : Type u} [AddCommGroup P] [Module (ExampleAlg K n) P]
    [Module.Projective (ExampleAlg K n) P] {y : P}
    (hy : ∀ j ∈ Ring.jacobson (ExampleAlg K n), j • y = 0) :
    y ∈ Ring.jacobson (ExampleAlg K n) • (⊤ : Submodule (ExampleAlg K n) P) := by
  let J := Ring.jacobson (ExampleAlg K n)
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective (ExampleAlg K n) P›
  let r : (P →₀ ExampleAlg K n) →ₗ[ExampleAlg K n] P :=
    Finsupp.linearCombination (ExampleAlg K n) id
  have hsy : ∀ p : P, s y p ∈ J := fun p ↦ by
    by_contra hnot
    obtain ⟨j, hjJ, hjne⟩ := exists_jacobson_mul_ne_zero_of_notMem K n hnot
    have h0 : (j • s y) p = 0 := by
      have : j • s y = s (j • y) := (s.map_smul j y).symm
      rw [this, hy j hjJ, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [Finsupp.smul_apply, smul_eq_mul] at h0
    exact hjne h0
  have hmem_F : s y ∈ J • (⊤ : Submodule (ExampleAlg K n) (P →₀ ExampleAlg K n)) := by
    rw [← Finsupp.sum_single (s y), Finsupp.sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [← Finsupp.smul_single_one]
    exact Submodule.smul_mem_smul (hsy p) Submodule.mem_top
  have hmap : r (s y) ∈
      Submodule.map r (J • (⊤ : Submodule (ExampleAlg K n) (P →₀ ExampleAlg K n))) :=
    Submodule.mem_map_of_mem hmem_F
  rw [hs y, Submodule.map_smul''] at hmap
  exact Submodule.smul_le.mpr
    (fun a ha q _ ↦ Submodule.smul_mem_smul ha Submodule.mem_top) hmap

private lemma split_of_injective_projective_left
    {P₁ P₀ : Type u} [AddCommGroup P₁] [Module (ExampleAlg K n) P₁]
    [Module.Projective (ExampleAlg K n) P₁]
    [AddCommGroup P₀] [Module (ExampleAlg K n) P₀]
    [Module.Projective (ExampleAlg K n) P₀]
    (f : P₁ →ₗ[ExampleAlg K n] P₀) (hf : Function.Injective f) :
    ∃ r : P₀ →ₗ[ExampleAlg K n] P₁, r.comp f = LinearMap.id := by
  let J := Ring.jacobson (ExampleAlg K n)
  let N₁ : Submodule (ExampleAlg K n) P₁ := J • (⊤ : Submodule (ExampleAlg K n) P₁)
  let N₀ : Submodule (ExampleAlg K n) P₀ := J • (⊤ : Submodule (ExampleAlg K n) P₀)
  have hmap_le : Submodule.map f N₁ ≤ N₀ := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_le.mpr
      (fun r hr q _ ↦ Submodule.smul_mem_smul hr Submodule.mem_top)
  let fbar : (P₁ ⧸ N₁) →ₗ[ExampleAlg K n] (P₀ ⧸ N₀) :=
    Submodule.mapQ N₁ N₀ f (Submodule.map_le_iff_le_comap.mp hmap_le)
  have hfbar_inj : Function.Injective fbar := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective N₁ q
    rw [LinearMap.mem_ker] at hq
    have hq' : f y ∈ N₀ := (Submodule.Quotient.mk_eq_zero N₀).mp hq
    change Submodule.mkQ N₁ y = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine mem_jacobson_smul_top_of_annihilated_projective K n fun j hj ↦ ?_
    apply hf
    rw [map_smul, map_zero]
    refine Submodule.smul_induction_on hq' (fun r hr p _ ↦ ?_)
      (fun a b ha hb ↦ by rw [smul_add, ha, hb, add_zero])
    rw [← mul_smul]
    have hjr : j * r ∈ J ^ 2 := by
      dsimp only [J]
      rw [ideal_pow_two J]
      exact Ideal.mul_mem_mul hj hr
    rw [jacobson_exampleAlg_sq_eq_bot, Submodule.mem_bot] at hjr
    rw [hjr, zero_smul]
  have _ : IsSemiprimaryRing (ExampleAlg K n) :=
    isSemiprimaryRing_exampleAlg K n
  have _ : IsSemisimpleModule (ExampleAlg K n) (P₀ ⧸ N₀) :=
    TauCeti.isSemisimpleModule_quotient_jacobson_smul_top (ExampleAlg K n) P₀
  let rngTop : Submodule (ExampleAlg K n) (P₀ ⧸ N₀) := LinearMap.range fbar
  obtain ⟨Kcomp, hKcomp⟩ := ComplementedLattice.exists_isCompl rngTop
  let projTop : (P₀ ⧸ N₀) →ₗ[ExampleAlg K n] (P₁ ⧸ N₁) :=
    (LinearEquiv.ofInjective fbar hfbar_inj).symm.toLinearMap.comp
      (Submodule.projectionOnto rngTop Kcomp hKcomp)
  have hprojTop_comp : projTop.comp fbar = LinearMap.id := by
    refine LinearMap.ext fun q ↦ ?_
    simp only [projTop, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hmem : fbar q ∈ rngTop := LinearMap.mem_range_self fbar q
    have heq : Submodule.projectionOnto rngTop Kcomp hKcomp (fbar q) = ⟨fbar q, hmem⟩ :=
      Submodule.projectionOnto_apply_left hKcomp ⟨fbar q, hmem⟩
    rw [heq]
    exact (LinearEquiv.ofInjective fbar hfbar_inj).symm_apply_apply q
  obtain ⟨r₀, hr₀⟩ := Module.projective_lifting_property (Submodule.mkQ N₁)
    (projTop.comp (Submodule.mkQ N₀)) (Submodule.mkQ_surjective N₁)
  let u : P₁ →ₗ[ExampleAlg K n] P₁ := LinearMap.id - r₀.comp f
  have hu_mem : ∀ y : P₁, u y ∈ N₁ := fun y ↦ by
    have hq_eq : Submodule.mkQ N₁ (u y) = 0 := by
      have h1 : Submodule.mkQ N₁ (r₀ (f y)) = projTop (Submodule.mkQ N₀ (f y)) :=
        LinearMap.congr_fun hr₀ (f y)
      have h2 : Submodule.mkQ N₀ (f y) = fbar (Submodule.mkQ N₁ y) := rfl
      have h3 : projTop (fbar (Submodule.mkQ N₁ y)) = Submodule.mkQ N₁ y :=
        LinearMap.congr_fun hprojTop_comp (Submodule.mkQ N₁ y)
      simp only [u, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub,
        h1, h2, h3, sub_self]
    exact (Submodule.Quotient.mk_eq_zero N₁).mp hq_eq
  have hu_sq : ∀ y : P₁, u (u y) = 0 := fun y ↦ by
    refine Submodule.smul_induction_on (hu_mem y)
      (fun j hj p _ ↦ ?_) (fun a b ha hb ↦ by rw [map_add, ha, hb, add_zero])
    rw [map_smul]
    refine Submodule.smul_induction_on (hu_mem p)
      (fun r hr q _ ↦ ?_) (fun a b ha hb ↦ by rw [smul_add, ha, hb, add_zero])
    rw [← mul_smul]
    have hjr : j * r ∈ J ^ 2 := by
      dsimp only [J]
      rw [ideal_pow_two J]
      exact Ideal.mul_mem_mul hj hr
    rw [jacobson_exampleAlg_sq_eq_bot, Submodule.mem_bot] at hjr
    rw [hjr, zero_smul]
  refine ⟨(LinearMap.id + u).comp r₀, ?_⟩
  ext y
  have hrf : r₀ (f y) = y - u y := by
    simp [u]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, hrf, map_sub,
    hu_sq y]
  abel

private lemma syzygy_succ_nonempty_linearEquiv (S : Type u) [Ring S] [IsSemiprimaryRing S]
    (d : ℕ) (M : Type u) [AddCommGroup M] [Module S M] :
    Nonempty (syzygy S (d + 1) M ≃ₗ[S] syzygy S d (syzygy1 S M)) := by
  obtain ⟨e⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv S d (syzygySuccEquiv S 0 M)
  obtain ⟨e0⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv S d
    (syzygyEquivOfEq S (Nat.zero_add 1).symm M)
  obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S (syzygyZeroEquiv S M)
  obtain ⟨e1'⟩ := syzygy_nonempty_linearEquiv_of_linearEquiv S d e1
  obtain ⟨eadd⟩ := syzygy_add_nonempty_linearEquiv S d 1 M
  exact ⟨eadd.trans (e0.trans (e.trans e1'))⟩

/-- Over a semiprimary ring `S`, if `pd M ≤ d` then `Ω^{d + 1} M` is subsingleton. -/
lemma syzygy_subsingleton_of_hasProjectiveDimensionLE {S : Type u} [Ring S]
    [IsSemiprimaryRing S] :
    ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module S M],
      HasProjectiveDimensionLE (ModuleCat.of S M) d →
      Subsingleton (syzygy S (d + 1) M)
  | 0, M, _, _, h => by
    have _ : Module.Projective S (projCoverMod S M) :=
      (isProjectiveCover_projCoverMap S M).projective
    have hM_proj : Module.Projective S M :=
      (IsProjective.iff_projective M).mpr
        ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of S M)).mpr h)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (projCoverMap S M) LinearMap.id
      (isProjectiveCover_projCoverMap S M).surjective
    have hs_surj : Function.Surjective s :=
      ((TauCeti.isProjectiveCover_iff_forall_surjective
        (isProjectiveCover_projCoverMap S M).surjective).mp
        (isProjectiveCover_projCoverMap S M)) s
        (by rw [hs]; exact Function.surjective_id)
    have hker : LinearMap.ker (projCoverMap S M) = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      rw [Submodule.mem_bot]
      obtain ⟨m, rfl⟩ := hs_surj z
      have hm : m = 0 := by
        have h0 : projCoverMap S M (s m) = 0 := hz
        have hsm : projCoverMap S M (s m) = m := LinearMap.congr_fun hs m
        rwa [hsm] at h0
      rw [hm, map_zero]
    have hsub1 : Subsingleton (syzygy1 S M) := by
      refine ⟨fun x y ↦ Subtype.ext ?_⟩
      have hx0 : x.1 ∈ (⊥ : Submodule S (projCoverMod S M)) := hker ▸ x.2
      have hy0 : y.1 ∈ (⊥ : Submodule S (projCoverMod S M)) := hker ▸ y.2
      exact hx0.trans hy0.symm
    obtain ⟨e1⟩ := syzygy1_nonempty_linearEquiv_of_linearEquiv S (syzygyZeroEquiv S M)
    exact ((syzygySuccEquiv S 0 M).trans e1).injective.subsingleton
  | d + 1, M, _, _, h => by
    have _ : Module.Projective S (projCoverMod S M) :=
      (isProjectiveCover_projCoverMap S M).projective
    have hker : HasProjectiveDimensionLE (ModuleCat.of S (syzygy1 S M)) d :=
      ((projCoverMap S M).hasProjectiveDimensionLE_succ_iff_ker
        (isProjectiveCover_projCoverMap S M).surjective d).mp h
    have hsub := syzygy_subsingleton_of_hasProjectiveDimensionLE d (syzygy1 S M) hker
    obtain ⟨heq⟩ := syzygy_succ_nonempty_linearEquiv S (d + 1) M
    exact ((syzygyEquivOfEq S (by omega : d + 2 = (d + 1) + 1) M).trans heq).injective.subsingleton

/-- Over a semiprimary ring `S`, if `pd M ≤ d` then `Ω^d M` is projective. -/
lemma syzygy_projective_of_hasProjectiveDimensionLE {S : Type u} [Ring S]
    [IsSemiprimaryRing S] :
    ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module S M],
      HasProjectiveDimensionLE (ModuleCat.of S M) d →
      Module.Projective S (syzygy S d M)
  | 0, M, _, _, h => by
    have _ : Module.Projective S M :=
      (IsProjective.iff_projective M).mpr
        ((projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of S M)).mpr h)
    exact Module.Projective.of_equiv (syzygyZeroEquiv S M).symm
  | d + 1, M, _, _, h => by
    have _ : Module.Projective S (projCoverMod S M) :=
      (isProjectiveCover_projCoverMap S M).projective
    have hker : HasProjectiveDimensionLE (ModuleCat.of S (syzygy1 S M)) d :=
      ((projCoverMap S M).hasProjectiveDimensionLE_succ_iff_ker
        (isProjectiveCover_projCoverMap S M).surjective d).mp h
    have hproj := syzygy_projective_of_hasProjectiveDimensionLE d (syzygy1 S M) hker
    obtain ⟨heq⟩ := syzygy_succ_nonempty_linearEquiv S d M
    exact Module.Projective.of_equiv heq.symm

/-- Over a semiprimary ring `S`, if `Ω^d M` is projective then `pd M ≤ d`. -/
lemma hasProjectiveDimensionLE_of_projective_syzygy {S : Type u} [Ring S]
    [IsSemiprimaryRing S] :
    ∀ (d : ℕ) (M : Type u) [AddCommGroup M] [Module S M],
      Module.Projective S (syzygy S d M) →
      HasProjectiveDimensionLE (ModuleCat.of S M) d
  | 0, M, _, _, h => by
    have hM : Module.Projective S M := Module.Projective.of_equiv (syzygyZeroEquiv S M)
    exact (projective_iff_hasProjectiveDimensionLT_one (X := ModuleCat.of S M)).mp
      ((IsProjective.iff_projective M).mp hM)
  | d + 1, M, _, _, h => by
    have _ : Module.Projective S (projCoverMod S M) :=
      (isProjectiveCover_projCoverMap S M).projective
    obtain ⟨heq⟩ := syzygy_succ_nonempty_linearEquiv S d M
    have hproj : Module.Projective S (syzygy S d (syzygy1 S M)) := Module.Projective.of_equiv heq
    have hker := hasProjectiveDimensionLE_of_projective_syzygy d (syzygy1 S M) hproj
    exact ((projCoverMap S M).hasProjectiveDimensionLE_succ_iff_ker
      (isProjectiveCover_projCoverMap S M).surjective d).mpr hker

private def exampleOpOpEquiv : ExampleAlg K n ≃+* (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ where
  toFun x := op (op x)
  invFun y := y.unop.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private lemma moduleProjective_comp_opop (X : Type u) [AddCommGroup X]
    [Module (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ X] [hX : Module.Projective (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ X] :
    @Module.Projective (ExampleAlg K n) _ X _
      (Module.compHom X (exampleOpOpEquiv K n).toRingHom) := by
  let R := (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ
  let eOp2 := exampleOpOpEquiv K n
  let _ : Module (ExampleAlg K n) X := Module.compHom X eOp2.toRingHom
  obtain ⟨s, hs⟩ := Module.projective_def.mp hX
  let eFree : (X →₀ ExampleAlg K n) ≃ₗ[ExampleAlg K n] (X →₀ R) :=
    { toFun := Finsupp.mapRange eOp2 (map_zero eOp2)
      invFun := Finsupp.mapRange eOp2.symm (map_zero eOp2.symm)
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp
      map_add' := fun f g ↦ by ext x; exact map_add eOp2 (f x) (g x)
      map_smul' := fun r f ↦ by rw [RingHom.id_apply]; ext x; rfl }
  let _ : Module.Projective (ExampleAlg K n) (X →₀ R) := Module.Projective.of_equiv eFree
  let i : X →ₗ[ExampleAlg K n] (X →₀ R) :=
    { toFun := s, map_add' := s.map_add,
      map_smul' := fun r x ↦ by rw [RingHom.id_apply]; exact s.map_smul (eOp2 r) x }
  let ret : (X →₀ R) →ₗ[ExampleAlg K n] X :=
    { toFun := Finsupp.linearCombination R id, map_add' := map_add _,
      map_smul' := fun r f ↦ by
        rw [RingHom.id_apply]
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ => simp [smul_add, map_add, ih₁, ih₂]
        | single p a =>
          have hsmul : (r • Finsupp.single p a : X →₀ R) = Finsupp.single p (eOp2 r * a) := by
            classical
            ext q
            change (eOp2 r • Finsupp.single p a) q = (Finsupp.single p (eOp2 r * a)) q
            rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply,
              mul_ite, mul_zero]
          rw [hsmul, Finsupp.linearCombination_single, Finsupp.linearCombination_single, id_eq]
          change (eOp2 r * a) • p = eOp2 r • (a • p)
          exact mul_smul (eOp2 r) a p }
  exact Module.Projective.of_split i ret (LinearMap.ext fun x ↦ hs x)

private lemma projective_of_projective_syzygy1_opop
    [IsSemiprimaryRing (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ]
    (Y : Type u) [AddCommGroup Y] [Module (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ Y]
    (hproj1 : Module.Projective (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ
      (syzygy1 (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ Y)) :
    Module.Projective (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ Y := by
  let R := (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ
  let eOp2 := exampleOpOpEquiv K n
  let P := projCoverMod R Y
  let π : P →ₗ[R] Y := projCoverMap R Y
  have hcov := isProjectiveCover_projCoverMap R Y
  have _ : Module.Projective R P := hcov.projective
  let instMod1 : Module (ExampleAlg K n) (syzygy1 R Y) := Module.compHom _ eOp2.toRingHom
  let instMod2 : Module (ExampleAlg K n) P := Module.compHom _ eOp2.toRingHom
  let instProj1 := moduleProjective_comp_opop K n (syzygy1 R Y)
  let instProj2 := moduleProjective_comp_opop K n P
  let ι_lin : syzygy1 R Y →ₗ[ExampleAlg K n] P :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨r, hr⟩ := @split_of_injective_projective_left K _ n
    (syzygy1 R Y) P _ instMod1 instProj1 _ instMod2 instProj2 ι_lin Subtype.val_injective
  let rR : P →ₗ[R] syzygy1 R Y :=
    { toFun := r, map_add' := r.map_add,
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply]
        exact r.map_smul (eOp2.symm a) x }
  let p_proj : P →ₗ[R] P := LinearMap.id - (syzygy1Subtype R Y).comp rR
  have hker_le : LinearMap.ker π ≤ LinearMap.ker p_proj := by
    intro x hx
    rw [LinearMap.mem_ker]
    have hr_fix : rR x = ⟨x, hx⟩ := LinearMap.congr_fun hr (⟨x, hx⟩ : syzygy1 R Y)
    have hval : syzygy1Subtype R Y (rR x) = x := congr_arg Subtype.val hr_fix
    change p_proj x = 0
    simp only [p_proj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      hval, sub_self]
  let s_quot : (P ⧸ LinearMap.ker π) →ₗ[R] P :=
    Submodule.liftQ (LinearMap.ker π) p_proj hker_le
  let s : Y →ₗ[R] P :=
    s_quot.comp (π.quotKerEquivOfSurjective hcov.surjective).symm.toLinearMap
  refine Module.Projective.of_split s π ?_
  ext y
  obtain ⟨x, rfl⟩ := hcov.surjective y
  have hq : (π.quotKerEquivOfSurjective hcov.surjective).symm (π x) =
      Submodule.mkQ (LinearMap.ker π) x :=
    (π.quotKerEquivOfSurjective hcov.surjective).symm_apply_apply
      (Submodule.mkQ (LinearMap.ker π) x)
  have hsq : s_quot ((π.quotKerEquivOfSurjective hcov.surjective).symm (π x)) = p_proj x := by
    rw [hq]
    rfl
  change π (s_quot ((π.quotKerEquivOfSurjective hcov.surjective).symm (π x))) = π x
  rw [hsq]
  change π (x - (rR x).1) = π x
  rw [map_sub, LinearMap.mem_ker.mp (rR x).2, sub_zero]

private lemma projDim_opop_self_eq_zero :
    projectiveDimension (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ) = 0 := by
  let R := (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ
  have hproj : CategoryTheory.Projective (ModuleCat.of R R) :=
    (IsProjective.iff_projective _).mp inferInstance
  exact (projectiveDimension_eq_zero_iff _).mpr ⟨hproj, fun hzero ↦ by
    have hsub : Subsingleton R := ModuleCat.isZero_iff_subsingleton.mp hzero
    exact exampleIdem_ne_zero K n .bot
      (congr_arg (fun z : R ↦ z.unop.unop)
        (hsub.elim (op (op (exampleIdem K n .bot))) 0))⟩

/-- For the `(n + 1)`-vertex radical-square-zero algebra `ExampleAlg K n`, `Findim Λᵒᵖ = 0`. -/
theorem exampleAlg_FindimLeft_eq_zero :
    FindimLeft.{u, u} (ExampleAlg K n) = 0 := by
  let R := (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ
  have _ : IsSemiprimaryRing (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ :=
    (TauCeti.isSemiprimaryRing_mulOpposite_iff (ExampleAlg K n)ᵐᵒᵖ).mpr
      ((TauCeti.isSemiprimaryRing_mulOpposite_iff (ExampleAlg K n)).mpr
        (isSemiprimaryRing_exampleAlg K n))
  refine le_antisymm ?_ ?_
  · refine iSup_le fun M ↦ iSup_le fun hfin ↦ ?_
    let _ : AddCommGroup (M : Type u) := M.isAddCommGroup
    let _ : Module R (M : Type u) := M.isModule
    obtain ⟨d, hd⟩ : ∃ d : ℕ, projectiveDimension M ≤ (d : ℕ) := by
      induction hpd : projectiveDimension M using WithBot.recBotCoe with
      | bot => exact ⟨0, bot_le⟩
      | coe k =>
        induction k with
        | top => exact absurd hpd hfin
        | coe k => exact ⟨k, le_rfl⟩
    suffices hInd : ∀ (k : ℕ), HasProjectiveDimensionLE M k → HasProjectiveDimensionLE M 0 from
      (projectiveDimension_le_iff M 0).mpr (hInd d ((projectiveDimension_le_iff M d).mp hd))
    intro k
    induction k with
    | zero => exact id
    | succ d ih =>
      intro hle_d
      apply ih
      have hsub_succ : Subsingleton (syzygy R (d + 2) (M : Type u)) :=
        syzygy_subsingleton_of_hasProjectiveDimensionLE (d + 1) (M : Type u) hle_d
      have hproj_d1 : Module.Projective R (syzygy R (d + 1) (M : Type u)) := by
        have hcov := isProjectiveCover_projCoverMap R (syzygy R (d + 1) (M : Type u))
        have hker_bot : LinearMap.ker
            (projCoverMap R (syzygy R (d + 1) (M : Type u))) = ⊥ := by
          rw [eq_bot_iff]
          intro z hz
          have h0z : (⟨z, hz⟩ : syzygy1 R (syzygy R (d + 1) (M : Type u))) = 0 :=
            (syzygySuccEquiv R (d + 1) (M : Type u)).symm.injective (hsub_succ.elim _ _)
          exact congr_arg Subtype.val h0z
        have e : projCoverMod R (syzygy R (d + 1) (M : Type u)) ≃ₗ[R]
            syzygy R (d + 1) (M : Type u) :=
          LinearEquiv.ofBijective
            (projCoverMap R (syzygy R (d + 1) (M : Type u)))
            ⟨LinearMap.ker_eq_bot.mp hker_bot, hcov.surjective⟩
        exact Module.Projective.of_equiv e
      have hproj1 : Module.Projective R (syzygy1 R (syzygy R d (M : Type u))) :=
        Module.Projective.of_equiv (syzygySuccEquiv R d (M : Type u))
      have hproj_d : Module.Projective R (syzygy R d (M : Type u)) :=
        projective_of_projective_syzygy1_opop K n (syzygy R d (M : Type u)) hproj1
      exact hasProjectiveDimensionLE_of_projective_syzygy d (M : Type u) hproj_d
  · have hpd := projDim_opop_self_eq_zero K n
    have hne : projectiveDimension (ModuleCat.of R R) ≠ ⊤ := by
      rw [hpd]; exact WithBot.coe_inj.ne.mpr ENat.zero_ne_top
    rw [FindimLeft_def, FindimRight_def]
    exact le_iSup_of_le (ModuleCat.of R R) (le_iSup_of_le hne hpd.symm.le)

/-- For the `(n + 1)`-vertex radical-square-zero algebra `ExampleAlg K n`, `findim Λᵒᵖ = 0`. -/
theorem exampleAlg_findimLeft_eq_zero :
    findimLeft.{u, u} (ExampleAlg K n) = 0 := by
  let R := (ExampleAlg K n)ᵐᵒᵖᵐᵒᵖ
  refine le_antisymm ?_ ?_
  · exact le_trans (findimRight_le_FindimRight.{u, u} (ExampleAlg K n)ᵐᵒᵖ)
      (exampleAlg_FindimLeft_eq_zero K n).le
  · have hpd := projDim_opop_self_eq_zero K n
    have hne : projectiveDimension (ModuleCat.of R R) ≠ ⊤ := by
      rw [hpd]; exact WithBot.coe_inj.ne.mpr ENat.zero_ne_top
    rw [findimLeft_def, findimRight_def]
    exact le_iSup_of_le (ModuleCat.of R R)
      (le_iSup_of_le (inferInstance : Module.Finite R _) (le_iSup_of_le hne hpd.symm.le))

end LeftFinitistic

/-! ### 4. Right Simple Modules, Projective Resolution, and Lower Bounds -/

section RightLowerBounds

variable (K : Type u) [Field K] (n : ℕ)

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) :
    (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha => simp

private lemma exampleBasis_repr_mul_inl (v : ExampleVertex n) (x y : ExampleAlg K n) :
    (exampleBasis K n).repr (x * y) (Sum.inl v) =
      (exampleBasis K n).repr x (Sum.inl v) * (exampleBasis K n).repr y (Sum.inl v) := by
  let x₀ : ExampleAlg K n :=
    ∑ w : ExampleVertex n, (exampleBasis K n).repr x (Sum.inl w) • exampleIdem K n w
  let x₁ : ExampleAlg K n :=
    ∑ e : Σ u z : ExampleVertex n, u ⟶ z,
      (exampleBasis K n).repr x (Sum.inr e) • exampleArrowElem K n e.2.2
  let y₀ : ExampleAlg K n :=
    ∑ w : ExampleVertex n, (exampleBasis K n).repr y (Sum.inl w) • exampleIdem K n w
  let y₁ : ExampleAlg K n :=
    ∑ e : Σ u z : ExampleVertex n, u ⟶ z,
      (exampleBasis K n).repr y (Sum.inr e) • exampleArrowElem K n e.2.2
  have hx : x = x₀ + x₁ := decompose_exampleAlg K n x
  have hy : y = y₀ + y₁ := decompose_exampleAlg K n y
  have hy₁ : y₁ ∈ Ring.jacobson (ExampleAlg K n) :=
    Submodule.sum_mem _ fun e _ ↦
      (Ring.jacobson (ExampleAlg K n)).smul_of_tower_mem _
        (exampleArrowElem_mem_jacobson K n e.2.2)
  have hx₁y₀ : x₁ * y₀ ∈ Ring.jacobson (ExampleAlg K n) := by
    dsimp only [x₁, y₀]
    rw [Finset.sum_mul]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    by_cases hw : w = e.1
    · subst hw
      rw [exampleArrowElem_mul_exampleIdem_self]
      exact (Ring.jacobson (ExampleAlg K n)).smul_of_tower_mem _
        ((Ring.jacobson (ExampleAlg K n)).smul_of_tower_mem _
          (exampleArrowElem_mem_jacobson K n e.2.2))
    · rw [exampleArrowElem_mul_exampleIdem_of_ne K n e.2.2 hw, smul_zero, smul_zero]
      exact (Ring.jacobson (ExampleAlg K n)).zero_mem
  have hjac : x₀ * y₁ + (x₁ * y₀ + x₁ * y₁) ∈ Ring.jacobson (ExampleAlg K n) :=
    (Ring.jacobson (ExampleAlg K n)).add_mem
      ((Ring.jacobson (ExampleAlg K n)).mul_mem_left x₀ hy₁)
      ((Ring.jacobson (ExampleAlg K n)).add_mem hx₁y₀
        ((Ring.jacobson (ExampleAlg K n)).mul_mem_left x₁ hy₁))
  have hxy : x * y = x₀ * y₀ + (x₀ * y₁ + (x₁ * y₀ + x₁ * y₁)) := by
    rw [hx, hy, add_mul, mul_add, mul_add, add_assoc]
  have h00 : x₀ * y₀ = ∑ w : ExampleVertex n,
      ((exampleBasis K n).repr x (Sum.inl w) * (exampleBasis K n).repr y (Sum.inl w)) •
        exampleIdem K n w := by
    dsimp only [x₀, y₀]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single w]
    · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, exampleIdem_mul_self, smul_smul, mul_comm]
    · intro u _ hu
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        exampleIdem_mul_of_ne K n hu.symm, smul_zero, smul_zero]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  rw [hxy, map_add, Finsupp.add_apply, (mem_jacobson_exampleAlg_iff K n _).mp hjac v, add_zero, h00,
    map_sum, finsupp_finset_sum_apply, Finset.sum_eq_single v]
  · rw [map_smul, Finsupp.smul_apply, ← exampleBasis_inl, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro w _ hw
    rw [map_smul, Finsupp.smul_apply, ← exampleBasis_inl, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (Sum.inl_injective.ne hw.symm), smul_zero]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- The 1-dimensional simple right `ExampleAlg K n`-module at vertex `v`. -/
@[ext]
structure ExampleSimpleRight (K : Type u) (n : ℕ) (v : ExampleVertex n) : Type u where
  ofVal ::
  /-- Underlying scalar in `K`. -/
  val : K

omit [Field K] in
@[simp]
lemma ExampleSimpleRight.val_ofVal (v : ExampleVertex n) (c : K) :
    (ExampleSimpleRight.ofVal c : ExampleSimpleRight K n v).val = c :=
  rfl

/-- Additive group instance on `ExampleSimpleRight K n v`. -/
instance instAddCommGroupExampleSimpleRight (v : ExampleVertex n) :
    AddCommGroup (ExampleSimpleRight K n v) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := ExampleSimpleRight.ext (add_assoc _ _ _)
  zero_add _ := ExampleSimpleRight.ext (zero_add _)
  add_zero _ := ExampleSimpleRight.ext (add_zero _)
  nsmul_zero _ := ExampleSimpleRight.ext (zero_nsmul _)
  nsmul_succ k x := ExampleSimpleRight.ext (succ_nsmul x.val k)
  zsmul_zero' _ := ExampleSimpleRight.ext (zero_zsmul _)
  zsmul_succ' k x := ExampleSimpleRight.ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := ExampleSimpleRight.ext (SubNegMonoid.zsmul_neg' k x.val)
  neg_add_cancel _ := ExampleSimpleRight.ext (neg_add_cancel _)
  add_comm _ _ := ExampleSimpleRight.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ExampleSimpleRight.ext (sub_eq_add_neg _ _)

@[simp]
lemma ExampleSimpleRight.val_zero (v : ExampleVertex n) :
    (0 : ExampleSimpleRight K n v).val = 0 :=
  rfl

@[simp]
lemma ExampleSimpleRight.val_add (v : ExampleVertex n) (x y : ExampleSimpleRight K n v) :
    (x + y).val = x.val + y.val :=
  rfl

@[simp]
lemma ExampleSimpleRight.val_neg (v : ExampleVertex n) (x : ExampleSimpleRight K n v) :
    (-x).val = -x.val :=
  rfl

@[simp]
lemma ExampleSimpleRight.val_sub (v : ExampleVertex n) (x y : ExampleSimpleRight K n v) :
    (x - y).val = x.val - y.val :=
  rfl

/-- Right `ExampleAlg K n`-module instance on the vertex simple `ExampleSimpleRight K n v`. -/
instance instModuleExampleSimpleRight (v : ExampleVertex n) :
    Module (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n v) where
  smul a x := ⟨(exampleBasis K n).repr a.unop (Sum.inl v) * x.val⟩
  one_smul x := ExampleSimpleRight.ext (by
    let f : ExampleAlg K n →ₗ[K] (ExampleVertex n ⊕ Σ u z : ExampleVertex n, u ⟶ z) →₀ K :=
      (exampleBasis K n).repr.toLinearMap
    change f 1 (Sum.inl v) * x.val = x.val
    rw [← sum_exampleIdem K n, map_sum, finsupp_finset_sum_apply, Finset.sum_eq_single v]
    · change (exampleBasis K n).repr (exampleIdem K n v) (Sum.inl v) * x.val = x.val
      rw [← exampleBasis_inl, Module.Basis.repr_self, Finsupp.single_eq_same, one_mul]
    · intro w _ hw
      change (exampleBasis K n).repr (exampleIdem K n w) (Sum.inl v) = 0
      rw [← exampleBasis_inl, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Sum.inl_injective.ne hw.symm)]
    · intro hv; exact absurd (Finset.mem_univ v) hv)
  mul_smul a b x := ExampleSimpleRight.ext (by
    change (exampleBasis K n).repr (b.unop * a.unop) (Sum.inl v) * x.val =
      (exampleBasis K n).repr a.unop (Sum.inl v) *
        ((exampleBasis K n).repr b.unop (Sum.inl v) * x.val)
    rw [exampleBasis_repr_mul_inl K n v b.unop a.unop]
    ring)
  smul_zero _ := ExampleSimpleRight.ext (mul_zero _)
  smul_add _ _ _ := ExampleSimpleRight.ext (mul_add _ _ _)
  add_smul a b x := ExampleSimpleRight.ext (by
    change (exampleBasis K n).repr (a.unop + b.unop) (Sum.inl v) * x.val =
      (exampleBasis K n).repr a.unop (Sum.inl v) * x.val +
        (exampleBasis K n).repr b.unop (Sum.inl v) * x.val
    rw [map_add, Finsupp.add_apply, add_mul])
  zero_smul x := ExampleSimpleRight.ext (by
    change (exampleBasis K n).repr (0 : ExampleAlg K n) (Sum.inl v) * x.val = 0
    rw [map_zero, Finsupp.zero_apply, zero_mul])

@[simp]
lemma ExampleSimpleRight.val_smul (v : ExampleVertex n) (a : (ExampleAlg K n)ᵐᵒᵖ)
    (x : ExampleSimpleRight K n v) :
    (a • x).val = (exampleBasis K n).repr a.unop (Sum.inl v) * x.val :=
  rfl

/-- Nontriviality instance on `ExampleSimpleRight K n v`. -/
instance instNontrivialExampleSimpleRight (v : ExampleVertex n) :
    Nontrivial (ExampleSimpleRight K n v) :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congr_arg ExampleSimpleRight.val h)⟩⟩

/-- Simplicity instance for `ExampleSimpleRight K n v` over `(ExampleAlg K n)ᵐᵒᵖ`. -/
instance instIsSimpleModuleExampleSimpleRight (v : ExampleVertex n) :
    IsSimpleModule (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n v) where
  eq_bot_or_eq_top N := by
    by_cases hbot : N = ⊥
    · exact Or.inl hbot
    · right
      rw [eq_top_iff]
      intro c _
      obtain ⟨y, hyN, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hy0' : y.val ≠ 0 := fun h ↦ hy0 (ExampleSimpleRight.ext h)
      have hact : op ((c.val * y.val⁻¹) • exampleIdem K n v) • y = c := by
        apply ExampleSimpleRight.ext
        rw [ExampleSimpleRight.val_smul, unop_op, map_smul, Finsupp.smul_apply,
          ← exampleBasis_inl, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
          mul_one, mul_assoc, inv_mul_cancel₀ hy0', mul_one]
      rw [← hact]
      exact N.smul_mem _ hyN

/-- Indecomposable projective right `ExampleAlg K n`-module `e_v Λ`, modeled as the left
`(ExampleAlg K n)ᵐᵒᵖ`-submodule spanned by `op (e_v)`. -/
def ExampleProjRight (v : ExampleVertex n) :
    Submodule (ExampleAlg K n)ᵐᵒᵖ (ExampleAlg K n)ᵐᵒᵖ :=
  Submodule.span (ExampleAlg K n)ᵐᵒᵖ {op (exampleIdem K n v)}

lemma mem_exampleProjRight_iff (v : ExampleVertex n) (x : (ExampleAlg K n)ᵐᵒᵖ) :
    x ∈ ExampleProjRight K n v ↔ exampleIdem K n v * x.unop = x.unop := by
  rw [ExampleProjRight, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    change exampleIdem K n v * (exampleIdem K n v * r.unop) = exampleIdem K n v * r.unop
    rw [← mul_assoc, exampleIdem_mul_self]
  · intro hx
    refine ⟨x, ?_⟩
    apply unop_injective
    exact hx

private def exampleProjRetract (v : ExampleVertex n) :
    (ExampleAlg K n)ᵐᵒᵖ →ₗ[(ExampleAlg K n)ᵐᵒᵖ] ExampleProjRight K n v where
  toFun x := ⟨op (exampleIdem K n v * x.unop),
    (mem_exampleProjRight_iff K n v _).mpr (by
      change exampleIdem K n v * (exampleIdem K n v * x.unop) = exampleIdem K n v * x.unop
      rw [← mul_assoc, exampleIdem_mul_self])⟩
  map_add' _ _ := Subtype.ext (unop_injective (mul_add _ _ _))
  map_smul' r x := Subtype.ext (unop_injective (by
    change exampleIdem K n v * (x.unop * r.unop) = (exampleIdem K n v * x.unop) * r.unop
    rw [mul_assoc]))

/-- Projectivity instance on `ExampleProjRight K n v`. -/
instance instModuleProjectiveExampleProjRight (v : ExampleVertex n) :
    Module.Projective (ExampleAlg K n)ᵐᵒᵖ (ExampleProjRight K n v) := by
  refine Module.Projective.of_split
    (ExampleProjRight K n v).subtype (exampleProjRetract K n v) ?_
  ext x : 1
  exact Subtype.ext (unop_injective ((mem_exampleProjRight_iff K n v x.1).mp x.2))

/-- Finite-generation instance on `ExampleProjRight K n v`. -/
instance instModuleFiniteExampleProjRight (v : ExampleVertex n) :
    Module.Finite (ExampleAlg K n)ᵐᵒᵖ (ExampleProjRight K n v) :=
  Module.Finite.of_surjective (exampleProjRetract K n v) fun p ↦
    ⟨p.1, Subtype.ext (unop_injective ((mem_exampleProjRight_iff K n v p.1).mp p.2))⟩

/-- Surjection `e_v Λ ↠ S_v` sending `op x` to the `v`-th vertex coordinate of `x`. -/
def exampleProjToSimple (v : ExampleVertex n) :
    ExampleProjRight K n v →ₗ[(ExampleAlg K n)ᵐᵒᵖ] ExampleSimpleRight K n v where
  toFun p := ⟨(exampleBasis K n).repr p.1.unop (Sum.inl v)⟩
  map_add' p q := ExampleSimpleRight.ext (by
    change (exampleBasis K n).repr (p.1.unop + q.1.unop) (Sum.inl v) =
      (exampleBasis K n).repr p.1.unop (Sum.inl v) + (exampleBasis K n).repr q.1.unop (Sum.inl v)
    rw [map_add, Finsupp.add_apply])
  map_smul' r p := ExampleSimpleRight.ext (by
    rw [RingHom.id_apply]
    change (exampleBasis K n).repr (p.1.unop * r.unop) (Sum.inl v) =
      (exampleBasis K n).repr r.unop (Sum.inl v) * (exampleBasis K n).repr p.1.unop (Sum.inl v)
    have hmul : (op (p.1.unop * r.unop) • (⟨1⟩ : ExampleSimpleRight K n v)) =
        op r.unop • (op p.1.unop • (⟨1⟩ : ExampleSimpleRight K n v)) := by
      rw [← mul_smul]; rfl
    have hval := congr_arg ExampleSimpleRight.val hmul
    simpa [mul_one] using hval)

lemma exampleProjToSimple_surjective (v : ExampleVertex n) :
    Function.Surjective (exampleProjToSimple K n v) := by
  intro c
  let p : ExampleProjRight K n v := ⟨op (c.val • exampleIdem K n v),
    (mem_exampleProjRight_iff K n v _).mpr (by
      change exampleIdem K n v * (c.val • exampleIdem K n v) = c.val • exampleIdem K n v
      rw [Algebra.mul_smul_comm, exampleIdem_mul_self])⟩
  refine ⟨p, ExampleSimpleRight.ext ?_⟩
  change (exampleBasis K n).repr (c.val • exampleIdem K n v) (Sum.inl v) = c.val
  rw [map_smul, Finsupp.smul_apply, ← exampleBasis_inl, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Every element of `e_v Λ` decomposes as `c • op (e_v) + ∑_{a : u ⟶ v} c_a • op (bar a)`. -/
lemma decompose_exampleProjRight (v : ExampleVertex n) (p : ExampleProjRight K n v) :
    p.1.unop = (exampleBasis K n).repr p.1.unop (Sum.inl v) • exampleIdem K n v +
      ∑ e : Σ u w : ExampleVertex n, u ⟶ w,
        if e.2.1 = v then
          (exampleBasis K n).repr p.1.unop (Sum.inr e) • exampleArrowElem K n e.2.2
        else 0 := by
  have hp : exampleIdem K n v * p.1.unop = p.1.unop := (mem_exampleProjRight_iff K n v p.1).mp p.2
  conv_lhs => rw [← hp, decompose_exampleAlg K n p.1.unop]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_eq_single v]
    · rw [Algebra.mul_smul_comm, exampleIdem_mul_self]
    · intro w _ hw
      rw [Algebra.mul_smul_comm, exampleIdem_mul_of_ne K n hw.symm, smul_zero]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e.2.1 = v
    · subst he
      simp only [↓reduceIte]
      rw [Algebra.mul_smul_comm, exampleIdem_mul_exampleArrowElem_self]
    · simp only [he, ↓reduceIte]
      rw [Algebra.mul_smul_comm, exampleIdem_mul_exampleArrowElem_of_ne K n e.2.2 (Ne.symm he),
        smul_zero]

/-- For any arrow `a : u ⟶ v`, `K · op (bar a)` is isomorphic to `ExampleSimpleRight K n u`. -/
def arrowElemToSimple (u v : ExampleVertex n) (a : u ⟶ v) :
    ExampleSimpleRight K n u →ₗ[(ExampleAlg K n)ᵐᵒᵖ] ExampleProjRight K n v where
  toFun c := ⟨op (c.val • exampleArrowElem K n a),
    (mem_exampleProjRight_iff K n v _).mpr (by
      change exampleIdem K n v * (c.val • exampleArrowElem K n a) =
        c.val • exampleArrowElem K n a
      rw [Algebra.mul_smul_comm, exampleIdem_mul_exampleArrowElem_self])⟩
  map_add' c₁ c₂ := Subtype.ext (unop_injective (add_smul _ _ _))
  map_smul' r c := Subtype.ext (unop_injective (by
    rw [RingHom.id_apply]
    change ((exampleBasis K n).repr r.unop (Sum.inl u) * c.val) • exampleArrowElem K n a =
      (c.val • exampleArrowElem K n a) * r.unop
    conv_rhs => rw [decompose_exampleAlg K n r.unop]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsum1 : ∑ w : ExampleVertex n,
        (c.val • exampleArrowElem K n a) *
          ((exampleBasis K n).repr r.unop (Sum.inl w) • exampleIdem K n w) =
        ((exampleBasis K n).repr r.unop (Sum.inl u) * c.val) • exampleArrowElem K n a := by
      rw [Finset.sum_eq_single u]
      · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, exampleArrowElem_mul_exampleIdem_self,
          smul_smul, mul_comm]
      · intro w _ hw
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
          exampleArrowElem_mul_exampleIdem_of_ne K n a hw, smul_zero, smul_zero]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hsum2 : ∑ e : Σ w₁ w₂ : ExampleVertex n, w₁ ⟶ w₂,
        (c.val • exampleArrowElem K n a) *
          ((exampleBasis K n).repr r.unop (Sum.inr e) • exampleArrowElem K n e.2.2) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, exampleArrowElem_mul_exampleArrowElem,
        smul_zero, smul_zero]
    rw [hsum1, hsum2, add_zero]))

private lemma arrowElemToSimple_injective {u v : ExampleVertex n} (a : u ⟶ v) :
    Function.Injective (arrowElemToSimple K n u v a) := by
  intro c₁ c₂ h
  have heq : c₁.val • exampleArrowElem K n a = c₂.val • exampleArrowElem K n a :=
    congr_arg (fun p : ExampleProjRight K n v ↦ p.1.unop) h
  by_contra hne
  have hval_ne : c₁.val ≠ c₂.val := fun hv ↦ hne (ExampleSimpleRight.ext hv)
  have hsub : (c₁.val - c₂.val) • exampleArrowElem K n a = 0 := by
    rw [sub_smul, heq, sub_self]
  exact (smul_ne_zero (sub_ne_zero.mpr hval_ne) (exampleArrowElem_ne_zero K n a)) hsub

/-- `e_{top ⟨n - 1, _⟩} Λ ≃ₗ SimpleRightMod (.top ⟨n - 1, _⟩)`, so `S_n` is projective. -/
private def projTopLastEquivSimple (hn : 1 ≤ n) :
    ExampleProjRight K n (.top ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ≃ₗ[(ExampleAlg K n)ᵐᵒᵖ]
      ExampleSimpleRight K n (.top ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) := by
  let vLast : ExampleVertex n := .top ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  refine LinearEquiv.ofBijective (exampleProjToSimple K n vLast)
    ⟨?_, exampleProjToSimple_surjective K n _⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro p hp
  rw [Submodule.mem_bot]
  apply Subtype.ext
  apply unop_injective
  rw [decompose_exampleProjRight K n vLast p]
  have hp0 : (exampleBasis K n).repr p.1.unop (Sum.inl vLast) = 0 :=
    congr_arg ExampleSimpleRight.val hp
  rw [hp0, zero_smul, zero_add]
  refine Finset.sum_eq_zero fun ⟨u, w, a⟩ _ ↦ ?_
  split_ifs with hw
  · subst hw
    cases u with
    | top j =>
      obtain ⟨hj⟩ := a
      change j.val = (n - 1) + 1 at hj
      have hlt : j.val < n := j.isLt
      omega
    | bot => exact PEmpty.elim a
  · rfl

/-- For `k + 1 < n`, `ker (e_{top k} Λ ↠ S_{top k}) ≃ₗ S_{top (k + 1)}`. -/
private def kerProjTopEquiv (k : ℕ) (hk : k + 1 < n) :
    ExampleSimpleRight K n (.top ⟨k + 1, hk⟩) ≃ₗ[(ExampleAlg K n)ᵐᵒᵖ]
      LinearMap.ker (exampleProjToSimple K n (.top ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
  let vK : ExampleVertex n := .top ⟨k, Nat.lt_of_succ_lt hk⟩
  let vNext : ExampleVertex n := .top ⟨k + 1, hk⟩
  let f : ExampleSimpleRight K n vNext →ₗ[(ExampleAlg K n)ᵐᵒᵖ]
      LinearMap.ker (exampleProjToSimple K n vK) :=
    (arrowElemToSimple K n vNext vK (exampleHoriz k hk)).codRestrict _ fun c ↦ by
      rw [LinearMap.mem_ker]
      apply ExampleSimpleRight.ext
      change (exampleBasis K n).repr (c.val • exampleArrowElem K n (exampleHoriz k hk))
        (Sum.inl vK) = 0
      have hne : (Sum.inr ⟨vNext, vK, exampleHoriz k hk⟩ :
          ExampleVertex n ⊕ Σ u w : ExampleVertex n, u ⟶ w) ≠ Sum.inl vK := Sum.inr_ne_inl
      rw [map_smul, Finsupp.smul_apply,
        ← exampleBasis_inr K n ⟨vNext, vK, exampleHoriz k hk⟩,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
  refine LinearEquiv.ofBijective f ⟨fun c₁ c₂ h ↦
    arrowElemToSimple_injective K n (exampleHoriz k hk) (congr_arg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  refine ⟨⟨(exampleBasis K n).repr p.1.unop (Sum.inr ⟨vNext, vK, exampleHoriz k hk⟩)⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply unop_injective
  have hdec := decompose_exampleProjRight K n vK p
  have hp0 : (exampleBasis K n).repr p.1.unop (Sum.inl vK) = 0 :=
    congr_arg ExampleSimpleRight.val hp
  rw [hp0, zero_smul, zero_add] at hdec
  change ((exampleBasis K n).repr p.1.unop
    (Sum.inr ⟨vNext, vK, exampleHoriz k hk⟩)) • exampleArrowElem K n (exampleHoriz k hk) = p.1.unop
  conv_rhs => rw [hdec]
  rw [Finset.sum_eq_single ⟨vNext, vK, exampleHoriz k hk⟩]
  · simp only [↓reduceIte]
  · rintro ⟨u, w, a⟩ _ hne
    split_ifs with hw
    · subst hw
      cases u with
      | top j =>
        obtain ⟨hj⟩ := a
        have hji : j = ⟨k + 1, hk⟩ := Fin.ext hj
        subst hji
        exact absurd rfl hne
      | bot => exact PEmpty.elim a
    · rfl
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Projective dimension of `ExampleSimpleRight K n (.top k)` is `(n - 1) - k.val` for `1 ≤ n`. -/
private lemma projDim_exampleSimpleRight_top (hn : 1 ≤ n) :
    ∀ (r : ℕ) (k : Fin n), (n - 1) - k.val = r →
      projectiveDimension (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ
        (ExampleSimpleRight K n (.top k))) = (r : WithBot ℕ∞)
  | 0, k, hk => by
    change (n - 1) - k.val = 0 at hk
    have hlt : k.val < n := k.isLt
    have hkn : k = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
      apply Fin.ext
      change k.val = n - 1
      omega
    subst hkn
    have hproj : CategoryTheory.Projective
        (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ
          (ExampleSimpleRight K n (.top ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩))) :=
      (IsProjective.iff_projective _).mp
        (Module.Projective.of_equiv (projTopLastEquivSimple K n hn))
    exact (projectiveDimension_eq_zero_iff _).mpr ⟨hproj, fun hzero ↦ by
      have hsub : Subsingleton (ExampleSimpleRight K n
          (.top ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩)) :=
        ModuleCat.isZero_iff_subsingleton.mp hzero
      exact zero_ne_one (congr_arg ExampleSimpleRight.val (hsub.elim ⟨0⟩ ⟨1⟩))⟩
  | r + 1, ⟨kval, hklt⟩, hk => by
    change (n - 1) - kval = r + 1 at hk
    have hk1 : kval + 1 < n := by omega
    have ih := projDim_exampleSimpleRight_top hn r ⟨kval + 1, hk1⟩ (by simp; omega)
    have hker_iso : ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ
        (LinearMap.ker (exampleProjToSimple K n (.top ⟨kval, hklt⟩))) ≅
        ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n (.top ⟨kval + 1, hk1⟩)) :=
      (kerProjTopEquiv K n kval hk1).symm.toModuleIso
    have hpd_ker : projectiveDimension (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ
        (LinearMap.ker (exampleProjToSimple K n (.top ⟨kval, hklt⟩)))) = (r : WithBot ℕ∞) :=
      (projectiveDimension_eq_of_iso hker_iso).trans ih
    have _ : CategoryTheory.Projective
        (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleProjRight K n (.top ⟨kval, hklt⟩))) :=
      (IsProjective.iff_projective _).mp inferInstance
    let T : ShortComplex (ModuleCat.{u} (ExampleAlg K n)ᵐᵒᵖ) :=
      { X₁ := ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ
          (LinearMap.ker (exampleProjToSimple K n (.top ⟨kval, hklt⟩)))
        X₂ := ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleProjRight K n (.top ⟨kval, hklt⟩))
        X₃ := ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n (.top ⟨kval, hklt⟩))
        f := ModuleCat.ofHom (LinearMap.ker (exampleProjToSimple K n (.top ⟨kval, hklt⟩))).subtype
        g := ModuleCat.ofHom (exampleProjToSimple K n (.top ⟨kval, hklt⟩))
        zero := by ext x; exact congr_arg ExampleSimpleRight.val (LinearMap.mem_ker.mp x.2) }
    have hT : T.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff T).mpr fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (ModuleCat.epi_iff_surjective _).mpr (exampleProjToSimple_surjective K n _) }
    have hle : HasProjectiveDimensionLE
        (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n (.top ⟨kval, hklt⟩)))
        (r + 1) := by
      rw [LinearMap.hasProjectiveDimensionLE_succ_iff_ker
        (exampleProjToSimple_surjective K n _) r]
      exact (projectiveDimension_le_iff _ r).mp hpd_ker.le
    refine le_antisymm ((projectiveDimension_le_iff _ (r + 1)).mpr hle) ?_
    by_contra hnot
    push Not at hnot
    have hlt_pd : HasProjectiveDimensionLT
        (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n (.top ⟨kval, hklt⟩)))
        (r + 1) :=
      projectiveDimension_lt_iff.mp hnot
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · have hproj_s : Module.Projective (ExampleAlg K n)ᵐᵒᵖ
          (ExampleSimpleRight K n (.top ⟨kval, hklt⟩)) :=
        (IsProjective.iff_projective (ExampleSimpleRight K n (.top ⟨kval, hklt⟩))).mpr
          (projective_iff_hasProjectiveDimensionLT_one.mpr hlt_pd)
      obtain ⟨s, hs⟩ := Module.projective_lifting_property
        (exampleProjToSimple K n (.top ⟨kval, hklt⟩)) LinearMap.id
        (exampleProjToSimple_surjective K n (.top ⟨kval, hklt⟩))
      let oneS : ExampleSimpleRight K n (.top ⟨kval, hklt⟩) := ⟨1⟩
      have hcoeff : (exampleBasis K n).repr (s oneS).1.unop (Sum.inl (.top ⟨kval, hklt⟩)) = 1 :=
        congr_arg ExampleSimpleRight.val (LinearMap.congr_fun hs oneS)
      have hact0 : (op (exampleArrowElem K n (exampleHoriz kval hk1)) • oneS) = 0 := by
        apply ExampleSimpleRight.ext
        have hne : (Sum.inr ⟨.top ⟨kval + 1, hk1⟩, .top ⟨kval, hklt⟩, exampleHoriz kval hk1⟩ :
            ExampleVertex n ⊕ Σ u w : ExampleVertex n, u ⟶ w) ≠
            Sum.inl (.top ⟨kval, hklt⟩) := Sum.inr_ne_inl
        rw [ExampleSimpleRight.val_smul, unop_op, ExampleSimpleRight.val_zero]
        change (exampleBasis K n).repr (exampleArrowElem K n (exampleHoriz kval hk1))
          (Sum.inl (.top ⟨kval, hklt⟩)) * (1 : K) = 0
        rw [← exampleBasis_inr K n
            ⟨.top ⟨kval + 1, hk1⟩, .top ⟨kval, hklt⟩, exampleHoriz kval hk1⟩,
          Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm, zero_mul]
      have hs_zero : (s oneS).1.unop * exampleArrowElem K n (exampleHoriz kval hk1) = 0 := by
        have hmap := congr_arg (fun p : ExampleProjRight K n (.top ⟨kval, hklt⟩) ↦ p.1.unop)
          (s.map_smul (op (exampleArrowElem K n (exampleHoriz kval hk1))) oneS)
        rw [hact0, map_zero] at hmap
        exact hmap.symm
      have hdec := decompose_exampleProjRight K n (.top ⟨kval, hklt⟩) (s oneS)
      rw [hcoeff, one_smul] at hdec
      have hmul : (s oneS).1.unop * exampleArrowElem K n (exampleHoriz kval hk1) =
          exampleArrowElem K n (exampleHoriz kval hk1) := by
        conv_lhs => rw [hdec]
        rw [add_mul, exampleIdem_mul_exampleArrowElem_self, Finset.sum_mul]
        have hsum0 : ∑ e : Σ u w : ExampleVertex n, u ⟶ w,
            (if e.2.1 = .top ⟨kval, hklt⟩ then
              (exampleBasis K n).repr (s oneS).1.unop (Sum.inr e) • exampleArrowElem K n e.2.2
            else 0) * exampleArrowElem K n (exampleHoriz kval hk1) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          split_ifs with he
          · rw [Algebra.smul_mul_assoc, exampleArrowElem_mul_exampleArrowElem, smul_zero]
          · exact zero_mul _
        rw [hsum0, add_zero]
      exact exampleArrowElem_ne_zero K n (exampleHoriz kval hk1) (hmul.symm.trans hs_zero)
    · have hlt_ker : HasProjectiveDimensionLT
          (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ
            (LinearMap.ker (exampleProjToSimple K n (.top ⟨kval, hklt⟩)))) r := by
        have _ : HasProjectiveDimensionLT T.X₂ 1 :=
          projective_iff_hasProjectiveDimensionLT_one.mp ‹_›
        have hX₂ : HasProjectiveDimensionLT T.X₂ r :=
          hasProjectiveDimensionLT_of_ge T.X₂ 1 r (by omega)
        exact ShortComplex.ShortExact.hasProjectiveDimensionLT_X₁ hT r hX₂ hlt_pd
      have hcontra := projectiveDimension_lt_iff.mpr hlt_ker
      rw [hpd_ker] at hcontra
      exact lt_irrefl _ hcontra

/-- The finite-dimensional test right module `e_{bot} Λ / (K · vert)` achieving `pd = n`
for `1 ≤ n`. -/
@[ext]
structure ExampleTestRightMod (hn : 1 ≤ n) : Type u where
  ofQuot ::
  /-- Underlying quotient class. -/
  val : ExampleProjRight K n .bot ⧸
    LinearMap.range (arrowElemToSimple K n (.top ⟨0, hn⟩) .bot (exampleVert hn))

@[simp]
lemma ExampleTestRightMod.val_ofQuot (hn : 1 ≤ n)
    (q : ExampleProjRight K n .bot ⧸
      LinearMap.range (arrowElemToSimple K n (.top ⟨0, hn⟩) .bot (exampleVert hn))) :
    (ExampleTestRightMod.ofQuot q : ExampleTestRightMod K n hn).val = q :=
  rfl

/-- Additive group instance on `ExampleTestRightMod K n hn`. -/
instance instAddCommGroupExampleTestRightMod (hn : 1 ≤ n) :
    AddCommGroup (ExampleTestRightMod K n hn) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc _ _ _ := ExampleTestRightMod.ext (add_assoc _ _ _)
  zero_add _ := ExampleTestRightMod.ext (zero_add _)
  add_zero _ := ExampleTestRightMod.ext (add_zero _)
  nsmul_zero _ := ExampleTestRightMod.ext (zero_nsmul _)
  nsmul_succ k x := ExampleTestRightMod.ext (succ_nsmul x.val k)
  zsmul_zero' _ := ExampleTestRightMod.ext (zero_zsmul _)
  zsmul_succ' k x := ExampleTestRightMod.ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := ExampleTestRightMod.ext (SubNegMonoid.zsmul_neg' k x.val)
  neg_add_cancel _ := ExampleTestRightMod.ext (neg_add_cancel _)
  add_comm _ _ := ExampleTestRightMod.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ExampleTestRightMod.ext (sub_eq_add_neg _ _)

/-- Right `ExampleAlg K n`-module instance on `ExampleTestRightMod K n hn`. -/
instance instModuleExampleTestRightMod (hn : 1 ≤ n) :
    Module (ExampleAlg K n)ᵐᵒᵖ (ExampleTestRightMod K n hn) where
  smul r x := ⟨r • x.val⟩
  one_smul x := ExampleTestRightMod.ext (one_smul _ x.val)
  mul_smul r s x := ExampleTestRightMod.ext (mul_smul r s x.val)
  smul_zero r := ExampleTestRightMod.ext (smul_zero r)
  smul_add r x y := ExampleTestRightMod.ext (smul_add r x.val y.val)
  add_smul r s x := ExampleTestRightMod.ext (add_smul r s x.val)
  zero_smul x := ExampleTestRightMod.ext (zero_smul _ x.val)

/-- Canonical `(ExampleAlg K n)ᵐᵒᵖ`-linear equivalence with the quotient carrier. -/
def ExampleTestRightMod.quotEquiv (hn : 1 ≤ n) :
    (ExampleProjRight K n .bot ⧸
      LinearMap.range (arrowElemToSimple K n (.top ⟨0, hn⟩) .bot (exampleVert hn))) ≃ₗ[
      (ExampleAlg K n)ᵐᵒᵖ] ExampleTestRightMod K n hn where
  toFun q := ⟨q⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-generation instance on `ExampleTestRightMod K n hn`. -/
instance instModuleFiniteExampleTestRightMod (hn : 1 ≤ n) :
    Module.Finite (ExampleAlg K n)ᵐᵒᵖ (ExampleTestRightMod K n hn) :=
  Module.Finite.equiv (ExampleTestRightMod.quotEquiv K n hn)

private lemma projDim_exampleTestRightMod (hn : 1 ≤ n) :
    projectiveDimension (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleTestRightMod K n hn)) =
      (n : WithBot ℕ∞) := by
  let ι := arrowElemToSimple K n (.top ⟨0, hn⟩) .bot (exampleVert hn)
  let π : ExampleProjRight K n .bot →ₗ[(ExampleAlg K n)ᵐᵒᵖ] ExampleTestRightMod K n hn :=
    (ExampleTestRightMod.quotEquiv K n hn).toLinearMap.comp (Submodule.mkQ (LinearMap.range ι))
  have hπ_surj : Function.Surjective π :=
    (ExampleTestRightMod.quotEquiv K n hn).surjective.comp (Submodule.mkQ_surjective _)
  have hker_eq : LinearMap.ker π = LinearMap.range ι := by
    ext x
    simp [π]
  have hker_iso : ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (LinearMap.ker π) ≅
      ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n (.top ⟨0, hn⟩)) :=
    ((LinearEquiv.ofEq _ _ hker_eq).trans
      (LinearEquiv.ofInjective ι
        (arrowElemToSimple_injective K n (exampleVert hn))).symm).toModuleIso
  have hpd_0 : projectiveDimension
      (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleSimpleRight K n (.top ⟨0, hn⟩))) =
      ((n - 1 : ℕ) : WithBot ℕ∞) :=
    projDim_exampleSimpleRight_top K n hn (n - 1) ⟨0, hn⟩ (by simp)
  have hpd_ker : projectiveDimension (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (LinearMap.ker π)) =
      ((n - 1 : ℕ) : WithBot ℕ∞) :=
    (projectiveDimension_eq_of_iso hker_iso).trans hpd_0
  have _ : CategoryTheory.Projective
      (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleProjRight K n .bot)) :=
    (IsProjective.iff_projective _).mp inferInstance
  let T : ShortComplex (ModuleCat.{u} (ExampleAlg K n)ᵐᵒᵖ) :=
    { X₁ := ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (LinearMap.ker π)
      X₂ := ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleProjRight K n .bot)
      X₃ := ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleTestRightMod K n hn)
      f := ModuleCat.ofHom (LinearMap.ker π).subtype
      g := ModuleCat.ofHom π
      zero := by ext x; exact congr_arg ExampleTestRightMod.val (LinearMap.mem_ker.mp x.2) }
  have hT : T.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff T).mpr fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
      mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hπ_surj }
  have hn_succ : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  have hle : HasProjectiveDimensionLE
      (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleTestRightMod K n hn)) n := by
    have hle' : HasProjectiveDimensionLE T.X₃ ((n - 1) + 1) :=
      (LinearMap.hasProjectiveDimensionLE_succ_iff_ker hπ_surj (n - 1)).mpr
        ((projectiveDimension_le_iff _ (n - 1)).mp hpd_ker.le)
    simpa only [hn_succ] using hle'
  refine le_antisymm ((projectiveDimension_le_iff _ n).mpr hle) ?_
  by_contra hnot
  push Not at hnot
  have hlt_pd : HasProjectiveDimensionLT
      (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (ExampleTestRightMod K n hn)) n :=
    projectiveDimension_lt_iff.mp hnot
  rcases Nat.eq_or_lt_of_le hn with rfl | hn_gt
  · have hproj_test : Module.Projective (ExampleAlg K 1)ᵐᵒᵖ (ExampleTestRightMod K 1 hn) :=
      (IsProjective.iff_projective (ExampleTestRightMod K 1 hn)).mpr
        (projective_iff_hasProjectiveDimensionLT_one.mpr hlt_pd)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
    let p₀ : ExampleProjRight K 1 .bot := ⟨op (exampleIdem K 1 .bot),
      (mem_exampleProjRight_iff K 1 .bot _).mpr (exampleIdem_mul_self K 1 .bot)⟩
    have hker_mem : p₀ - s (π p₀) ∈ LinearMap.range ι := by
      rw [← hker_eq, LinearMap.mem_ker, map_sub]
      change π p₀ - π (s (π p₀)) = 0
      have hs_apply : π (s (π p₀)) = π p₀ := LinearMap.congr_fun hs (π p₀)
      rw [hs_apply, sub_self]
    obtain ⟨c, hc⟩ := hker_mem
    have hact_ι : (ι c).1.unop * exampleArrowElem K 1 (exampleVert hn) = 0 := by
      change (c.val • exampleArrowElem K 1 (exampleVert hn)) *
        exampleArrowElem K 1 (exampleVert hn) = 0
      rw [Algebra.smul_mul_assoc, exampleArrowElem_mul_exampleArrowElem, smul_zero]
    have hact_s : (s (π p₀)).1.unop * exampleArrowElem K 1 (exampleVert hn) = 0 := by
      have hmap := congr_arg (fun q : ExampleProjRight K 1 .bot ↦ q.1.unop)
        (s.map_smul (op (exampleArrowElem K 1 (exampleVert hn))) (π p₀))
      have hsmul0 : op (exampleArrowElem K 1 (exampleVert hn)) • π p₀ = 0 := by
        rw [← map_smul]
        apply (LinearMap.mem_ker).mp
        rw [hker_eq]
        refine ⟨⟨1⟩, Subtype.ext (unop_injective ?_)⟩
        change (1 : K) • exampleArrowElem K 1 (exampleVert hn) =
          exampleIdem K 1 .bot * exampleArrowElem K 1 (exampleVert hn)
        rw [one_smul, exampleIdem_mul_exampleArrowElem_self]
      rw [hsmul0, map_zero] at hmap
      exact hmap.symm
    have hdiff : (p₀ - s (π p₀)).1.unop * exampleArrowElem K 1 (exampleVert hn) =
        (ι c).1.unop * exampleArrowElem K 1 (exampleVert hn) :=
      congr_arg (fun q : ExampleProjRight K 1 .bot ↦
        q.1.unop * exampleArrowElem K 1 (exampleVert hn)) hc.symm
    have hlhs : p₀.1.unop * exampleArrowElem K 1 (exampleVert hn) =
        exampleArrowElem K 1 (exampleVert hn) :=
      exampleIdem_mul_exampleArrowElem_self K 1 (exampleVert hn)
    change (p₀.1.unop - (s (π p₀)).1.unop) * exampleArrowElem K 1 (exampleVert hn) = _ at hdiff
    rw [sub_mul, hlhs, hact_s, sub_zero, hact_ι] at hdiff
    exact exampleArrowElem_ne_zero K 1 (exampleVert hn) hdiff
  · have hlt_ker : HasProjectiveDimensionLT
        (ModuleCat.of (ExampleAlg K n)ᵐᵒᵖ (LinearMap.ker π)) (n - 1) := by
      have _ : HasProjectiveDimensionLT T.X₂ 1 :=
        projective_iff_hasProjectiveDimensionLT_one.mp ‹_›
      have hX₂ : HasProjectiveDimensionLT T.X₂ (n - 1) :=
        hasProjectiveDimensionLT_of_ge T.X₂ 1 (n - 1) (by omega)
      have hlt_pd' : HasProjectiveDimensionLT T.X₃ ((n - 1) + 1) := by
        simpa only [hn_succ] using hlt_pd
      exact ShortComplex.ShortExact.hasProjectiveDimensionLT_X₁ hT (n - 1) hX₂ hlt_pd'
    have hcontra := projectiveDimension_lt_iff.mpr hlt_ker
    rw [hpd_ker] at hcontra
    exact lt_irrefl _ hcontra

/-- For the `(n + 1)`-vertex radical-square-zero algebra `ExampleAlg K n` (`1 ≤ n`),
`n ≤ findim Λ`. -/
lemma exampleAlg_findimRight_ge (hn : 1 ≤ n) :
    (n : WithBot ℕ∞) ≤ findimRight.{u, u} (ExampleAlg K n) := by
  let M : ModuleCat.{u} (ExampleAlg K n)ᵐᵒᵖ := ModuleCat.of _ (ExampleTestRightMod K n hn)
  have hpd : projectiveDimension M = (n : WithBot ℕ∞) := projDim_exampleTestRightMod K n hn
  have hne : projectiveDimension M ≠ ⊤ := by
    rw [hpd]; exact WithBot.coe_inj.ne.mpr (ENat.natCast_ne_top _)
  rw [← hpd, findimRight_def]
  exact le_iSup_of_le M
    (le_iSup_of_le (inferInstance : Module.Finite _ M) (le_iSup_of_le hne le_rfl))

end RightLowerBounds

end Papers.arxiv_2406_00253

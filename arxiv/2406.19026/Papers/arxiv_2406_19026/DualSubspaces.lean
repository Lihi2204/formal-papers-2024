module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.FieldTheory.Minpoly.EulerTrace
public import PaperLib.LinearAlgebra.LinearSet.TraceDuality
public import Papers.arxiv_2406_19026.Defs

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi

/-!
# Trace-Dual Subspaces and Product Splitting

This module formalizes Subsection 2.1 and the product-splitting equations of Subsection 2.2 of
Paolo Santonastaso's paper *"Completely decomposable rank-metric codes"* (`arXiv:2406.19026`),
building directly on `PaperLib.LinearAlgebra.LinearSet.TraceDuality`,
`PaperLib.FieldTheory.Minpoly.EulerTrace`, `PaperLib.FieldTheory.Finite.SubfieldLattice`,
and `Papers.arxiv_2406_19026.Defs`:

1. **Trace-duality and scalar-multiplication APIs**: codimension, involution, lattice laws, and
   left-multiplication equivariance for `traceDual`, `traceDualOne`, `leftMulSubspace`, and
   `geomProgSubspace`.
2. **Polverino's intersection dimension identity (`prop:weightdual`)**: both the general
   `(V, σ)` statement and its canonical dot-product specialization on `Fin k → E`.
3. **Trace dual of geometric progressions (`prop:dualwithdual` and `prop:duallambdasubfield`)**:
   Euler-trace identification of `traceDualOne F (geomProgSubspace F lam t)` when `lam` generates
   `E / F`, and its direct-sum decomposition with `ker (Tr_{E / F(lam)})` when `lam` generates an
   intermediate subfield.
4. **Trace dual of direct products (`prop:dualcomplement`)**:
   `traceDual F (piProdSubmodule Us) = piProdSubmodule (fun i ↦ traceDualOne F (Us i))`.
5. **Product splitting and its dual (`eq:productsplitted` and `eq:productsplittedperp`)**:
   `subspaceMul (span F (range a)) U₂ = ⨆ i, leftMulSubspace (a i) U₂` and its trace-dual
   intersection identity.

## Source correspondence

* `mainnew2.tex`:
  * Subsection 2.1, `prop:weightdual` (L222–226):
    `finrank_inf_orthogonalBilin_traceCompose_add`,
    `finrank_inf_orthogonalBilin_traceCompose_sub_int`,
    `finrank_traceDual_inf_orthogonalBilin_add`,
    `finrank_traceDual_inf_orthogonalBilin_add_of_finite`.
  * Subsection 2.1, `prop:dualwithdual` (L246–248):
    `aeval_derivative_minpoly_ne_zero`, `traceDualOne_geomProgSubspace`,
    `traceDualOne_geomProgSubspace_of_algebra_adjoin_eq_top`.
  * Subsection 2.1, `prop:duallambdasubfield` (L255–300):
    `traceDualOne_geomProgSubspace_subfield`.
  * Subsection 2.1, `prop:dualcomplement` (L304–323):
    `piProdSubmodule`, `piProdSubmodule_def`, `mem_piProdSubmodule_iff`,
    `finrank_piProdSubmodule`, `traceDual_piProdSubmodule`.
  * Subsection 2.2, `eq:productsplitted` & `eq:productsplittedperp` (L332–340):
    `subspaceMul_span_range`, `subspaceMul_eq_iSup_leftMulSubspace`,
    `traceDualOne_subspaceMul_span_range`, `traceDualOne_subspaceMul_eq_iInf_leftMulSubspace`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Polynomial Submodule
open scoped IntermediateField

/-! ### 1. Basic APIs for `leftMulSubspace`, `traceDual`, `traceDualOne`, and `geomProgSubspace` -/

section BasicAPIs

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- In a finite separable field extension `E / F`, the field trace `Algebra.trace F E` is nonzero.
-/
theorem trace_ne_zero_of_isSeparable [FiniteDimensional F E] [Algebra.IsSeparable F E] :
    Algebra.trace F E ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := Algebra.trace_surjective F E 1
  rw [h0, LinearMap.zero_apply] at hx
  exact zero_ne_one hx

/-- In a field extension `E / F` with `E` finite, the field trace `Algebra.trace F E` is nonzero.
-/
theorem trace_ne_zero_of_finite [Finite E] : Algebra.trace F E ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := FiniteField.trace_surjective (K := F) (L := E) 1
  rw [h0, LinearMap.zero_apply] at hx
  exact zero_ne_one hx

/-- Left multiplication by `1` fixes every `F`-subspace of `E`. -/
@[simp]
theorem leftMulSubspace_one (U : Submodule F E) : leftMulSubspace (1 : E) U = U := by
  ext x
  simp [mem_leftMulSubspace_iff]

/-- Left multiplication by `0` collapses every `F`-subspace of `E` to `⊥`. -/
@[simp]
theorem leftMulSubspace_zero (U : Submodule F E) : leftMulSubspace (0 : E) U = ⊥ := by
  ext x
  simp only [mem_leftMulSubspace_iff, zero_mul, Submodule.mem_bot]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, U.zero_mem, h.symm⟩⟩

/-- Left multiplication by `c₁ * c₂` is iterated left multiplication. -/
theorem leftMulSubspace_mul (c₁ c₂ : E) (U : Submodule F E) :
    leftMulSubspace (c₁ * c₂) U = leftMulSubspace c₁ (leftMulSubspace c₂ U) := by
  ext x
  simp only [mem_leftMulSubspace_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨c₂ * u, ⟨u, hu, rfl⟩, (mul_assoc c₁ c₂ u).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, mul_assoc c₁ c₂ u⟩

/-- Left multiplication by `c⁻¹` inverts left multiplication by nonzero `c`. -/
theorem leftMulSubspace_inv_leftMulSubspace {c : E} (hc : c ≠ 0) (U : Submodule F E) :
    leftMulSubspace c⁻¹ (leftMulSubspace c U) = U := by
  rw [← leftMulSubspace_mul, inv_mul_cancel₀ hc, leftMulSubspace_one]

/-- Left multiplication by nonzero `c` inverts left multiplication by `c⁻¹`. -/
theorem leftMulSubspace_leftMulSubspace_inv {c : E} (hc : c ≠ 0) (U : Submodule F E) :
    leftMulSubspace c (leftMulSubspace c⁻¹ U) = U := by
  rw [← leftMulSubspace_mul, mul_inv_cancel₀ hc, leftMulSubspace_one]

/-- Left multiplication preserves subspace inclusion. -/
theorem leftMulSubspace_mono {c : E} {U₁ U₂ : Submodule F E} (h : U₁ ≤ U₂) :
    leftMulSubspace c U₁ ≤ leftMulSubspace c U₂ := by
  intro x hx
  rw [mem_leftMulSubspace_iff] at hx ⊢
  obtain ⟨u, hu, rfl⟩ := hx
  exact ⟨u, h hu, rfl⟩

/-- Left multiplication of `⊥` is `⊥`. -/
@[simp]
theorem leftMulSubspace_bot (c : E) : leftMulSubspace c (⊥ : Submodule F E) = ⊥ := by
  rw [leftMulSubspace_def, Submodule.map_bot]

/-- Left multiplication distributes over subspace sums `⊔`. -/
theorem leftMulSubspace_sup (c : E) (U₁ U₂ : Submodule F E) :
    leftMulSubspace c (U₁ ⊔ U₂) = leftMulSubspace c U₁ ⊔ leftMulSubspace c U₂ := by
  rw [leftMulSubspace_def, leftMulSubspace_def, leftMulSubspace_def, Submodule.map_sup]

/-- Left multiplication by nonzero `c` distributes over subspace intersections `⊓`. -/
theorem leftMulSubspace_inf {c : E} (hc : c ≠ 0) (U₁ U₂ : Submodule F E) :
    leftMulSubspace c (U₁ ⊓ U₂) = leftMulSubspace c U₁ ⊓ leftMulSubspace c U₂ := by
  ext x
  simp only [Submodule.mem_inf, mem_leftMulSubspace_iff]
  constructor
  · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
    exact ⟨⟨u, hu₁, rfl⟩, ⟨u, hu₂, rfl⟩⟩
  · rintro ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩⟩
    have heq : u₁ = u₂ := mul_left_cancel₀ hc (h₁.trans h₂.symm)
    exact ⟨u₁, ⟨hu₁, heq ▸ hu₂⟩, h₁⟩

/-- Left multiplication by a nonzero scalar preserves `F`-dimension. -/
theorem finrank_leftMulSubspace {c : E} (hc : c ≠ 0) (U : Submodule F E) :
    Module.finrank F (leftMulSubspace c U) = Module.finrank F U := by
  rw [leftMulSubspace_def]
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft F c) (mul_right_injective₀ hc)
    U).finrank_eq.symm

/-- `F`-codimension formula for `traceDual` on `Fin k → E`. -/
theorem finrank_traceDual_add_finrank [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) {k : ℕ} (U : Submodule F (Fin k → E)) :
    Module.finrank F (traceDual F U) + Module.finrank F U = k * Module.finrank F E := by
  rw [traceDual_def, traceDotBilin_def]
  have h := LinearMap.finrank_orthogonalBilin_traceComposeSesqForm_add_finrank_eq
    (F := F) (ρF := RingHom.id F) (B := LinearMap.dotProductBilinForm E k) (fun _ ↦ rfl) htr
    Function.surjective_id Function.surjective_id
    (LinearMap.nondegenerate_dotProductBilinForm E k) U
  simpa [Module.finrank_fin_fun] using h

/-- Double-dual involution for `traceDual` on `Fin k → E`. -/
theorem traceDual_traceDual [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) {k : ℕ} (U : Submodule F (Fin k → E)) :
    traceDual F (traceDual F U) = U := by
  rw [traceDual_def, traceDual_def, traceDotBilin_def]
  exact LinearMap.orthogonalBilin_orthogonalBilin_traceComposeSesqForm
    (F := F) (ρF := RingHom.id F) (B := LinearMap.dotProductBilinForm E k) (fun _ ↦ rfl) htr
    Function.surjective_id Function.surjective_id
    (LinearMap.nondegenerate_dotProductBilinForm E k)
    (LinearMap.isRefl_traceComposeSesqForm_of_isSymm (F := F) (E := E) (ρF := RingHom.id F)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (LinearMap.isSymm_dotProductBilinForm E k)) U

/-- For any `E`-subspace `W ≤ (Fin k → E)`, its trace-dual agrees with its dot-product orthogonal
complement. -/
theorem traceDual_restrictScalars (htr : Algebra.trace F E ≠ 0) {k : ℕ}
    (W : Submodule E (Fin k → E)) :
    traceDual F (W.restrictScalars F) =
      (W.orthogonalBilin (LinearMap.dotProductBilinForm E k)).restrictScalars F := by
  rw [traceDual_def, traceDotBilin_def]
  exact LinearMap.orthogonalBilin_traceComposeSesqForm_restrictScalars
    (F := F) (ρF := RingHom.id F) (B := LinearMap.dotProductBilinForm E k) (fun _ ↦ rfl) htr
    Function.surjective_id W

private lemma nondegenerate_mul : (LinearMap.mul E E).Nondegenerate := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · simpa using hu 1
  · simpa using hv 1

private lemma isSymm_mul : (LinearMap.mul E E).IsSymm where
  eq u v := by simp [mul_comm]

/-- `traceDualOne F W` is the orthogonal complement of `W` with respect to the trace-composed
multiplication bilinear form on `E`. -/
theorem traceDualOne_eq_orthogonalBilin (W : Submodule F E) :
    traceDualOne F W =
      W.orthogonalBilin (LinearMap.traceComposeSesqForm F (ρF := RingHom.id F)
        (LinearMap.mul E E) (fun _ ↦ rfl)) := by
  ext b
  simp [mem_traceDualOne_iff, Submodule.mem_orthogonalBilin]

/-- `F`-codimension formula `dim_F W^{⊥*} + dim_F W = [E : F]` for `traceDualOne`. -/
theorem finrank_traceDualOne_add_finrank [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) (W : Submodule F E) :
    Module.finrank F (traceDualOne F W) + Module.finrank F W = Module.finrank F E := by
  rw [traceDualOne_eq_orthogonalBilin]
  have h := LinearMap.finrank_orthogonalBilin_traceComposeSesqForm_add_finrank_eq
    (F := F) (ρF := RingHom.id F) (B := LinearMap.mul E E) (fun _ ↦ rfl) htr
    Function.surjective_id Function.surjective_id nondegenerate_mul W
  simpa using h

/-- Double-dual involution `(W^{⊥*})^{⊥*} = W` for `traceDualOne`. -/
theorem traceDualOne_traceDualOne [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) (W : Submodule F E) :
    traceDualOne F (traceDualOne F W) = W := by
  rw [traceDualOne_eq_orthogonalBilin, traceDualOne_eq_orthogonalBilin]
  exact LinearMap.orthogonalBilin_orthogonalBilin_traceComposeSesqForm
    (F := F) (ρF := RingHom.id F) (B := LinearMap.mul E E) (fun _ ↦ rfl) htr
    Function.surjective_id Function.surjective_id nondegenerate_mul
    (LinearMap.isRefl_traceComposeSesqForm_of_isSymm (F := F) (E := E) (ρF := RingHom.id F)
      (fun _ ↦ rfl) (fun _ ↦ rfl) isSymm_mul) W

/-- `traceDualOne` reverses inclusions. -/
theorem traceDualOne_antitone {W₁ W₂ : Submodule F E} (h : W₁ ≤ W₂) :
    traceDualOne F W₂ ≤ traceDualOne F W₁ := by
  intro b hb
  rw [mem_traceDualOne_iff] at hb ⊢
  exact fun a ha ↦ hb a (h ha)

/-- `traceDualOne` sends binary sums `⊔` to intersections `⊓`. -/
theorem traceDualOne_sup (W₁ W₂ : Submodule F E) :
    traceDualOne F (W₁ ⊔ W₂) = traceDualOne F W₁ ⊓ traceDualOne F W₂ := by
  rw [traceDualOne_eq_orthogonalBilin, traceDualOne_eq_orthogonalBilin,
    traceDualOne_eq_orthogonalBilin, Submodule.orthogonalBilin_sup]

/-- `traceDualOne` sends arbitrary indexed suprema `⨆` to infima `⨅`. -/
theorem traceDualOne_iSup {ι : Sort*} (W : ι → Submodule F E) :
    traceDualOne F (⨆ i, W i) = ⨅ i, traceDualOne F (W i) := by
  ext b
  rw [Submodule.mem_iInf]
  simp only [mem_traceDualOne_iff]
  let f : E →ₗ[F] F := (Algebra.trace F E).comp (LinearMap.mulRight F b)
  have hmem : ∀ U : Submodule F E, (∀ a ∈ U, Algebra.trace F E (a * b) = 0) ↔ U ≤ LinearMap.ker f :=
    fun U ↦ by
      simp [f, IsConcreteLE.le_iff, LinearMap.mem_ker]
  rw [hmem, iSup_le_iff]
  exact forall_congr' fun i ↦ (hmem (W i)).symm

/-- The trace-dual of `⊥` is `⊤`. -/
@[simp]
theorem traceDualOne_bot : traceDualOne F (⊥ : Submodule F E) = ⊤ := by
  ext b
  simp [mem_traceDualOne_iff]

/-- The trace-dual of `⊤` is `⊥` whenever `Algebra.trace F E ≠ 0`. -/
theorem traceDualOne_top (htr : Algebra.trace F E ≠ 0) :
    traceDualOne F (⊤ : Submodule F E) = ⊥ := by
  ext b
  simp only [mem_traceDualOne_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  refine ⟨fun hb ↦ ?_, fun hb a ↦ by rw [hb, mul_zero, map_zero]⟩
  by_contra hb0
  obtain ⟨t, ht⟩ : ∃ t : E, Algebra.trace F E t ≠ 0 := by
    by_contra! h0
    exact htr (LinearMap.ext h0)
  have h0 := hb (t * b⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one] at h0
  exact ht h0

/-- For `c ≠ 0`, `(c W)^{⊥*} = c⁻¹ W^{⊥*}`. -/
theorem traceDualOne_leftMulSubspace {c : E} (hc : c ≠ 0) (W : Submodule F E) :
    traceDualOne F (leftMulSubspace c W) = leftMulSubspace c⁻¹ (traceDualOne F W) := by
  ext x
  simp only [mem_traceDualOne_iff, mem_leftMulSubspace_iff]
  constructor
  · intro hx
    refine ⟨c * x, fun a ha ↦ ?_, by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]⟩
    have h := hx (c * a) ⟨a, ha, rfl⟩
    rwa [mul_comm c a, mul_assoc] at h
  · rintro ⟨u, hu, rfl⟩ a ⟨w, hw, rfl⟩
    have hmul : c * w * (c⁻¹ * u) = w * u := by
      calc
        c * w * (c⁻¹ * u) = (c * c⁻¹) * (w * u) := by ring
        _ = w * u := by rw [mul_inv_cancel₀ hc, one_mul]
    rw [hmul]
    exact hu w hw

/-- The `0`-step geometric-progression subspace is `⊥`. -/
@[simp]
theorem geomProgSubspace_zero (lam : E) : geomProgSubspace F lam 0 = ⊥ := by
  rw [geomProgSubspace_def]
  simp [Set.range_eq_empty]

/-- The `1`-step geometric-progression subspace is `⟨1⟩_F`. -/
theorem geomProgSubspace_one (lam : E) : geomProgSubspace F lam 1 = Submodule.span F {(1 : E)} := by
  rw [geomProgSubspace_def]
  congr 1
  ext x
  simp [eq_comm]

/-- Monotonicity of `geomProgSubspace` in the length parameter `t`. -/
theorem geomProgSubspace_mono (lam : E) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    geomProgSubspace F lam t₁ ≤ geomProgSubspace F lam t₂ := by
  rw [geomProgSubspace_def, geomProgSubspace_def]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨Fin.castLE h i, by simp⟩

/-- Every power `lam ^ i` with `i < t` belongs to `geomProgSubspace F lam t`. -/
theorem pow_mem_geomProgSubspace (lam : E) {t i : ℕ} (hi : i < t) :
    lam ^ i ∈ geomProgSubspace F lam t := by
  rw [geomProgSubspace_def]
  exact Submodule.subset_span ⟨⟨i, hi⟩, by simp⟩

/-- `geomProgSubspace F lam t` lies inside the intermediate field `F⟮lam⟯`. -/
theorem geomProgSubspace_le_adjoin (lam : E) (t : ℕ) :
    geomProgSubspace F lam t ≤ F⟮lam⟯.toSubmodule := by
  rw [geomProgSubspace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [geomProgVec_apply]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self F lam) (i : ℕ)

/-- For `t ≤ deg(minpoly F lam)`, the geometric progression `(1, lam, ..., lam^{t-1})` is
`F`-linearly independent. -/
theorem linearIndependent_geomProgVec [FiniteDimensional F E] (lam : E) {t : ℕ}
    (ht : t ≤ (minpoly F lam).natDegree) :
    LinearIndependent F (geomProgVec lam t) := by
  let pb : PowerBasis F F⟮lam⟯ :=
    IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral lam)
  have hdim : pb.dim = (minpoly F lam).natDegree :=
    IntermediateField.adjoin.powerBasis_dim (Algebra.IsIntegral.isIntegral lam)
  have hli_pb : LinearIndependent F (fun i : Fin pb.dim ↦ lam ^ (i : ℕ)) := by
    have hmap := pb.basis.linearIndependent.map' F⟮lam⟯.val.toLinearMap
      (LinearMap.ker_eq_bot.mpr F⟮lam⟯.val.injective)
    have hcomp : F⟮lam⟯.val.toLinearMap ∘ pb.basis = fun i : Fin pb.dim ↦ lam ^ (i : ℕ) := by
      ext i
      simp [pb, IntermediateField.adjoin.powerBasis_gen]
    rwa [hcomp] at hmap
  have hcomp' : (fun i : Fin pb.dim ↦ lam ^ (i : ℕ)) ∘ Fin.castLE (hdim ▸ ht) =
      geomProgVec lam t := by
    ext i
    simp [geomProgVec_apply]
  rw [← hcomp']
  exact hli_pb.comp (Fin.castLE (hdim ▸ ht)) (Fin.castLE_injective (hdim ▸ ht))

/-- For `t ≤ deg(minpoly F lam)`, `dim_F ⟨1, lam, ..., lam^{t-1}⟩_F = t`. -/
theorem finrank_geomProgSubspace [FiniteDimensional F E] (lam : E) {t : ℕ}
    (ht : t ≤ (minpoly F lam).natDegree) :
    Module.finrank F (geomProgSubspace F lam t) = t := by
  rw [geomProgSubspace_def, finrank_span_eq_card (linearIndependent_geomProgVec lam ht),
    Fintype.card_fin]

/-- For a primitive element `F⟮lam⟯ = ⊤` and `t ≤ [E : F]`,
`dim_F ⟨1, lam, ..., lam^{t-1}⟩_F = t`. -/
theorem finrank_geomProgSubspace_of_adjoin_eq_top [FiniteDimensional F E] {lam : E}
    (hlam : F⟮lam⟯ = ⊤) {t : ℕ} (ht : t ≤ Module.finrank F E) :
    Module.finrank F (geomProgSubspace F lam t) = t := by
  have hdeg : (minpoly F lam).natDegree = Module.finrank F E := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral lam), hlam,
      IntermediateField.finrank_top']
  exact finrank_geomProgSubspace lam (hdeg ▸ ht)

end BasicAPIs

/-! ### 2. Polverino's Weight-Dual Dimension Identity (`prop:weightdual`) -/

section WeightDual

variable {F E V : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

/-- **Proposition 2.1 (`prop:weightdual`) — general `(V, σ)` form (subtraction-free `ℕ` identity)**:
for a nondegenerate bilinear form `B : V →ₗ[E] V →ₗ[E] E` with `Algebra.trace F E ≠ 0`, an
`F`-subspace `U ≤ V`, and an `E`-subspace `W ≤ V`,
`dim_F (U^{⊥'} ∩ W^⊥) + dim_F U + dim_F W = dim_F (U ∩ W) + dim_F V`. -/
theorem finrank_inf_orthogonalBilin_traceCompose_add [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] [FiniteDimensional E V] {B : V →ₗ[E] V →ₗ[E] E}
    (htr : Algebra.trace F E ≠ 0) (hB : B.Nondegenerate) (U : Submodule F V)
    (W : Submodule E V) :
    Module.finrank F
        ↥(U.orthogonalBilin
            (LinearMap.traceComposeSesqForm F (ρF := RingHom.id F) B (fun _ ↦ rfl)) ⊓
          (W.orthogonalBilin B).restrictScalars F) +
      Module.finrank F U + Module.finrank F (W.restrictScalars F) =
      Module.finrank F ↥(U ⊓ W.restrictScalars F) + Module.finrank F V := by
  have h := LinearMap.finrank_inf_orthogonalBilin_traceComposeSesqForm_add
    (F := F) (ρF := RingHom.id F) (B := B) (fun _ ↦ rfl) htr
    Function.surjective_id Function.surjective_id hB W U
  have hW : Module.finrank F (W.restrictScalars F) = Module.finrank E W * Module.finrank F E := by
    have hmul := Module.finrank_mul_finrank F E W
    rw [mul_comm] at hmul
    exact hmul.symm
  have hV : Module.finrank F V = Module.finrank E V * Module.finrank F E := by
    rw [mul_comm, Module.finrank_mul_finrank F E V]
  omega

/-- **Proposition 2.1 (`prop:weightdual`) — general `(V, σ)` signed `ℤ` form**:
`dim_F (U^{⊥'} ∩ W^⊥) = dim_F (U ∩ W) + dim_F V - dim_F U - dim_F W`. -/
theorem finrank_inf_orthogonalBilin_traceCompose_sub_int [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] [FiniteDimensional E V] {B : V →ₗ[E] V →ₗ[E] E}
    (htr : Algebra.trace F E ≠ 0) (hB : B.Nondegenerate) (U : Submodule F V)
    (W : Submodule E V) :
    (Module.finrank F
        ↥(U.orthogonalBilin
            (LinearMap.traceComposeSesqForm F (ρF := RingHom.id F) B (fun _ ↦ rfl)) ⊓
          (W.orthogonalBilin B).restrictScalars F) : ℤ) =
      (Module.finrank F ↥(U ⊓ W.restrictScalars F) : ℤ) + Module.finrank F V -
        Module.finrank F U - Module.finrank F (W.restrictScalars F) := by
  have hnat := finrank_inf_orthogonalBilin_traceCompose_add htr hB U W
  have hint : ((Module.finrank F
        ↥(U.orthogonalBilin
            (LinearMap.traceComposeSesqForm F (ρF := RingHom.id F) B (fun _ ↦ rfl)) ⊓
          (W.orthogonalBilin B).restrictScalars F) +
      Module.finrank F U + Module.finrank F (W.restrictScalars F) : ℕ) : ℤ) =
      ((Module.finrank F ↥(U ⊓ W.restrictScalars F) + Module.finrank F V : ℕ) : ℤ) :=
    congrArg (Nat.cast : ℕ → ℤ) hnat
  push_cast at hint
  omega

/-- **Proposition 2.1 (`prop:weightdual`) — dot-product specialization on `Fin k → E`**:
`dim_F (U^{⊥'} ∩ W^⊥) + dim_F U + dim_F W = dim_F (U ∩ W) + k · [E : F]`. -/
theorem finrank_traceDual_inf_orthogonalBilin_add (htr : Algebra.trace F E ≠ 0) {k : ℕ}
    (U : Submodule F (Fin k → E)) (W : Submodule E (Fin k → E)) :
    Module.finrank F
        ↥(traceDual F U ⊓
          (W.orthogonalBilin (LinearMap.dotProductBilinForm E k)).restrictScalars F) +
      Module.finrank F U + Module.finrank F (W.restrictScalars F) =
      Module.finrank F ↥(U ⊓ W.restrictScalars F) + k * Module.finrank F E := by
  rw [traceDual_def, traceDotBilin_def]
  have h := finrank_inf_orthogonalBilin_traceCompose_add
    (B := LinearMap.dotProductBilinForm E k) htr (LinearMap.nondegenerate_dotProductBilinForm E k)
    U W
  have hV : Module.finrank F (Fin k → E) = k * Module.finrank F E := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rwa [hV] at h

/-- **Proposition 2.1 (`prop:weightdual`) — finite-field dot-product specialization**:
over any finite extension `E / F` with `E` finite,
`dim_F (U^{⊥'} ∩ W^⊥) + dim_F U + dim_F W = dim_F (U ∩ W) + k · [E : F]`. -/
theorem finrank_traceDual_inf_orthogonalBilin_add_of_finite [Finite E] {k : ℕ}
    (U : Submodule F (Fin k → E)) (W : Submodule E (Fin k → E)) :
    Module.finrank F
        ↥(traceDual F U ⊓
          (W.orthogonalBilin (LinearMap.dotProductBilinForm E k)).restrictScalars F) +
      Module.finrank F U + Module.finrank F (W.restrictScalars F) =
      Module.finrank F ↥(U ⊓ W.restrictScalars F) + k * Module.finrank F E :=
  finrank_traceDual_inf_orthogonalBilin_add trace_ne_zero_of_finite U W

end WeightDual

/-! ### 3. Trace Dual of Geometric Progressions (`prop:dualwithdual`, `prop:duallambdasubfield`) -/

section GeomProgDual

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- In a separable extension `E / F`, the derivative of `minpoly F lam` does not vanish at `lam`. -/
theorem aeval_derivative_minpoly_ne_zero [Algebra.IsSeparable F E] (lam : E) :
    aeval lam (derivative (minpoly F lam)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable F lam).aeval_derivative_minpoly_ne_zero

/-- **Proposition 2.2 (`prop:dualwithdual`)**: if `lam : E` generates a finite separable extension
`E / F` (`F⟮lam⟯ = ⊤`) and `t ≤ [E : F]`, then
`(⟨1, lam, ..., lam^{t-1}⟩_F)^{⊥*} = δ⁻¹ ⟨1, lam, ..., lam^{[E : F] - t - 1}⟩_F`, where
`δ = f'(lam)` and `f = minpoly F lam`. -/
theorem traceDualOne_geomProgSubspace [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {lam : E} (hlam : F⟮lam⟯ = ⊤) {t : ℕ} (ht : t ≤ Module.finrank F E) :
    traceDualOne F (geomProgSubspace F lam t) =
      leftMulSubspace (aeval lam (derivative (minpoly F lam)))⁻¹
        (geomProgSubspace F lam (Module.finrank F E - t)) := by
  set δ : E := aeval lam (derivative (minpoly F lam))
  have hδ : δ ≠ 0 := aeval_derivative_minpoly_ne_zero lam
  have hle : leftMulSubspace δ⁻¹ (geomProgSubspace F lam (Module.finrank F E - t)) ≤
      traceDualOne F (geomProgSubspace F lam t) := by
    intro x hx
    rw [mem_leftMulSubspace_iff] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    rw [mem_traceDualOne_iff]
    intro a ha
    rw [geomProgSubspace_def] at ha hu
    refine Submodule.span_induction (p := fun a _ ↦ Algebra.trace F E (a * (δ⁻¹ * u)) = 0)
      ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [add_mul, map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [smul_mul_assoc, map_smul, hx, smul_zero]) ha
    rintro _ ⟨i, rfl⟩
    refine Submodule.span_induction
      (p := fun u _ ↦ Algebra.trace F E (geomProgVec lam t i * (δ⁻¹ * u)) = 0)
      ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [mul_add, mul_add, map_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [mul_smul_comm, mul_smul_comm, map_smul, hx, smul_zero]) hu
    rintro _ ⟨j, rfl⟩
    rw [geomProgVec_apply, geomProgVec_apply]
    have hmul : lam ^ (i : ℕ) * (δ⁻¹ * lam ^ (j : ℕ)) = lam ^ ((i : ℕ) + (j : ℕ)) / δ := by
      rw [pow_add, div_eq_mul_inv]
      ring
    rw [hmul]
    exact Algebra.trace_pow_div_derivative_minpoly_eq_zero hlam (by omega)
  have hdim :
      Module.finrank F (leftMulSubspace δ⁻¹ (geomProgSubspace F lam (Module.finrank F E - t))) =
        Module.finrank F (traceDualOne F (geomProgSubspace F lam t)) := by
    rw [finrank_leftMulSubspace (inv_ne_zero hδ),
      finrank_geomProgSubspace_of_adjoin_eq_top hlam (Nat.sub_le _ _)]
    have hcodim := finrank_traceDualOne_add_finrank (trace_ne_zero_of_isSeparable (F := F) (E := E))
      (geomProgSubspace F lam t)
    rw [finrank_geomProgSubspace_of_adjoin_eq_top hlam ht] at hcodim
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

/-- **Proposition 2.2 (`prop:dualwithdual`) — `Algebra.adjoin` variant**: if
`Algebra.adjoin F {lam} = ⊤` in a finite separable extension `E / F` and `t ≤ [E : F]`, then
`(⟨1, lam, ..., lam^{t-1}⟩_F)^{⊥*} = f'(lam)⁻¹ ⟨1, lam, ..., lam^{[E : F] - t - 1}⟩_F`. -/
theorem traceDualOne_geomProgSubspace_of_algebra_adjoin_eq_top
    [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {lam : E} (hlam : Algebra.adjoin F ({lam} : Set E) = ⊤) {t : ℕ}
    (ht : t ≤ Module.finrank F E) :
    traceDualOne F (geomProgSubspace F lam t) =
      leftMulSubspace (aeval lam (derivative (minpoly F lam)))⁻¹
        (geomProgSubspace F lam (Module.finrank F E - t)) := by
  have hadj : F⟮lam⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin F ({lam} : Set E) := hlam.symm ▸ Algebra.mem_top
    exact (IntermediateField.algebra_adjoin_le_adjoin F ({lam} : Set E)) hx
  exact traceDualOne_geomProgSubspace hadj ht

/-- **Proposition 2.3 (`prop:duallambdasubfield`)**: let `lam : E` have degree `e` over `F` in a
finite separable extension `E / F` (in particular any finite-field extension `𝔽_{q^m} / 𝔽_q`), and
let `t ≤ e`. Then there exists `c ∈ E` with `c ≠ 0` and `Tr_{E / F(lam)}(c) ≠ 0` such that
`(⟨1, lam, ..., lam^{t-1}⟩_F)^{⊥*} = ker(Tr_{E / F(lam)}) ⊕ c ⟨1, lam, ..., lam^{e-t-1}⟩_F`. -/
theorem traceDualOne_geomProgSubspace_subfield [FiniteDimensional F E] [Algebra.IsSeparable F E]
    {lam : E} {e t : ℕ} (he : (minpoly F lam).natDegree = e) (ht : t ≤ e) :
    ∃ c : E, c ≠ 0 ∧ Algebra.trace F⟮lam⟯ E c ≠ 0 ∧
      traceDualOne F (geomProgSubspace F lam t) =
        (LinearMap.ker (Algebra.trace F⟮lam⟯ E)).restrictScalars F ⊔
          leftMulSubspace c (geomProgSubspace F lam (e - t)) ∧
      Disjoint ((LinearMap.ker (Algebra.trace F⟮lam⟯ E)).restrictScalars F)
        (leftMulSubspace c (geomProgSubspace F lam (e - t))) := by
  set K := F⟮lam⟯
  let lamK : K := IntermediateField.AdjoinSimple.gen F lam
  have : FiniteDimensional K E := FiniteDimensional.right F K E
  have : Algebra.IsSeparable F K := Algebra.isSeparable_tower_bot_of_isSeparable F K E
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_top_of_isSeparable F K E
  have hK_dim : Module.finrank F K = e := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral lam), he]
  have hlamK_top : F⟮lamK⟯ = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_le le_top
    rw [IntermediateField.finrank_top',
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral lamK),
      IntermediateField.minpoly_gen, he, hK_dim]
  set d : K := (aeval lamK (derivative (minpoly F lamK)))⁻¹
  have hd0 : d ≠ 0 := inv_ne_zero (aeval_derivative_minpoly_ne_zero lamK)
  have hdualK : traceDualOne F (geomProgSubspace F lamK t) =
      leftMulSubspace d (geomProgSubspace F lamK (e - t)) := by
    have h := traceDualOne_geomProgSubspace (F := F) (E := K) hlamK_top (hK_dim.symm ▸ ht)
    rwa [hK_dim] at h
  obtain ⟨c, hc⟩ := Algebra.trace_surjective K E d
  have hctrace : Algebra.trace K E c ≠ 0 := hc.symm ▸ hd0
  have hc0 : c ≠ 0 := fun h ↦ hctrace (by rw [h, map_zero])
  have hmap_geom : ∀ n : ℕ,
      (geomProgSubspace F lamK n).map K.val.toLinearMap = geomProgSubspace F lam n := by
    intro n
    rw [geomProgSubspace_def, geomProgSubspace_def, Submodule.map_span]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_range, AlgHom.toLinearMap_apply]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by simp [geomProgVec_apply, lamK]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨geomProgVec lamK n i, ⟨i, rfl⟩, by simp [geomProgVec_apply, lamK]⟩
  have hdisj : Disjoint ((LinearMap.ker (Algebra.trace K E)).restrictScalars F)
      (leftMulSubspace c (geomProgSubspace F lam (e - t))) := by
    rw [Submodule.disjoint_def]
    intro x hxZ hxU
    rw [Submodule.restrictScalars_mem, LinearMap.mem_ker] at hxZ
    rw [mem_leftMulSubspace_iff] at hxU
    obtain ⟨u, hu, rfl⟩ := hxU
    rw [← hmap_geom (e - t), Submodule.mem_map] at hu
    obtain ⟨uK, _, rfl⟩ := hu
    have hsmul : c * K.val.toLinearMap uK = uK • c := by
      rw [mul_comm, Algebra.smul_def]
      rfl
    rw [hsmul, map_smul, smul_eq_mul, hc] at hxZ
    have huK0 : uK = 0 := (mul_eq_zero.mp hxZ).resolve_right hd0
    simp [huK0]
  have hle : (LinearMap.ker (Algebra.trace K E)).restrictScalars F ⊔
      leftMulSubspace c (geomProgSubspace F lam (e - t)) ≤
        traceDualOne F (geomProgSubspace F lam t) := by
    rw [sup_le_iff]
    constructor
    · intro z hz
      rw [Submodule.restrictScalars_mem, LinearMap.mem_ker] at hz
      rw [mem_traceDualOne_iff]
      intro w hw
      have hwK : w ∈ K := geomProgSubspace_le_adjoin lam t hw
      let wK : K := ⟨w, hwK⟩
      have hmul : w * z = wK • z := by
        rw [Algebra.smul_def]
        rfl
      rw [← Algebra.trace_trace (S := K), hmul, map_smul, hz, smul_zero, map_zero]
    · intro x hx
      rw [mem_leftMulSubspace_iff] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      rw [← hmap_geom (e - t), Submodule.mem_map] at hu
      obtain ⟨uK, huK, rfl⟩ := hu
      rw [mem_traceDualOne_iff]
      intro w hw
      rw [← hmap_geom t, Submodule.mem_map] at hw
      obtain ⟨wK, hwK, rfl⟩ := hw
      have hmul : K.val.toLinearMap wK * (c * K.val.toLinearMap uK) = (wK * uK) • c := by
        rw [Algebra.smul_def, map_mul]
        change (wK : E) * (c * (uK : E)) = (wK : E) * (uK : E) * c
        ring
      rw [← Algebra.trace_trace (S := K), hmul, map_smul, hc, smul_eq_mul]
      have hmulK : wK * uK * d = wK * (d * uK) := by ring
      rw [hmulK]
      have hdu : d * uK ∈ traceDualOne F (geomProgSubspace F lamK t) := by
        rw [hdualK, mem_leftMulSubspace_iff]
        exact ⟨uK, huK, rfl⟩
      exact ((mem_traceDualOne_iff F).mp hdu) wK hwK
  have hdim :
      Module.finrank F
        ↥((LinearMap.ker (Algebra.trace K E)).restrictScalars F ⊔
          leftMulSubspace c (geomProgSubspace F lam (e - t))) =
        Module.finrank F (traceDualOne F (geomProgSubspace F lam t)) := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      ((LinearMap.ker (Algebra.trace K E)).restrictScalars F)
      (leftMulSubspace c (geomProgSubspace F lam (e - t)))
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hsup
    have hkerK : Module.finrank K (LinearMap.ker (Algebra.trace K E)) + 1 = Module.finrank K E := by
      have h := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K E)
      rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K E), finrank_top,
        Module.finrank_self] at h
      omega
    have hkerF :
        Module.finrank F ((LinearMap.ker (Algebra.trace K E)).restrictScalars F) =
          Module.finrank K (LinearMap.ker (Algebra.trace K E)) * e := by
      have h := Module.finrank_mul_finrank F K (LinearMap.ker (Algebra.trace K E))
      rw [hK_dim, mul_comm] at h
      exact h.symm
    have hU : Module.finrank F (leftMulSubspace c (geomProgSubspace F lam (e - t))) = e - t := by
      rw [finrank_leftMulSubspace hc0, finrank_geomProgSubspace lam (by omega)]
    have hcodim := finrank_traceDualOne_add_finrank (trace_ne_zero_of_isSeparable (F := F) (E := E))
      (geomProgSubspace F lam t)
    rw [finrank_geomProgSubspace lam (by omega)] at hcodim
    have htower : e * Module.finrank K E = Module.finrank F E := by
      rw [← hK_dim]
      exact Module.finrank_mul_finrank F K E
    have hmul_ker : Module.finrank K (LinearMap.ker (Algebra.trace K E)) * e + e =
        Module.finrank F E := by
      calc
        Module.finrank K (LinearMap.ker (Algebra.trace K E)) * e + e
            = (Module.finrank K (LinearMap.ker (Algebra.trace K E)) + 1) * e := by ring
        _ = Module.finrank K E * e := by rw [hkerK]
        _ = e * Module.finrank K E := mul_comm _ _
        _ = Module.finrank F E := htower
    omega
  exact ⟨c, hc0, hctrace, (Submodule.eq_of_le_of_finrank_eq hle hdim).symm, hdisj⟩

end GeomProgDual

/-! ### 4. Trace Dual of Direct Products (`prop:dualcomplement`) -/

section DirectProductDual

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The direct product `U_0 × ... × U_{k-1} ≤ (Fin k → E)` of a family `Us : Fin k → Submodule F E`
of `F`-subspaces of `E`, wrapping `Submodule.pi Set.univ Us`. -/
def piProdSubmodule {k : ℕ} (Us : Fin k → Submodule F E) : Submodule F (Fin k → E) :=
  Submodule.pi Set.univ Us

/-- Unfolding lemma for `piProdSubmodule`. -/
theorem piProdSubmodule_def {k : ℕ} (Us : Fin k → Submodule F E) :
    piProdSubmodule Us = Submodule.pi Set.univ Us := by
  rw [piProdSubmodule]

/-- Membership characterization for `piProdSubmodule`. -/
@[simp, grind =]
theorem mem_piProdSubmodule_iff {k : ℕ} {Us : Fin k → Submodule F E} {v : Fin k → E} :
    v ∈ piProdSubmodule Us ↔ ∀ i : Fin k, v i ∈ Us i := by
  rw [piProdSubmodule_def, Submodule.mem_pi]
  simp

/-- The `F`-dimension of `piProdSubmodule Us` equals `∑ i, dim_F (Us i)`. -/
theorem finrank_piProdSubmodule [FiniteDimensional F E] {k : ℕ} (Us : Fin k → Submodule F E) :
    Module.finrank F (piProdSubmodule Us) = ∑ i : Fin k, Module.finrank F (Us i) := by
  let e : ((i : Fin k) → Us i) ≃ₗ[F] piProdSubmodule Us :=
    { toFun := fun f ↦ ⟨fun i ↦ (f i : E), mem_piProdSubmodule_iff.mpr fun i ↦ (f i).2⟩
      invFun := fun v i ↦ ⟨v.1 i, mem_piProdSubmodule_iff.mp v.2 i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← e.finrank_eq, Module.finrank_pi_fintype]

/-- **Proposition 2.4 (`prop:dualcomplement`)**: the trace-dual of a direct product
`U_0 × ... × U_{k-1} ≤ (Fin k → E)` equals the direct product `U_0^{⊥*} × ... × U_{k-1}^{⊥*}`. -/
theorem traceDual_piProdSubmodule {k : ℕ} (Us : Fin k → Submodule F E) :
    traceDual F (piProdSubmodule Us) = piProdSubmodule (fun i ↦ traceDualOne F (Us i)) := by
  classical
  ext v
  simp only [mem_traceDual_iff, mem_piProdSubmodule_iff, mem_traceDualOne_iff]
  constructor
  · intro hv i a ha
    let u : Fin k → E := Pi.single i a
    have hsingle : ∀ j : Fin k, u j ∈ Us j := fun j ↦ by
      by_cases hij : j = i
      · subst hij
        simpa [u] using ha
      · simp [u, Pi.single_eq_of_ne hij]
    have h := hv u hsingle
    have hdot : dotProduct u v = a * v i := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp [u]
      · intro j _ hji
        simp [u, Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rwa [hdot] at h
  · intro hv u hu
    rw [dotProduct, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hv i (u i) (hu i)

end DirectProductDual

/-! ### 5. Product Splitting and Its Trace Dual (`eq:productsplitted`, `eq:productsplittedperp`) -/

section ProductSplitting

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- **Equation (`eq:productsplitted`)**: for any family `a : ι → E` and any `F`-subspace `U₂ ≤ E`,
`⟨a_i⟩_F · U₂ = ∑_i a_i U₂`. -/
theorem subspaceMul_span_range {ι : Type*} (a : ι → E) (U₂ : Submodule F E) :
    subspaceMul (Submodule.span F (Set.range a)) U₂ = ⨆ i : ι, leftMulSubspace (a i) U₂ := by
  apply le_antisymm
  · rw [Submodule.subspaceMul_le]
    intro u₁ hu₁ u₂ hu₂
    refine Submodule.span_induction
      (p := fun u₁ _ ↦ u₁ * u₂ ∈ ⨆ i : ι, leftMulSubspace (a i) U₂) ?_
      (by simp) (fun x y _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
      (fun r x _ hx ↦ by rw [smul_mul_assoc]; exact smul_mem _ r hx) hu₁
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i (mem_leftMulSubspace_iff.mpr ⟨u₂, hu₂, rfl⟩)
  · refine iSup_le fun i x hx ↦ ?_
    rw [mem_leftMulSubspace_iff] at hx
    obtain ⟨u₂, hu₂, rfl⟩ := hx
    exact mul_mem_subspaceMul (Submodule.subset_span ⟨i, rfl⟩) hu₂

/-- **Equation (`eq:productsplitted`) — `Fin t` generator presentation**: if
`U₁ = ⟨a_0, ..., a_{t-1}⟩_F`, then `U₁ U₂ = ⨆ i : Fin t, a_i U₂`. -/
theorem subspaceMul_eq_iSup_leftMulSubspace {t : ℕ} {a : Fin t → E} {U₁ : Submodule F E}
    (hU₁ : U₁ = Submodule.span F (Set.range a)) (U₂ : Submodule F E) :
    subspaceMul U₁ U₂ = ⨆ i : Fin t, leftMulSubspace (a i) U₂ := by
  rw [hU₁, subspaceMul_span_range]

/-- **Equation (`eq:productsplittedperp`)**: if `a : ι → E` has nonzero entries, then
`(⟨a_i⟩_F · U₂)^{⊥*} = ⋂_i a_i⁻¹ U₂^{⊥*}`. -/
theorem traceDualOne_subspaceMul_span_range {ι : Type*} {a : ι → E} (ha : ∀ i : ι, a i ≠ 0)
    (U₂ : Submodule F E) :
    traceDualOne F (subspaceMul (Submodule.span F (Set.range a)) U₂) =
      ⨅ i : ι, leftMulSubspace (a i)⁻¹ (traceDualOne F U₂) := by
  rw [subspaceMul_span_range, traceDualOne_iSup]
  refine iInf_congr fun i ↦ traceDualOne_leftMulSubspace (ha i) U₂

/-- **Equation (`eq:productsplittedperp`) — `Fin t` generator presentation**: if
`U₁ = ⟨a_0, ..., a_{t-1}⟩_F` with `a_i ≠ 0` for all `i`, then
`(U₁ U₂)^{⊥*} = ⨅ i : Fin t, a_i⁻¹ U₂^{⊥*}`. -/
theorem traceDualOne_subspaceMul_eq_iInf_leftMulSubspace {t : ℕ} {a : Fin t → E}
    {U₁ : Submodule F E} (hU₁ : U₁ = Submodule.span F (Set.range a))
    (ha : ∀ i : Fin t, a i ≠ 0) (U₂ : Submodule F E) :
    traceDualOne F (subspaceMul U₁ U₂) =
      ⨅ i : Fin t, leftMulSubspace (a i)⁻¹ (traceDualOne F U₂) := by
  rw [hU₁, traceDualOne_subspaceMul_span_range ha]

end ProductSplitting

end Papers.arxiv_2406_19026

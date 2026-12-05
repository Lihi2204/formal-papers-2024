module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara, Mohamed Rossafi,
   "Continuous K-biframes in Hilbert spaces", arXiv:2402.16573,
   https://arxiv.org/abs/2402.16573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Fredholm.Adjoint

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Preliminaries: Positive Invertible Operators, Pseudoinverses, and Douglas's Theorem

This module formalizes the operator-theoretic preliminaries for Karara and Rossafi,
*Continuous $K$-biframes in Hilbert spaces* (`arXiv:2402.16573`), under standard Lean axioms:

1. **Positive invertible operators** (`IsPositiveInvertible`, corresponding to
   $\mathrm{GL}^+(\mathcal{H})$): bounded linear operators $T : \mathcal{H} \to_L \mathcal{H}$
   that are invertible, self-adjoint, and positive ($\mathrm{Re} \langle x, T x \rangle \ge 0$
   for all $x \in \mathcal{H}$).
2. **Moore--Penrose pseudoinverse** (`pseudoInverse`): for a closed-range operator
   $T : \mathcal{H} \to_L \mathcal{H}$, the unique bounded linear operator
   $T^+ : \mathcal{H} \to_L \mathcal{H}$ satisfying $\ker(T^+) = \mathrm{ran}(T)^\perp$,
   $\mathrm{ran}(T^+) = \ker(T)^\perp$, and $T T^+ y = y$ for all
   $y \in \mathrm{ran}(T)$, together with its projection identities, adjoint compatibility,
   uniqueness, and agreement with $T^{-1}$ when $T$ is invertible.
3. **Douglas's range-inclusion theorem** (`douglas_range_le_tfae`): equivalence of
   $\mathrm{ran}(T_1) \subseteq \mathrm{ran}(T_2)$, the norm/operator inequality
   $T_1 T_1^* \le c^2 T_2 T_2^*$, and factorization $T_1 = T_2 U$ for a bounded linear operator
   $U$.
-/

@[expose] public section

namespace Papers.arxiv_2402_16573

open Filter Topology
open scoped InnerProductSpace

section PositiveInvertible

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A bounded linear operator `T : H →L[𝕜] H` is positive invertible (`T ∈ GL⁺(H)`) if it is
invertible, self-adjoint, and satisfies `0 ≤ RCLike.re ⟪x, T x⟫_𝕜` for every `x : H`. -/
def IsPositiveInvertible (T : H →L[𝕜] H) : Prop :=
  IsUnit T ∧ IsSelfAdjoint T ∧ ∀ x : H, 0 ≤ RCLike.re ⟪x, T x⟫_𝕜

/-- Definitional unfolding of `IsPositiveInvertible`. -/
theorem isPositiveInvertible_def (T : H →L[𝕜] H) :
    IsPositiveInvertible T ↔ IsUnit T ∧ IsSelfAdjoint T ∧ ∀ x : H, 0 ≤ RCLike.re ⟪x, T x⟫_𝕜 :=
  Iff.rfl

/-- Characterization of positive invertible bounded linear operators. -/
@[simp, grind =]
theorem isPositiveInvertible_iff (T : H →L[𝕜] H) :
    IsPositiveInvertible T ↔ IsUnit T ∧ IsSelfAdjoint T ∧ ∀ x : H, 0 ≤ RCLike.re ⟪x, T x⟫_𝕜 :=
  Iff.rfl

/-- The identity operator on a Hilbert space is positive invertible. -/
theorem isPositiveInvertible_one : IsPositiveInvertible (1 : H →L[𝕜] H) := by
  refine ⟨isUnit_one, ContinuousLinearMap.isSelfAdjoint_iff'.mpr ContinuousLinearMap.adjoint_one,
    fun x => ?_⟩
  rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K]
  norm_cast
  exact sq_nonneg ‖x‖

/-- A positive invertible operator is a unit in `H →L[𝕜] H`. -/
theorem IsPositiveInvertible.isUnit {T : H →L[𝕜] H} (hT : IsPositiveInvertible T) : IsUnit T :=
  hT.1

/-- A positive invertible operator is self-adjoint. -/
theorem IsPositiveInvertible.isSelfAdjoint {T : H →L[𝕜] H} (hT : IsPositiveInvertible T) :
    IsSelfAdjoint T :=
  hT.2.1

/-- A positive invertible operator has nonnegative quadratic form. -/
theorem IsPositiveInvertible.re_inner_nonneg {T : H →L[𝕜] H} (hT : IsPositiveInvertible T)
    (x : H) : 0 ≤ RCLike.re ⟪x, T x⟫_𝕜 :=
  hT.2.2 x

/-- The inverse of a positive invertible operator is again positive invertible. -/
theorem IsPositiveInvertible.inv {T : H →L[𝕜] H} (hT : IsPositiveInvertible T) :
    IsPositiveInvertible (hT.isUnit.unit.inv : H →L[𝕜] H) := by
  set u := hT.isUnit.unit
  let Tinv : H →L[𝕜] H := u.inv
  have hL : Tinv * T = 1 := u.inv_mul
  have hR : T * Tinv = 1 := u.mul_inv
  have hAdj : IsSelfAdjoint Tinv := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    have hR' : Tinv.adjoint * T.adjoint = 1 := by
      rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, hR, ContinuousLinearMap.adjoint_one]
    rw [hT.isSelfAdjoint.adjoint_eq] at hR'
    calc
      Tinv.adjoint = Tinv.adjoint * (T * Tinv) := by rw [hR, mul_one]
      _ = (Tinv.adjoint * T) * Tinv := (mul_assoc _ _ _).symm
      _ = Tinv := by rw [hR', one_mul]
  refine ⟨⟨⟨Tinv, T, hL, hR⟩, rfl⟩, hAdj, fun x => ?_⟩
  have hxx : x = T (Tinv x) := by
    change x = (T * Tinv) x
    rw [hR, one_apply_eq_self]
  have hinner : ⟪x, Tinv x⟫_𝕜 = ⟪Tinv x, T (Tinv x)⟫_𝕜 := by
    calc
      ⟪x, Tinv x⟫_𝕜 = ⟪T (Tinv x), Tinv x⟫_𝕜 := by rw [← hxx]
      _ = ⟪Tinv x, T.adjoint (Tinv x)⟫_𝕜 :=
        (ContinuousLinearMap.adjoint_inner_right T (Tinv x) (Tinv x)).symm
      _ = ⟪Tinv x, T (Tinv x)⟫_𝕜 := by rw [hT.isSelfAdjoint.adjoint_eq]
  change 0 ≤ RCLike.re ⟪x, Tinv x⟫_𝕜
  rw [hinner]
  exact hT.re_inner_nonneg (Tinv x)

/-- Conjugating a positive invertible operator by an invertible operator preserves positive
invertibility. -/
theorem IsPositiveInvertible.conj_adjoint {T S : H →L[𝕜] H} (hT : IsPositiveInvertible T)
    (hS : IsUnit S) : IsPositiveInvertible (S * T * S.adjoint) := by
  set u := hS.unit
  have hSadj : IsUnit S.adjoint := by
    have hL : u.inv * S = 1 := u.inv_mul
    have hR : S * u.inv = 1 := u.mul_inv
    refine ⟨⟨S.adjoint, u.inv.adjoint, ?_, ?_⟩, rfl⟩
    · rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, hL, ContinuousLinearMap.adjoint_one]
    · rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, hR, ContinuousLinearMap.adjoint_one]
  refine ⟨(hS.mul hT.isUnit).mul hSadj, ?_, fun x => ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      hT.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.comp_assoc]
  · have hinner : ⟪x, (S * T * S.adjoint) x⟫_𝕜 = ⟪S.adjoint x, T (S.adjoint x)⟫_𝕜 := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp]
      exact (ContinuousLinearMap.adjoint_inner_left S (T (S.adjoint x)) x).symm
    rw [hinner]
    exact hT.re_inner_nonneg (S.adjoint x)

end PositiveInvertible

section PseudoInverse

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Moore--Penrose pseudoinverse `T⁺ : H →L[𝕜] H` of a closed-range bounded linear operator
`T : H →L[𝕜] H`, constructed by orthogonally projecting onto `LinearMap.range T`, inverting the
restriction of `T` from `(LinearMap.ker T)ᗮ` onto `LinearMap.range T`, and embedding back into
`H`. -/
noncomputable def pseudoInverse (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) : H →L[𝕜] H :=
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ.subtypeL.comp
    ((ContinuousLinearMap.orthogonalKerEquivRange T hT).symm.toContinuousLinearMap.comp
      (LinearMap.range (T : H →ₗ[𝕜] H)).orthogonalProjectionOnto)

/-- Explicit evaluation formula for `pseudoInverse T hT`. -/
theorem pseudoInverse_apply (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) (y : H) :
    have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
    pseudoInverse T hT y =
      ((ContinuousLinearMap.orthogonalKerEquivRange T hT).symm
        ((LinearMap.range (T : H →ₗ[𝕜] H)).orthogonalProjectionOnto y) : H) :=
  rfl

/-- Every value of `pseudoInverse T hT` lies in `(LinearMap.ker T)ᗮ`. -/
theorem pseudoInverse_apply_mem_orthogonal_ker (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) (y : H) :
    pseudoInverse T hT y ∈ (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ := by
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  exact Submodule.coe_mem _

/-- Applying `T` after `pseudoInverse T hT` acts as the identity on `LinearMap.range T`. -/
theorem mul_pseudoInverse_apply_of_mem_range (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) {y : H}
    (hy : y ∈ LinearMap.range (T : H →ₗ[𝕜] H)) :
    T (pseudoInverse T hT y) = y := by
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  rw [pseudoInverse_apply]
  have hproj :
      (LinearMap.range (T : H →ₗ[𝕜] H)).orthogonalProjectionOnto y = ⟨y, hy⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩
  rw [hproj]
  exact ContinuousLinearMap.orthogonalKerEquivRange_symm_apply T hT ⟨y, hy⟩

/-- The composition `T * pseudoInverse T hT` equals the orthogonal projection onto
`LinearMap.range T`. -/
theorem mul_pseudoInverse_eq_orthogonalProjection (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) :
    have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
    T * pseudoInverse T hT =
      (LinearMap.range (T : H →ₗ[𝕜] H)).subtypeL.comp
        (LinearMap.range (T : H →ₗ[𝕜] H)).orthogonalProjectionOnto := by
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  ext y
  rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, pseudoInverse_apply,
    ContinuousLinearMap.orthogonalKerEquivRange_symm_apply]
  rfl

/-- `pseudoInverse T hT` vanishes on `(LinearMap.range T)ᗮ`. -/
theorem pseudoInverse_apply_of_mem_orthogonal_range (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) {y : H}
    (hy : y ∈ (LinearMap.range (T : H →ₗ[𝕜] H))ᗮ) :
    pseudoInverse T hT y = 0 := by
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  set R := LinearMap.range (T : H →ₗ[𝕜] H)
  have hproj0 : R.orthogonalProjectionOnto y = 0 := by
    ext
    have hstar : R.starProjection y = 0 := by
      apply R.eq_starProjection_of_mem_orthogonal R.zero_mem
      simpa using hy
    exact hstar
  rw [pseudoInverse_apply, hproj0, map_zero, Submodule.coe_zero]

/-- The kernel of `pseudoInverse T hT` is `(LinearMap.range T)ᗮ`. -/
theorem ker_pseudoInverse (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) :
    LinearMap.ker (pseudoInverse T hT : H →ₗ[𝕜] H) =
      (LinearMap.range (T : H →ₗ[𝕜] H))ᗮ := by
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  set R := LinearMap.range (T : H →ₗ[𝕜] H)
  refine le_antisymm (fun y hy => ?_) (fun y hy => ?_)
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy
    have hstar : R.starProjection y = 0 := by
      have hmul := DFunLike.congr_fun (mul_pseudoInverse_eq_orthogonalProjection T hT) y
      rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, hy, map_zero] at hmul
      exact hmul.symm
    have hsub := R.sub_starProjection_mem_orthogonal y
    rwa [hstar, sub_zero] at hsub
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact pseudoInverse_apply_of_mem_orthogonal_range T hT hy

/-- On `(LinearMap.ker T)ᗮ`, `pseudoInverse T hT` is a left inverse to `T`. -/
theorem pseudoInverse_apply_of_mem_orthogonal_ker (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) {x : H}
    (hx : x ∈ (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ) :
    pseudoInverse T hT (T x) = x := by
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  set R := LinearMap.range (T : H →ₗ[𝕜] H)
  have hTx : T x ∈ R := ⟨x, rfl⟩
  have hproj : R.orthogonalProjectionOnto (T x) = ⟨T x, hTx⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, hTx⟩
  have heq : (⟨T x, hTx⟩ : R) = ContinuousLinearMap.orthogonalKerEquivRange T hT ⟨x, hx⟩ := by
    ext
    exact (ContinuousLinearMap.orthogonalKerEquivRange_apply T hT ⟨x, hx⟩).symm
  rw [pseudoInverse_apply, hproj, heq, ContinuousLinearEquiv.symm_apply_apply]

/-- The range of `pseudoInverse T hT` is `(LinearMap.ker T)ᗮ`. -/
theorem range_pseudoInverse (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) :
    LinearMap.range (pseudoInverse T hT : H →ₗ[𝕜] H) =
      (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ := by
  refine le_antisymm ?_ (fun x hx => ?_)
  · rintro _ ⟨y, rfl⟩
    exact pseudoInverse_apply_mem_orthogonal_ker T hT y
  · exact ⟨T x, pseudoInverse_apply_of_mem_orthogonal_ker T hT hx⟩

/-- The composition `pseudoInverse T hT * T` equals the orthogonal projection onto
`(LinearMap.ker T)ᗮ`. -/
theorem pseudoInverse_mul_eq_orthogonalProjection (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) :
    have : CompleteSpace (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ :=
      (LinearMap.ker (T : H →ₗ[𝕜] H)).isClosed_orthogonal.completeSpace_coe
    pseudoInverse T hT * T =
      (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ.subtypeL.comp
        (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ.orthogonalProjectionOnto := by
  set K := LinearMap.ker (T : H →ₗ[𝕜] H)
  have hKc : CompleteSpace K := T.isClosed_ker.completeSpace_coe
  have hKoc : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  ext x
  have hdecomp : x = K.starProjection x + Kᗮ.starProjection x := by
    rw [K.starProjection_orthogonal_val x, add_sub_cancel]
  have hTK : T (K.starProjection x) = 0 := Submodule.coe_mem (K.orthogonalProjectionOnto x)
  have hTx : T x = T (Kᗮ.starProjection x) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, hTK, zero_add]
  rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, hTx,
    pseudoInverse_apply_of_mem_orthogonal_ker T hT (Kᗮ.starProjection_apply_mem x)]
  rfl

/-- Uniqueness of the Moore--Penrose pseudoinverse: any bounded linear operator `S : H →L[𝕜] H`
with `LinearMap.ker S = (LinearMap.range T)ᗮ`, `LinearMap.range S = (LinearMap.ker T)ᗮ`, and
`T (S y) = y` for all `y ∈ LinearMap.range T` coincides with `pseudoInverse T hT`. -/
theorem pseudoInverse_unique (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H))
    (S : H →L[𝕜] H)
    (hKer : LinearMap.ker (S : H →ₗ[𝕜] H) = (LinearMap.range (T : H →ₗ[𝕜] H))ᗮ)
    (hRange : LinearMap.range (S : H →ₗ[𝕜] H) = (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ)
    (hRight : ∀ y ∈ LinearMap.range (T : H →ₗ[𝕜] H), T (S y) = y) :
    S = pseudoInverse T hT := by
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  set R := LinearMap.range (T : H →ₗ[𝕜] H)
  set K := LinearMap.ker (T : H →ₗ[𝕜] H)
  ext y
  have hdecomp : y = R.starProjection y + Rᗮ.starProjection y := by
    rw [R.starProjection_orthogonal_val y, add_sub_cancel]
  have hS_orth : S (Rᗮ.starProjection y) = 0 := by
    have hmem : Rᗮ.starProjection y ∈ LinearMap.ker (S : H →ₗ[𝕜] H) := by
      rw [hKer]
      exact Rᗮ.starProjection_apply_mem y
    exact hmem
  have hP_orth : pseudoInverse T hT (Rᗮ.starProjection y) = 0 :=
    pseudoInverse_apply_of_mem_orthogonal_range T hT (Rᗮ.starProjection_apply_mem y)
  set z := R.starProjection y
  have hzR : z ∈ R := R.starProjection_apply_mem y
  have hdiff_ker : S z - pseudoInverse T hT z ∈ K := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hRight z hzR,
      mul_pseudoInverse_apply_of_mem_range T hT hzR, sub_self]
  have hdiff_orth : S z - pseudoInverse T hT z ∈ Kᗮ := by
    refine Kᗮ.sub_mem ?_ (pseudoInverse_apply_mem_orthogonal_ker T hT z)
    rw [← hRange]
    exact ⟨z, rfl⟩
  have hz_eq : S z = pseudoInverse T hT z := by
    have hbot : S z - pseudoInverse T hT z ∈ K ⊓ Kᗮ := ⟨hdiff_ker, hdiff_orth⟩
    rw [K.orthogonal_disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot
    exact hbot
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [map_add, map_add, hS_orth, hP_orth, hz_eq]

/-- Taking adjoints commutes with the Moore--Penrose pseudoinverse:
`(pseudoInverse T hT).adjoint = pseudoInverse T.adjoint _`. -/
theorem pseudoInverse_adjoint (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) :
    (pseudoInverse T hT).adjoint =
      pseudoInverse T.adjoint ((ContinuousLinearMap.isClosed_range_adjoint_iff T).mpr hT) := by
  have : CompleteSpace (LinearMap.range (T : H →ₗ[𝕜] H)) := hT.completeSpace_coe
  set R := LinearMap.range (T : H →ₗ[𝕜] H)
  set K := LinearMap.ker (T : H →ₗ[𝕜] H)
  have hKoc : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  have hRangeP_closed : IsClosed (LinearMap.range (pseudoInverse T hT : H →ₗ[𝕜] H) : Set H) := by
    rw [range_pseudoInverse T hT]
    exact K.isClosed_orthogonal
  refine pseudoInverse_unique T.adjoint ((ContinuousLinearMap.isClosed_range_adjoint_iff T).mpr hT)
    (pseudoInverse T hT).adjoint ?_ ?_ ?_
  · rw [← ContinuousLinearMap.orthogonal_range, range_pseudoInverse T hT,
      Submodule.orthogonal_orthogonal,
      ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range T hT,
      Submodule.orthogonal_orthogonal]
  · rw [ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range
        (pseudoInverse T hT) hRangeP_closed,
      ker_pseudoInverse T hT, Submodule.orthogonal_orthogonal,
      ← ContinuousLinearMap.orthogonal_range, Submodule.orthogonal_orthogonal]
  · intro y hy
    rw [ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range T hT] at hy
    have hadj_mul :
        T.adjoint * (pseudoInverse T hT).adjoint = (pseudoInverse T hT * T).adjoint := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.adjoint_comp]
    have hproj_eq : pseudoInverse T hT * T = Kᗮ.starProjection :=
      pseudoInverse_mul_eq_orthogonalProjection T hT
    have hself : IsSelfAdjoint (pseudoInverse T hT * T) := by
      rw [hproj_eq]
      exact isSelfAdjoint_starProjection Kᗮ
    change (T.adjoint * (pseudoInverse T hT).adjoint) y = y
    rw [hadj_mul, hself.adjoint_eq, hproj_eq]
    exact Kᗮ.starProjection_eq_self_iff.mpr hy

/-- When `T : H →L[𝕜] H` is invertible, its Moore--Penrose pseudoinverse coincides with its
two-sided inverse. -/
theorem pseudoInverse_eq_inv_of_isUnit (T : H →L[𝕜] H)
    (hT : IsClosed (LinearMap.range (T : H →ₗ[𝕜] H) : Set H)) (hU : IsUnit T) :
    pseudoInverse T hT = (hU.unit.inv : H →L[𝕜] H) := by
  set u := hU.unit
  set Tinv : H →L[𝕜] H := ↑u⁻¹
  have hL : Tinv * T = 1 := u.inv_mul
  have hR : T * Tinv = 1 := u.mul_inv
  have hK : LinearMap.ker (T : H →ₗ[𝕜] H) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx
    rw [Submodule.mem_bot]
    calc
      x = (Tinv * T) x := by rw [hL, one_apply_eq_self]
      _ = Tinv (T x) := rfl
      _ = 0 := by rw [hx, map_zero]
  have hKoc : CompleteSpace (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ :=
    (LinearMap.ker (T : H →ₗ[𝕜] H)).isClosed_orthogonal.completeSpace_coe
  have hproj_one : (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ.starProjection = 1 := by
    ext x
    rw [one_apply_eq_self, Submodule.starProjection_eq_self_iff, hK,
      Submodule.bot_orthogonal_eq_top]
    trivial
  calc
    pseudoInverse T hT = pseudoInverse T hT * 1 := (mul_one _).symm
    _ = pseudoInverse T hT * (T * Tinv) := by rw [hR]
    _ = (pseudoInverse T hT * T) * Tinv := (mul_assoc _ _ _).symm
    _ = (LinearMap.ker (T : H →ₗ[𝕜] H))ᗮ.starProjection * Tinv := by
      rw [pseudoInverse_mul_eq_orthogonalProjection T hT]
      rfl
    _ = Tinv := by rw [hproj_one, one_mul]

end PseudoInverse

section DouglasTheorem

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Equivalence between the adjoint norm-squared domination condition and the quadratic-form
inequality `T₁ * T₁.adjoint ≤ c ^ 2 • (T₂ * T₂.adjoint)` in Douglas's theorem. -/
theorem douglas_norm_sq_iff_inner (T₁ T₂ : H →L[𝕜] H) :
    (∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, ‖T₁.adjoint f‖ ^ 2 ≤ c ^ 2 * ‖T₂.adjoint f‖ ^ 2) ↔
      (∃ c : ℝ, 0 ≤ c ∧ ∀ f : H,
        RCLike.re ⟪f, (T₁ * T₁.adjoint) f⟫_𝕜 ≤ c ^ 2 * RCLike.re ⟪f, (T₂ * T₂.adjoint) f⟫_𝕜) := by
  have hid (T : H →L[𝕜] H) (f : H) : RCLike.re ⟪f, (T * T.adjoint) f⟫_𝕜 = ‖T.adjoint f‖ ^ 2 := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [hid]

/-- Douglas's theorem `(1) → (3)`: if `LinearMap.range T₁ ≤ LinearMap.range T₂`, then there exists
a bounded linear operator `U : H →L[𝕜] H` such that `T₁ = T₂ * U`. -/
theorem douglas_exists_factor_of_range_le {T₁ T₂ : H →L[𝕜] H}
    (hRange : LinearMap.range (T₁ : H →ₗ[𝕜] H) ≤ LinearMap.range (T₂ : H →ₗ[𝕜] H)) :
    ∃ U : H →L[𝕜] H, T₁ = T₂ * U := by
  set K₂ := LinearMap.ker (T₂ : H →ₗ[𝕜] H)
  let e : K₂ᗮ ≃ₗ[𝕜] LinearMap.range (T₂ : H →ₗ[𝕜] H) :=
    LinearMap.kerComplementEquivRange (T₂ : H →ₗ[𝕜] H) K₂.isCompl_orthogonal.symm
  let U₀ : H →ₗ[𝕜] H :=
    { toFun := fun x => (e.symm ⟨T₁ x, hRange ⟨x, rfl⟩⟩ : H)
      map_add' := fun x y => by
        have hxy : (⟨T₁ (x + y), hRange ⟨x + y, rfl⟩⟩ : LinearMap.range (T₂ : H →ₗ[𝕜] H)) =
            ⟨T₁ x, hRange ⟨x, rfl⟩⟩ + ⟨T₁ y, hRange ⟨y, rfl⟩⟩ := by
          ext
          exact map_add T₁ x y
        rw [hxy, map_add, Submodule.coe_add]
      map_smul' := fun r x => by
        have hrx : (⟨T₁ (r • x), hRange ⟨r • x, rfl⟩⟩ : LinearMap.range (T₂ : H →ₗ[𝕜] H)) =
            r • ⟨T₁ x, hRange ⟨x, rfl⟩⟩ := by
          ext
          exact map_smul T₁ r x
        rw [hrx, map_smul, Submodule.coe_smul, RingHom.id_apply] }
  have hU₀_mem (x : H) : U₀ x ∈ K₂ᗮ := Submodule.coe_mem _
  have hU₀_apply (x : H) : T₂ (U₀ x) = T₁ x := by
    have h1 := LinearMap.kerComplementEquivRange_apply_coe
      (T₂ : H →ₗ[𝕜] H) K₂.isCompl_orthogonal.symm (e.symm ⟨T₁ x, hRange ⟨x, rfl⟩⟩)
    exact h1.trans (congr_arg Subtype.val (e.apply_symm_apply ⟨T₁ x, hRange ⟨x, rfl⟩⟩))
  have hClosed : ∀ (u : ℕ → H) (x y : H),
      Tendsto u atTop (𝓝 x) → Tendsto (U₀ ∘ u) atTop (𝓝 y) → y = U₀ x := by
    intro u x y hu hgu
    have hy_orth : y ∈ K₂ᗮ :=
      K₂.isClosed_orthogonal.mem_of_tendsto hgu (Eventually.of_forall fun n => hU₀_mem (u n))
    have hT₂y : Tendsto (T₂ ∘ (U₀ ∘ u)) atTop (𝓝 (T₂ y)) :=
      (T₂.continuous.tendsto y).comp hgu
    have hT₁x : Tendsto (T₁ ∘ u) atTop (𝓝 (T₁ x)) :=
      (T₁.continuous.tendsto x).comp hu
    have hcomp : T₂ ∘ (U₀ ∘ u) = T₁ ∘ u := funext fun n => hU₀_apply (u n)
    rw [hcomp] at hT₂y
    have hT₂_eq : T₂ y = T₁ x := tendsto_nhds_unique hT₂y hT₁x
    have hdiff_ker : y - U₀ x ∈ K₂ := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hT₂_eq, hU₀_apply x, sub_self]
    have hdiff_orth : y - U₀ x ∈ K₂ᗮ := K₂ᗮ.sub_mem hy_orth (hU₀_mem x)
    have hbot : y - U₀ x ∈ K₂ ⊓ K₂ᗮ := ⟨hdiff_ker, hdiff_orth⟩
    rw [K₂.orthogonal_disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot
    exact hbot
  let U : H →L[𝕜] H := ContinuousLinearMap.ofSeqClosedGraph hClosed
  refine ⟨U, ContinuousLinearMap.ext fun x => ?_⟩
  rw [mul_apply_eq_comp, ContinuousLinearMap.coeFn_ofSeqClosedGraph]
  exact (hU₀_apply x).symm

/-- Douglas's theorem `(3) → (2)`: if `T₁ = T₂ * U` for some `U : H →L[𝕜] H`, then
`‖T₁.adjoint f‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖T₂.adjoint f‖ ^ 2` for all `f : H`. -/
theorem douglas_adjoint_norm_sq_of_eq_mul {T₁ T₂ : H →L[𝕜] H}
    (hMul : ∃ U : H →L[𝕜] H, T₁ = T₂ * U) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, ‖T₁.adjoint f‖ ^ 2 ≤ c ^ 2 * ‖T₂.adjoint f‖ ^ 2 := by
  obtain ⟨U, rfl⟩ := hMul
  refine ⟨‖U‖, norm_nonneg U, fun f => ?_⟩
  have hnorm : ‖(T₂ * U).adjoint f‖ ≤ ‖U‖ * ‖T₂.adjoint f‖ := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply, ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint U]
    exact ContinuousLinearMap.le_opNorm U.adjoint (T₂.adjoint f)
  calc
    ‖(T₂ * U).adjoint f‖ ^ 2 ≤ (‖U‖ * ‖T₂.adjoint f‖) ^ 2 := by
      gcongr
    _ = ‖U‖ ^ 2 * ‖T₂.adjoint f‖ ^ 2 := mul_pow _ _ 2

/-- Douglas's theorem `(2) → (1)`: if `‖T₁.adjoint f‖ ^ 2 ≤ c ^ 2 * ‖T₂.adjoint f‖ ^ 2` for some
`c ≥ 0` and all `f : H`, then `LinearMap.range T₁ ≤ LinearMap.range T₂`. -/
theorem douglas_range_le_of_adjoint_norm_sq {T₁ T₂ : H →L[𝕜] H}
    (hBound : ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, ‖T₁.adjoint f‖ ^ 2 ≤ c ^ 2 * ‖T₂.adjoint f‖ ^ 2) :
    LinearMap.range (T₁ : H →ₗ[𝕜] H) ≤ LinearMap.range (T₂ : H →ₗ[𝕜] H) := by
  obtain ⟨c, hc, hsq⟩ := hBound
  have hlin : ∀ f : H, ‖T₁.adjoint f‖ ≤ c * ‖T₂.adjoint f‖ := by
    intro f
    have h1 : ‖T₁.adjoint f‖ ^ 2 ≤ (c * ‖T₂.adjoint f‖) ^ 2 := by
      rw [mul_pow]
      exact hsq f
    exact le_of_sq_le_sq h1 (mul_nonneg hc (norm_nonneg _))
  set R_cl : Submodule 𝕜 H := (LinearMap.range (T₂.adjoint : H →ₗ[𝕜] H)).topologicalClosure
  have : CompleteSpace R_cl :=
    (LinearMap.range (T₂.adjoint : H →ₗ[𝕜] H)).isClosed_topologicalClosure.completeSpace_coe
  let e : H →ₗ[𝕜] R_cl :=
    (T₂.adjoint : H →ₗ[𝕜] H).codRestrict R_cl fun f => Submodule.le_topologicalClosure _ ⟨f, rfl⟩
  have he_dense : DenseRange e := by
    rw [Metric.denseRange_iff]
    intro y ε hε
    have hy : (y : H) ∈ (LinearMap.range (T₂.adjoint : H →ₗ[𝕜] H)).topologicalClosure :=
      Submodule.coe_mem y
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hy
    obtain ⟨z, hzR, hzy⟩ := hy ε hε
    obtain ⟨f, rfl⟩ := hzR
    exact ⟨f, hzy⟩
  have he_norm : ∀ f : H, ‖(T₁.adjoint : H →ₗ[𝕜] H) f‖ ≤ c * ‖e f‖ := fun f => hlin f
  let V_cl : R_cl →L[𝕜] H := (T₁.adjoint : H →ₗ[𝕜] H).extendOfNorm e
  let V : H →L[𝕜] H := V_cl.comp R_cl.orthogonalProjectionOnto
  have hV : V * T₂.adjoint = T₁.adjoint := by
    ext f
    have hproj : R_cl.orthogonalProjectionOnto (T₂.adjoint f) = e f :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e f)
    rw [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    change V_cl (R_cl.orthogonalProjectionOnto (T₂.adjoint f)) = T₁.adjoint f
    rw [hproj]
    exact LinearMap.extendOfNorm_eq he_dense ⟨c, he_norm⟩ f
  have hfac : T₁ = T₂ * V.adjoint := by
    calc
      T₁ = T₁.adjoint.adjoint := (ContinuousLinearMap.adjoint_adjoint T₁).symm
      _ = (V * T₂.adjoint).adjoint := by rw [hV]
      _ = T₂ * V.adjoint := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.mul_def]
  rintro _ ⟨x, rfl⟩
  rw [hfac]
  exact ⟨V.adjoint x, rfl⟩

/-- Douglas's range-inclusion theorem: for `T₁ T₂ : H →L[𝕜] H`, range inclusion
`LinearMap.range T₁ ≤ LinearMap.range T₂`, the operator/norm inequality
`T₁ * T₁.adjoint ≤ c ^ 2 • (T₂ * T₂.adjoint)` for some `c ≥ 0`, and right factorization
`T₁ = T₂ * U` for some `U : H →L[𝕜] H` are all equivalent. -/
theorem douglas_range_le_tfae (T₁ T₂ : H →L[𝕜] H) :
    List.TFAE
      [ LinearMap.range (T₁ : H →ₗ[𝕜] H) ≤ LinearMap.range (T₂ : H →ₗ[𝕜] H),
        ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, ‖T₁.adjoint f‖ ^ 2 ≤ c ^ 2 * ‖T₂.adjoint f‖ ^ 2,
        ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H,
          RCLike.re ⟪f, (T₁ * T₁.adjoint) f⟫_𝕜 ≤ c ^ 2 * RCLike.re ⟪f, (T₂ * T₂.adjoint) f⟫_𝕜,
        ∃ U : H →L[𝕜] H, T₁ = T₂ * U ] := by
  tfae_have 1 → 4 := douglas_exists_factor_of_range_le
  tfae_have 4 → 2 := douglas_adjoint_norm_sq_of_eq_mul
  tfae_have 2 → 1 := douglas_range_le_of_adjoint_norm_sq
  tfae_have 2 ↔ 3 := douglas_norm_sq_iff_inner T₁ T₂
  tfae_finish

/-- Equivalence between `LinearMap.range T₁ ≤ LinearMap.range T₂` and right factorization
`∃ U : H →L[𝕜] H, T₁ = T₂ * U`. -/
theorem douglas_range_le_iff_exists_factor (T₁ T₂ : H →L[𝕜] H) :
    LinearMap.range (T₁ : H →ₗ[𝕜] H) ≤ LinearMap.range (T₂ : H →ₗ[𝕜] H) ↔
      ∃ U : H →L[𝕜] H, T₁ = T₂ * U :=
  (douglas_range_le_tfae T₁ T₂).out 1 4

/-- Equivalence between `LinearMap.range T₁ ≤ LinearMap.range T₂` and the adjoint norm-squared
domination condition. -/
theorem douglas_range_le_iff_adjoint_norm_sq (T₁ T₂ : H →L[𝕜] H) :
    LinearMap.range (T₁ : H →ₗ[𝕜] H) ≤ LinearMap.range (T₂ : H →ₗ[𝕜] H) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, ‖T₁.adjoint f‖ ^ 2 ≤ c ^ 2 * ‖T₂.adjoint f‖ ^ 2 :=
  (douglas_range_le_tfae T₁ T₂).out 1 2

/-- Equivalence between `LinearMap.range T₁ ≤ LinearMap.range T₂` and the positive operator
inequality `T₁ * T₁.adjoint ≤ c ^ 2 • (T₂ * T₂.adjoint)`. -/
theorem douglas_range_le_iff_inner_mul_adjoint (T₁ T₂ : H →L[𝕜] H) :
    LinearMap.range (T₁ : H →ₗ[𝕜] H) ≤ LinearMap.range (T₂ : H →ₗ[𝕜] H) ↔
      ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H,
        RCLike.re ⟪f, (T₁ * T₁.adjoint) f⟫_𝕜 ≤ c ^ 2 * RCLike.re ⟪f, (T₂ * T₂.adjoint) f⟫_𝕜 :=
  (douglas_range_le_tfae T₁ T₂).out 1 3

end DouglasTheorem

end Papers.arxiv_2402_16573

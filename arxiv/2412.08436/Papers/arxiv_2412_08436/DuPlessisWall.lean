/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Pokora, "On Poincaré polynomials for
   plane curves with quasi‐homogeneous singularities", arXiv:2412.08436,
   https://arxiv.org/abs/2412.08436, DOI: https://doi.org/10.1112/blms.70112. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08436.JacobianSyzygy
public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation
public import PaperLib.RingTheory.GradedAlgebra.CompleteIntersectionHilbert
public import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# The du Plessis--Wall Freeness Criterion and Jacobian Degree for Plane Curves

Linear coordinate-change invariance under `GL (Fin 3) K` via `MvPolynomial.linearSubst`,
Hilbert-function stabilization and asymptotic Jacobian degree `jacobianDegree`, the syzygy
cross-product exact sequence and Master Identity, graded freeness of `AR(f)`, and the
du Plessis--Wall freeness criterion for reduced homogeneous ternary forms
`f ∈ K[X₀, X₁, X₂]_d` (`d ≥ 1`, `CharZero K`), with `ℚ`-witnesses.

## Main declarations

- `isHomogeneous_linearSubst_iff`, `squarefree_linearSubst_iff`,
  `jacobianIdeal_linearSubst`, `isFreePlaneCurve_linearSubst_iff`,
  `mdr_linearSubst`, `hilbertFun_map_linearSubst`,
  `exists_linearSubst_eq_X_two`.
- `exists_linearForm_isSMulRegular_of_isSaturated`,
  `exists_coprime_pair_in_span_three`,
  `hilbertFun_eventually_const_of_exists_regular_pair`,
  `eventualHilbertFun`, `jacobianDegree`, `jacobianDegree_linearSubst`.
- `syzygyCrossFactorMap`, `syzygyFactorIdeal`,
  `jacobianDegree_add_eventualHilbertFun_syzygyFactorIdeal`,
  `jacobianDegree_le_duPlessisWall`.
- `duPlessisWall_isFreePlaneCurve_iff`,
  `two_mul_mdr_le_of_isFreePlaneCurve`,
  `isFreePlaneCurve_iff_exists_crossProduct_eq`,
  `witness_twoLines_free_rat`, `witness_smoothConic_not_free_rat`,
  `witness_triangle_free_rat`.

## Source correspondence
Corresponds to Section 2 Theorem 2.5 (`\ref{dddp}`, du Plessis--Wall freeness criterion
`\cite{duP}`) of `arXiv:2412.08436` (`source.tex`, lines 187--196).

## Formalization notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2412_08436
open scoped BigOperators
open Matrix MvPolynomial RingTheory.Sequence
attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Linear coordinate changes `GL (Fin 3) K` on `K[X₀, X₁, X₂]` -/
section LinearChange
variable {K : Type*} [CommRing K]

private lemma linearSubst_inv_cancel (A : GL (Fin 3) K) (p : MvPolynomial (Fin 3) K) :
    linearSubst A⁻¹.1 (linearSubst A.1 p) = p := by
  rw [← linearSubst_mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    linearSubst_one, AlgHom.id_apply]

@[simp]
private lemma linearSubst_coe_inv_cancel (A : GL (Fin 3) K) (p : MvPolynomial (Fin 3) K) :
    linearSubst A.1⁻¹ (linearSubst A.1 p) = p := by
  rw [← Matrix.GeneralLinearGroup.coe_inv, linearSubst_inv_cancel]

@[simp]
private lemma linearSubst_cancel_inv (A : GL (Fin 3) K) (p : MvPolynomial (Fin 3) K) :
    linearSubst A.1 (linearSubst A.1⁻¹ p) = p := by
  rw [← Matrix.GeneralLinearGroup.coe_inv, ← linearSubst_mul_apply, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, linearSubst_one, AlgHom.id_apply]

/-- Linear coordinate changes preserve homogeneity of degree `d`. -/
theorem isHomogeneous_linearSubst_iff (A : GL (Fin 3) K) {d : ℕ}
    {p : MvPolynomial (Fin 3) K} :
    (linearSubst A.1 p).IsHomogeneous d ↔ p.IsHomogeneous d :=
  ⟨fun h ↦ linearSubst_coe_inv_cancel A p ▸ h.linearSubst A.1⁻¹, fun h ↦ h.linearSubst A.1⟩

/-- Linear coordinate changes preserve squarefreeness. -/
theorem squarefree_linearSubst_iff (A : GL (Fin 3) K) {p : MvPolynomial (Fin 3) K} :
    Squarefree (linearSubst A.1 p) ↔ Squarefree p := by
  have hfwd (B : GL (Fin 3) K) (q : MvPolynomial (Fin 3) K) (hq : Squarefree q) :
      Squarefree (linearSubst B.1 q) := fun x ⟨y, hxy⟩ ↦ by
    simpa using (hq (linearSubst B.1⁻¹ x) ⟨linearSubst B.1⁻¹ y, by
      simpa [map_mul] using congrArg (linearSubst B.1⁻¹) hxy⟩).map (linearSubst B.1).toRingHom
  exact ⟨fun h ↦ linearSubst_inv_cancel A p ▸ hfwd A⁻¹ _ h, hfwd A p⟩

private lemma linearSubst_pderiv (A : GL (Fin 3) K) (p : MvPolynomial (Fin 3) K)
    (k : Fin 3) : linearSubst A.1 (pderiv k p) =
      ∑ j : Fin 3, C (A.1⁻¹ j k) * pderiv j (linearSubst A.1 p) := by
  simpa using congrArg (linearSubst A.1) (pderiv_linearSubst A.1⁻¹ k (linearSubst A.1 p))

/-- Linear coordinate changes commute with forming the Jacobian ideal. -/
theorem jacobianIdeal_linearSubst (A : GL (Fin 3) K) (f : MvPolynomial (Fin 3) K) :
    jacobianIdeal (linearSubst A.1 f) =
      (jacobianIdeal f).map (linearSubst A.1).toRingHom := le_antisymm
  (RingTheory.jacobianIdeal_le_iff.mpr fun j ↦ by
    rw [pderiv_linearSubst]; exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _
      (Ideal.mem_map_of_mem _ (RingTheory.derivation_mem_jacobianIdeal _ f i)))
  (Ideal.map_le_iff_le_comap.mpr <| RingTheory.jacobianIdeal_le_iff.mpr fun k ↦ by
    change linearSubst A.1 (pderiv k f) ∈ jacobianIdeal (linearSubst A.1 f)
    rw [linearSubst_pderiv]; exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _
      (RingTheory.derivation_mem_jacobianIdeal _ (linearSubst A.1 f) j))

private lemma map_span_X_linearSubst (A : GL (Fin 3) K) :
    (Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) K))).map
        (linearSubst A.1).toRingHom =
      Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) K)) := by
  have hle (B : GL (Fin 3) K) :
      (Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) K))).map
        (linearSubst B.1).toRingHom ≤ Ideal.span (Set.range X) :=
    Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ by
      change linearSubst B.1 (X i) ∈ Ideal.span (Set.range X); rw [linearSubst_X]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  exact le_antisymm (hle A) fun x hx ↦ by
    simpa using
      Ideal.mem_map_of_mem (linearSubst A.1).toRingHom (hle A⁻¹ (Ideal.mem_map_of_mem _ hx))

private lemma mem_map_linearSubst_iff (A : GL (Fin 3) K)
    (I : Ideal (MvPolynomial (Fin 3) K)) (p : MvPolynomial (Fin 3) K) :
    p ∈ I.map (linearSubst A.1).toRingHom ↔ linearSubst A.1⁻¹ p ∈ I := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ linearSubst_cancel_inv A p ▸ Ideal.mem_map_of_mem _ hp⟩
  refine Submodule.span_induction (fun y hy ↦ ?_)
    (by simp) (fun _ _ _ _ ha hb ↦ by simpa only [map_add] using I.add_mem ha hb)
    (fun r _ _ ha ↦ by simpa only [smul_eq_mul, map_mul] using I.mul_mem_left _ ha) hp
  rcases hy with ⟨x, hx, rfl⟩
  change linearSubst A.1⁻¹ (linearSubst A.1 x) ∈ I
  rwa [linearSubst_coe_inv_cancel]

/-- Linear coordinate changes preserve plane-curve freeness `IsFreePlaneCurve`. -/
theorem isFreePlaneCurve_linearSubst_iff (A : GL (Fin 3) K) {d : ℕ}
    {f : MvPolynomial (Fin 3) K} :
    IsFreePlaneCurve d (linearSubst A.1 f) ↔ IsFreePlaneCurve d f := by
  have hfwd (B : GL (Fin 3) K) (g : MvPolynomial (Fin 3) K) (hg : IsFreePlaneCurve d g) :
      IsFreePlaneCurve d (linearSubst B.1 g) := by
    rcases hg with ⟨hgh, hd, hsq, hsat⟩
    refine ⟨(isHomogeneous_linearSubst_iff B).mpr hgh, hd,
      (squarefree_linearSubst_iff B).mpr hsq, fun p ⟨N, hN⟩ ↦ ?_⟩
    simp_rw [jacobianIdeal_linearSubst, mem_map_linearSubst_iff] at hN ⊢
    refine hsat _ ⟨N, fun x hx ↦ ?_⟩
    have hmx := Ideal.mem_map_of_mem (linearSubst B.1).toRingHom hx
    rw [Ideal.map_mul, Ideal.map_pow, map_span_X_linearSubst, Ideal.map_span,
      Set.image_singleton] at hmx
    change linearSubst B.1 x ∈
      Ideal.span (Set.range X) ^ N * Ideal.span {linearSubst B.1 (linearSubst B.1⁻¹ p)} at hmx
    rw [linearSubst_cancel_inv] at hmx
    have hmem := (mem_map_linearSubst_iff B (jacobianIdeal g) (linearSubst B.1 x)).mp (hN hmx)
    rwa [linearSubst_coe_inv_cancel] at hmem
  exact ⟨fun h ↦ linearSubst_inv_cancel A f ▸ hfwd A⁻¹ _ h, hfwd A f⟩

private lemma syzygyPiece_eq_bot_linearSubst_iff (A : GL (Fin 3) K)
    (f : MvPolynomial (Fin 3) K) (r : ℕ) :
    jacobianSyzygyPiece (linearSubst A.1 f) r = ⊥ ↔ jacobianSyzygyPiece f r = ⊥ := by
  have hbot (B : GL (Fin 3) K) (g : MvPolynomial (Fin 3) K)
      (h : jacobianSyzygyPiece (linearSubst B.1 g) r = ⊥) : jacobianSyzygyPiece g r = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; obtain ⟨hvh, hvs⟩ := mem_jacobianSyzygyPiece_iff.mp hv
    let w : Fin 3 → MvPolynomial (Fin 3) K :=
      fun j ↦ ∑ i : Fin 3, C (B.1⁻¹ j i) * linearSubst B.1 (v i)
    have hw := (Submodule.eq_bot_iff _).mp h w (mem_jacobianSyzygyPiece_iff.mpr
      ⟨fun j ↦ IsHomogeneous.sum _ _ _ fun i _ ↦ by
        simpa only [zero_add] using (isHomogeneous_C (Fin 3) (B.1⁻¹ j i)).mul
          ((hvh i).linearSubst B.1),
      mem_jacobianSyzygySubmodule_iff.mpr <| by
        have h0 : linearSubst B.1 (∑ i : Fin 3, v i * pderiv i g) = 0 := by
          rw [mem_jacobianSyzygySubmodule_iff.mp hvs, map_zero]
        rw [map_sum] at h0
        simp only [map_mul, linearSubst_pderiv, Finset.mul_sum] at h0
        simp only [w, Finset.sum_mul]; rw [Finset.sum_comm, ← h0]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩)
    funext k; refine (linearSubst_coe_inv_cancel B (v k)).symm.trans ?_
    have hsum : ∑ j : Fin 3, C (B.1 k j) * w j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [congrFun hw j, Pi.zero_apply, mul_zero]
    have hvk : linearSubst B.1 (v k) = 0 := by
      have h1 : ∑ j : Fin 3, C (B.1 k j) * w j = linearSubst B.1 (v k) := by
        simp_rw [w, Finset.mul_sum]; rw [Finset.sum_comm]
        have hdiag (i : Fin 3) : ∑ j : Fin 3, C (B.1 k j) * (C (B.1⁻¹ j i) *
            linearSubst B.1 (v i)) = C ((B * B⁻¹).val k i) * linearSubst B.1 (v i) := by
          rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_inv, Matrix.mul_apply, map_sum,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
        simp_rw [hdiag, mul_inv_cancel, Units.val_one, Matrix.one_apply]; simp
      exact h1 ▸ hsum
    rw [hvk]; exact map_zero _
  exact ⟨hbot A f, fun h ↦ hbot A⁻¹ _ (by simpa using h)⟩

/-- Linear coordinate changes preserve the minimal syzygy degree `mdr`. -/
theorem mdr_linearSubst (A : GL (Fin 3) K) (f : MvPolynomial (Fin 3) K) :
    mdr (linearSubst A.1 f) = mdr f := by
  rw [mdr_def, mdr_def]; congr 1; ext r
  exact not_iff_not.mpr (syzygyPiece_eq_bot_linearSubst_iff A f r)

end LinearChange

section LinearChangeField
variable {K : Type*} [Field K]

/-- Linear coordinate changes preserve the Hilbert function `MvPolynomial.hilbertFun K 2`. -/
theorem hilbertFun_map_linearSubst (A : GL (Fin 3) K)
    (I : Ideal (MvPolynomial (Fin 3) K)) (m : ℕ) :
    hilbertFun K 2 (I.map (linearSubst A.1).toRingHom) m = hilbertFun K 2 I m := by
  let e : homogeneousSubmodule (Fin 3) K m ≃ₗ[K] homogeneousSubmodule (Fin 3) K m :=
    { toFun := fun p ↦ ⟨linearSubst A.1 p.1, p.2.linearSubst A.1⟩
      invFun := fun p ↦ ⟨linearSubst A.1⁻¹ p.1, p.2.linearSubst A.1⁻¹⟩
      left_inv := fun p ↦ Subtype.ext (linearSubst_coe_inv_cancel A p.1)
      right_inv := fun p ↦ Subtype.ext (linearSubst_cancel_inv A p.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
  refine (Submodule.Quotient.equiv _ _ e ?_).symm.finrank_eq
  ext ⟨q, hq⟩
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem,
    Submodule.mem_map, e]
  rw [mem_map_linearSubst_iff]
  refine ⟨fun ⟨⟨p, _⟩, hpI, hpq⟩ ↦ ?_, fun hqI ↦
    ⟨⟨linearSubst A.1⁻¹ q, hq.linearSubst A.1⁻¹⟩, hqI,
      Subtype.ext (linearSubst_cancel_inv A q)⟩⟩
  have hpq' : linearSubst A.1 p = q := congrArg Subtype.val hpq
  rwa [← hpq', linearSubst_coe_inv_cancel]

/-- Any nonzero linear form `ℓ ∈ K[X₀, X₁, X₂]₁` over a field `K` maps to `X 2` under `GL₃(K)`. -/
theorem exists_linearSubst_eq_X_two {ℓ : MvPolynomial (Fin 3) K}
    (hℓ : ℓ.IsHomogeneous 1) (hℓ0 : ℓ ≠ 0) :
    ∃ A : GL (Fin 3) K, linearSubst A.1 ℓ = X 2 := by
  let c : Fin 3 → K := fun j ↦ ℓ.coeff (Finsupp.single j 1)
  have hℓ_eq : ℓ = ∑ j : Fin 3, C (c j) * X j := by
    simpa [c, smul_eq_C_mul] using
      (homogeneousComponent_eq_self hℓ).symm.trans (homogeneousComponent_one_eq_sum ℓ)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, c i₀ ≠ 0 := by
    by_contra! hall; exact hℓ0 (by rw [hℓ_eq]; simp [hall])
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of fun i j ↦
    if i = 2 then c j else match i₀ with
      | 0 => if i = 0 then (if j = 1 then 1 else 0) else (if j = 2 then 1 else 0)
      | 1 => if i = 0 then (if j = 0 then 1 else 0) else (if j = 2 then 1 else 0)
      | 2 => if i = 0 then (if j = 0 then 1 else 0) else (if j = 1 then 1 else 0)
  let B : GL (Fin 3) K := Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr <| by
    fin_cases i₀ <;> dsimp at hi₀ <;> simp [M, Matrix.det_fin_three, hi₀])
  have hB : linearSubst B.1 (X 2) = ℓ := by
    rw [linearSubst_X, hℓ_eq]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (C · * X j) (by change M 2 j = c j; simp [M])
  exact ⟨B⁻¹, by rw [← hB, linearSubst_inv_cancel]⟩
end LinearChangeField

/-! ### 2. Stabilization of `hilbertFun`, `eventualHilbertFun`, and `jacobianDegree` -/
section Stabilization
private lemma toIdeal_irrelevant_eq_idealOfVars {K : Type*} [CommRing K] {n : ℕ} :
    (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K)).toIdeal =
      idealOfVars (Fin (n + 1)) K :=
  le_antisymm ((HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun _ hi p hp ↦
    ker_constantCoeff (σ := Fin (n + 1)) (R := K) ▸
      RingHom.mem_ker.mpr ((hp : p.IsHomogeneous _).constantCoeff_eq_zero hi.ne'))
    (Ideal.span_le.mpr fun _ ⟨a, ha⟩ ↦
      ha ▸ HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (isHomogeneous_X K a))

/-- Every saturated homogeneous ideal `I` of `K[X₀, ..., Xₙ]` over an infinite field `K` admits a
nonzero linear non-zerodivisor `ℓ` on `K[X₀, ..., Xₙ] ⧸ I`. -/
theorem exists_linearForm_isSMulRegular_of_isSaturated {K : Type*} [Field K] [Infinite K] {n : ℕ}
    {I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K)} (hI : I.IsSaturated) :
    ∃ ℓ : MvPolynomial (Fin (n + 1)) K,
      ℓ.IsHomogeneous 1 ∧ ℓ ≠ 0 ∧ IsSMulRegular (MvPolynomial (Fin (n + 1)) K ⧸ I.toIdeal) ℓ := by
  classical
  have hfin : (associatedPrimes (MvPolynomial (Fin (n + 1)) K)
      (MvPolynomial (Fin (n + 1)) K ⧸ I.toIdeal)).Finite :=
    associatedPrimes.finite (MvPolynomial (Fin (n + 1)) K) _
  let W : Option (Ideal (MvPolynomial (Fin (n + 1)) K)) →
      Submodule K (homogeneousSubmodule (Fin (n + 1)) K 1) :=
    fun o ↦ Option.elim o ⊥ fun p ↦
      (p.restrictScalars K).comap (homogeneousSubmodule (Fin (n + 1)) K 1).subtype
  let s := insert none (hfin.toFinset.image some)
  have hne_top : ∀ o ∈ s, W o ≠ ⊤ := fun o ho htop ↦ by
    rcases Finset.mem_insert.mp ho with rfl | ho'
    · have hmem : (⟨X 0, isHomogeneous_X K 0⟩ : homogeneousSubmodule (Fin (n + 1)) K 1) ∈
          (⊥ : Submodule K (homogeneousSubmodule (Fin (n + 1)) K 1)) := by
        change _ ∈ W none; rw [htop]; trivial
      exact X_ne_zero (0 : Fin (n + 1)) (congrArg Subtype.val ((Submodule.mem_bot K).mp hmem))
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ho'
      obtain ⟨hp_prime, x, hpx⟩ := (isAssociatedPrime_iff (I := p)
        (M := MvPolynomial (Fin (n + 1)) K ⧸ I.toIdeal)).mp (hfin.mem_toFinset.mp hp)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hvars_le :
          (HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin (n + 1)) K)).toIdeal ≤ p := by
        rw [toIdeal_irrelevant_eq_idealOfVars, idealOfVars, Ideal.span_le]; rintro _ ⟨i, rfl⟩
        exact (htop ▸ Submodule.mem_top :
          (⟨X i, isHomogeneous_X K i⟩ : homogeneousSubmodule (Fin (n + 1)) K 1) ∈ W (some p))
      have haI : a ∈ I := hI fun g hg ↦ by
        have hgp := hvars_le hg
        rw [hpx, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq, ← map_mul] at hgp
        exact Ideal.Quotient.eq_zero_iff_mem.mp hgp
      exact hp_prime.ne_top (Ideal.eq_top_of_isUnit_mem p (by
        rw [hpx, Submodule.mem_colon_singleton, Submodule.mem_bot, one_smul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr haI) isUnit_one)
  have : Finite s := s.finite_toSet
  obtain ⟨⟨ℓ, hℓ_hom⟩, hℓ_avoid⟩ :=
    Submodule.exists_forall_notMem_of_forall_ne_top (fun o : s ↦ W o.1) fun o ↦ hne_top o.1 o.2
  refine ⟨ℓ, hℓ_hom, fun h0 ↦ hℓ_avoid ⟨none, Finset.mem_insert_self _ _⟩ (Subtype.ext h0),
    by_contra fun hnot ↦ ?_⟩
  have hcompl : ℓ ∈ (⋃ p ∈ associatedPrimes (MvPolynomial (Fin (n + 1)) K)
      (MvPolynomial (Fin (n + 1)) K ⧸ I.toIdeal), (p : Set _)) := by
    rw [biUnion_associatedPrimes_eq_compl_regular]; exact hnot
  obtain ⟨p, hp_ass, hℓp⟩ := Set.mem_iUnion₂.mp hcompl
  exact hℓ_avoid ⟨some p,
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hfin.mem_toFinset.mpr hp_ass))⟩ hℓp
private lemma isWeaklyRegular_pair_of_no_common_prime {K : Type*} [Field K]
    {g₁ g₂ : MvPolynomial (Fin 3) K} (hg₁ : g₁ ≠ 0)
    (hcop : ∀ ⦃p : MvPolynomial (Fin 3) K⦄, p ∣ g₁ → p ∣ g₂ → ¬ Prime p) :
    IsWeaklyRegular (MvPolynomial (Fin 3) K) [g₁, g₂] := by
  rw [show [g₁, g₂] = [g₁] ++ [g₂] from rfl, isWeaklyRegular_append_iff,
    isWeaklyRegular_singleton_iff, isWeaklyRegular_singleton_iff, Ideal.ofList_singleton,
    Ideal.smul_eq_mul, Ideal.mul_top]
  refine ⟨fun x y hxy ↦ mul_left_cancel₀ hg₁ (by simpa [smul_eq_mul] using hxy),
    (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun x hx ↦ ?_⟩
  rw [smul_eq_mul] at hx; rw [Ideal.mem_span_singleton] at hx ⊢
  exact UniqueFactorizationMonoid.dvd_of_dvd_mul_right_of_no_prime_factors hg₁
    (fun {p} h1 h2 ↦ hcop h1 h2) hx
/-- Three coprime degree-`m` homogeneous ternary forms over an infinite field span a weakly regular
homogeneous pair of degree `m`. -/
theorem exists_coprime_pair_in_span_three {K : Type*} [Field K] [Infinite K] {m : ℕ}
    {u : Fin 3 → MvPolynomial (Fin 3) K} (hu : ∀ i, (u i).IsHomogeneous m)
    (hrel : ∀ g : MvPolynomial (Fin 3) K, (∀ i, g ∣ u i) → IsUnit g) :
    ∃ g₁ g₂ : MvPolynomial (Fin 3) K,
      g₁ ∈ Ideal.span (Set.range u) ∧ g₂ ∈ Ideal.span (Set.range u) ∧
      g₁.IsHomogeneous m ∧ g₂.IsHomogeneous m ∧
      IsWeaklyRegular (MvPolynomial (Fin 3) K) [g₁, g₂] := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, u i₀ ≠ 0 := by
    by_contra! hall; exact not_isUnit_zero (hrel 0 fun i ↦ by rw [hall i])
  let i₁ := i₀ + 1; let i₂ := i₀ + 2
  have hcover (i : Fin 3) : i = i₀ ∨ i = i₁ ∨ i = i₂ := by fin_cases i₀ <;> fin_cases i <;> decide
  have hbad (p : MvPolynomial (Fin 3) K) (hp_irr : Irreducible p) (hpa : p ∣ u i₀) :
      ({t : K | p ∣ u i₁ + C t * u i₂}).Finite :=
    Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ by_contra fun hne ↦ by
      have hpc : p ∣ u i₂ :=
        (IsUnit.map C (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).dvd_mul_left.mp
          ((show (u i₁ + C t₁ * u i₂) - (u i₁ + C t₂ * u i₂) = C (t₁ - t₂) * u i₂ by
            rw [map_sub]; ring) ▸ dvd_sub ht₁ ht₂)
      have hpb : p ∣ u i₁ := (show (u i₁ + C t₁ * u i₂) - C t₁ * u i₂ = u i₁ by ring) ▸
        dvd_sub ht₁ (dvd_mul_of_dvd_right hpc (C t₁))
      exact hp_irr.not_isUnit (hrel p fun i ↦ by
        rcases hcover i with rfl | rfl | rfl <;> assumption)
  obtain ⟨t, ht⟩ := (((UniqueFactorizationMonoid.factors (u i₀)).toFinset).finite_toSet.biUnion
    fun p hp ↦ hbad p
      (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_toFinset.mp hp))
      (UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hp))).exists_notMem
  refine ⟨u i₀, u i₁ + C t * u i₂, Ideal.subset_span ⟨i₀, rfl⟩,
    Ideal.add_mem _ (Ideal.subset_span ⟨i₁, rfl⟩)
      (Ideal.mul_mem_left _ (C t) (Ideal.subset_span ⟨i₂, rfl⟩)),
    hu i₀, (hu i₁).add (by simpa using (isHomogeneous_C (Fin 3) t).mul (hu i₂)),
    isWeaklyRegular_pair_of_no_common_prime hi₀ fun p hpa hpg hp_prime ↦ ?_⟩
  obtain ⟨q, hqF, hpq⟩ :=
    UniqueFactorizationMonoid.exists_mem_factors_of_dvd hi₀ hp_prime.irreducible hpa
  exact ht (Set.mem_biUnion (Multiset.mem_toFinset.mpr hqF) (hpq.symm.dvd.trans hpg))
/-- Stabilization of `hilbertFun K 2 I` for homogeneous ideals containing a regular pair. -/
theorem hilbertFun_eventually_const_of_exists_regular_pair {K : Type*} [Field K] [Infinite K]
    {I : Ideal (MvPolynomial (Fin 3) K)} (hI : I.IsHomogeneous (homogeneousSubmodule (Fin 3) K))
    (hreg : I = ⊤ ∨ ∃ a₁ a₂ : ℕ, 1 ≤ a₁ ∧ 1 ≤ a₂ ∧ ∃ g₁ g₂ : MvPolynomial (Fin 3) K,
      g₁ ∈ I ∧ g₂ ∈ I ∧ g₁.IsHomogeneous a₁ ∧ g₂.IsHomogeneous a₂ ∧
      IsWeaklyRegular (MvPolynomial (Fin 3) K) [g₁, g₂]) :
    ∃ N D : ℕ, ∀ k ≥ N, hilbertFun K 2 I k = D := by
  rcases hreg with rfl | ⟨a₁, a₂, ha₁, ha₂, g₁, g₂, hg₁, hg₂, hhom₁, hhom₂, hwr⟩
  · exact ⟨0, 0, fun k _ ↦ hilbertFun_top K 2 k⟩
  · let J : HomogeneousIdeal (homogeneousSubmodule (Fin 3) K) := ⟨I, hI⟩
    let Jsat := J.irrelevantSaturation
    have hsat : Jsat.IsSaturated :=
      HomogeneousIdeal.isSaturated_iff_irrelevantSaturation_eq_self.mpr J.irrelevantSaturation_idem
    obtain ⟨N₀, hN₀⟩ := HomogeneousIdeal.eventually_eq_of_irrelevantSaturation_eq
      (J := J) (K := Jsat) J.irrelevantSaturation_idem.symm
    have hhilb_eq (k : ℕ) (hk : N₀ ≤ k) : hilbertFun K 2 I k = hilbertFun K 2 Jsat.toIdeal k :=
      congrArg (fun W : Submodule K (homogeneousSubmodule (Fin 3) K k) ↦
          Module.finrank K (homogeneousSubmodule (Fin 3) K k ⧸ W))
        (Submodule.ext fun ⟨p, hp⟩ ↦ hN₀ k hk p hp)
    obtain ⟨ℓ, hℓ_hom, _, hℓ_reg⟩ := exists_linearForm_isSMulRegular_of_isSaturated hsat
    have hmono : Monotone (fun k ↦ hilbertFun K 2 Jsat.toIdeal k) := monotone_nat_of_le_succ fun k ↦
      by have := hilbertFun_sup_span_singleton_add Jsat.isHomogeneous hℓ_hom hℓ_reg k; omega
    let fci : Fin 2 → MvPolynomial (Fin 3) K := ![g₁, g₂]; let aci : Fin 2 → ℕ := ![a₁, a₂]
    have hle_sat : Ideal.ofList (List.ofFn fci) ≤ Jsat.toIdeal := Ideal.span_le.mpr fun _ hx ↦
      J.le_irrelevantSaturation (by rcases by simpa [fci] using hx with rfl | rfl <;> assumption)
    have hbdd : BddAbove (Set.range fun k ↦ hilbertFun K 2 Jsat.toIdeal k) := ⟨a₁ * a₂, by
      rintro _ ⟨k, rfl⟩; let k' := max k (a₁ + a₂)
      have h3 : hilbertFun K 2 (Ideal.ofList (List.ofFn fci)) k' = a₁ * a₂ := by
        simpa [aci, Fin.prod_univ_two] using
          hilbertFun_completeIntersection_codim_n_eq_prod (n := 2) (f := fci) (a := aci) hwr
            (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)
            (by simp [aci, Fin.sum_univ_two]; omega)
      exact (hmono (le_max_left k _)).trans ((hilbertFun_anti hle_sat k').trans_eq h3)⟩
    obtain ⟨N₁, hN₁⟩ :=
      Nat.sSup_mem (Set.range_nonempty fun k ↦ hilbertFun K 2 Jsat.toIdeal k) hbdd
    refine ⟨max N₀ N₁, sSup (Set.range fun k ↦ hilbertFun K 2 Jsat.toIdeal k), fun k hk ↦ ?_⟩
    rw [hhilb_eq k ((le_max_left N₀ N₁).trans hk)]
    exact le_antisymm (le_csSup hbdd ⟨k, rfl⟩) (hN₁ ▸ hmono ((le_max_right N₀ N₁).trans hk))
/-- The asymptotic (liminf) value of `hilbertFun K 2 I` for an ideal `I ⊆ K[X₀, X₁, X₂]`. -/
noncomputable def eventualHilbertFun (K : Type*) [Field K]
    (I : Ideal (MvPolynomial (Fin 3) K)) : ℕ :=
  sSup (Set.range fun k : ℕ ↦ sInf (Set.range fun m : ℕ ↦ hilbertFun K 2 I (k + m)))
/-- Definitional expansion of `eventualHilbertFun`. -/
theorem eventualHilbertFun_def (K : Type*) [Field K] (I : Ideal (MvPolynomial (Fin 3) K)) :
    eventualHilbertFun K I =
      sSup (Set.range fun k : ℕ ↦ sInf (Set.range fun m : ℕ ↦ hilbertFun K 2 I (k + m))) := rfl
/-- If `hilbertFun K 2 I k = D` for all `k ≥ N`, then `eventualHilbertFun K I = D`. -/
theorem eventualHilbertFun_eq_of_eventually_eq {K : Type*} [Field K]
    {I : Ideal (MvPolynomial (Fin 3) K)} {D : ℕ}
    (h : ∃ N : ℕ, ∀ k ≥ N, hilbertFun K 2 I k = D) : eventualHilbertFun K I = D := by
  obtain ⟨N, hN⟩ := h; rw [eventualHilbertFun_def]
  have hle (k : ℕ) : sInf (Set.range fun m : ℕ ↦ hilbertFun K 2 I (k + m)) ≤ D :=
    Nat.sInf_le ⟨N, hN (k + N) (Nat.le_add_left N k)⟩
  have hge : D ≤ sInf (Set.range fun m : ℕ ↦ hilbertFun K 2 I (N + m)) :=
    le_csInf (Set.range_nonempty _) (by rintro _ ⟨m, rfl⟩; exact (hN (N + m) (by omega)).ge)
  exact le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact hle k))
    (hge.trans (le_csSup ⟨D, by rintro _ ⟨k, rfl⟩; exact hle k⟩ ⟨N, rfl⟩))
/-- For a saturated homogeneous ideal `I` with stabilizing Hilbert function,
`eventualHilbertFun K I.toIdeal = 0 ↔ I.toIdeal = ⊤`. -/
theorem eventualHilbertFun_eq_zero_iff_eq_top_of_isSaturated {K : Type*} [Field K] [Infinite K]
    {I : HomogeneousIdeal (homogeneousSubmodule (Fin 3) K)} (hI : I.IsSaturated)
    (hstab : ∃ N D : ℕ, ∀ k ≥ N, hilbertFun K 2 I.toIdeal k = D) :
    eventualHilbertFun K I.toIdeal = 0 ↔ I.toIdeal = ⊤ := by
  refine ⟨fun h0 ↦ ?_, fun htop ↦
    eventualHilbertFun_eq_of_eventually_eq ⟨0, fun k _ ↦ by rw [htop, hilbertFun_top]⟩⟩
  obtain ⟨N, D, hND⟩ := hstab
  obtain ⟨ℓ, hℓ_hom, _, hℓ_reg⟩ := exists_linearForm_isSMulRegular_of_isSaturated hI
  have hmono : Monotone (fun k ↦ hilbertFun K 2 I.toIdeal k) := monotone_nat_of_le_succ fun k ↦
    by have := hilbertFun_sup_span_singleton_add I.isHomogeneous hℓ_hom hℓ_reg k; omega
  have hzero : hilbertFun K 2 I.toIdeal 0 = 0 := by
    have h1 := (eventualHilbertFun_eq_of_eventually_eq ⟨N, hND⟩).symm.trans h0
    have h2 : hilbertFun K 2 I.toIdeal 0 ≤ hilbertFun K 2 I.toIdeal N := hmono (Nat.zero_le N)
    have h3 := hND N le_rfl; omega
  exact Ideal.eq_top_of_isUnit_mem _ (mem_of_le_of_hilbertFun_eq (I := I.toIdeal) (J := ⊤) le_top
    (hzero.trans (hilbertFun_top K 2 0).symm) Submodule.mem_top (isHomogeneous_one (Fin 3) K))
    isUnit_one
/-- The asymptotic Jacobian degree `deg J_f` of a ternary polynomial `f ∈ K[X₀, X₁, X₂]`. -/
noncomputable def jacobianDegree {K : Type*} [Field K] (f : MvPolynomial (Fin 3) K) : ℕ :=
  eventualHilbertFun K (jacobianIdeal f)
/-- Definitional expansion of `jacobianDegree`. -/
theorem jacobianDegree_def {K : Type*} [Field K] (f : MvPolynomial (Fin 3) K) :
    jacobianDegree f = eventualHilbertFun K (jacobianIdeal f) := rfl
/-- In characteristic `0`, `hilbertFun K 2 (jacobianIdeal f)` stabilizes to `jacobianDegree f`. -/
theorem hilbertFun_jacobianIdeal_eventually_eq_jacobianDegree {K : Type*} [Field K] [CharZero K]
    {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hd : 1 ≤ d)
    (hsq : Squarefree f) :
    ∃ N : ℕ, ∀ k ≥ N, hilbertFun K 2 (jacobianIdeal f) k = jacobianDegree f := by
  obtain ⟨N, D, hND⟩ : ∃ N D : ℕ, ∀ k ≥ N, hilbertFun K 2 (jacobianIdeal f) k = D := by
    refine hilbertFun_eventually_const_of_exists_regular_pair (isHomogeneous_jacobianIdeal hf) ?_
    rcases Nat.eq_or_lt_of_le hd with rfl | hd2
    · left; obtain ⟨i, hi⟩ : ∃ i : Fin 3, pderiv i f ≠ 0 := by
        by_contra! hall; refine not_isUnit_zero (M₀ := MvPolynomial (Fin 3) K) ?_
        exact isRelPrime_pderiv_of_squarefree hf le_rfl hsq 0 fun i ↦ by rw [hall i]
      have hC := totalDegree_eq_zero_iff_eq_C.mp (hf.pderiv.totalDegree hi)
      exact Ideal.eq_top_of_isUnit_mem _ (RingTheory.derivation_mem_jacobianIdeal _ f i)
        (hC ▸ IsUnit.map C (isUnit_iff_ne_zero.mpr fun h ↦ hi (by simpa [h] using hC)))
    · right; obtain ⟨g₁, g₂, hg₁, hg₂, hh₁, hh₂, hwr⟩ := exists_coprime_pair_in_span_three
        (u := fun i ↦ pderiv i f) (fun _ ↦ hf.pderiv) (isRelPrime_pderiv_of_squarefree hf hd hsq)
      have hle : Ideal.span (Set.range fun i : Fin 3 ↦ pderiv i f) ≤ jacobianIdeal f :=
        Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ RingTheory.derivation_mem_jacobianIdeal _ f i
      exact ⟨d - 1, d - 1, by omega, by omega, g₁, g₂, hle hg₁, hle hg₂, hh₁, hh₂, hwr⟩
  exact ⟨N, fun k hk ↦ (hND k hk).trans (eventualHilbertFun_eq_of_eventually_eq ⟨N, hND⟩).symm⟩
/-- Linear coordinate changes preserve `jacobianDegree`. -/
theorem jacobianDegree_linearSubst {K : Type*} [Field K] (A : GL (Fin 3) K)
    (f : MvPolynomial (Fin 3) K) :
    jacobianDegree (linearSubst A.1 f) = jacobianDegree f := by
  simp only [jacobianDegree_def, jacobianIdeal_linearSubst, eventualHilbertFun_def,
    hilbertFun_map_linearSubst]
end Stabilization

/-! ### 3. The syzygy cross-product exact sequence and Master Identity -/

section SyzygyCrossFactor
variable {K : Type*} [Field K]
private lemma exists_pderiv_ne_zero [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f) : ∃ k : Fin 3, pderiv k f ≠ 0 := by
  by_contra! hall
  exact not_isUnit_zero (isRelPrime_pderiv_of_squarefree hf hd hsq 0 fun i ↦ by rw [hall i])
private lemma exists_coord_ne_zero {v : Fin 3 → MvPolynomial (Fin 3) K} (hv : v ≠ 0) :
    ∃ i : Fin 3, v i ≠ 0 := by by_contra! hall; exact hv (funext hall)
private lemma mul_eq_of_crossProduct_eq_zero {R : Type*} [CommRing R] {u v : Fin 3 → R}
    (h : crossProduct u v = 0) (i j : Fin 3) : u i * v j = u j * v i := by
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals first
    | linear_combination h0 | linear_combination -h0 | linear_combination h1
    | linear_combination -h1 | linear_combination h2 | linear_combination -h2
private lemma crossProduct_koszul {f : MvPolynomial (Fin 3) K}
    {u : Fin 3 → MvPolynomial (Fin 3) K} (hu : u ∈ jacobianSyzygySubmodule f) (j : Fin 3) :
    crossProduct u (koszulJacobianSyzygy f j) = u j • fun i : Fin 3 ↦ pderiv i f := by
  have hdot := mem_jacobianSyzygySubmodule_iff.mp hu; rw [Fin.sum_univ_three] at hdot
  funext i; fin_cases j <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, koszulJacobianSyzygy_zero,
      koszulJacobianSyzygy_one, koszulJacobianSyzygy_two, cross_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals first | linear_combination -hdot | linear_combination hdot | ring
private lemma sum_homComp_sub
    (M : Submodule (MvPolynomial (Fin 3) K) (Fin 3 → MvPolynomial (Fin 3) K))
    (hM : ∀ v ∈ M, ∀ n : ℕ, (fun i ↦ homogeneousComponent n (v i)) ∈ M)
    (y : M) {N : ℕ} (hN : (Finset.univ.sup fun i : Fin 3 ↦ (y.1 i).totalDegree) + 1 ≤ N) :
    y = ∑ m ∈ Finset.range N, (⟨fun i ↦ homogeneousComponent m (y.1 i), hM y.1 y.2 m⟩ : M) := by
  apply Subtype.ext; funext i; rw [Submodule.coe_sum, Finset.sum_apply]
  conv_lhs => rw [← sum_homogeneousComponent (y.1 i)]
  refine Finset.sum_subset (Finset.range_mono <| (Nat.succ_le_succ
    (Finset.le_sup (f := fun j : Fin 3 ↦ (y.1 j).totalDegree) (Finset.mem_univ i))).trans hN)
    fun m _ hm ↦ homogeneousComponent_eq_zero _ _
      (by simp only [Finset.mem_range, not_lt] at hm; omega)
private lemma crossProduct_mul_eq_of_dot_zero {R : Type*} [CommRing R] {u v w : Fin 3 → R}
    (hu : ∑ k : Fin 3, u k * w k = 0) (hv : ∑ k : Fin 3, v k * w k = 0) (i j : Fin 3) :
    crossProduct u v i * w j = crossProduct u v j * w i := by
  rw [Fin.sum_univ_three] at hu hv
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals first
    | linear_combination v 2 * hu - u 2 * hv | linear_combination -(v 2 * hu) + u 2 * hv
    | linear_combination v 1 * hu - u 1 * hv | linear_combination -(v 1 * hu) + u 1 * hv
    | linear_combination v 0 * hu - u 0 * hv | linear_combination -(v 0 * hu) + u 0 * hv
/-- For reduced homogeneous `f` (`d ≥ 1`, `CharZero K`) and `ρ₁, σ ∈ AR(f)`, `crossProduct ρ₁ σ`
is a unique polynomial multiple of `∇f`. -/
theorem existsUnique_crossProduct_eq_smul_pderiv [CharZero K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygySubmodule f)
    (σ : jacobianSyzygySubmodule f) :
    ∃! q : MvPolynomial (Fin 3) K, crossProduct ρ₁ σ.1 = q • fun i : Fin 3 ↦ pderiv i f := by
  obtain ⟨k₀, hk₀⟩ := exists_pderiv_ne_zero hf hd hsq
  have hprop (i j : Fin 3) :
      crossProduct ρ₁ σ.1 i * pderiv j f = crossProduct ρ₁ σ.1 j * pderiv i f :=
    crossProduct_mul_eq_of_dot_zero (mem_jacobianSyzygySubmodule_iff.mp hρ₁)
      (mem_jacobianSyzygySubmodule_iff.mp σ.2) i j
  obtain ⟨q, hq⟩ : pderiv k₀ f ∣ crossProduct ρ₁ σ.1 k₀ :=
    dvd_of_forall_dvd_mul_relPrime (isRelPrime_pderiv_of_squarefree hf hd hsq) hk₀ fun j ↦
      ⟨crossProduct ρ₁ σ.1 j, by rw [hprop k₀ j, mul_comm]⟩
  refine ⟨q, funext fun i ↦ mul_right_cancel₀ hk₀ ?_, fun q' hq' ↦ mul_right_cancel₀ hk₀ ?_⟩
  · rw [hprop i k₀, hq]; simp [smul_eq_mul]; ring
  · have hi : crossProduct ρ₁ σ.1 k₀ = q' * pderiv k₀ f :=
    congrFun hq' k₀; linear_combination hq - hi
/-- The `S`-linear cross-product factor map `AR(f) → S` with `crossProduct ρ₁ σ = q • ∇f`. -/
noncomputable def syzygyCrossFactorMap [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f)) :
    jacobianSyzygySubmodule f →ₗ[MvPolynomial (Fin 3) K] MvPolynomial (Fin 3) K where
  toFun σ := (existsUnique_crossProduct_eq_smul_pderiv hf hd hsq
    (mem_jacobianSyzygyPiece_iff.mp hρ₁).2 σ).choose
  map_add' σ τ :=
    let h :=
      existsUnique_crossProduct_eq_smul_pderiv hf hd hsq (mem_jacobianSyzygyPiece_iff.mp hρ₁).2
    ((h (σ + τ)).choose_spec.2 _ (by
      change crossProduct ρ₁ (σ.1 + τ.1) = _; rw [map_add, add_smul]
      exact congrArg₂ (· + ·) (h σ).choose_spec.1 (h τ).choose_spec.1)).symm
  map_smul' c σ :=
    let h :=
      existsUnique_crossProduct_eq_smul_pderiv hf hd hsq (mem_jacobianSyzygyPiece_iff.mp hρ₁).2
    ((h (c • σ)).choose_spec.2 _ (by
      change crossProduct ρ₁ (c • σ.1) = _
      rw [map_smul, RingHom.id_apply, smul_eq_mul, mul_smul]
      exact congrArg (c • ·) (h σ).choose_spec.1)).symm
/-- Defining cross-product equation of `syzygyCrossFactorMap`. -/
theorem crossProduct_eq_syzygyCrossFactorMap_smul_pderiv [CharZero K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f))
    (σ : jacobianSyzygySubmodule f) :
    crossProduct ρ₁ σ.1 = syzygyCrossFactorMap hf hd hsq hρ₁ σ • fun i : Fin 3 ↦ pderiv i f :=
  Exists.choose_spec (existsUnique_crossProduct_eq_smul_pderiv hf hd hsq
    (mem_jacobianSyzygyPiece_iff.mp hρ₁).2 σ) |>.1
private lemma scf_eq [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d)
    (hd : 1 ≤ d) (hsq : Squarefree f) {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K}
    (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f)) {σ : jacobianSyzygySubmodule f}
    {q : MvPolynomial (Fin 3) K} (hq : crossProduct ρ₁ σ.1 = q • fun i : Fin 3 ↦ pderiv i f) :
    syzygyCrossFactorMap hf hd hsq hρ₁ σ = q :=
  ((existsUnique_crossProduct_eq_smul_pderiv hf hd hsq
    (mem_jacobianSyzygyPiece_iff.mp hρ₁).2 σ).choose_spec.2 q hq).symm
/-- The kernel of `syzygyCrossFactorMap` for a nonzero minimal syzygy `ρ₁`. -/
theorem ker_syzygyCrossFactorMap [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f))
    (hρ₁0 : ρ₁ ≠ 0) :
    LinearMap.ker (syzygyCrossFactorMap hf hd hsq hρ₁) =
      Submodule.span (MvPolynomial (Fin 3) K)
        {(⟨ρ₁, (mem_jacobianSyzygyPiece_iff.mp hρ₁).2⟩ : jacobianSyzygySubmodule f)} := by
  refine le_antisymm (fun σ hσ ↦ ?_) (Submodule.span_le.mpr fun _ h ↦ ?_)
  · have hpair := mul_eq_of_crossProduct_eq_zero (by
      rw [crossProduct_eq_syzygyCrossFactorMap_smul_pderiv hf hd hsq hρ₁ σ,
        LinearMap.mem_ker.mp hσ, zero_smul])
    obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hρ₁0
    obtain ⟨c, hc⟩ : ρ₁ i₀ ∣ σ.1 i₀ :=
      dvd_of_forall_dvd_mul_relPrime (isRelPrime_of_mem_jacobianSyzygyPiece_mdr hρ₁ hρ₁0) hi₀
        fun j ↦ ⟨σ.1 j, by rw [mul_comm, ← hpair i₀ j]⟩
    refine Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext <| funext fun j ↦ mul_left_cancel₀ hi₀
      (show ρ₁ i₀ * (c * ρ₁ j) = ρ₁ i₀ * σ.1 j by rw [← hpair j i₀, hc]; ring)⟩
  · rw [Set.mem_singleton_iff.mp h, SetLike.mem_coe, LinearMap.mem_ker]
    exact scf_eq hf hd hsq hρ₁ (by rw [cross_self, zero_smul])
/-- The ideal `I_{ρ₁}(f) := range(syzygyCrossFactorMap)` attached to a minimal syzygy `ρ₁`. -/
noncomputable def syzygyFactorIdeal [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f)) :
    Ideal (MvPolynomial (Fin 3) K) := LinearMap.range (syzygyCrossFactorMap hf hd hsq hρ₁)
/-- Definitional expansion of `syzygyFactorIdeal`. -/
theorem syzygyFactorIdeal_def [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f)) :
    syzygyFactorIdeal hf hd hsq hρ₁ = LinearMap.range (syzygyCrossFactorMap hf hd hsq hρ₁) := rfl
private lemma scf_piece_deg [CharZero K] {d m : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f))
    {σ : Fin 3 → MvPolynomial (Fin 3) K} (hσ : σ ∈ jacobianSyzygyPiece f m) :
    (m + mdr f < d - 1 →
      syzygyCrossFactorMap hf hd hsq hρ₁ ⟨σ, (mem_jacobianSyzygyPiece_iff.mp hσ).2⟩ = 0) ∧
    (d - 1 ≤ m + mdr f →
      (syzygyCrossFactorMap hf hd hsq hρ₁
        ⟨σ, (mem_jacobianSyzygyPiece_iff.mp hσ).2⟩).IsHomogeneous (m + mdr f - (d - 1))) := by
  set q := syzygyCrossFactorMap hf hd hsq hρ₁ ⟨σ, (mem_jacobianSyzygyPiece_iff.mp hσ).2⟩
  obtain ⟨k₀, hk₀⟩ := exists_pderiv_ne_zero hf hd hsq
  have hcr_hom : (crossProduct ρ₁ σ k₀).IsHomogeneous (mdr f + m) := by
    have hρ := (mem_jacobianSyzygyPiece_iff.mp hρ₁).1
    have hσ' := (mem_jacobianSyzygyPiece_iff.mp hσ).1
    fin_cases k₀ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> exact ((hρ _).mul (hσ' _)).sub ((hρ _).mul (hσ' _))
  have hqmul : q * pderiv k₀ f = crossProduct ρ₁ σ k₀ := by
    simpa [q, Pi.smul_apply, smul_eq_mul] using
      (congrFun (crossProduct_eq_syzygyCrossFactorMap_smul_pderiv hf hd hsq hρ₁
        ⟨σ, (mem_jacobianSyzygyPiece_iff.mp hσ).2⟩) k₀).symm
  have hdeg (hq0 : q ≠ 0) : q.totalDegree + (d - 1) = mdr f + m := by
    have h := congrArg totalDegree hqmul
    rwa [totalDegree_mul_of_isDomain hq0 hk₀, hf.pderiv.totalDegree hk₀,
      hcr_hom.totalDegree (hqmul ▸ mul_ne_zero hq0 hk₀)] at h
  refine ⟨fun hlt ↦ by_contra fun hq0 ↦ by have := hdeg hq0; omega, fun hge ↦ ?_⟩
  by_cases hq0 : q = 0
  · rw [hq0]; exact isHomogeneous_zero _ _ _
  · have hqhom := (hqmul.symm ▸ hcr_hom).of_mul_left hk₀
    have := hdeg hq0; rwa [show q.totalDegree = m + mdr f - (d - 1) by omega] at hqhom
private lemma homComp_scf [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f))
    (σ : jacobianSyzygySubmodule f) (r : ℕ) :
    homogeneousComponent r (syzygyCrossFactorMap hf hd hsq hρ₁ σ) =
      syzygyCrossFactorMap hf hd hsq hρ₁
        ⟨fun i ↦ homogeneousComponent (r + (d - 1) - mdr f) (σ.1 i),
          (mem_jacobianSyzygyPiece_iff.mp
            (homogeneousComponent_mem_jacobianSyzygyPiece hf σ.2 (r + (d - 1) - mdr f))).2⟩ := by
  have hmdr_le : mdr f ≤ d - 1 := mdr_le_pred hf hsq.ne_zero
  let M₀ := max ((Finset.univ.sup fun i : Fin 3 ↦ (σ.1 i).totalDegree) + 1)
    (r + (d - 1) - mdr f + 1)
  conv_lhs => rw [sum_homComp_sub (jacobianSyzygySubmodule f)
    (fun v hv n ↦ (mem_jacobianSyzygyPiece_iff.mp
      (homogeneousComponent_mem_jacobianSyzygyPiece hf hv n)).2) σ (N := M₀) (le_max_left _ _),
    map_sum, map_sum]
  rw [Finset.sum_eq_single (r + (d - 1) - mdr f)]
  · have hhom := (scf_piece_deg hf hd hsq hρ₁
      (homogeneousComponent_mem_jacobianSyzygyPiece hf σ.2 (r + (d - 1) - mdr f))).2 (by omega)
    rw [show r + (d - 1) - mdr f + mdr f - (d - 1) = r by omega] at hhom
    exact homogeneousComponent_eq_self hhom
  · intro m _ hne
    have hp := scf_piece_deg hf hd hsq hρ₁ (homogeneousComponent_mem_jacobianSyzygyPiece hf σ.2 m)
    by_cases hlt : m + mdr f < d - 1
    · rw [hp.1 hlt, map_zero]
    · rw [homogeneousComponent_of_mem (hp.2 (by omega)), ite_eq_right_iff.mpr (by omega)]
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))).elim
/-- The cross-product factor ideal `syzygyFactorIdeal` is homogeneous. -/
theorem isHomogeneous_syzygyFactorIdeal [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f)) :
    (syzygyFactorIdeal hf hd hsq hρ₁).IsHomogeneous (homogeneousSubmodule (Fin 3) K) := by
  intro r p ⟨σ, hσ⟩
  change (decomposition.decompose' p r : MvPolynomial (Fin 3) K) ∈ syzygyFactorIdeal hf hd hsq hρ₁
  rw [syzygyFactorIdeal_def, decomposition.decompose'_apply, ← hσ, homComp_scf]; exact ⟨_, rfl⟩
/-- The cross-product factor ideal `syzygyFactorIdeal` is saturated. -/
theorem isSaturated_syzygyFactorIdeal [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f))
    (hρ₁0 : ρ₁ ≠ 0) :
    HomogeneousIdeal.IsSaturated
      (⟨syzygyFactorIdeal hf hd hsq hρ₁, isHomogeneous_syzygyFactorIdeal hf hd hsq hρ₁⟩ :
        HomogeneousIdeal (homogeneousSubmodule (Fin 3) K)) := by
  rw [HomogeneousIdeal.isSaturated_iff]; intro p hp; let S := MvPolynomial (Fin 3) K
  let α : (Fin 1 → S) →ₗ[S] jacobianSyzygySubmodule f :=
    { toFun := fun c ↦ c 0 • ⟨ρ₁, (mem_jacobianSyzygyPiece_iff.mp hρ₁).2⟩
      map_add' := fun _ _ ↦ by simp [add_smul], map_smul' := fun _ _ ↦ by simp [smul_smul] }
  have hα_inj : Function.Injective α := fun c₁ c₂ hc ↦ funext fun j ↦ by
    fin_cases j; obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hρ₁0
    exact mul_right_cancel₀ hi₀ (by simpa [α] using congrFun (congrArg Subtype.val hc) i₀)
  have hex : Function.Exact α (syzygyCrossFactorMap hf hd hsq hρ₁) := by
    rw [LinearMap.exact_iff, ker_syzygyCrossFactorMap hf hd hsq hρ₁ hρ₁0]
    ext σ; simp only [Submodule.mem_span_singleton, LinearMap.mem_range]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun _ ↦ c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨c 0, hc⟩⟩
  have hMsat (N : ℕ) (v : Fin 3 → S) (hv : (X 0 ^ N : S) • v ∈ jacobianSyzygySubmodule f) :
      v ∈ jacobianSyzygySubmodule f := by
    rw [mem_jacobianSyzygySubmodule_iff] at hv ⊢
    exact (mul_eq_zero.mp (by rw [Finset.mul_sum]; simpa [Pi.smul_apply, smul_eq_mul, mul_assoc]
      using hv)).resolve_left (pow_ne_zero N (X_ne_zero 0))
  exact mem_range_of_pow_X_mul_mem_range (jacobianSyzygySubmodule f) hMsat α hα_inj
    (syzygyCrossFactorMap hf hd hsq hρ₁) hex (N := 1) fun i ↦ by
      rw [pow_one]
      exact hp (X i) (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (isHomogeneous_X K i))
/-- Every entry `ρ₁ j` (`j : Fin 3`) of `ρ₁` lies in `syzygyFactorIdeal`. -/
theorem apply_mem_syzygyFactorIdeal [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f)) (j : Fin 3) :
    ρ₁ j ∈ syzygyFactorIdeal hf hd hsq hρ₁ :=
  ⟨⟨koszulJacobianSyzygy f j, koszulJacobianSyzygy_mem f j⟩,
    scf_eq hf hd hsq hρ₁ (crossProduct_koszul (mem_jacobianSyzygyPiece_iff.mp hρ₁).2 j)⟩
private lemma two_mul_finrank_hom3 (k : ℕ) :
    2 * Module.finrank K (homogeneousSubmodule (Fin 3) K k) = (k + 2) * (k + 1) := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq, show 3 + k - 1 = k + 2 by omega, Nat.choose_symm_add,
    Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega]
  exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self (k + 1)).two_dvd)
private lemma finrank_syzPiece_exact {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (m : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin 3) K (m + (d - 1))) +
        Module.finrank K (jacobianSyzygyPiece f m) =
      3 * Module.finrank K (homogeneousSubmodule (Fin 3) K m) +
        hilbertFun K 2 (jacobianIdeal f) (m + (d - 1)) := by
  let S_m := homogeneousSubmodule (Fin 3) K m
  let S_md := homogeneousSubmodule (Fin 3) K (m + (d - 1))
  let φ : (Fin 3 → S_m) →ₗ[K] S_md :=
    { toFun := fun g ↦ ⟨∑ i : Fin 3, (g i).1 * pderiv i f,
        IsHomogeneous.sum _ _ _ fun i _ ↦ (g i).2.mul hf.pderiv⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ Subtype.ext <| by
        simp only [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul, smul_eq_C_mul,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K (jacobianSyzygyPiece f m) :=
    LinearEquiv.finrank_eq
      { toFun := fun g ↦ ⟨fun i ↦ (g.1 i).1,
          mem_jacobianSyzygyPiece_iff.mpr ⟨fun i ↦ (g.1 i).2, congrArg Subtype.val g.2⟩⟩
        invFun := fun g ↦ ⟨fun i ↦ ⟨g.1 i, (mem_jacobianSyzygyPiece_iff.mp g.2).1 i⟩,
          Subtype.ext (mem_jacobianSyzygyPiece_iff.mp g.2).2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hrange : LinearMap.range φ = ((jacobianIdeal f).restrictScalars K).comap S_md.subtype := by
    ext ⟨p, hp⟩; refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hpJ ↦ ?_⟩
    · change p ∈ jacobianIdeal f; rw [← range_jacobianLinearMap]
      exact ⟨fun i ↦ (g i).1, (jacobianLinearMap_apply f _).trans (Subtype.ext_iff.mp hg)⟩
    · obtain ⟨g, hg⟩ : p ∈ LinearMap.range (jacobianLinearMap f) := by rwa [range_jacobianLinearMap]
      refine ⟨fun i ↦ ⟨homogeneousComponent m (g i), homogeneousComponent_isHomogeneous m (g i)⟩,
        Subtype.ext ?_⟩
      change ∑ i : Fin 3, homogeneousComponent m (g i) * pderiv i f = p
      rw [← homogeneousComponent_eq_self hp, ← hg, jacobianLinearMap_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hf.pderiv.homogeneousComponent_mul_right,
          ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left _ _)).elim), Nat.add_sub_cancel]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, hrange, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hrn
  have hq := Submodule.finrank_quotient_add_finrank
    (((jacobianIdeal f).restrictScalars K).comap S_md.subtype)
  change hilbertFun K 2 (jacobianIdeal f) (m + (d - 1)) + _ = Module.finrank K S_md at hq
  change _ + Module.finrank K (jacobianSyzygyPiece f m) = 3 * Module.finrank K S_m at hrn
  dsimp only [S_m, S_md] at hrn hq; omega
private lemma hilbertFun_J_add_fac [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f))
    (hρ₁0 : ρ₁ ≠ 0) {m : ℕ} (hm : d - 1 ≤ m) :
    hilbertFun K 2 (jacobianIdeal f) (m + (d - 1)) +
        hilbertFun K 2 (syzygyFactorIdeal hf hd hsq hρ₁) (m + mdr f - (d - 1)) =
      (d - 1) ^ 2 - mdr f * (d - 1 - mdr f) := by
  have hmdr_le : mdr f ≤ d - 1 := mdr_le_pred hf hsq.ne_zero
  let S_r := homogeneousSubmodule (Fin 3) K (m + mdr f - (d - 1))
  let ψ : jacobianSyzygyPiece f m →ₗ[K] S_r :=
    { toFun := fun σ ↦ ⟨syzygyCrossFactorMap hf hd hsq hρ₁
          ⟨σ.1, (mem_jacobianSyzygyPiece_iff.mp σ.2).2⟩,
        (scf_piece_deg hf hd hsq hρ₁ σ.2).2 (by omega)⟩
      map_add' := fun σ τ ↦ Subtype.ext <|
        LinearMap.map_add (syzygyCrossFactorMap hf hd hsq hρ₁) ⟨σ.1, _⟩ ⟨τ.1, _⟩
      map_smul' := fun c σ ↦ Subtype.ext <| by
        have h1 : (⟨(c • σ).1, (mem_jacobianSyzygyPiece_iff.mp (c • σ).2).2⟩ :
            jacobianSyzygySubmodule f) =
            (C c : MvPolynomial (Fin 3) K) • ⟨σ.1, (mem_jacobianSyzygyPiece_iff.mp σ.2).2⟩ :=
          Subtype.ext <| funext fun i ↦ smul_eq_C_mul (σ.1 i) c
        change syzygyCrossFactorMap hf hd hsq hρ₁ ⟨(c • σ).1, _⟩ = c • _
        rw [h1, LinearMap.map_smul, smul_eq_mul, smul_eq_C_mul] }
  have hker_ψ : Module.finrank K (LinearMap.ker ψ) =
      Module.finrank K (homogeneousSubmodule (Fin 3) K (m - mdr f)) := by
    let ι : homogeneousSubmodule (Fin 3) K (m - mdr f) →ₗ[K] LinearMap.ker ψ :=
      { toFun := fun c ↦ ⟨⟨c.1 • ρ₁, mem_jacobianSyzygyPiece_iff.mpr
            ⟨fun i ↦ by
              simpa [Nat.sub_add_cancel (hmdr_le.trans hm)] using
                c.2.mul ((mem_jacobianSyzygyPiece_iff.mp hρ₁).1 i),
            Submodule.smul_mem _ c.1 (mem_jacobianSyzygyPiece_iff.mp hρ₁).2⟩⟩,
          Subtype.ext <| by
            change syzygyCrossFactorMap hf hd hsq hρ₁
              (c.1 • ⟨ρ₁, (mem_jacobianSyzygyPiece_iff.mp hρ₁).2⟩) = 0
            rw [LinearMap.map_smul, scf_eq hf hd hsq hρ₁ (by rw [cross_self, zero_smul]),
              smul_zero]⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (add_smul _ _ _))
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext <| funext fun _ ↦ by
          simp [smul_eq_C_mul, mul_assoc]) }
    obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero hρ₁0
    refine (LinearEquiv.ofBijective ι ⟨fun c₁ c₂ h ↦ Subtype.ext <| mul_right_cancel₀ hi₀
      (by simpa [ι] using congrFun (congrArg (fun x ↦ x.1.1) h) i₀), fun ⟨⟨σ, hσ⟩, hker⟩ ↦ ?_⟩)
      |>.symm.finrank_eq
    have hmem_ker : (⟨σ, (mem_jacobianSyzygyPiece_iff.mp hσ).2⟩ : jacobianSyzygySubmodule f) ∈
        LinearMap.ker (syzygyCrossFactorMap hf hd hsq hρ₁) := congrArg Subtype.val hker
    rw [ker_syzygyCrossFactorMap hf hd hsq hρ₁ hρ₁0] at hmem_ker
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_ker
    have hc' : c • ρ₁ = σ := congrArg Subtype.val hc
    refine ⟨⟨c, ?_⟩, Subtype.ext (Subtype.ext hc')⟩
    by_cases hc0 : c = 0
    · rw [hc0]; exact isHomogeneous_zero _ _ _
    · have heq : c * ρ₁ i₀ = σ i₀ := congrFun hc' i₀
      have hhom := (heq.symm ▸ (mem_jacobianSyzygyPiece_iff.mp hσ).1 i₀).of_mul_left hi₀
      have hdeg := congrArg totalDegree heq
      rw [totalDegree_mul_of_isDomain hc0 hi₀,
        ((mem_jacobianSyzygyPiece_iff.mp hρ₁).1 i₀).totalDegree hi₀,
        ((mem_jacobianSyzygyPiece_iff.mp hσ).1 i₀).totalDegree (heq ▸ mul_ne_zero hc0 hi₀)] at hdeg
      rwa [show c.totalDegree = m - mdr f by omega] at hhom
  have hrange_ψ : LinearMap.range ψ =
      ((syzygyFactorIdeal hf hd hsq hρ₁).restrictScalars K).comap S_r.subtype := by
    ext ⟨q, hq⟩; refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨⟨σ.1, (mem_jacobianSyzygyPiece_iff.mp σ.2).2⟩,
      Subtype.ext_iff.mp hσ⟩, fun ⟨σ, hσ⟩ ↦ ?_⟩
    have hq' := congrArg (homogeneousComponent (m + mdr f - (d - 1))) hσ
    rw [Submodule.coe_subtype, homogeneousComponent_eq_self hq, homComp_scf,
      show m + mdr f - (d - 1) + (d - 1) - mdr f = m by omega] at hq'
    exact ⟨⟨_, homogeneousComponent_mem_jacobianSyzygyPiece hf σ.2 m⟩, Subtype.ext hq'⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ; rw [hker_ψ, hrange_ψ] at hrn
  have hq := Submodule.finrank_quotient_add_finrank
    (((syzygyFactorIdeal hf hd hsq hρ₁).restrictScalars K).comap S_r.subtype)
  change hilbertFun K 2 (syzygyFactorIdeal hf hd hsq hρ₁) (m + mdr f - (d - 1)) + _ =
    Module.finrank K S_r at hq
  dsimp only [S_r] at hrn hq; have hex := finrank_syzPiece_exact (K := K) hf m
  have hH1 := two_mul_finrank_hom3 (K := K) (m + (d - 1))
  have hH2 := two_mul_finrank_hom3 (K := K) m; have hH3 := two_mul_finrank_hom3 (K := K) (m - mdr f)
  have hH4 := two_mul_finrank_hom3 (K := K) (m + mdr f - (d - 1))
  have hbound : mdr f * (d - 1 - mdr f) ≤ (d - 1) ^ 2 :=
    sq (d - 1) ▸ Nat.mul_le_mul hmdr_le (Nat.sub_le (d - 1) (mdr f))
  have hdm : mdr f ≤ m := hmdr_le.trans hm
  have hme : d - 1 ≤ m + mdr f := hm.trans (Nat.le_add_right _ _)
  zify [hmdr_le, hm, hdm, hme, hbound] at hH1 hH2 hH3 hH4 hrn hq hex ⊢; nlinarith
private lemma hilbertFun_fac_ev_eq [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f))
    (hρ₁0 : ρ₁ ≠ 0) :
    ∃ N : ℕ, ∀ r ≥ N, hilbertFun K 2 (syzygyFactorIdeal hf hd hsq hρ₁) r =
      ((d - 1) ^ 2 - mdr f * (d - 1 - mdr f)) - jacobianDegree f := by
  have hmdr_le : mdr f ≤ d - 1 := mdr_le_pred hf hsq.ne_zero
  obtain ⟨N, hN⟩ := hilbertFun_jacobianIdeal_eventually_eq_jacobianDegree hf hd hsq
  refine ⟨max N (mdr f), fun r hr ↦ ?_⟩
  have h := hilbertFun_J_add_fac hf hd hsq hρ₁ hρ₁0 (m := r + (d - 1) - mdr f) (by omega)
  rw [show r + (d - 1) - mdr f + mdr f - (d - 1) = r by omega,
    hN (r + (d - 1) - mdr f + (d - 1)) (by omega)] at h; omega
/-- **Master Identity**: `jacobianDegree f + eventualHilbertFun K (syzygyFactorIdeal ...) =
(d - 1)^2 - mdr f * (d - 1 - mdr f)`. -/
theorem jacobianDegree_add_eventualHilbertFun_syzygyFactorIdeal [CharZero K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {ρ₁ : Fin 3 → MvPolynomial (Fin 3) K} (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f (mdr f))
    (hρ₁0 : ρ₁ ≠ 0) :
    jacobianDegree f + eventualHilbertFun K (syzygyFactorIdeal hf hd hsq hρ₁) =
      (d - 1) ^ 2 - mdr f * (d - 1 - mdr f) := by
  rw [eventualHilbertFun_eq_of_eventually_eq (hilbertFun_fac_ev_eq hf hd hsq hρ₁ hρ₁0)]
  obtain ⟨N, hN⟩ := hilbertFun_jacobianIdeal_eventually_eq_jacobianDegree hf hd hsq
  have h := hilbertFun_J_add_fac hf hd hsq hρ₁ hρ₁0 (m := N + (d - 1)) (by omega)
  rw [hN (N + (d - 1) + (d - 1)) (by omega)] at h; omega
/-- **du Plessis--Wall upper bound**: `jacobianDegree f ≤ (d - 1)^2 - mdr f * (d - 1 - mdr f)`. -/
theorem jacobianDegree_le_duPlessisWall [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f) :
    jacobianDegree f ≤ (d - 1) ^ 2 - mdr f * (d - 1 - mdr f) := by
  obtain ⟨ρ₁, hρ₁, hρ₁0⟩ := exists_ne_zero_mem_jacobianSyzygyPiece_mdr hf hsq.ne_zero
  have := jacobianDegree_add_eventualHilbertFun_syzygyFactorIdeal hf hd hsq hρ₁ hρ₁0; omega
private lemma exists_crossProduct_of_jdeg_eq [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    (heq : (d - 1) ^ 2 - mdr f * (d - 1 - mdr f) = jacobianDegree f) :
    ∃ ρ₁ ∈ jacobianSyzygyPiece f (mdr f), ∃ ρ₂ ∈ jacobianSyzygyPiece f (d - 1 - mdr f),
      crossProduct ρ₁ ρ₂ =
        (C 1 : MvPolynomial (Fin 3) K) • fun i : Fin 3 ↦ pderiv i f := by
  obtain ⟨ρ₁, hρ₁, hρ₁0⟩ := exists_ne_zero_mem_jacobianSyzygyPiece_mdr hf hsq.ne_zero
  have hmaster := jacobianDegree_add_eventualHilbertFun_syzygyFactorIdeal hf hd hsq hρ₁ hρ₁0
  obtain ⟨N, hN⟩ := hilbertFun_fac_ev_eq hf hd hsq hρ₁ hρ₁0
  have htop : syzygyFactorIdeal hf hd hsq hρ₁ = ⊤ :=
    (eventualHilbertFun_eq_zero_iff_eq_top_of_isSaturated
      (I := ⟨syzygyFactorIdeal hf hd hsq hρ₁, isHomogeneous_syzygyFactorIdeal hf hd hsq hρ₁⟩)
      (isSaturated_syzygyFactorIdeal hf hd hsq hρ₁ hρ₁0) ⟨N, _, hN⟩).mp (by
        change eventualHilbertFun K (syzygyFactorIdeal hf hd hsq hρ₁) = 0; omega)
  obtain ⟨σ, hσ⟩ : (1 : MvPolynomial (Fin 3) K) ∈ syzygyFactorIdeal hf hd hsq hρ₁ :=
    htop ▸ Submodule.mem_top
  let ρ₂ : Fin 3 → MvPolynomial (Fin 3) K := fun i ↦ homogeneousComponent (d - 1 - mdr f) (σ.1 i)
  have hρ₂ := homogeneousComponent_mem_jacobianSyzygyPiece hf σ.2 (d - 1 - mdr f)
  let σ' : jacobianSyzygySubmodule f := ⟨ρ₂, (mem_jacobianSyzygyPiece_iff.mp hρ₂).2⟩
  have hσ_hom : syzygyCrossFactorMap hf hd hsq hρ₁ σ' = 1 := by
    have h0 := congrArg (homogeneousComponent 0) hσ
    rwa [homogeneousComponent_eq_self (isHomogeneous_one (Fin 3) K), homComp_scf, zero_add] at h0
  exact ⟨ρ₁, hρ₁, ρ₂, hρ₂, by
    rw [map_one, ← hσ_hom]; exact crossProduct_eq_syzygyCrossFactorMap_smul_pderiv hf hd hsq hρ₁ σ'⟩
/-- **Sufficiency of the du Plessis--Wall equality**: equality implies `IsFreePlaneCurve d f` and
`2 * mdr f ≤ d - 1`. -/
theorem isFreePlaneCurve_and_two_mul_mdr_le_of_jacobianDegree_eq [CharZero K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    (heq : (d - 1) ^ 2 - mdr f * (d - 1 - mdr f) = jacobianDegree f) :
    IsFreePlaneCurve d f ∧ 2 * mdr f ≤ d - 1 := by
  obtain ⟨ρ₁, _, ρ₂, hρ₂, hcross⟩ := exists_crossProduct_of_jdeg_eq hf hd hsq heq
  refine ⟨isFreePlaneCurve_of_crossProduct_eq hf hd hsq one_ne_zero hcross, ?_⟩
  have hρ₂0 : ρ₂ ≠ 0 := fun h0 ↦ by
    obtain ⟨k₀, hk₀⟩ := exists_pderiv_ne_zero hf hd hsq
    have hcr0 : crossProduct ρ₁ ρ₂ = 0 := by rw [h0, map_zero]
    exact hk₀ (by simpa [h0, map_one] using (congrFun (hcr0.symm.trans hcross) k₀).symm)
  have := mdr_le_of_ne_zero hρ₂ hρ₂0; have := mdr_le_pred hf hsq.ne_zero; omega
end SyzygyCrossFactor

/-! ### 4. Freeness implies graded-free `AR(f)` of rank 2 -/
section GradedFreeSyzygy
variable {K : Type*} [Field K]
private lemma X2_dvd_of_X0_mul {p q : MvPolynomial (Fin 3) K} (h : X 0 * p = X 2 * q) :
    ∃ r : MvPolynomial (Fin 3) K, p = X 2 * r := by
  have hreg := isSMulRegular_quotient_span_X_image (R := K) ({2} : Set (Fin 3)) (i := 0) (by simp)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, Set.image_singleton] at hreg
  exact Ideal.mem_span_singleton.mp
    (hreg p <| by rw [smul_eq_mul, h, Ideal.mem_span_singleton]; exact dvd_mul_right _ _)
private lemma mem_X2_X0_of_X1_mul {p q r : MvPolynomial (Fin 3) K}
    (h : X 1 * p = X 2 * q + X 0 * r) : ∃ a b : MvPolynomial (Fin 3) K, p = X 2 * a + X 0 * b := by
  have hreg :=
    isSMulRegular_quotient_span_X_image (R := K) ({2, 0} : Set (Fin 3)) (i := 1) (by decide)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, Set.image_pair] at hreg
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp (hreg p <| by
    rw [smul_eq_mul, h]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
  exact ⟨a, b, by linear_combination hab.symm⟩
private lemma reg_seq_on_AR {f : MvPolynomial (Fin 3) K}
    (hX2 : IsSMulRegular (MvPolynomial (Fin 3) K ⧸ jacobianIdeal f)
      (X 2 : MvPolynomial (Fin 3) K)) :
    (∀ u v, u ∈ jacobianSyzygySubmodule f → v ∈ jacobianSyzygySubmodule f →
      (X 0 : MvPolynomial (Fin 3) K) • u = (X 2 : MvPolynomial (Fin 3) K) • v →
      ∃ w ∈ jacobianSyzygySubmodule f, u = (X 2 : MvPolynomial (Fin 3) K) • w) ∧
    (∀ u v w, u ∈ jacobianSyzygySubmodule f → v ∈ jacobianSyzygySubmodule f →
      w ∈ jacobianSyzygySubmodule f → (X 1 : MvPolynomial (Fin 3) K) • u =
        (X 2 : MvPolynomial (Fin 3) K) • v + (X 0 : MvPolynomial (Fin 3) K) • w →
      ∃ p ∈ jacobianSyzygySubmodule f, ∃ q ∈ jacobianSyzygySubmodule f,
        u = (X 2 : MvPolynomial (Fin 3) K) • p + (X 0 : MvPolynomial (Fin 3) K) • q) := by
  let S := MvPolynomial (Fin 3) K
  have hsat2 (u : Fin 3 → S) (hu : (X 2 : S) • u ∈ jacobianSyzygySubmodule f) :
      u ∈ jacobianSyzygySubmodule f := by
    rw [mem_jacobianSyzygySubmodule_iff] at hu ⊢
    exact (mul_eq_zero.mp (by rw [Finset.mul_sum]; simpa [smul_eq_mul, mul_assoc]
      using hu)).resolve_left (X_ne_zero 2)
  refine ⟨fun u _ hu _ h02 ↦ ?_, fun u _ _ hu _ _ h120 ↦ ?_⟩
  · choose w hw using fun i : Fin 3 ↦ X2_dvd_of_X0_mul (congrFun h02 i)
    have huw : u = (X 2 : S) • w := funext hw; exact ⟨w, hsat2 w (huw ▸ hu), huw⟩
  · choose p₀ q₀ hpq using fun i : Fin 3 ↦ mem_X2_X0_of_X1_mul (congrFun h120 i)
    have hu_eq : u = (X 2 : S) • p₀ + (X 0 : S) • q₀ := funext hpq
    obtain ⟨r, hr⟩ := X2_dvd_of_X0_mul (show X 0 * jacobianLinearMap f q₀ =
        X 2 * (-jacobianLinearMap f p₀) by
      have h0 : jacobianLinearMap f u = 0 := hu
      rw [hu_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
      linear_combination h0)
    obtain ⟨q', hq'⟩ : r ∈ LinearMap.range (jacobianLinearMap f) := by
      rw [range_jacobianLinearMap]
      exact (isSMulRegular_quotient_iff_mem_of_smul_mem (jacobianIdeal f) (X 2)).mp hX2 r <| by
        rw [smul_eq_mul, ← hr, ← range_jacobianLinearMap]; exact ⟨q₀, rfl⟩
    let q := q₀ - (X 2 : S) • q'; let p := p₀ + (X 0 : S) • q'
    have hq_mem : q ∈ jacobianSyzygySubmodule f := by
      rw [jacobianSyzygySubmodule_def, LinearMap.mem_ker, map_sub, map_smul, hr, hq', smul_eq_mul,
        sub_self]
    have hpq_eq : u = (X 2 : S) • p + (X 0 : S) • q := by
      funext i; simp [p, q, congrFun hu_eq i, smul_eq_mul]; ring
    exact ⟨p, hsat2 p <| (show (X 2 : S) • p = u - (X 0 : S) • q by rw [hpq_eq]; abel) ▸
      Submodule.sub_mem _ hu (Submodule.smul_mem _ _ hq_mem), q, hq_mem, hpq_eq⟩
private lemma sub_const_eq_sum_X (p : MvPolynomial (Fin 3) K) :
    ∃ p₀ p₁ p₂ : MvPolynomial (Fin 3) K,
      p - C (constantCoeff p) = X 0 * p₀ + X 1 * p₁ + X 2 * p₂ := by
  have hmem : p - C (constantCoeff p) ∈ idealOfVars (Fin 3) K := by
    rw [← ker_constantCoeff, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
  exact ⟨g 0, g 1, g 2, by rw [← hg, Fin.sum_univ_three]; ring⟩
private def irrelSmul (M : Submodule (MvPolynomial (Fin 3) K) (Fin 3 → MvPolynomial (Fin 3) K)) :
    Submodule (MvPolynomial (Fin 3) K) M where
  carrier := {y | ∃ u₀ u₁ u₂ : M, y = (X 0 : MvPolynomial (Fin 3) K) • u₀ +
    (X 1 : MvPolynomial (Fin 3) K) • u₁ + (X 2 : MvPolynomial (Fin 3) K) • u₂}
  add_mem' := fun ⟨a₀, a₁, a₂, ha⟩ ⟨b₀, b₁, b₂, hb⟩ ↦
    ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, by rw [ha, hb]; simp only [smul_add]; abel⟩
  zero_mem' := ⟨0, 0, 0, by simp⟩
  smul_mem' := fun c _ ⟨a₀, a₁, a₂, ha⟩ ↦
    ⟨c • a₀, c • a₁, c • a₂, by rw [ha]; simp only [smul_add, smul_comm c]⟩
private lemma exists_hom_lifting_basis
    (M : Submodule (MvPolynomial (Fin 3) K) (Fin 3 → MvPolynomial (Fin 3) K))
    (hMhom : ∀ v ∈ M, ∀ n : ℕ, (fun i ↦ homogeneousComponent n (v i)) ∈ M) :
    ∃ (r : ℕ) (a : Fin r → ℕ) (e : Fin r → M), (∀ j i, ((e j).1 i).IsHomogeneous (a j)) ∧
      (∀ y : M, ∃ c : Fin r → K,
        y - ∑ j : Fin r, (C (c j) : MvPolynomial (Fin 3) K) • e j ∈ irrelSmul M) ∧
      (∀ c : Fin r → K,
        (∑ j : Fin r, (C (c j) : MvPolynomial (Fin 3) K) • e j) ∈ irrelSmul M → c = 0) := by
  classical
  let S := MvPolynomial (Fin 3) K; let mM := irrelSmul M
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian M
  let H : Finset (Σ _n : ℕ, M) := G.attach.biUnion fun g ↦
    (Finset.range ((Finset.univ.sup fun i : Fin 3 ↦ (g.1 i).totalDegree) + 1)).image fun n ↦
      ⟨n, ⟨fun i ↦ homogeneousComponent n (g.1 i), hMhom g.1 (hG ▸ Submodule.subset_span g.2) n⟩⟩
  let mkQ : M →ₗ[K] (M ⧸ (mM.restrictScalars K)) := (mM.restrictScalars K).mkQ
  have hmkQ_smul (p : S) (z : M) : mkQ (p • z) = constantCoeff p • mkQ z := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, show (constantCoeff p : K) • z =
      (C (constantCoeff p) : S) • z from Subtype.ext <| funext fun i ↦ smul_eq_C_mul (z.1 i) _,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨p₀, p₁, p₂, hp⟩ := sub_const_eq_sum_X p
    exact ⟨p₀ • z, p₁ • z, p₂ • z, by
      rw [← sub_smul, hp, add_smul, add_smul, mul_smul, mul_smul, mul_smul]⟩
  have hH_span : Submodule.span K (Set.range fun x : H ↦ mkQ x.1.2) = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp
        (hG ▸ y.2 : y.1 ∈ Submodule.span S (G : Set _))
      have hy_eq : y = ∑ g ∈ G.attach, c g.1 • (⟨g.1, hG ▸ Submodule.subset_span g.2⟩ : M) :=
        Subtype.ext <| funext fun i ↦ by
          rw [Submodule.coe_sum, Finset.sum_apply, ← hc, Finset.sum_apply]
          simpa [smul_eq_mul] using (Finset.sum_attach G (fun g ↦ c g * g i)).symm
      change mkQ y ∈ _; rw [hy_eq, map_sum]; refine Submodule.sum_mem _ fun g _ ↦ ?_
      rw [hmkQ_smul]; refine Submodule.smul_mem _ _ ?_
      rw [sum_homComp_sub M hMhom ⟨g.1, hG ▸ Submodule.subset_span g.2⟩ le_rfl, map_sum]
      exact Submodule.sum_mem _ fun n hn ↦ Submodule.subset_span ⟨⟨_, Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_attach _ _, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩⟩, rfl⟩
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range fun x : H ↦ mkQ x.1.2)
  have hs_fin : s.Finite := (Set.finite_range _).subset hs_sub
  let Sfin := hs_fin.toFinset; let eqF := Sfin.equivFin.symm
  choose x hx using fun j : Fin Sfin.card ↦ hs_sub (hs_fin.mem_toFinset.mp (eqF j).2)
  let a : Fin Sfin.card → ℕ := fun j ↦ (x j).1.1; let e : Fin Sfin.card → M := fun j ↦ (x j).1.2
  have hmkQ_C (c : Fin Sfin.card → K) : mkQ (∑ j, (C (c j) : S) • e j) = ∑ j, c j • mkQ (e j) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hmkQ_smul, constantCoeff_C]
  refine ⟨Sfin.card, a, e, fun j i ↦ ?_, fun y ↦ ?_, fun c hc ↦ ?_⟩
  · obtain ⟨g, _, hgn⟩ := Finset.mem_biUnion.mp (x j).2
    obtain ⟨n, _, hneq⟩ := Finset.mem_image.mp hgn
    have ha_eq : a j = n := congrArg Sigma.fst hneq.symm
    have heq : (e j).1 = fun i ↦ homogeneousComponent n (g.1 i) :=
      congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp hneq.symm).2)
    rw [ha_eq, heq]; exact homogeneousComponent_isHomogeneous n (g.1 i)
  · have hrng : Set.range (fun j ↦ mkQ (e j)) = s := Set.ext fun q ↦
      ⟨fun ⟨j, hj⟩ ↦ hj ▸ (hx j).symm ▸ hs_fin.mem_toFinset.mp (eqF j).2,
       fun hq ↦ ⟨eqF.symm ⟨q, hs_fin.mem_toFinset.mpr hq⟩,
         by simpa [e] using (hx _).trans (congrArg Subtype.val (eqF.apply_symm_apply _))⟩⟩
    obtain ⟨cf, hcf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (by rw [hrng, hs_span, hH_span]; exact Submodule.mem_top : mkQ y ∈ _)
    refine ⟨fun j ↦ cf j, ?_⟩; change y - ∑ j, (C (cf j) : S) • e j ∈ mM.restrictScalars K
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hmkQ_C,
      (Finsupp.sum_fintype cf (fun i t ↦ t • mkQ (e i)) (fun _ ↦ zero_smul K _)).symm.trans hcf,
      sub_self]
  · have hli : LinearIndependent K (fun j ↦ mkQ (e j)) := by
      rw [show (fun j ↦ mkQ (e j)) =
          ((↑) : s → _) ∘ fun j ↦ ⟨(eqF j).1, hs_fin.mem_toFinset.mp (eqF j).2⟩ from funext hx]
      exact hs_li.comp _ fun _ _ h ↦ eqF.injective (Subtype.ext (congrArg (Subtype.val : s → _) h))
    exact funext (Fintype.linearIndependent_iff.mp hli c <| by
      rw [← hmkQ_C]; exact (Submodule.Quotient.mk_eq_zero (mM.restrictScalars K)).mpr hc)
private lemma exists_graded_basis_of_reg_seq
    (M : Submodule (MvPolynomial (Fin 3) K) (Fin 3 → MvPolynomial (Fin 3) K))
    (hMhom : ∀ v ∈ M, ∀ n : ℕ, (fun i ↦ homogeneousComponent n (v i)) ∈ M)
    (hreg0 : ∀ u v, u ∈ M → v ∈ M →
      (X 0 : MvPolynomial (Fin 3) K) • u = (X 2 : MvPolynomial (Fin 3) K) • v →
      ∃ w ∈ M, u = (X 2 : MvPolynomial (Fin 3) K) • w)
    (hreg1 : ∀ u v w, u ∈ M → v ∈ M → w ∈ M → (X 1 : MvPolynomial (Fin 3) K) • u =
        (X 2 : MvPolynomial (Fin 3) K) • v + (X 0 : MvPolynomial (Fin 3) K) • w →
      ∃ p ∈ M, ∃ q ∈ M, u = (X 2 : MvPolynomial (Fin 3) K) • p +
        (X 0 : MvPolynomial (Fin 3) K) • q) :
    ∃ (r : ℕ) (a : Fin r → ℕ) (e : Fin r → M), (∀ j i, ((e j).1 i).IsHomogeneous (a j)) ∧
      ∃ π : (Fin r → MvPolynomial (Fin 3) K) ≃ₗ[MvPolynomial (Fin 3) K] M,
        ∀ c, π c = ∑ j : Fin r, c j • e j := by
  classical
  let S := MvPolynomial (Fin 3) K
  obtain ⟨r, a, e, he_hom, he_span, he_li⟩ := exists_hom_lifting_basis M hMhom
  let π : (Fin r → S) →ₗ[S] M :=
    { toFun := fun c ↦ ∑ j : Fin r, c j • e j
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hπ_hom : ∀ n : ℕ, ∀ y : M, (∀ i : Fin 3, (y.1 i).IsHomogeneous n) →
      y ∈ LinearMap.range π := fun n ↦ Nat.strong_induction_on n fun n ih y hy ↦ by
    obtain ⟨c, u₀, u₁, u₂, hy_sub⟩ := he_span y
    let u' (u : M) : M :=
      if n = 0 then 0 else ⟨fun i ↦ homogeneousComponent (n - 1) (u.1 i), hMhom u.1 u.2 _⟩
    have hu' (u : M) : u' u ∈ LinearMap.range π := by
      dsimp only [u']; split_ifs with hn
      · exact zero_mem _
      · exact ih (n - 1) (by omega) _ fun i ↦ homogeneousComponent_isHomogeneous _ _
    have hy' : y = (∑ j : Fin r, (if a j = n then (C (c j) : S) else 0) • e j) +
        (X 0 : S) • u' u₀ + (X 1 : S) • u' u₁ + (X 2 : S) • u' u₂ := by
      apply Subtype.ext; funext i; rw [← homogeneousComponent_eq_self (hy i),
        show y = ∑ j, (C (c j) : S) • e j + (X 0 : S) • u₀ + (X 1 : S) • u₁ + (X 2 : S) • u₂ by
          rw [sub_eq_iff_eq_add'] at hy_sub; rw [hy_sub]; abel]
      have hXn (k : Fin 3) (u : M) : homogeneousComponent n (X k * u.1 i) = X k * (u' u).1 i := by
        rw [mul_comm, (isHomogeneous_X K k).homogeneousComponent_mul_right]
        by_cases hn : n = 0 <;> simp [u', hn, Nat.one_le_iff_ne_zero.mpr, mul_comm]
      simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, Pi.add_apply,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_add, map_sum, hXn]
      congr 3; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [homogeneousComponent_of_mem
        (by simpa using (isHomogeneous_C (Fin 3) (c j)).mul (he_hom j i))]
      by_cases h : a j = n <;> simp [h, Ne.symm]
    rw [hy']; exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      ⟨fun j ↦ if a j = n then C (c j) else 0, rfl⟩ (Submodule.smul_mem _ _ (hu' u₀)))
      (Submodule.smul_mem _ _ (hu' u₁))) (Submodule.smul_mem _ _ (hu' u₂))
  have hπ_surj : Function.Surjective π := fun y ↦ by
    rw [sum_homComp_sub M hMhom y le_rfl]
    exact Submodule.sum_mem _ fun n _ ↦ hπ_hom n _ fun i ↦ homogeneousComponent_isHomogeneous n _
  have hker_step : ∀ c ∈ LinearMap.ker π, ∃ c₀ c₁ c₂ : Fin r → S,
      c₀ ∈ LinearMap.ker π ∧ c₁ ∈ LinearMap.ker π ∧ c₂ ∈ LinearMap.ker π ∧
      c = (X 0 : S) • c₀ + (X 1 : S) • c₁ + (X 2 : S) • c₂ := fun c hc ↦ by
    choose q t p hqpt using fun j : Fin r ↦ sub_const_eq_sum_X (c j)
    have hpi0 : ∑ j : Fin r, c j • e j = 0 := LinearMap.mem_ker.mp hc
    have h0_eq : (π c).1 = 0 := congrArg Subtype.val hpi0
    have hc_const : ∀ j : Fin r, constantCoeff (c j) = 0 := congrFun <|
      he_li (fun j ↦ constantCoeff (c j)) ⟨-∑ j, q j • e j, -∑ j, t j • e j, -∑ j, p j • e j, by
        have hsub : ∑ j : Fin r, (C (constantCoeff (c j)) : S) • e j =
            -(∑ j : Fin r, (c j - C (constantCoeff (c j))) • e j) := by
          simp only [sub_smul, Finset.sum_sub_distrib, hpi0, zero_sub, neg_neg]
        rw [hsub, smul_neg, smul_neg, smul_neg, ← neg_add, ← neg_add, Finset.smul_sum,
          Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact congrArg Neg.neg <| Finset.sum_congr rfl fun j _ ↦ by
          rw [hqpt j, add_smul, add_smul, mul_smul, mul_smul, mul_smul]⟩
    have hc_eq : c = (X 2 : S) • p + (X 0 : S) • q + (X 1 : S) • t := funext fun j ↦ by
      have hj := hqpt j; rw [hc_const j, map_zero, sub_zero] at hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination hj
    obtain ⟨u, huM, v, hvM, ht_uv⟩ := hreg1 _ _ _ (π t).2 (M.neg_mem (π p).2) (M.neg_mem (π q).2)
      (by have h0 := h0_eq; rw [hc_eq, map_add, map_add, map_smul, map_smul, map_smul] at h0
          funext i; have hi := congrFun h0 i; simp [smul_eq_mul] at hi ⊢; linear_combination hi)
    obtain ⟨a₁, ha₁⟩ := hπ_surj ⟨u, huM⟩; obtain ⟨b₁, hb₁⟩ := hπ_surj ⟨v, hvM⟩
    let t' := t - (X 2 : S) • a₁ - (X 0 : S) • b₁
    let p₁ := p + (X 1 : S) • a₁; let q₁ := q + (X 1 : S) • b₁
    have ht' : t' ∈ LinearMap.ker π := LinearMap.mem_ker.mpr <| Subtype.ext <| by
      change (π t').1 = 0
      simp only [t', map_sub, map_smul, ha₁, hb₁, Submodule.coe_sub, SetLike.val_smul, ht_uv]; abel
    have hc_eq1 : c = (X 2 : S) • p₁ + (X 0 : S) • q₁ + (X 1 : S) • t' := funext fun j ↦ by
      have hj := congrFun hc_eq j
      simp only [p₁, q₁, t', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linear_combination hj
    obtain ⟨w, hwM, hq₁_w⟩ := hreg0 _ _ (π q₁).2 (M.neg_mem (π p₁).2) (by
      have h0 := h0_eq; rw [hc_eq1, map_add, map_add, map_smul, map_smul, map_smul,
        LinearMap.mem_ker.mp ht', smul_zero, add_zero] at h0
      funext i; have hi := congrFun h0 i; simp [smul_eq_mul] at hi ⊢; linear_combination hi)
    obtain ⟨g₁, hg₁⟩ := hπ_surj ⟨w, hwM⟩
    let q' := q₁ - (X 2 : S) • g₁; let p' := p₁ + (X 0 : S) • g₁
    have hq' : q' ∈ LinearMap.ker π :=
      LinearMap.mem_ker.mpr <| Subtype.ext <| by simp [q', hg₁, hq₁_w]
    have hc_eq2 : c = (X 0 : S) • q' + (X 1 : S) • t' + (X 2 : S) • p' := funext fun j ↦ by
      have hj := congrFun hc_eq1 j
      simp only [p', q', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
      linear_combination hj
    have hp' : p' ∈ LinearMap.ker π := LinearMap.mem_ker.mpr <| Subtype.ext <| funext fun i ↦ by
      have h0 := congrFun h0_eq i; rw [hc_eq2, map_add, map_add, map_smul, map_smul, map_smul,
        LinearMap.mem_ker.mp hq', LinearMap.mem_ker.mp ht', smul_zero, smul_zero, zero_add,
        zero_add] at h0
      exact (mul_eq_zero.mp (by simpa [smul_eq_mul] using h0)).resolve_left (X_ne_zero 2)
    exact ⟨q', t', p', hq', ht', hp', hc_eq2⟩
  have hker_coeff : ∀ k : ℕ, ∀ c ∈ LinearMap.ker π, ∀ (j : Fin r) (s : Fin 3 →₀ ℕ),
      s.degree = k → (c j).coeff s = 0 := fun k ↦ Nat.strong_induction_on k fun k ih c hc j s hs ↦
    by
      obtain ⟨c₀, c₁, c₂, hc₀, hc₁, hc₂, hc_eq⟩ := hker_step c hc
      have hXc (t : Fin 3) (d : Fin r → S) (hd : d ∈ LinearMap.ker π) :
          (X t * d j).coeff s = 0 := by
        rw [X, coeff_monomial_mul']; split_ifs with hle
        · rw [one_mul]; have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single, hs] at hdeg; exact ih _ (by omega) d hd j _ rfl
        · rfl
      have hj := congrFun hc_eq j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
      rw [hj, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, hXc 0 c₀ hc₀, hXc 1 c₁ hc₁, hXc 2 c₂ hc₂, add_zero, add_zero]
  exact ⟨r, a, e, he_hom, LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr
    fun c hc ↦ funext fun j ↦ MvPolynomial.ext _ _ fun s ↦ hker_coeff s.degree c hc j s rfl,
    hπ_surj⟩, fun _ ↦ rfl⟩
private lemma triple_crossProduct_dep {R : Type*} [CommRing R] [IsDomain R]
    {u₀ u₁ u₂ w : Fin 3 → R} (h0 : ∑ i, u₀ i * w i = 0) (h1 : ∑ i, u₁ i * w i = 0)
    (h2 : ∑ i, u₂ i * w i = 0) {k₀ : Fin 3} (hk₀ : w k₀ ≠ 0) (i : Fin 3) :
    crossProduct u₁ u₂ k₀ * u₀ i + crossProduct u₂ u₀ k₀ * u₁ i +
      crossProduct u₀ u₁ k₀ * u₂ i = 0 := by
  apply mul_left_cancel₀ hk₀; rw [mul_zero, Fin.sum_univ_three] at *
  fin_cases k₀ <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  all_goals first
    | (ring_nf; done)
    | linear_combination (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) * h0 + (u₂ 1 * u₀ 2 - u₂ 2 * u₀ 1) * h1 +
        (u₀ 1 * u₁ 2 - u₀ 2 * u₁ 1) * h2
    | linear_combination (u₁ 2 * u₂ 0 - u₁ 0 * u₂ 2) * h0 + (u₂ 2 * u₀ 0 - u₂ 0 * u₀ 2) * h1 +
        (u₀ 2 * u₁ 0 - u₀ 0 * u₁ 2) * h2
    | linear_combination (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * h0 + (u₂ 0 * u₀ 1 - u₂ 1 * u₀ 0) * h1 +
        (u₀ 0 * u₁ 1 - u₀ 1 * u₁ 0) * h2
private lemma basis_vec_ne_zero {r : ℕ} {f : MvPolynomial (Fin 3) K}
    {e : Fin r → jacobianSyzygySubmodule f}
    (π : (Fin r → MvPolynomial (Fin 3) K) ≃ₗ[MvPolynomial (Fin 3) K] jacobianSyzygySubmodule f)
    (hπ : ∀ c, π c = ∑ j : Fin r, c j • e j) (j : Fin r) : (e j).1 ≠ 0 := fun h0 ↦ by
  have hs : π (Pi.single j (1 : MvPolynomial (Fin 3) K)) = 0 := by
    have he0 : e j = 0 := Subtype.ext h0; rw [hπ, Finset.sum_eq_single j] <;> simp +contextual [he0]
  exact one_ne_zero (α := MvPolynomial (Fin 3) K)
    (by simpa using congrFun (π.injective (hs.trans (map_zero π).symm)) j)
private lemma rank_eq_two_of_free_basis [CharZero K] {d r : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    {e : Fin r → jacobianSyzygySubmodule f}
    (π : (Fin r → MvPolynomial (Fin 3) K) ≃ₗ[MvPolynomial (Fin 3) K] jacobianSyzygySubmodule f)
    (hπ : ∀ c, π c = ∑ j : Fin r, c j • e j) : r = 2 := by
  let S := MvPolynomial (Fin 3) K; obtain ⟨k₀, hk₀⟩ := exists_pderiv_ne_zero hf hd hsq
  have hπ_single (j : Fin r) (a : S) : π (Pi.single j a) = a • e j := by
    rw [hπ, Finset.sum_eq_single j] <;> simp +contextual
  match r with
  | 0 =>
    obtain ⟨ρ, hρ, hρ0⟩ := exists_ne_zero_mem_jacobianSyzygyPiece_mdr hf hsq.ne_zero
    have h := π.apply_symm_apply ⟨ρ, (mem_jacobianSyzygyPiece_iff.mp hρ).2⟩
    rw [hπ, Fin.sum_univ_zero] at h; exact (hρ0 (congrArg Subtype.val h.symm)).elim
  | 1 =>
    refine (basis_vec_ne_zero π hπ 0 (funext fun j ↦ mul_right_cancel₀ hk₀ ?_)).elim
    let κ : jacobianSyzygySubmodule f := ⟨koszulJacobianSyzygy f j, koszulJacobianSyzygy_mem f j⟩
    have hκ : π.symm κ 0 • e 0 = κ := by
      have h := π.apply_symm_apply κ; rwa [hπ, Fin.sum_univ_one] at h
    have hcr := congrFun (crossProduct_koszul (e 0).2 j) k₀
    rw [show koszulJacobianSyzygy f j = κ.1 from rfl, ← hκ, SetLike.val_smul,
      map_smul, cross_self, smul_zero] at hcr
    simpa [smul_eq_mul] using hcr.symm
  | 2 => rfl
  | r' + 3 =>
    exfalso; let j₀ : Fin (r' + 3) := ⟨0, by omega⟩; let j₁ : Fin (r' + 3) := ⟨1, by omega⟩
    let j₂ : Fin (r' + 3) := ⟨2, by omega⟩
    by_cases hcr : crossProduct (e j₀).1 (e j₁).1 = 0
    · obtain ⟨i₀, hi₀⟩ := exists_coord_ne_zero (basis_vec_ne_zero π hπ j₀)
      let c : Fin (r' + 3) → S := Pi.single j₀ ((e j₁).1 i₀) - Pi.single j₁ ((e j₀).1 i₀)
      have hc0 : π c = 0 := by
        rw [map_sub, hπ_single, hπ_single]; apply Subtype.ext; funext i
        simp only [Submodule.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          ZeroMemClass.coe_zero, Pi.zero_apply]
        linear_combination -mul_eq_of_crossProduct_eq_zero hcr i₀ i
      simpa [c, Pi.single_eq_of_ne (by simp [j₀, j₁] : j₁ ≠ j₀), hi₀] using
        congrFun (π.injective (hc0.trans (map_zero π).symm)) j₁
    · obtain ⟨q, hq, _⟩ := existsUnique_crossProduct_eq_smul_pderiv hf hd hsq (e j₀).2 (e j₁)
      have hq0 : q ≠ 0 := fun h ↦ hcr (by rw [hq, h, zero_smul])
      let c : Fin (r' + 3) → S := Pi.single j₀ (crossProduct (e j₁).1 (e j₂).1 k₀) +
        Pi.single j₁ (crossProduct (e j₂).1 (e j₀).1 k₀) +
        Pi.single j₂ (crossProduct (e j₀).1 (e j₁).1 k₀)
      have hc0 : π c = 0 := by
        rw [map_add, map_add, hπ_single, hπ_single, hπ_single]; apply Subtype.ext; funext i
        exact triple_crossProduct_dep (mem_jacobianSyzygySubmodule_iff.mp (e j₀).2)
          (mem_jacobianSyzygySubmodule_iff.mp (e j₁).2)
          (mem_jacobianSyzygySubmodule_iff.mp (e j₂).2) hk₀ i
      have h2_eq : crossProduct (e j₀).1 (e j₁).1 k₀ = 0 := by
        have h20 : j₂ ≠ j₀ := by simp [j₀, j₂]
        have h21 : j₂ ≠ j₁ := by simp [j₁, j₂]
        simpa only [c, Pi.add_apply, Pi.single_apply, h20, h21, ↓reduceIte, zero_add,
          Pi.zero_apply] using congrFun (π.injective (hc0.trans (map_zero π).symm)) j₂
      exact mul_ne_zero hq0 hk₀ (by simpa [hq, smul_eq_mul] using h2_eq)
private lemma jdeg_eq_of_X2_reg [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f)
    (hX2 : IsSMulRegular (MvPolynomial (Fin 3) K ⧸ jacobianIdeal f)
      (X 2 : MvPolynomial (Fin 3) K)) :
    (d - 1) ^ 2 - mdr f * (d - 1 - mdr f) = jacobianDegree f := by
  let S := MvPolynomial (Fin 3) K; obtain ⟨hreg0, hreg1⟩ := reg_seq_on_AR hX2
  obtain ⟨r, a, e, he_hom, π, hπ⟩ := exists_graded_basis_of_reg_seq (jacobianSyzygySubmodule f)
    (fun v hv n ↦ (mem_jacobianSyzygyPiece_iff.mp
      (homogeneousComponent_mem_jacobianSyzygyPiece hf hv n)).2) hreg0 hreg1
  have hr2 : r = 2 := rank_eq_two_of_free_basis hf hd hsq π hπ; subst hr2
  let j₀ : Fin 2 := if a 0 ≤ a 1 then 0 else 1; let j₁ : Fin 2 := if a 0 ≤ a 1 then 1 else 0
  have ha01 : a j₀ ≤ a j₁ := by dsimp [j₀, j₁]; split_ifs <;> omega
  have hspan01 (σ : jacobianSyzygySubmodule f) : ∃ c₀ c₁ : S, σ = c₀ • e j₀ + c₁ • e j₁ := by
    refine ⟨(π.symm σ) j₀, (π.symm σ) j₁, ?_⟩
    have h := π.apply_symm_apply σ; rw [hπ, Fin.sum_univ_two] at h
    dsimp [j₀, j₁]; split_ifs <;> [exact h.symm; (rw [add_comm]; exact h.symm)]
  have he₀_piece : (e j₀).1 ∈ jacobianSyzygyPiece f (a j₀) :=
    mem_jacobianSyzygyPiece_iff.mpr ⟨he_hom j₀, (e j₀).2⟩
  have he₀_ne : (e j₀).1 ≠ 0 := basis_vec_ne_zero π hπ j₀
  have ha₀_eq : a j₀ = mdr f := by
    refine le_antisymm ?_ (mdr_le_of_ne_zero he₀_piece he₀_ne)
    obtain ⟨g, hg, hg0⟩ := exists_ne_zero_mem_jacobianSyzygyPiece_mdr hf hsq.ne_zero
    obtain ⟨hg_hom, hg_syz⟩ := mem_jacobianSyzygyPiece_iff.mp hg
    obtain ⟨c₀, c₁, hc⟩ := hspan01 ⟨g, hg_syz⟩; by_contra hlt; push Not at hlt; apply hg0; funext i
    have hcomp : g i = c₀ * (e j₀).1 i + c₁ * (e j₁).1 i := by
      simpa using congrFun (congrArg Subtype.val hc) i
    rw [← homogeneousComponent_eq_self (hg_hom i), hcomp, map_add,
      (he_hom j₀ i).homogeneousComponent_mul_right, (he_hom j₁ i).homogeneousComponent_mul_right,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hlt)),
      ite_eq_right_iff.mpr (fun h ↦ absurd (ha01.trans h) (not_le_of_gt hlt)), add_zero]; rfl
  have he₀_mdr : (e j₀).1 ∈ jacobianSyzygyPiece f (mdr f) := ha₀_eq ▸ he₀_piece
  let ψ := syzygyCrossFactorMap hf hd hsq he₀_mdr
  have hψ_e₀ : ψ (e j₀) = 0 := scf_eq hf hd hsq he₀_mdr (by rw [cross_self, zero_smul])
  have hle_span : syzygyFactorIdeal hf hd hsq he₀_mdr ≤ Ideal.span {ψ (e j₁)} := by
    rintro _ ⟨σ, rfl⟩; obtain ⟨c₀, c₁, rfl⟩ := hspan01 σ
    rw [map_add, map_smul, map_smul, hψ_e₀, smul_zero, zero_add, smul_eq_mul,
      Ideal.mem_span_singleton]; exact dvd_mul_left _ _
  have htop : syzygyFactorIdeal hf hd hsq he₀_mdr = ⊤ := Ideal.eq_top_of_isUnit_mem _ ⟨e j₁, rfl⟩ <|
    isRelPrime_of_mem_jacobianSyzygyPiece_mdr he₀_mdr he₀_ne (ψ (e j₁)) fun i ↦
      Ideal.mem_span_singleton.mp (hle_span (apply_mem_syzygyFactorIdeal hf hd hsq he₀_mdr i))
  have := jacobianDegree_add_eventualHilbertFun_syzygyFactorIdeal hf hd hsq he₀_mdr he₀_ne
  have := eventualHilbertFun_eq_of_eventually_eq
    (I := syzygyFactorIdeal hf hd hsq he₀_mdr) ⟨0, fun k _ ↦ by rw [htop, hilbertFun_top]⟩
  omega

end GradedFreeSyzygy

/-! ### 5. Headline theorems and concrete `ℚ`-witnesses -/

section HeadlineTheorems
variable {K : Type*} [Field K]
/-- **du Plessis--Wall freeness criterion**: over a field of characteristic `0`, a reduced
homogeneous ternary form `f` of degree `d ≥ 1` defines a free plane curve iff
`(d - 1)^2 - mdr f * (d - 1 - mdr f) = jacobianDegree f`. -/
theorem duPlessisWall_isFreePlaneCurve_iff [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f) :
    IsFreePlaneCurve d f ↔ (d - 1) ^ 2 - mdr f * (d - 1 - mdr f) = jacobianDegree f := by
  refine ⟨fun hfree ↦ ?_, fun heq ↦
    (isFreePlaneCurve_and_two_mul_mdr_le_of_jacobianDegree_eq hf hd hsq heq).1⟩
  have hsat : (jacobianHomogeneousIdeal hf).IsSaturated :=
    HomogeneousIdeal.isSaturated_iff_irrelevantSaturation_eq_self.mpr
      ((isFreePlaneCurve_iff_irrelevantSaturation hf hd hsq).mp hfree)
  obtain ⟨ℓ, hℓ_hom, hℓ0, hℓ_reg⟩ := exists_linearForm_isSMulRegular_of_isSaturated hsat
  obtain ⟨A, hA⟩ := exists_linearSubst_eq_X_two hℓ_hom hℓ0
  have hX2_reg : IsSMulRegular (MvPolynomial (Fin 3) K ⧸ jacobianIdeal (linearSubst A.1 f))
      (X 2 : MvPolynomial (Fin 3) K) := by
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]; intro p hp
    rw [jacobianIdeal_linearSubst, mem_map_linearSubst_iff] at hp ⊢
    have hX2 : linearSubst A.1⁻¹ (X 2) = ℓ := by rw [← hA, linearSubst_coe_inv_cancel]
    rw [smul_eq_mul, map_mul, hX2] at hp
    exact (isSMulRegular_quotient_iff_mem_of_smul_mem _ ℓ).mp hℓ_reg _
      (by simpa [smul_eq_mul] using hp)
  simpa [mdr_linearSubst, jacobianDegree_linearSubst] using
    jdeg_eq_of_X2_reg ((isHomogeneous_linearSubst_iff A).mpr hf) hd
      ((squarefree_linearSubst_iff A).mpr hsq) hX2_reg

/-- Every free plane curve of degree `d` in characteristic `0` satisfies `2 * mdr f ≤ d - 1`. -/
theorem two_mul_mdr_le_of_isFreePlaneCurve [CharZero K] {d : ℕ} {f : MvPolynomial (Fin 3) K}
    (hfree : IsFreePlaneCurve d f) : 2 * mdr f ≤ d - 1 := by
  rcases hfree with ⟨hf, hd, hsq, hsat⟩
  exact (isFreePlaneCurve_and_two_mul_mdr_le_of_jacobianDegree_eq hf hd hsq
    ((duPlessisWall_isFreePlaneCurve_iff hf hd hsq).mp ⟨hf, hd, hsq, hsat⟩)).2

/-- **Hilbert--Burch characterization of free plane curves**: in characteristic `0`, a reduced
homogeneous ternary form `f` (`d ≥ 1`) is free iff there exist `ρ₁ ∈ AR(f)_{mdr f}`,
`ρ₂ ∈ AR(f)_{d - 1 - mdr f}`, and `c ≠ 0` with `crossProduct ρ₁ ρ₂ = C c • ∇f`. -/
theorem isFreePlaneCurve_iff_exists_crossProduct_eq [CharZero K] {d : ℕ}
    {f : MvPolynomial (Fin 3) K} (hf : f.IsHomogeneous d) (hd : 1 ≤ d) (hsq : Squarefree f) :
    IsFreePlaneCurve d f ↔
      ∃ ρ₁ ∈ jacobianSyzygyPiece f (mdr f), ∃ ρ₂ ∈ jacobianSyzygyPiece f (d - 1 - mdr f),
        ∃ c : K, c ≠ 0 ∧
          crossProduct ρ₁ ρ₂ =
            (C c : MvPolynomial (Fin 3) K) • fun i : Fin 3 ↦ pderiv i f := by
  refine ⟨fun hfree ↦ ?_, fun ⟨_, _, _, _, c, hc, hcr⟩ ↦
    isFreePlaneCurve_of_crossProduct_eq hf hd hsq hc hcr⟩
  obtain ⟨ρ₁, hρ₁, ρ₂, hρ₂, hcr⟩ := exists_crossProduct_of_jdeg_eq hf hd hsq
    ((duPlessisWall_isFreePlaneCurve_iff hf hd hsq).mp hfree)
  exact ⟨ρ₁, hρ₁, ρ₂, hρ₂, 1, one_ne_zero, hcr⟩

end HeadlineTheorems

section ConcreteWitnesses
private lemma isRelPrime_X_rat {i j : Fin 3} (hij : i ≠ j) :
    IsRelPrime (X i : MvPolynomial (Fin 3) ℚ) (X j) :=
  (prime_X (R := ℚ) (i := i)).irreducible.isRelPrime_iff_not_dvd.mpr fun ⟨q, hq⟩ ↦ by
    simpa [Pi.single_eq_of_ne hij] using congrArg (eval (Pi.single j (1 : ℚ))) hq

private lemma rat_free_of_cross {d a b : ℕ} {f : MvPolynomial (Fin 3) ℚ}
    {ρ₁ ρ₂ : Fin 3 → MvPolynomial (Fin 3) ℚ} (hf : f.IsHomogeneous d) (hd : 1 ≤ d)
    (hsq : Squarefree f) (hρ₁ : ρ₁ ∈ jacobianSyzygyPiece f a) (hρ₂ : ρ₂ ∈ jacobianSyzygyPiece f b)
    (hab : a ≤ b)
    (hcr : crossProduct ρ₁ ρ₂ =
      (C 1 : MvPolynomial (Fin 3) ℚ) • fun i : Fin 3 ↦ pderiv i f) :
    IsFreePlaneCurve d f ∧ mdr f = a ∧ jacobianDegree f = (d - 1) ^ 2 - a * (d - 1 - a) :=
  let hfree := isFreePlaneCurve_of_crossProduct_eq hf hd hsq one_ne_zero hcr
  let hmdr := mdr_eq_of_crossProduct_eq hf hd hsq hρ₁ hρ₂ hab one_ne_zero hcr
  ⟨hfree, hmdr, by
    simpa [hmdr] using ((duPlessisWall_isFreePlaneCurve_iff hf hd hsq).mp hfree).symm⟩

/-- Concrete `ℚ`-witness (two lines): `f = X 0 * X 1` is free of degree `2` with `mdr = 0`,
`jacobianDegree = 1`. -/
theorem witness_twoLines_free_rat :
    let f : MvPolynomial (Fin 3) ℚ := X 0 * X 1
    IsFreePlaneCurve 2 f ∧ mdr f = 0 ∧ jacobianDegree f = 1 :=
  rat_free_of_cross (a := 0) (b := 1) (ρ₁ := ![0, 0, 1]) (ρ₂ := ![X 0, -X 1, 0])
    (by simpa using (isHomogeneous_X ℚ (0 : Fin 3)).mul (isHomogeneous_X ℚ (1 : Fin 3))) (by omega)
    (squarefree_mul_iff.mpr ⟨isRelPrime_X_rat (by decide),
      (prime_X (R := ℚ) (i := 0)).squarefree, (prime_X (R := ℚ) (i := 1)).squarefree⟩)
    (mem_jacobianSyzygyPiece_iff.mpr ⟨fun i ↦ by fin_cases i <;>
      simp [isHomogeneous_zero, isHomogeneous_one],
      mem_jacobianSyzygySubmodule_iff.mpr (by simp [Fin.sum_univ_three])⟩)
    (mem_jacobianSyzygyPiece_iff.mpr ⟨fun i ↦ by fin_cases i <;>
      simp [isHomogeneous_zero, isHomogeneous_X, (isHomogeneous_X ℚ (1 : Fin 3)).neg],
      mem_jacobianSyzygySubmodule_iff.mpr (by simp [Fin.sum_univ_three]; ring)⟩)
    (by omega) (funext fun i ↦ by fin_cases i <;> simp [cross_apply])

/-- Concrete `ℚ`-witness (smooth conic): `f = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2` is reduced of degree `2`,
not free, with `jacobianDegree = 0`. -/
theorem witness_smoothConic_not_free_rat :
    let f : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
    f.IsHomogeneous 2 ∧ Squarefree f ∧ ¬ IsFreePlaneCurve 2 f ∧ jacobianDegree f = 0 := by
  let f : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
  have hf : f.IsHomogeneous 2 := (((isHomogeneous_X ℚ 0).pow 2).add
    ((isHomogeneous_X ℚ 1).pow 2)).add ((isHomogeneous_X ℚ 2).pow 2)
  have hpderiv (i : Fin 3) : pderiv i f = C (2 : ℚ) * X i := by
    fin_cases i <;> simp [f, ← map_ofNat C 2]
  have hsq : Squarefree f := fun p ⟨q, hq⟩ ↦ by
    have hpX (i : Fin 3) : p ∣ X i := by
      have hdv := congrArg (pderiv i) hq
      rw [hpderiv i, Derivation.leibniz, Derivation.leibniz] at hdv
      exact (IsUnit.map C (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0))).dvd_mul_left.mp
        ⟨pderiv i p * q + p * pderiv i q + pderiv i p * q, by linear_combination hdv⟩
    exact isRelPrime_X_rat (by decide : (0 : Fin 3) ≠ 1) (hpX 0) (hpX 1)
  have hJ : jacobianIdeal f = idealOfVars (Fin 3) ℚ := le_antisymm
    (RingTheory.jacobianIdeal_le_iff.mpr fun i ↦ hpderiv i ▸
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    (Ideal.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ by
      have hmem := RingTheory.derivation_mem_jacobianIdeal (MvPolynomial.pderiv (R := ℚ)) f i
      rw [hpderiv i] at hmem; have h := Ideal.mul_mem_left _ (C (2⁻¹ : ℚ)) hmem
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one, one_mul] at h)
  have hdeg : jacobianDegree f = 0 := by
    rw [jacobianDegree_def, hJ]; refine eventualHilbertFun_eq_of_eventually_eq ⟨1, fun k hk ↦ ?_⟩
    have htop : ((idealOfVars (Fin 3) ℚ).restrictScalars ℚ).comap
        (homogeneousSubmodule (Fin 3) ℚ k).subtype = ⊤ := eq_top_iff.mpr fun ⟨p, hp⟩ _ ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.restrictScalars_mem,
        ← ker_constantCoeff, RingHom.mem_ker]
      exact hp.constantCoeff_eq_zero (by omega)
    have hq := Submodule.finrank_quotient_add_finrank
      (((idealOfVars (Fin 3) ℚ).restrictScalars ℚ).comap (homogeneousSubmodule (Fin 3) ℚ k).subtype)
    change hilbertFun ℚ 2 (idealOfVars (Fin 3) ℚ) k + _ = _ at hq
    rw [htop, finrank_top] at hq; omega
  refine ⟨hf, hsq, fun hfree ↦ ?_, hdeg⟩
  have heq := (duPlessisWall_isFreePlaneCurve_iff hf (by omega) hsq).mp hfree
  have := mdr_le_pred hf hsq.ne_zero; rw [hdeg] at heq
  rcases (by omega : mdr f = 0 ∨ mdr f = 1) with h | h <;> rw [h] at heq <;> norm_num at heq

/-- Concrete `ℚ`-witness (coordinate triangle): `f = X 0 * X 1 * X 2` is free of degree `3` with
`mdr = 1`, `jacobianDegree = 3`. -/
theorem witness_triangle_free_rat :
    let f : MvPolynomial (Fin 3) ℚ := X 0 * X 1 * X 2
    IsFreePlaneCurve 3 f ∧ mdr f = 1 ∧ jacobianDegree f = 3 :=
  rat_free_of_cross (a := 1) (b := 1) (ρ₁ := ![X 0, -X 1, 0]) (ρ₂ := ![0, X 1, -X 2])
    (((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)).mul (isHomogeneous_X ℚ 2)) (by omega)
    (squarefree_mul_iff.mpr ⟨(isRelPrime_X_rat (by decide)).mul_left (isRelPrime_X_rat (by decide)),
      squarefree_mul_iff.mpr ⟨isRelPrime_X_rat (by decide),
        (prime_X (R := ℚ) (i := 0)).squarefree, (prime_X (R := ℚ) (i := 1)).squarefree⟩,
      (prime_X (R := ℚ) (i := 2)).squarefree⟩)
    (mem_jacobianSyzygyPiece_iff.mpr ⟨fun i ↦ by fin_cases i <;>
      simp [isHomogeneous_zero, isHomogeneous_X, (isHomogeneous_X ℚ (1 : Fin 3)).neg],
      mem_jacobianSyzygySubmodule_iff.mpr (by simp [Fin.sum_univ_three]; ring)⟩)
    (mem_jacobianSyzygyPiece_iff.mpr ⟨fun i ↦ by fin_cases i <;>
      simp [isHomogeneous_zero, isHomogeneous_X, (isHomogeneous_X ℚ (2 : Fin 3)).neg],
      mem_jacobianSyzygySubmodule_iff.mpr (by simp [Fin.sum_univ_three]; ring)⟩)
    le_rfl (funext fun i ↦ by fin_cases i <;> simp [cross_apply] <;> ring)

end ConcreteWitnesses
end Papers.arxiv_2412_08436

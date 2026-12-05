module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliz Akindji, Julia Slipantschuk, Oscar F.
   Bandtlow, Wolfram Just, "Convergence properties of dynamic mode decomposition for analytic
   interval maps", arXiv:2404.08512, https://arxiv.org/abs/2404.08512. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.CompactInvariance
public import PaperLib.Analysis.Spectral.RieszPerturbation
public import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Spectral Perturbation and Exponential Eigenvalue Convergence

This module establishes the abstract spectral-perturbation and eigenvalue-enumeration machinery
needed to deduce exponential convergence of dynamic mode decomposition (EDMD) eigenvalues from
exponential operator-norm convergence of finite-rank approximations on a complex Banach space.

## Main declarations

* `algMult`, `IsEigenvalueEnumeration`, `algMult_eq_zero_of_notMem_spectrum`,
  `algMult_pos_iff_mem_spectrum`, `IsEigenvalueEnumeration.mem_spectrum_of_ne_zero`,
  `IsEigenvalueEnumeration.hasEigenvalue_of_ne_zero`, `IsEigenvalueEnumeration.tendsto_zero`:
  algebraic multiplicity via `Module.End.maxGenEigenspace` and eigenvalue enumerations.
* `IsEigenvalueEnumeration.precomp_iff`, `IsEigenvalueEnumeration.conj_iff`,
  `IsEigenvalueEnumeration.comp_comm_iff`, `IsEigenvalueEnumeration.comp_section_retraction_iff`,
  `algMult_eq_charpoly_rootMultiplicity`, `algMult_toEuclideanLin`,
  `isEigenvalueEnumeration_liftMatrix_iff`: spectral invariance under transpose, similarity,
  commutation, section–retraction lifts, and matrix representations.
* `range_rieszProjection_eq_maxGenEigenspace_of_isCompactOperator`,
  `exists_local_riesz_eigenvalue_perturbation`: Riesz projection identification and Kato
  intertwiner perturbation bounds for isolated nonzero eigenvalues of compact operators.
* `exists_eigenvalue_enumeration_exp_convergence`,
  `exists_eigenvalue_enumeration_geom_convergence`: global exponential and geometric convergence
  of eigenvalue enumerations for exponentially convergent finite-rank approximations.

## Source correspondence

Corresponds to `ms.tex`:
- `\label{lem:14}`: `exists_eigenvalue_enumeration_exp_convergence` and
  `exists_eigenvalue_enumeration_geom_convergence`.
- Spectral-equivalence bridge for `\label{coro:2}`: `IsEigenvalueEnumeration.precomp_iff`,
  `IsEigenvalueEnumeration.conj_iff`, `IsEigenvalueEnumeration.comp_comm_iff`,
  `IsEigenvalueEnumeration.comp_section_retraction_iff`, `isEigenvalueEnumeration_liftMatrix_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Set Topology TauCeti.Contour
open scoped Real

namespace Papers.arxiv_2404_08512

/-! ## Section 1: Algebraic multiplicity and eigenvalue enumerations -/

section EnumerationDefs

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The algebraic multiplicity of a scalar `μ : ℂ` for a bounded linear operator `T : V →L[ℂ] V`,
defined as the `ℂ`-dimension of `Module.End.maxGenEigenspace T.toLinearMap μ`. -/
def algMult (T : V →L[ℂ] V) (μ : ℂ) : ℕ :=
  Module.finrank ℂ (Module.End.maxGenEigenspace T.toLinearMap μ)

/-- Unfolding lemma for `algMult`. -/
theorem algMult_def (T : V →L[ℂ] V) (μ : ℂ) :
    algMult T μ = Module.finrank ℂ (Module.End.maxGenEigenspace T.toLinearMap μ) := rfl

/-- A sequence `lam : ℕ → ℂ` is an eigenvalue enumeration of `T : V →L[ℂ] V` if every nonzero
scalar `μ : ℂ` appears in `lam` finitely many times with exact count `algMult T μ`. -/
def IsEigenvalueEnumeration (T : V →L[ℂ] V) (lam : ℕ → ℂ) : Prop :=
  ∀ μ : ℂ, μ ≠ 0 → {k : ℕ | lam k = μ}.Finite ∧ Set.ncard {k : ℕ | lam k = μ} = algMult T μ

/-- Unfolding lemma for `IsEigenvalueEnumeration`. -/
theorem isEigenvalueEnumeration_iff (T : V →L[ℂ] V) (lam : ℕ → ℂ) :
    IsEigenvalueEnumeration T lam ↔
      ∀ μ : ℂ, μ ≠ 0 →
        {k : ℕ | lam k = μ}.Finite ∧ Set.ncard {k : ℕ | lam k = μ} = algMult T μ := Iff.rfl

/-- Outside `spectrum ℂ T`, the maximal generalized eigenspace of `T` is trivial. -/
theorem maxGenEigenspace_eq_bot_of_notMem_spectrum {T : V →L[ℂ] V} {μ : ℂ}
    (hμ : μ ∉ spectrum ℂ T) : Module.End.maxGenEigenspace T.toLinearMap μ = ⊥ := by
  obtain ⟨u, hu⟩ := (spectrum.notMem_iff (a := T)).mp hμ
  have hunit : IsUnit (T - μ • (1 : V →L[ℂ] V)) := by
    rw [show T - μ • (1 : V →L[ℂ] V) = -(algebraMap ℂ (V →L[ℂ] V) μ - T) by
      ext x; simp [Algebra.algebraMap_eq_smul_one]]
    exact IsUnit.neg ⟨u, hu⟩
  have hinj : Function.Injective (T.toLinearMap - μ • (1 : Module.End ℂ V)) := by
    obtain ⟨v, hv⟩ := hunit; intro x y hxy
    have h2 := congrArg (fun z ↦ (↑v⁻¹ : V →L[ℂ] V) z)
      (show (↑v : V →L[ℂ] V) x = (↑v : V →L[ℂ] V) y by rw [hv]; exact hxy)
    change ((↑v⁻¹ : V →L[ℂ] V) * ↑v) x = ((↑v⁻¹ : V →L[ℂ] V) * ↑v) y at h2
    simpa [Units.inv_mul] using h2
  have hpow_inj : ∀ k : ℕ, Function.Injective ((T.toLinearMap - μ • (1 : Module.End ℂ V)) ^ k) :=
    fun k ↦ by induction k with
    | zero => exact Function.injective_id
    | succ n ih => rw [pow_succ', Module.End.mul_eq_comp]; exact hinj.comp ih
  rw [eq_bot_iff]; intro x hx
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  exact (Submodule.mem_bot ℂ).mpr (hpow_inj k (by simpa using hk))

/-- Every scalar outside `spectrum ℂ T` has algebraic multiplicity `0`. -/
theorem algMult_eq_zero_of_notMem_spectrum {T : V →L[ℂ] V} {μ : ℂ} (hμ : μ ∉ spectrum ℂ T) :
    algMult T μ = 0 := by
  rw [algMult_def, maxGenEigenspace_eq_bot_of_notMem_spectrum hμ, finrank_bot]

/-- A scalar with positive algebraic multiplicity is an eigenvalue of `T`. -/
theorem hasEigenvalue_of_algMult_pos {T : V →L[ℂ] V} {μ : ℂ} (hpos : 0 < algMult T μ) :
    Module.End.HasEigenvalue T.toLinearMap μ := by
  have hne : Module.End.maxGenEigenspace T.toLinearMap μ ≠ ⊥ := fun hbot ↦ by
    rw [algMult_def, hbot, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
  obtain ⟨x, hxmem, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Module.End.mem_maxGenEigenspace] at hxmem; classical
  let k := Nat.find hxmem
  have hk : ((T.toLinearMap - μ • (1 : Module.End ℂ V)) ^ k) x = 0 := Nat.find_spec hxmem
  have hkpos : 0 < k := by
    by_contra h0; have : k = 0 := Nat.eq_zero_of_not_pos h0; rw [this, pow_zero] at hk; exact hx0 hk
  have hyeig : (T.toLinearMap - μ • (1 : Module.End ℂ V))
      (((T.toLinearMap - μ • (1 : Module.End ℂ V)) ^ (k - 1)) x) = 0 := by
    change ((T.toLinearMap - μ • (1 : Module.End ℂ V)) *
      (T.toLinearMap - μ • (1 : Module.End ℂ V)) ^ (k - 1)) x = 0
    rw [← pow_succ', Nat.sub_add_cancel hkpos]; exact hk
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  refine ⟨((T.toLinearMap - μ • (1 : Module.End ℂ V)) ^ (k - 1)) x, ?_,
    Nat.find_min hxmem (Nat.sub_lt hkpos zero_lt_one)⟩
  rw [Module.End.mem_eigenspace_iff]
  exact sub_eq_zero.mp (by simpa [LinearMap.sub_apply, LinearMap.smul_apply] using hyeig)

/-- For a compact operator on a complex Banach space and a nonzero scalar `μ`, `algMult T μ > 0`
if and only if `μ ∈ spectrum ℂ T`. -/
theorem algMult_pos_iff_mem_spectrum [CompleteSpace V] {T : V →L[ℂ] V} (hT : IsCompactOperator T)
    {μ : ℂ} (hμ : μ ≠ 0) : 0 < algMult T μ ↔ μ ∈ spectrum ℂ T := by
  constructor
  · intro hpos; by_contra hnot
    exact (Nat.ne_of_gt hpos) (algMult_eq_zero_of_notMem_spectrum hnot)
  · intro hmem
    obtain ⟨v, hv⟩ := ((hT.hasEigenvalue_iff_mem_spectrum hμ).mpr hmem).exists_hasEigenvector
    obtain ⟨α, hα⟩ := ContinuousLinearMap.exists_hasAscent_of_isCompactOperator hT hμ
    have _ : FiniteDimensional ℂ (Module.End.maxGenEigenspace T.toLinearMap μ) := by
      rw [hα.maxGenEigenspace_eq_iteratedKernel]
      exact ContinuousLinearMap.finiteDimensional_iteratedKernel_of_isCompactOperator hT hμ α
    rw [algMult_def]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨v, Module.End.eigenspace_le_maxGenEigenspace hv.1⟩, fun h0 ↦ hv.2 (congrArg Subtype.val h0)⟩

/-- Every nonzero entry of an eigenvalue enumeration lies in the spectrum. -/
theorem IsEigenvalueEnumeration.mem_spectrum_of_ne_zero {T : V →L[ℂ] V} {lam : ℕ → ℂ}
    (h : IsEigenvalueEnumeration T lam) {k : ℕ} (hk : lam k ≠ 0) : lam k ∈ spectrum ℂ T := by
  obtain ⟨hfin, hcard⟩ := h (lam k) hk
  have hpos : 0 < algMult T (lam k) := by rw [← hcard]; exact (Set.ncard_pos hfin).mpr ⟨k, rfl⟩
  by_contra hnot; exact (Nat.ne_of_gt hpos) (algMult_eq_zero_of_notMem_spectrum hnot)

/-- Every nonzero entry of an eigenvalue enumeration is an eigenvalue. -/
theorem IsEigenvalueEnumeration.hasEigenvalue_of_ne_zero {T : V →L[ℂ] V} {lam : ℕ → ℂ}
    (h : IsEigenvalueEnumeration T lam) {k : ℕ} (hk : lam k ≠ 0) :
    Module.End.HasEigenvalue T.toLinearMap (lam k) := by
  obtain ⟨hfin, hcard⟩ := h (lam k) hk
  exact hasEigenvalue_of_algMult_pos (hcard ▸ (Set.ncard_pos hfin).mpr ⟨k, rfl⟩)

/-- Every eigenvalue enumeration of a compact operator on a complex Banach space tends to `0`. -/
theorem IsEigenvalueEnumeration.tendsto_zero [CompleteSpace V] {T : V →L[ℂ] V}
    (hT : IsCompactOperator T) {lam : ℕ → ℂ} (h : IsEigenvalueEnumeration T lam) :
    Tendsto lam atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  have hbig : {k : ℕ | ε ≤ ‖lam k‖}.Finite := by
    refine ((hT.finite_spectrum_norm_ge hε).biUnion (t := fun μ ↦ {k : ℕ | lam k = μ})
      fun μ hμ ↦ ?_).subset fun k hk ↦ ?_
    · have hμ' : ε ≤ ‖μ‖ := hμ.2
      exact (h μ (fun h0 ↦ by rw [h0, norm_zero] at hμ'; linarith)).1
    · have hk' : ε ≤ ‖lam k‖ := hk
      have hne : lam k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hk'; linarith
      exact Set.mem_biUnion ⟨h.mem_spectrum_of_ne_zero hne, hk'⟩ rfl
  obtain ⟨N, hN⟩ := hbig.bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  rw [dist_zero_right]; by_contra hge; push Not at hge
  have : n ≤ N := hN hge; omega

/-- Algebraic multiplicity is invariant under conjugation by a continuous linear equivalence. -/
theorem algMult_conj (e : V ≃L[ℂ] W) (T : V →L[ℂ] V) (μ : ℂ) :
    algMult (e.conjContinuousAlgEquiv T) μ = algMult T μ := by
  have hpow : ∀ (k : ℕ) (x : V),
      (((e.conjContinuousAlgEquiv T).toLinearMap - μ • (1 : Module.End ℂ W)) ^ k) (e x) =
        e (((T.toLinearMap - μ • (1 : Module.End ℂ V)) ^ k) x) := by
    intro k x; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      simp [LinearMap.sub_apply, LinearMap.smul_apply,
        ContinuousLinearEquiv.conjContinuousAlgEquiv_apply_apply]
  have hmap : Module.End.maxGenEigenspace (e.conjContinuousAlgEquiv T).toLinearMap μ =
      (Module.End.maxGenEigenspace T.toLinearMap μ).map e.toLinearEquiv.toLinearMap := by
    ext y; rw [Module.End.mem_maxGenEigenspace, Submodule.mem_map]; constructor
    · rintro ⟨k, hk⟩
      refine ⟨e.symm y, (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, e.injective ?_⟩,
        e.apply_symm_apply y⟩
      rw [map_zero, ← hpow k (e.symm y), e.apply_symm_apply]; exact hk
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
      exact ⟨k, by
        change (((e.conjContinuousAlgEquiv T).toLinearMap - μ • (1 : Module.End ℂ W)) ^ k) (e x) = 0
        rw [hpow k x, hk, map_zero]⟩
  rw [algMult_def, algMult_def, hmap]; exact LinearEquiv.finrank_map_eq e.toLinearEquiv _

/-- Eigenvalue enumerations are invariant under taking the Banach transpose of a compact
operator. -/
theorem IsEigenvalueEnumeration.precomp_iff [CompleteSpace V] {T : V →L[ℂ] V}
    (hT : IsCompactOperator T) (lam : ℕ → ℂ) :
    IsEigenvalueEnumeration (ContinuousLinearMap.precomp ℂ T :
      StrongDual ℂ V →L[ℂ] StrongDual ℂ V) lam ↔ IsEigenvalueEnumeration T lam :=
  forall₂_congr fun μ hμ ↦ and_congr_right fun _ ↦ by
    rw [algMult_def, algMult_def, ContinuousLinearMap.finrank_maxGenEigenspace_precomp hT hμ]

/-- Eigenvalue enumerations are invariant under conjugation by a continuous linear equivalence. -/
theorem IsEigenvalueEnumeration.conj_iff (e : V ≃L[ℂ] W) (T : V →L[ℂ] V) (lam : ℕ → ℂ) :
    IsEigenvalueEnumeration (e.conjContinuousAlgEquiv T) lam ↔ IsEigenvalueEnumeration T lam :=
  forall₂_congr fun μ _ ↦ and_congr_right fun _ ↦ by rw [algMult_conj]

/-- Eigenvalue enumerations of `A.comp B` and `B.comp A` coincide. -/
theorem IsEigenvalueEnumeration.comp_comm_iff (A : W →L[ℂ] V) (B : V →L[ℂ] W) (lam : ℕ → ℂ) :
    IsEigenvalueEnumeration (A.comp B) lam ↔ IsEigenvalueEnumeration (B.comp A) lam :=
  forall₂_congr fun μ hμ ↦ and_congr_right fun _ ↦ by
    rw [algMult_def, algMult_def, ContinuousLinearMap.finrank_maxGenEigenspace_comp_comm A B hμ]

/-- Lifting an operator `S : W →L[ℂ] W` along any continuous section–retraction pair `p ∘L ι = 1`
preserves eigenvalue enumerations. -/
theorem IsEigenvalueEnumeration.comp_section_retraction_iff {ι : W →L[ℂ] V} {p : V →L[ℂ] W}
    (hpι : p.comp ι = 1) (S : W →L[ℂ] W) (lam : ℕ → ℂ) :
    IsEigenvalueEnumeration (ι.comp (S.comp p)) lam ↔ IsEigenvalueEnumeration S lam := by
  rw [← ContinuousLinearMap.comp_assoc, IsEigenvalueEnumeration.comp_comm_iff,
    ← ContinuousLinearMap.comp_assoc, hpι, show (1 : W →L[ℂ] W).comp S = S from one_mul S]

/-- On a finite-dimensional complex normed space, algebraic multiplicity equals the root
multiplicity of the characteristic polynomial. -/
theorem algMult_eq_charpoly_rootMultiplicity [FiniteDimensional ℂ V] (T : V →L[ℂ] V) (μ : ℂ) :
    algMult T μ = T.toLinearMap.charpoly.rootMultiplicity μ :=
  LinearMap.finrank_maxGenEigenspace_eq T.toLinearMap μ

/-- For any complex square matrix `A`, the algebraic multiplicity of
`(Matrix.toEuclideanLin A).toContinuousLinearMap` at `μ` equals `A.charpoly.rootMultiplicity μ`. -/
theorem algMult_toEuclideanLin {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (μ : ℂ) :
    algMult (Matrix.toEuclideanLin A).toContinuousLinearMap μ = A.charpoly.rootMultiplicity μ := by
  rw [algMult_eq_charpoly_rootMultiplicity]
  have hlin : (Matrix.toEuclideanLin A).toContinuousLinearMap.toLinearMap =
      Matrix.toLin (EuclideanSpace.basisFun (Fin N) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin N) ℂ).toBasis A := by
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal]; rfl
  rw [hlin, Matrix.charpoly_toLin]

/-- Characterization of eigenvalue enumerations of a matrix acting on `EuclideanSpace ℂ (Fin N)` in
terms of the characteristic polynomial of the matrix. -/
theorem isEigenvalueEnumeration_toEuclideanLin_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (lam : ℕ → ℂ) :
    IsEigenvalueEnumeration (Matrix.toEuclideanLin A).toContinuousLinearMap lam ↔
      ∀ μ : ℂ, μ ≠ 0 →
        {k : ℕ | lam k = μ}.Finite ∧
          Set.ncard {k : ℕ | lam k = μ} = A.charpoly.rootMultiplicity μ :=
  forall₂_congr fun μ _ ↦ and_congr_right fun _ ↦ by rw [algMult_toEuclideanLin]

/-- Lifting a matrix `A` along any continuous section–retraction pair `p ∘L ι = 1` from
`EuclideanSpace ℂ (Fin N)` to `V` yields the same eigenvalue enumerations as `A`. -/
theorem isEigenvalueEnumeration_liftMatrix_iff {N : ℕ}
    {ι : EuclideanSpace ℂ (Fin N) →L[ℂ] V} {p : V →L[ℂ] EuclideanSpace ℂ (Fin N)}
    (hpι : p.comp ι = 1) (A : Matrix (Fin N) (Fin N) ℂ) (lam : ℕ → ℂ) :
    IsEigenvalueEnumeration (ι.comp ((Matrix.toEuclideanLin A).toContinuousLinearMap.comp p)) lam ↔
      IsEigenvalueEnumeration (Matrix.toEuclideanLin A).toContinuousLinearMap lam :=
  IsEigenvalueEnumeration.comp_section_retraction_iff hpι _ lam

end EnumerationDefs

/-! ## Section 2: Finite-rank compactness and Riesz projections of compact operators -/

section CompactRiesz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Every bounded linear operator with finite-dimensional range is compact. -/
theorem isCompactOperator_of_finiteDimensional_range {T : V →L[ℂ] V}
    (hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) : IsCompactOperator T := by
  let R := LinearMap.range T.toLinearMap
  let Tcod : V →L[ℂ] R := T.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hcomp_id : IsCompactOperator (1 : R →L[ℂ] R) := by
    change IsCompactOperator (_root_.id : R → R)
    exact (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ) (E := R)).mpr hfin
  have hsub : IsCompactOperator (R.subtypeL : R →L[ℂ] V) := by
    have h1 : (R.subtypeL : R →L[ℂ] V) = R.subtypeL.comp (1 : R →L[ℂ] R) := by ext x; rfl
    rw [h1]; exact hcomp_id.clm_comp R.subtypeL
  have hfac : T = R.subtypeL.comp Tcod := by ext x; rfl
  rw [hfac]; exact hsub.comp_clm Tcod

/-- A bounded linear operator with finite-dimensional range has finite nonzero spectrum. -/
theorem finite_spectrum_sdiff_zero_of_finiteDimensional_range {T : V →L[ℂ] V}
    (hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    (spectrum ℂ T \ ({0} : Set ℂ)).Finite := by
  let R := LinearMap.range T.toLinearMap
  let Tcod : V →L[ℂ] R := T.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hfac : T = R.subtypeL.comp Tcod := by ext x; rfl
  rw [hfac, ContinuousLinearMap.spectrum_sdiff_zero_comp_comm,
    ContinuousLinearMap.spectrum_eq_spectrum_toLinearMap]
  exact (Module.End.finite_spectrum _).subset Set.sdiff_subset

variable [CompleteSpace V]

/-- Every nonzero spectral point `μ₀` of a compact operator `L` on a complex Banach space is
isolated inside a ball `Metric.ball μ₀ (2 * δ)` whose half-disc `Metric.closedBall μ₀ δ` avoids
`0`. -/
theorem exists_isolating_ball_of_isCompactOperator {L : V →L[ℂ] V} (hL : IsCompactOperator L)
    {μ₀ : ℂ} (hspec : μ₀ ∈ spectrum ℂ L) (hμ₀ : μ₀ ≠ 0) :
    ∃ δ > 0, Metric.ball μ₀ (2 * δ) ∩ spectrum ℂ L = {μ₀} ∧
      Metric.closedBall μ₀ δ ∩ spectrum ℂ L = {μ₀} ∧
      (0 : ℂ) ∉ Metric.closedBall μ₀ δ := by
  classical
  have hnorm_pos : 0 < ‖μ₀‖ := norm_pos_iff.mpr hμ₀
  have hfin : {ν : ℂ | ν ∈ spectrum ℂ L ∧ ‖μ₀‖ / 2 ≤ ‖ν‖}.Finite :=
    hL.finite_spectrum_norm_ge (half_pos hnorm_pos)
  let S' : Finset ℂ := hfin.toFinset.erase μ₀
  obtain ⟨r, hrpos, hr_half, hr_sep⟩ :
      ∃ r > 0, r ≤ ‖μ₀‖ / 2 ∧ ∀ ν ∈ S', r ≤ dist μ₀ ν := by
    by_cases hne : S'.Nonempty
    · refine ⟨min (‖μ₀‖ / 2) (S'.inf' hne fun ν ↦ dist μ₀ ν), lt_min (half_pos hnorm_pos) ?_,
        min_le_left _ _, fun ν hν ↦ (min_le_right _ _).trans (Finset.inf'_le _ hν)⟩
      rw [Finset.lt_inf'_iff]; exact fun ν hν ↦ dist_pos.mpr (Finset.ne_of_mem_erase hν).symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨‖μ₀‖ / 2, half_pos hnorm_pos, le_rfl, fun ν hν ↦ by simp [hne] at hν⟩
  have huniq : ∀ z : ℂ, dist z μ₀ < r → z ∈ spectrum ℂ L → z = μ₀ := fun z hdist hzs ↦ by
    have hznorm : ‖μ₀‖ / 2 ≤ ‖z‖ := by
      have htri : ‖μ₀‖ - ‖z‖ ≤ ‖μ₀ - z‖ := norm_sub_norm_le μ₀ z
      rw [← dist_eq_norm, dist_comm] at htri; linarith
    by_contra hne
    have hle := hr_sep z (Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨hzs, hznorm⟩⟩)
    rw [dist_comm] at hle; linarith
  refine ⟨r / 2, half_pos hrpos, ?_, ?_, ?_⟩
  · ext z; simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
    exact ⟨fun ⟨hzb, hzs⟩ ↦ huniq z (by linarith) hzs,
      fun h ↦ by subst h; exact ⟨by simpa using hrpos, hspec⟩⟩
  · ext z; simp only [mem_inter_iff, Metric.mem_closedBall, mem_singleton_iff]
    exact ⟨fun ⟨hzb, hzs⟩ ↦ huniq z (hzb.trans_lt (half_lt_self hrpos)) hzs,
      fun h ↦ by subst h; exact ⟨by simpa using (half_pos hrpos).le, hspec⟩⟩
  · rw [Metric.mem_closedBall, dist_zero_left]; linarith

/-- If the sphere `Metric.sphere μ₀ δ` (`δ > 0`) lies in `resolventSet ℂ T`, then
`circleCycle μ₀ δ` is a spectral cycle for `T` isolating `spectrum ℂ T ∩ Metric.ball μ₀ δ`. -/
theorem isSpectralCycle_circleCycle_of_sphere_subset_resolventSet {T : V →L[ℂ] V} {μ₀ : ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hsph : Metric.sphere μ₀ δ ⊆ resolventSet ℂ T) :
    (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T ∩ Metric.ball μ₀ δ)
      (circleCycle μ₀ δ) where
  isIn_resolventSet := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hδ]
    exact fun z hz ↦ (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff T z).mpr (hsph hz)
  subset_spectrum := by rw [ContinuousLinearMap.spectrum_toPMap_top]; exact inter_subset_left
  isCompact := by
    have heq : spectrum ℂ T ∩ Metric.ball μ₀ δ = spectrum ℂ T ∩ Metric.closedBall μ₀ δ := by
      ext z; simp only [mem_inter_iff, Metric.mem_ball, Metric.mem_closedBall]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 fun e ↦ h1 (hsph (Metric.mem_sphere.mpr e))⟩⟩
    rw [heq]; exact (spectrum.isCompact T).inter_right Metric.isClosed_closedBall
  isClosed_sdiff := by
    rw [ContinuousLinearMap.spectrum_toPMap_top,
      show spectrum ℂ T \ (spectrum ℂ T ∩ Metric.ball μ₀ δ) = spectrum ℂ T ∩ (Metric.ball μ₀ δ)ᶜ by
        ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto]
    exact (spectrum.isClosed T).inter Metric.isOpen_ball.isClosed_compl
  windingNumber_eq_one _ hs :=
    Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (Metric.mem_ball.mp hs.2)
  windingNumber_eq_zero s hs := by
    rw [ContinuousLinearMap.spectrum_toPMap_top] at hs
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hδ.le
      (lt_of_le_of_ne (not_lt.mp fun hlt ↦ hs.2 ⟨hs.1, Metric.mem_ball.mpr hlt⟩)
        (fun e ↦ hs.1 (hsph (Metric.mem_sphere.mpr e.symm))))

private lemma coe_pow_sub_smul_spectralPartOnRange {T : V →L[ℂ] V} {W : Set ℂ} {C : Cycle}
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle W C) (ν : ℂ) (k : ℕ)
    (y : LinearMap.range ((T.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap) :
    (((LinearPMap.spectralPartOnRange hC).toLinearMap - ν • 1) ^ k) y =
      ((T.toLinearMap - ν • 1) ^ k) (y : V) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
    let u := (((LinearPMap.spectralPartOnRange hC).toLinearMap - ν • 1) ^ k) y
    have hT : (LinearPMap.spectralPartOnRange hC u : V) = T (u : V) :=
      LinearPMap.coe_spectralPartOnRange_apply hC u
    change (LinearPMap.spectralPartOnRange hC u : V) - ν • (u : V) =
      T (((T.toLinearMap - ν • 1) ^ k) (y : V)) - ν • (((T.toLinearMap - ν • 1) ^ k) (y : V))
    rw [hT, ih]

/-- For a bounded operator `T` with spectral cycle `C` isolating `W`, the generalized eigenspace
of `T` at any `ν ∈ W` agrees via subtype inclusion with that of `spectralPartOnRange hC`, so
`algMult (spectralPartOnRange hC) ν = algMult T ν`. -/
theorem algMult_spectralPartOnRange_eq {T : V →L[ℂ] V} {W : Set ℂ} {C : Cycle}
    (hC : (T.toLinearMap.toPMap ⊤).IsSpectralCycle W C) {ν : ℂ} (hν : ν ∈ W) :
    algMult (LinearPMap.spectralPartOnRange hC) ν = algMult T ν := by
  let P := (T.toLinearMap.toPMap ⊤).rieszProjection C
  let M := LinearMap.range P.toLinearMap
  let N := LinearMap.ker P.toLinearMap
  let T_M := LinearPMap.spectralPartOnRange hC
  have hPT : ∀ x : V, P (T x) = T (P x) := fun x ↦
    LinearPMap.rieszProjection_apply_comm hC.isIn_resolventSet ⟨x, Submodule.mem_top⟩
  have hPpow : ∀ (k : ℕ) (x : V),
      P (((T.toLinearMap - ν • (1 : Module.End ℂ V)) ^ k) x) =
        ((T.toLinearMap - ν • (1 : Module.End ℂ V)) ^ k) (P x) := by
    intro k x; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change P (T (((T.toLinearMap - ν • (1 : Module.End ℂ V)) ^ k) x) -
          ν • ((T.toLinearMap - ν • (1 : Module.End ℂ V)) ^ k) x) = _
      rw [map_sub, map_smul, hPT, ih]; rfl
  have hν_resN : ν ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).resolventSet := by
    by_contra hnot
    have hspec : ν ∈ (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).spectrum :=
      (LinearPMap.mem_spectrum_iff _ _).mpr hnot
    rw [LinearPMap.spectrum_spectralPartOnKer hC] at hspec; exact hspec.2 hν
  have hmap : (Module.End.maxGenEigenspace T_M.toLinearMap ν).map M.subtype =
      Module.End.maxGenEigenspace T.toLinearMap ν := by
    ext x; rw [Submodule.mem_map, Module.End.mem_maxGenEigenspace]; constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
      exact ⟨k, by
        change ((T.toLinearMap - ν • (1 : Module.End ℂ V)) ^ k) (y : V) = 0
        rw [← coe_pow_sub_smul_spectralPartOnRange hC ν k y, hk]; rfl⟩
    · rintro ⟨k, hk⟩
      have hwker : x - P x ∈ N := by
        change P (x - P x) = 0; rw [map_sub, LinearPMap.rieszProjection_apply_idem hC, sub_self]
      have hwk : ((T.toLinearMap - ν • (1 : Module.End ℂ V)) ^ k) (x - P x) = 0 := by
        rw [map_sub, hk, ← hPpow k x, hk, map_zero, sub_self]
      have hw0 : x - P x = 0 := by
        have hstep : ∀ (j : ℕ) (w : V), w ∈ N →
            ((T.toLinearMap - ν • (1 : Module.End ℂ V)) ^ j) w = 0 → w = 0 := by
          intro j; induction j with
          | zero => intro w _ h0; simpa using h0
          | succ j ih =>
            intro w hw h0
            have hTw : T w ∈ N :=
              (LinearPMap.isInvariant_ker_rieszProjection hC.isIn_resolventSet).apply_mem
                ⟨w, Submodule.mem_top⟩ hw
            have h0' : ((T.toLinearMap - ν • (1 : Module.End ℂ V)) ^ j)
                ((T.toLinearMap - ν • (1 : Module.End ℂ V)) w) = 0 := by
              rw [pow_succ, mul_apply_eq_comp] at h0; exact h0
            have hshift0 : (T.toLinearMap - ν • (1 : Module.End ℂ V)) w = 0 :=
              ih _ (N.sub_mem hTw (N.smul_mem ν hw)) h0'
            let wn : (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain :=
              ⟨⟨w, hw⟩, (LinearPMap.mem_spectralPartOnKer_domain hC.isIn_resolventSet).2
                Submodule.mem_top⟩
            have heigN : LinearPMap.spectralPartOnKer hC.isIn_resolventSet wn = ν • (wn : N) := by
              apply Subtype.ext; rw [LinearPMap.coe_spectralPartOnKer_apply]
              exact sub_eq_zero.mp
                (by simpa [LinearMap.sub_apply, LinearMap.smul_apply] using hshift0)
            exact congrArg (fun u : (LinearPMap.spectralPartOnKer hC.isIn_resolventSet).domain ↦
              ((u : N) : V)) (LinearPMap.eq_zero_of_apply_eq_smul hν_resN wn heigN)
        exact hstep k (x - P x) hwker hwk
      have hxM : x ∈ M := ⟨x, (sub_eq_zero.mp hw0).symm⟩
      refine ⟨⟨x, hxM⟩, (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, Subtype.ext ?_⟩, rfl⟩
      rw [coe_pow_sub_smul_spectralPartOnRange hC ν k ⟨x, hxM⟩]; exact hk
  rw [algMult_def, algMult_def, ← hmap]; exact (Submodule.finrank_map_subtype_eq M _).symm

/-- For a compact operator `L` on a complex Banach space and a spectral cycle `C` isolating a
nonzero spectral point `{μ₀}`, the range of the Riesz projection `P₀ = L.rieszProjection C`
equals `Module.End.maxGenEigenspace L.toLinearMap μ₀`, is finite-dimensional of dimension
`m = algMult L μ₀ ≥ 1`, and satisfies `(L_M - μ₀ • 1) ^ m = 0`. -/
theorem range_rieszProjection_eq_maxGenEigenspace_of_isCompactOperator {L : V →L[ℂ] V}
    (hL : IsCompactOperator L) {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {C : Cycle}
    (hC : (L.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) :
    let P₀ := (L.toLinearMap.toPMap ⊤).rieszProjection C
    let M₀ := LinearMap.range P₀.toLinearMap
    let L_M := LinearPMap.spectralPartOnRange hC
    M₀ = Module.End.maxGenEigenspace L.toLinearMap μ₀ ∧
      FiniteDimensional ℂ M₀ ∧
      Module.finrank ℂ M₀ = algMult L μ₀ ∧
      (L_M - μ₀ • (1 : M₀ →L[ℂ] M₀)) ^ algMult L μ₀ = 0 := by
  intro P₀ M₀ L_M
  have hspecM : spectrum ℂ L_M = {μ₀} := LinearPMap.spectrum_spectralPartOnRange hC
  have hinvM : IsUnit L_M :=
    not_not.mp ((spectrum.zero_mem_iff ℂ).not.mp (by rw [hspecM]; exact hμ₀.symm))
  have hinv_sub : ∀ x ∈ M₀, L x ∈ M₀ := fun x hx ↦ by
    have h := (L_M ⟨x, hx⟩).2; rwa [LinearPMap.coe_spectralPartOnRange_apply] at h
  have hLM_cpt : IsCompactOperator L_M := by
    have heq : (L_M : M₀ → M₀) = L.toLinearMap.restrict hinv_sub := by
      ext y; exact LinearPMap.coe_spectralPartOnRange_apply hC y
    rw [heq]; exact hL.restrict hinv_sub (LinearPMap.isClosed_range_rieszProjection hC)
  have hfinM : FiniteDimensional ℂ M₀ := by
    obtain ⟨u, hu⟩ := hinvM
    have hid : IsCompactOperator (_root_.id : M₀ → M₀) := by
      change IsCompactOperator (1 : M₀ →L[ℂ] M₀)
      rw [show (1 : M₀ →L[ℂ] M₀) = L_M * (↑u⁻¹ : M₀ →L[ℂ] M₀) by rw [← hu, Units.mul_inv]]
      exact hLM_cpt.mul_right _
    exact FiniteDimensional.of_isCompactOperator_id hid
  have htop_gen : Module.End.maxGenEigenspace L_M.toLinearMap μ₀ = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← Module.End.iSup_maxGenEigenspace_eq_top L_M.toLinearMap]
    refine iSup_le fun ν ↦ ?_
    by_cases hν : ν = μ₀
    · subst hν; exact le_rfl
    · rw [maxGenEigenspace_eq_bot_of_notMem_spectrum (by rw [hspecM]; exact hν)]; exact bot_le
  have hfinrank : Module.finrank ℂ M₀ = algMult L μ₀ := by
    have h1 := algMult_spectralPartOnRange_eq hC (mem_singleton μ₀)
    rwa [algMult_def, htop_gen, finrank_top] at h1
  have hnilp_lin : (L_M.toLinearMap - μ₀ • (1 : Module.End ℂ M₀)) ^ algMult L μ₀ = 0 := by
    have hgen := Module.End.maxGenEigenspace_eq_genEigenspace_finrank L_M.toLinearMap μ₀
    rw [htop_gen, hfinrank] at hgen
    ext y
    have hy : y ∈ Module.End.genEigenspace L_M.toLinearMap μ₀ (algMult L μ₀) := by
      rw [← hgen]; trivial
    rw [Module.End.mem_genEigenspace_nat] at hy
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hy)
  have hnilp : (L_M - μ₀ • (1 : M₀ →L[ℂ] M₀)) ^ algMult L μ₀ = 0 := by
    apply ContinuousLinearMap.coe_injective
    simpa only [ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_one,
      ContinuousLinearMap.toLinearMap_zero] using hnilp_lin
  have hMeq : M₀ = Module.End.maxGenEigenspace L.toLinearMap μ₀ := by
    have hMle : M₀ ≤ Module.End.maxGenEigenspace L.toLinearMap μ₀ := fun x hx ↦
      (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨algMult L μ₀, by
        rw [← coe_pow_sub_smul_spectralPartOnRange hC μ₀ (algMult L μ₀) ⟨x, hx⟩, hnilp_lin]; rfl⟩
    obtain ⟨α, hα⟩ := ContinuousLinearMap.exists_hasAscent_of_isCompactOperator hL hμ₀
    have _ : FiniteDimensional ℂ (Module.End.maxGenEigenspace L.toLinearMap μ₀) := by
      rw [hα.maxGenEigenspace_eq_iteratedKernel]
      exact ContinuousLinearMap.finiteDimensional_iteratedKernel_of_isCompactOperator hL hμ₀ α
    exact Submodule.eq_of_le_of_finrank_eq hMle hfinrank
  exact ⟨hMeq, hfinM, hfinrank, hnilp⟩

end CompactRiesz

/-! ## Section 3: Quantitative Riesz perturbation and local eigenvalue convergence -/

section LocalPerturbation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- Telescoping norm bound for operator powers in a noncommutative normed algebra. -/
private lemma norm_pow_sub_pow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : E →L[ℂ] E} {R : ℝ} (hR1 : 1 ≤ R) (hX : ‖X‖ ≤ R) (hY : ‖Y‖ ≤ R) :
    ∀ k : ℕ, ‖X ^ k - Y ^ k‖ ≤ k * R ^ k * ‖X - Y‖ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hpowX : ∀ k : ℕ, ‖X ^ k‖ ≤ R ^ k := fun k ↦ by
    cases k with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    | succ k =>
      exact (norm_pow_le' X (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg _) hX _)
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [show X ^ (k + 1) - Y ^ (k + 1) = (X - Y) * X ^ k + Y * (X ^ k - Y ^ k) by
      rw [pow_succ', pow_succ', sub_mul, mul_sub]; abel]
    have hRk : R ^ k ≤ R ^ (k + 1) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hR0 k) hR1
    have h1 : ‖(X - Y) * X ^ k‖ ≤ R ^ (k + 1) * ‖X - Y‖ :=
      (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_left ((hpowX k).trans hRk)
        (norm_nonneg _)).trans_eq (mul_comm _ _)
    have h2 : ‖Y * (X ^ k - Y ^ k)‖ ≤ k * R ^ (k + 1) * ‖X - Y‖ :=
      (norm_mul_le _ _).trans <| (mul_le_mul hY ih (norm_nonneg _) hR0).trans_eq
        (by rw [pow_succ']; ring)
    exact (norm_add_le _ _).trans <| (add_le_add h1 h2).trans_eq (by push_cast; ring)

/-- Perturbation bound for an eigenvalue `ν` of `B` when `(L_M - μ₀ • 1) ^ m = 0`. -/
private lemma norm_sub_pow_le_of_nilpotent {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [FiniteDimensional ℂ M] {B L_M : M →L[ℂ] M} {μ₀ : ℂ} {m : ℕ}
    (hnilp : (L_M - μ₀ • (1 : M →L[ℂ] M)) ^ m = 0)
    {R : ℝ} (hR1 : 1 ≤ R) (hB : ‖B - μ₀ • (1 : M →L[ℂ] M)‖ ≤ R)
    (hL : ‖L_M - μ₀ • (1 : M →L[ℂ] M)‖ ≤ R) {ν : ℂ} (hν : ν ∈ spectrum ℂ B) :
    ‖ν - μ₀‖ ^ m ≤ (m : ℝ) * R ^ m * ‖B - L_M‖ := by
  have hpos : 0 < algMult B ν := by
    rw [algMult_eq_charpoly_rootMultiplicity,
      Polynomial.rootMultiplicity_pos B.toLinearMap.charpoly_monic.ne_zero]
    exact (Polynomial.mem_roots B.toLinearMap.charpoly_monic.ne_zero).mp
      ((ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly B ν).mp hν)
  obtain ⟨v, hv⟩ := (hasEigenvalue_of_algMult_pos hpos).exists_hasEigenvector
  have hXpow : ∀ k : ℕ, ((B - μ₀ • (1 : M →L[ℂ] M)) ^ k) v = (ν - μ₀) ^ k • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
      change (ν - μ₀) ^ k • (B.toLinearMap v - μ₀ • v) = (ν - μ₀) ^ (k + 1) • v
      rw [hv.apply_eq_smul, ← sub_smul, smul_smul, pow_succ]
  have hdiff : ‖(B - μ₀ • (1 : M →L[ℂ] M)) ^ m - (L_M - μ₀ • (1 : M →L[ℂ] M)) ^ m‖ ≤
      (m : ℝ) * R ^ m * ‖B - L_M‖ := by
    have hsub : (B - μ₀ • (1 : M →L[ℂ] M)) - (L_M - μ₀ • (1 : M →L[ℂ] M)) = B - L_M := by abel
    rw [← hsub]; exact norm_pow_sub_pow_le hR1 hB hL m
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  refine le_of_mul_le_mul_right ?_ hv_pos
  calc ‖ν - μ₀‖ ^ m * ‖v‖ = ‖(ν - μ₀) ^ m • v‖ := by rw [norm_smul, norm_pow]
    _ = ‖((B - μ₀ • (1 : M →L[ℂ] M)) ^ m) v‖ := by rw [hXpow m]
    _ = ‖((B - μ₀ • (1 : M →L[ℂ] M)) ^ m - (L_M - μ₀ • (1 : M →L[ℂ] M)) ^ m) v‖ := by
        rw [hnilp, sub_zero]
    _ ≤ ‖(B - μ₀ • (1 : M →L[ℂ] M)) ^ m - (L_M - μ₀ • (1 : M →L[ℂ] M)) ^ m‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ v
    _ ≤ ((m : ℝ) * R ^ m * ‖B - L_M‖) * ‖v‖ := mul_le_mul_of_nonneg_right hdiff hv_pos.le

/-- Quantitative Lipschitz estimate for the Riesz projection on a circle cycle `circleCycle μ₀ δ`
lying in `resolventSet ℂ L`. -/
theorem rieszProjection_lipschitz_circleCycle {L : V →L[ℂ] V} {μ₀ : ℂ} {δ M_res : ℝ}
    (hδ : 0 < δ) (hMpos : 0 < M_res)
    (hsph : Metric.sphere μ₀ δ ⊆ resolventSet ℂ L)
    (hM : ∀ z ∈ Metric.sphere μ₀ δ, ‖resolvent L z‖ ≤ M_res)
    {T : V →L[ℂ] V} (hsmall : ‖T - L‖ * M_res < 1 / 2) :
    Metric.sphere μ₀ δ ⊆ resolventSet ℂ T ∧
      ‖(T.toLinearMap.toPMap ⊤).rieszProjection (circleCycle μ₀ δ) -
          (L.toLinearMap.toPMap ⊤).rieszProjection (circleCycle μ₀ δ)‖ ≤
        (2 * δ * M_res ^ 2) * ‖T - L‖ := by
  have hsmall1 : ‖T - L‖ * M_res < 1 := hsmall.trans (by norm_num)
  have hsphT : Metric.sphere μ₀ δ ⊆ resolventSet ℂ T := fun z hz ↦
    ContinuousLinearMap.mem_resolventSet_of_norm_sub_mul_lt (hsph hz) (hM z hz) hsmall1
  refine ⟨hsphT, ?_⟩
  let C₀ := circleCycle μ₀ δ
  have htrace : Cycle.trace C₀ = Metric.sphere μ₀ δ := by
    rw [Cycle.trace_circleCycle, abs_of_pos hδ]
  have hcont : ∀ (A : V →L[ℂ] V), Metric.sphere μ₀ δ ⊆ resolventSet ℂ A →
      ContinuousOn (fun s ↦ (1 : ℂ) • (A.toLinearMap.toPMap ⊤).resolvent s) (Cycle.trace C₀) :=
    fun A hA ↦ (continuousOn_const (c := (1 : ℂ))).smul
      ((A.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono fun z hz ↦
        (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff A z).mpr (hA (htrace ▸ hz)))
  rw [LinearPMap.rieszProjection_def, LinearPMap.rieszProjection_def,
    LinearPMap.rieszIntegral_def, LinearPMap.rieszIntegral_def, ← smul_sub,
    ← Cycle.integral_sub (hcont T hsphT) (hcont L hsph), Cycle.integral_circleCycle]
  have hpt : ∀ z ∈ Metric.sphere μ₀ δ,
      ‖(1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent z -
        (1 : ℂ) • (L.toLinearMap.toPMap ⊤).resolvent z‖ ≤ 2 * M_res ^ 2 * ‖T - L‖ := by
    intro z hz
    rw [one_smul, one_smul, ContinuousLinearMap.resolvent_toPMap_top T (hsphT hz),
      ContinuousLinearMap.resolvent_toPMap_top L (hsph hz)]
    have hden : (1 : ℝ) / 2 < 1 - ‖T - L‖ * M_res := by linarith
    calc ‖resolvent T z - resolvent L z‖
        ≤ M_res ^ 2 * ‖T - L‖ / (1 - ‖T - L‖ * M_res) :=
          ContinuousLinearMap.norm_resolvent_sub_resolvent_le_of_norm_sub_mul_lt
            (hsph hz) (hM z hz) hsmall1
      _ ≤ M_res ^ 2 * ‖T - L‖ / (1 / 2) := by gcongr
      _ = 2 * M_res ^ 2 * ‖T - L‖ := by ring
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(μ₀, δ), ((1 : ℂ) • (T.toLinearMap.toPMap ⊤).resolvent z -
          (1 : ℂ) • (L.toLinearMap.toPMap ⊤).resolvent z)‖
      ≤ δ * (2 * M_res ^ 2 * ‖T - L‖) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hδ.le hpt
    _ = (2 * δ * M_res ^ 2) * ‖T - L‖ := by ring

/-- Kato's projection intertwiner `W = P_T * P₀ + (1 - P_T) * (1 - P₀)` for nearby idempotents. -/
private lemma kato_intertwiner_of_idempotents {P₀ P_T : V →L[ℂ] V}
    (hP₀ : P₀ * P₀ = P₀) (hPT : P_T * P_T = P_T)
    {η : ℝ} (hη : (2 * ‖P_T‖ + 1) * ‖P_T - P₀‖ ≤ η) (hη_lt : η < 1 / 2) :
    ∃ (W W_inv : V →L[ℂ] V),
      W * W_inv = 1 ∧ W_inv * W = 1 ∧
      P_T * W = W * P₀ ∧ W_inv * P_T = P₀ * W_inv ∧
      ‖W‖ ≤ 3 / 2 ∧ ‖W_inv‖ ≤ 2 ∧ ‖W - 1‖ ≤ η ∧ ‖W_inv - 1‖ ≤ 2 * η := by
  let W : V →L[ℂ] V := P_T * P₀ + (1 - P_T) * (1 - P₀)
  have h1norm : ‖(1 : V →L[ℂ] V)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
  have hW_sub_one : W - 1 = ((2 : ℂ) • P_T - 1) * (P₀ - P_T) := by
    have hlhs : W - 1 = P_T * P₀ + P_T * P₀ - P_T - P₀ := by
      dsimp only [W]; rw [sub_mul, one_mul, mul_sub, mul_one]; abel
    have hrhs : ((2 : ℂ) • P_T - 1) * (P₀ - P_T) = P_T * P₀ + P_T * P₀ - P_T - P₀ := by
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, hPT,
        show (2 : ℂ) • (P_T * P₀) = P_T * P₀ + P_T * P₀ by rw [two_smul],
        show (2 : ℂ) • P_T = P_T + P_T by rw [two_smul]]; abel
    rw [hlhs, hrhs]
  have h2PT : ‖(2 : ℂ) • P_T - 1‖ ≤ 2 * ‖P_T‖ + 1 :=
    (norm_sub_le _ _).trans <| by
      rw [norm_smul, Complex.norm_ofNat]; exact add_le_add_right h1norm _
  have hW_sub_norm : ‖W - 1‖ ≤ η := by
    rw [hW_sub_one]
    exact (norm_mul_le _ _).trans <| by
      rw [norm_sub_rev P₀ P_T]; exact (mul_le_mul_of_nonneg_right h2PT (norm_nonneg _)).trans hη
  have h1W_lt : ‖(1 : V →L[ℂ] V) - W‖ < 1 / 2 := by
    rw [norm_sub_rev]; exact hW_sub_norm.trans_lt hη_lt
  obtain ⟨uW, huW⟩ : IsUnit W := by
    rw [show W = 1 - (1 - W) by abel]
    exact isUnit_one_sub_of_norm_lt_one (h1W_lt.trans (by norm_num))
  let W_inv : V →L[ℂ] V := ↑uW⁻¹
  have hWWi : W * W_inv = 1 := by rw [← huW]; exact uW.mul_inv
  have hWiW : W_inv * W = 1 := by rw [← huW]; exact uW.inv_mul
  have hW_norm : ‖W‖ ≤ 3 / 2 := by
    rw [show W = 1 + (W - 1) by abel]
    calc ‖1 + (W - 1)‖ ≤ ‖(1 : V →L[ℂ] V)‖ + ‖W - 1‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 2 := add_le_add h1norm (hW_sub_norm.trans hη_lt.le)
      _ = 3 / 2 := by norm_num
  have hWi_norm : ‖W_inv‖ ≤ 2 := by
    have hle : ‖W_inv‖ ≤ 1 + ‖W_inv‖ * (1 / 2) :=
      calc ‖W_inv‖ = ‖1 + W_inv * (1 - W)‖ := congrArg norm (by rw [mul_sub, mul_one, hWiW]; abel)
        _ ≤ ‖(1 : V →L[ℂ] V)‖ + ‖W_inv * (1 - W)‖ := norm_add_le _ _
        _ ≤ 1 + ‖W_inv‖ * ‖1 - W‖ := add_le_add h1norm (norm_mul_le _ _)
        _ ≤ 1 + ‖W_inv‖ * (1 / 2) := by gcongr
    linarith
  have hWi_sub_norm : ‖W_inv - 1‖ ≤ 2 * η := by
    rw [show W_inv - 1 = W_inv * (1 - W) by rw [mul_sub, mul_one, hWiW]]
    exact (norm_mul_le _ _).trans <| by
      rw [norm_sub_rev]; exact mul_le_mul hWi_norm hW_sub_norm (norm_nonneg _) zero_le_two
  have hPTW : P_T * W = W * P₀ := by
    have h1 : P_T * (1 - P_T) = 0 := by rw [mul_sub, mul_one, hPT, sub_self]
    have h2 : (1 - P₀) * P₀ = 0 := by rw [sub_mul, one_mul, hP₀, sub_self]
    have hl : P_T * W = P_T * P₀ := by
      dsimp only [W]; rw [mul_add, ← mul_assoc, hPT, ← mul_assoc, h1, zero_mul, add_zero]
    have hr : W * P₀ = P_T * P₀ := by
      dsimp only [W]; rw [add_mul, mul_assoc, hP₀, mul_assoc, h2, mul_zero, add_zero]
    rw [hl, hr]
  have hWiPT : W_inv * P_T = P₀ * W_inv := by
    calc W_inv * P_T = W_inv * P_T * (W * W_inv) := by rw [hWWi, mul_one]
      _ = W_inv * (P_T * W) * W_inv := by simp only [mul_assoc]
      _ = W_inv * (W * P₀) * W_inv := by rw [hPTW]
      _ = (W_inv * W) * P₀ * W_inv := by simp only [mul_assoc]
      _ = P₀ * W_inv := by rw [hWiW, one_mul]
  exact ⟨W, W_inv, hWWi, hWiW, hPTW, hWiPT, hW_norm, hWi_norm, hW_sub_norm, hWi_sub_norm⟩

/-- **Local Riesz perturbation theorem for an isolated nonzero eigenvalue of a compact operator.**
For a compact operator `L` on a complex Banach space, an isolated nonzero eigenvalue `μ₀` of
algebraic multiplicity `m = algMult L μ₀ ≥ 1`, and an isolating circle `circleCycle μ₀ δ` avoiding
`0`, there exist `ε₀ > 0` and `K > 0` such that for every bounded operator `T` with
`‖T - L‖ < ε₀`:
1. `spectrum ℂ T ∩ Metric.ball μ₀ δ` is finite,
2. the sum of algebraic multiplicities `algMult T ν` over `ν ∈ spectrum ℂ T ∩ Metric.ball μ₀ δ`
   equals `m`, and
3. every `ν ∈ spectrum ℂ T ∩ Metric.ball μ₀ δ` satisfies
   `‖ν - μ₀‖ ≤ K * ‖T - L‖ ^ (1 / (m : ℝ))`. -/
theorem exists_local_riesz_eigenvalue_perturbation {L : V →L[ℂ] V} (hL : IsCompactOperator L)
    {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hiso : Metric.ball μ₀ (2 * δ) ∩ spectrum ℂ L = {μ₀}) :
    ∃ ε₀ > 0, ∃ K > 0, ∀ T : V →L[ℂ] V, ‖T - L‖ < ε₀ →
      ∃ hfin : (spectrum ℂ T ∩ Metric.ball μ₀ δ).Finite,
        (∑ ν ∈ hfin.toFinset, algMult T ν) = algMult L μ₀ ∧
        ∀ ν ∈ spectrum ℂ T ∩ Metric.ball μ₀ δ,
          ‖ν - μ₀‖ ≤ K * ‖T - L‖ ^ (1 / (algMult L μ₀ : ℝ)) := by
  classical
  have hm_pos : 0 < algMult L μ₀ :=
    (algMult_pos_iff_mem_spectrum hL hμ₀).mpr (hiso.symm ▸ mem_singleton μ₀).2
  let m : ℕ := algMult L μ₀
  let C₀ : Cycle := circleCycle μ₀ δ
  have hC₀ : (L.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C₀ :=
    LinearPMap.isSpectralCycle_circleCycle
      (by rwa [ContinuousLinearMap.spectrum_toPMap_top]) hδ (by linarith)
  let P₀ := (L.toLinearMap.toPMap ⊤).rieszProjection C₀
  let M₀ := LinearMap.range P₀.toLinearMap
  let L_M := LinearPMap.spectralPartOnRange hC₀
  obtain ⟨_, hfinM₀, hdimM₀, hnilp⟩ :=
    range_rieszProjection_eq_maxGenEigenspace_of_isCompactOperator hL hμ₀ hC₀
  have hsphL : Metric.sphere μ₀ δ ⊆ resolventSet ℂ L := fun z hz ↦
    (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff L z).mp
      (Cycle.isIn_iff.mp hC₀.isIn_resolventSet (by rwa [Cycle.trace_circleCycle, abs_of_pos hδ]))
  have hres_cont : ContinuousOn (resolvent L) (Metric.sphere μ₀ δ) :=
    ((L.toLinearMap.toPMap ⊤).analyticOnNhd_resolvent.continuousOn.mono fun z hz ↦
      (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff L z).mpr (hsphL hz)).congr
      fun z hz ↦ (ContinuousLinearMap.resolvent_toPMap_top L (hsphL hz)).symm
  obtain ⟨M₀_res, hM₀_res⟩ := (isCompact_sphere μ₀ δ).exists_bound_of_continuousOn hres_cont
  let M_res : ℝ := max M₀_res 1
  have hMpos : 0 < M_res := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K₁ : ℝ := 2 * δ * M_res ^ 2; have hK₁pos : 0 < K₁ := by positivity
  let C_W : ℝ := (2 * (‖P₀‖ + 1) + 1) * K₁; have hCWpos : 0 < C_W := by positivity
  let ε₀ : ℝ := min 1 (min ((2 * M_res)⁻¹) (min K₁⁻¹ (2 * C_W)⁻¹))
  have hε₀pos : 0 < ε₀ := by positivity
  let K₂ : ℝ := 3 * C_W * (‖L‖ + 1) + 3 / 2 + ‖L‖ * C_W; have hK₂pos : 0 < K₂ := by positivity
  let R : ℝ := max 1 (‖L_M - μ₀ • (1 : M₀ →L[ℂ] M₀)‖ + K₂ * ε₀)
  let K₄ : ℝ := (m : ℝ) * R ^ m * K₂; have hK₄pos : 0 < K₄ := by positivity
  refine ⟨ε₀, hε₀pos, K₄ ^ (1 / (m : ℝ)), Real.rpow_pos_of_pos hK₄pos _, fun T hT ↦ ?_⟩
  have hT_le1 : ‖T - L‖ < 1 := hT.trans_le (min_le_left _ _)
  have hT_M : ‖T - L‖ * M_res < 1 / 2 :=
    (mul_lt_mul_of_pos_right (hT.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      hMpos).trans_eq (by field_simp [hMpos.ne'])
  have hT_K₁ : K₁ * ‖T - L‖ < 1 :=
    (mul_lt_mul_of_pos_left
      (hT.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      hK₁pos).trans_eq (mul_inv_cancel₀ hK₁pos.ne')
  have hT_CW : C_W * ‖T - L‖ < 1 / 2 :=
    (mul_lt_mul_of_pos_left
      (hT.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      hCWpos).trans_eq (by field_simp [hCWpos.ne'])
  obtain ⟨hsphT, hPlip⟩ := rieszProjection_lipschitz_circleCycle hδ hMpos hsphL
    (fun z hz ↦ (hM₀_res z hz).trans (le_max_left _ _)) hT_M
  have hC_T : (T.toLinearMap.toPMap ⊤).IsSpectralCycle (spectrum ℂ T ∩ Metric.ball μ₀ δ) C₀ :=
    isSpectralCycle_circleCycle_of_sphere_subset_resolventSet hδ hsphT
  let P_T := (T.toLinearMap.toPMap ⊤).rieszProjection C₀
  let M_T := LinearMap.range P_T.toLinearMap
  let T_M := LinearPMap.spectralPartOnRange hC_T
  have hPT_norm : ‖P_T‖ ≤ ‖P₀‖ + 1 := by linarith [norm_sub_norm_le P_T P₀, hPlip, hT_K₁]
  have hη_le : (2 * ‖P_T‖ + 1) * ‖P_T - P₀‖ ≤ C_W * ‖T - L‖ := by
    calc (2 * ‖P_T‖ + 1) * ‖P_T - P₀‖
        ≤ (2 * (‖P₀‖ + 1) + 1) * (K₁ * ‖T - L‖) :=
          mul_le_mul (by linarith) hPlip (norm_nonneg _) (by positivity)
      _ = C_W * ‖T - L‖ := by dsimp only [C_W]; ring
  obtain ⟨W, W_inv, hWWi, hWiW, hPTW, hWiPT, hW_norm, _, hW_sub_norm, hWi_sub_norm⟩ :=
    kato_intertwiner_of_idempotents (LinearPMap.rieszProjection_mul_self hC₀)
      (LinearPMap.rieszProjection_mul_self hC_T) hη_le hT_CW
  let eW_to : M₀ →L[ℂ] M_T := (W.comp M₀.subtypeL).codRestrict M_T fun x ↦ by
    obtain ⟨u, hu⟩ := x.2
    have hxP : P₀ (x : V) = (x : V) := by
      have hu' : P₀ u = (x : V) := hu; rw [← hu', LinearPMap.rieszProjection_apply_idem hC₀]
    refine ⟨W (x : V), ?_⟩
    change (P_T * W) (x : V) = W (x : V); rw [hPTW]
    change W (P₀ (x : V)) = W (x : V); rw [hxP]
  let eW_inv : M_T →L[ℂ] M₀ := (W_inv.comp M_T.subtypeL).codRestrict M₀ fun y ↦ by
    obtain ⟨u, hu⟩ := y.2
    have hyP : P_T (y : V) = (y : V) := by
      have hu' : P_T u = (y : V) := hu; rw [← hu', LinearPMap.rieszProjection_apply_idem hC_T]
    refine ⟨W_inv (y : V), ?_⟩
    change (P₀ * W_inv) (y : V) = W_inv (y : V); rw [← hWiPT]
    change W_inv (P_T (y : V)) = W_inv (y : V); rw [hyP]
  let eW : M₀ ≃L[ℂ] M_T := ContinuousLinearEquiv.equivOfInverse eW_to eW_inv
    (fun x ↦ Subtype.ext (DFunLike.congr_fun hWiW (x : V)))
    (fun y ↦ Subtype.ext (DFunLike.congr_fun hWWi (y : V)))
  let B_T : M₀ →L[ℂ] M₀ := eW.symm.conjContinuousAlgEquiv T_M
  have hBT_sub_LM : ‖B_T - L_M‖ ≤ K₂ * ‖T - L‖ := by
    have hTnorm : ‖T‖ ≤ ‖L‖ + 1 := by linarith [norm_sub_norm_le T L]
    let D : V →L[ℂ] V := (W_inv - 1) * T * W + (T - L) * W + L * (W - 1)
    have hDnorm : ‖D‖ ≤ K₂ * ‖T - L‖ := by
      have h1 : ‖(W_inv - 1) * T * W‖ ≤ (3 * C_W * (‖L‖ + 1)) * ‖T - L‖ := by
        calc ‖(W_inv - 1) * T * W‖ ≤ ‖W_inv - 1‖ * ‖T‖ * ‖W‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (2 * (C_W * ‖T - L‖)) * (‖L‖ + 1) * (3 / 2) := by gcongr
          _ = (3 * C_W * (‖L‖ + 1)) * ‖T - L‖ := by ring
      have h2 : ‖(T - L) * W‖ ≤ (3 / 2) * ‖T - L‖ :=
        (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hW_norm (norm_nonneg _)).trans_eq
          (by ring))
      have h3 : ‖L * (W - 1)‖ ≤ (‖L‖ * C_W) * ‖T - L‖ :=
        (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hW_sub_norm (norm_nonneg _)).trans_eq
          (by ring))
      calc ‖D‖ ≤ ‖(W_inv - 1) * T * W‖ + ‖(T - L) * W‖ + ‖L * (W - 1)‖ :=
            (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ (3 * C_W * (‖L‖ + 1)) * ‖T - L‖ + (3 / 2) * ‖T - L‖ + (‖L‖ * C_W) * ‖T - L‖ :=
            add_le_add (add_le_add h1 h2) h3
        _ = K₂ * ‖T - L‖ := by dsimp only [K₂]; ring
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hact : ((B_T - L_M) x : V) = D (x : V) := by
      have hBTx : (B_T x : V) = W_inv (T (W (x : V))) := by
        change W_inv (T_M (eW x) : V) = _; rw [LinearPMap.coe_spectralPartOnRange_apply]; rfl
      change (B_T x : V) - (L_M x : V) = _
      rw [hBTx, LinearPMap.coe_spectralPartOnRange_apply]
      change W_inv (T (W (x : V))) - L (x : V) =
        (W_inv - 1) (T (W (x : V))) + (T - L) (W (x : V)) + L ((W - 1) (x : V))
      simp only [sub_apply, one_apply_eq_self, map_sub]; abel
    change ‖((B_T - L_M) x : V)‖ ≤ K₂ * ‖T - L‖ * ‖(x : V)‖
    rw [hact]; exact (D.le_opNorm (x : V)).trans (mul_le_mul_of_nonneg_right hDnorm (norm_nonneg _))
  have hspecBT : spectrum ℂ B_T = spectrum ℂ T ∩ Metric.ball μ₀ δ := by
    have heq := AlgEquiv.spectrum_eq eW.symm.conjContinuousAlgEquiv.toAlgEquiv T_M
    rw [ContinuousAlgEquiv.coe_toAlgEquiv] at heq
    rw [show B_T = eW.symm.conjContinuousAlgEquiv T_M from rfl, heq,
      LinearPMap.spectrum_spectralPartOnRange hC_T]
  have hfinBT : (spectrum ℂ T ∩ Metric.ball μ₀ δ).Finite := by
    rw [← hspecBT, ContinuousLinearMap.spectrum_eq_spectrum_toLinearMap]
    exact Module.End.finite_spectrum _
  refine ⟨hfinBT, ?_, ?_⟩
  · have hroots_sub : B_T.toLinearMap.charpoly.roots.toFinset = hfinBT.toFinset := by
      ext ν; rw [Multiset.mem_toFinset, hfinBT.mem_toFinset, ← hspecBT,
        ContinuousLinearMap.mem_spectrum_iff_mem_roots_charpoly]
    have hsum_char :
        (∑ ν ∈ hfinBT.toFinset, B_T.toLinearMap.charpoly.rootMultiplicity ν) = algMult L μ₀ := by
      rw [← hroots_sub]; simp_rw [← Polynomial.count_roots]
      rw [Multiset.toFinset_sum_count_eq, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
        LinearMap.charpoly_natDegree, hdimM₀]
    rw [← hsum_char]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    rw [← algMult_eq_charpoly_rootMultiplicity,
      show B_T = eW.symm.conjContinuousAlgEquiv T_M from rfl,
      algMult_conj, algMult_spectralPartOnRange_eq hC_T (hfinBT.mem_toFinset.mp hν)]
  · intro ν hν
    have hBbd : ‖B_T - μ₀ • (1 : M₀ →L[ℂ] M₀)‖ ≤ R := by
      rw [show B_T - μ₀ • (1 : M₀ →L[ℂ] M₀) = (B_T - L_M) + (L_M - μ₀ • 1) by abel]
      have h1 : ‖B_T - L_M‖ ≤ K₂ * ε₀ := hBT_sub_LM.trans (by gcongr)
      calc ‖(B_T - L_M) + (L_M - μ₀ • (1 : M₀ →L[ℂ] M₀))‖
          ≤ ‖B_T - L_M‖ + ‖L_M - μ₀ • (1 : M₀ →L[ℂ] M₀)‖ := norm_add_le _ _
        _ ≤ ‖L_M - μ₀ • (1 : M₀ →L[ℂ] M₀)‖ + K₂ * ε₀ := by linarith
        _ ≤ R := le_max_right _ _
    have hLbd : ‖L_M - μ₀ • (1 : M₀ →L[ℂ] M₀)‖ ≤ R :=
      le_trans (by linarith [mul_pos hK₂pos hε₀pos]) (le_max_right 1 _)
    have hpow_le : ‖ν - μ₀‖ ^ m ≤ K₄ * ‖T - L‖ :=
      (norm_sub_pow_le_of_nilpotent hnilp (le_max_left 1 _) hBbd hLbd (hspecBT.symm ▸ hν)).trans
        ((mul_le_mul_of_nonneg_left hBT_sub_LM (by positivity)).trans_eq (by dsimp only [K₄]; ring))
    have hrpow := Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) m) hpow_le
      (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hm_pos.ne'), Real.rpow_one,
      Real.mul_rpow hK₄pos.le (norm_nonneg _)] at hrpow
    exact hrpow

end LocalPerturbation

/-! ## Section 4: Exponential and geometric convergence of eigenvalue enumerations -/

section GlobalConvergence

/-- Expand a finite set `S : Finset ℂ` into a list repeating each `ν ∈ S` exactly `m ν` times. -/
private def repeatFinset (S : Finset ℂ) (m : ℂ → ℕ) : List ℂ :=
  S.toList.flatMap fun ν ↦ List.replicate (m ν) ν

private lemma count_repeatFinset (S : Finset ℂ) (m : ℂ → ℕ) (μ : ℂ) :
    (repeatFinset S m).count μ = if μ ∈ S then m μ else 0 := by
  classical
  dsimp only [repeatFinset]; rw [List.count_flatMap]
  have hmap : ∀ l : List ℂ, l.Nodup →
      (l.map (List.count μ ∘ fun ν ↦ List.replicate (m ν) ν)).sum =
        if μ ∈ l then m μ else 0 := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl
      simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.mem_cons]
      rw [ih hl.2, List.count_replicate]
      by_cases ha : a = μ
      · subst ha; simp [hl.1]
      · simp [ha, Ne.symm ha]
  rw [hmap S.toList S.nodup_toList]
  by_cases hμ : μ ∈ S <;> simp [hμ]

private lemma length_repeatFinset (S : Finset ℂ) (m : ℂ → ℕ) :
    (repeatFinset S m).length = ∑ ν ∈ S, m ν := by
  dsimp only [repeatFinset]; rw [List.length_flatMap]
  have hmap : (S.toList.map fun ν ↦ (List.replicate (m ν) ν).length).sum =
      (S.toList.map m).sum := by
    congr 1; exact List.map_congr_left fun ν _ ↦ List.length_replicate
  rw [hmap, ← Finset.sum_map_toList]

private lemma mem_repeatFinset_iff (S : Finset ℂ) (m : ℂ → ℕ) (μ : ℂ) :
    μ ∈ repeatFinset S m ↔ μ ∈ S ∧ 0 < m μ := by
  rw [← List.count_pos_iff, count_repeatFinset]; split_ifs with h <;> simp [h]

private def padGapSeq (pref : List ℂ) (G : ℕ) (tail : List ℂ) (k : ℕ) : ℂ :=
  if h₁ : k < pref.length then pref[k]
  else if h₂ : pref.length + G ≤ k ∧ k < pref.length + G + tail.length then
    tail[k - (pref.length + G)]'(by omega)
  else 0

private lemma ncard_getElem_eq (l : List ℂ) (μ : ℂ) :
    {k : ℕ | ∃ h : k < l.length, l[k] = μ}.Finite ∧
      Set.ncard {k : ℕ | ∃ h : k < l.length, l[k] = μ} = l.count μ := by
  classical
  induction l with
  | nil => simp
  | cons a t ih =>
    have hset : {k : ℕ | ∃ h : k < (a :: t).length, (a :: t)[k] = μ} =
        (if a = μ then ({0} : Set ℕ) else ∅) ∪
          Nat.succ '' {k : ℕ | ∃ h : k < t.length, t[k] = μ} := by
      ext k; cases k <;> (by_cases h : a = μ <;> simp [h])
    have hdisj : Disjoint (if a = μ then ({0} : Set ℕ) else ∅)
        (Nat.succ '' {k : ℕ | ∃ h : k < t.length, t[k] = μ}) := by
      rw [Set.disjoint_left]; rintro _ hk₁ ⟨j, _, rfl⟩
      split_ifs at hk₁ with h
      · exact Nat.succ_ne_zero j (Set.mem_singleton_iff.mp hk₁)
      · exact Set.notMem_empty _ hk₁
    have hfin₁ : (if a = μ then ({0} : Set ℕ) else ∅).Finite := by split_ifs <;> simp
    rw [hset, List.count_cons]
    refine ⟨hfin₁.union (ih.1.image _), ?_⟩
    rw [Set.ncard_union_eq hdisj hfin₁ (ih.1.image _),
      Set.ncard_image_of_injective _ Nat.succ_injective, ih.2]
    by_cases h : a = μ
    · simp [h, add_comm]
    · simp [h]

private lemma ncard_padGapSeq_eq (pref : List ℂ) (G : ℕ) (tail : List ℂ) {μ : ℂ} (hμ : μ ≠ 0) :
    {k : ℕ | padGapSeq pref G tail k = μ}.Finite ∧
      Set.ncard {k : ℕ | padGapSeq pref G tail k = μ} = pref.count μ + tail.count μ := by
  let A : Set ℕ := {k : ℕ | ∃ h : k < pref.length, pref[k] = μ}
  let B : Set ℕ := (fun j ↦ pref.length + G + j) '' {j : ℕ | ∃ h : j < tail.length, tail[j] = μ}
  have hset : {k : ℕ | padGapSeq pref G tail k = μ} = A ∪ B := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, A, B]
    unfold padGapSeq; split_ifs with h₁ h₂
    · exact ⟨fun h ↦ Or.inl ⟨h₁, h⟩,
        fun h ↦ h.elim (fun ⟨_, e⟩ ↦ e) (fun ⟨_, _, hj⟩ ↦ by omega)⟩
    · refine ⟨fun h ↦ Or.inr ⟨k - (pref.length + G), ⟨by omega, h⟩, by omega⟩, fun h ↦ ?_⟩
      rcases h with ⟨hlt, _⟩ | ⟨j, ⟨_, he⟩, rfl⟩
      · exact absurd hlt h₁
      · simpa [Nat.add_sub_cancel_left] using he
    · refine ⟨fun h ↦ absurd h.symm hμ, fun h ↦ ?_⟩
      rcases h with ⟨hlt, _⟩ | ⟨j, ⟨hj, _⟩, rfl⟩
      · exact absurd hlt h₁
      · exact absurd ⟨by omega, by omega⟩ h₂
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]; rintro k ⟨hlt, _⟩ ⟨j, _, hEq⟩; dsimp only at hEq; omega
  have hA := ncard_getElem_eq pref μ; have hB₀ := ncard_getElem_eq tail μ
  have hinj : Function.Injective (fun j : ℕ ↦ pref.length + G + j) := fun _ _ h ↦ by
    dsimp only at h; omega
  rw [hset]
  refine ⟨hA.1.union (hB₀.1.image _), ?_⟩
  rw [Set.ncard_union_eq hdisj hA.1 (hB₀.1.image _), hA.2, Set.ncard_image_of_injective _ hinj,
    hB₀.2]

private lemma length_flatMap_range {α : Type*} (b : ℕ → List α) (K : ℕ) :
    ((List.range K).flatMap b).length = ∑ i ∈ Finset.range K, (b i).length := by
  induction K with | zero => simp | succ K ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private lemma count_flatMap_range {α : Type*} [BEq α]
    (b : ℕ → List α) (K : ℕ) (x : α) :
    ((List.range K).flatMap b).count x = ∑ i ∈ Finset.range K, (b i).count x := by
  induction K with | zero => simp | succ K ih => simp [List.range_succ, ih, Finset.sum_range_succ]

private lemma getElem_flatMap_range {α : Type*} (b : ℕ → List α) :
    ∀ K k j, j < K → (hlo : (∑ i ∈ Finset.range j, (b i).length) ≤ k) →
      ∀ (hhi : k < ∑ i ∈ Finset.range (j + 1), (b i).length)
        (hk : k < ((List.range K).flatMap b).length),
      ((List.range K).flatMap b)[k]'hk =
        (b j)[k - ∑ i ∈ Finset.range j, (b i).length]'(by
          rw [Finset.sum_range_succ] at hhi; omega) := by
  intro K; induction K with
  | zero => intro k j hj; omega
  | succ K ih =>
    intro k j hj hlo hhi hk
    have heq : (List.range (K + 1)).flatMap b = (List.range K).flatMap b ++ b K := by
      simp [List.range_succ]
    have hlenK := length_flatMap_range b K
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · have hkK : k < ((List.range K).flatMap b).length := by
        rw [hlenK]; exact hhi.trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono hlt))
      have hget : ((List.range (K + 1)).flatMap b)[k]'hk = ((List.range K).flatMap b)[k]'hkK := by
        simp only [heq]; exact List.getElem_append_left hkK
      rw [hget]; exact ih k j hlt hlo hhi hkK
    · have hgeK : ((List.range j).flatMap b).length ≤ k := by rw [hlenK]; exact hlo
      have hget : ((List.range (j + 1)).flatMap b)[k]'hk =
          (b j)[k - ((List.range j).flatMap b).length]'(by
            rw [Finset.sum_range_succ] at hhi; rw [hlenK]; omega) := by
        simp only [heq]; exact List.getElem_append_right hgeK
      rw [hget]; congr 1; rw [hlenK]

private lemma padGapSeq_mem_block_of_len_eq {b : ℕ → List ℂ} {m : ℕ → ℕ} {K G k j : ℕ}
    {tail : List ℂ} (hj : j < K) (hbl : ∀ i < K, (b i).length = m i)
    (hlo : (∑ i ∈ Finset.range j, m i) ≤ k) (hhi : k < ∑ i ∈ Finset.range (j + 1), m i) :
    padGapSeq ((List.range K).flatMap b) G tail k ∈ b j := by
  have hlen : ((List.range K).flatMap b).length = ∑ i ∈ Finset.range K, m i := by
    rw [length_flatMap_range]; exact Finset.sum_congr rfl fun i hi ↦ hbl i (Finset.mem_range.mp hi)
  have hk : k < ((List.range K).flatMap b).length := by
    rw [hlen]; exact hhi.trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono hj))
  have hlo' : (∑ i ∈ Finset.range j, (b i).length) ≤ k := by
    rw [Finset.sum_congr rfl fun i hi ↦ hbl i ((Finset.mem_range.mp hi).trans hj)]; exact hlo
  have hhi' : k < ∑ i ∈ Finset.range (j + 1), (b i).length := by
    rw [Finset.sum_congr rfl fun i hi ↦ hbl i (Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) hj)]
    exact hhi
  dsimp only [padGapSeq]; rw [dite_eq_left hk, getElem_flatMap_range b K k j hj hlo' hhi' hk]
  exact List.getElem_mem _

/-- Extend an exponential bound valid for `N ≥ N₀` to all `N : ℕ` by enlarging the prefactor. -/
private lemma exists_exp_bound_all_nat {f : ℕ → ℝ} (hf : ∀ N, 0 ≤ f N)
    {N₀ : ℕ} {C₀ α₀ : ℝ} (hC₀ : 0 < C₀) (hα₀ : 0 < α₀)
    (hge : ∀ N, N₀ ≤ N → f N ≤ C₀ * Real.exp (-α₀ * N)) :
    ∃ C' > 0, ∃ α' > 0, ∀ N : ℕ, f N ≤ C' * Real.exp (-α' * N) := by
  let S : ℝ := ∑ n ∈ Finset.range N₀, f n * Real.exp (α₀ * (n : ℝ))
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ mul_nonneg (hf n) (Real.exp_pos _).le
  refine ⟨C₀ + S, by linarith, α₀, hα₀, fun N ↦ ?_⟩
  by_cases hN : N₀ ≤ N
  · exact (hge N hN).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · have hterm : f N * Real.exp (α₀ * (N : ℝ)) ≤ S :=
      Finset.single_le_sum (f := fun n : ℕ ↦ f n * Real.exp (α₀ * (n : ℝ)))
        (fun n _ ↦ mul_nonneg (hf n) (Real.exp_pos _).le)
        (Finset.mem_range.mpr (Nat.lt_of_not_ge hN))
    have hcancel : Real.exp (α₀ * (N : ℝ)) * Real.exp (-α₀ * (N : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc f N = (f N * Real.exp (α₀ * (N : ℝ))) * Real.exp (-α₀ * (N : ℝ)) := by
          rw [mul_assoc, hcancel, mul_one]
      _ ≤ (C₀ + S) * Real.exp (-α₀ * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Build an eigenvalue enumeration of `T` placing its eigenvalues in pairwise-disjoint sets
`B 0, ..., B (K - 1)` into prefix blocks, followed by a zero gap of length `G`, followed by the
remaining nonzero eigenvalues of `T`. -/
private lemma isEigenvalueEnumeration_block_padGapSeq
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {T : V →L[ℂ] V} (hspec : (spectrum ℂ T \ ({0} : Set ℂ)).Finite)
    (K G : ℕ) (B : ℕ → Set ℂ)
    [∀ j, DecidablePred (· ∈ B j)] [DecidablePred (fun ν ↦ ∀ j < K, ν ∉ B j)]
    (hBdisj : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (B i) (B j)) :
    IsEigenvalueEnumeration T
      (padGapSeq
        ((List.range K).flatMap fun j ↦ repeatFinset (hspec.toFinset.filter (· ∈ B j)) (algMult T))
        G (repeatFinset (hspec.toFinset.filter fun ν ↦ ∀ j < K, ν ∉ B j) (algMult T))) := by
  intro μ hμ
  obtain ⟨hfin_eq, hcard⟩ := ncard_padGapSeq_eq _ G _ hμ
  refine ⟨hfin_eq, hcard.trans ?_⟩
  rw [count_flatMap_range]; simp_rw [count_repeatFinset]
  by_cases hμspec : μ ∈ spectrum ℂ T
  · have hμS : μ ∈ hspec.toFinset := hspec.mem_toFinset.mpr ⟨hμspec, hμ⟩
    by_cases hex : ∃ j < K, μ ∈ B j
    · obtain ⟨j₀, hj₀K, hμB₀⟩ := hex
      have hsum : (∑ j ∈ Finset.range K,
          if μ ∈ hspec.toFinset.filter (· ∈ B j) then algMult T μ else 0) = algMult T μ := by
        rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ by
          have hnot : μ ∉ hspec.toFinset.filter (· ∈ B j) := fun hm ↦
            Set.disjoint_left.mp (hBdisj j (Finset.mem_range.mp hj) j₀ hj₀K hne)
              (Finset.mem_filter.mp hm).2 hμB₀
          simp [hnot]) (fun hnot ↦ absurd (Finset.mem_range.mpr hj₀K) hnot)]
        simp [Finset.mem_filter.mpr ⟨hμS, hμB₀⟩]
      have hnot_out : μ ∉ hspec.toFinset.filter (fun ν ↦ ∀ j < K, ν ∉ B j) :=
        fun hm ↦ (Finset.mem_filter.mp hm).2 j₀ hj₀K hμB₀
      rw [hsum, ite_eq_right hnot_out, add_zero]
    · push Not at hex
      rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [show μ ∉ hspec.toFinset.filter (· ∈ B j) from
          fun hm ↦ hex j (Finset.mem_range.mp hj) (Finset.mem_filter.mp hm).2],
        ite_eq_left (Finset.mem_filter.mpr ⟨hμS, hex⟩), zero_add]
  · have hnotS : μ ∉ hspec.toFinset := fun hm ↦ hμspec (hspec.mem_toFinset.mp hm).1
    rw [Finset.sum_eq_zero fun j _ ↦ by
      simp [show μ ∉ hspec.toFinset.filter (· ∈ B j) from
        fun hm ↦ hnotS (Finset.mem_filter.mp hm).1],
      ite_eq_right (fun hm ↦ hnotS (Finset.mem_filter.mp hm).1), add_zero,
      algMult_eq_zero_of_notMem_spectrum hμspec]

/-- Local exponential eigenvalue matching data bundled for a single isolated nonzero eigenvalue. -/
private structure LocalExpMatch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : ℕ → V →L[ℂ] V) (L : V →L[ℂ] V) (μ₀ : ℂ) where
  δ : ℝ
  hδ : 0 < δ
  hiso : Metric.ball μ₀ (2 * δ) ∩ spectrum ℂ L = {μ₀}
  h0not : (0 : ℂ) ∉ Metric.closedBall μ₀ δ
  N₀ : ℕ
  C_loc : ℝ
  α_loc : ℝ
  hC_loc : 0 < C_loc
  hα_loc : 0 < α_loc
  hmatch : ∀ N ≥ N₀, ∃ hfin : (spectrum ℂ (F N) ∩ Metric.ball μ₀ δ).Finite,
    (∑ ν ∈ hfin.toFinset, algMult (F N) ν) = algMult L μ₀ ∧
    ∀ ν ∈ spectrum ℂ (F N) ∩ Metric.ball μ₀ δ, ‖ν - μ₀‖ ≤ C_loc * Real.exp (-α_loc * N)

private lemma nonempty_localExpMatch
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : ℕ → V →L[ℂ] V} {L : V →L[ℂ] V} (hL : IsCompactOperator L)
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hbound : ∀ N, ‖F N - L‖ ≤ C * Real.exp (-α * N))
    {μ₀ : ℂ} (hspec : μ₀ ∈ spectrum ℂ L) (hμ₀ : μ₀ ≠ 0) :
    Nonempty (LocalExpMatch F L μ₀) := by
  obtain ⟨δ, hδ, hiso, _, h0not⟩ := exists_isolating_ball_of_isCompactOperator hL hspec hμ₀
  obtain ⟨ε₀, hε₀, K, hK, hpert⟩ := exists_local_riesz_eigenvalue_perturbation hL hμ₀ hδ hiso
  have hm_pos : 0 < algMult L μ₀ := (algMult_pos_iff_mem_spectrum hL hμ₀).mpr hspec
  let m : ℕ := algMult L μ₀
  have htend : Tendsto (fun N : ℕ ↦ C * Real.exp (-α * (N : ℝ))) atTop (𝓝 0) := by
    have h1 := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) ε₀ hε₀
  refine ⟨⟨δ, hδ, hiso, h0not, N₀, K * C ^ (1 / (m : ℝ)), α / (m : ℝ),
    by positivity, by positivity, fun N hN ↦ ?_⟩⟩
  have hFN_lt : ‖F N - L‖ < ε₀ := by
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hC (Real.exp_pos _))] at hlt
    exact (hbound N).trans_lt hlt
  obtain ⟨hfin, hsum, hnu⟩ := hpert (F N) hFN_lt
  refine ⟨hfin, hsum, fun ν hν ↦ (hnu ν hν).trans ?_⟩
  have h2 := Real.rpow_le_rpow (norm_nonneg _) (hbound N) (show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity)
  refine (mul_le_mul_of_nonneg_left h2 hK.le).trans_eq ?_
  rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul, ← mul_assoc]
  congr 2; ring

private lemma disjoint_ball_of_double_isolating {S : Set ℂ} {μ₁ μ₂ : ℂ} {δ₁ δ₂ : ℝ}
    (h₁ : μ₁ ∈ S) (h₂ : μ₂ ∈ S) (hne : μ₁ ≠ μ₂)
    (hiso₁ : Metric.ball μ₁ (2 * δ₁) ∩ S = {μ₁})
    (hiso₂ : Metric.ball μ₂ (2 * δ₂) ∩ S = {μ₂}) :
    Disjoint (Metric.ball μ₁ δ₁) (Metric.ball μ₂ δ₂) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  have hd₁ : 2 * δ₁ ≤ dist μ₂ μ₁ := by
    by_contra hlt; push Not at hlt
    have hm : μ₂ ∈ ({μ₁} : Set ℂ) := hiso₁ ▸ ⟨Metric.mem_ball.mpr hlt, h₂⟩
    exact hne.symm hm
  have hd₂ : 2 * δ₂ ≤ dist μ₁ μ₂ := by
    by_contra hlt; push Not at hlt
    have hm : μ₁ ∈ ({μ₂} : Set ℂ) := hiso₂ ▸ ⟨Metric.mem_ball.mpr hlt, h₁⟩
    exact hne hm
  have htri : dist μ₁ μ₂ ≤ dist μ₁ z + dist z μ₂ := dist_triangle _ _ _
  rw [dist_comm μ₁ z] at htri; rw [Metric.mem_ball] at hz₁ hz₂; rw [dist_comm μ₂ μ₁] at hd₁
  linarith

private lemma length_block_eq_of_ball_sum
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {T : V →L[ℂ] V} (hspecT : (spectrum ℂ T \ ({0} : Set ℂ)).Finite)
    {B : Set ℂ} (hB0 : (0 : ℂ) ∉ B) {m : ℕ}
    (hfinB : (spectrum ℂ T ∩ B).Finite) (hsum : (∑ ν ∈ hfinB.toFinset, algMult T ν) = m)
    [DecidablePred (· ∈ B)] :
    (repeatFinset (hspecT.toFinset.filter (· ∈ B)) (algMult T)).length = m := by
  rw [length_repeatFinset]
  have hfeq : hspecT.toFinset.filter (· ∈ B) = hfinB.toFinset := by
    ext ν; simp only [Finset.mem_filter, hspecT.mem_toFinset, hfinB.mem_toFinset,
      Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨⟨hs, _⟩, hb⟩ ↦ ⟨hs, hb⟩, fun ⟨hs, hb⟩ ↦ ⟨⟨hs, fun h0 ↦ hB0 (h0 ▸ hb)⟩, hb⟩⟩
  rw [hfeq, hsum]

/-- Given `k < ∑ i < K, m i`, find the unique block `j < K` with `S j ≤ k < S (j + 1)`. -/
private lemma exists_block_of_lt_sum (m : ℕ → ℕ) {K k : ℕ}
    (hk : k < ∑ i ∈ Finset.range K, m i) :
    ∃ j < K, (∑ i ∈ Finset.range j, m i) ≤ k ∧ k < ∑ i ∈ Finset.range (j + 1), m i := by
  classical
  have hex : ∃ t, k < ∑ i ∈ Finset.range t, m i := ⟨K, hk⟩
  let t := Nat.find hex
  have ht : k < ∑ i ∈ Finset.range t, m i := Nat.find_spec hex
  have htpos : 0 < t := by
    by_contra h0; have : t = 0 := Nat.eq_zero_of_not_pos h0; simp [this] at ht
  have htle : t ≤ K := Nat.find_min' hex hk
  refine ⟨t - 1, by omega,
    Nat.le_of_not_lt (Nat.find_min hex (Nat.sub_lt htpos zero_lt_one)), ?_⟩
  rwa [show t - 1 + 1 = t from Nat.sub_add_cancel htpos]

/-- Case A of `exists_eigenvalue_enumeration_exp_convergence`: `L` has finitely many nonzero
spectral values. -/
private lemma exp_convergence_finite_case
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (F : ℕ → V →L[ℂ] V) (L : V →L[ℂ] V) (hL : IsCompactOperator L)
    (hfin : ∀ N, FiniteDimensional ℂ (LinearMap.range (F N).toLinearMap))
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hbound : ∀ N, ‖F N - L‖ ≤ C * Real.exp (-α * N))
    (hfinL : (spectrum ℂ L \ {0}).Finite) :
    ∃ (lamL : ℕ → ℂ) (lamF : ℕ → ℕ → ℂ),
      IsEigenvalueEnumeration L lamL ∧ (∀ N, IsEigenvalueEnumeration (F N) (lamF N)) ∧
      (∀ k, ∃ C' > 0, ∃ α' > 0, ∀ N : ℕ, ‖lamF N k - lamL k‖ ≤ C' * Real.exp (-α' * N)) := by
  classical
  let hspecF := fun N ↦ finite_spectrum_sdiff_zero_of_finiteDimensional_range (hfin N)
  let SL : Finset ℂ := hfinL.toFinset
  let J : ℕ := SL.card
  let eJ : Fin J ≃ SL := SL.equivFin.symm
  let μ : ℕ → ℂ := fun j ↦ if hj : j < J then (eJ ⟨j, hj⟩ : ℂ) else 0
  have hμ_spec : ∀ j < J, μ j ∈ spectrum ℂ L ∧ μ j ≠ 0 := fun j hj ↦ by
    simpa [μ, hj, SL] using hfinL.mem_toFinset.mp (eJ ⟨j, hj⟩).2
  have hμ_inj : ∀ i < J, ∀ j < J, μ i = μ j → i = j := fun i hi j hj heq ↦ by
    simp only [μ, hi, hj, dite_true] at heq; exact congrArg Fin.val (eJ.injective (Subtype.ext heq))
  have hμ_surj : ∀ ν ∈ spectrum ℂ L \ {0}, ∃ j < J, μ j = ν := fun ν hν ↦ by
    let x : SL := ⟨ν, hfinL.mem_toFinset.mpr hν⟩
    exact ⟨(eJ.symm x).1, (eJ.symm x).2, by simp [μ, (eJ.symm x).2, x]⟩
  let d : ∀ j : Fin J, LocalExpMatch F L (μ j.1) := fun j ↦
    Classical.choice (nonempty_localExpMatch hL hC hα hbound
      (hμ_spec j.1 j.2).1 (hμ_spec j.1 j.2).2)
  let B : ℕ → Set ℂ := fun j ↦ if hj : j < J then Metric.ball (μ j) (d ⟨j, hj⟩).δ else ∅
  let N₀ : ℕ → ℕ := fun j ↦ if hj : j < J then (d ⟨j, hj⟩).N₀ else 0
  have hB0 : ∀ j < J, (0 : ℂ) ∉ B j := fun j hj h0 ↦
    (d ⟨j, hj⟩).h0not (Metric.ball_subset_closedBall (by simpa [B, hj] using h0))
  have hBdisj : ∀ i < J, ∀ j < J, i ≠ j → Disjoint (B i) (B j) := fun i hi j hj hne ↦ by
    simp only [B, hi, hj, dite_true]
    exact disjoint_ball_of_double_isolating (hμ_spec i hi).1 (hμ_spec j hj).1
      (fun h ↦ hne (hμ_inj i hi j hj h)) (d ⟨i, hi⟩).hiso (d ⟨j, hj⟩).hiso
  let m : ℕ → ℕ := fun j ↦ algMult L (μ j)
  let prefL : List ℂ := (List.range J).flatMap fun j ↦ List.replicate (m j) (μ j)
  let lamL : ℕ → ℂ := padGapSeq prefL 0 []
  let N_all : ℕ := (Finset.range J).sup N₀
  let blockF : ℕ → ℕ → List ℂ := fun N j ↦
    repeatFinset ((hspecF N).toFinset.filter (· ∈ B j)) (algMult (F N))
  let tailF : ℕ → List ℂ := fun N ↦
    repeatFinset ((hspecF N).toFinset.filter fun ν ↦ ∀ j < J, ν ∉ B j) (algMult (F N))
  let lamF : ℕ → ℕ → ℂ := fun N ↦
    if N_all ≤ N then padGapSeq ((List.range J).flatMap (blockF N)) N (tailF N)
    else padGapSeq [] 0 (repeatFinset (hspecF N).toFinset (algMult (F N)))
  have hblock_len : ∀ N, N_all ≤ N → ∀ i < J, (blockF N i).length = m i := fun N hN i hi ↦ by
    have hNi : (d ⟨i, hi⟩).N₀ ≤ N := by
      simpa [N₀, hi] using (Finset.le_sup (f := N₀) (Finset.mem_range.mpr hi)).trans hN
    obtain ⟨hfinB, hsumB, _⟩ := (d ⟨i, hi⟩).hmatch N hNi
    have hBeq : B i = Metric.ball (μ i) (d ⟨i, hi⟩).δ := by simp [B, hi]
    refine length_block_eq_of_ball_sum (hspecF N) (hB0 i hi) (hBeq.symm ▸ hfinB) ?_
    convert hsumB using 2; ext ν; simp [hBeq]
  refine ⟨lamL, lamF, ?_, ?_, ?_⟩
  · intro ν hν
    obtain ⟨hfin_eq, hcard⟩ := ncard_padGapSeq_eq prefL 0 [] hν
    refine ⟨hfin_eq, hcard.trans ?_⟩
    rw [List.count_nil, add_zero, count_flatMap_range]; simp_rw [List.count_replicate]
    by_cases hνspec : ν ∈ spectrum ℂ L
    · obtain ⟨j₀, hj₀, rfl⟩ := hμ_surj ν ⟨hνspec, hν⟩
      rw [Finset.sum_eq_single j₀ (fun j hj hne ↦ by
        simp [show μ j ≠ μ j₀ from fun h ↦ hne (hμ_inj j (Finset.mem_range.mp hj) j₀ hj₀ h)])
        (fun hnot ↦ absurd (Finset.mem_range.mpr hj₀) hnot)]
      simp [m]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [show μ j ≠ ν from fun h ↦ hνspec (h ▸ (hμ_spec j (Finset.mem_range.mp hj)).1)],
        algMult_eq_zero_of_notMem_spectrum hνspec]
  · intro N; dsimp only [lamF]; split_ifs with hN
    · exact isEigenvalueEnumeration_block_padGapSeq (hspecF N) J N B hBdisj
    · intro ν hν
      obtain ⟨hfin_eq, hcard⟩ :=
        ncard_padGapSeq_eq [] 0 (repeatFinset (hspecF N).toFinset (algMult (F N))) hν
      refine ⟨hfin_eq, hcard.trans ?_⟩
      rw [List.count_nil, zero_add, count_repeatFinset]
      by_cases hνspec : ν ∈ spectrum ℂ (F N)
      · simp [(hspecF N).mem_toFinset.mpr ⟨hνspec, hν⟩]
      · rw [ite_eq_right (fun hm ↦ hνspec ((hspecF N).mem_toFinset.mp hm).1),
          algMult_eq_zero_of_notMem_spectrum hνspec]
  · intro k
    have hlenL : prefL.length = ∑ i ∈ Finset.range J, m i := by
      dsimp only [prefL]; rw [length_flatMap_range]
      exact Finset.sum_congr rfl fun _ _ ↦ List.length_replicate
    by_cases hk : k < ∑ i ∈ Finset.range J, m i
    · obtain ⟨j, hjJ, hlo, hhi⟩ := exists_block_of_lt_sum m hk
      have hlamL_k : lamL k = μ j := (List.mem_replicate.mp <|
        padGapSeq_mem_block_of_len_eq (b := fun i ↦ List.replicate (m i) (μ i))
          hjJ (fun _ _ ↦ List.length_replicate) hlo hhi).2
      refine exists_exp_bound_all_nat (fun _ ↦ norm_nonneg _) (N₀ := N_all)
        (d ⟨j, hjJ⟩).hC_loc (d ⟨j, hjJ⟩).hα_loc fun N hN ↦ ?_
      have hlamF_mem : lamF N k ∈ blockF N j := by
        dsimp only [lamF]; rw [ite_eq_left hN]
        exact padGapSeq_mem_block_of_len_eq hjJ (hblock_len N hN) hlo hhi
      have hm := ((mem_repeatFinset_iff _ _ _).mp hlamF_mem).1
      rw [Finset.mem_filter, (hspecF N).mem_toFinset] at hm
      have hNj : (d ⟨j, hjJ⟩).N₀ ≤ N := by
        simpa [N₀, hjJ] using (Finset.le_sup (f := N₀) (Finset.mem_range.mpr hjJ)).trans hN
      obtain ⟨_, _, hbd_j⟩ := (d ⟨j, hjJ⟩).hmatch N hNj
      rw [hlamL_k]; exact hbd_j (lamF N k) ⟨hm.1.1, by simpa [B, hjJ] using hm.2⟩
    · have hlamL_k : lamL k = 0 := by
        dsimp only [lamL, padGapSeq]
        rw [dite_eq_right (by rw [hlenL]; exact hk), dite_eq_right (by simp)]
      refine exists_exp_bound_all_nat (fun _ ↦ norm_nonneg _)
        (N₀ := max N_all (k + 1)) zero_lt_one zero_lt_one fun N hN ↦ ?_
      have hN_all : N_all ≤ N := (le_max_left _ _).trans hN
      have hkN : k < N := Nat.lt_of_succ_le ((le_max_right _ _).trans hN)
      have hprefF_len : ((List.range J).flatMap (blockF N)).length = ∑ i ∈ Finset.range J, m i := by
        rw [length_flatMap_range]
        exact Finset.sum_congr rfl fun i hi ↦ hblock_len N hN_all i (Finset.mem_range.mp hi)
      have hlamF_k : lamF N k = 0 := by
        dsimp only [lamF]; rw [ite_eq_left hN_all]; unfold padGapSeq
        rw [dite_eq_right (by rw [hprefF_len]; exact hk),
          dite_eq_right (by rw [hprefF_len]; omega)]
      rw [hlamF_k, hlamL_k, sub_self, norm_zero]; positivity

/-- Case B of `exists_eigenvalue_enumeration_exp_convergence`: `L` has infinitely many distinct
nonzero spectral values. -/
private lemma exp_convergence_infinite_case
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (F : ℕ → V →L[ℂ] V) (L : V →L[ℂ] V) (hL : IsCompactOperator L)
    (hfin : ∀ N, FiniteDimensional ℂ (LinearMap.range (F N).toLinearMap))
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hbound : ∀ N, ‖F N - L‖ ≤ C * Real.exp (-α * N))
    (hinfL : ¬ (spectrum ℂ L \ {0}).Finite) :
    ∃ (lamL : ℕ → ℂ) (lamF : ℕ → ℕ → ℂ),
      IsEigenvalueEnumeration L lamL ∧ (∀ N, IsEigenvalueEnumeration (F N) (lamF N)) ∧
      (∀ k, ∃ C' > 0, ∃ α' > 0, ∀ N : ℕ, ‖lamF N k - lamL k‖ ≤ C' * Real.exp (-α' * N)) := by
  classical
  let nzSpec : Set ℂ := spectrum ℂ L \ {0}
  let hspecF := fun N ↦ finite_spectrum_sdiff_zero_of_finiteDimensional_range (hfin N)
  have _ : Countable nzSpec := (hL.countable_spectrum.mono Set.sdiff_subset).to_subtype
  have _ : Infinite nzSpec := Set.infinite_coe_iff.mpr hinfL
  have _ : Encodable nzSpec := Encodable.ofCountable nzSpec
  have _ : Denumerable nzSpec := Denumerable.ofEncodableOfInfinite nzSpec
  let eN : ℕ ≃ nzSpec := (Denumerable.eqv nzSpec).symm
  let μ : ℕ → ℂ := fun j ↦ (eN j : ℂ)
  have hμ_spec : ∀ j, μ j ∈ spectrum ℂ L ∧ μ j ≠ 0 := fun j ↦ (eN j).2
  have hμ_inj : Function.Injective μ := Subtype.coe_injective.comp eN.injective
  have hμ_surj : ∀ ν ∈ nzSpec, ∃ j, μ j = ν := fun ν hν ↦
    ⟨eN.symm ⟨ν, hν⟩, congrArg Subtype.val (eN.apply_symm_apply ⟨ν, hν⟩)⟩
  let d : ∀ j : ℕ, LocalExpMatch F L (μ j) := fun j ↦
    Classical.choice (nonempty_localExpMatch hL hC hα hbound (hμ_spec j).1 (hμ_spec j).2)
  let B : ℕ → Set ℂ := fun j ↦ Metric.ball (μ j) (d j).δ
  have hB0 : ∀ j, (0 : ℂ) ∉ B j := fun j h0 ↦ (d j).h0not (Metric.ball_subset_closedBall h0)
  have hBdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j) := fun i j hne ↦
    disjoint_ball_of_double_isolating (hμ_spec i).1 (hμ_spec j).1
      (fun h ↦ hne (hμ_inj h)) (d i).hiso (d j).hiso
  let m : ℕ → ℕ := fun j ↦ algMult L (μ j)
  have hm_pos : ∀ j, 0 < m j := fun j ↦
    (algMult_pos_iff_mem_spectrum hL (hμ_spec j).2).mpr (hμ_spec j).1
  let S : ℕ → ℕ := fun k ↦ ∑ i ∈ Finset.range k, m i
  have hS_ge : ∀ k, k ≤ S k := fun k ↦ by
    induction k with
    | zero => simp [S]
    | succ k ih => dsimp only [S] at ih ⊢; rw [Finset.sum_range_succ]; have := hm_pos k; omega
  have hblock_exists : ∀ k : ℕ, ∃ j : ℕ, S j ≤ k ∧ k < S (j + 1) := fun k ↦ by
    obtain ⟨j, _, hlo, hhi⟩ := exists_block_of_lt_sum m
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hS_ge (k + 1)))
    exact ⟨j, hlo, hhi⟩
  have hS_mono : Monotone S := fun _ _ hab ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  let blockIdx : ℕ → ℕ := fun k ↦ (hblock_exists k).choose
  have hblockIdx_spec : ∀ k, S (blockIdx k) ≤ k ∧ k < S (blockIdx k + 1) := fun k ↦
    (hblock_exists k).choose_spec
  let lamL : ℕ → ℂ := fun k ↦ μ (blockIdx k)
  let K : ℕ → ℕ := fun N ↦
    ((Finset.range (N + 1)).filter fun k ↦ ∀ j < k, (d j).N₀ ≤ N).sup id
  have hK_prop : ∀ N j, j < K N → (d j).N₀ ≤ N := fun N j hj ↦ by
    let A := (Finset.range (N + 1)).filter fun k ↦ ∀ i < k, (d i).N₀ ≤ N
    have h0A : 0 ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), fun i hi ↦ by omega⟩
    obtain ⟨k, hkA, hkmax⟩ := Finset.exists_mem_eq_sup A ⟨0, h0A⟩ id
    have hKN : K N = k := hkmax
    rw [hKN] at hj; exact (Finset.mem_filter.mp hkA).2 j hj
  let blockF : ℕ → ℕ → List ℂ := fun N j ↦
    repeatFinset ((hspecF N).toFinset.filter (· ∈ B j)) (algMult (F N))
  let tailF : ℕ → List ℂ := fun N ↦
    repeatFinset ((hspecF N).toFinset.filter fun ν ↦ ∀ j < K N, ν ∉ B j) (algMult (F N))
  let lamF : ℕ → ℕ → ℂ := fun N ↦
    padGapSeq ((List.range (K N)).flatMap (blockF N)) 0 (tailF N)
  refine ⟨lamL, lamF, ?_, ?_, ?_⟩
  · intro ν hν
    by_cases hνspec : ν ∈ spectrum ℂ L
    · obtain ⟨j₀, rfl⟩ := hμ_surj ν ⟨hνspec, hν⟩
      have hset : {k : ℕ | lamL k = μ j₀} = Set.Ico (S j₀) (S (j₀ + 1)) := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_Ico, lamL]; constructor
        · intro heq; rw [← hμ_inj heq]; exact hblockIdx_spec k
        · rintro ⟨hlo, hhi⟩
          have hidx : blockIdx k = j₀ := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : S (blockIdx k + 1) ≤ S j₀ := hS_mono hlt
              have := (hblockIdx_spec k).2; omega
            · have : S (j₀ + 1) ≤ S (blockIdx k) := hS_mono hgt
              have := (hblockIdx_spec k).1; omega
          rw [hidx]
      rw [hset]
      refine ⟨Set.finite_Ico _ _, ?_⟩
      rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
      dsimp only [S]; rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
    · have hset : {k : ℕ | lamL k = ν} = ∅ := by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, lamL]
        exact fun heq ↦ hνspec (heq ▸ (hμ_spec (blockIdx k)).1)
      rw [hset, Set.ncard_empty, algMult_eq_zero_of_notMem_spectrum hνspec]
      exact ⟨Set.finite_empty, rfl⟩
  · intro N
    exact isEigenvalueEnumeration_block_padGapSeq (hspecF N) (K N) 0 B
      (fun i _ j _ hne ↦ hBdisj i j hne)
  · intro k
    let j := blockIdx k
    refine exists_exp_bound_all_nat (fun _ ↦ norm_nonneg _)
      (N₀ := max (j + 1) ((Finset.range (j + 1)).sup fun i ↦ (d i).N₀))
      (d j).hC_loc (d j).hα_loc fun N hN ↦ ?_
    have hj_lt_K : j < K N := by
      have hmem : j + 1 ∈ (Finset.range (N + 1)).filter fun t ↦ ∀ i < t, (d i).N₀ ≤ N := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun i hi ↦ ?_⟩
        · have : j + 1 ≤ N := (le_max_left _ _).trans hN; omega
        · exact ((Finset.le_sup (f := fun i ↦ (d i).N₀) (Finset.mem_range.mpr hi)).trans
            (le_max_right _ _)).trans hN
      have hle : j + 1 ≤ K N := Finset.le_sup (f := id) hmem; omega
    have hblock_len : ∀ i < K N, (blockF N i).length = m i := fun i hi ↦ by
      obtain ⟨hfinB, hsumB, _⟩ := (d i).hmatch N (hK_prop N i hi)
      exact length_block_eq_of_ball_sum (hspecF N) (hB0 i) hfinB hsumB
    have hlamF_mem : lamF N k ∈ blockF N j :=
      padGapSeq_mem_block_of_len_eq hj_lt_K hblock_len (hblockIdx_spec k).1 (hblockIdx_spec k).2
    have hm := ((mem_repeatFinset_iff _ _ _).mp hlamF_mem).1
    rw [Finset.mem_filter, (hspecF N).mem_toFinset] at hm
    obtain ⟨_, _, hbd_j⟩ := (d j).hmatch N (hK_prop N j hj_lt_K)
    exact hbd_j (lamF N k) ⟨hm.1.1, hm.2⟩

/-- **Exponential convergence of eigenvalue enumerations.** Let `F N : V →L[ℂ] V` be a sequence of
finite-rank bounded operators on a complex Banach space converging exponentially in operator norm
to `L : V →L[ℂ] V` (`‖F N - L‖ ≤ C * exp (-α * N)` with `C > 0`, `α > 0`). Then there exist
eigenvalue enumerations `lamL` of `L` and `lamF N` of `F N` (taking algebraic multiplicities into
account) such that for every `k : ℕ` there exist `C' > 0` and `α' > 0` with
`‖lamF N k - lamL k‖ ≤ C' * exp (-α' * N)` for all `N : ℕ`. -/
theorem exists_eigenvalue_enumeration_exp_convergence
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (F : ℕ → V →L[ℂ] V) (L : V →L[ℂ] V)
    (hfin : ∀ N, FiniteDimensional ℂ (LinearMap.range (F N).toLinearMap))
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hbound : ∀ N, ‖F N - L‖ ≤ C * Real.exp (-α * N)) :
    ∃ (lamL : ℕ → ℂ) (lamF : ℕ → ℕ → ℂ),
      IsEigenvalueEnumeration L lamL ∧
      (∀ N, IsEigenvalueEnumeration (F N) (lamF N)) ∧
      (∀ k, ∃ C' > 0, ∃ α' > 0, ∀ N : ℕ, ‖lamF N k - lamL k‖ ≤ C' * Real.exp (-α' * N)) := by
  have htend_F : Tendsto F atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_natCast_atTop_atTop)).const_mul C
  have hL : IsCompactOperator L := isCompactOperator_of_tendsto htend_F
    (.of_forall fun N ↦ isCompactOperator_of_finiteDimensional_range (hfin N))
  by_cases hfinL : (spectrum ℂ L \ {0}).Finite
  · exact exp_convergence_finite_case F L hL hfin hC hα hbound hfinL
  · exact exp_convergence_infinite_case F L hL hfin hC hα hbound hfinL

/-- **Geometric convergence of eigenvalue enumerations.** Base-`b` reformulation of
`exists_eigenvalue_enumeration_exp_convergence`: if `‖F N - L‖ ≤ C * b ^ N` with `C > 0` and
`0 < b < 1`, then there exist eigenvalue enumerations `lamL` of `L` and `lamF N` of `F N` such
that for every `k : ℕ` there exist `C' > 0` and `0 < b' < 1` with
`‖lamF N k - lamL k‖ ≤ C' * b' ^ N` for all `N : ℕ`. -/
theorem exists_eigenvalue_enumeration_geom_convergence
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (F : ℕ → V →L[ℂ] V) (L : V →L[ℂ] V)
    (hfin : ∀ N, FiniteDimensional ℂ (LinearMap.range (F N).toLinearMap))
    {C b : ℝ} (hC : 0 < C) (hb0 : 0 < b) (hb1 : b < 1)
    (hbound : ∀ N, ‖F N - L‖ ≤ C * b ^ N) :
    ∃ (lamL : ℕ → ℂ) (lamF : ℕ → ℕ → ℂ),
      IsEigenvalueEnumeration L lamL ∧ (∀ N, IsEigenvalueEnumeration (F N) (lamF N)) ∧
      (∀ k, ∃ C' > 0, ∃ b' : ℝ, 0 < b' ∧ b' < 1 ∧
        ∀ N : ℕ, ‖lamF N k - lamL k‖ ≤ C' * b' ^ N) := by
  have hα : 0 < -Real.log b := neg_pos.mpr (Real.log_neg hb0 hb1)
  have hbound' : ∀ N : ℕ, ‖F N - L‖ ≤ C * Real.exp (-(-Real.log b) * N) := fun N ↦ by
    rw [show Real.exp (-(-Real.log b) * (N : ℝ)) = b ^ N by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hb0]]
    exact hbound N
  obtain ⟨lamL, lamF, hL, hF, hconv⟩ :=
    exists_eigenvalue_enumeration_exp_convergence F L hfin hC hα hbound'
  refine ⟨lamL, lamF, hL, hF, fun k ↦ ?_⟩
  obtain ⟨C', hC', α', hα', hbd⟩ := hconv k
  refine ⟨C', hC', Real.exp (-α'), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα'),
    fun N ↦ by
      rw [show (Real.exp (-α')) ^ N = Real.exp (-α' * (N : ℝ)) by
        rw [← Real.exp_nat_mul]; congr 1; ring]
      exact hbd N⟩

end GlobalConvergence

end Papers.arxiv_2404_08512

end

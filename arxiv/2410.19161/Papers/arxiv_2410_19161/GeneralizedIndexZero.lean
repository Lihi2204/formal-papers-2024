module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
public import Papers.arxiv_2410_19161.Defs

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Fredholm.Adjoint
import Papers.arxiv_2410_19161.Preliminaries
import Papers.arxiv_2410_19161.GoodPaths
import Papers.arxiv_2410_19161.Duality
import Papers.arxiv_2410_19161.AdmissiblePaths

/-!
# Operators of Generalized Index Zero, Sharpened Polar Decomposition, and Existence of Good Paths

This module formalizes Section 2.3 of Falkowski and Lidgren (`arXiv:2410.19161v1`), together with
the finite-dimensional corollaries of Section 2.1 and Introduction Theorems 1.1, 1.2, and 1.5,
under standard Lean axioms.

On Banach spaces, an operator `Z : X →L[ℂ] X` has generalized index zero (`IsGenIndexZero Z`) when
its kernel and cokernel are continuously linearly isomorphic; this forces `range Z` to be closed
and places `frakCPrime Z` in natural bijection with `ker Z ≃L[ℂ] (X ⧸ range Z)`. On Hilbert spaces,
combining the self-adjoint block good-path construction with a sharpened invertible polar
decomposition `Z = U * Z.modulus` shows that `frakCInv Z = frakCPrime Z` is nonempty for every
generalized-index-zero operator `Z`, yielding `frakSIdCup Z = frakSKer Z` and almost-everywhere
blow-up of similarity conjugates near non-zero singular operators in finite dimensions.

## Main declarations

* `Papers.«arxiv-2410.19161».isGenIndexZero_of_finrank_eq`,
  `Papers.«arxiv-2410.19161».isGenIndexZero_of_finiteDimensional`,
  `Papers.«arxiv-2410.19161».IsGenIndexZero.isClosed_range`: index-zero and finite-dimensional
  sufficiency and closed-range necessity for `IsGenIndexZero`.
* `Papers.«arxiv-2410.19161».frakCPrimeEquiv`,
  `Papers.«arxiv-2410.19161».isGenIndexZero_iff_frakCPrime_nonempty`,
  `Papers.«arxiv-2410.19161».frakCPrime_unit_mul`,
  `Papers.«arxiv-2410.19161».isGenIndexZero_unit_mul_iff`: canonical bijection between
  `frakCPrime Z` and `ker Z ≃L[ℂ] (X ⧸ range Z)` and invertible-multiplication laws.
* `Papers.«arxiv-2410.19161».isGenIndexZero_iff_isClosed_range_of_isSelfAdjoint`,
  `Papers.«arxiv-2410.19161».frakCInv_eq_frakCPrime_of_isSelfAdjoint`,
  `Papers.«arxiv-2410.19161».isClosed_range_iff_exists_norm_le_on_ker_orthogonal`,
  `Papers.«arxiv-2410.19161».isClosed_range_iff_isClosed_range_modulus`: self-adjoint good-path
  construction and closed-range coercivity characterization on `(ker Z)ᗮ`.
* `Papers.«arxiv-2410.19161».sharpenedPolarUnit`,
  `Papers.«arxiv-2410.19161».sharpenedPolarUnit_mul_modulus`,
  `Papers.«arxiv-2410.19161».sharpenedPolarUnit_mem_unitary_of_isometry`,
  `Papers.«arxiv-2410.19161».isPartialIsometry_iff_mem_unitary_of_isUnit`,
  `Papers.«arxiv-2410.19161».sharpened_polar_decomposition`,
  `Papers.«arxiv-2410.19161».isGenIndexZero_iff_isClosed_range_and_exists_unit_isSelfAdjoint`,
  `Papers.«arxiv-2410.19161».IsGenIndexZero.modulus`: sharpened invertible/unitary polar
  decomposition and characterization of `IsGenIndexZero` on Hilbert spaces.
* `Papers.«arxiv-2410.19161».frakCInv_eq_frakCPrime`,
  `Papers.«arxiv-2410.19161».frakCInv_nonempty_of_isGenIndexZero`,
  `Papers.«arxiv-2410.19161».frakSIdCup_eq_frakSKer_of_isGenIndexZero`,
  `Papers.«arxiv-2410.19161».frakCInv_eq_dual_eq_set`,
  `Papers.«arxiv-2410.19161».mem_frakCInv_iff_exact`: equality `frakCInv Z = frakCPrime Z`,
  `frakSIdCup Z = frakSKer Z`, dual-boundedness characterization, and exactness criterion.
* `Papers.«arxiv-2410.19161».frakSIdCup_eq_frakSKer_finiteDimensional`,
  `Papers.«arxiv-2410.19161».frakSIdCupSubalgebra`,
  `Papers.«arxiv-2410.19161».finrank_frakSIdCupSubalgebra`,
  `Papers.«arxiv-2410.19161».ae_frakNIdCup_eq_top`,
  `Papers.«arxiv-2410.19161».ae_tendsto_norm_conj_atTop`,
  `Papers.«arxiv-2410.19161».intro_unmodified_classification_and_blowup`,
  `Papers.«arxiv-2410.19161».intro_good_paths_and_kernel_rigidity`,
  `Papers.«arxiv-2410.19161».intro_sharpened_polar_decomposition`,
  `Papers.«arxiv-2410.19161».exists_nondegenerate_isGenIndexZero_and_goodPath`: Section 2.1
  corollaries, Introduction Theorems 1.1, 1.2, and 1.5, and a non-degenerate standing-hypothesis
  witness.

## Source correspondence

* Intro Theorem 1.1 (`conjugating-by-singular-operators-v11.tex`, lines 148–153):
  `intro_unmodified_classification_and_blowup`.
* Intro Theorem 1.2 (lines 159–165): `intro_good_paths_and_kernel_rigidity`.
* Intro Theorem 1.5 (lines 190–193): `intro_sharpened_polar_decomposition`.
* `corollary:S-vee-equals-S-ker` & Remark (lines 457–469):
  `frakSIdCup_eq_frakSKer_finiteDimensional`, `frakSIdCup_eq_frakSKer_euclidean`,
  `frakSIdCupSubalgebra`.
* `corollary:blow-up-for-almost-all` (lines 530–538): `finrank_frakSIdCupSubalgebra`,
  `tendsto_norm_conj_atTop_of_not_mapsTo_ker`, `ae_frakNIdCup_eq_top`,
  `ae_tendsto_norm_conj_atTop`.
* Remarks & `thm:generalized-index-zero-iff-C'-non-empty` (lines 775–811):
  `isGenIndexZero_of_finrank_eq`, `isGenIndexZero_of_finiteDimensional`,
  `IsGenIndexZero.isClosed_range`, `isGenIndexZero_iff_isClosed_range_and_coker_equiv`,
  `frakCPrimeEquiv`, `isGenIndexZero_iff_frakCPrime_nonempty`.
* `lemma:hilbert-self-adjoint-gen-index-zero-have-C1=C'`,
  `lemma:hilbert-space-closed-image-iff-bounded-below-on-kerperp`, and modulus closed-range Lemma
  (lines 817–859): `isGenIndexZero_iff_isClosed_range_of_isSelfAdjoint`,
  `frakCInv_eq_frakCPrime_of_isSelfAdjoint`,
  `isClosed_range_iff_exists_norm_le_on_ker_orthogonal`,
  `isClosed_range_iff_isClosed_range_modulus`.
* `thm:polar-decomposition`, `corollary:gen-ind-zero-iff-closed-image-and-almost-self-adjoint`,
  and `lemma:gen-index-zero-implies-sqrt-gen-index-zero` (lines 861–904):
  `sharpenedPolarUnit`, `sharpenedPolarUnit_mul_modulus`,
  `sharpenedPolarUnit_mem_unitary_of_isometry`, `isPartialIsometry_iff_mem_unitary_of_isUnit`,
  `sharpened_polar_decomposition`,
  `isGenIndexZero_iff_isClosed_range_and_exists_unit_isSelfAdjoint`, `IsGenIndexZero.modulus`.
* `thm:hilbert-space-gen-index-zero-C1=C'`, `corollary:hilbert-space-S_V=S_ker`,
  `corollary:fun-suggestive-but-useless-form`, and exactness Remark (lines 906–947):
  `frakCInv_eq_frakCPrime`, `frakCInv_nonempty_of_isGenIndexZero`,
  `exists_tendsto_units_of_isGenIndexZero`, `mem_closure_isUnit_of_isGenIndexZero`,
  `frakSIdCup_eq_frakSKer_of_isGenIndexZero`, `frakSIdCup_eq_frakSC_of_mem_frakCInv`,
  `frakCInv_subset_dual_eq_set`, `frakCInv_eq_dual_eq_set`,
  `frakCInv_eq_dual_eq_set_finiteDimensional`, `mem_frakCInv_iff_exact`.

## Formalization notes

* In `corollary:blow-up-for-almost-all` (in alignment with Introduction Theorem 1.1, line 151,
  which explicitly specifies "singular and non-zero"), the almost-everywhere blow-up clause
  requires `Z ≠ 0`: for `Z = 0` on `ℂ^n` with `n ≥ 1`, `m = 0` gives `dim frakSIdCup 0 = n^2` and
  `frakNIdCup A 0 = ‖A‖₊ < ⊤` for all `A`.
* In `corollary:fun-suggestive-but-useless-form`, characterizing `frakCInv Z` via
  `frakSIdCup Z = frakSCupDual C ∧ frakSIdCup C = frakSCupDual Z` requires `Z ≠ 0` and
  `¬ IsUnit Z`, since `0 ∉ frakCInv 0 = {U | IsUnit U}` while
  `frakSIdCup 0 = Set.univ = frakSCupDual 0`. Under those two hypotheses, the characterization
  holds on every complex Hilbert space `X` without any auxiliary hypothesis on `C`; the forward
  inclusion `frakCInv_subset_dual_eq_set` holds unconditionally.
-/

public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

/-! ### Generalized Index Zero on Normed and Banach Spaces -/

section BanachGenIndexZero

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If `Z : X →L[ℂ] X` has closed range and finite-dimensional kernel and cokernel of equal
dimension, then `Z` has generalized index zero. -/
theorem isGenIndexZero_of_finrank_eq {Z : X →L[ℂ] X}
    (hclosed : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X))
    [FiniteDimensional ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X))]
    [FiniteDimensional ℂ (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))]
    (hfin : Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) =
      Module.finrank ℂ (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) :
    IsGenIndexZero Z := by
  have : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) := hclosed
  exact ⟨(LinearEquiv.ofFinrankEq _ _ hfin).toContinuousLinearEquiv⟩

/-- On a complex Banach space `X`, any operator `Z : X →L[ℂ] X` with finite-dimensional kernel and
cokernel of equal dimension has generalized index zero (closed range is automatic). -/
theorem isGenIndexZero_of_finrank_eq_banach [CompleteSpace X] {Z : X →L[ℂ] X}
    [FiniteDimensional ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X))]
    [FiniteDimensional ℂ (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))]
    (hfin : Module.finrank ℂ (LinearMap.ker (Z : X →ₗ[ℂ] X)) =
      Module.finrank ℂ (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) :
    IsGenIndexZero Z :=
  isGenIndexZero_of_finrank_eq (ContinuousLinearMap.isClosed_range_of_finite_coker Z) hfin

/-- On any finite-dimensional complex normed space `X`, every bounded linear operator
`Z : X →L[ℂ] X` has generalized index zero. -/
theorem isGenIndexZero_of_finiteDimensional [FiniteDimensional ℂ X] (Z : X →L[ℂ] X) :
    IsGenIndexZero Z := by
  let R := LinearMap.range (Z : X →ₗ[ℂ] X)
  have hclosed : IsClosed (R : Set X) := Submodule.isClosed_of_finiteDimensional R
  have h1 := LinearMap.finrank_range_add_finrank_ker (Z : X →ₗ[ℂ] X)
  have h2 := Submodule.finrank_quotient_add_finrank R
  exact isGenIndexZero_of_finrank_eq hclosed (by dsimp only [R] at h2 ⊢; omega)

/-- Continuous quotient map `X →L[ℂ] (X ⧸ S)` onto the normed/seminormed module quotient by a
submodule `S`. -/
private def mkQCLM (S : Submodule ℂ X) : X →L[ℂ] (X ⧸ S) :=
  S.mkQ.mkContinuous 1 fun x ↦ by simpa using Submodule.Quotient.norm_mk_le S x

@[simp]
private lemma mkQCLM_apply (S : Submodule ℂ X) (x : X) :
    mkQCLM S x = Submodule.Quotient.mk x := rfl

/-- Continuous quotient lift `(X ⧸ S) →L[ℂ] Y` of a bounded linear map `f : X →L[ℂ] Y` vanishing
on `S`. -/
private def liftQCLM {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S : Submodule ℂ X) (f : X →L[ℂ] Y) (hf : S ≤ LinearMap.ker (f : X →ₗ[ℂ] Y)) :
    (X ⧸ S) →L[ℂ] Y :=
  (S.liftQ (f : X →ₗ[ℂ] Y) hf).mkContinuous ‖f‖ fun q ↦ by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hden : 0 < ‖f‖ + 1 := by positivity
    obtain ⟨m, rfl, hm⟩ := Submodule.Quotient.norm_mk_lt q (div_pos hε hden)
    calc
      ‖S.liftQ (f : X →ₗ[ℂ] Y) hf (Submodule.Quotient.mk m)‖
          = ‖f m‖ := by simp
      _ ≤ ‖f‖ * ‖m‖ := f.le_opNorm m
      _ ≤ ‖f‖ * (‖(Submodule.Quotient.mk m : X ⧸ S)‖ + ε / (‖f‖ + 1)) :=
        mul_le_mul_of_nonneg_left hm.le (norm_nonneg f)
      _ = ‖f‖ * ‖(Submodule.Quotient.mk m : X ⧸ S)‖ + ‖f‖ * (ε / (‖f‖ + 1)) := by ring
      _ ≤ ‖f‖ * ‖(Submodule.Quotient.mk m : X ⧸ S)‖ + ε := by
        have hle : ‖f‖ * (ε / (‖f‖ + 1)) ≤ (‖f‖ + 1) * (ε / (‖f‖ + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hden).le
        rw [mul_div_cancel₀ ε hden.ne'] at hle
        linarith

@[simp]
private lemma liftQCLM_mk {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    (S : Submodule ℂ X) (f : X →L[ℂ] Y) (hf : S ≤ LinearMap.ker (f : X →ₗ[ℂ] Y)) (x : X) :
    liftQCLM S f hf (Submodule.Quotient.mk x) = f x := rfl

/-- Every operator `Z : X →L[ℂ] X` of generalized index zero has closed range. -/
theorem IsGenIndexZero.isClosed_range {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) := by
  obtain ⟨θ⟩ := hZ
  let R := LinearMap.range (Z : X →ₗ[ℂ] X)
  have hzero_closed : IsClosed ({(0 : X ⧸ R)} : Set (X ⧸ R)) := by
    have himg : θ '' ({0} : Set (LinearMap.ker (Z : X →ₗ[ℂ] X))) = {(0 : X ⧸ R)} := by
      simp
    rw [← himg]
    exact (θ.toHomeomorph.isClosed_image).mpr isClosed_singleton
  have hpre : (mkQCLM R) ⁻¹' {(0 : X ⧸ R)} = (R : Set X) := by
    ext x
    simp [mkQCLM_apply, Submodule.Quotient.mk_eq_zero]
  rw [← hpre]
  exact hzero_closed.preimage (mkQCLM R).continuous

/-- `Z` has generalized index zero if and only if `range Z` is closed and `X ⧸ range Z` is
continuously linearly isomorphic to `ker Z`. -/
theorem isGenIndexZero_iff_isClosed_range_and_coker_equiv (Z : X →L[ℂ] X) :
    IsGenIndexZero Z ↔
      IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) ∧
        Nonempty ((X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X)) ≃L[ℂ] LinearMap.ker (Z : X →ₗ[ℂ] X)) := by
  constructor
  · intro hZ
    obtain ⟨θ⟩ := hZ
    exact ⟨IsGenIndexZero.isClosed_range ⟨θ⟩, ⟨θ.symm⟩⟩
  · rintro ⟨_, ⟨ψ⟩⟩
    exact ⟨ψ.symm⟩

/-- Operator `C_θ ∈ frakCPrime Z` associated to a continuous linear equivalence
`θ : ker Z ≃L[ℂ] (X ⧸ range Z)`, defined by `x ↦ (θ.symm (mkQ x) : X)`. -/
def opOfKerCokerEquiv (Z : X →L[ℂ] X)
    (θ : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) :
    X →L[ℂ] X :=
  (LinearMap.ker (Z : X →ₗ[ℂ] X)).subtypeL ∘L
    θ.symm.toContinuousLinearMap ∘L mkQCLM (LinearMap.range (Z : X →ₗ[ℂ] X))

/-- Evaluation formula for `opOfKerCokerEquiv Z θ`. -/
@[simp, grind =]
theorem opOfKerCokerEquiv_apply (Z : X →L[ℂ] X)
    (θ : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) (x : X) :
    opOfKerCokerEquiv Z θ x = (θ.symm (Submodule.Quotient.mk x) : X) := by rfl

/-- For every `θ : ker Z ≃L[ℂ] (X ⧸ range Z)`, `opOfKerCokerEquiv Z θ` belongs to `frakCPrime Z`. -/
theorem opOfKerCokerEquiv_mem_frakCPrime (Z : X →L[ℂ] X)
    (θ : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) :
    opOfKerCokerEquiv Z θ ∈ frakCPrime Z := by
  rw [mem_frakCPrime_iff]
  constructor
  · ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, opOfKerCokerEquiv_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact (θ.symm (Submodule.Quotient.mk x)).2
    · intro hy
      obtain ⟨x, hx⟩ :=
        Submodule.Quotient.mk_surjective (LinearMap.range (Z : X →ₗ[ℂ] X)) (θ ⟨y, hy⟩)
      refine ⟨x, ?_⟩
      rw [hx, θ.symm_apply_apply]
  · ext x
    simp [LinearMap.mem_ker, opOfKerCokerEquiv_apply, Submodule.Quotient.mk_eq_zero]

/-- Continuous linear equivalence `θ_C : ker Z ≃L[ℂ] (X ⧸ range Z)` associated to an operator
`C ∈ frakCPrime Z` on a complex Banach space `X`. -/
def kerCokerEquivOfMemFrakCPrime [CompleteSpace X] {Z C : X →L[ℂ] X}
    (hC : C ∈ frakCPrime Z) :
    LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X)) := by
  have hR_closed : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) :=
    hC.2.symm ▸ ContinuousLinearMap.isClosed_ker C
  have : CompleteSpace (LinearMap.ker (Z : X →ₗ[ℂ] X)) :=
    (ContinuousLinearMap.isClosed_ker Z).completeSpace_coe
  let cToK : X →L[ℂ] LinearMap.ker (Z : X →ₗ[ℂ] X) :=
    C.codRestrict (LinearMap.ker (Z : X →ₗ[ℂ] X)) fun x ↦ by
      rw [← hC.1]
      exact LinearMap.mem_range_self _ x
  have hle : LinearMap.range (Z : X →ₗ[ℂ] X) ≤
      LinearMap.ker (cToK : X →ₗ[ℂ] LinearMap.ker (Z : X →ₗ[ℂ] X)) := by
    intro x hx
    ext
    have hx' : x ∈ LinearMap.ker (C : X →ₗ[ℂ] X) := by
      rw [hC.2]
      exact hx
    exact hx'
  let Ψ : (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X)) →L[ℂ] LinearMap.ker (Z : X →ₗ[ℂ] X) :=
    liftQCLM (LinearMap.range (Z : X →ₗ[ℂ] X)) cToK hle
  have hΨ_inj : LinearMap.ker (Ψ : (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X)) →ₗ[ℂ]
      LinearMap.ker (Z : X →ₗ[ℂ] X)) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (Z : X →ₗ[ℂ] X)) q
    have hCx : x ∈ LinearMap.ker (C : X →ₗ[ℂ] X) := congrArg Subtype.val hq
    have hxR : x ∈ LinearMap.range (Z : X →ₗ[ℂ] X) := by
      rw [← hC.2]
      exact hCx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hxR
  have hΨ_surj : LinearMap.range (Ψ : (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X)) →ₗ[ℂ]
      LinearMap.ker (Z : X →ₗ[ℂ] X)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hy_range : y ∈ LinearMap.range (C : X →ₗ[ℂ] X) := by
      rw [hC.1]
      exact hy
    obtain ⟨x, rfl⟩ := hy_range
    exact ⟨Submodule.Quotient.mk x, Subtype.ext rfl⟩
  exact (ContinuousLinearEquiv.ofBijective Ψ hΨ_inj hΨ_surj).symm

/-- Action of `(kerCokerEquivOfMemFrakCPrime hC).symm` on a quotient class `mk x`. -/
@[simp]
theorem coe_kerCokerEquivOfMemFrakCPrime_symm_mk [CompleteSpace X] {Z C : X →L[ℂ] X}
    (hC : C ∈ frakCPrime Z) (x : X) :
    ((kerCokerEquivOfMemFrakCPrime hC).symm (Submodule.Quotient.mk x) : X) = C x := by
  dsimp [kerCokerEquivOfMemFrakCPrime]
  rfl

/-- Canonical bijection between `frakCPrime Z` and continuous linear equivalences
`ker Z ≃L[ℂ] (X ⧸ range Z)` on a complex Banach space `X`. -/
def frakCPrimeEquiv [CompleteSpace X] (Z : X →L[ℂ] X) :
    frakCPrime Z ≃
      (LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) where
  toFun C := kerCokerEquivOfMemFrakCPrime C.2
  invFun θ := ⟨opOfKerCokerEquiv Z θ, opOfKerCokerEquiv_mem_frakCPrime Z θ⟩
  left_inv C := by
    apply Subtype.ext
    ext x
    simp [opOfKerCokerEquiv_apply]
  right_inv θ := by
    apply ContinuousLinearEquiv.symm_bijective.injective
    ext q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range (Z : X →ₗ[ℂ] X)) q
    simp [opOfKerCokerEquiv_apply]

/-- Evaluation formula for `(frakCPrimeEquiv Z).symm θ`. -/
@[simp]
theorem frakCPrimeEquiv_symm_coe_apply [CompleteSpace X] (Z : X →L[ℂ] X)
    (θ : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) (x : X) :
    (((frakCPrimeEquiv Z).symm θ : frakCPrime Z) : X →L[ℂ] X) x =
      (θ.symm (Submodule.Quotient.mk x) : X) := by rfl

/-- On a complex Banach space `X`, `Z : X →L[ℂ] X` has generalized index zero if and only if
`frakCPrime Z` is nonempty. -/
theorem isGenIndexZero_iff_frakCPrime_nonempty [CompleteSpace X] (Z : X →L[ℂ] X) :
    IsGenIndexZero Z ↔ (frakCPrime Z).Nonempty := by
  rw [isGenIndexZero_iff, ← Set.nonempty_coe_sort]
  exact (frakCPrimeEquiv Z).nonempty_congr.symm

/-- Left-multiplication law for `frakCPrime`: `frakCPrime (U * Z) = (· * U⁻¹) '' frakCPrime Z`. -/
theorem frakCPrime_unit_mul (Z : X →L[ℂ] X) (U : (X →L[ℂ] X)ˣ) :
    frakCPrime ((U : X →L[ℂ] X) * Z) =
      (fun C : X →L[ℂ] X ↦ C * (↑U⁻¹ : X →L[ℂ] X)) '' frakCPrime Z := by
  have hmem_mul : ∀ (W A : X →L[ℂ] X) (V : (X →L[ℂ] X)ˣ),
      A ∈ frakCPrime W → A * (↑V⁻¹ : X →L[ℂ] X) ∈ frakCPrime ((V : X →L[ℂ] X) * W) := by
    intro W A V hA
    rw [mem_frakCPrime_iff] at hA ⊢
    refine ⟨?_, ?_⟩
    · ext y
      simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩
        have hWAx : W (A ((↑V⁻¹ : X →L[ℂ] X) x)) = 0 :=
          (hA.1 ▸ LinearMap.mem_range_self _ _ :
            A ((↑V⁻¹ : X →L[ℂ] X) x) ∈ LinearMap.ker (W : X →ₗ[ℂ] X))
        change (V : X →L[ℂ] X) (W (A ((↑V⁻¹ : X →L[ℂ] X) x))) = 0
        rw [hWAx, map_zero]
      · intro hy
        have hWy : W y = 0 := by
          have h0 : ((↑V⁻¹ : X →L[ℂ] X) * ((V : X →L[ℂ] X) * W)) y = 0 := by
            change (↑V⁻¹ : X →L[ℂ] X) (((V : X →L[ℂ] X) * W) y) = 0; rw [hy, map_zero]
          simpa [← mul_assoc] using h0
        obtain ⟨w, rfl⟩ := (hA.1.symm ▸ hWy : y ∈ LinearMap.range (A : X →ₗ[ℂ] X))
        refine ⟨(V : X →L[ℂ] X) w, ?_⟩
        change (A * ((↑V⁻¹ : X →L[ℂ] X) * (V : X →L[ℂ] X))) w = A w
        rw [Units.inv_mul, mul_one]
    · ext y
      simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
      constructor
      · intro hy
        obtain ⟨x, hx⟩ :=
          (hA.2 ▸ hy : (↑V⁻¹ : X →L[ℂ] X) y ∈ LinearMap.range (W : X →ₗ[ℂ] X))
        refine ⟨x, ?_⟩
        calc
          ((V : X →L[ℂ] X) * W) x = (V : X →L[ℂ] X) (W x) := rfl
          _ = ((V : X →L[ℂ] X) * ↑V⁻¹) y := congrArg (V : X →L[ℂ] X) hx
          _ = y := by rw [Units.mul_inv]; rfl
      · rintro ⟨x, rfl⟩
        have hWx : (↑V⁻¹ : X →L[ℂ] X) (((V : X →L[ℂ] X) * W) x) = W x := by
          change ((↑V⁻¹ : X →L[ℂ] X) * ((V : X →L[ℂ] X) * W)) x = W x
          simp [← mul_assoc]
        change A ((↑V⁻¹ : X →L[ℂ] X) (((V : X →L[ℂ] X) * W) x)) = 0
        rw [hWx]
        exact (hA.2 ▸ LinearMap.mem_range_self _ x : W x ∈ LinearMap.ker (A : X →ₗ[ℂ] X))
  ext D
  refine ⟨fun hD ↦ ⟨D * (U : X →L[ℂ] X), by
    simpa [← mul_assoc] using hmem_mul ((U : X →L[ℂ] X) * Z) D U⁻¹ hD, by simp [mul_assoc]⟩,
    fun ⟨C, hC, hCD⟩ ↦ hCD ▸ hmem_mul Z C U hC⟩

/-- On a complex Banach space `X`, left-multiplying `Z` by a unit `U : (X →L[ℂ] X)ˣ` preserves
`IsGenIndexZero`. -/
theorem isGenIndexZero_unit_mul_iff [CompleteSpace X] (U : (X →L[ℂ] X)ˣ) (Z : X →L[ℂ] X) :
    IsGenIndexZero ((U : X →L[ℂ] X) * Z) ↔ IsGenIndexZero Z := by
  rw [isGenIndexZero_iff_frakCPrime_nonempty, isGenIndexZero_iff_frakCPrime_nonempty,
    frakCPrime_unit_mul, Set.image_nonempty]

end BanachGenIndexZero

/-! ### Self-Adjoint Generalized-Index-Zero Operators and Coercivity on `(ker Z)ᗮ` -/

section HilbertSelfAdjointAndCoercivity

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- On a complex Hilbert space `X`, a self-adjoint operator `Z : X →L[ℂ] X` has generalized index
zero if and only if `range Z` is closed. -/
theorem isGenIndexZero_iff_isClosed_range_of_isSelfAdjoint {Z : X →L[ℂ] X}
    (hZ_sa : IsSelfAdjoint Z) :
    IsGenIndexZero Z ↔ IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) := by
  refine ⟨IsGenIndexZero.isClosed_range, fun hclosed ↦ ?_⟩
  have hker : LinearMap.ker (ContinuousLinearMap.adjoint Z : X →ₗ[ℂ] X) =
      LinearMap.ker (Z : X →ₗ[ℂ] X) := by
    rw [hZ_sa.adjoint_eq]
  exact ⟨(LinearIsometryEquiv.ofEq _ _ hker.symm).toContinuousLinearEquiv.trans
    (ContinuousLinearMap.cokerEquivKerAdjoint Z hclosed).symm⟩

/-- For a self-adjoint operator `Z : X →L[ℂ] X` of generalized index zero on a complex Hilbert
space, `frakCInv Z = frakCPrime Z` (and both are nonempty). -/
theorem frakCInv_eq_frakCPrime_of_isSelfAdjoint {Z : X →L[ℂ] X}
    (hZ_sa : IsSelfAdjoint Z) (hZ : IsGenIndexZero Z) :
    frakCInv Z = frakCPrime Z := by
  refine Set.Subset.antisymm (frakCInv_subset_frakCPrime Z) fun C hC ↦ ?_
  let R := LinearMap.range (Z : X →ₗ[ℂ] X)
  let K := LinearMap.ker (Z : X →ₗ[ℂ] X)
  have hR_closed : IsClosed (R : Set X) := hZ.isClosed_range
  have : CompleteSpace R := hR_closed.completeSpace_coe
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker Z).completeSpace_coe
  have hR_orth : Rᗮ = K := by
    change Z.rangeᗮ = K
    rw [Z.orthogonal_range, hZ_sa.adjoint_eq]
  have hK_orth : Kᗮ = R := by
    rw [← hR_orth, Submodule.orthogonal_orthogonal]
  let Z₁₁ : R ≃L[ℂ] R :=
    (LinearIsometryEquiv.ofEq R Kᗮ hK_orth.symm).toContinuousLinearEquiv.trans
      (ContinuousLinearMap.orthogonalKerEquivRange Z hR_closed)
  have hZ₁₁_apply : ∀ y : R, (Z₁₁ y : X) = Z (y : X) := fun y ↦
    ContinuousLinearMap.orthogonalKerEquivRange_apply Z hR_closed
      ((LinearIsometryEquiv.ofEq R Kᗮ hK_orth.symm) y)
  have hC_range_closed : IsClosed (LinearMap.range (C : X →ₗ[ℂ] X) : Set X) :=
    hC.1.symm ▸ ContinuousLinearMap.isClosed_ker Z
  have hC_ker_orth : (LinearMap.ker (C : X →ₗ[ℂ] X))ᗮ = K := by
    rw [hC.2, hR_orth]
  let C₂₂ : K ≃L[ℂ] K :=
    (LinearIsometryEquiv.ofEq K (LinearMap.ker (C : X →ₗ[ℂ] X))ᗮ
      hC_ker_orth.symm).toContinuousLinearEquiv.trans
      ((ContinuousLinearMap.orthogonalKerEquivRange C hC_range_closed).trans
        (LinearIsometryEquiv.ofEq _ K hC.1).toContinuousLinearEquiv)
  have hC₂₂_apply : ∀ y : K, (C₂₂ y : X) = C (y : X) := fun y ↦ by
    simp [C₂₂, ContinuousLinearMap.orthogonalKerEquivRange_apply]
  let E : X →L[ℂ] X := K.subtypeL ∘L C₂₂.symm.toContinuousLinearMap ∘L K.orthogonalProjectionOnto
  let M : X →L[ℂ] X := R.subtypeL ∘L Z₁₁.symm.toContinuousLinearMap ∘L R.orthogonalProjectionOnto
  have hER : ∀ y : R, E (y : X) = 0 := fun y ↦ by
    have hy : (y : X) ∈ Kᗮ := hK_orth.symm ▸ y.2
    simp [E, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hy]
  have hEK : ∀ y : K, E (y : X) = (C₂₂.symm y : X) := fun y ↦ by
    simp [E]
  have hMK : ∀ y : K, M (y : X) = 0 := fun y ↦ by
    have hy : (y : X) ∈ Rᗮ := hR_orth.symm ▸ y.2
    simp [M, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hy]
  have hMR : ∀ y : R, M (y : X) = (Z₁₁.symm y : X) := fun y ↦ by
    simp [M]
  have hCR : ∀ y : R, C (y : X) = 0 := fun y ↦ by
    have hy : (y : X) ∈ LinearMap.ker (C : X →ₗ[ℂ] X) := hC.2.symm ▸ y.2
    exact hy
  have hZK : ∀ y : K, Z (y : X) = 0 := fun y ↦ y.2
  have hdecomp : ∀ x : X,
      (R.orthogonalProjectionOnto x : X) + (K.orthogonalProjectionOnto x : X) = x := fun x ↦ by
    have hK_proj : K.starProjection x = x - R.starProjection x :=
      K.eq_starProjection_of_mem_orthogonal
        (by rw [← hR_orth]; exact R.sub_starProjection_mem_orthogonal x)
        (by rw [sub_sub_cancel, hK_orth]; exact R.starProjection_apply_mem x)
    rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, hK_proj, add_sub_cancel]
  let g : GoodPath Z :=
    GoodPath.mk' (fun _ ↦ E) (constFormalMultilinearSeries ℝ ℝ E) hasFPowerSeriesAt_const
      C (fun _ ↦ M) (constFormalMultilinearSeries ℝ ℝ M) hasFPowerSeriesAt_const
      (by
        filter_upwards [self_mem_nhdsWithin] with t (hpos : 0 < t)
        have ht0 : t ≠ 0 := ne_of_gt hpos
        ext x
        let r : R := R.orthogonalProjectionOnto x
        let k : K := K.orthogonalProjectionOnto x
        have hx : (r : X) + (k : X) = x := hdecomp x
        change (Z + t • E) ((t⁻¹ • C + M) x) = x
        rw [← hx]
        have hstep1 : (t⁻¹ • C + M) ((r : X) + (k : X)) =
            (Z₁₁.symm r : X) + t⁻¹ • (C₂₂ k : X) := by
          simp [map_add, hCR r, hMR r, hMK k, hC₂₂_apply k]
        rw [hstep1, map_add, ContinuousLinearMap.map_smul_of_tower]
        have hstepR : (Z + t • E) (Z₁₁.symm r : X) = (r : X) := by
          simp [hER (Z₁₁.symm r), ← hZ₁₁_apply (Z₁₁.symm r)]
        have hstepK : (Z + t • E) (C₂₂ k : X) = t • (k : X) := by
          simp [hZK (C₂₂ k), hEK (C₂₂ k)]
        rw [hstepR, hstepK, smul_smul, inv_mul_cancel₀ ht0, one_smul])
      (by
        filter_upwards [self_mem_nhdsWithin] with t (hpos : 0 < t)
        have ht0 : t ≠ 0 := ne_of_gt hpos
        ext x
        let r : R := R.orthogonalProjectionOnto x
        let k : K := K.orthogonalProjectionOnto x
        have hx : (r : X) + (k : X) = x := hdecomp x
        change (t⁻¹ • C + M) ((Z + t • E) x) = x
        rw [← hx]
        have hstep1 : (Z + t • E) ((r : X) + (k : X)) =
            (Z₁₁ r : X) + t • (C₂₂.symm k : X) := by
          simp [map_add, ← hZ₁₁_apply r, hER r, hZK k, hEK k]
        rw [hstep1, map_add, ContinuousLinearMap.map_smul_of_tower]
        have hstepR : (t⁻¹ • C + M) (Z₁₁ r : X) = (r : X) := by
          simp [hCR (Z₁₁ r), hMR (Z₁₁ r)]
        have hstepK : (t⁻¹ • C + M) (C₂₂.symm k : X) = t⁻¹ • (k : X) := by
          simp [← hC₂₂_apply (C₂₂.symm k), hMK (C₂₂.symm k)]
        rw [hstepR, hstepK, smul_smul, mul_inv_cancel₀ ht0, one_smul])
  exact ⟨g, rfl⟩

/-- Closed-range coercivity criterion on a complex Hilbert space `X`: `range Z` is closed if and
only if `Z` is bounded below on `(ker Z)ᗮ`. -/
theorem isClosed_range_iff_exists_norm_le_on_ker_orthogonal (Z : X →L[ℂ] X) :
    IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) ↔
      ∃ c > 0, ∀ x ∈ (LinearMap.ker (Z : X →ₗ[ℂ] X))ᗮ, c * ‖x‖ ≤ ‖Z x‖ := by
  let K := LinearMap.ker (Z : X →ₗ[ℂ] X)
  let R := LinearMap.range (Z : X →ₗ[ℂ] X)
  constructor
  · intro hclosed
    let e : Kᗮ ≃L[ℂ] R := ContinuousLinearMap.orthogonalKerEquivRange Z hclosed
    let B : ℝ := ‖(e.symm : R →L[ℂ] Kᗮ)‖ + 1
    have hB_pos : 0 < B := by positivity
    refine ⟨B⁻¹, inv_pos.mpr hB_pos, fun x hx ↦ ?_⟩
    let u : Kᗮ := ⟨x, hx⟩
    have hnorm : ‖x‖ ≤ B * ‖Z x‖ := by
      calc
        ‖x‖ = ‖(e.symm (e u) : Kᗮ)‖ := by rw [e.symm_apply_apply]; rfl
        _ ≤ ‖(e.symm : R →L[ℂ] Kᗮ)‖ * ‖e u‖ := (e.symm : R →L[ℂ] Kᗮ).le_opNorm (e u)
        _ ≤ B * ‖e u‖ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
        _ = B * ‖Z x‖ := by
          have happ : (e u : X) = Z x :=
            ContinuousLinearMap.orthogonalKerEquivRange_apply Z hclosed u
          rw [← Submodule.norm_coe, happ]
    rwa [inv_mul_le_iff₀ hB_pos]
  · rintro ⟨c, hc_pos, hcoer⟩
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu_mem hu_lim
    have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker Z).completeSpace_coe
    choose w hw using fun n : ℕ ↦ hu_mem n
    let x : ℕ → X := fun n ↦ Kᗮ.starProjection (w n)
    have hx_orth : ∀ n : ℕ, x n ∈ Kᗮ := fun n ↦ Kᗮ.starProjection_apply_mem (w n)
    have hZx : ∀ n : ℕ, Z (x n) = u n := fun n ↦ by
      have hsub : w n - x n ∈ K := by simp [x, Submodule.starProjection_orthogonal_val]
      have hZw : Z (w n - x n) = 0 := hsub
      rw [map_sub, sub_eq_zero] at hZw; exact hZw.symm.trans (hw n)
    have hcauchy_x : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq (c * ε) (mul_pos hc_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hle := hcoer (x m - x n) (Kᗮ.sub_mem (hx_orth m) (hx_orth n))
      rw [← dist_eq_norm, map_sub, hZx m, hZx n, ← dist_eq_norm] at hle
      exact lt_of_mul_lt_mul_left (hle.trans_lt (hN m hm n hn)) hc_pos.le
    obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hcauchy_x
    have hy_eq : y = Z xLim :=
      tendsto_nhds_unique hu_lim (((Z.continuous.tendsto xLim).comp hxLim).congr hZx)
    exact ⟨xLim, hy_eq.symm⟩

/-- On a complex Hilbert space `X`, `Z : X →L[ℂ] X` has closed range if and only if its modulus
`Z.modulus = √(Z† Z)` has closed range. -/
theorem isClosed_range_iff_isClosed_range_modulus (Z : X →L[ℂ] X) :
    IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) ↔
      IsClosed (LinearMap.range (Z.modulus : X →ₗ[ℂ] X) : Set X) := by
  rw [isClosed_range_iff_exists_norm_le_on_ker_orthogonal,
    isClosed_range_iff_exists_norm_le_on_ker_orthogonal]
  have hker : LinearMap.ker (Z.modulus : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X) :=
    Z.ker_modulus
  simp only [hker, Z.norm_modulus_apply]

end HilbertSelfAdjointAndCoercivity

/-! ### Sharpened Polar Decomposition and Hilbert-Space Characterizations -/

section SharpenedPolar

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

private def polarRangeCLE (Z : X →L[ℂ] X)
    (hR : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X)) :
    LinearMap.range (Z.modulus : X →ₗ[ℂ] X) ≃L[ℂ] LinearMap.range (Z : X →ₗ[ℂ] X) :=
  let K := LinearMap.ker (Z : X →ₗ[ℂ] X)
  let hRm : IsClosed (LinearMap.range (Z.modulus : X →ₗ[ℂ] X) : Set X) :=
    (isClosed_range_iff_isClosed_range_modulus Z).mp hR
  ((LinearIsometryEquiv.ofEq Kᗮ (LinearMap.ker (Z.modulus : X →ₗ[ℂ] X))ᗮ
    (by rw [Z.ker_modulus])).toContinuousLinearEquiv.trans
    (ContinuousLinearMap.orthogonalKerEquivRange Z.modulus hRm)).symm.trans
    (ContinuousLinearMap.orthogonalKerEquivRange Z hR)

private lemma coe_polarRangeCLE_apply_modulus (Z : X →L[ℂ] X)
    (hR : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X)) (x : X) :
    (polarRangeCLE Z hR ⟨Z.modulus x, LinearMap.mem_range_self _ x⟩ : X) = Z x := by
  let K := LinearMap.ker (Z : X →ₗ[ℂ] X)
  have : CompleteSpace K := (ContinuousLinearMap.isClosed_ker Z).completeSpace_coe
  let x₁ : Kᗮ := Kᗮ.orthogonalProjectionOnto x
  have hx_sub : x - (x₁ : X) ∈ K := by simp [x₁, Submodule.starProjection_orthogonal_val]
  have hZ_eq : Z x = Z (x₁ : X) := sub_eq_zero.mp (by rw [← map_sub]; exact hx_sub)
  have hZm_eq : Z.modulus x = Z.modulus (x₁ : X) := by
    have h0 : x - (x₁ : X) ∈ LinearMap.ker (Z.modulus : X →ₗ[ℂ] X) := Z.ker_modulus ▸ hx_sub
    exact sub_eq_zero.mp (by rwa [LinearMap.mem_ker, map_sub] at h0)
  let hRm := (isClosed_range_iff_isClosed_range_modulus Z).mp hR
  let eM :=
    (LinearIsometryEquiv.ofEq Kᗮ (LinearMap.ker (Z.modulus : X →ₗ[ℂ] X))ᗮ
      (by rw [Z.ker_modulus])).toContinuousLinearEquiv.trans
      (ContinuousLinearMap.orthogonalKerEquivRange Z.modulus hRm)
  have heM_x₁ : eM x₁ = ⟨Z.modulus x, LinearMap.mem_range_self _ x⟩ :=
    Subtype.ext ((ContinuousLinearMap.orthogonalKerEquivRange_apply Z.modulus hRm
      ((LinearIsometryEquiv.ofEq Kᗮ (LinearMap.ker (Z.modulus : X →ₗ[ℂ] X))ᗮ
        (by rw [Z.ker_modulus])) x₁)).trans hZm_eq.symm)
  change (ContinuousLinearMap.orthogonalKerEquivRange Z hR
    (eM.symm ⟨Z.modulus x, LinearMap.mem_range_self _ x⟩) : X) = Z x
  rw [← heM_x₁, eM.symm_apply_apply, ContinuousLinearMap.orthogonalKerEquivRange_apply, hZ_eq]

/-- Isometric restriction isomorphism `U^pre : range Z.modulus ≃ₗᵢ[ℂ] range Z` sending
`Z.modulus x` to `Z x` when `range Z` is closed. -/
private def polarRangeIsometryEquiv (Z : X →L[ℂ] X)
    (hR : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X)) :
    LinearMap.range (Z.modulus : X →ₗ[ℂ] X) ≃ₗᵢ[ℂ] LinearMap.range (Z : X →ₗ[ℂ] X) :=
  { (polarRangeCLE Z hR).toLinearEquiv with
    norm_map' := fun y ↦ by
      obtain ⟨x, hx⟩ := y.2
      rw [show y = ⟨Z.modulus x, LinearMap.mem_range_self _ x⟩ from Subtype.ext hx.symm]
      change ‖(polarRangeCLE Z hR ⟨Z.modulus x, LinearMap.mem_range_self _ x⟩ : X)‖ =
        ‖Z.modulus x‖
      rw [coe_polarRangeCLE_apply_modulus Z hR x, Z.norm_modulus_apply x] }

private lemma coe_polarRangeIsometryEquiv_apply_modulus (Z : X →L[ℂ] X)
    (hR : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X)) (x : X) :
    (polarRangeIsometryEquiv Z hR ⟨Z.modulus x, LinearMap.mem_range_self _ x⟩ : X) = Z x :=
  coe_polarRangeCLE_apply_modulus Z hR x

/-- Invertible operator `U ∈ (X →L[ℂ] X)ˣ` associated to a generalized-index-zero operator `Z` and
an isomorphism `θ : ker Z ≃L[ℂ] (X ⧸ range Z)`, extending `polarRangeIsometryEquiv Z` via `θ` on
`ker Z = (range Z.modulus)ᗮ`. -/
def sharpenedPolarUnit (Z : X →L[ℂ] X)
    (θ : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) :
    (X →L[ℂ] X)ˣ := by
  let R := LinearMap.range (Z : X →ₗ[ℂ] X)
  let Rm := LinearMap.range (Z.modulus : X →ₗ[ℂ] X)
  have hR : IsClosed (R : Set X) := IsGenIndexZero.isClosed_range ⟨θ⟩
  have hRm : IsClosed (Rm : Set X) := (isClosed_range_iff_isClosed_range_modulus Z).mp hR
  have : CompleteSpace R := hR.completeSpace_coe
  have : CompleteSpace Rm := hRm.completeSpace_coe
  let e₁ : Rm ≃L[ℂ] R := (polarRangeIsometryEquiv Z hR).toContinuousLinearEquiv
  let e₂ : Rmᗮ ≃L[ℂ] Rᗮ :=
    (LinearIsometryEquiv.ofEq Rmᗮ (LinearMap.ker (Z : X →ₗ[ℂ] X))
      Z.orthogonal_range_modulus).toContinuousLinearEquiv.trans
      (θ.trans R.quotientEquivOrthogonal.toContinuousLinearEquiv)
  let Ucle : X ≃L[ℂ] X :=
    Rm.orthogonalDecomposition.toContinuousLinearEquiv.trans
      ((WithLp.prodContinuousLinearEquiv 2 ℂ Rm Rmᗮ).trans
        ((e₁.prodCongr e₂).trans
          ((WithLp.prodContinuousLinearEquiv 2 ℂ R Rᗮ).symm.trans
            R.orthogonalDecomposition.symm.toContinuousLinearEquiv)))
  exact
    { val := (Ucle : X →L[ℂ] X)
      inv := (Ucle.symm : X →L[ℂ] X)
      val_inv := by ext x; exact Ucle.apply_symm_apply x
      inv_val := by ext x; exact Ucle.symm_apply_apply x }

/-- For every `θ : ker Z ≃L[ℂ] (X ⧸ range Z)`, `Z = sharpenedPolarUnit Z θ * Z.modulus`. -/
theorem sharpenedPolarUnit_mul_modulus (Z : X →L[ℂ] X)
    (θ : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X))) :
    (sharpenedPolarUnit Z θ : X →L[ℂ] X) * Z.modulus = Z := by
  have hR : IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) :=
    IsGenIndexZero.isClosed_range ⟨θ⟩
  have hRm : IsClosed (LinearMap.range (Z.modulus : X →ₗ[ℂ] X) : Set X) :=
    (isClosed_range_iff_isClosed_range_modulus Z).mp hR
  have : CompleteSpace (LinearMap.range (Z : X →ₗ[ℂ] X)) := hR.completeSpace_coe
  have : CompleteSpace (LinearMap.range (Z.modulus : X →ₗ[ℂ] X)) := hRm.completeSpace_coe
  ext x
  have hproj1 :
      (LinearMap.range (Z.modulus : X →ₗ[ℂ] X)).orthogonalProjectionOnto (Z.modulus x) =
        ⟨Z.modulus x, LinearMap.mem_range_self _ x⟩ :=
    (LinearMap.range (Z.modulus : X →ₗ[ℂ] X)).orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨Z.modulus x, LinearMap.mem_range_self _ x⟩
  have hproj2 :
      (LinearMap.range (Z.modulus : X →ₗ[ℂ] X))ᗮ.orthogonalProjectionOnto (Z.modulus x) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
      ((LinearMap.range (Z.modulus : X →ₗ[ℂ] X)).le_orthogonal_orthogonal
        (LinearMap.mem_range_self _ x))
  change (sharpenedPolarUnit Z θ : X →L[ℂ] X) (Z.modulus x) = Z x
  dsimp [sharpenedPolarUnit]
  simp only [Submodule.orthogonalDecomposition_apply, WithLp.prodContinuousLinearEquiv_apply,
    Submodule.orthogonalDecomposition_symm_apply, hproj1, hproj2, map_zero]
  change (polarRangeIsometryEquiv Z hR ⟨Z.modulus x, LinearMap.mem_range_self _ x⟩ : X) + 0 = Z x
  rw [add_zero]
  exact coe_polarRangeIsometryEquiv_apply_modulus Z hR x

/-- If `θ : ker Z ≃L[ℂ] (X ⧸ range Z)` is an isometry, then `sharpenedPolarUnit Z θ` is unitary
and a partial isometry. -/
theorem sharpenedPolarUnit_mem_unitary_of_isometry (Z : X →L[ℂ] X)
    (θ : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] (X ⧸ LinearMap.range (Z : X →ₗ[ℂ] X)))
    (hθ : Isometry θ) :
    (sharpenedPolarUnit Z θ : X →L[ℂ] X) ∈ unitary (X →L[ℂ] X) ∧
      (sharpenedPolarUnit Z θ : X →L[ℂ] X).IsPartialIsometry := by
  let R := LinearMap.range (Z : X →ₗ[ℂ] X)
  let Rm := LinearMap.range (Z.modulus : X →ₗ[ℂ] X)
  have hR : IsClosed (R : Set X) := IsGenIndexZero.isClosed_range ⟨θ⟩
  have hRm : IsClosed (Rm : Set X) := (isClosed_range_iff_isClosed_range_modulus Z).mp hR
  have : CompleteSpace R := hR.completeSpace_coe
  have : CompleteSpace Rm := hRm.completeSpace_coe
  have : IsClosed (R : Set X) := hR
  let θ_iso : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃ₗᵢ[ℂ] (X ⧸ R) :=
    { θ.toLinearEquiv with
      norm_map' := hθ.norm_map_of_map_zero (map_zero θ) }
  let e₁ : Rm ≃ₗᵢ[ℂ] R := polarRangeIsometryEquiv Z hR
  let e₂ : Rmᗮ ≃ₗᵢ[ℂ] Rᗮ :=
    (LinearIsometryEquiv.ofEq Rmᗮ (LinearMap.ker (Z : X →ₗ[ℂ] X))
      Z.orthogonal_range_modulus).trans (θ_iso.trans R.quotientEquivOrthogonal)
  let mid : WithLp 2 (Rm × Rmᗮ) ≃ₗᵢ[ℂ] WithLp 2 (R × Rᗮ) :=
    { toLinearEquiv :=
        (WithLp.linearEquiv 2 ℂ (Rm × Rmᗮ)).trans
          ((e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv).trans
            (WithLp.linearEquiv 2 ℂ (R × Rᗮ)).symm)
      norm_map' := fun p ↦ by
        rw [← sq_eq_sq₀ (by positivity) (by positivity),
          WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        simp [e₁.norm_map, e₂.norm_map] }
  let Uiso : X ≃ₗᵢ[ℂ] X :=
    Rm.orthogonalDecomposition.trans (mid.trans R.orthogonalDecomposition.symm)
  have hU_eq : (sharpenedPolarUnit Z θ : X →L[ℂ] X) = (Uiso : X →L[ℂ] X) := by
    ext x
    rfl
  rw [hU_eq]
  refine ⟨?_, Uiso.toLinearIsometry.isPartialIsometry_toContinuousLinearMap⟩
  rw [Unitary.mem_iff]
  have hadj : star (Uiso : X →L[ℂ] X) = (Uiso.symm : X →L[ℂ] X) := by
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  rw [hadj]
  exact ⟨by ext x; exact Uiso.symm_apply_apply x, by ext x; exact Uiso.apply_symm_apply x⟩

/-- An invertible operator on a complex Hilbert space `X` is a partial isometry if and only if
it is unitary. -/
theorem isPartialIsometry_iff_mem_unitary_of_isUnit (U : (X →L[ℂ] X)ˣ) :
    (U : X →L[ℂ] X).IsPartialIsometry ↔ (U : X →L[ℂ] X) ∈ unitary (X →L[ℂ] X) := by
  rw [ContinuousLinearMap.isPartialIsometry_iff, Unitary.mem_iff,
    ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, _⟩ ↦ by rw [h1, mul_one]⟩
  · calc
      ContinuousLinearMap.adjoint (U : X →L[ℂ] X) * (U : X →L[ℂ] X)
          = (↑U⁻¹ : X →L[ℂ] X) *
              ((U : X →L[ℂ] X) * (ContinuousLinearMap.adjoint (U : X →L[ℂ] X) * U)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = 1 := by rw [h, Units.inv_mul]
  · calc
      (U : X →L[ℂ] X) * ContinuousLinearMap.adjoint (U : X →L[ℂ] X)
          = ((U : X →L[ℂ] X) * (ContinuousLinearMap.adjoint (U : X →L[ℂ] X) * U)) *
              (↑U⁻¹ : X →L[ℂ] X) := by
        rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = 1 := by rw [h, Units.mul_inv]

/-- Polar upgrade of any continuous linear equivalence between Hilbert spaces `H₁ ≃L[ℂ] H₂` to a
linear isometric equivalence `H₁ ≃ₗᵢ[ℂ] H₂`. -/
private def linearIsometryEquivOfCLE {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (ψ : H₁ ≃L[ℂ] H₂) : H₁ ≃ₗᵢ[ℂ] H₂ := by
  let P : H₁ →L[ℂ] H₁ := (ψ : H₁ →L[ℂ] H₂).modulus
  have hP_ker : LinearMap.ker (P : H₁ →ₗ[ℂ] H₁) = ⊥ := by
    rw [ContinuousLinearMap.ker_modulus]
    ext x
    simp
  have hP_coer : ∃ c > 0, ∀ x : H₁, c * ‖x‖ ≤ ‖P x‖ := by
    let B : ℝ := ‖(ψ.symm : H₂ →L[ℂ] H₁)‖ + 1
    have hB_pos : 0 < B := by positivity
    refine ⟨B⁻¹, inv_pos.mpr hB_pos, fun x ↦ ?_⟩
    rw [ContinuousLinearMap.norm_modulus_apply, inv_mul_le_iff₀ hB_pos]
    calc
      ‖x‖ = ‖ψ.symm (ψ x)‖ := by rw [ψ.symm_apply_apply]
      _ ≤ ‖(ψ.symm : H₂ →L[ℂ] H₁)‖ * ‖(ψ : H₁ →L[ℂ] H₂) x‖ :=
        (ψ.symm : H₂ →L[ℂ] H₁).le_opNorm (ψ x)
      _ ≤ B * ‖(ψ : H₁ →L[ℂ] H₂) x‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (norm_nonneg _)
  have hP_closed : IsClosed (LinearMap.range (P : H₁ →ₗ[ℂ] H₁) : Set H₁) := by
    rw [isClosed_range_iff_exists_norm_le_on_ker_orthogonal]
    obtain ⟨c, hc, hle⟩ := hP_coer
    exact ⟨c, hc, fun x _ ↦ hle x⟩
  have hP_surj : LinearMap.range (P : H₁ →ₗ[ℂ] H₁) = ⊤ := by
    have : CompleteSpace (LinearMap.range (P : H₁ →ₗ[ℂ] H₁)) := hP_closed.completeSpace_coe
    rw [← Submodule.orthogonal_orthogonal (K := LinearMap.range (P : H₁ →ₗ[ℂ] H₁))]
    have horth : (LinearMap.range (P : H₁ →ₗ[ℂ] H₁))ᗮ = ⊥ := by
      change P.rangeᗮ = ⊥
      rw [P.orthogonal_range, ContinuousLinearMap.adjoint_modulus, hP_ker]
    rw [horth, Submodule.bot_orthogonal_eq_top]
  let Pcle : H₁ ≃L[ℂ] H₁ := ContinuousLinearEquiv.ofBijective P hP_ker hP_surj
  let W : H₁ ≃L[ℂ] H₂ := Pcle.symm.trans ψ
  exact
    { W.toLinearEquiv with
      norm_map' := fun x ↦ by
        let y : H₁ := Pcle.symm x
        have hy : P y = x := Pcle.apply_symm_apply x
        calc
          ‖W x‖ = ‖(ψ : H₁ →L[ℂ] H₂) y‖ := rfl
          _ = ‖P y‖ := (ContinuousLinearMap.norm_modulus_apply _ y).symm
          _ = ‖x‖ := by rw [hy] }

/-- Sharpened polar decomposition: for every generalized-index-zero operator `Z : X →L[ℂ] X` on a
complex Hilbert space `X`, there exists an invertible operator `U : (X →L[ℂ] X)ˣ` that is both
unitary and a partial isometry such that `Z = U * Z.modulus`. -/
theorem sharpened_polar_decomposition {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    ∃ U : (X →L[ℂ] X)ˣ,
      (U : X →L[ℂ] X).IsPartialIsometry ∧
      (U : X →L[ℂ] X) ∈ unitary (X →L[ℂ] X) ∧
      Z = (U : X →L[ℂ] X) * Z.modulus := by
  let R := LinearMap.range (Z : X →ₗ[ℂ] X)
  have hR : IsClosed (R : Set X) := hZ.isClosed_range
  have : CompleteSpace R := hR.completeSpace_coe
  have : IsClosed (R : Set X) := hR
  obtain ⟨θ⟩ := hZ
  let ψ : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃L[ℂ] Rᗮ :=
    θ.trans R.quotientEquivOrthogonal.toContinuousLinearEquiv
  let θ_iso : LinearMap.ker (Z : X →ₗ[ℂ] X) ≃ₗᵢ[ℂ] (X ⧸ R) :=
    (linearIsometryEquivOfCLE ψ).trans R.quotientEquivOrthogonal.symm
  obtain ⟨hunitary, hpart⟩ :=
    sharpenedPolarUnit_mem_unitary_of_isometry Z θ_iso.toContinuousLinearEquiv θ_iso.isometry
  exact ⟨sharpenedPolarUnit Z θ_iso.toContinuousLinearEquiv, hpart, hunitary,
    (sharpenedPolarUnit_mul_modulus Z θ_iso.toContinuousLinearEquiv).symm⟩

/-- Sharpened polar decomposition for generalized-index-zero operators on a complex Hilbert space:
`Z = U * Z.modulus` with `U` invertible, unitary, and a partial isometry. -/
theorem intro_sharpened_polar_decomposition {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    ∃ U : (X →L[ℂ] X)ˣ,
      (U : X →L[ℂ] X).IsPartialIsometry ∧
      (U : X →L[ℂ] X) ∈ unitary (X →L[ℂ] X) ∧
      Z = (U : X →L[ℂ] X) * Z.modulus :=
  sharpened_polar_decomposition hZ

/-- On a complex Hilbert space `X`, `Z : X →L[ℂ] X` has generalized index zero if and only if
`range Z` is closed and `U * Z` is self-adjoint for some invertible operator `U : (X →L[ℂ] X)ˣ`. -/
theorem isGenIndexZero_iff_isClosed_range_and_exists_unit_isSelfAdjoint (Z : X →L[ℂ] X) :
    IsGenIndexZero Z ↔
      IsClosed (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) ∧
        ∃ U : (X →L[ℂ] X)ˣ, IsSelfAdjoint ((U : X →L[ℂ] X) * Z) := by
  constructor
  · intro hZ
    obtain ⟨U, _, _, hUZ⟩ := sharpened_polar_decomposition hZ
    refine ⟨hZ.isClosed_range, U⁻¹, ?_⟩
    have heq : (↑U⁻¹ : X →L[ℂ] X) * Z = Z.modulus := by
      rw [congrArg ((↑U⁻¹ : X →L[ℂ] X) * ·) hUZ, ← mul_assoc, Units.inv_mul, one_mul]
    rw [heq]
    exact Z.isSelfAdjoint_modulus
  · rintro ⟨hclosed, U, hsa⟩
    let Ucle : X ≃L[ℂ] X :=
      { toLinearEquiv := LinearEquiv.ofLinearMap (U : X →ₗ[ℂ] X) (↑U⁻¹ : X →ₗ[ℂ] X)
          (by ext x; change ((U : X →L[ℂ] X) * ↑U⁻¹) x = x; rw [Units.mul_inv]; rfl)
          (by ext x; change ((↑U⁻¹ : X →L[ℂ] X) * U) x = x; rw [Units.inv_mul]; rfl)
        continuous_toFun := (U : X →L[ℂ] X).continuous
        continuous_invFun := (↑U⁻¹ : X →L[ℂ] X).continuous }
    have hUZ_range : (LinearMap.range (((U : X →L[ℂ] X) * Z : X →L[ℂ] X) : X →ₗ[ℂ] X) : Set X) =
        Ucle '' (LinearMap.range (Z : X →ₗ[ℂ] X) : Set X) := by
      ext y; simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
        Set.mem_image]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨Z x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
    have hUZ_closed : IsClosed (LinearMap.range (((U : X →L[ℂ] X) * Z : X →L[ℂ] X) :
        X →ₗ[ℂ] X) : Set X) := hUZ_range ▸ (Ucle.toHomeomorph.isClosed_image).mpr hclosed
    exact (isGenIndexZero_unit_mul_iff U Z).mp
      ((isGenIndexZero_iff_isClosed_range_of_isSelfAdjoint hsa).mpr hUZ_closed)

/-- If `Z : X →L[ℂ] X` on a complex Hilbert space `X` has generalized index zero, then so does its
modulus `Z.modulus`. -/
theorem IsGenIndexZero.modulus {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    IsGenIndexZero Z.modulus :=
  (isGenIndexZero_iff_isClosed_range_of_isSelfAdjoint Z.isSelfAdjoint_modulus).mpr
    ((isClosed_range_iff_isClosed_range_modulus Z).mp hZ.isClosed_range)

end SharpenedPolar

/-! ### Equality `frakCInv Z = frakCPrime Z` and Local Classification on Hilbert Spaces -/

section HilbertClassification

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

/-- For every generalized-index-zero operator `Z : X →L[ℂ] X` on a complex Hilbert space `X`, the
polar residue set coincides with the algebraic kernel-image complement set:
`frakCInv Z = frakCPrime Z`. -/
theorem frakCInv_eq_frakCPrime {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    frakCInv Z = frakCPrime Z := by
  obtain ⟨U, _, _, hUZ⟩ := sharpened_polar_decomposition hZ
  have hmod_eq : frakCInv Z.modulus = frakCPrime Z.modulus :=
    frakCInv_eq_frakCPrime_of_isSelfAdjoint Z.isSelfAdjoint_modulus hZ.modulus
  calc
    frakCInv Z = frakCInv ((U : X →L[ℂ] X) * Z.modulus) := by rw [← hUZ]
    _ = (fun C ↦ C * (↑U⁻¹ : X →L[ℂ] X)) '' frakCInv Z.modulus :=
      frakCInv_unit_mul Z.modulus U
    _ = (fun C ↦ C * (↑U⁻¹ : X →L[ℂ] X)) '' frakCPrime Z.modulus := by rw [hmod_eq]
    _ = frakCPrime ((U : X →L[ℂ] X) * Z.modulus) := (frakCPrime_unit_mul Z.modulus U).symm
    _ = frakCPrime Z := by rw [← hUZ]

/-- For every generalized-index-zero operator `Z : X →L[ℂ] X` on a complex Hilbert space `X`,
`frakCInv Z` is nonempty. -/
theorem frakCInv_nonempty_of_isGenIndexZero {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    (frakCInv Z).Nonempty := by
  rw [frakCInv_eq_frakCPrime hZ]
  exact (isGenIndexZero_iff_frakCPrime_nonempty Z).mp hZ

/-- Every generalized-index-zero operator `Z : X →L[ℂ] X` on a complex Hilbert space `X` admits a
good path converging to `Z`. -/
theorem exists_goodPath_of_isGenIndexZero {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    Nonempty (GoodPath Z) :=
  (frakCInv_nonempty_iff Z).mp (frakCInv_nonempty_of_isGenIndexZero hZ)

/-- Every generalized-index-zero operator `Z : X →L[ℂ] X` on a complex Hilbert space `X` is the
norm limit of a sequence of invertible operators. -/
theorem exists_tendsto_units_of_isGenIndexZero {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    ∃ U : ℕ → (X →L[ℂ] X)ˣ,
      Filter.Tendsto (fun k ↦ (U k : X →L[ℂ] X)) Filter.atTop (𝓝 Z) := by
  obtain ⟨g⟩ := exists_goodPath_of_isGenIndexZero hZ
  obtain ⟨δ, hδ_pos, hsub⟩ := Metric.mem_nhdsWithin_iff.mp g.eventually_isUnit_eval
  let t : ℕ → ℝ := fun k ↦ (δ / 2) / ((k : ℝ) + 1)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ div_pos (half_pos hδ_pos) (Nat.cast_add_one_pos k)
  have ht_lt : ∀ k : ℕ, t k < δ := fun k ↦
    (div_le_self (half_pos hδ_pos).le (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans_lt
      (half_lt_self hδ_pos)
  have ht_unit : ∀ k : ℕ, IsUnit (g.eval (t k)) := fun k ↦
    hsub ⟨by simpa [Real.dist_eq, abs_of_pos (ht_pos k)] using ht_lt k, ht_pos k⟩
  refine ⟨fun k ↦ (ht_unit k).unit, (g.tendsto_eval.comp (tendsto_nhdsWithin_iff.mpr
    ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Filter.Eventually.of_forall ht_pos⟩)).congr
    fun k ↦ (IsUnit.unit_spec (ht_unit k)).symm⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε (half_pos hδ_pos))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos k)]
  have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos N) (by exact_mod_cast Nat.add_le_add_right hk 1)
  calc
    t k = (δ / 2) * (1 / ((k : ℝ) + 1)) := div_eq_mul_one_div _ _
    _ ≤ (δ / 2) * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hle (half_pos hδ_pos).le
    _ < (δ / 2) * (ε / (δ / 2)) := mul_lt_mul_of_pos_left hN (half_pos hδ_pos)
    _ = ε := mul_div_cancel₀ ε (half_pos hδ_pos).ne'

/-- Every generalized-index-zero operator on a complex Hilbert space lies in the closure of the
invertible operators. -/
theorem mem_closure_isUnit_of_isGenIndexZero {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    Z ∈ closure {U : X →L[ℂ] X | IsUnit U} := by
  obtain ⟨U, hU⟩ := exists_tendsto_units_of_isGenIndexZero hZ
  exact mem_closure_of_tendsto hU (Filter.Eventually.of_forall fun k ↦ (U k).isUnit)

/-- On a complex Hilbert space `X`, if `Z : X →L[ℂ] X` has generalized index zero, then
`frakSIdCup Z = frakSKer Z`. -/
theorem frakSIdCup_eq_frakSKer_of_isGenIndexZero {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    frakSIdCup Z = frakSKer Z :=
  frakSIdCup_eq_frakSKer_of_nonempty (frakCInv_nonempty_of_isGenIndexZero hZ)

/-- For any polar residue `C ∈ frakCInv Z`, `frakSIdCup Z = frakSC C Z`. -/
theorem frakSIdCup_eq_frakSC_of_mem_frakCInv
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {Z C : Y →L[ℂ] Y} (hC : C ∈ frakCInv Z) :
    frakSIdCup Z = frakSC C Z :=
  (frakSIdCup_eq_frakSKer_of_nonempty ⟨C, hC⟩).trans (frakSC_eq_frakSKer_of_mem_frakCInv hC).symm

/-- Unconditional inclusion of `frakCInv Z` into the mutual primal-dual equality set
`{C | frakSIdCup Z = frakSCupDual C ∧ frakSIdCup C = frakSCupDual Z}`. -/
theorem frakCInv_subset_dual_eq_set
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (Z : Y →L[ℂ] Y) :
    frakCInv Z ⊆
      {C : Y →L[ℂ] Y | frakSIdCup Z = frakSCupDual C ∧ frakSIdCup C = frakSCupDual Z} := by
  intro C hC
  exact ⟨frakSIdCup_eq_frakSCupDual_of_mem_frakCInv hC,
    frakSIdCup_eq_frakSCupDual_of_mem_frakCInv (mem_frakCInv_comm.mp hC)⟩

private lemma isUnit_of_frakCInv_nonempty_of_ker_eq_bot
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {Z : Y →L[ℂ] Y}
    (hZ : (frakCInv Z).Nonempty) (hbot : LinearMap.ker (Z : Y →ₗ[ℂ] Y) = ⊥) : IsUnit Z := by
  obtain ⟨_, g, rfl⟩ := hZ
  have hr0 : LinearMap.range (g.cInv : Y →ₗ[ℂ] Y) = ⊥ :=
    (range_eq_ker_of_mem_frakCInv ⟨g, rfl⟩).trans hbot
  have hc0 : g.cInv = 0 := by
    ext x; exact (Submodule.mem_bot ℂ).mp (hr0 ▸ LinearMap.mem_range_self _ x)
  exact ⟨⟨Z, g.c 0, by simpa [hc0] using g.mul_c_zero_add_e_zero_mul,
    by simpa [hc0] using g.c_zero_mul_add_mul_e_zero⟩, rfl⟩

private lemma frakSCupDual_zero_eq_univ
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] :
    frakSCupDual (0 : Y →L[ℂ] Y) = Set.univ := by
  ext A
  simp only [Set.mem_univ, iff_true, mem_frakSCupDual_iff, frakNCupDual_lt_top_iff]
  refine ⟨‖A‖₊, fun r hr ↦ ?_⟩
  have hc : 0 < r / 2 := half_pos hr
  have hc_ne : ((r / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  let u : (Y →L[ℂ] Y)ˣ :=
    { val := ((r / 2 : ℝ) : ℂ) • (1 : Y →L[ℂ] Y)
      inv := ((r / 2 : ℝ) : ℂ)⁻¹ • (1 : Y →L[ℂ] Y)
      val_inv := by rw [smul_mul_smul, mul_inv_cancel₀ hc_ne, mul_one, one_smul]
      inv_val := by rw [smul_mul_smul, inv_mul_cancel₀ hc_ne, mul_one, one_smul] }
  refine ⟨u, ?_, ?_⟩
  · rw [sub_zero]
    refine (ContinuousLinearMap.opNorm_le_bound _ hc.le fun x ↦ ?_).trans_lt (half_lt_self hr)
    change ‖((r / 2 : ℝ) : ℂ) • x‖ ≤ (r / 2) * ‖x‖
    rw [norm_smul, Complex.norm_of_nonneg hc.le]
  · have hconj : (↑u⁻¹ : Y →L[ℂ] Y) * A * (u : Y →L[ℂ] Y) = A := by
      change (((r / 2 : ℝ) : ℂ)⁻¹ • (1 : Y →L[ℂ] Y)) * A * (((r / 2 : ℝ) : ℂ) • 1) = A
      rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul, mul_inv_cancel₀ hc_ne,
        one_smul]
    rw [hconj]

private lemma frakSCupDual_unit_eq_univ
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] (U : (Y →L[ℂ] Y)ˣ) :
    frakSCupDual (U : Y →L[ℂ] Y) = Set.univ := by
  ext A
  simp only [Set.mem_univ, iff_true, mem_frakSCupDual_iff, frakNCupDual_lt_top_iff]
  exact ⟨‖(↑U⁻¹ : Y →L[ℂ] Y) * A * (U : Y →L[ℂ] Y)‖₊, fun r hr ↦ ⟨U, by simpa using hr, le_rfl⟩⟩

private lemma mem_closure_isUnit_of_one_mem_frakSCupDual
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {C : Y →L[ℂ] Y} (h1 : (1 : Y →L[ℂ] Y) ∈ frakSCupDual C) :
    C ∈ closure {U : Y →L[ℂ] Y | IsUnit U} := by
  rw [mem_frakSCupDual_iff, frakNCupDual_lt_top_iff] at h1
  obtain ⟨_, hM⟩ := h1
  rw [Metric.mem_closure_iff]
  intro r hr
  obtain ⟨U, hU_dist, -⟩ := hM r hr
  exact ⟨(U : Y →L[ℂ] Y), U.isUnit, by rwa [dist_comm, dist_eq_norm]⟩

private lemma le_of_mapsTo_subset_of_isClosed_of_ne_top
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {M R : Submodule ℂ Y} (hM_cl : IsClosed (M : Set Y)) (hR_top : R ≠ ⊤)
    (hsub : {A : Y →L[ℂ] Y | Set.MapsTo A M M} ⊆ {A : Y →L[ℂ] Y | Set.MapsTo A R R}) :
    R ≤ M := by
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have : CompleteSpace Mᗮ := M.isClosed_orthogonal.completeSpace_coe
  obtain ⟨y, hyR⟩ : ∃ y : Y, y ∉ R := by
    by_contra! hall; exact hR_top (eq_top_iff.mpr fun y _ ↦ hall y)
  intro x hxR
  by_contra hxM
  let v : Y := Mᗮ.starProjection x
  have hv_mem : v ∈ Mᗮ := Mᗮ.starProjection_apply_mem x
  have hx_sub : x - v ∈ Mᗮᗮ := Mᗮ.sub_starProjection_mem_orthogonal x
  have hv0 : v ≠ 0 := fun h0 ↦ hxM <| by
    have hx_orth : x ∈ Mᗮᗮ := by simpa [v, h0] using hx_sub
    rwa [Submodule.orthogonal_orthogonal] at hx_orth
  have hinner_ne : ⟪v, x⟫_ℂ ≠ 0 := by
    have h0 : ⟪v, x - v⟫_ℂ = 0 := hx_sub v hv_mem
    rw [inner_sub_right, sub_eq_zero] at h0
    rw [h0, ne_eq, inner_self_eq_zero]
    exact hv0
  let A : Y →L[ℂ] Y := InnerProductSpace.rankOne ℂ y v
  have hAM : Set.MapsTo A M M := fun w hw ↦ by
    rw [SetLike.mem_coe, InnerProductSpace.rankOne_apply,
      show ⟪v, w⟫_ℂ = 0 by rw [← inner_conj_symm, hv_mem w hw, map_zero], zero_smul]
    exact M.zero_mem
  have hAxR : ⟪v, x⟫_ℂ • y ∈ R := by
    simpa [A, InnerProductSpace.rankOne_apply] using hsub hAM hxR
  have hy_mem : y ∈ R := by
    have hsm := R.smul_mem (⟪v, x⟫_ℂ)⁻¹ hAxR
    rwa [smul_smul, inv_mul_cancel₀ hinner_ne, one_smul] at hsm
  exact hyR hy_mem

private lemma isUnit_of_range_eq_top_of_mem_closure
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {C : Y →L[ℂ] Y} (htop : LinearMap.range (C : Y →ₗ[ℂ] Y) = ⊤)
    (hC_cl : C ∈ closure {U : Y →L[ℂ] Y | IsUnit U}) : IsUnit C := by
  have hcl : IsClosed (LinearMap.range (C : Y →ₗ[ℂ] Y) : Set Y) := by rw [htop]; exact isClosed_univ
  let e := ContinuousLinearMap.orthogonalKerEquivRange C hcl
  let topCLM : Y →L[ℂ] LinearMap.range (C : Y →ₗ[ℂ] Y) :=
    (ContinuousLinearMap.id ℂ Y).codRestrict _ fun _ ↦ htop.symm ▸ Submodule.mem_top
  let R : Y →L[ℂ] Y :=
    (LinearMap.ker (C : Y →ₗ[ℂ] Y))ᗮ.subtypeL ∘L e.symm.toContinuousLinearMap ∘L topCLM
  have hCR : C * R = 1 := by
    ext x; change C ((e.symm (topCLM x) : (LinearMap.ker (C : Y →ₗ[ℂ] Y))ᗮ) : Y) = x
    exact ContinuousLinearMap.orthogonalKerEquivRange_symm_apply C hcl (topCLM x)
  obtain ⟨U₀, hU₀, hdist⟩ := Metric.mem_closure_iff.mp hC_cl (‖R‖ + 1)⁻¹ (by positivity)
  let U : (Y →L[ℂ] Y)ˣ := hU₀.unit
  have hUC : ‖C - (U : Y →L[ℂ] Y)‖ < (‖R‖ + 1)⁻¹ := by
    rwa [IsUnit.unit_spec hU₀, ← dist_eq_norm]
  have hnorm : ‖1 - (U : Y →L[ℂ] Y) * R‖ < 1 := by
    rw [show (1 : Y →L[ℂ] Y) - (U : Y →L[ℂ] Y) * R = (C - (U : Y →L[ℂ] Y)) * R by rw [sub_mul, hCR]]
    calc
      ‖(C - (U : Y →L[ℂ] Y)) * R‖ ≤ ‖C - (U : Y →L[ℂ] Y)‖ * ‖R‖ := norm_mul_le _ _
      _ ≤ ‖C - (U : Y →L[ℂ] Y)‖ * (‖R‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (‖R‖ + 1)⁻¹ * (‖R‖ + 1) := mul_lt_mul_of_pos_right hUC (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  let Ru : (Y →L[ℂ] Y)ˣ := U⁻¹ * Units.oneSub (1 - (U : Y →L[ℂ] Y) * R) hnorm
  have hRu : (Ru : Y →L[ℂ] Y) = R := by
    rw [Units.val_mul, Units.val_oneSub, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
  have hC_eq : C = (↑Ru⁻¹ : Y →L[ℂ] Y) := by
    calc
      C = C * ((Ru : Y →L[ℂ] Y) * ↑Ru⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = (C * R) * ↑Ru⁻¹ := by rw [← mul_assoc, hRu]
      _ = ↑Ru⁻¹ := by rw [hCR, one_mul]
  exact hC_eq ▸ Ru⁻¹.isUnit

private lemma ker_ne_bot_of_isClosed_range_ne_top_of_mem_closure
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {C : Y →L[ℂ] Y} (hC_cl : IsClosed (LinearMap.range (C : Y →ₗ[ℂ] Y) : Set Y))
    (hC_top : LinearMap.range (C : Y →ₗ[ℂ] Y) ≠ ⊤)
    (hC_units : C ∈ closure {U : Y →L[ℂ] Y | IsUnit U}) :
    LinearMap.ker (C : Y →ₗ[ℂ] Y) ≠ ⊥ := by
  intro hbot
  obtain ⟨c, hc_pos, hcoer⟩ := (isClosed_range_iff_exists_norm_le_on_ker_orthogonal C).mp hC_cl
  have hcoer_all : ∀ x : Y, c * ‖x‖ ≤ ‖C x‖ := fun x ↦
    hcoer x (by rw [hbot, Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top)
  let Rc := LinearMap.range (C : Y →ₗ[ℂ] Y)
  have : CompleteSpace Rc := hC_cl.completeSpace_coe
  have hRc_orth : Rcᗮ ≠ ⊥ := fun hb ↦ hC_top <| by
    change Rc = ⊤
    rw [← Submodule.orthogonal_orthogonal (K := Rc), hb, Submodule.bot_orthogonal_eq_top]
  obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hRc_orth
  let y : Y := (‖y₀‖⁻¹ : ℝ) • y₀
  have hy_mem : y ∈ Rcᗮ := by
    rw [show y = ((‖y₀‖⁻¹ : ℝ) : ℂ) • y₀ from (Complex.coe_smul (‖y₀‖⁻¹) y₀).symm]
    exact Rcᗮ.smul_mem _ hy₀_mem
  have hy_norm : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀_ne)]
  obtain ⟨U₀, hU₀, hdist⟩ := Metric.mem_closure_iff.mp hC_units (c / 2) (half_pos hc_pos)
  let U : (Y →L[ℂ] Y)ˣ := hU₀.unit
  have hUC_lt : ‖(U : Y →L[ℂ] Y) - C‖ < c / 2 := by
    rwa [IsUnit.unit_spec hU₀, ← dist_eq_norm, dist_comm]
  let x : Y := (↑U⁻¹ : Y →L[ℂ] Y) y
  have hUx : (U : Y →L[ℂ] Y) x = y := by
    change ((U : Y →L[ℂ] Y) * ↑U⁻¹) y = y; rw [Units.mul_inv]; rfl
  have hinner0 : ⟪y, -C x⟫_ℂ = 0 := by
    have hCx_y : ⟪C x, y⟫_ℂ = 0 := hy_mem (C x) (LinearMap.mem_range_self _ x)
    rw [inner_neg_right, ← inner_conj_symm, hCx_y, map_zero, neg_zero]
  have hpyth : 1 + ‖C x‖ ^ 2 = ‖(U : Y →L[ℂ] Y) x - C x‖ ^ 2 := by
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y (-C x) hinner0
    rw [← sub_eq_add_neg, hy_norm, norm_neg, one_mul, ← hUx, ← sq, ← sq] at hadd
    exact hadd.symm
  have hle_norm : ‖(U : Y →L[ℂ] Y) x - C x‖ ≤ ‖C x‖ := by
    calc
      ‖(U : Y →L[ℂ] Y) x - C x‖ = ‖((U : Y →L[ℂ] Y) - C) x‖ := by simp
      _ ≤ ‖(U : Y →L[ℂ] Y) - C‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hUC_lt.le (norm_nonneg _)
      _ ≤ c * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ ‖C x‖ := hcoer_all x
  have hle_sq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle_norm
  linarith

/-- Mutual primal-dual characterization of `frakCInv Z` on a complex Hilbert space `X`: when `Z`
has generalized index zero, `Z ≠ 0`, and `¬ IsUnit Z`, `C ∈ frakCInv Z` if and only if
`frakSIdCup Z = frakSCupDual C` and `frakSIdCup C = frakSCupDual Z`. -/
theorem frakCInv_eq_dual_eq_set {Z : X →L[ℂ] X}
    (hZ : IsGenIndexZero Z) (hZ0 : Z ≠ 0) (hZ_sing : ¬ IsUnit Z) :
    frakCInv Z =
      {C : X →L[ℂ] X | frakSIdCup Z = frakSCupDual C ∧ frakSIdCup C = frakSCupDual Z} := by
  ext C
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hC ↦ frakCInv_subset_dual_eq_set Z hC, fun ⟨h1, h2⟩ ↦ ?_⟩
  let Kz := LinearMap.ker (Z : X →ₗ[ℂ] X)
  let Rz := LinearMap.range (Z : X →ₗ[ℂ] X)
  let Kc := LinearMap.ker (C : X →ₗ[ℂ] X)
  let Rc := LinearMap.range (C : X →ₗ[ℂ] X)
  have hZ_ne : (frakCInv Z).Nonempty := frakCInv_nonempty_of_isGenIndexZero hZ
  have hSZ : frakSIdCup Z = frakSKer Z := frakSIdCup_eq_frakSKer_of_isGenIndexZero hZ
  have hDZ : frakSCupDual Z = frakSImg Z := frakSCupDual_eq_frakSImg_of_nonempty hZ_ne
  have hkerZ_ne_bot : Kz ≠ ⊥ := fun hb ↦
    hZ_sing (isUnit_of_frakCInv_nonempty_of_ker_eq_bot hZ_ne hb)
  have hkerZ_ne_top : Kz ≠ ⊤ :=
    fun ht ↦ hZ0 (by ext x; exact (ht.symm ▸ Submodule.mem_top : x ∈ Kz))
  have hfrakSKerZ_ne_univ : frakSKer Z ≠ Set.univ := by
    rw [ne_eq, frakSKer_def, mapsTo_eq_univ_iff_bot_or_top]
    exact not_or.mpr ⟨hkerZ_ne_bot, hkerZ_ne_top⟩
  have hkerZ_eq_dualC : frakSKer Z = frakSCupDual C := hSZ.symm.trans h1
  have hC0 : C ≠ 0 := by
    rintro rfl; exact hfrakSKerZ_ne_univ (hkerZ_eq_dualC.trans frakSCupDual_zero_eq_univ)
  have hrangeC_ne_bot : Rc ≠ ⊥ := fun hb ↦ hC0 <| by
    ext x; exact (Submodule.mem_bot ℂ).mp (hb ▸ LinearMap.mem_range_self _ x)
  have hC_cl_units : C ∈ closure {U : X →L[ℂ] X | IsUnit U} :=
    mem_closure_isUnit_of_one_mem_frakSCupDual
      (by rw [← hkerZ_eq_dualC, mem_frakSKer_iff]; exact fun _ hx ↦ hx)
  have hsub1 : {A : X →L[ℂ] X | Set.MapsTo A Kz Kz} ⊆
      {A : X →L[ℂ] X | Set.MapsTo A Rc Rc} := fun A hA ↦
    frakSCupDual_subset_frakSImg_hilbert C (hkerZ_eq_dualC ▸ hA)
  have hrangeC_ne_top : Rc ≠ ⊤ := fun htop ↦ by
    have hU := isUnit_of_range_eq_top_of_mem_closure htop hC_cl_units
    have huniv : frakSCupDual C = Set.univ := by
      rw [← IsUnit.unit_spec hU]; exact frakSCupDual_unit_eq_univ hU.unit
    exact hfrakSKerZ_ne_univ (hkerZ_eq_dualC.trans huniv)
  have hrangeC : Rc = Kz := le_antisymm
    (le_of_mapsTo_subset_of_isClosed_of_ne_top (ContinuousLinearMap.isClosed_ker Z)
      hrangeC_ne_top hsub1)
    (le_of_mapsTo_subset_of_ne_bot hsub1 hrangeC_ne_bot)
  have hC_cl : IsClosed (Rc : Set X) := by
    rw [hrangeC]; exact ContinuousLinearMap.isClosed_ker Z
  have hkerC_ne_bot : Kc ≠ ⊥ :=
    ker_ne_bot_of_isClosed_range_ne_top_of_mem_closure hC_cl hrangeC_ne_top hC_cl_units
  have hkerC_ne_top : Kc ≠ ⊤ :=
    fun ht ↦ hC0 (by ext x; exact (ht.symm ▸ Submodule.mem_top : x ∈ Kc))
  have hsub2 : {A : X →L[ℂ] X | Set.MapsTo A Rz Rz} ⊆
      {A : X →L[ℂ] X | Set.MapsTo A Kc Kc} := fun A hA ↦
    frakSIdCup_subset_frakSKer C (by rw [h2, hDZ]; exact hA)
  have hkerC : Kc = Rz := le_antisymm
    (le_of_mapsTo_subset_of_isClosed_of_ne_top hZ.isClosed_range hkerC_ne_top hsub2)
    (le_of_mapsTo_subset_of_ne_bot hsub2 hkerC_ne_bot)
  rw [frakCInv_eq_frakCPrime hZ, mem_frakCPrime_iff]
  exact ⟨hrangeC, hkerC⟩

/-- Finite-dimensional mutual primal-dual characterization of `frakCInv Z` for non-zero singular
operators `Z`. -/
theorem frakCInv_eq_dual_eq_set_finiteDimensional
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ Y]
    {Z : Y →L[ℂ] Y} (hZ0 : Z ≠ 0) (hZ_sing : ¬ IsUnit Z) :
    frakCInv Z =
      {C : Y →L[ℂ] Y | frakSIdCup Z = frakSCupDual C ∧ frakSIdCup C = frakSCupDual Z} := by
  have : CompleteSpace Y := FiniteDimensional.completeSpace ℂ Y
  exact frakCInv_eq_dual_eq_set (isGenIndexZero_of_finiteDimensional Z) hZ0 hZ_sing

/-- Periodic-exactness characterization of `frakCInv Z`: for any generalized-index-zero operator
`Z : X →L[ℂ] X` on a complex Hilbert space, `C ∈ frakCInv Z` if and only if the 2-periodic sequence
`⋯ → X →[C] X →[Z] X →[C] X → ⋯` is exact at both steps. -/
theorem mem_frakCInv_iff_exact {Z C : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    C ∈ frakCInv Z ↔ Function.Exact C Z ∧ Function.Exact Z C := by
  rw [frakCInv_eq_frakCPrime hZ, mem_frakCPrime_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun y ↦ (SetLike.ext_iff.mp h1 y).symm, fun y ↦ SetLike.ext_iff.mp h2 y⟩,
    fun ⟨h1, h2⟩ ↦ ⟨SetLike.ext fun y ↦ (h1 y).symm, SetLike.ext fun y ↦ h2 y⟩⟩

/-- Periodic-exactness characterization of `frakCInv Z` on `EuclideanSpace ℂ (Fin n)`. -/
theorem mem_frakCInv_iff_exact_euclidean {n : ℕ}
    (Z C : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    C ∈ frakCInv Z ↔ Function.Exact C Z ∧ Function.Exact Z C :=
  mem_frakCInv_iff_exact (isGenIndexZero_of_finiteDimensional Z)

end HilbertClassification

/-! ### Finite-Dimensional Corollaries, Almost-Everywhere Blow-Up, and Introduction Theorems -/

section FiniteDimensionalAndIntro

/-- On any finite-dimensional complex inner product space `X`, `frakSIdCup Z = frakSKer Z` for all
`Z : X →L[ℂ] X`. -/
theorem frakSIdCup_eq_frakSKer_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    (Z : X →L[ℂ] X) :
    frakSIdCup Z = frakSKer Z := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  exact frakSIdCup_eq_frakSKer_of_isGenIndexZero (isGenIndexZero_of_finiteDimensional Z)

/-- Specialization of `frakSIdCup_eq_frakSKer_finiteDimensional` to `EuclideanSpace ℂ (Fin n)`. -/
theorem frakSIdCup_eq_frakSKer_euclidean {n : ℕ}
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    frakSIdCup Z = frakSKer Z :=
  frakSIdCup_eq_frakSKer_finiteDimensional Z

/-- When `Z : X →L[ℂ] X` on a complex Hilbert space has generalized index zero, `frakSIdCup Z`
forms a `ℂ`-subalgebra of `X →L[ℂ] X` coinciding with `frakSKerSubalgebra Z`. -/
def frakSIdCupSubalgebra
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) : Subalgebra ℂ (X →L[ℂ] X) :=
  (frakSKerSubalgebra Z).copy (frakSIdCup Z) (frakSIdCup_eq_frakSKer_of_isGenIndexZero hZ)

/-- Underlying carrier set of `frakSIdCupSubalgebra hZ`. -/
@[simp]
theorem coe_frakSIdCupSubalgebra
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    (frakSIdCupSubalgebra hZ : Set (X →L[ℂ] X)) = frakSIdCup Z := by rfl

/-- Membership in `frakSIdCupSubalgebra hZ` coincides with membership in `frakSIdCup Z`. -/
@[simp]
theorem mem_frakSIdCupSubalgebra
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) (A : X →L[ℂ] X) :
    A ∈ frakSIdCupSubalgebra hZ ↔ A ∈ frakSIdCup Z := by rfl

/-- Dimension formula for `frakSIdCupSubalgebra` on `EuclideanSpace ℂ (Fin n)`: if
`m = dim range Z`, then `dim frakSIdCup(Z) = n^2 - m * n + m^2`. -/
theorem finrank_frakSIdCupSubalgebra {n : ℕ}
    (Z : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    let m := Module.finrank ℂ
      (LinearMap.range (Z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)))
    Module.finrank ℂ (frakSIdCupSubalgebra (isGenIndexZero_of_finiteDimensional Z)) =
      n ^ 2 - m * n + m ^ 2 := by
  intro m
  have heq : frakSIdCupSubalgebra (isGenIndexZero_of_finiteDimensional Z) =
      frakSKerSubalgebra Z := by
    ext A
    simp [frakSIdCup_eq_frakSKer_euclidean]
  rw [heq]
  exact finrank_frakSKerSubalgebra Z

/-- Deterministic sequence blow-up: on any complex normed space `X`, if `A` fails to preserve
`ker Z` and `U : ℕ → (X →L[ℂ] X)ˣ` converges to `Z`, then `‖U k * A * (U k)⁻¹‖ → ∞` as
`k → ∞`. -/
theorem tendsto_norm_conj_atTop_of_not_mapsTo_ker
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A Z : X →L[ℂ] X}
    (hA : ¬ Set.MapsTo A (LinearMap.ker (Z : X →ₗ[ℂ] X)) (LinearMap.ker (Z : X →ₗ[ℂ] X)))
    {U : ℕ → (X →L[ℂ] X)ˣ}
    (hU : Filter.Tendsto (fun k ↦ (U k : X →L[ℂ] X)) Filter.atTop (𝓝 Z)) :
    Filter.Tendsto (fun k ↦ ‖(U k : X →L[ℂ] X) * A * ↑(U k)⁻¹‖) Filter.atTop Filter.atTop := by
  by_contra hnot
  rw [Filter.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  let M : ℝ≥0 := Real.toNNReal (max B 0)
  have hfreq : ∃ᶠ k in Filter.atTop, ‖(U k : X →L[ℂ] X) * A * ↑(U k)⁻¹‖₊ ≤ M :=
    hB.mono fun k hk ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right B 0)]
      exact hk.le.trans (le_max_left B 0)
  have hfin : frakNIdCup A Z < ⊤ := (frakNIdCup_lt_top_iff A Z).mpr ⟨M, fun r hr ↦ by
    obtain ⟨k, hk_r, hk_M⟩ := ((by simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hU r hr :
      ∀ᶠ k in Filter.atTop, ‖(U k : X →L[ℂ] X) - Z‖ < r).and_frequently hfreq).exists
    exact ⟨U k, hk_r, hk_M⟩⟩
  rw [frakNIdCup_eq_top_of_not_mapsTo_ker hA] at hfin
  exact lt_irrefl ⊤ hfin

private lemma frakSKer_measure_zero_of_ne_zero_of_not_isUnit
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [MeasurableSpace (X →L[ℂ] X)] [BorelSpace (X →L[ℂ] X)]
    (μ : Measure (X →L[ℂ] X)) [μ.IsAddHaarMeasure]
    {Z : X →L[ℂ] X} (hZ0 : Z ≠ 0) (hZ_sing : ¬ IsUnit Z) :
    μ (frakSKer Z) = 0 := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  have : FiniteDimensional ℝ X := FiniteDimensional.trans ℝ ℂ X
  have : FiniteDimensional ℝ (X →L[ℂ] X) := FiniteDimensional.trans ℝ ℂ (X →L[ℂ] X)
  let S : Submodule ℝ (X →L[ℂ] X) := (frakSKerSubalgebra Z).toSubmodule.restrictScalars ℝ
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have huniv : frakSKer Z = Set.univ := by
      ext A
      change A ∈ S ↔ True
      rw [htop]
      simp
    rcases (mapsTo_eq_univ_iff_bot_or_top (LinearMap.ker (Z : X →ₗ[ℂ] X))).mp huniv with
      hbot | htop_ker
    · exact hZ_sing (isUnit_of_frakCInv_nonempty_of_ker_eq_bot
        (frakCInv_nonempty_of_isGenIndexZero (isGenIndexZero_of_finiteDimensional Z)) hbot)
    · apply hZ0
      ext x
      exact (htop_ker.symm ▸ Submodule.mem_top : x ∈ LinearMap.ker (Z : X →ₗ[ℂ] X))
  exact Measure.addHaar_submodule μ S hS_ne_top

/-- Almost-everywhere blow-up of `frakNIdCup A Z` on any finite-dimensional complex inner product
space `X` equipped with an additive Haar measure `μ` on `X →L[ℂ] X`, whenever `Z` is singular and
non-zero. -/
theorem ae_frakNIdCup_eq_top
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [MeasurableSpace (X →L[ℂ] X)] [BorelSpace (X →L[ℂ] X)]
    (μ : Measure (X →L[ℂ] X)) [μ.IsAddHaarMeasure]
    {Z : X →L[ℂ] X} (hZ_sing : ¬ IsUnit Z) (hZ0 : Z ≠ 0) :
    ∀ᵐ A ∂μ, frakNIdCup A Z = ⊤ := by
  rw [ae_iff]
  refine measure_mono_null (fun A hA ↦ ?_)
    (frakSKer_measure_zero_of_ne_zero_of_not_isUnit μ hZ0 hZ_sing)
  have hlt : frakNIdCup A Z < ⊤ := lt_top_iff_ne_top.mpr hA
  exact frakSIdCup_subset_frakSKer Z hlt

/-- Almost-everywhere norm blow-up `‖U k * A * (U k)⁻¹‖ → ∞` along any sequence of invertible
operators `U k → Z` on a finite-dimensional complex inner product space `X`, when `Z` is singular
and non-zero. -/
theorem ae_tendsto_norm_conj_atTop
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
    [MeasurableSpace (X →L[ℂ] X)] [BorelSpace (X →L[ℂ] X)]
    (μ : Measure (X →L[ℂ] X)) [μ.IsAddHaarMeasure]
    {Z : X →L[ℂ] X} (hZ_sing : ¬ IsUnit Z) (hZ0 : Z ≠ 0)
    {U : ℕ → (X →L[ℂ] X)ˣ}
    (hU : Filter.Tendsto (fun k ↦ (U k : X →L[ℂ] X)) Filter.atTop (𝓝 Z)) :
    ∀ᵐ A ∂μ, Filter.Tendsto (fun k ↦ ‖(U k : X →L[ℂ] X) * A * ↑(U k)⁻¹‖)
      Filter.atTop Filter.atTop := by
  rw [ae_iff]
  refine measure_mono_null (fun A hA ↦ ?_)
    (frakSKer_measure_zero_of_ne_zero_of_not_isUnit μ hZ0 hZ_sing)
  rw [mem_frakSKer_iff]
  by_contra hnot_ker
  exact hA (tendsto_norm_conj_atTop_of_not_mapsTo_ker hnot_ker hU)

/-- Unmodified similarity classification and generic blow-up: for a generalized-index-zero operator
`Z` on a complex Hilbert space `X`, `Z` is a limit of invertible operators and
`frakSIdCup Z = frakSKer Z`; in finite dimensions, when `Z` is singular and non-zero,
`‖U k * A * (U k)⁻¹‖ → ∞` for Haar-almost all `A` along every invertible approximation
`U k → Z`. -/
theorem intro_unmodified_classification_and_blowup :
    (∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (Z : X →L[ℂ] X), IsGenIndexZero Z →
        (∃ U : ℕ → (X →L[ℂ] X)ˣ,
          Filter.Tendsto (fun k ↦ (U k : X →L[ℂ] X)) Filter.atTop (𝓝 Z)) ∧
        frakSIdCup Z = frakSKer Z) ∧
    (∀ {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [FiniteDimensional ℂ X]
      [MeasurableSpace (X →L[ℂ] X)] [BorelSpace (X →L[ℂ] X)]
      (μ : Measure (X →L[ℂ] X)) [μ.IsAddHaarMeasure]
      {Z : X →L[ℂ] X}, ¬ IsUnit Z → Z ≠ 0 →
      ∀ {U : ℕ → (X →L[ℂ] X)ˣ},
        Filter.Tendsto (fun k ↦ (U k : X →L[ℂ] X)) Filter.atTop (𝓝 Z) →
        ∀ᵐ A ∂μ, Filter.Tendsto (fun k ↦ ‖(U k : X →L[ℂ] X) * A * ↑(U k)⁻¹‖)
          Filter.atTop Filter.atTop) := by
  refine ⟨fun _ hZ ↦ ⟨exists_tendsto_units_of_isGenIndexZero hZ,
    frakSIdCup_eq_frakSKer_of_isGenIndexZero hZ⟩, ?_⟩
  intro _ _ _ _ _ _ μ _ _ hZ_sing hZ0 _ hU
  exact ae_tendsto_norm_conj_atTop μ hZ_sing hZ0 hU

/-- Existence of good paths, characterization of `frakCInv Z`, and kernel-intersection rigidity: for
a generalized-index-zero operator `Z` on a complex Hilbert space `X`, good paths to `Z` exist,
`C ∈ frakCInv Z` iff `ker C = range Z ∧ range C = ker Z`, and every good path `g` to `Z` satisfies
kernel-intersection rigidity at some positive Taylor degree `n`. -/
theorem intro_good_paths_and_kernel_rigidity
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {Z : X →L[ℂ] X} (hZ : IsGenIndexZero Z) :
    Nonempty (GoodPath Z) ∧
    (∀ C : X →L[ℂ] X, C ∈ frakCInv Z ↔
      LinearMap.ker (C : X →ₗ[ℂ] X) = LinearMap.range (Z : X →ₗ[ℂ] X) ∧
      LinearMap.range (C : X →ₗ[ℂ] X) = LinearMap.ker (Z : X →ₗ[ℂ] X)) ∧
    (∀ g : GoodPath Z, ∃ n > 0,
      (∀ m < n, LinearMap.ker (Z : X →ₗ[ℂ] X) ≤ LinearMap.ker (g.fullCoeff m : X →ₗ[ℂ] X)) ∧
      LinearMap.ker (Z : X →ₗ[ℂ] X) ⊓ LinearMap.ker (g.fullCoeff n : X →ₗ[ℂ] X) = ⊥) := by
  refine ⟨exists_goodPath_of_isGenIndexZero hZ, fun C ↦ ?_, fun g ↦ g.exists_ker_rigidity⟩
  rw [frakCInv_eq_frakCPrime hZ, mem_frakCPrime_iff, and_comm]

/-- Non-degenerate standing-hypothesis witness on `EuclideanSpace ℂ (Fin 3)`: there exists a
non-zero singular operator `Z` of generalized index zero with non-trivial kernel and range,
admitting a non-zero polar residue `C ∈ frakCInv Z` and a good path. -/
theorem exists_nondegenerate_isGenIndexZero_and_goodPath :
    ∃ Z : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      Z ≠ 0 ∧ ¬ IsUnit Z ∧ IsGenIndexZero Z ∧
      LinearMap.ker (Z : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ≠ ⊥ ∧
      LinearMap.ker (Z : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ≠ ⊤ ∧
      LinearMap.range (Z : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ≠ ⊥ ∧
      LinearMap.range (Z : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ≠ ⊤ ∧
      (∃ C ∈ frakCInv Z, C ≠ 0) ∧ Nonempty (GoodPath Z) := by
  let E := EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)
  let Z : E := diagProjOp 3 1
  let K := LinearMap.ker (Z : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  let R := LinearMap.range (Z : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    simpa [e₀, EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h
  have he₁ : e₁ ≠ 0 := fun h ↦ by
    simpa [e₁, EuclideanSpace.single] using congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) h
  have hZe₀ : Z e₀ = e₀ := by
    ext i
    rw [show Z = diagProjOp 3 1 from rfl, diagProjOp_apply_coordinate]
    split_ifs with hi
    · rfl
    · have h0i : i ≠ 0 := fun h ↦ by subst h; exact hi (by decide)
      simp [e₀, EuclideanSpace.single, h0i]
  have hZe₁ : e₁ ∈ K := by
    dsimp [K, Z]; rw [mem_ker_diagProjOp_iff]
    intro i hi
    have hi1 : i ≠ 1 := fun h ↦ by subst h; exact absurd hi (by decide)
    simp [e₁, EuclideanSpace.single, hi1]
  have hZ0 : Z ≠ 0 := fun h0 ↦ he₀ (by rw [← hZe₀, h0, zero_apply])
  have hK_bot : K ≠ ⊥ := fun hb ↦ he₁ ((Submodule.mem_bot ℂ).mp (hb ▸ hZe₁))
  have hK_top : K ≠ ⊤ := fun ht ↦ he₀ (hZe₀.symm.trans (ht.symm ▸ Submodule.mem_top : e₀ ∈ K))
  have hZ_sing : ¬ IsUnit Z := by
    rintro ⟨u, hu⟩
    have h1 : (↑u⁻¹ : E) (Z e₁) = e₁ := by
      change ((↑u⁻¹ : E) * Z) e₁ = e₁; rw [← hu, Units.inv_mul]; rfl
    rw [show Z e₁ = 0 from hZe₁, map_zero] at h1
    exact he₁ h1.symm
  have hR_bot : R ≠ ⊥ := fun hb ↦ he₀ ((Submodule.mem_bot ℂ).mp (hb ▸ ⟨e₀, hZe₀⟩))
  have hR_top : R ≠ ⊤ := by
    intro ht
    obtain ⟨w, hw⟩ : e₁ ∈ R := ht.symm ▸ Submodule.mem_top
    have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) hw
    change diagProjOp 3 1 w 1 = e₁ 1 at hc
    rw [diagProjOp_apply_coordinate] at hc
    simp [e₁, EuclideanSpace.single] at hc
  have hZ_gen : IsGenIndexZero Z := isGenIndexZero_of_finiteDimensional Z
  obtain ⟨C, hC⟩ := frakCInv_nonempty_of_isGenIndexZero hZ_gen
  have hC0 : C ≠ 0 := by
    rintro rfl
    apply hK_bot
    have hr : LinearMap.range ((0 : E) : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin 3)) = K := range_eq_ker_of_mem_frakCInv hC
    rw [← hr]; ext x; simp
  exact ⟨Z, hZ0, hZ_sing, hZ_gen, hK_bot, hK_top, hR_bot, hR_top, ⟨C, hC, hC0⟩,
    exists_goodPath_of_isGenIndexZero hZ_gen⟩

end FiniteDimensionalAndIntro

end

end Papers.arxiv_2410_19161

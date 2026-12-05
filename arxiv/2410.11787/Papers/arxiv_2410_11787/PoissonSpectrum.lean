module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Dynamics.Ergodic.FockMixing
public import PaperLib.Dynamics.Ergodic.PoissonChaos
public import PaperLib.Dynamics.Ergodic.PoissonSuspension
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure
public import Papers.arxiv_2410_11787.GordinHomoclinic
public import Papers.arxiv_2410_11787.KatokLimits
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.SpectralProperties
public import Papers.arxiv_2410_11787.UnitarySpectrum

import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Poisson Fock Subspaces and Singular Continuous Spectrum

Formalizes the zero-mean Poisson suspension subspace `poissonZeroMeanSubspace`, its unitary
Fock space identification `poissonZeroMeanFockEquiv`, weak operator convergence along binary
half-identity stages on symmetric Fock space, purely singular spectrum on $L^2(\mu_\circ)$ via
the Riemann–Lebesgue lemma, and purely singular continuous spectrum on the zero-mean subspace
`poissonZeroMeanSubspace` via weak mixing of Poisson suspensions of null rank-one systems.

## Main declarations

- `Papers.«arxiv-2410.11787».poissonZeroMeanSubspace`,
  `Papers.«arxiv-2410.11787».fockZeroMeanSubspace`,
  `Papers.«arxiv-2410.11787».poissonZeroMeanFockEquiv`,
  `Papers.«arxiv-2410.11787».poissonZeroMeanOp`,
  `Papers.«arxiv-2410.11787».poissonZeroMeanOp_mem_unitary`.
- `Papers.«arxiv-2410.11787».poissonAut_singularSubspace_eq_top`: purely singular Koopman
  spectrum on $L^2(\mu_\circ)$ when `p.HasBinaryHalfStages`.
- `Papers.«arxiv-2410.11787».poissonZeroMeanOp_continuousSubspace_eq_top`,
  `Papers.«arxiv-2410.11787».poissonZeroMeanOp_singularContinuousSubspace_eq_top`: purely
  singular continuous Koopman spectrum on $L^2_0(\mu_\circ)$.

## Source correspondence

Corresponds to the singular-spectrum and zero-mean continuous-spectrum results in Sections 2–3
of `arXiv:2410.11787`.

## Formalization notes

The two-block Katok-spacer formula analysis is treated in `PoissonSimpleSpectrum.lean` and
`KatokTwoBlock.lean`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set PaperLib.SymmetricFock TauCeti
open _root_.SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

local notation "fockUnitary" => _root_.SymmetricFock.secondQuantUnitary

namespace Papers.arxiv_2410_11787

/-! ### 1. Zero-Mean Subspace and Fock Space Intertwining -/

section PoissonZeroMean

/-- Orthogonal complement of constant functions in `Lp ℂ 2 phaseVol.poissonLaw`. -/
def poissonZeroMeanSubspace : Submodule ℂ (Lp ℂ 2 phaseVol.poissonLaw) :=
  (Submodule.span ℂ {constOneLp phaseVol.poissonLaw})ᗮ

/-- Unfolding lemma for `poissonZeroMeanSubspace`. -/
lemma poissonZeroMeanSubspace_def :
    poissonZeroMeanSubspace = (Submodule.span ℂ {constOneLp phaseVol.poissonLaw})ᗮ :=
  rfl

/-- Logical characterization of membership in `poissonZeroMeanSubspace`. -/
@[simp, grind =]
theorem mem_poissonZeroMeanSubspace_iff (f : Lp ℂ 2 phaseVol.poissonLaw) :
    f ∈ poissonZeroMeanSubspace ↔ ⟪constOneLp phaseVol.poissonLaw, f⟫_ℂ = 0 := by
  rw [poissonZeroMeanSubspace_def, Submodule.mem_orthogonal]
  constructor
  · intro h
    exact h (constOneLp phaseVol.poissonLaw) (Submodule.subset_span rfl)
  · intro h u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_smul_left, h, mul_zero]

instance instIsClosedPoissonZeroMeanSubspace :
    IsClosed (poissonZeroMeanSubspace : Set (Lp ℂ 2 phaseVol.poissonLaw)) :=
  Submodule.isClosed_orthogonal _

instance instCompleteSpacePoissonZeroMeanSubspace : CompleteSpace poissonZeroMeanSubspace :=
  instIsClosedPoissonZeroMeanSubspace.completeSpace_coe

/-- Subspace of symmetric Fock space vectors with vanishing `0`-particle (vacuum) component. -/
def fockZeroMeanSubspace : Submodule ℂ (SymFock (Lp ℂ 2 phaseVol)) :=
  (Submodule.span ℂ {(vacuum : SymFock (Lp ℂ 2 phaseVol))})ᗮ

/-- Membership in `fockZeroMeanSubspace` holds iff the `0`-particle component vanishes. -/
@[simp, grind =]
theorem mem_fockZeroMeanSubspace_iff (Φ : SymFock (Lp ℂ 2 phaseVol)) :
    Φ ∈ fockZeroMeanSubspace ↔ Φ 0 = 0 := by
  rw [fockZeroMeanSubspace, Submodule.mem_orthogonal]
  constructor
  · intro h
    have hvac : ⟪(vacuum : SymFock (Lp ℂ 2 phaseVol)), Φ⟫_ℂ = 0 :=
      h vacuum (Submodule.subset_span rfl)
    rw [vacuum_def, inner_sectorIncl_left] at hvac
    have h0 : ⟪symPow 0 (0 : Lp ℂ 2 phaseVol),
        (symSectorZeroEquiv (H := Lp ℂ 2 phaseVol)).symm
          (symSectorZeroEquiv (H := Lp ℂ 2 phaseVol) (Φ 0))⟫_ℂ = 0 := by
      simpa using hvac
    rw [symSectorZeroEquiv_symm_apply, inner_smul_right, inner_symPow, pow_zero, mul_one] at h0
    have hmap : symSectorZeroEquiv (H := Lp ℂ 2 phaseVol) (Φ 0) = 0 := h0
    simpa using congrArg (symSectorZeroEquiv (H := Lp ℂ 2 phaseVol)).symm hmap
  · intro h0 u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_smul_left, vacuum_def, inner_sectorIncl_left, h0, inner_zero_right, mul_zero]

instance instIsClosedFockZeroMeanSubspace :
    IsClosed (fockZeroMeanSubspace : Set (SymFock (Lp ℂ 2 phaseVol))) :=
  Submodule.isClosed_orthogonal _

instance instCompleteSpaceFockZeroMeanSubspace : CompleteSpace fockZeroMeanSubspace :=
  instIsClosedFockZeroMeanSubspace.completeSpace_coe

lemma fockEquiv_map_zeroMean (Φ : SymFock (Lp ℂ 2 phaseVol)) :
    poissonFockEquiv phaseVol Φ ∈ poissonZeroMeanSubspace ↔ Φ ∈ fockZeroMeanSubspace := by
  rw [mem_poissonZeroMeanSubspace_iff, ← poissonFockEquiv_vacuum phaseVol,
    (poissonFockEquiv phaseVol).inner_map_map]
  constructor
  · intro h
    rw [mem_fockZeroMeanSubspace_iff]
    rw [vacuum_def, inner_sectorIncl_left] at h
    have h0 : ⟪symPow 0 (0 : Lp ℂ 2 phaseVol),
        (symSectorZeroEquiv (H := Lp ℂ 2 phaseVol)).symm
          (symSectorZeroEquiv (H := Lp ℂ 2 phaseVol) (Φ 0))⟫_ℂ = 0 := by
      simpa using h
    rw [symSectorZeroEquiv_symm_apply, inner_smul_right, inner_symPow, pow_zero, mul_one] at h0
    have hmap : symSectorZeroEquiv (H := Lp ℂ 2 phaseVol) (Φ 0) = 0 := h0
    simpa using congrArg (symSectorZeroEquiv (H := Lp ℂ 2 phaseVol)).symm hmap
  · intro h
    rw [mem_fockZeroMeanSubspace_iff] at h
    rw [vacuum_def, inner_sectorIncl_left, h, inner_zero_right]

/-- Restricted unitary equivalence between `fockZeroMeanSubspace` and `poissonZeroMeanSubspace`. -/
def poissonZeroMeanFockEquiv :
    fockZeroMeanSubspace ≃ₗᵢ[ℂ] poissonZeroMeanSubspace where
  toFun Φ := ⟨poissonFockEquiv phaseVol Φ.1, (fockEquiv_map_zeroMean Φ.1).mpr Φ.2⟩
  invFun f := ⟨(poissonFockEquiv phaseVol).symm f.1, by
    rw [← fockEquiv_map_zeroMean, LinearIsometryEquiv.apply_symm_apply]
    exact f.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul _ c x.1)
  left_inv x := Subtype.ext ((poissonFockEquiv phaseVol).left_inv x.1)
  right_inv y := Subtype.ext ((poissonFockEquiv phaseVol).right_inv y.1)
  norm_map' x := (poissonFockEquiv phaseVol).norm_map x.1

lemma poissonAut_comp_symm_ae (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    (poissonAut T hT : Measure PhaseSpace → Measure PhaseSpace) ∘
      (poissonAut T.symm (hT.symm T) : Measure PhaseSpace → Measure PhaseSpace) =ᵐ[
        phaseVol.poissonLaw] id :=
  Eventually.of_forall fun θ ↦ by
    simp [poissonAut, Measure.map_map T.measurable T.symm.measurable]

lemma star_koopman_poissonAut (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    star (koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT)) =
      koopmanL2CLM (poissonAut T.symm (hT.symm T))
        (measurePreserving_poissonAut T.symm (hT.symm T)) :=
  adjoint_koopmanL2CLM (measurePreserving_poissonAut T hT)
    (measurePreserving_poissonAut T.symm (hT.symm T)) (poissonAut_comp_symm_ae T hT)

lemma inner_constOne_koopman_poissonAut (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (f : Lp ℂ 2 phaseVol.poissonLaw) :
    ⟪constOneLp phaseVol.poissonLaw,
        koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT) f⟫_ℂ =
      ⟪constOneLp phaseVol.poissonLaw, f⟫_ℂ := by
  have hmp1 := measurePreserving_poissonAut T hT
  have hmp2 := measurePreserving_poissonAut T.symm (hT.symm T)
  have hinv_sym : koopmanL2CLM (poissonAut T.symm (hT.symm T)) hmp2
      (constOneLp phaseVol.poissonLaw) = constOneLp phaseVol.poissonLaw := by
    apply Lp.ext
    filter_upwards [coeFn_koopmanL2 (poissonAut T.symm (hT.symm T)) hmp2
        (constOneLp phaseVol.poissonLaw),
      hmp2.quasiMeasurePreserving.ae_eq_comp (constOneLp_coeFn phaseVol.poissonLaw),
      constOneLp_coeFn phaseVol.poissonLaw] with θ h1 h2 h3
    rw [koopmanL2CLM_apply, h1, h2, Function.comp_apply]
    simpa [Function.const_apply] using h3.symm
  calc
    ⟪constOneLp phaseVol.poissonLaw, koopmanL2CLM (poissonAut T hT) hmp1 f⟫_ℂ
        = ⟪(ContinuousLinearMap.adjoint (koopmanL2CLM (poissonAut T hT) hmp1))
            (constOneLp phaseVol.poissonLaw), f⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = ⟪star (koopmanL2CLM (poissonAut T hT) hmp1) (constOneLp phaseVol.poissonLaw), f⟫_ℂ := by
          rw [← ContinuousLinearMap.star_eq_adjoint]
    _ = ⟪constOneLp phaseVol.poissonLaw, f⟫_ℂ := by
          rw [star_koopman_poissonAut T hT, hinv_sym]

/-- The Poisson suspension Koopman operator restricted to `poissonZeroMeanSubspace`. -/
def poissonZeroMeanOp (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    poissonZeroMeanSubspace →L[ℂ] poissonZeroMeanSubspace :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT) f.1, by
        rw [mem_poissonZeroMeanSubspace_iff, inner_constOne_koopman_poissonAut]
        exact (mem_poissonZeroMeanSubspace_iff f.1).mp f.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
    1 (fun f ↦ by
      change ‖koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT) f.1‖ ≤ 1 * ‖f.1‖
      rw [one_mul, norm_koopmanL2CLM_apply])

@[simp]
lemma coe_poissonZeroMeanOp_apply (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (f : poissonZeroMeanSubspace) :
    (poissonZeroMeanOp T hT f : Lp ℂ 2 phaseVol.poissonLaw) =
      koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT) f.1 :=
  rfl

@[simp]
lemma coe_poissonZeroMeanOp_pow_apply (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (n : ℕ) (f : poissonZeroMeanSubspace) :
    ((poissonZeroMeanOp T hT ^ n) f : Lp ℂ 2 phaseVol.poissonLaw) =
      (koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT) ^ n) f.1 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      coe_poissonZeroMeanOp_apply, ih]

private def poissonZeroMeanEquiv (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    poissonZeroMeanSubspace ≃ₗᵢ[ℂ] poissonZeroMeanSubspace where
  toFun f := poissonZeroMeanOp T hT f
  invFun f := poissonZeroMeanOp T.symm (hT.symm T) f
  map_add' x y := map_add _ x y
  map_smul' c x := map_smul _ c x
  left_inv f := Subtype.ext <| by
    have hmul := DFunLike.congr_fun
      (adjoint_mul_koopmanL2CLM (measurePreserving_poissonAut T hT)
        (measurePreserving_poissonAut T.symm (hT.symm T)) (poissonAut_comp_symm_ae T hT)) f.1
    simpa [mul_apply_eq_comp] using hmul
  right_inv f := Subtype.ext <| by
    have hmul := DFunLike.congr_fun
      (koopmanL2CLM_mul_adjoint (measurePreserving_poissonAut T hT)
        (measurePreserving_poissonAut T.symm (hT.symm T)) (poissonAut_comp_symm_ae T hT)) f.1
    simpa [mul_apply_eq_comp] using hmul
  norm_map' f := norm_koopmanL2CLM_apply _ _ f.1

private lemma poissonZeroMeanEquiv_toCLM (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    ((poissonZeroMeanEquiv T hT : poissonZeroMeanSubspace ≃ₗᵢ[ℂ] poissonZeroMeanSubspace) :
      poissonZeroMeanSubspace →L[ℂ] poissonZeroMeanSubspace) = poissonZeroMeanOp T hT := by
  ext1 f
  rfl

private lemma poissonZeroMeanEquiv_symm_toCLM (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    (((poissonZeroMeanEquiv T hT).symm : poissonZeroMeanSubspace ≃ₗᵢ[ℂ] poissonZeroMeanSubspace) :
      poissonZeroMeanSubspace →L[ℂ] poissonZeroMeanSubspace) =
      poissonZeroMeanOp T.symm (hT.symm T) := by
  ext1 f
  rfl

private lemma star_poissonZeroMeanOp (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    star (poissonZeroMeanOp T hT) = poissonZeroMeanOp T.symm (hT.symm T) := by
  rw [← poissonZeroMeanEquiv_toCLM T hT, LinearIsometryEquiv.star_eq_symm,
    poissonZeroMeanEquiv_symm_toCLM T hT]

/-- `poissonZeroMeanOp T hT` is unitary on `poissonZeroMeanSubspace`. -/
theorem poissonZeroMeanOp_mem_unitary (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    poissonZeroMeanOp T hT ∈ unitary (poissonZeroMeanSubspace →L[ℂ] poissonZeroMeanSubspace) := by
  let V := poissonZeroMeanOp T hT
  let V' := poissonZeroMeanOp T.symm (hT.symm T)
  have h1 : V' * V = 1 := by
    ext1 f
    exact (poissonZeroMeanEquiv T hT).left_inv f
  have h2 : V * V' = 1 := by
    ext1 f
    exact (poissonZeroMeanEquiv T hT).right_inv f
  have hadj : star V = V' := star_poissonZeroMeanOp T hT
  exact ⟨by rw [hadj, h1], by rw [hadj, h2]⟩

/-- Base unitary equivalence on `Lp ℂ 2 phaseVol` induced by `T : PhaseSpace ≃ᵐ PhaseSpace`. -/
abbrev baseUnitaryEquiv (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol :=
  Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hT (hT.symm T)
    (Eventually.of_forall T.apply_symm_apply)

@[simp]
lemma coe_baseUnitaryEquiv (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (f : Lp ℂ 2 phaseVol) :
    baseUnitaryEquiv T hT f = koopmanL2CLM T hT f :=
  Lp.compMeasurePreservingₗᵢEquiv_apply (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hT (hT.symm T)
    (Eventually.of_forall T.apply_symm_apply) f

lemma baseUnitaryEquiv_symm (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (f : Lp ℂ 2 phaseVol) :
    (baseUnitaryEquiv T hT).symm f = koopmanL2CLM T.symm (hT.symm T) f :=
  Lp.compMeasurePreservingₗᵢEquiv_symm_apply (E := ℂ) (p := (2 : ℝ≥0∞)) ℂ hT (hT.symm T)
    (Eventually.of_forall T.apply_symm_apply) f

lemma fockUnitary_one_eq (Φ : SymFock (Lp ℂ 2 phaseVol)) :
    fockUnitary (1 : Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol) Φ = Φ := by
  refine eq_of_forall_inner_expVec_right fun f ↦ ?_
  have hf1 : (1 : Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol) f = f := rfl
  have hmap := (fockUnitary (1 : Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol)).inner_map_map Φ
    (expVec f)
  calc
    ⟪fockUnitary (1 : Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol) Φ, expVec f⟫_ℂ
        = ⟪fockUnitary (1 : Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol) Φ,
            fockUnitary (1 : Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol) (expVec f)⟫_ℂ := by
          rw [secondQuantUnitary_expVec, hf1]
    _ = ⟪Φ, expVec f⟫_ℂ := hmap

lemma fockUnitary_mul_eq (u v : Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol)
    (Φ : SymFock (Lp ℂ 2 phaseVol)) :
    fockUnitary (u * v) Φ = fockUnitary u (fockUnitary v Φ) := by
  refine eq_of_forall_inner_expVec_right fun f ↦ ?_
  have h1 : fockUnitary (u * v) (expVec ((u * v).symm f)) = expVec f := by
    rw [secondQuantUnitary_expVec, LinearIsometryEquiv.apply_symm_apply]
  have h2 : fockUnitary u (fockUnitary v (expVec ((u * v).symm f))) = expVec f := by
    rw [secondQuantUnitary_expVec, secondQuantUnitary_expVec]
    change expVec (u (v (v.symm (u.symm f)))) = expVec f
    rw [v.apply_symm_apply, u.apply_symm_apply]
  calc
    ⟪fockUnitary (u * v) Φ, expVec f⟫_ℂ
        = ⟪fockUnitary (u * v) Φ, fockUnitary (u * v) (expVec ((u * v).symm f))⟫_ℂ := by
          rw [h1]
    _ = ⟪Φ, expVec ((u * v).symm f)⟫_ℂ := (fockUnitary (u * v)).inner_map_map _ _
    _ = ⟪fockUnitary v Φ, fockUnitary v (expVec ((u * v).symm f))⟫_ℂ :=
          ((fockUnitary v).inner_map_map _ _).symm
    _ = ⟪fockUnitary u (fockUnitary v Φ),
          fockUnitary u (fockUnitary v (expVec ((u * v).symm f)))⟫_ℂ :=
          ((fockUnitary u).inner_map_map _ _).symm
    _ = ⟪fockUnitary u (fockUnitary v Φ), expVec f⟫_ℂ := by rw [h2]

lemma fockUnitary_pow_eq (u : Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol)
    (n : ℕ) (Φ : SymFock (Lp ℂ 2 phaseVol)) :
    fockUnitary (u ^ n) Φ = (fockUnitary u ^ n) Φ := by
  induction n generalizing Φ with
  | zero =>
    rw [pow_zero, pow_zero]
    exact fockUnitary_one_eq Φ
  | succ n ih =>
    rw [pow_succ, pow_succ, fockUnitary_mul_eq, ih]
    rfl

lemma baseUnitaryEquiv_pow (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (n : ℕ) (f : Lp ℂ 2 phaseVol) :
    (baseUnitaryEquiv T hT ^ n) f = (koopmanL2CLM T hT ^ n) f := by
  induction n generalizing f with
  | zero => simp [LinearIsometryEquiv.coe_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      mul_apply_eq_comp, coe_baseUnitaryEquiv, ih]

lemma poissonFockEquiv_intertwines_aut (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (Φ : SymFock (Lp ℂ 2 phaseVol)) :
    koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT)
        (poissonFockEquiv phaseVol Φ) =
      poissonFockEquiv phaseVol (fockUnitary (baseUnitaryEquiv T hT) Φ) := by
  have h := poissonFockEquiv_intertwines phaseVol hT (hT.symm T)
    (Eventually.of_forall T.apply_symm_apply) Φ
  refine Eq.trans ?_ h.symm
  rw [koopmanL2CLM_apply, koopmanL2_def, Lp.compMeasurePreservingₗᵢ_apply,
    Lp.compMeasurePreservingₗᵢEquiv_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (poissonFockEquiv phaseVol Φ)
      (measurePreserving_poissonAut T hT),
    Lp.coeFn_compMeasurePreserving (poissonFockEquiv phaseVol Φ)
      (measurePreserving_map_poissonLaw hT)] with ω h1 h2
  rw [h1, h2]
  rfl

lemma poissonFockEquiv_intertwines_pow (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (n : ℕ) (Φ : SymFock (Lp ℂ 2 phaseVol)) :
    (koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT) ^ n)
        (poissonFockEquiv phaseVol Φ) =
      poissonFockEquiv phaseVol (fockUnitary (baseUnitaryEquiv T hT ^ n) Φ) := by
  rw [fockUnitary_pow_eq]
  induction n generalizing Φ with
  | zero => simp [LinearIsometryEquiv.coe_one]
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, LinearIsometryEquiv.coe_mul,
      Function.comp_apply, ih, poissonFockEquiv_intertwines_aut]

/-- Second-quantized unitary operator restricted to `fockZeroMeanSubspace`. -/
def fockZeroMeanOp (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    fockZeroMeanSubspace →L[ℂ] fockZeroMeanSubspace :=
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ ⟨fockUnitary (baseUnitaryEquiv T hT) Φ.1, by
        rw [mem_fockZeroMeanSubspace_iff, secondQuantUnitary_apply, symEquiv_zero]
        exact (mem_fockZeroMeanSubspace_iff Φ.1).mp Φ.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) }
    1 (fun Φ ↦ by
      change ‖fockUnitary (baseUnitaryEquiv T hT) Φ.1‖ ≤ 1 * ‖Φ.1‖
      rw [one_mul, LinearIsometryEquiv.norm_map])

@[simp]
lemma coe_fockZeroMeanOp_apply (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (Φ : fockZeroMeanSubspace) :
    (fockZeroMeanOp T hT Φ : SymFock (Lp ℂ 2 phaseVol)) =
      fockUnitary (baseUnitaryEquiv T hT) Φ.1 :=
  rfl

private def fockZeroMeanEquiv (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    fockZeroMeanSubspace ≃ₗᵢ[ℂ] fockZeroMeanSubspace where
  toFun Φ := fockZeroMeanOp T hT Φ
  invFun Φ := ⟨(fockUnitary (baseUnitaryEquiv T hT)).symm Φ.1, by
    rw [mem_fockZeroMeanSubspace_iff, secondQuantUnitary_symm, secondQuantUnitary_apply,
      symEquiv_zero]
    exact (mem_fockZeroMeanSubspace_iff Φ.1).mp Φ.2⟩
  map_add' x y := map_add _ x y
  map_smul' c x := map_smul _ c x
  left_inv x := Subtype.ext ((fockUnitary (baseUnitaryEquiv T hT)).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((fockUnitary (baseUnitaryEquiv T hT)).apply_symm_apply x.1)
  norm_map' x := (fockUnitary (baseUnitaryEquiv T hT)).norm_map x.1

private lemma star_fockZeroMeanOp (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    star (fockZeroMeanOp T hT) =
      ((fockZeroMeanEquiv T hT).symm : fockZeroMeanSubspace →L[ℂ] fockZeroMeanSubspace) := by
  have he : ((fockZeroMeanEquiv T hT : fockZeroMeanSubspace →L[ℂ] fockZeroMeanSubspace)) =
      fockZeroMeanOp T hT :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [← he]
  exact LinearIsometryEquiv.star_eq_symm (fockZeroMeanEquiv T hT)

lemma fockZeroMeanOp_mem_unitary (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    fockZeroMeanOp T hT ∈ unitary (fockZeroMeanSubspace →L[ℂ] fockZeroMeanSubspace) := by
  have hstar : star (fockZeroMeanOp T hT) =
      ((fockZeroMeanEquiv T hT).symm : fockZeroMeanSubspace →L[ℂ] fockZeroMeanSubspace) :=
    star_fockZeroMeanOp T hT
  have h1 : star (fockZeroMeanOp T hT) * fockZeroMeanOp T hT = 1 :=
    ContinuousLinearMap.ext fun x ↦ by
      change (star (fockZeroMeanOp T hT)) (fockZeroMeanOp T hT x) = x
      rw [hstar]
      exact (fockZeroMeanEquiv T hT).left_inv x
  have h2 : fockZeroMeanOp T hT * star (fockZeroMeanOp T hT) = 1 :=
    ContinuousLinearMap.ext fun x ↦ by
      change fockZeroMeanOp T hT ((star (fockZeroMeanOp T hT)) x) = x
      rw [hstar]
      exact (fockZeroMeanEquiv T hT).right_inv x
  exact ⟨h1, h2⟩

lemma poissonZeroMean_conj_fock (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (Φ : fockZeroMeanSubspace) :
    poissonZeroMeanOp T hT (poissonZeroMeanFockEquiv Φ) =
      poissonZeroMeanFockEquiv (fockZeroMeanOp T hT Φ) := by
  apply Subtype.ext
  exact poissonFockEquiv_intertwines_aut T hT Φ.1

end PoissonZeroMean

/-! ### 2. Weak Operator Limits on Fock Space and Singular Continuous Spectrum -/

section FockWeakConvergenceAndSingularSpectrum

lemma tendsto_inner_fockUnitary_half (p : RankOneParams)
    (hp : p.HasBinaryHalfStages) (Ψ Φ : SymFock (Lp ℂ 2 phaseVol)) :
    Tendsto
      (fun k ↦ ⟪fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving ^
        p.height (hp.choose k)) Ψ, Φ⟫_ℂ)
      atTop (𝓝 (∑' n : ℕ, (1 / 2 : ℂ) ^ n * ⟪Ψ n, Φ n⟫_ℂ)) := by
  let j := hp.choose
  let U_equiv : ℕ → (Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol) :=
    fun k ↦ baseUnitaryEquiv p.equiv p.measurePreserving ^ p.height (j k)
  let U := koopmanL2CLM p.equiv p.measurePreserving
  have hU_sector : ∀ (n : ℕ) (x y : Lp ℂ 2 phaseVol),
      Tendsto (fun k ↦ ⟪symEquiv n (U_equiv k) (symPow n x), symPow n y⟫_ℂ)
        atTop (𝓝 ((1 / 2 : ℂ) ^ n * ⟪symPow n x, symPow n y⟫_ℂ)) := by
    intro n x y
    have heq : ∀ k : ℕ,
        ⟪symEquiv n (U_equiv k) (symPow n x), symPow n y⟫_ℂ =
          ⟪(U ^ p.height (j k)) x, y⟫_ℂ ^ n := fun k ↦ by
      rw [symEquiv_symPow, inner_symPow, baseUnitaryEquiv_pow]
    simp_rw [heq]
    rw [inner_symPow, ← mul_pow]
    have hraw := p.tendsto_inner_koopmanOp_half hp x y
    exact hraw.pow n
  have hsector_all : ∀ (n : ℕ) (ψ φ : SymSector (Lp ℂ 2 phaseVol) n),
      Tendsto (fun k ↦ ⟪symEquiv n (U_equiv k) ψ, φ⟫_ℂ)
        atTop (𝓝 ((1 / 2 : ℂ) ^ n * ⟪ψ, φ⟫_ℂ)) := by
    intro n ψ φ
    let Tseq : ℕ → SymSector (Lp ℂ 2 phaseVol) n →L[ℂ] SymSector (Lp ℂ 2 phaseVol) n :=
      fun k ↦ (symEquiv n (U_equiv k) : SymSector (Lp ℂ 2 phaseVol) n →L[ℂ]
        SymSector (Lp ℂ 2 phaseVol) n)
    let Tlim : SymSector (Lp ℂ 2 phaseVol) n →L[ℂ] SymSector (Lp ℂ 2 phaseVol) n :=
      (1 / 2 : ℂ) ^ n • ContinuousLinearMap.id ℂ _
    have hTlim : ⟪Tlim ψ, φ⟫_ℂ = (1 / 2 : ℂ) ^ n * ⟪ψ, φ⟫_ℂ := by
      simp only [Tlim, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
        map_pow, map_div₀, map_one, map_ofNat]
    rw [← hTlim]
    refine tendsto_inner_of_dense_bounded Tseq 1 (fun k ↦ ?_) Tlim
      (Submodule.span ℂ (Set.range (symPow n)))
      (topologicalClosure_span_range_symPow n) ?_ ψ φ
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        change ‖symEquiv n (U_equiv k) v‖ ≤ 1 * ‖v‖
        rw [one_mul, LinearIsometryEquiv.norm_map]
    · intro u hu v hv
      induction hu using Submodule.span_induction with
      | mem _ hmem₁ =>
        rcases hmem₁ with ⟨x, rfl⟩
        induction hv using Submodule.span_induction with
        | mem _ hmem₂ =>
          rcases hmem₂ with ⟨y, rfl⟩
          have heq_t : ⟪Tlim (symPow n x), symPow n y⟫_ℂ =
              (1 / 2 : ℂ) ^ n * ⟪symPow n x, symPow n y⟫_ℂ := by
            simp only [Tlim, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
              map_pow, map_div₀, map_one, map_ofNat]
          rw [heq_t]
          exact hU_sector n x y
        | zero => simp
        | add a b _ _ iha ihb =>
          simp only [inner_add_right]
          exact iha.add ihb
        | smul c a _ iha =>
          simp only [inner_smul_right]
          exact tendsto_const_nhds.mul iha
      | zero => simp
      | add a b _ _ iha ihb =>
        simp only [map_add, inner_add_left]
        exact iha.add ihb
      | smul c a _ iha =>
        simp only [map_smul, inner_smul_left]
        exact tendsto_const_nhds.mul iha
  have heq_tsum : ∀ k : ℕ,
      ⟪fockUnitary (U_equiv k) Ψ, Φ⟫_ℂ =
        ∑' n : ℕ, ⟪symEquiv n (U_equiv k) (Ψ n), Φ n⟫_ℂ := fun k ↦ by
    rw [lp.inner_eq_tsum]
    rfl
  refine (tendsto_congr fun k ↦ heq_tsum k).mpr ?_
  let bound : ℕ → ℝ := fun n ↦ ‖Ψ n‖ * ‖Φ n‖
  have hbound_sum : Summable bound := by
    have hsum1 : Summable (fun n ↦ ‖Ψ n‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp Ψ).summable (by norm_num)
    have hsum2 : Summable (fun n ↦ ‖Φ n‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp Φ).summable (by norm_num)
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun n ↦ ?_) ((hsum1.add hsum2).div_const 2)
    have hsq : 0 ≤ (‖Ψ n‖ - ‖Φ n‖) ^ 2 := sq_nonneg _
    nlinarith
  refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ hsector_all n (Ψ n) (Φ n))
    (.of_forall fun k n ↦ ?_)
  calc
    ‖⟪symEquiv n (U_equiv k) (Ψ n), Φ n⟫_ℂ‖
        ≤ ‖symEquiv n (U_equiv k) (Ψ n)‖ * ‖Φ n‖ := norm_inner_le_norm _ _
    _ = ‖Ψ n‖ * ‖Φ n‖ := by rw [LinearIsometryEquiv.norm_map]

lemma tendsto_inner_zero_of_absolutelyContinuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) {f : H}
    (hf : ((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag f ≪ volume) :
    Tendsto (fun k ↦ ⟪(U ^ m k) f, f⟫_ℂ) atTop (𝓝 0) := by
  let P := unitarySpectralPVM U hU
  let Pa := P.map circleArg measurable_circleArg
  let ν : Measure ℝ := Pa.diag f
  have hν_ac : ν ≪ (volume : Measure ℝ) := hf
  have hν_Ioc : ν (Set.Ioc (-Real.pi) Real.pi)ᶜ = 0 := by
    dsimp only [ν, Pa]
    rw [ProjValMeasure.map_diag, Measure.map_apply measurable_circleArg measurableSet_Ioc.compl]
    have hpre : circleArg ⁻¹' (Set.Ioc (-Real.pi) Real.pi)ᶜ = ∅ := by
      ext z; simp [circleArg_mem_Ioc z]
    rw [hpre, measure_empty]
  let g_rn : ℝ → ℝ := fun θ ↦ (Set.Ioc (-Real.pi) Real.pi).indicator
    (fun θ ↦ (ν.rnDeriv (volume : Measure ℝ) θ).toReal) θ
  have hν_eq_dens : ν = (volume : Measure ℝ).withDensity (ν.rnDeriv (volume : Measure ℝ)) :=
    (Measure.withDensity_rnDeriv_eq ν (volume : Measure ℝ) hν_ac).symm
  have hdiag_int : ∀ k : ℕ,
      ⟪(U ^ m k) f, f⟫_ℂ =
        ∫ θ : ℝ, Real.fourierChar (-(θ * ((m k : ℝ) / (2 * Real.pi)))) • (g_rn θ : ℂ)
          ∂(volume : Measure ℝ) := by
    intro k
    rw [inner_unitary_pow_left U hU (m k) f]
    have hmap : ∫ z : Metric.sphere (0 : ℂ) 1, star (z : ℂ) ^ m k ∂(P.diag f) =
        ∫ θ : ℝ, Complex.exp (-Complex.I * (m k : ℂ) * (θ : ℂ)) ∂ν := by
      have hcont : Continuous fun θ : ℝ ↦ Complex.exp (-Complex.I * (m k : ℂ) * (θ : ℂ)) := by
        fun_prop
      change ∫ z, star (z : ℂ) ^ m k ∂(P.diag f) =
        ∫ θ, Complex.exp (-Complex.I * (m k : ℂ) * (θ : ℂ)) ∂(Pa.diag f)
      dsimp only [Pa]
      rw [ProjValMeasure.map_diag,
        integral_map measurable_circleArg.aemeasurable hcont.aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [show (-Complex.I * (m k : ℂ) * (circleArg z : ℂ)) =
          ((-(m k : ℤ) : ℤ) : ℂ) * (Complex.I * (circleArg z : ℂ)) by push_cast; ring,
        Complex.exp_int_mul, exp_I_mul_circleArg, zpow_neg, zpow_natCast, ← inv_pow]
      have hstar : ((z : ℂ)⁻¹) = star (z : ℂ) := by
        have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm, one_pow, inv_one, Complex.ofReal_one,
          mul_one, Complex.star_def]
      rw [hstar]
    rw [hmap, hν_eq_dens]
    have hbd : ∀ θ : ℝ, ‖Complex.exp (-Complex.I * (m k : ℂ) * (θ : ℂ))‖ = 1 := fun θ ↦ by
      rw [show (-Complex.I * (m k : ℂ) * (θ : ℂ)) =
          ((-((m k : ℝ) * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hint_rn : Integrable (fun θ : ℝ ↦ Complex.exp (-Complex.I * (m k : ℂ) * (θ : ℂ)))
        ((volume : Measure ℝ).withDensity (ν.rnDeriv (volume : Measure ℝ))) := by
      rw [← hν_eq_dens]
      exact Integrable.of_bound ((by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp (-Complex.I * (m k : ℂ) * (θ : ℂ))).aestronglyMeasurable) 1
        (Eventually.of_forall fun θ ↦ (hbd θ).le)
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top ν (volume : Measure ℝ))
      (fun θ : ℝ ↦ Complex.exp (-Complex.I * (m k : ℂ) * (θ : ℂ)))]
    have hae_supp : ∀ᵐ θ ∂(volume : Measure ℝ),
        (ν.rnDeriv (volume : Measure ℝ) θ).toReal = g_rn θ := by
      have hae_c : ∀ᵐ θ ∂(volume : Measure ℝ),
          θ ∈ (Set.Ioc (-Real.pi) Real.pi)ᶜ → ν.rnDeriv (volume : Measure ℝ) θ = 0 := by
        have hν_compl : ((volume : Measure ℝ).withDensity (ν.rnDeriv (volume : Measure ℝ)))
            (Set.Ioc (-Real.pi) Real.pi)ᶜ = 0 :=
          hν_eq_dens ▸ hν_Ioc
        rwa [withDensity_apply _ measurableSet_Ioc.compl,
          setLIntegral_eq_zero_iff measurableSet_Ioc.compl
            (Measure.measurable_rnDeriv _ _)] at hν_compl
      filter_upwards [hae_c] with θ hθ
      by_cases ht : θ ∈ Set.Ioc (-Real.pi) Real.pi
      · simp [g_rn, ht]
      · simp [g_rn, ht, hθ ht]
    refine integral_congr_ae (hae_supp.mono fun θ hθ ↦ ?_)
    dsimp only
    rw [hθ, Complex.real_smul, Circle.smul_def, Real.fourierChar_apply,
      smul_eq_mul, mul_comm (g_rn θ : ℂ)]
    refine congrArg (· * (g_rn θ : ℂ)) (congrArg Complex.exp ?_)
    push_cast
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2pi]
  simp_rw [hdiag_int]
  have hrl := Real.tendsto_integral_exp_smul_cocompact (fun θ : ℝ ↦ (g_rn θ : ℂ))
  have hw_tend : Tendsto (fun k : ℕ ↦ ((m k : ℝ) / (2 * Real.pi))) atTop (cocompact ℝ) := by
    have hat : Tendsto (fun k : ℕ ↦ ((m k : ℝ) / (2 * Real.pi))) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hm).atTop_div_const (mul_pos zero_lt_two Real.pi_pos)
    exact hat.mono_right atTop_le_cocompact
  exact hrl.comp hw_tend

private lemma height_ge_succ (p : RankOneParams) (j : ℕ) : j + 1 ≤ p.height j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [p.height_succ]
    have hmul : 2 * p.height j ≤ p.r j * p.height j := Nat.mul_le_mul_right _ (p.hr j)
    omega

/-- Under `p.HasBinaryHalfStages`, the Koopman operator of the Poisson suspension over `p.equiv`
has purely singular spectrum on `Lp ℂ 2 phaseVol.poissonLaw`. -/
theorem poissonAut_singularSubspace_eq_top (p : RankOneParams)
    (hp : p.HasBinaryHalfStages) :
    (koopmanAnglePVM (measurePreserving_poissonAut p.equiv p.measurePreserving)
        (measurePreserving_poissonAut p.equiv.symm p.measurePreserving_symm)
        (Eventually.of_forall
          (poissonAut p.equiv p.measurePreserving).apply_symm_apply)).singularSubspace =
      ⊤ := by
  let T_susp := poissonAut p.equiv p.measurePreserving
  let hT_susp := measurePreserving_poissonAut p.equiv p.measurePreserving
  let U_susp := koopmanL2CLM T_susp hT_susp
  have hU_susp :
      U_susp ∈ unitary (Lp ℂ 2 phaseVol.poissonLaw →L[ℂ] Lp ℂ 2 phaseVol.poissonLaw) :=
    koopmanL2CLM_mem_unitary hT_susp
      (measurePreserving_poissonAut p.equiv.symm p.measurePreserving_symm)
      (Eventually.of_forall T_susp.apply_symm_apply)
  let Pa := (unitarySpectralPVM U_susp hU_susp).map circleArg measurable_circleArg
  have hPa_eq :
      koopmanAnglePVM hT_susp
          (measurePreserving_poissonAut p.equiv.symm p.measurePreserving_symm)
          (Eventually.of_forall T_susp.apply_symm_apply) = Pa :=
    rfl
  rw [hPa_eq, ← Pa.orthogonal_absolutelyContinuousSubspace, Submodule.orthogonal_eq_top_iff,
    Submodule.eq_bot_iff]
  intro f hf
  rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff] at hf
  let j := hp.choose
  have hj_strict : StrictMono j := hp.choose_spec.1
  have hm_tend : Tendsto (fun k ↦ p.height (j k)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_trans (Nat.le_add_right _ 1) (height_ge_succ p (j k)))
      hj_strict.tendsto_atTop
  have hzero : Tendsto (fun k ↦ ⟪(U_susp ^ p.height (j k)) f, f⟫_ℂ) atTop (𝓝 0) :=
    tendsto_inner_zero_of_absolutelyContinuous U_susp hU_susp (fun k ↦ p.height (j k)) hm_tend hf
  let Φ := (poissonFockEquiv phaseVol).symm f
  have hΦ_eq : f = poissonFockEquiv phaseVol Φ :=
    ((poissonFockEquiv phaseVol).apply_symm_apply f).symm
  have hinner_eq : ∀ k : ℕ,
      ⟪(U_susp ^ p.height (j k)) f, f⟫_ℂ =
        ⟪fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving ^ p.height (j k)) Φ,
          Φ⟫_ℂ := fun k ↦ by
    conv_lhs => rw [hΦ_eq]
    rw [poissonFockEquiv_intertwines_pow p.equiv p.measurePreserving (p.height (j k)) Φ]
    exact (poissonFockEquiv phaseVol).inner_map_map _ _
  simp_rw [hinner_eq] at hzero
  have hlim : Tendsto
      (fun k ↦ ⟪fockUnitary (baseUnitaryEquiv p.equiv p.measurePreserving ^ p.height (j k)) Φ,
        Φ⟫_ℂ)
      atTop (𝓝 (∑' n : ℕ, (1 / 2 : ℂ) ^ n * ⟪Φ n, Φ n⟫_ℂ)) :=
    tendsto_inner_fockUnitary_half p hp Φ Φ
  have htsum_eq : ∑' n : ℕ, (1 / 2 : ℂ) ^ n * ⟪Φ n, Φ n⟫_ℂ = 0 :=
    tendsto_nhds_unique hlim hzero
  have hsum_re : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ‖Φ n‖ ^ 2) := by
    have hmem : Summable (fun n : ℕ ↦ ‖Φ n‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (memℓp_gen_iff (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp Φ)
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (sq_nonneg _))
      (fun n ↦ ?_) hmem
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) (by norm_num))
  have hre_zero : ∑' n : ℕ, (1 / 2 : ℝ) ^ n * ‖Φ n‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re htsum_eq
    have hterm_re : ∀ n : ℕ,
        (((1 / 2 : ℂ) ^ n * ⟪Φ n, Φ n⟫_ℂ).re) = (1 / 2 : ℝ) ^ n * ‖Φ n‖ ^ 2 := fun n ↦ by
      have hc : ((1 / 2 : ℂ) ^ n) = (((1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow]
        congr 1
        norm_num
      have hnorm_in : ⟪Φ n, Φ n⟫_ℂ = ((‖Φ n‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
      rw [hc, hnorm_in, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsumm : Summable (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n * ⟪Φ n, Φ n⟫_ℂ) := by
      refine Summable.of_norm ?_
      refine hsum_re.congr fun n ↦ ?_
      have hnorm_in : ⟪Φ n, Φ n⟫_ℂ = ((‖Φ n‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      simp only [norm_mul, norm_pow, hhalf, hnorm_in, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
    rw [Complex.re_tsum hsumm] at hre
    simp only [hterm_re, Complex.zero_re] at hre
    exact hre
  have hall_zero : ∀ n : ℕ, Φ n = 0 := fun n ↦ by
    have hle : (1 / 2 : ℝ) ^ n * ‖Φ n‖ ^ 2 ≤ 0 :=
      (hsum_re.le_tsum n fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)).trans_eq hre_zero
    have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ n * ‖Φ n‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hprod0 : (1 / 2 : ℝ) ^ n * ‖Φ n‖ ^ 2 = 0 := le_antisymm hle hnonneg
    have hpow_ne : (1 / 2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hnsq : ‖Φ n‖ ^ 2 = 0 := (mul_eq_zero.mp hprod0).resolve_left hpow_ne
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)
  have hΦ_zero : Φ = 0 := lp.ext (funext hall_zero)
  rw [hΦ_eq, hΦ_zero, map_zero]

/-- On the zero-mean subspace `poissonZeroMeanSubspace`, the Koopman operator of the Poisson
suspension of any rank-one automorphism has purely continuous spectrum (no eigenvalues). -/
theorem poissonZeroMeanOp_continuousSubspace_eq_top (p : RankOneParams) :
    ((unitarySpectralPVM (poissonZeroMeanOp p.equiv p.measurePreserving)
        (poissonZeroMeanOp_mem_unitary p.equiv p.measurePreserving)).map
        circleArg measurable_circleArg).continuousSubspace = ⊤ := by
  let V := poissonZeroMeanOp p.equiv p.measurePreserving
  let hV := poissonZeroMeanOp_mem_unitary p.equiv p.measurePreserving
  let P := unitarySpectralPVM V hV
  let Pa := P.map circleArg measurable_circleArg
  rw [Pa.continuousSubspace_eq_purePointSubspace_orthogonal, Submodule.orthogonal_eq_top_iff,
    Pa.purePointSubspace_eq_topologicalClosure_iSup_range]
  have hsup_bot : (⨆ θ : ℝ, (Pa.proj {θ} (measurableSet_singleton θ)).range) = ⊥ := by
    rw [iSup_eq_bot]
    intro θ
    rw [eq_bot_iff]
    rintro f ⟨g, rfl⟩
    let w := Pa.proj {θ} (measurableSet_singleton θ) g
    change w ∈ (⊥ : Submodule ℂ poissonZeroMeanSubspace)
    have hdiag_compl : P.diag w (circleArg ⁻¹' {θ})ᶜ = 0 := by
      have hpa : Pa.diag w ({θ} : Set ℝ)ᶜ = 0 := by
        rw [← Pa.proj_apply_eq_self_iff_diag_compl_eq_zero (measurableSet_singleton θ) w]
        exact Pa.proj_apply_proj {θ} (measurableSet_singleton θ) g
      dsimp only [Pa] at hpa
      rwa [ProjValMeasure.map_diag,
        Measure.map_apply measurable_circleArg (measurableSet_singleton θ).compl] at hpa
    let z : Metric.sphere (0 : ℂ) 1 := ⟨Complex.exp (Complex.I * (θ : ℂ)), by
      rw [Metric.mem_sphere, dist_zero_right, mul_comm, Complex.norm_exp_ofReal_mul_I]⟩
    have hconst_fun : ∀ η : Metric.sphere (0 : ℂ) 1,
        η ∈ circleArg ⁻¹' ({θ} : Set ℝ) → (η : ℂ) = (z : ℂ) := fun η hη ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hη
      rw [← exp_I_mul_circleArg η, hη]
    have hVw_eq : V w = (z : ℂ) • w := by
      let f_diff : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
        ⟨fun η : Metric.sphere (0 : ℂ) 1 ↦ (η : ℂ) - (z : ℂ),
          continuous_subtype_val.sub continuous_const⟩
      have hV_rep : unitaryCircleRep V hV f_diff =
          V - (z : ℂ) • ContinuousLinearMap.id ℂ poissonZeroMeanSubspace := by
        have hfd : f_diff =
            (⟨Subtype.val, continuous_subtype_val⟩ : C(Metric.sphere (0 : ℂ) 1, ℂ)) -
              algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) (z : ℂ) := rfl
        rw [hfd, map_sub, unitaryCircleRep_id, AlgHomClass.commutes,
          Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.one_def]
      have hnorm_sq : ‖unitaryCircleRep V hV f_diff w‖ ^ 2 = 0 := by
        rw [← unitarySpectralPVM_integral_continuous V hV f_diff, P.norm_sq_integral_apply]
        simp only [BoundedBorelFunction.ofContinuousMap_apply]
        have hae_zero : (fun η : Metric.sphere (0 : ℂ) 1 ↦ ‖f_diff η‖ ^ 2) =ᵐ[P.diag w] 0 := by
          have hae_in : ∀ᵐ η ∂(P.diag w), η ∈ circleArg ⁻¹' ({θ} : Set ℝ) :=
            mem_ae_iff.mpr hdiag_compl
          refine hae_in.mono fun η hη ↦ ?_
          have hval := hconst_fun η hη
          change ‖(η : ℂ) - (z : ℂ)‖ ^ 2 = 0
          simp [hval]
        rw [integral_congr_ae hae_zero]
        exact integral_zero _ _
      have hw_sub : (V - (z : ℂ) • ContinuousLinearMap.id ℂ poissonZeroMeanSubspace) w = 0 := by
        rw [← hV_rep]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
      simpa [sub_eq_zero] using hw_sub
    rw [Submodule.mem_bot]
    by_contra hw0
    have hw1_ne : w.1 ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    have hwm_susp :
        IsFamilyWeaklyMixing (fun _ : Unit ↦ (poissonAut p.equiv p.measurePreserving :
          Measure PhaseSpace → Measure PhaseSpace)) phaseVol.poissonLaw := by
      refine (isNullFamily_iff_poissonSuspension_weaklyMixing_of_inv
        (fun _ : Unit ↦ p.measurePreserving)
        (fun _ : Unit ↦ ⟨p.equiv.symm, p.measurePreserving_symm,
          Eventually.of_forall p.equiv.apply_symm_apply⟩)).mp p.isNullFamily
    have hwm_single :
        IsWeaklyMixing (poissonAut p.equiv p.measurePreserving) phaseVol.poissonLaw :=
      (measurePreserving_poissonAut p.equiv
        p.measurePreserving).isWeaklyMixing_iff_ergodic_prod_self.mpr
        (isFamilyErgodic_unit_iff.mp hwm_susp)
    have hkoop_eig :
        Lp.compMeasurePreservingₗᵢ ℂ (poissonAut p.equiv p.measurePreserving)
          (measurePreserving_poissonAut p.equiv p.measurePreserving) w.1 = (z : ℂ) • w.1 := by
      have hV_coe :
          (V w : Lp ℂ 2 phaseVol.poissonLaw) = ((z : ℂ) • w : poissonZeroMeanSubspace) :=
        congrArg Subtype.val hVw_eq
      simpa [V, coe_poissonZeroMeanOp_apply, koopmanL2CLM_apply, koopmanL2_def] using hV_coe
    have heig : IsKoopmanEigenfunction (poissonAut p.equiv p.measurePreserving)
        phaseVol.poissonLaw (z : ℂ) (w.1 : Measure PhaseSpace → ℂ) :=
      (measurePreserving_poissonAut p.equiv
        p.measurePreserving).isKoopmanEigenfunction_of_koopman_smul
        hw1_ne hkoop_eig
    obtain ⟨_, a, _, hae⟩ := hwm_single.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction heig
    have hw_const : w.1 = a • constOneLp phaseVol.poissonLaw := by
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_smul a (constOneLp phaseVol.poissonLaw),
        constOneLp_coeFn phaseVol.poissonLaw] with θ h1 h2 h3
      simp only [Function.const_apply] at h3
      rw [h1, h2, Pi.smul_apply, h3, Function.const_apply, smul_eq_mul, mul_one]
    have hw_orth : ⟪constOneLp phaseVol.poissonLaw, w.1⟫_ℂ = 0 :=
      (mem_poissonZeroMeanSubspace_iff w.1).mp w.2
    rw [hw_const, inner_smul_right] at hw_orth
    have hone_inner : ⟪constOneLp phaseVol.poissonLaw, constOneLp phaseVol.poissonLaw⟫_ℂ = 1 := by
      rw [L2.inner_def]
      have hae1 : (fun θ : Measure PhaseSpace ↦
          ⟪constOneLp phaseVol.poissonLaw θ, constOneLp phaseVol.poissonLaw θ⟫_ℂ) =ᵐ[
            phaseVol.poissonLaw] fun _ ↦ (1 : ℂ) := by
        filter_upwards [constOneLp_coeFn phaseVol.poissonLaw] with θ hθ
        simp [hθ]
      rw [integral_congr_ae hae1, integral_const, probReal_univ, one_smul]
    rw [hone_inner, mul_one] at hw_orth
    rw [hw_orth, zero_smul] at hw_const
    exact hw1_ne hw_const
  rw [hsup_bot]
  exact (isClosed_singleton (x := (0 : poissonZeroMeanSubspace))).submodule_topologicalClosure_eq

private lemma unitaryCircleRep_intertwine {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ →L[ℂ] H₁) (hU : U ∈ unitary (H₁ →L[ℂ] H₁))
    (V : H₂ →L[ℂ] H₂) (hV : V ∈ unitary (H₂ →L[ℂ] H₂))
    (ι : H₂ →L[ℂ] H₁)
    (hU_conj : ∀ x : H₂, U (ι x) = ι (V x))
    (hstar_conj : ∀ x : H₂, star U (ι x) = ι (star V x))
    (g : C(Metric.sphere (0 : ℂ) 1, ℂ)) (x : H₂) :
    unitaryCircleRep U hU g (ι x) = ι (unitaryCircleRep V hV g x) := by
  revert x
  induction g using ContinuousMap.induction_on_of_compact with
  | const r =>
    intro x
    have hconst : ContinuousMap.const (Metric.sphere (0 : ℂ) 1) r =
        algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) r := rfl
    rw [hconst, AlgHomClass.commutes, AlgHomClass.commutes]
    simp [Algebra.algebraMap_eq_smul_one]
  | id =>
    intro x
    have hid : ContinuousMap.restrict (Metric.sphere (0 : ℂ) 1) (ContinuousMap.id ℂ) =
        ⟨Subtype.val, continuous_subtype_val⟩ := rfl
    rw [hid, unitaryCircleRep_id, unitaryCircleRep_id]
    exact hU_conj x
  | star_id =>
    intro x
    have hstar : star (ContinuousMap.restrict (Metric.sphere (0 : ℂ) 1)
        (ContinuousMap.id ℂ)) =
        ⟨fun z ↦ star (z : ℂ), continuous_star.comp continuous_subtype_val⟩ := rfl
    rw [hstar, unitaryCircleRep_star, unitaryCircleRep_star]
    exact hstar_conj x
  | add g₁ g₂ ih₁ ih₂ =>
    intro x
    simp only [map_add, add_apply, ih₁, ih₂]
  | mul g₁ g₂ ih₁ ih₂ =>
    intro x
    rw [map_mul, map_mul]
    change unitaryCircleRep U hU g₁ (unitaryCircleRep U hU g₂ (ι x)) =
      ι (unitaryCircleRep V hV g₁ (unitaryCircleRep V hV g₂ x))
    rw [ih₂ x]
    exact ih₁ (unitaryCircleRep V hV g₂ x)
  | frequently g' hfreq =>
    intro x
    have h1c : Continuous fun k : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦
        (unitarySpectralPVM U hU).integral
          (BoundedBorelFunction.ofContinuousMap k) (ι x) :=
      ((ContinuousLinearMap.apply ℂ _ (ι x)).continuous.comp
        (unitarySpectralPVM U hU).continuous_integral).comp
        BoundedBorelFunction.isometry_ofContinuousMap.continuous
    have h2c : Continuous fun k : C(Metric.sphere (0 : ℂ) 1, ℂ) ↦
        ι ((unitarySpectralPVM V hV).integral
          (BoundedBorelFunction.ofContinuousMap k) x) :=
      ι.continuous.comp
        (((ContinuousLinearMap.apply ℂ _ x).continuous.comp
          (unitarySpectralPVM V hV).continuous_integral).comp
          BoundedBorelFunction.isometry_ofContinuousMap.continuous)
    have hS : IsClosed {k : C(Metric.sphere (0 : ℂ) 1, ℂ) |
        unitaryCircleRep U hU k (ι x) = ι (unitaryCircleRep V hV k x)} := by
      have heq : {k : C(Metric.sphere (0 : ℂ) 1, ℂ) |
          unitaryCircleRep U hU k (ι x) = ι (unitaryCircleRep V hV k x)} =
          {k | (unitarySpectralPVM U hU).integral
            (BoundedBorelFunction.ofContinuousMap k) (ι x) =
            ι ((unitarySpectralPVM V hV).integral
              (BoundedBorelFunction.ofContinuousMap k) x)} := by
        ext k
        simp only [Set.mem_ofPred_eq, unitarySpectralPVM_integral_continuous]
      rw [heq]
      exact isClosed_eq h1c h2c
    change g' ∈ {k : C(Metric.sphere (0 : ℂ) 1, ℂ) |
      unitaryCircleRep U hU k (ι x) = ι (unitaryCircleRep V hV k x)}
    rw [← hS.closure_eq]
    exact mem_closure_iff_frequently.mpr (hfreq.mono fun _ hk ↦ hk x)

/-- On `poissonZeroMeanSubspace`, `poissonZeroMeanOp p.equiv p.measurePreserving` has purely
singular continuous spectrum whenever `p.HasBinaryHalfStages`. -/
theorem poissonZeroMeanOp_singularContinuousSubspace_eq_top (p : RankOneParams)
    (hp : p.HasBinaryHalfStages) :
    ((unitarySpectralPVM (poissonZeroMeanOp p.equiv p.measurePreserving)
        (poissonZeroMeanOp_mem_unitary p.equiv p.measurePreserving)).map
        circleArg measurable_circleArg).singularContinuousSubspace = ⊤ := by
  let V := poissonZeroMeanOp p.equiv p.measurePreserving
  let hV := poissonZeroMeanOp_mem_unitary p.equiv p.measurePreserving
  let P_V := (unitarySpectralPVM V hV).map circleArg measurable_circleArg
  have hsing : P_V.singularSubspace = ⊤ := by
    rw [← P_V.orthogonal_absolutelyContinuousSubspace, Submodule.orthogonal_eq_top_iff,
      Submodule.eq_bot_iff]
    intro f hf
    rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff] at hf
    let U_susp := koopmanL2CLM (poissonAut p.equiv p.measurePreserving)
      (measurePreserving_poissonAut p.equiv p.measurePreserving)
    have hU_susp :
        U_susp ∈ unitary (Lp ℂ 2 phaseVol.poissonLaw →L[ℂ] Lp ℂ 2 phaseVol.poissonLaw) :=
      koopmanL2CLM_mem_unitary (measurePreserving_poissonAut p.equiv p.measurePreserving)
        (measurePreserving_poissonAut p.equiv.symm p.measurePreserving_symm)
        (Eventually.of_forall (poissonAut p.equiv p.measurePreserving).apply_symm_apply)
    let P_U := (unitarySpectralPVM U_susp hU_susp).map circleArg measurable_circleArg
    let ι : poissonZeroMeanSubspace →L[ℂ] Lp ℂ 2 phaseVol.poissonLaw :=
      poissonZeroMeanSubspace.subtypeL
    have hdiag_f : P_U.diag f.1 = P_V.diag f := by
      rw [ProjValMeasure.map_diag, ProjValMeasure.map_diag]
      congr 1
      rw [unitarySpectralPVM_diag, unitarySpectralPVM_diag]
      refine ((unitaryCircleRep V hV).eq_representationDiagMeasure_iff f _).2 fun g ↦ ?_
      have hint := (unitarySpectralPVM U_susp hU_susp).integral_diag_eq_inner_integral
        (BoundedBorelFunction.ofContinuousMap g) f.1
      simp only [BoundedBorelFunction.ofContinuousMap_apply] at hint
      rw [← unitarySpectralPVM_diag]
      refine hint.trans ?_
      have hconj := unitaryCircleRep_intertwine U_susp hU_susp V hV ι
        (fun _ ↦ rfl)
        (fun x ↦ by
          change star U_susp x.1 = (star V x).1
          rw [star_poissonZeroMeanOp p.equiv p.measurePreserving,
            star_koopman_poissonAut p.equiv p.measurePreserving]
          rfl)
        g f
      rw [unitarySpectralPVM_integral_continuous]
      change ⟪ι f, unitaryCircleRep U_susp hU_susp g (ι f)⟫_ℂ = ⟪f, unitaryCircleRep V hV g f⟫_ℂ
      rw [hconj]
      rfl
    have hf_ac : f.1 ∈ P_U.absolutelyContinuousSubspace := by
      rw [TauCeti.ProjValMeasure.mem_absolutelyContinuousSubspace_iff, hdiag_f]
      exact hf
    have hsing_full : P_U.singularSubspace = ⊤ :=
      poissonAut_singularSubspace_eq_top p hp
    have hf_orth : f.1 ∈ P_U.singularSubspaceᗮ := by
      rwa [P_U.orthogonal_singularSubspace]
    rw [hsing_full, Submodule.mem_orthogonal] at hf_orth
    have hinner0 : ⟪f.1, f.1⟫_ℂ = 0 := hf_orth f.1 Submodule.mem_top
    exact Subtype.ext (inner_self_eq_zero.mp hinner0)
  rw [TauCeti.ProjValMeasure.singularContinuousSubspace_def,
    poissonZeroMeanOp_continuousSubspace_eq_top p, hsing, top_inf_eq]

end FockWeakConvergenceAndSingularSpectrum

end Papers.arxiv_2410_11787

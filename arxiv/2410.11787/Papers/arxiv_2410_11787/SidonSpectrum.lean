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

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Dynamics.Ergodic.FockMixing
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.PoissonChaos
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure
public import Papers.arxiv_2410_11787.CubicSidonFourth
public import Papers.arxiv_2410_11787.CubicSidonOverlap
public import Papers.arxiv_2410_11787.CubicSidonRankOne
public import Papers.arxiv_2410_11787.CubicSidonSingular
public import Papers.arxiv_2410_11787.GordinHomoclinic
public import Papers.arxiv_2410_11787.LinearNonRecurrence
public import Papers.arxiv_2410_11787.PoissonMixing
public import Papers.arxiv_2410_11787.PoissonSpectrum
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.RankOneEntropy
public import Papers.arxiv_2410_11787.SummableSpectrum
public import Papers.arxiv_2410_11787.UnitarySpectrum

import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.DiagonalMeasure

/-!
# Cubic Sidon 4-Fold Linear Non-Recurrence with Singular and Lebesgue Spectrum

Combines the cubic $B_3$ Sidon system `cubicSidonParams`, fourth-power summability, base singular
continuous spectrum, and `oneParticlePoisson` into a linear non-recurrent zero-entropy mixing
4-fold Poisson pair with singular and Lebesgue-equivalent vectors on `zeroMeanSubspace μ₄`.

## Main declarations
- `oneParticlePoisson`, `koopman_poissonAut_oneParticlePoisson`, `oneParticlePoisson_diag_eq`,
  `oneParticlePoisson_mem_singularContinuousSubspace`.
- `cubicFourFoldSuspT`, `cubicFourFoldSuspR`, `cubicFourFoldSuspS`, `cubicFourFoldR`,
  `cubicFourFoldT`, `cubicFourFoldS`, `cubicFourFold_spec`.
- `exists_linearNonRecurrent_zeroEntropy_singular_lebesgue_pair` (Section 4 of `arXiv:2410.11787`,
  `main.tex` lines 43, 181–210).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set PaperLib.SymmetricFock TauCeti
open _root_.SymmetricFock
open scoped ComplexConjugate ENNReal InnerProductSpace TensorProduct Topology

namespace Papers.arxiv_2410_11787

private abbrev S1 := Metric.sphere (0 : ℂ) 1

/-! ### 1. One-Particle Chaos Map and Spectral Measure Transfer -/
section OneParticleChaos

/-- Isometric embedding of `Lp ℂ 2 phaseVol` into `zeroMeanSubspace phaseVol.poissonLaw` via the
1-particle symmetric Fock sector and `poissonFockEquiv`. -/
def oneParticlePoisson : Lp ℂ 2 phaseVol →ₗᵢ[ℂ] zeroMeanSubspace phaseVol.poissonLaw where
  toFun f := ⟨poissonFockEquiv phaseVol (sectorIncl 1 (symPow 1 f)), by
    rw [mem_zeroMeanSubspace_iff, ← poissonFockEquiv_vacuum phaseVol,
      (poissonFockEquiv phaseVol).inner_map_map, inner_sectorIncl_right, vacuum_succ 0,
      inner_zero_left]⟩
  map_add' f g := Subtype.ext <| by
    have hsym : symPow 1 (f + g) = symPow 1 f + symPow 1 g := Subtype.ext <| by
      simp only [Submodule.coe_add, coe_symPow, TensorPow.purePow_succ, TensorPow.purePow_zero,
        TensorProduct.add_tmul, map_add]
    change poissonFockEquiv phaseVol (sectorIncl 1 (symPow 1 (f + g))) = poissonFockEquiv phaseVol
      (sectorIncl 1 (symPow 1 f)) + poissonFockEquiv phaseVol (sectorIncl 1 (symPow 1 g))
    rw [hsym, map_add, map_add]
  map_smul' c f := Subtype.ext <| by
    change poissonFockEquiv phaseVol (sectorIncl 1 (symPow 1 (c • f))) =
      c • poissonFockEquiv phaseVol (sectorIncl 1 (symPow 1 f))
    rw [show symPow 1 (c • f) = c • symPow 1 f by simp [pow_one], map_smul, map_smul]
  norm_map' f := by
    change ‖poissonFockEquiv phaseVol (sectorIncl 1 (symPow 1 f))‖ = ‖f‖; rw [
      LinearIsometryEquiv.norm_map, norm_sectorIncl, norm_symPow, pow_one]

/-- Unfolding lemma for `oneParticlePoisson`. -/
lemma oneParticlePoisson_def :
    (oneParticlePoisson : Lp ℂ 2 phaseVol → zeroMeanSubspace phaseVol.poissonLaw) = fun f ↦
      ⟨poissonFockEquiv phaseVol (sectorIncl 1 (symPow 1 f)), by
        rw [mem_zeroMeanSubspace_iff, ← poissonFockEquiv_vacuum phaseVol,
          (poissonFockEquiv phaseVol).inner_map_map, inner_sectorIncl_right, vacuum_succ 0,
          inner_zero_left]⟩ := by rfl

/-- Evaluation of `oneParticlePoisson` inside `Lp ℂ 2 phaseVol.poissonLaw`. -/
@[simp] theorem oneParticlePoisson_coe_apply (f : Lp ℂ 2 phaseVol) :
    (oneParticlePoisson f : Lp ℂ 2 phaseVol.poissonLaw) =
      poissonFockEquiv phaseVol (sectorIncl 1 (symPow 1 f)) := by rfl

private lemma fockUnitary_sectorIncl (u : Lp ℂ 2 phaseVol ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol)
    (n : ℕ) (ψ : SymSector (Lp ℂ 2 phaseVol) n) :
    secondQuantUnitary u (sectorIncl n ψ) = sectorIncl n (symEquiv n u ψ) := by
  refine lp.ext (funext fun m ↦ ?_); rw [secondQuantUnitary_apply]; by_cases hm : m = n
  · subst hm; rw [sectorIncl_apply_same, sectorIncl_apply_same]
  · rw [sectorIncl_apply_of_ne hm, sectorIncl_apply_of_ne hm, map_zero]

/-- `oneParticlePoisson` intertwines base and Poisson-suspension Koopman operators. -/
theorem koopman_poissonAut_oneParticlePoisson (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (f : Lp ℂ 2 phaseVol) :
    koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT) (oneParticlePoisson f).1 =
      (oneParticlePoisson (koopmanL2CLM T hT f)).1 := by
  rw [oneParticlePoisson_coe_apply, oneParticlePoisson_coe_apply,
    poissonFockEquiv_intertwines_aut, fockUnitary_sectorIncl, symEquiv_symPow,
    coe_baseUnitaryEquiv]

private lemma continuous_unitaryCircleRep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    Continuous fun k : C(S1, ℂ) ↦ unitaryCircleRep U hU k := by
  simp_rw [← unitarySpectralPVM_integral_continuous]
  exact (unitarySpectralPVM U hU).continuous_integral.comp
    BoundedBorelFunction.isometry_ofContinuousMap.continuous

private lemma map_circleArg_diag_eq_of_isometry {H H' : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (V : H' →L[ℂ] H') (hV : V ∈ unitary (H' →L[ℂ] H')) (ι : H' →ₗᵢ[ℂ] H)
    (hU_conj : ∀ x : H', U (ι x) = ι (V x))
    (hstar_conj : ∀ x : H', star U (ι x) = ι (star V x)) (x : H') :
    ((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag (ι x) =
      ((unitarySpectralPVM V hV).map circleArg measurable_circleArg).diag x := by
  have hint (g : C(S1, ℂ)) (y : H') :
      unitaryCircleRep U hU g (ι y) = ι (unitaryCircleRep V hV g y) := by
    have hid : ContinuousMap.restrict S1 (.id ℂ) = ⟨Subtype.val, continuous_subtype_val⟩ := rfl
    induction g using ContinuousMap.induction_on_of_compact generalizing y with
    | const r => simp [show ContinuousMap.const S1 r = algebraMap ℂ _ r from rfl,
        Algebra.algebraMap_eq_smul_one]
    | id => rw [hid, unitaryCircleRep_id, unitaryCircleRep_id, hU_conj]
    | star_id => rw [map_star, map_star, hid, unitaryCircleRep_id, unitaryCircleRep_id, hstar_conj]
    | add _ _ ih₁ ih₂ => simp only [map_add, add_apply, ih₁, ih₂]
    | mul _ _ ih₁ ih₂ => simp only [map_mul, mul_apply_eq_comp, ih₂, ih₁]
    | frequently _ hfreq =>
      exact (isClosed_eq ((ContinuousLinearMap.apply ℂ _ (ι y)).continuous.comp
        (continuous_unitaryCircleRep U hU)) (ι.continuous.comp ((ContinuousLinearMap.apply ℂ _
        y).continuous.comp (continuous_unitaryCircleRep V hV)))).closure_subset
        (mem_closure_iff_frequently.mpr (hfreq.mono fun _ hk ↦ hk y))
  simp only [ProjValMeasure.map_diag, unitarySpectralPVM_diag]; congr 1
  refine ((unitaryCircleRep V hV).eq_representationDiagMeasure_iff x _).2 fun g ↦ ?_
  simpa [BoundedBorelFunction.ofContinuousMap_apply, unitarySpectralPVM_integral_continuous,
    unitarySpectralPVM_diag, hint g x, ι.inner_map_map] using
    (unitarySpectralPVM U hU).integral_diag_eq_inner_integral (.ofContinuousMap g) (ι x)

/-- The spectral angle diagonal measure of `(oneParticlePoisson f).1` under `poissonAut T hT`
equals that of `f` under `T`. -/
theorem oneParticlePoisson_diag_eq (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) (f : Lp ℂ 2 phaseVol) :
    ((unitarySpectralPVM (koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT))
      (koopmanL2CLM_mem_unitary (measurePreserving_poissonAut T hT)
        (measurePreserving_poissonAut T.symm (hT.symm T))
        (Eventually.of_forall (poissonAut T hT).apply_symm_apply))).map
        circleArg measurable_circleArg).diag (oneParticlePoisson f).1 =
      ((unitarySpectralPVM (koopmanL2CLM T hT)
        (koopmanL2CLM_mem_unitary hT (hT.symm T) (Eventually.of_forall T.apply_symm_apply))).map
        circleArg measurable_circleArg).diag f :=
  map_circleArg_diag_eq_of_isometry _ _ _ _
    ((zeroMeanSubspace phaseVol.poissonLaw).subtypeₗᵢ.comp oneParticlePoisson)
    (koopman_poissonAut_oneParticlePoisson T hT) (fun x ↦ by
      rw [star_koopman_poissonAut T hT, adjoint_koopmanL2CLM hT (hT.symm T)
        (Eventually.of_forall T.apply_symm_apply)]
      exact koopman_poissonAut_oneParticlePoisson T.symm (hT.symm T) x) f

/-- `oneParticlePoisson` preserves membership in the singular continuous spectral subspace. -/
theorem oneParticlePoisson_mem_singularContinuousSubspace (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) {f : Lp ℂ 2 phaseVol}
    (hf : f ∈ ((unitarySpectralPVM (koopmanL2CLM T hT)
      (koopmanL2CLM_mem_unitary hT (hT.symm T) (Eventually.of_forall T.apply_symm_apply))).map
      circleArg measurable_circleArg).singularContinuousSubspace) :
    (oneParticlePoisson f).1 ∈ ((unitarySpectralPVM
      (koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT))
      (koopmanL2CLM_mem_unitary (measurePreserving_poissonAut T hT)
        (measurePreserving_poissonAut T.symm (hT.symm T))
        (Eventually.of_forall (poissonAut T hT).apply_symm_apply))).map
      circleArg measurable_circleArg).singularContinuousSubspace :=
  mem_singularContinuousSubspace_of_diag_eq _ _ (oneParticlePoisson_diag_eq T hT f) hf

end OneParticleChaos

/-! ### 2. 4-Fold Cubic Sidon Poisson System and Non-Recurrence -/
section CubicFourFold

private lemma cubic_hi₂ : 2 < cubicSidonParams.height 3 := by
  have := cubicSidonParams.height_pos 2
  have h8 : 8 * cubicSidonParams.height 2 ≤ cubicSidonParams.height 3 :=
    cubicSidonParams_eight_mul_height_le 2
  omega

private lemma cubic_hi₁ : 0 < cubicSidonParams.height 3 := lt_trans (by decide) cubic_hi₂

/-- Poisson suspension of the cubic $B_3$ Sidon rank-one automorphism `cubicSidonParams.equiv`. -/
def cubicFourFoldSuspT : Measure PhaseSpace ≃ᵐ Measure PhaseSpace :=
  poissonAut cubicSidonParams.equiv cubicSidonParams.measurePreserving

/-- Poisson suspension of the involutive floor swap on floors `0` and `2` of stage `3`. -/
def cubicFourFoldSuspR : Measure PhaseSpace ≃ᵐ Measure PhaseSpace :=
  poissonAut (floorSwapEquiv cubicSidonParams 3 0 2 cubic_hi₁ cubic_hi₂)
    (measurePreserving_floorSwapEquiv cubicSidonParams 3 0 2 cubic_hi₁ cubic_hi₂)

/-- Conjugate Poisson suspension `S = R ∘ T ∘ R⁻¹` for the cubic Sidon system. -/
def cubicFourFoldSuspS : Measure PhaseSpace ≃ᵐ Measure PhaseSpace :=
  cubicFourFoldSuspR.trans (cubicFourFoldSuspT.trans cubicFourFoldSuspR.symm)

/-- 4-fold product of the involutive floor-swap suspension `cubicFourFoldSuspR`. -/
def cubicFourFoldR :
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) ≃ᵐ
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :=
  measurableEquivProd (measurableEquivProd cubicFourFoldSuspR cubicFourFoldSuspR)
    (measurableEquivProd cubicFourFoldSuspR cubicFourFoldSuspR)

/-- `m`-th power of the 4-fold product Poisson suspension `(T^×4)^m`. -/
def cubicFourFoldT (m : ℕ) :
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) ≃ᵐ
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :=
  measurableEquivIterate (measurableEquivProd (measurableEquivProd cubicFourFoldSuspT
    cubicFourFoldSuspT) (measurableEquivProd cubicFourFoldSuspT cubicFourFoldSuspT)) m

/-- `m`-th power of the 4-fold conjugate product Poisson suspension `(S^×4)^m`. -/
def cubicFourFoldS (m : ℕ) :
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) ≃ᵐ
    ((Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :=
  measurableEquivIterate (measurableEquivProd (measurableEquivProd cubicFourFoldSuspS
    cubicFourFoldSuspS) (measurableEquivProd cubicFourFoldSuspS cubicFourFoldSuspS)) m

/-- Involution property `cubicFourFoldSuspR (cubicFourFoldSuspR θ) = θ`. -/
lemma cubicFourFoldSuspR_inv (θ : Measure PhaseSpace) :
    cubicFourFoldSuspR (cubicFourFoldSuspR θ) = θ := by
  have hc : ((floorSwapEquiv cubicSidonParams 3 0 2 cubic_hi₁ cubic_hi₂ :
      PhaseSpace → PhaseSpace) ∘ floorSwapEquiv _ 3 0 2 cubic_hi₁ cubic_hi₂) = id :=
    funext (floorSwapEquiv_involutive cubicSidonParams 3 0 2 cubic_hi₁ cubic_hi₂)
  simp only [cubicFourFoldSuspR, poissonAut_apply, Measure.map_map (MeasurableEquiv.measurable _)
    (MeasurableEquiv.measurable _), hc, Measure.map_id]

/-- Self-inverse equivalence identity `cubicFourFoldSuspR.symm = cubicFourFoldSuspR`. -/
lemma cubicFourFoldSuspR_symm_eq : cubicFourFoldSuspR.symm = cubicFourFoldSuspR :=
  MeasurableEquiv.ext <| funext fun θ ↦ (congrArg cubicFourFoldSuspR.symm
    (cubicFourFoldSuspR_inv θ)).symm.trans (cubicFourFoldSuspR.symm_apply_apply _)

/-- Explicit conjugacy evaluation `cubicFourFoldSuspS θ = R (T (R θ))`. -/
lemma cubicFourFoldSuspS_apply (θ : Measure PhaseSpace) :
    cubicFourFoldSuspS θ = cubicFourFoldSuspR (cubicFourFoldSuspT (cubicFourFoldSuspR θ)) := by
  change cubicFourFoldSuspR.symm (cubicFourFoldSuspT (cubicFourFoldSuspR θ)) = _
  rw [cubicFourFoldSuspR_symm_eq]

private lemma cubicFourFoldSuspS_iterate (n : ℕ) (θ : Measure PhaseSpace) :
    (cubicFourFoldSuspS : Measure PhaseSpace → Measure PhaseSpace)^[n] θ =
      cubicFourFoldSuspR ((cubicFourFoldSuspT : Measure PhaseSpace → Measure PhaseSpace)^[n]
        (cubicFourFoldSuspR θ)) := by
  induction n with | zero => simp [cubicFourFoldSuspR_inv] | succ _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      cubicFourFoldSuspS_apply, cubicFourFoldSuspR_inv]

private lemma cubicFourFoldR_apply (θ₁ θ₂ θ₃ θ₄ : Measure PhaseSpace) :
    cubicFourFoldR ((θ₁, θ₂), (θ₃, θ₄)) = ((cubicFourFoldSuspR θ₁, cubicFourFoldSuspR θ₂),
      (cubicFourFoldSuspR θ₃, cubicFourFoldSuspR θ₄)) := by simp [cubicFourFoldR]

/-- Involution property `cubicFourFoldR (cubicFourFoldR x) = x`. -/
lemma cubicFourFoldR_inv
    (x : (Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :
    cubicFourFoldR (cubicFourFoldR x) = x := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [cubicFourFoldR_apply, cubicFourFoldSuspR_inv]

/-- `cubicFourFoldR` preserves the 4-fold product Poisson law `μ₄`. -/
lemma cubicFourFoldR_mp : let μ₀ := phaseVol.poissonLaw; let μ₄ := (μ₀.prod μ₀).prod (μ₀.prod μ₀)
    MeasurePreserving cubicFourFoldR μ₄ μ₄ := by
  intro μ₀ _; have hR := measurePreserving_poissonAut _ (measurePreserving_floorSwapEquiv
    cubicSidonParams 3 0 2 cubic_hi₁ cubic_hi₂)
  exact measurePreserving_measurableEquivProd (measurePreserving_measurableEquivProd hR hR)
    (measurePreserving_measurableEquivProd hR hR)

/-- Componentwise iterate formula for `cubicFourFoldT`. -/
lemma cubicFourFoldT_apply (m : ℕ) (θ₁ θ₂ θ₃ θ₄ : Measure PhaseSpace) :
    cubicFourFoldT m ((θ₁, θ₂), (θ₃, θ₄)) = ((cubicFourFoldSuspT^[m] θ₁,
      cubicFourFoldSuspT^[m] θ₂), (cubicFourFoldSuspT^[m] θ₃, cubicFourFoldSuspT^[m] θ₄)) := by
  dsimp only [cubicFourFoldT]; rw [measurableEquivIterate_apply]
  simp only [measurableEquivProd_coe, prod_map_iterate]; rfl

/-- Conjugacy `cubicFourFoldS m x = cubicFourFoldR (cubicFourFoldT m (cubicFourFoldR x))`. -/
lemma cubicFourFoldS_conj (m : ℕ)
    (x : (Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)) :
    cubicFourFoldS m x = cubicFourFoldR (cubicFourFoldT m (cubicFourFoldR x)) := by
  rcases x with ⟨⟨_, _⟩, ⟨_, _⟩⟩; dsimp only [cubicFourFoldS]
  rw [measurableEquivIterate_apply]; simp only [measurableEquivProd_coe, prod_map_iterate,
    cubicFourFoldR_apply, cubicFourFoldT_apply, Prod.map_apply, cubicFourFoldSuspS_iterate]

private lemma measurableSet_iterate_image {Ω : Type*} [MeasurableSpace Ω] (e : Ω ≃ᵐ Ω)
    (n : ℕ) {A : Set Ω} (hA : MeasurableSet A) : MeasurableSet ((e : Ω → Ω)^[n] '' A) :=
  (iterate_image_eq_preimage e.symm_apply_apply e.apply_symm_apply n A) ▸
    (e.symm.measurable.iterate n) hA

/-- Explicit witness `m ≥ 1` and `D' ⊆ Ω₄` for the 4-fold linear non-recurrence pair
`(cubicFourFoldS m, cubicFourFoldT m)`. -/
theorem cubicFourFold_spec :
    let Ω := Measure PhaseSpace
    let μ₀ := phaseVol.poissonLaw
    let Ω₄ := (Ω × Ω) × (Ω × Ω)
    let μ₄ := (μ₀.prod μ₀).prod (μ₀.prod μ₀)
    ∃ (m : ℕ) (D' : Set Ω₄),
      1 ≤ m ∧
      MeasurePreserving (cubicFourFoldS m) μ₄ μ₄ ∧
      MeasurePreserving (cubicFourFoldT m) μ₄ μ₄ ∧
      IsStronglyMixing (cubicFourFoldS m) μ₄ ∧
      IsStronglyMixing (cubicFourFoldT m) μ₄ ∧
      kolmogorovSinaiEntropy (cubicFourFoldS m) μ₄ = 0 ∧
      kolmogorovSinaiEntropy (cubicFourFoldT m) μ₄ = 0 ∧
      MeasurableSet D' ∧
      0 < μ₄ D' ∧
      ∀ n ≥ 1, Disjoint ((cubicFourFoldS m : Ω₄ → Ω₄)^[n] '' D')
        ((cubicFourFoldT m : Ω₄ → Ω₄)^[n] '' D') := by
  intro Ω μ₀ Ω₄ μ₄
  let p := cubicSidonParams; let F := p.floorSetIoi 3 0 ∪ p.floorSetIoi 3 2
  let T_base := p.equiv; let hT_base := p.measurePreserving
  let T := cubicFourFoldSuspT; let R := cubicFourFoldSuspR; let S := cubicFourFoldSuspS
  have hT : MeasurePreserving T μ₀ μ₀ := measurePreserving_poissonAut T_base hT_base
  have hR : MeasurePreserving R μ₀ μ₀ :=
    measurePreserving_poissonAut _ (measurePreserving_floorSwapEquiv p 3 0 2 _ _)
  have hS : MeasurePreserving S μ₀ μ₀ := (hR.symm R).comp (hT.comp hR)
  have hT_mix := isStronglyMixing_poissonAut_of_mixing T_base hT_base cubicSidon_mixing
  have hS_mix : IsStronglyMixing S μ₀ := (show (S : Ω → Ω) = (R : Ω → Ω) ∘ T ∘ R.symm from
    funext fun θ ↦ by dsimp only [S, T, R]; rw [cubicFourFoldSuspS_apply,
      cubicFourFoldSuspR_symm_eq]; rfl) ▸ (hR.isStronglyMixing_conjugate_iff (T := T)).mpr hT_mix
  have hT_ent : kolmogorovSinaiEntropy T μ₀ = 0 := kolmogorovSinaiEntropy_poissonAut_eq_zero p
  have hS_ent : kolmogorovSinaiEntropy S μ₀ = 0 := by rw [hS.kolmogorovSinaiEntropy_congr_equiv
    hT hR fun θ ↦ by rw [cubicFourFoldSuspS_apply, cubicFourFoldSuspR_inv], hT_ent]
  let D : Set Ω := poissonSwapCylinder (p.floorSetIoi 3 0) (p.floorSetIoi 3 2)
  have hDm := measurableSet_poissonSwapCylinder (p.measurableSet_floorSetIoi 3 0)
    (p.measurableSet_floorSetIoi 3 2)
  have hfl (i) : 0 < phaseVol (p.floorSetIoi 3 i) :=
    p.volume_floorSetIoi 3 i ▸ ENNReal.ofReal_pos.mpr (p.floorLen_pos 3)
  have hD_pos : 0 < μ₀ D := poissonLaw_poissonSwapCylinder_pos (p.measurableSet_floorSetIoi 3 0)
    (p.measurableSet_floorSetIoi 3 2) (p.pairwiseDisjoint_floorSetIoi 3 (by simp [p, cubic_hi₁])
      (by simp [p, cubic_hi₂]) (by decide)) (hfl 0) (p.volume_floorSetIoi_ne_top 3 0).lt_top
    (hfl 2) (p.volume_floorSetIoi_ne_top 3 2).lt_top
  have hSD_TD_bound (n : ℕ) : μ₀ ((S : Ω → Ω)^[n] '' D ∩ (T : Ω → Ω)^[n] '' D) ≤
      2 * phaseVol ((T_base : PhaseSpace → PhaseSpace)^[n] '' F ∩ F) := by
    let g_susp : Ω → Ω := (T.symm : Ω → Ω)^[n] ∘ R ∘ (T : Ω → Ω)^[n]
    have hg_mp := ((hT.symm T).iterate n).comp (hR.comp (hT.iterate n))
    have hpre_eq : ((T : Ω → Ω)^[n]) ⁻¹' ((S : Ω → Ω)^[n] '' D ∩ (T : Ω → Ω)^[n] '' D) =
        g_susp ⁻¹' (R '' D) ∩ D := Set.ext fun θ ↦ by
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image,
        (T.bijective.iterate n).injective.eq_iff, exists_eq_right]
      refine and_congr_left' (exists_congr fun ω ↦ and_congr_right fun _ ↦ ?_)
      rw [cubicFourFoldSuspS_iterate]; simp only [g_susp, Function.comp_apply]
      exact ⟨fun h ↦ by rw [← h, cubicFourFoldSuspR_inv, iterate_left_inv T.symm_apply_apply],
        fun h ↦ by rw [h, iterate_left_inv T.apply_symm_apply, cubicFourFoldSuspR_inv]⟩
    have hRDm : MeasurableSet (R '' D) := by simpa using measurableSet_iterate_image R 1 hDm
    have hg_inv (θ : Ω) : g_susp (g_susp θ) = θ := by
      simp only [g_susp, Function.comp_apply, iterate_left_inv T.apply_symm_apply]
      dsimp only [R]; rw [cubicFourFoldSuspR_inv, iterate_left_inv T.symm_apply_apply]
    rw [← (hT.iterate n).measure_preimage ((measurableSet_iterate_image S n hDm).inter
      (measurableSet_iterate_image T n hDm)).nullMeasurableSet, hpre_eq,
      ← hg_mp.measure_preimage ((hg_mp.measurable hRDm).inter hDm).nullMeasurableSet,
      show g_susp ⁻¹' (g_susp ⁻¹' (R '' D) ∩ D) = R '' D ∩ g_susp ⁻¹' D from Set.ext fun θ ↦ by
        simp [hg_inv θ]]
    exact poisson_overlap_le_base_overlap T_base hT_base p 3 0 2 cubic_hi₁ cubic_hi₂ n
  let T₄ : Ω₄ ≃ᵐ Ω₄ := measurableEquivProd (measurableEquivProd T T) (measurableEquivProd T T)
  let S₄ : Ω₄ ≃ᵐ Ω₄ := measurableEquivProd (measurableEquivProd S S) (measurableEquivProd S S)
  let mp4 {U : Ω ≃ᵐ Ω} (hU : MeasurePreserving U μ₀ μ₀) := measurePreserving_measurableEquivProd
    (measurePreserving_measurableEquivProd hU hU) (measurePreserving_measurableEquivProd hU hU)
  have hT₄_mp := mp4 hT; have hS₄_mp := mp4 hS
  let D₄ : Set Ω₄ := (D ×ˢ D) ×ˢ (D ×ˢ D); have hD₄m := (hDm.prod hDm).prod (hDm.prod hDm)
  have hD₄_pos : 0 < μ₄ D₄ := (show μ₄ D₄ = μ₀ D ^ 4 by
    dsimp only [D₄, μ₄]; rw [Measure.prod_prod, Measure.prod_prod]; ring) ▸
      pos_iff_ne_zero.mpr (pow_ne_zero 4 hD_pos.ne')
  let a (n : ℕ) := (μ₄ ((S₄ : Ω₄ → Ω₄)^[n] '' D₄ ∩ (T₄ : Ω₄ → Ω₄)^[n] '' D₄)).toReal
  have ha_nonneg (n : ℕ) : 0 ≤ a n := ENNReal.toReal_nonneg
  have ha_sum : Summable a := by
    have hFfin : phaseVol F < ⊤ := lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr
      ⟨(p.volume_floorSetIoi_ne_top 3 0).lt_top, (p.volume_floorSetIoi_ne_top 3 2).lt_top⟩)
    refine Summable.of_nonneg_of_le ha_nonneg (fun n ↦ ?_) ((show F = ⋃ i ∈ ({0, 2} : Finset ℕ),
      p.floorSetIoi 3 i by ext x; simp [F]) ▸ (cubicSidon_summable_fourth 3 {0, 2} fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi
        exacts [cubic_hi₁, Finset.mem_singleton.mp hi ▸ cubic_hi₂]).mul_left 16)
    have himg (U : Ω ≃ᵐ Ω) : ((measurableEquivProd (measurableEquivProd U U)
        (measurableEquivProd U U) : Ω₄ → Ω₄)^[n] '' D₄) = (((U : Ω → Ω)^[n] '' D) ×ˢ
        ((U : Ω → Ω)^[n] '' D)) ×ˢ (((U : Ω → Ω)^[n] '' D) ×ˢ ((U : Ω → Ω)^[n] '' D)) := by
      dsimp only [D₄]; rw [measurableEquivProd_coe, measurableEquivProd_coe, prod_map_iterate,
        prod_map_iterate, Set.prodMap_image_prod, Set.prodMap_image_prod]
    have hrhs_ne : (2 * phaseVol ((T_base : PhaseSpace → PhaseSpace)^[n] '' F ∩ F)) ^ 4 ≠ ⊤ :=
      ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num)
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hFfin).ne)
    refine (ENNReal.toReal_mono hrhs_ne ?_).trans_eq
      (by rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat]; ring)
    dsimp only [S₄, T₄]; rw [himg S, himg T, Set.prod_inter_prod, Set.prod_inter_prod,
      Measure.prod_prod, Measure.prod_prod, show ∀ a : ℝ≥0∞, (a * a) * (a * a) = a ^ 4 from
      fun _ ↦ by ring]; exact pow_le_pow_left' (hSD_TD_bound n) 4
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add a) ((μ₄ D₄).toReal / 2)
    (half_pos (ENNReal.toReal_pos hD₄_pos.ne' (measure_ne_top μ₄ D₄)))
  let m : ℕ := max M₀ 1; have hm_ge1 : 1 ≤ m := le_max_right _ _
  have hsum_enn_lt : (∑' k : ℕ, μ₄ ((S₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄ ∩
      (T₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄)) < μ₄ D₄ := by
    have hd := hM₀ m (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ ha_nonneg (k + m))] at hd
    have hsubseq_le : (∑' k : ℕ, a (m * (k + 1))) ≤ ∑' r : ℕ, a (r + m) :=
      (tsum_congr fun k ↦ congrArg a (Nat.mul_succ m k)).trans_le (tsum_comp_le_tsum_of_inj
        ((summable_nat_add_iff m).mpr ha_sum) (fun r ↦ ha_nonneg (r + m))
        fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hm_ge1 h)
    rw [show (∑' k : ℕ, μ₄ ((S₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄ ∩
        (T₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄)) = ENNReal.ofReal (∑' k, a (m * (k + 1))) from
      (tsum_congr fun _ ↦ (ENNReal.ofReal_toReal (measure_ne_top μ₄ _)).symm).trans
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ha_nonneg _) (ha_sum.comp_injective fun _ _ h ↦
          Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hm_ge1 h))).symm,
      ← ENNReal.ofReal_toReal (measure_ne_top μ₄ D₄)]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hD₄_pos.ne'
      (measure_ne_top μ₄ D₄))).mpr (by linarith [ENNReal.toReal_nonneg (a := μ₄ D₄)])
  let S_fin := cubicFourFoldS m; let T_fin := cubicFourFoldT m
  let bad (k : ℕ) : Set Ω₄ := ((S_fin : Ω₄ → Ω₄)^[k + 1]) ⁻¹'
    (((S_fin : Ω₄ → Ω₄)^[k + 1] '' D₄) ∩ ((T_fin : Ω₄ → Ω₄)^[k + 1] '' D₄))
  have hS_fin_mp : MeasurePreserving S_fin μ₄ μ₄ :=
    measurePreserving_measurableEquivIterate hS₄_mp m
  have hT_fin_mp : MeasurePreserving T_fin μ₄ μ₄ :=
    measurePreserving_measurableEquivIterate hT₄_mp m
  have hbad_vol (k : ℕ) : μ₄ (bad k) =
      μ₄ ((S₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄ ∩ (T₄ : Ω₄ → Ω₄)^[m * (k + 1)] '' D₄) := by
    dsimp only [bad]; rw [(hS_fin_mp.iterate (k + 1)).measure_preimage
      ((measurableSet_iterate_image S_fin _ hD₄m).inter (measurableSet_iterate_image T_fin _
      hD₄m)).nullMeasurableSet, show (S_fin : Ω₄ → Ω₄) = (S₄ : Ω₄ → Ω₄)^[m] from
      measurableEquivIterate_coe _ m, show (T_fin : Ω₄ → Ω₄) = (T₄ : Ω₄ → Ω₄)^[m] from
      measurableEquivIterate_coe _ m, ← Function.iterate_mul, ← Function.iterate_mul]
  let D' : Set Ω₄ := D₄ \ ⋃ k : ℕ, bad k
  have hD'm : MeasurableSet D' := hD₄m.diff (.iUnion fun k ↦ (S_fin.measurable.iterate (k + 1))
    ((measurableSet_iterate_image S_fin _ hD₄m).inter (measurableSet_iterate_image T_fin _ hD₄m)))
  have hD'_pos : 0 < μ₄ D' := by
    have hun := (measure_iUnion_le bad).trans_lt ((tsum_congr hbad_vol).symm ▸ hsum_enn_lt)
    have hle : μ₄ D₄ ≤ μ₄ D' + μ₄ (⋃ k, bad k) := (measure_mono (fun x hx ↦
      (Classical.em (x ∈ ⋃ k, bad k)).elim Or.inr fun h ↦ Or.inl ⟨hx, h⟩)).trans
      (measure_union_le D' (⋃ k, bad k))
    by_contra hz; rw [nonpos_iff_eq_zero.mp (not_lt.mp hz), zero_add] at hle; exact hun.not_ge hle
  have mix4 {U : Ω ≃ᵐ Ω} (hU : IsStronglyMixing U μ₀) : IsStronglyMixing (measurableEquivIterate
      (measurableEquivProd (measurableEquivProd U U) (measurableEquivProd U U)) m) μ₄ :=
    isStronglyMixing_measurableEquivIterate (isStronglyMixing_measurableEquivProd
      (isStronglyMixing_measurableEquivProd hU hU) (isStronglyMixing_measurableEquivProd hU hU))
      hm_ge1
  have ent4 {U : Ω ≃ᵐ Ω} (hU : MeasurePreserving U μ₀ μ₀) (hE : kolmogorovSinaiEntropy U μ₀ = 0) :
      kolmogorovSinaiEntropy (measurableEquivIterate (measurableEquivProd
        (measurableEquivProd U U) (measurableEquivProd U U)) m) μ₄ = 0 := by
    let U₂ := measurableEquivProd U U
    have hU₂ : MeasurePreserving U₂ (μ₀.prod μ₀) (μ₀.prod μ₀) :=
      measurePreserving_measurableEquivProd hU hU
    have hE₂ : kolmogorovSinaiEntropy U₂ (μ₀.prod μ₀) = 0 := by
      dsimp only [U₂]; rw [measurableEquivProd_coe]
      exact kolmogorovSinaiEntropy_prod_eq_zero hU hU hE hE
    rw [measurableEquivIterate_coe, (measurePreserving_measurableEquivProd hU₂
      hU₂).kolmogorovSinaiEntropy_iterate m, show (measurableEquivProd U₂ U₂ : Ω₄ → Ω₄) =
      fun q ↦ (U₂ q.1, U₂ q.2) from measurableEquivProd_coe U₂ U₂,
      kolmogorovSinaiEntropy_prod_eq_zero hU₂ hU₂ hE₂ hE₂, smul_zero]
  refine ⟨m, D', hm_ge1, hS_fin_mp, hT_fin_mp, mix4 hS_mix, mix4 hT_mix, ent4 hS hS_ent,
    ent4 hT hT_ent, hD'm, hD'_pos, fun n hn ↦ ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨x, hxD', rfl⟩ ⟨y, hyD', hyx⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact hxD'.2 (Set.mem_iUnion.mpr ⟨k, ⟨⟨x, hxD'.1, rfl⟩, ⟨y, hyD'.1, hyx⟩⟩⟩)

end CubicFourFold

/-! ### 3. Combined Section 4 Theorem: Non-Recurrence with Singular and Lebesgue Spectrum -/
section CombinedMain

private abbrev cubicΩ₄ :=
  (Measure PhaseSpace × Measure PhaseSpace) × (Measure PhaseSpace × Measure PhaseSpace)
private abbrev cubicμ₄ : Measure cubicΩ₄ :=
  (phaseVol.poissonLaw.prod phaseVol.poissonLaw).prod
    (phaseVol.poissonLaw.prod phaseVol.poissonLaw)
private abbrev cubicSuspT_mp :
    MeasurePreserving cubicFourFoldSuspT phaseVol.poissonLaw phaseVol.poissonLaw :=
  measurePreserving_poissonAut cubicSidonParams.equiv cubicSidonParams.measurePreserving
private abbrev cubicT₂ := measurableEquivProd cubicFourFoldSuspT cubicFourFoldSuspT
private abbrev cubicT₂_mp := measurePreserving_measurableEquivProd cubicSuspT_mp cubicSuspT_mp
private abbrev cubicT₄ : cubicΩ₄ ≃ᵐ cubicΩ₄ := measurableEquivProd cubicT₂ cubicT₂
private abbrev cubicT₄_mp : MeasurePreserving cubicT₄ cubicμ₄ cubicμ₄ :=
  measurePreserving_measurableEquivProd cubicT₂_mp cubicT₂_mp

private lemma coe_zeroMeanOp_cubicFourFoldT_pow (m n : ℕ)
    (hT_mp : MeasurePreserving (cubicFourFoldT m) cubicμ₄ cubicμ₄) (f : zeroMeanSubspace cubicμ₄) :
    ((zeroMeanOp (cubicFourFoldT m) hT_mp ^ n) f : Lp ℂ 2 cubicμ₄) =
      (koopmanL2CLM cubicT₄ cubicT₄_mp ^ (m * n)) f.1 := by
  rw [coe_zeroMeanOp_pow_apply, koopmanL2CLM_pow_apply, koopmanL2CLM_pow_apply]; refine Lp.ext ?_
  filter_upwards [coeFn_koopmanL2 _ (hT_mp.iterate n) f.1,
    coeFn_koopmanL2 _ (cubicT₄_mp.iterate (m * n)) f.1] with x hx1 hx2
  rw [hx1, hx2, Function.comp_apply, Function.comp_apply, show (cubicFourFoldT m :
    cubicΩ₄ → cubicΩ₄) = (cubicT₄ : cubicΩ₄ → cubicΩ₄)^[m] from measurableEquivIterate_coe _ m,
    ← Function.iterate_mul]

private lemma exists_cubicFourFoldT_singularContinuous (m : ℕ) (hm : 1 ≤ m)
    (hT_mp : MeasurePreserving (cubicFourFoldT m) cubicμ₄ cubicμ₄) :
    ∃ ξ : zeroMeanSubspace cubicμ₄, ξ ≠ 0 ∧
      ξ ∈ ((unitarySpectralPVM (zeroMeanOp (cubicFourFoldT m) hT_mp)
        (zeroMeanOp_mem_unitary (cubicFourFoldT m) hT_mp)).map circleArg
        measurable_circleArg).singularContinuousSubspace := by
  let μ₀ := phaseVol.poissonLaw; let u₀ := (oneParticlePoisson (cubicSidonBaseFloorVec 0)).1
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ cubicSidonBaseFloorVec_ne_zero 0 <| norm_eq_zero.mp <| by
    rw [← oneParticlePoisson.norm_map _]; change ‖u₀‖ = 0; rw [h, norm_zero]
  have hu₀_sc := oneParticlePoisson_mem_singularContinuousSubspace cubicSidonParams.equiv
    cubicSidonParams.measurePreserving cubicSidon_base_floorZero_mem_singularContinuousSubspace
  let w₂ := lpLiftFst μ₀ μ₀ u₀
  let ξT : zeroMeanSubspace cubicμ₄ := ⟨lpLiftFst (μ₀.prod μ₀) (μ₀.prod μ₀) w₂,
    lpLiftFst_mem_zeroMeanSubspace (lpLiftFst_mem_zeroMeanSubspace
      (oneParticlePoisson (cubicSidonBaseFloorVec 0)).2)⟩
  have hξT_ne : ξT ≠ 0 := fun h ↦ hu₀_ne <| norm_eq_zero.mp <| by
    rw [← (lpLiftFst μ₀ μ₀).norm_map u₀, ← (lpLiftFst (μ₀.prod μ₀) (μ₀.prod μ₀)).norm_map w₂]
    change ‖ξT‖ = 0; rw [h, norm_zero]
  have hξT_T4 := mem_singularContinuousSubspace_zeroMeanOp_of_coe (f := ξT)
    (measurableEquivProd cubicT₂ cubicT₂)
    (measurePreserving_measurableEquivProd cubicT₂_mp cubicT₂_mp)
    (lpLiftFst_mem_singularContinuousSubspace cubicT₂ cubicT₂_mp cubicT₂ cubicT₂_mp
      (lpLiftFst_mem_singularContinuousSubspace cubicFourFoldSuspT cubicSuspT_mp
        cubicFourFoldSuspT cubicSuspT_mp hu₀_sc))
  refine ⟨ξT, hξT_ne, ?_⟩
  suffices ∀ (V : zeroMeanSubspace cubicμ₄ →L[ℂ] zeroMeanSubspace cubicμ₄) (hV : V ∈ unitary _),
      zeroMeanOp cubicT₄ cubicT₄_mp ^ m = V → ξT ∈ ((unitarySpectralPVM V hV).map circleArg
        measurable_circleArg).singularContinuousSubspace from
    this _ (zeroMeanOp_mem_unitary _ hT_mp) (ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
      rw [← pow_one (zeroMeanOp (cubicFourFoldT m) hT_mp),
        coe_zeroMeanOp_cubicFourFoldT_pow m 1 hT_mp f, mul_one, coe_zeroMeanOp_pow_apply]).symm
  rintro V hV rfl; exact mem_singularContinuousSubspace_pow_of_mem _
    (zeroMeanOp_mem_unitary _ cubicT₄_mp) hm hV hξT_T4

private lemma exists_cubicFourFoldT_lebesgueAC (m : ℕ) (hm : 1 ≤ m)
    (hT_mp : MeasurePreserving (cubicFourFoldT m) cubicμ₄ cubicμ₄) :
    let PT := (unitarySpectralPVM (zeroMeanOp (cubicFourFoldT m) hT_mp)
      (zeroMeanOp_mem_unitary (cubicFourFoldT m) hT_mp)).map circleArg measurable_circleArg
    ∃ η : zeroMeanSubspace cubicμ₄, η ≠ 0 ∧ η ∈ PT.absolutelyContinuousSubspace ∧
      PT.diag η ≪ volume.restrict (Set.Ioc (-Real.pi) Real.pi) ∧
      volume.restrict (Set.Ioc (-Real.pi) Real.pi) ≪ PT.diag η := by
  let F₂ := cubicSidonParams.floorSetIoi 2 0
  have hF₂m := cubicSidonParams.measurableSet_floorSetIoi 2 0
  have hF₂fin := cubicSidonParams.volume_floorSetIoi_ne_top 2 0
  let f₂ : Lp ℂ 2 phaseVol := indicatorConstLp 2 hF₂m hF₂fin (1 : ℂ)
  let g₀ := (oneParticlePoisson f₂).1; let v₄ := lpProd (lpProd g₀ g₀) (lpProd g₀ g₀)
  let ηT : zeroMeanSubspace cubicμ₄ := ⟨v₄, lpProd_mem_zeroMeanSubspace_left
    (lpProd_mem_zeroMeanSubspace_left (oneParticlePoisson f₂).2 g₀) (lpProd g₀ g₀)⟩
  have hg₀ : ‖g₀‖ = Real.sqrt (cubicSidonParams.floorLen 2) := by
    rw [show ‖g₀‖ = ‖f₂‖ from oneParticlePoisson.norm_map f₂]; dsimp only [f₂]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, measureReal_def,
      cubicSidonParams.volume_floorSetIoi, ENNReal.toReal_ofReal
      (cubicSidonParams.floorLen_pos 2).le, ENNReal.toReal_ofNat, (Real.sqrt_eq_rpow _).symm]
  have hηT_norm_sq : ‖ηT‖ ^ 2 = (cubicSidonParams.floorLen 2) ^ 4 := by
    have h1 : ‖ηT‖ = (Real.sqrt (cubicSidonParams.floorLen 2)) ^ 4 := by
      change ‖lpProd (lpProd g₀ g₀) (lpProd g₀ g₀)‖ = _; rw [norm_lpProd, norm_lpProd, hg₀]; ring
    rw [h1, ← pow_mul, mul_comm 4 2, pow_mul, Real.sq_sqrt (cubicSidonParams.floorLen_pos 2).le]
  have hηT_ne : ηT ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_pow two_ne_zero] at hηT_norm_sq
    exact (pow_pos (cubicSidonParams.floorLen_pos 2) 4).ne hηT_norm_sq
  have hg₀_pow (r : ℕ) : (koopmanL2CLM cubicFourFoldSuspT cubicSuspT_mp ^ r) g₀ =
      (oneParticlePoisson ((koopmanL2CLM cubicSidonParams.equiv
        cubicSidonParams.measurePreserving ^ r) f₂)).1 := by
    induction r with | zero => simp [g₀] | succ _ ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]
      exact koopman_poissonAut_oneParticlePoisson _ _ _
  have hoverlap_eq (r : ℕ) : phaseVol ((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[r] ⁻¹'
      F₂ ∩ F₂) = phaseVol ((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[r] '' F₂ ∩ F₂) := by
    rw [← (cubicSidonParams.measurePreserving.iterate r).measure_preimage
      ((measurableSet_iterate_image cubicSidonParams.equiv r hF₂m).inter hF₂m).nullMeasurableSet,
      Set.preimage_inter, (cubicSidonParams.equiv.bijective.iterate r).injective.preimage_image,
      Set.inter_comm]
  have hinner_mn (n : ℕ) : ⟪(zeroMeanOp (cubicFourFoldT m) hT_mp ^ n) ηT, ηT⟫_ℂ =
      ((phaseVol ((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[m * n] '' F₂ ∩ F₂)).toReal :
        ℂ) ^ 4 := by
    have hiso := oneParticlePoisson.inner_map_map ((koopmanL2CLM cubicSidonParams.equiv
      cubicSidonParams.measurePreserving ^ (m * n)) f₂) f₂
    change ⟪(oneParticlePoisson _).1, (oneParticlePoisson f₂).1⟫_ℂ = _ at hiso
    change ⟪((zeroMeanOp (cubicFourFoldT m) hT_mp ^ n) ηT : Lp ℂ 2 cubicμ₄), ηT.1⟫_ℂ = _
    rw [coe_zeroMeanOp_cubicFourFoldT_pow m n hT_mp ηT]; dsimp only [ηT, v₄]
    rw [koopmanL2CLM_prod_pow_lpProd cubicT₂ cubicT₂_mp cubicT₂ cubicT₂_mp, inner_lpProd,
      koopmanL2CLM_prod_pow_lpProd cubicFourFoldSuspT cubicSuspT_mp cubicFourFoldSuspT
        cubicSuspT_mp, inner_lpProd, hg₀_pow (m * n)]; dsimp only [g₀]
    rw [hiso, cubicSidonParams.inner_koopman_pow_indicator (m * n) hF₂m hF₂fin hF₂m hF₂fin,
      hoverlap_eq (m * n)]; ring
  have hnorm_inner_mn (n : ℕ) : ‖⟪(zeroMeanOp (cubicFourFoldT m) hT_mp ^ n) ηT, ηT⟫_ℂ‖ =
      (phaseVol ((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[m * n] '' F₂ ∩ F₂)).toReal ^
        4 := by
    rw [hinner_mn, norm_pow, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hb₀_sum : Summable (fun r : ℕ ↦ (phaseVol ((cubicSidonParams.equiv :
      PhaseSpace → PhaseSpace)^[r] '' F₂ ∩ F₂)).toReal ^ 4) := by
    simpa [show F₂ = ⋃ i ∈ ({0} : Finset ℕ), cubicSidonParams.floorSetIoi 2 i by simp [F₂]] using
      cubicSidon_summable_fourth 2 {0} fun i hi ↦
        Finset.mem_singleton.mp hi ▸ cubicSidonParams.height_pos 2
  have hdom : 2 * ∑' k : ℕ,
      ‖⟪(zeroMeanOp (cubicFourFoldT m) hT_mp ^ (k + 1)) ηT, ηT⟫_ℂ‖ < ‖ηT‖ ^ 2 := by
    let b (r : ℕ) := (phaseVol ((cubicSidonParams.equiv : PhaseSpace → PhaseSpace)^[r + 1] ''
      F₂ ∩ F₂)).toReal ^ 4
    simp_rw [fun k ↦ show ‖⟪(zeroMeanOp (cubicFourFoldT m) hT_mp ^ (k + 1)) ηT, ηT⟫_ℂ‖ =
      b (m * k + (m - 1)) by rw [hnorm_inner_mn (k + 1), show m * (k + 1) = (m * k + (m - 1)) + 1
        by rw [Nat.mul_succ]; omega]]
    have hcomp : (∑' k : ℕ, b (m * k + (m - 1))) ≤ ∑' r : ℕ, b r :=
      tsum_comp_le_tsum_of_inj ((summable_nat_add_iff 1).mpr hb₀_sum)
        (fun _ ↦ pow_nonneg ENNReal.toReal_nonneg 4) (i := fun k ↦ m * k + (m - 1))
        fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
    rw [hηT_norm_sq]; linarith [cubicSidon_fourth_floorZero_two_tail_le,
      pow_pos (cubicSidonParams.floorLen_pos 2) 4]
  exact ⟨ηT, hηT_ne, mutualAC_restrict_Ioc_of_summable_diag_dominant _
    (zeroMeanOp_mem_unitary _ hT_mp) ηT ((hb₀_sum.comp_injective fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_left hm h).congr fun n ↦ (hnorm_inner_mn n).symm) hdom⟩

/-- **Main Section 4 Spectral Theorem (`arXiv:2410.11787`, Abstract line 43 & Section 4 lines
181–210)**: there exist a probability space `(Ω₄, μ₄)`, two strongly mixing zero-entropy
automorphisms `S_fin, T_fin : Ω₄ ≃ᵐ Ω₄`, and a measurable set `D' ⊆ Ω₄` of positive measure with
`S_fin^[n] '' D' ∩ T_fin^[n] '' D' = ∅` for all `n ≥ 1`, such that on the zero-mean subspace
`zeroMeanSubspace μ₄` both `S_fin` and `T_fin` have purely continuous spectrum (`= ⊤`), admit
nonzero vectors in the singular continuous spectral subspace, and admit nonzero vectors in the
absolutely continuous spectral subspace whose spectral measure is mutually equivalent with
Lebesgue measure on `(-π, π]`. -/
theorem exists_linearNonRecurrent_zeroEntropy_singular_lebesgue_pair :
    let Ω := Measure PhaseSpace
    let μ₀ := phaseVol.poissonLaw
    let Ω₄ := (Ω × Ω) × (Ω × Ω)
    let μ₄ := (μ₀.prod μ₀).prod (μ₀.prod μ₀)
    ∃ (S_fin T_fin : Ω₄ ≃ᵐ Ω₄) (D' : Set Ω₄)
      (hS_mp : MeasurePreserving S_fin μ₄ μ₄) (hT_mp : MeasurePreserving T_fin μ₄ μ₄),
      IsStronglyMixing S_fin μ₄ ∧
      IsStronglyMixing T_fin μ₄ ∧
      kolmogorovSinaiEntropy S_fin μ₄ = 0 ∧
      kolmogorovSinaiEntropy T_fin μ₄ = 0 ∧
      MeasurableSet D' ∧
      0 < μ₄ D' ∧
      (∀ n ≥ 1, Disjoint ((S_fin : Ω₄ → Ω₄)^[n] '' D') ((T_fin : Ω₄ → Ω₄)^[n] '' D')) ∧
      let PS := (unitarySpectralPVM (zeroMeanOp S_fin hS_mp)
        (zeroMeanOp_mem_unitary S_fin hS_mp)).map circleArg measurable_circleArg
      let PT := (unitarySpectralPVM (zeroMeanOp T_fin hT_mp)
        (zeroMeanOp_mem_unitary T_fin hT_mp)).map circleArg measurable_circleArg
      PS.continuousSubspace = ⊤ ∧
      PT.continuousSubspace = ⊤ ∧
      (∃ ξS ξT : zeroMeanSubspace μ₄, ξS ≠ 0 ∧ ξT ≠ 0 ∧
        ξS ∈ PS.singularContinuousSubspace ∧
        ξT ∈ PT.singularContinuousSubspace) ∧
      (∃ ηS ηT : zeroMeanSubspace μ₄, ηS ≠ 0 ∧ ηT ≠ 0 ∧
        ηS ∈ PS.absolutelyContinuousSubspace ∧
        ηT ∈ PT.absolutelyContinuousSubspace ∧
        PS.diag ηS ≪ volume.restrict (Set.Ioc (-Real.pi) Real.pi) ∧
        volume.restrict (Set.Ioc (-Real.pi) Real.pi) ≪ PS.diag ηS ∧
        PT.diag ηT ≪ volume.restrict (Set.Ioc (-Real.pi) Real.pi) ∧
        volume.restrict (Set.Ioc (-Real.pi) Real.pi) ≪ PT.diag ηT) := by
  intro Ω μ₀ Ω₄ μ₄
  obtain ⟨m, D', hm, hS_mp, hT_mp, hS_mix, hT_mix, hS_ent, hT_ent, hD'm, hD'_pos, hdisj⟩ :=
    cubicFourFold_spec
  obtain ⟨ξT, hξT_ne, hξT_sc⟩ := exists_cubicFourFoldT_singularContinuous m hm hT_mp
  obtain ⟨ηT, hηT_ne, hηT_ac, hηT_ac_le, hle_ac_ηT⟩ :=
    exists_cubicFourFoldT_lebesgueAC m hm hT_mp
  let W := equivZeroMeanL2 cubicFourFoldR cubicFourFoldR_mp
  have hW_diag (ξ : zeroMeanSubspace μ₄) :
      ((unitarySpectralPVM (zeroMeanOp (cubicFourFoldS m) hS_mp) (zeroMeanOp_mem_unitary _ _)).map
        circleArg measurable_circleArg).diag (W ξ) =
      ((unitarySpectralPVM (zeroMeanOp (cubicFourFoldT m) hT_mp) (zeroMeanOp_mem_unitary _ _)).map
        circleArg measurable_circleArg).diag ξ :=
    zeroMeanOp_angle_diag_conj cubicFourFoldR cubicFourFoldR_mp (cubicFourFoldS m) hS_mp
      (cubicFourFoldT m) hT_mp (fun _ ↦ by rw [cubicFourFoldS_conj, cubicFourFoldR_inv]) ξ
  refine ⟨cubicFourFoldS m, cubicFourFoldT m, D', hS_mp, hT_mp, hS_mix, hT_mix, hS_ent, hT_ent,
    hD'm, hD'_pos, hdisj,
    zeroMeanOp_continuousSubspace_eq_top_of_weaklyMixing _ hS_mp hS_mix.isWeaklyMixing,
    zeroMeanOp_continuousSubspace_eq_top_of_weaklyMixing _ hT_mp hT_mix.isWeaklyMixing,
    ⟨W ξT, ξT, fun h ↦ hξT_ne (W.injective (h.trans (map_zero W).symm)), hξT_ne,
      mem_singularContinuousSubspace_of_diag_eq _ _ (hW_diag ξT) hξT_sc, hξT_sc⟩,
    ⟨W ηT, ηT, fun h ↦ hηT_ne (W.injective (h.trans (map_zero W).symm)), hηT_ne,
      mem_absolutelyContinuousSubspace_of_diag_eq _ _ (hW_diag ηT) hηT_ac, hηT_ac,
      hW_diag ηT ▸ hηT_ac_le, hW_diag ηT ▸ hle_ac_ηT, hηT_ac_le, hle_ac_ηT⟩⟩

end CombinedMain

end Papers.arxiv_2410_11787

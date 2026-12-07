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
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.Ergodic.PoissonChaos
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure
public import Papers.arxiv_2410_11787.ConjConstruction
public import Papers.arxiv_2410_11787.DivergentAverages
public import Papers.arxiv_2410_11787.GordinHomoclinic
public import Papers.arxiv_2410_11787.PoissonSimpleSpectrum
public import Papers.arxiv_2410_11787.PoissonSpectrum
public import Papers.arxiv_2410_11787.RankOne
public import Papers.arxiv_2410_11787.RankOneDynamics
public import Papers.arxiv_2410_11787.RankOneEntropy
public import Papers.arxiv_2410_11787.UnitarySpectrum

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Divergent $(p(n), q(n))$-Averages for Simple Singular Zero-Entropy Automorphisms

Assembles Section 3 (`main.tex` lines 37–43, 58, 63–67, 146–178) of `arXiv:2410.11787v3`:
spectral/entropy/full-group transfer (`divergentParams`, `conjBaseEquiv`, inverses), odd/even
cylinder limits `exp (-2)` and `exp (-1)`, `exists_divergent_pq_averages_L2`, and `(n^2, n^3)`
(`frantzikinakis_host_n2_n3_divergent`).
-/

public section
noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace Topology

namespace Papers.arxiv_2410_11787

/-! ### 1. Entropy and Spectral Symmetry Under Inversion -/

private lemma dynamicalRefinement_preimage_symm {X : Type*} [MeasurableSpace X]
    (P : Finpartition (Set.univ : Set X)) (e : X ≃ᵐ X) (n : ℕ) :
    (P.dynamicalRefinement e (n + 1)).preimage (e.symm^[n]) =
      P.dynamicalRefinement e.symm (n + 1) := by
  induction n with
  | zero => simp [Finpartition.preimage_id]
  | succ n ih =>
    have hid : (e : X → X)^[n + 1] ∘ (e.symm : X → X)^[n + 1] = id :=
      funext (iterate_left_inv e.apply_symm_apply (n + 1))
    rw [Finpartition.dynamicalRefinement_add P e (n + 1) 1, Finpartition.preimage_inf,
      ← Finpartition.preimage_comp, hid, Finpartition.dynamicalRefinement_one,
      Finpartition.preimage_id, Function.iterate_succ, Finpartition.preimage_comp, ih,
      inf_comm, ← Finpartition.dynamicalRefinement_succ]

lemma kolmogorovSinaiEntropy_symm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ) :
    kolmogorovSinaiEntropy e.symm μ = kolmogorovSinaiEntropy e μ := by
  rw [kolmogorovSinaiEntropy_def, kolmogorovSinaiEntropy_def]
  refine iSup_congr fun P ↦ iSup_congr fun hP ↦ congrArg ENNReal.ofReal ?_
  rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]; congr 1; ext r
  refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm; dsimp only
  rw [← dynamicalRefinement_preimage_symm P e n]
  rw [((he.symm e).iterate n).partitionEntropy_preimage fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP he.measurable (n + 1)]

private def starCircleHomeo : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : ℂ) 1 :=
  have hc : Continuous fun z : Metric.sphere (0 : ℂ) 1 ↦ (⟨star (z : ℂ), by
      simp [mem_sphere_zero_iff_norm.mp z.2]⟩ : Metric.sphere (0 : ℂ) 1) :=
    Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _
  ⟨⟨_, _, fun _ ↦ Subtype.ext (star_star _), fun _ ↦ Subtype.ext (star_star _)⟩,
    hc, hc⟩
private def starCircleMap : C(Metric.sphere (0 : ℂ) 1, Metric.sphere (0 : ℂ) 1) :=
  ⟨starCircleHomeo, starCircleHomeo.continuous⟩
private def angleReflect (θ : ℝ) : ℝ := if θ = Real.pi then Real.pi else -θ
private lemma measurable_angleReflect : Measurable angleReflect :=
  Measurable.ite (measurableSet_singleton Real.pi) measurable_const measurable_neg

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma unitaryCircleRep_star_op (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (hUstar : star U ∈ unitary (H →L[ℂ] H)) (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) :
    unitaryCircleRep (star U) hUstar f = unitaryCircleRep U hU (f.comp starCircleMap) := by
  have hc V (hV : V ∈ unitary (H →L[ℂ] H)) : Continuous (unitaryCircleRep V hV) := by
    rw [unitaryCircleRep_def]; exact cfcHomSuperset_continuous _ _
  refine DFunLike.congr_fun (ContinuousMap.starAlgHom_ext_map_X
    (ψ := (unitaryCircleRep U hU).comp (ContinuousMap.compStarAlgHom' ℂ ℂ starCircleMap))
    (hc _ hUstar) ((hc _ hU).comp (ContinuousMap.continuous_precomp starCircleMap)) (by
      rw [StarAlgHom.comp_apply, ContinuousMap.compStarAlgHom'_apply,
        show (Polynomial.toContinuousMapOnAlgHom (Metric.sphere (0 : ℂ) 1)) Polynomial.X =
          ⟨Subtype.val, continuous_subtype_val⟩ from by ext; simp,
        unitaryCircleRep_id (star U) hUstar]
      exact (unitaryCircleRep_star U hU).symm)) f

private lemma anglePVM_star_diag (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (hUstar : star U ∈ unitary (H →L[ℂ] H)) (x : H) :
    ((unitarySpectralPVM (star U) hUstar).map circleArg measurable_circleArg).diag x =
      Measure.map angleReflect
        (((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag x) := by
  have hdiag : (unitarySpectralPVM (star U) hUstar).diag x =
      Measure.map starCircleHomeo ((unitarySpectralPVM U hU).diag x) := by
    have : (Measure.map starCircleHomeo ((unitarySpectralPVM U hU).diag x)).Regular :=
      unitarySpectralPVM_diag U hU x ▸ Measure.Regular.map starCircleHomeo
    rw [unitarySpectralPVM_diag]
    refine ((unitaryCircleRep (star U) hUstar).eq_representationDiagMeasure_iff x _).2
      (fun f ↦ ?_) |>.symm
    rw [integral_map starCircleHomeo.continuous.aemeasurable f.continuous.aestronglyMeasurable]
    have hi := (unitarySpectralPVM U hU).integral_diag_eq_inner_integral
      (BoundedBorelFunction.ofContinuousMap (f.comp starCircleMap)) x
    simp only [unitarySpectralPVM_integral_continuous, BoundedBorelFunction.ofContinuousMap_apply,
      ContinuousMap.comp_apply, ← unitaryCircleRep_star_op U hU hUstar f] at hi
    exact hi
  rw [ProjValMeasure.map_diag, ProjValMeasure.map_diag, hdiag,
    Measure.map_map measurable_circleArg starCircleHomeo.continuous.measurable,
    Measure.map_map measurable_angleReflect measurable_circleArg]
  congr 1; ext z; exact Complex.arg_conj (z : ℂ)

lemma unitary_star_transfer {U U₁ : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (hU₁ : U₁ ∈ unitary (H →L[ℂ] H)) (hstar : U₁ = star U) :
    let P := (unitarySpectralPVM U hU).map circleArg measurable_circleArg
    let P' := (unitarySpectralPVM U₁ hU₁).map circleArg measurable_circleArg
    (HasSimpleUnitarySpectrum U hU → HasSimpleUnitarySpectrum U₁ hU₁) ∧
    (P.singularSubspace = ⊤ → P'.singularSubspace = ⊤) ∧
    (P.singularContinuousSubspace = ⊤ → P'.singularContinuousSubspace = ⊤) := by
  subst hstar
  let P := (unitarySpectralPVM U hU).map circleArg measurable_circleArg
  let P' := (unitarySpectralPVM (star U) hU₁).map circleArg measurable_circleArg
  have hinv : (⟨star U, hU₁⟩ : unitary _) = (⟨U, hU⟩ : unitary _)⁻¹ :=
    Unitary.star_eq_inv ⟨U, hU⟩
  have hsimp : HasSimpleUnitarySpectrum U hU → HasSimpleUnitarySpectrum (star U) hU₁ :=
    fun ⟨v, hv⟩ ↦ ⟨v, by
      rw [isCyclicUnitaryVector_iff] at hv ⊢
      rwa [show {w : H | ∃ k : ℤ, w = unitaryZPow (star U) hU₁ k v} =
          {w : H | ∃ k : ℤ, w = unitaryZPow U hU k v} from Set.ext fun w ↦ by
        simp only [Set.mem_ofPred_eq, unitaryZPow_def, hinv, inv_zpow, ← zpow_neg]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, hk⟩,
          fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩]⟩
  have hcont : P.continuousSubspace = ⊤ → P'.continuousSubspace = ⊤ := fun hc ↦
    eq_top_iff.mpr fun x _ ↦ (ProjValMeasure.mem_continuousSubspace_iff P' x).mpr fun θ ↦ by
      have hx := (ProjValMeasure.mem_continuousSubspace_iff P x).mp (hc ▸ Submodule.mem_top)
      rw [anglePVM_star_diag U hU hU₁ x,
        Measure.map_apply measurable_angleReflect (measurableSet_singleton θ)]
      exact measure_mono_null (fun y hy ↦ if h : y = Real.pi then Or.inl h else
        Or.inr (show y = -θ by simp [angleReflect, h] at hy; linarith))
        (measure_union_null (hx Real.pi) (hx (-θ)))
  have hsing : P.singularSubspace = ⊤ → P'.singularSubspace = ⊤ := fun hs ↦ by
    rw [← P'.orthogonal_absolutelyContinuousSubspace, Submodule.orthogonal_eq_top_iff,
      Submodule.eq_bot_iff]; intro x hx
    rw [ProjValMeasure.mem_absolutelyContinuousSubspace_iff, anglePVM_star_diag _ hU hU₁] at hx
    refine (Submodule.eq_bot_iff _).mp (P.orthogonal_singularSubspace ▸ hs ▸
      Submodule.top_orthogonal_eq_bot) x ((ProjValMeasure.mem_absolutelyContinuousSubspace_iff
      P x).mpr (Measure.AbsolutelyContinuous.mk fun N hNm hNvol ↦ measure_mono_null
      (fun y hy ↦ if h : y = Real.pi then Or.inl (by simp [h, angleReflect]) else
        Or.inr (by simpa [angleReflect, h] using hy))
      (Measure.map_apply measurable_angleReflect ((measurableSet_singleton Real.pi).union
        (hNm.preimage measurable_neg)) ▸ hx (measure_union_null (@Real.volume_singleton Real.pi)
          ((Measure.measurePreserving_neg volume).measure_preimage
            hNm.nullMeasurableSet ▸ hNvol)))))
  exact ⟨hsimp, hsing, fun (h : P.singularContinuousSubspace = ⊤) ↦ by
    rw [ProjValMeasure.singularContinuousSubspace_def, inf_eq_top_iff] at h ⊢
    exact ⟨hcont h.1, hsing h.2⟩⟩
end

private lemma star_poissonZeroMeanOp_eq (T : PhaseSpace ≃ᵐ PhaseSpace)
    (hT : MeasurePreserving T phaseVol phaseVol) :
    star (poissonZeroMeanOp T hT) = poissonZeroMeanOp T.symm (hT.symm T) := by
  ext1 f; refine ext_inner_right ℂ fun g ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    Submodule.coe_inner, Submodule.coe_inner, coe_poissonZeroMeanOp_apply,
    coe_poissonZeroMeanOp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, star_koopman_poissonAut T hT]

/-! ### 2. Conjugacy Transfer for `divergentParams` and `conjBaseEquiv` -/

private lemma poissonAut_semiconj_of_base {S T W : PhaseSpace ≃ᵐ PhaseSpace}
    (hS : MeasurePreserving S phaseVol phaseVol) (hT : MeasurePreserving T phaseVol phaseVol)
    (hW : MeasurePreserving W phaseVol phaseVol) (h : ∀ x, W (S x) = T (W x)) :
    Function.Semiconj (poissonAut W hW) (poissonAut S hS) (poissonAut T hT) := fun θ ↦ by
  dsimp only [poissonAut_apply]; rw [Measure.map_map W.measurable S.measurable,
    Measure.map_map T.measurable W.measurable]; congr 1; ext1 x; exact h x

private def conjFullEquiv {W : PhaseSpace ≃ᵐ PhaseSpace}
    (hW : MeasurePreserving W phaseVol phaseVol) :
    Lp ℂ 2 phaseVol.poissonLaw ≃ₗᵢ[ℂ] Lp ℂ 2 phaseVol.poissonLaw :=
  let W' := poissonAut W hW; let hW' := measurePreserving_poissonAut W hW
  (koopmanL2Equiv hW' (hW'.symm W') (Eventually.of_forall W'.apply_symm_apply)).symm

private lemma koopmanL2_conj_apply {S T W : PhaseSpace ≃ᵐ PhaseSpace}
    (hS : MeasurePreserving S phaseVol phaseVol) (hT : MeasurePreserving T phaseVol phaseVol)
    (hW : MeasurePreserving W phaseVol phaseVol) (h : ∀ x, W (S x) = T (W x))
    (ψ : Lp ℂ 2 phaseVol.poissonLaw) :
    koopmanL2CLM (poissonAut T hT) (measurePreserving_poissonAut T hT) (conjFullEquiv hW ψ) =
      conjFullEquiv hW
        (koopmanL2CLM (poissonAut S hS) (measurePreserving_poissonAut S hS) ψ) := by
  let S' := poissonAut S hS; let T' := poissonAut T hT; let W' := poissonAut W hW
  have hS' := measurePreserving_poissonAut S hS
  have hT' := measurePreserving_poissonAut T hT; have hW' := measurePreserving_poissonAut W hW
  have hcomp : (W'.symm : Measure PhaseSpace → Measure PhaseSpace) ∘ T' = S' ∘ W'.symm := by
    ext1 θ; exact W'.symm_apply_eq.mpr ((congrArg T' (W'.apply_symm_apply θ)).symm.trans
      (poissonAut_semiconj_of_base hS hT hW h (W'.symm θ)).symm)
  have hΦ x : conjFullEquiv hW x = koopmanL2CLM W'.symm (hW'.symm W') x :=
    (koopmanL2Equiv_symm_apply _ _ _ x).trans (koopmanL2CLM_apply _ _ x).symm
  rw [hΦ ψ, hΦ _, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
    ← koopmanL2CLM_comp (hW'.symm W') hT', ← koopmanL2CLM_comp hS' (hW'.symm W')]
  have hc {f g : Measure PhaseSpace → Measure PhaseSpace} (hf : MeasurePreserving f _ _)
      (hg : MeasurePreserving g _ _) (e : f = g) :
      koopmanL2CLM f hf ψ = koopmanL2CLM g hg ψ := by subst e; rfl
  exact hc _ _ hcomp

private def conjZeroMeanEquiv {W : PhaseSpace ≃ᵐ PhaseSpace}
    (hW : MeasurePreserving W phaseVol phaseVol) :
    poissonZeroMeanSubspace ≃ₗᵢ[ℂ] poissonZeroMeanSubspace :=
  let W' := poissonAut W hW; let hW' := measurePreserving_poissonAut W hW
  let Φ := conjFullEquiv hW; let hw := Eventually.of_forall W'.apply_symm_apply
  let hmem (e : PhaseSpace ≃ᵐ PhaseSpace) (he : MeasurePreserving e phaseVol phaseVol)
      (ψ : poissonZeroMeanSubspace) : koopmanL2CLM (poissonAut e he)
        (measurePreserving_poissonAut e he) ψ.1 ∈ poissonZeroMeanSubspace := by
    simp [inner_constOne_koopman_poissonAut, (mem_poissonZeroMeanSubspace_iff _).mp ψ.2]
  { toFun := fun ψ ↦ ⟨Φ ψ.1, (DFunLike.congr_fun (koopmanL2Equiv_symm_toContinuousLinearMap
      hW' (hW'.symm W') hw) ψ.1).symm ▸ hmem W.symm (hW.symm W) ψ⟩
    invFun := fun ψ ↦ ⟨Φ.symm ψ.1, (DFunLike.congr_fun
      (koopmanL2Equiv_toContinuousLinearMap hW' (hW'.symm W') hw) ψ.1).symm ▸ hmem W hW ψ⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add Φ _ _), norm_map' := fun _ ↦ Φ.norm_map _
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul Φ _ _)
    left_inv := fun _ ↦ Subtype.ext (Φ.left_inv _)
    right_inv := fun _ ↦ Subtype.ext (Φ.right_inv _) }

private lemma poissonZeroMeanOp_conj_apply {S T W : PhaseSpace ≃ᵐ PhaseSpace}
    (hS : MeasurePreserving S phaseVol phaseVol) (hT : MeasurePreserving T phaseVol phaseVol)
    (hW : MeasurePreserving W phaseVol phaseVol) (h : ∀ x, W (S x) = T (W x))
    (ψ : poissonZeroMeanSubspace) :
    poissonZeroMeanOp T hT (conjZeroMeanEquiv hW ψ) =
      conjZeroMeanEquiv hW (poissonZeroMeanOp S hS ψ) :=
  Subtype.ext (koopmanL2_conj_apply hS hT hW h ψ.1)

/-! ### 3. Poisson Cylinder Overlap and Cesàro Means -/

private lemma poissonLaw_count_eq_zero {E : Set PhaseSpace} (hE : MeasurableSet E)
    (hfin : phaseVol E < ⊤) : phaseVol.poissonLaw {θ : Measure PhaseSpace | θ E = 0} =
      ENNReal.ofReal (Real.exp (-(phaseVol E).toReal)) := by
  have hlaw := (isPoissonRandomMeasure_poissonLaw phaseVol).hasLaw hE hfin
  change phaseVol.poissonLaw
    ((fun ω : Measure PhaseSpace ↦ id ω E) ⁻¹' {(0 : ℝ≥0∞)}) = _
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton 0),
    hlaw.map_eq, Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0),
    show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)} = {0} by ext; simp,
    poissonMeasure_singleton]
  simp [show ((phaseVol E).toNNReal : ℝ) = (phaseVol E).toReal from rfl]

private lemma poissonAut_iterate_image_cylinder (e : PhaseSpace ≃ᵐ PhaseSpace)
    (he : MeasurePreserving e phaseVol phaseVol) {A : Set PhaseSpace} (hA : MeasurableSet A)
    (m : ℕ) : (poissonAut e he)^[m] '' {θ : Measure PhaseSpace | θ A = 0} =
      {θ : Measure PhaseSpace | θ ((e : PhaseSpace → PhaseSpace)^[m] '' A) = 0} := by
  rw [iterate_image_eq_preimage (poissonAut e he).symm_apply_apply
    (poissonAut e he).apply_symm_apply m]
  ext θ; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [poissonAut_symm_iterate_apply e he m θ, Measure.map_apply (e.symm.measurable.iterate m) hA,
    iterate_image_eq_preimage e.symm_apply_apply e.apply_symm_apply m A]

private lemma poissonLaw_cylinder_overlap_stage (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) {j : ℕ}
    (hj : j % 4 = 1 ∨ j % 4 = 2) {n : ℕ} (hn1 : blockStartIdx p_seq q_seq hp hq j < n)
    (hn2 : n ≤ blockEndIdx p_seq q_seq hp hq j) :
    let p := divergentParams p_seq q_seq hp hq; let S := poissonAut p.equiv p.measurePreserving
    let T := poissonAut (conjBaseEquiv p_seq q_seq hp hq)
      (measurePreserving_conjBaseEquiv p_seq q_seq hp hq)
    let C : Set (Measure PhaseSpace) := {θ | θ (p.floorSetIoi 0 0) = 0}
    phaseVol.poissonLaw.real ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C)) =
      if j % 4 = 1 then Real.exp (-2) else Real.exp (-1) := by
  intro p S T C; let A := p.floorSetIoi 0 0; have hAm := p.measurableSet_floorSetIoi 0 0
  have hmv (e : PhaseSpace ≃ᵐ PhaseSpace) (he : MeasurePreserving e phaseVol phaseVol) m :
      MeasurableSet ((e : PhaseSpace → PhaseSpace)^[m] '' A) ∧
        phaseVol ((e : PhaseSpace → PhaseSpace)^[m] '' A) = 1 := by
    rw [iterate_image_eq_preimage e.symm_apply_apply e.apply_symm_apply]
    exact ⟨(e.symm.measurable.iterate m) hAm, (((he.symm e).iterate m).measure_preimage
      hAm.nullMeasurableSet).trans (by simp [p.volume_floorSetIoi, p.floorLen_zero])⟩
  let E₁ := (p.equiv : PhaseSpace → PhaseSpace)^[p_seq n] '' A
  let E₂ := (conjBaseEquiv p_seq q_seq hp hq : PhaseSpace → PhaseSpace)^[q_seq n] '' A
  obtain ⟨hE₁m, hE₁v⟩ := hmv p.equiv p.measurePreserving (p_seq n)
  obtain ⟨hE₂m, hE₂v⟩ :=
    hmv _ (measurePreserving_conjBaseEquiv p_seq q_seq hp hq) (q_seq n)
  rw [show (S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C) = {θ | θ (E₁ ∪ E₂) = 0} by
    rw [poissonAut_iterate_image_cylinder p.equiv p.measurePreserving hAm,
      poissonAut_iterate_image_cylinder _ _ hAm]
    dsimp only [E₁, E₂, A]; ext θ; simp [measure_union_null_iff]]
  have hvol : phaseVol (E₁ ∪ E₂) = if j % 4 = 1 then 2 else 1 := by
    rcases hj with hj1 | hj2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj1 h, measure_union (conjBaseEquiv_image_odd
        p_seq q_seq hp hq hj1 hn1 hn2).2.symm hE₂m, hE₁v, hE₂v]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show E₁ ∪ E₂ = E₁ from by
        dsimp only [E₁, E₂]; rw [conjBaseEquiv_image_even p_seq q_seq hp hq hj2 hn1 hn2,
          union_self], hE₁v]
  rw [Measure.real,
    poissonLaw_count_eq_zero (hE₁m.union hE₂m) (hvol ▸ by split_ifs <;> norm_num), hvol]
  split_ifs <;> simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]

private lemma cesaro_block_tendsto (p_seq q_seq : ℕ → ℕ) (hp : HasDivergentDiffs p_seq)
    (hq : HasDivergentDiffs q_seq) (r : ℕ) (hr : r = 1 ∨ r = 2) :
    let p := divergentParams p_seq q_seq hp hq; let S := poissonAut p.equiv p.measurePreserving
    let T := poissonAut (conjBaseEquiv p_seq q_seq hp hq)
      (measurePreserving_conjBaseEquiv p_seq q_seq hp hq)
    let C : Set (Measure PhaseSpace) := {θ | θ (p.floorSetIoi 0 0) = 0}
    let N_sub : ℕ → ℕ := fun k ↦ blockEndIdx p_seq q_seq hp hq (4 * k + r)
    let L : ℝ := if r = 1 then Real.exp (-2) else Real.exp (-1)
    Tendsto N_sub atTop atTop ∧ Tendsto (fun k : ℕ ↦ (∑ n ∈ Finset.Icc 1 (N_sub k),
      phaseVol.poissonLaw.real ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C))) / (N_sub k : ℝ))
      atTop (𝓝 L) := by
  intro p S T C N_sub L
  let a n : ℝ := phaseVol.poissonLaw.real ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C))
  refine ⟨tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ le_trans (by omega)
    (blockEndIdx_ge_stage p_seq q_seq hp hq (by rcases hr with rfl | rfl <;> omega))⟩, ?_⟩
  have hL : 0 ≤ L ∧ L ≤ 1 := by dsimp only [L]; split_ifs <;>
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩
  have ha n : 0 ≤ a n ∧ a n ≤ 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
  have hdist (k : ℕ) : ‖(∑ n ∈ Finset.Icc 1 (N_sub k), a n) / (N_sub k : ℝ) - L‖ ≤
      1 / ((4 * k + r + 2 : ℕ) : ℝ) := by
    let j := 4 * k + r
    have hj : j % 4 = 1 ∨ j % 4 = 2 := by rcases hr with rfl | rfl <;> omega
    let n_j := blockStartIdx p_seq q_seq hp hq j; let N_j := blockEndIdx p_seq q_seq hp hq j
    have hlt := blockStartIdx_lt_blockEndIdx p_seq q_seq hp hq hj
    have hN_pos : (0 : ℝ) < N_j := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hlt)
    have hmod : (j % 4 = 1) ↔ (r = 1) := by dsimp only [j]; rcases hr with rfl | rfl <;> omega
    have hdiff : (∑ n ∈ Finset.Icc 1 N_j, a n) / (N_j : ℝ) - L =
        ((∑ n ∈ Finset.Icc 1 n_j, a n) - (n_j : ℝ) * L) / (N_j : ℝ) := by
      rw [show Finset.Icc 1 N_j = Finset.Icc 1 n_j ∪ Finset.Ioc n_j N_j by ext n; simp; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp at h1 h2; omega),
        Finset.sum_congr (s₂ := Finset.Ioc n_j N_j) (g := fun _ ↦ L) rfl fun n hn ↦ by
          rw [Finset.mem_Ioc] at hn; simpa only [a, L, hmod] using
            poissonLaw_cylinder_overlap_stage p_seq q_seq hp hq hj hn.1 hn.2,
        Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hlt.le, sub_mul]
      field_simp [hN_pos.ne']; ring
    have habs : |(∑ n ∈ Finset.Icc 1 n_j, a n) - (n_j : ℝ) * L| ≤ n_j := abs_le.mpr
      ⟨by linarith [Finset.sum_nonneg (s := Finset.Icc 1 n_j) fun n _ ↦ (ha n).1,
         mul_le_of_le_one_right (Nat.cast_nonneg n_j) hL.2],
       by have hsum := Finset.sum_le_card_nsmul (Finset.Icc 1 n_j) a 1 fun n _ ↦ (ha n).2
          simp only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at hsum
          linarith [hsum, mul_nonneg (Nat.cast_nonneg n_j) hL.1]⟩
    rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    exact (div_le_div_of_nonneg_right habs hN_pos.le).trans
      (blockStartIdx_div_blockEndIdx_le p_seq q_seq hp hq hj)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hdist
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun k ↦ show k ≤ 4 * k + r + 2 by omega) tendsto_id))))

/-- Cesàro averages along `N_odd k = blockEndIdx ... (4 * k + 1)` converge to `Real.exp (-2)`. -/
theorem divergentSetMeans_tendsto_odd (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) :
    let p := divergentParams p_seq q_seq hp hq; let S := poissonAut p.equiv p.measurePreserving
    let T := poissonAut (conjBaseEquiv p_seq q_seq hp hq)
      (measurePreserving_conjBaseEquiv p_seq q_seq hp hq)
    let C : Set (Measure PhaseSpace) := {θ | θ (p.floorSetIoi 0 0) = 0}
    let N_odd : ℕ → ℕ := fun k ↦ blockEndIdx p_seq q_seq hp hq (4 * k + 1)
    Tendsto N_odd atTop atTop ∧ Tendsto (fun k : ℕ ↦ (∑ n ∈ Finset.Icc 1 (N_odd k),
      phaseVol.poissonLaw.real ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C))) / (N_odd k : ℝ))
      atTop (𝓝 (Real.exp (-2))) := by
  simpa using cesaro_block_tendsto p_seq q_seq hp hq 1 (Or.inl rfl)

/-- Cesàro averages along `N_even k` converge to `Real.exp (-1)`. -/
theorem divergentSetMeans_tendsto_even (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) :
    let p := divergentParams p_seq q_seq hp hq; let S := poissonAut p.equiv p.measurePreserving
    let T := poissonAut (conjBaseEquiv p_seq q_seq hp hq)
      (measurePreserving_conjBaseEquiv p_seq q_seq hp hq)
    let C : Set (Measure PhaseSpace) := {θ | θ (p.floorSetIoi 0 0) = 0}
    let N_even : ℕ → ℕ := fun k ↦ blockEndIdx p_seq q_seq hp hq (4 * k + 2)
    Tendsto N_even atTop atTop ∧ Tendsto (fun k : ℕ ↦ (∑ n ∈ Finset.Icc 1 (N_even k),
      phaseVol.poissonLaw.real ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C))) / (N_even k : ℝ))
      atTop (𝓝 (Real.exp (-1))) := by
  simpa using cesaro_block_tendsto p_seq q_seq hp hq 2 (Or.inr rfl)

/-- The full Cesàro averages `(1 / N) ∑_{n=1}^N μ₀(S^{p(n)} C ∩ T^{q(n)} C)` diverge. -/
theorem not_tendsto_divergentSetMeans (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) :
    let p := divergentParams p_seq q_seq hp hq; let S := poissonAut p.equiv p.measurePreserving
    let T := poissonAut (conjBaseEquiv p_seq q_seq hp hq)
      (measurePreserving_conjBaseEquiv p_seq q_seq hp hq)
    let C : Set (Measure PhaseSpace) := {θ | θ (p.floorSetIoi 0 0) = 0}
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N,
      phaseVol.poissonLaw.real ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C))) / (N : ℝ))
      atTop (𝓝 L) := by
  intro p S T C ⟨L, hL⟩
  obtain ⟨hNo, hlo⟩ := divergentSetMeans_tendsto_odd p_seq q_seq hp hq
  obtain ⟨hNe, hle⟩ := divergentSetMeans_tendsto_even p_seq q_seq hp hq
  exact Real.exp_injective.ne (by norm_num : (-2 : ℝ) ≠ -1) ((tendsto_nhds_unique (hL.comp
    hNo) hlo).symm.trans (tendsto_nhds_unique (hL.comp hNe) hle))

/-! ### 4. Main Divergent Average Theorems -/

private def BaseSpectralOK (B : PhaseSpace ≃ᵐ PhaseSpace)
    (hB : MeasurePreserving B phaseVol phaseVol) : Prop :=
  let S := poissonAut B hB; let hS := measurePreserving_poissonAut B hB
  let hSi := measurePreserving_poissonAut B.symm (hB.symm B)
  let hae := poissonAut_comp_symm_ae B hB
  HasSimpleUnitarySpectrum (koopmanL2CLM S hS) (koopmanL2CLM_mem_unitary hS hSi hae) ∧
    (koopmanAnglePVM hS hSi hae).singularSubspace = ⊤ ∧
    HasSimpleUnitarySpectrum (poissonZeroMeanOp B hB) (poissonZeroMeanOp_mem_unitary B hB) ∧
    ((unitarySpectralPVM (poissonZeroMeanOp B hB) (poissonZeroMeanOp_mem_unitary B hB)).map
      circleArg measurable_circleArg).singularContinuousSubspace = ⊤

private lemma poissonAut_symm_spectral_transfer (B : PhaseSpace ≃ᵐ PhaseSpace)
    (hB : MeasurePreserving B phaseVol phaseVol) :
    BaseSpectralOK B hB → BaseSpectralOK B.symm (hB.symm B) := fun ⟨h1, h2, h3, h4⟩ ↦
  let hS := measurePreserving_poissonAut B hB
  let hS₁ := measurePreserving_poissonAut B.symm (hB.symm B)
  let hS₁i := measurePreserving_poissonAut B.symm.symm ((hB.symm B).symm B.symm)
  let hU' := unitary_star_transfer
    (koopmanL2CLM_mem_unitary hS hS₁ (poissonAut_comp_symm_ae B hB))
    (koopmanL2CLM_mem_unitary hS₁ hS₁i (poissonAut_comp_symm_ae _ _))
    (star_koopman_poissonAut B hB).symm
  let hV' := unitary_star_transfer (poissonZeroMeanOp_mem_unitary B hB)
    (poissonZeroMeanOp_mem_unitary _ _) (star_poissonZeroMeanOp_eq B hB).symm
  ⟨hU'.1 h1, hU'.2.1 h2, hV'.1 h3, hV'.2.2 h4⟩

/-- Section 3 (`main.tex` lines 43, 58, 63–67, 173–178): `T_base ∈ [S_base]`, zero-entropy
Poisson `S, T`, simple singular $L^2$ / continuous $L^2_0$ spectrum, divergent averages. -/
theorem exists_divergent_pq_averages_simple_singular_zeroEntropy (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) :
    ∃ (S_base T_base : PhaseSpace ≃ᵐ PhaseSpace)
      (hS_base : MeasurePreserving S_base phaseVol phaseVol)
      (hT_base : MeasurePreserving T_base phaseVol phaseVol) (C : Set (Measure PhaseSpace)),
      (∀ x, ∃ k : ℤ, T_base x = (S_base.toEquiv ^ k : Equiv.Perm PhaseSpace) x) ∧
      MeasurableSet C ∧ 0 < phaseVol.poissonLaw C ∧ phaseVol.poissonLaw C < 1 ∧
      let S := poissonAut S_base hS_base; let T := poissonAut T_base hT_base
      let hS_mp := measurePreserving_poissonAut S_base hS_base
      let hT_mp := measurePreserving_poissonAut T_base hT_base
      let hS_inv := measurePreserving_poissonAut S_base.symm (hS_base.symm S_base)
      let hT_inv := measurePreserving_poissonAut T_base.symm (hT_base.symm T_base)
      HasSimpleUnitarySpectrum (koopmanL2CLM S hS_mp) (koopmanL2CLM_mem_unitary hS_mp hS_inv
          (Eventually.of_forall S.apply_symm_apply)) ∧
        HasSimpleUnitarySpectrum (koopmanL2CLM T hT_mp) (koopmanL2CLM_mem_unitary hT_mp hT_inv
          (Eventually.of_forall T.apply_symm_apply)) ∧
        (koopmanAnglePVM hS_mp hS_inv
          (Eventually.of_forall S.apply_symm_apply)).singularSubspace = ⊤ ∧
        (koopmanAnglePVM hT_mp hT_inv
          (Eventually.of_forall T.apply_symm_apply)).singularSubspace = ⊤ ∧
        HasSimpleUnitarySpectrum (poissonZeroMeanOp S_base hS_base)
          (poissonZeroMeanOp_mem_unitary S_base hS_base) ∧
        HasSimpleUnitarySpectrum (poissonZeroMeanOp T_base hT_base)
          (poissonZeroMeanOp_mem_unitary T_base hT_base) ∧
        ((unitarySpectralPVM (poissonZeroMeanOp S_base hS_base)
          (poissonZeroMeanOp_mem_unitary S_base hS_base)).map circleArg
          measurable_circleArg).singularContinuousSubspace = ⊤ ∧
        ((unitarySpectralPVM (poissonZeroMeanOp T_base hT_base)
          (poissonZeroMeanOp_mem_unitary T_base hT_base)).map circleArg
          measurable_circleArg).singularContinuousSubspace = ⊤ ∧
        kolmogorovSinaiEntropy S phaseVol.poissonLaw = 0 ∧
        kolmogorovSinaiEntropy T phaseVol.poissonLaw = 0 ∧
        (¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N,
          phaseVol.poissonLaw.real ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C))) / (N : ℝ))
          atTop (𝓝 L)) ∧
        (∃ N_odd N_even : ℕ → ℕ,
          Tendsto N_odd atTop atTop ∧ Tendsto N_even atTop atTop ∧
          Tendsto (fun k : ℕ ↦ (∑ n ∈ Finset.Icc 1 (N_odd k), phaseVol.poissonLaw.real
            ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C))) / (N_odd k : ℝ))
            atTop (𝓝 (Real.exp (-2))) ∧
          Tendsto (fun k : ℕ ↦ (∑ n ∈ Finset.Icc 1 (N_even k), phaseVol.poissonLaw.real
            ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C))) / (N_even k : ℝ))
            atTop (𝓝 (Real.exp (-1)))) := by
  let p := divergentParams p_seq q_seq hp hq; let Sb := p.equiv; let hSb := p.measurePreserving
  let Tb := conjBaseEquiv p_seq q_seq hp hq; let Wb := conjPermEquiv p_seq q_seq hp hq
  let hTb := measurePreserving_conjBaseEquiv p_seq q_seq hp hq
  let hWb := measurePreserving_conjPermEquiv p_seq q_seq hp hq
  let C : Set (Measure PhaseSpace) := {θ | θ (p.floorSetIoi 0 0) = 0}
  have hC_eq : phaseVol.poissonLaw C = ENNReal.ofReal (Real.exp (-1)) := by
    simpa [p.volume_floorSetIoi, p.floorLen_zero] using poissonLaw_count_eq_zero
      (p.measurableSet_floorSetIoi 0 0) (p.volume_floorSetIoi 0 0 ▸ ENNReal.ofReal_lt_top)
  refine ⟨Sb, Tb, hSb, hTb, C, conjBaseEquiv_mem_fullGroup p_seq q_seq hp hq,
    Measure.measurable_coe (p.measurableSet_floorSetIoi 0 0) (measurableSet_singleton 0),
    hC_eq ▸ ENNReal.ofReal_pos.mpr (Real.exp_pos (-1)),
    by rw [hC_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
       exact Real.exp_lt_one_iff.mpr (by norm_num), ?_⟩
  intro S T hS_mp hT_mp hS_inv hT_inv
  have hS_ae := poissonAut_comp_symm_ae Sb hSb; have hT_ae := poissonAut_comp_symm_ae Tb hTb
  have hsemi x : Wb (Sb x) = Tb (Wb x) := by simp [Tb, Sb, Wb, p, conjBaseEquiv_apply]
  have hbh := divergentParams_hasBinaryHalfStages p_seq q_seq hp hq
  have hkt := divergentParams_hasAllKatokStages p_seq q_seq hp hq
  have hS_simp := hasSimpleUnitarySpectrum_poissonAut p hbh hkt
  have hS_sing := poissonAut_singularSubspace_eq_top p hbh
  have hS0_simp := hasSimpleUnitarySpectrum_poissonZeroMeanOp p hbh hkt
  have hS0_sc := poissonZeroMeanOp_singularContinuousSubspace_eq_top p hbh
  let Φ := conjFullEquiv hWb; let Φ₀ := conjZeroMeanEquiv hWb
  have hL2 := koopmanL2_conj_apply hSb hTb hWb hsemi
  have h0 := poissonZeroMeanOp_conj_apply hSb hTb hWb hsemi
  have hS_ent := kolmogorovSinaiEntropy_poissonAut_eq_zero p
  obtain ⟨hNo, hlo⟩ := divergentSetMeans_tendsto_odd p_seq q_seq hp hq
  obtain ⟨hNe, hle⟩ := divergentSetMeans_tendsto_even p_seq q_seq hp hq
  let P₀ := (unitarySpectralPVM (poissonZeroMeanOp Sb hSb)
    (poissonZeroMeanOp_mem_unitary Sb hSb)).map circleArg measurable_circleArg
  refine ⟨hS_simp, hasSimpleUnitarySpectrum_conj _ _ _ _ Φ hL2 hS_simp, hS_sing,
    singularSubspace_eq_top_of_diag_eq (koopmanAnglePVM hS_mp hS_inv hS_ae)
      (koopmanAnglePVM hT_mp hT_inv hT_ae) Φ (fun ψ ↦ by
        simp only [koopmanAnglePVM_diag, koopmanAngleMeasure_def, koopmanScalarMeasure_def,
          koopmanSpectralPVM_def]
        exact congrArg (Measure.map circleArg) (unitarySpectralPVM_diag_conj _ _ _ _ Φ hL2 ψ))
      ((koopmanAnglePVM hS_mp hS_inv hS_ae).orthogonal_singularSubspace ▸ hS_sing ▸
        Submodule.top_orthogonal_eq_bot),
    hS0_simp, hasSimpleUnitarySpectrum_conj _ _ _ _ Φ₀ h0 hS0_simp, hS0_sc,
    singularContinuousSubspace_eq_top_of_diag_eq P₀ _ Φ₀ (fun ψ ↦ by
      rw [ProjValMeasure.map_diag, ProjValMeasure.map_diag]
      exact congrArg (Measure.map circleArg) (unitarySpectralPVM_diag_conj _ _ _ _ Φ₀ h0 ψ))
      (poissonZeroMeanOp_continuousSubspace_eq_top p)
      (P₀.orthogonal_singularSubspace ▸ (inf_eq_top_iff.mp
        (P₀.singularContinuousSubspace_def ▸ hS0_sc)).2 ▸ Submodule.top_orthogonal_eq_bot),
    hS_ent, hS_ent ▸ (hS_mp.kolmogorovSinaiEntropy_congr_equiv hT_mp
      (measurePreserving_poissonAut Wb hWb) (poissonAut_semiconj_of_base hSb hTb hWb hsemi)).symm,
    not_tendsto_divergentSetMeans p_seq q_seq hp hq, ⟨_, _, hNo, hNe, hlo, hle⟩⟩

/-- Abstract $L^2 / L^\infty$ Koopman formulation (`main.tex` lines 37–43) for `S₁ = S.symm`,
`T₁ = T.symm`, and `f = 1_C ∈ L^∞ ∩ L^2`. -/
theorem exists_divergent_pq_averages_L2 (p_seq q_seq : ℕ → ℕ)
    (hp : HasDivergentDiffs p_seq) (hq : HasDivergentDiffs q_seq) :
    ∃ (S₁_base T₁_base : PhaseSpace ≃ᵐ PhaseSpace)
      (hS₁_base : MeasurePreserving S₁_base phaseVol phaseVol)
      (hT₁_base : MeasurePreserving T₁_base phaseVol phaseVol)
      (f : Lp ℂ 2 phaseVol.poissonLaw),
      (∀ x, ∃ k : ℤ, T₁_base x = (S₁_base.toEquiv ^ k : Equiv.Perm PhaseSpace) x) ∧
      f ≠ 0 ∧ MemLp (⇑f) ⊤ phaseVol.poissonLaw ∧
      let S₁ := poissonAut S₁_base hS₁_base; let T₁ := poissonAut T₁_base hT₁_base
      let hS₁_mp := measurePreserving_poissonAut S₁_base hS₁_base
      let hT₁_mp := measurePreserving_poissonAut T₁_base hT₁_base
      let hS₁_inv := measurePreserving_poissonAut S₁_base.symm (hS₁_base.symm S₁_base)
      let hT₁_inv := measurePreserving_poissonAut T₁_base.symm (hT₁_base.symm T₁_base)
      HasSimpleUnitarySpectrum (koopmanL2CLM S₁ hS₁_mp) (koopmanL2CLM_mem_unitary hS₁_mp
          hS₁_inv (Eventually.of_forall S₁.apply_symm_apply)) ∧
        HasSimpleUnitarySpectrum (koopmanL2CLM T₁ hT₁_mp) (koopmanL2CLM_mem_unitary hT₁_mp
          hT₁_inv (Eventually.of_forall T₁.apply_symm_apply)) ∧
        (koopmanAnglePVM hS₁_mp hS₁_inv
          (Eventually.of_forall S₁.apply_symm_apply)).singularSubspace = ⊤ ∧
        (koopmanAnglePVM hT₁_mp hT₁_inv
          (Eventually.of_forall T₁.apply_symm_apply)).singularSubspace = ⊤ ∧
        HasSimpleUnitarySpectrum (poissonZeroMeanOp S₁_base hS₁_base)
          (poissonZeroMeanOp_mem_unitary S₁_base hS₁_base) ∧
        HasSimpleUnitarySpectrum (poissonZeroMeanOp T₁_base hT₁_base)
          (poissonZeroMeanOp_mem_unitary T₁_base hT₁_base) ∧
        ((unitarySpectralPVM (poissonZeroMeanOp S₁_base hS₁_base)
          (poissonZeroMeanOp_mem_unitary S₁_base hS₁_base)).map circleArg
          measurable_circleArg).singularContinuousSubspace = ⊤ ∧
        ((unitarySpectralPVM (poissonZeroMeanOp T₁_base hT₁_base)
          (poissonZeroMeanOp_mem_unitary T₁_base hT₁_base)).map circleArg
          measurable_circleArg).singularContinuousSubspace = ⊤ ∧
        kolmogorovSinaiEntropy S₁ phaseVol.poissonLaw = 0 ∧
        kolmogorovSinaiEntropy T₁ phaseVol.poissonLaw = 0 ∧
        ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N,
          ∫ θ, (((koopmanL2CLM S₁ hS₁_mp ^ p_seq n) f : Measure PhaseSpace → ℂ) θ) *
            (((koopmanL2CLM T₁ hT₁_mp ^ q_seq n) f : Measure PhaseSpace → ℂ) θ)
            ∂phaseVol.poissonLaw) / (N : ℂ)) atTop (𝓝 L) := by
  obtain ⟨Sb, Tb, hSb, hTb, C, hfull, hCm, hC_pos, _, hS_simp, hT_simp, hS_sing, hT_sing,
    hS0_simp, hT0_simp, hS0_sc, hT0_sc, hS_ent, hT_ent, hdiv, _⟩ :=
    exists_divergent_pq_averages_simple_singular_zeroEntropy p_seq q_seq hp hq
  let S := poissonAut Sb hSb; let T := poissonAut Tb hTb
  let f : Lp ℂ 2 phaseVol.poissonLaw := indicatorConstLp 2 hCm (measure_ne_top _ C) 1
  have hf_ae : (⇑f : Measure PhaseSpace → ℂ) =ᵐ[phaseVol.poissonLaw]
      C.indicator fun _ ↦ 1 := indicatorConstLp_coeFn
  have hf_ne : f ≠ 0 := fun h0 ↦ hC_pos.ne' (measure_mono_null (fun θ hθ ↦ by simp [hθ])
    (ae_iff.mp (hf_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 _))))
  have hf_linf : MemLp (⇑f) ⊤ _ := MemLp.of_bound (Lp.aestronglyMeasurable f) 1
    (hf_ae.mono fun θ hθ ↦ by rw [hθ]; by_cases hmem : θ ∈ C <;> simp [hmem])
  have hfull_grp x : ∃ k : ℤ, Tb.symm x = (Sb.symm.toEquiv ^ k : Equiv.Perm PhaseSpace) x :=
    let ⟨k, hk⟩ := hfull (Tb.symm x)
    ⟨k, by change _ = ((Sb.toEquiv : Equiv.Perm _)⁻¹ ^ k) x; rw [inv_zpow]
           exact (Equiv.eq_symm_apply _).mpr (by simpa using hk.symm)⟩
  refine ⟨Sb.symm, Tb.symm, hSb.symm Sb, hTb.symm Tb, f, hfull_grp, hf_ne, hf_linf, ?_⟩
  intro S₁ T₁ hS₁_mp hT₁_mp _ _
  have hS₁ := poissonAut_symm_spectral_transfer Sb hSb ⟨hS_simp, hS_sing, hS0_simp, hS0_sc⟩
  have hT₁ := poissonAut_symm_spectral_transfer Tb hTb ⟨hT_simp, hT_sing, hT0_simp, hT0_sc⟩
  have hint_eq n : (∫ θ, (((koopmanL2CLM S₁ hS₁_mp ^ p_seq n) f : _ → ℂ) θ) *
      (((koopmanL2CLM T₁ hT₁_mp ^ q_seq n) f : _ → ℂ) θ) ∂phaseVol.poissonLaw) =
      ((phaseVol.poissonLaw.real ((S^[p_seq n] '' C) ∩ (T^[q_seq n] '' C)) : ℝ) : ℂ) := by
    have hS_img := iterate_image_eq_preimage S.symm_apply_apply S.apply_symm_apply (p_seq n) C
    have hT_img := iterate_image_eq_preimage T.symm_apply_apply T.apply_symm_apply (q_seq n) C
    rw [← mul_one ((phaseVol.poissonLaw.real _ : ℝ) : ℂ), ← Complex.real_smul,
      ← setIntegral_const, ← integral_indicator (hS_img ▸ hT_img ▸
        ((S₁.measurable.iterate _) hCm).inter ((T₁.measurable.iterate _) hCm))]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_koopmanL2CLM_pow S₁ hS₁_mp (p_seq n) f,
      coeFn_koopmanL2CLM_pow T₁ hT₁_mp (q_seq n) f,
      (hS₁_mp.iterate (p_seq n)).quasiMeasurePreserving.ae_eq_comp hf_ae,
      (hT₁_mp.iterate (q_seq n)).quasiMeasurePreserving.ae_eq_comp hf_ae] with θ h1 h2 h3 h4
    rw [h1, h2, h3, h4, Function.comp_apply, Function.comp_apply, poissonAut_iterate_apply,
      poissonAut_iterate_apply, ← poissonAut_symm_iterate_apply Sb hSb,
      ← poissonAut_symm_iterate_apply Tb hTb, hS_img, hT_img]
    by_cases hs : S.symm^[p_seq n] θ ∈ C <;> by_cases ht : T.symm^[q_seq n] θ ∈ C <;>
      simp [S, T, hs, ht]
  refine ⟨hS₁.1, hT₁.1, hS₁.2.1, hT₁.2.1, hS₁.2.2.1, hT₁.2.2.1, hS₁.2.2.2,
    hT₁.2.2.2, (kolmogorovSinaiEntropy_symm S (measurePreserving_poissonAut _ _)).trans hS_ent,
    (kolmogorovSinaiEntropy_symm T (measurePreserving_poissonAut _ _)).trans hT_ent,
    fun ⟨L, hL⟩ ↦ hdiv ⟨L.re,
      (Complex.continuous_re.continuousAt.tendsto.comp hL).congr fun N ↦ by
        simp only [Function.comp_apply, hint_eq, ← Complex.ofReal_sum,
          ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]; rfl⟩⟩

/-- Specialization to `(n ^ 2, n ^ 3)` (`main.tex` line 42, Frantzikinakis–Host question). -/
theorem frantzikinakis_host_n2_n3_divergent :
    ∃ (S₁_base T₁_base : PhaseSpace ≃ᵐ PhaseSpace)
      (hS₁_base : MeasurePreserving S₁_base phaseVol phaseVol)
      (hT₁_base : MeasurePreserving T₁_base phaseVol phaseVol)
      (f : Lp ℂ 2 phaseVol.poissonLaw),
      (∀ x, ∃ k : ℤ, T₁_base x = (S₁_base.toEquiv ^ k : Equiv.Perm PhaseSpace) x) ∧
      f ≠ 0 ∧ MemLp (⇑f) ⊤ phaseVol.poissonLaw ∧
      let S₁ := poissonAut S₁_base hS₁_base; let T₁ := poissonAut T₁_base hT₁_base
      let hS₁_mp := measurePreserving_poissonAut S₁_base hS₁_base
      let hT₁_mp := measurePreserving_poissonAut T₁_base hT₁_base
      let hS₁_inv := measurePreserving_poissonAut S₁_base.symm (hS₁_base.symm S₁_base)
      let hT₁_inv := measurePreserving_poissonAut T₁_base.symm (hT₁_base.symm T₁_base)
      HasSimpleUnitarySpectrum (koopmanL2CLM S₁ hS₁_mp) (koopmanL2CLM_mem_unitary hS₁_mp
          hS₁_inv (Eventually.of_forall S₁.apply_symm_apply)) ∧
        HasSimpleUnitarySpectrum (koopmanL2CLM T₁ hT₁_mp) (koopmanL2CLM_mem_unitary hT₁_mp
          hT₁_inv (Eventually.of_forall T₁.apply_symm_apply)) ∧
        (koopmanAnglePVM hS₁_mp hS₁_inv
          (Eventually.of_forall S₁.apply_symm_apply)).singularSubspace = ⊤ ∧
        (koopmanAnglePVM hT₁_mp hT₁_inv
          (Eventually.of_forall T₁.apply_symm_apply)).singularSubspace = ⊤ ∧
        HasSimpleUnitarySpectrum (poissonZeroMeanOp S₁_base hS₁_base)
          (poissonZeroMeanOp_mem_unitary S₁_base hS₁_base) ∧
        HasSimpleUnitarySpectrum (poissonZeroMeanOp T₁_base hT₁_base)
          (poissonZeroMeanOp_mem_unitary T₁_base hT₁_base) ∧
        ((unitarySpectralPVM (poissonZeroMeanOp S₁_base hS₁_base)
          (poissonZeroMeanOp_mem_unitary S₁_base hS₁_base)).map circleArg
          measurable_circleArg).singularContinuousSubspace = ⊤ ∧
        ((unitarySpectralPVM (poissonZeroMeanOp T₁_base hT₁_base)
          (poissonZeroMeanOp_mem_unitary T₁_base hT₁_base)).map circleArg
          measurable_circleArg).singularContinuousSubspace = ⊤ ∧
        kolmogorovSinaiEntropy S₁ phaseVol.poissonLaw = 0 ∧
        kolmogorovSinaiEntropy T₁ phaseVol.poissonLaw = 0 ∧
        ¬ ∃ L : ℂ, Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N,
          ∫ θ, (((koopmanL2CLM S₁ hS₁_mp ^ (n ^ 2)) f : Measure PhaseSpace → ℂ) θ) *
            (((koopmanL2CLM T₁ hT₁_mp ^ (n ^ 3)) f : Measure PhaseSpace → ℂ) θ)
            ∂phaseVol.poissonLaw) / (N : ℂ)) atTop (𝓝 L) := by
  refine exists_divergent_pq_averages_L2 (fun n ↦ n ^ 2) (fun n ↦ n ^ 3) ?_ ?_ <;> (
    rw [hasDivergentDiffs_iff, tendsto_atTop_atTop]
    refine fun b ↦ ⟨b.toNat, fun n hn ↦ ?_⟩
    push_cast; have := le_trans (Int.self_le_toNat b) (Int.ofNat_le.mpr hn)
    nlinarith [sq_nonneg (n : ℤ)])

end Papers.arxiv_2410_11787

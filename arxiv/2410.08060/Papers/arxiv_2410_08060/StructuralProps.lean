module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Sadr, Peyman Mohajerin Esfahani,
   Hossein Gorji, "Optimal Transportation by Orthogonal Coupling Dynamics", arXiv:2410.08060,
   https://arxiv.org/abs/2410.08060, DOI: https://doi.org/10.1137/25m1734555. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08060.CondExp
public import Papers.arxiv_2410_08060.Defs
public import Papers.arxiv_2410_08060.MeasureTest
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# General Structural Properties of Orthogonal Coupling Dynamics

This module formalizes the structural theorems from Sections 2–3 of
Mohsen Sadr, Peyman Mohajerin Esfahani, and Hossein Gorji,
*Optimal Transportation by Orthogonal Coupling Dynamics* (`arXiv:2410.08060`):

* Proposition 2.1 (`prop_marg_pres`, `ocd_marg_pres`): marginal preservation for general
  marginal-preserving dynamics and for OCD solutions.
* Proposition 2.2 (`prop_pos_deriv`, `prop_pos`, `prop_pos_antitone`,
  `prop_pos_deriv_eq_zero_iff`): exact cost dissipation formula, monotonic decay of expected
  transport cost, and stationarity characterization.
* Proposition 2.3 (`perturbedCoupling`, `isCoupling_perturbedCoupling`,
  `costFunctional_perturbedCoupling_lt`, `prop_sub_opt`): instability of sub-optimal couplings
  under convex perturbations toward an optimal coupling.
* Theorem 2.4 (`theorem_vlasov_weak`, `theorem_vlasov_continuityEquation`): weak Vlasov /
  continuity equation formulation of OCD (with the repaired drift sign) both in density form
  and via `TauCeti.IsContinuityEquation`.
* Proposition 2.5 (`crossCorr_zero_of_prod`, `prop_spd_deriv`, `prop_spd`): symmetry and positive
  semidefiniteness of the centered cross-correlation matrix `J_t` for `L²`-OCD initialized from
  an independent coupling.
* Theorem 2.6 (`theorem_sharp_descent_deriv`, `sharpDescentObj`, `sharpDescentObj_eq_half_sub`,
  `theorem_sharp_descent`): variational steepest-descent characterization of `L²`-OCD velocities
  on `Tan_{p,2} Π(μ, ν)`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08060

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace Matrix

/-! ### Internal Helpers -/

private lemma continuous_grad_aux {n : ℕ} {g : E n → ℝ} (hg : ContDiff ℝ 1 g) :
    Continuous (grad g) := by
  have heq : grad g = fun x => (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ g x) := by
    funext x
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    ext u
    simp
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)

private lemma continuous_gradX_aux {n : ℕ} {h : E n × E n → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (gradX h) := by
  have hf : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have heq : gradX h = fun z =>
      (InnerProductSpace.toDual ℝ (E n)).symm
        ((fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ (E n) (E n))) := by
    funext z
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    ext u
    simp only [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      inner_gradX, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    have h1 : HasFDerivAt (fun x : E n => (x, z.2))
        (ContinuousLinearMap.inl ℝ (E n) (E n)) z.1 :=
      (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hcomp := (hh.differentiable one_ne_zero z).hasFDerivAt.comp z.1 h1
    exact congrArg (fun L => L u) hcomp.fderiv
  rw [heq]
  have hcomp_cont : Continuous (fun z =>
      (fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ (E n) (E n))) :=
    (((ContinuousLinearMap.compL ℝ (E n) (E n × E n) ℝ).flip
      (ContinuousLinearMap.inl ℝ (E n) (E n))).continuous).comp hf
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hcomp_cont

private lemma continuous_gradY_aux {n : ℕ} {h : E n × E n → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (gradY h) := by
  have hf : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have heq : gradY h = fun z =>
      (InnerProductSpace.toDual ℝ (E n)).symm
        ((fderiv ℝ h z).comp (ContinuousLinearMap.inr ℝ (E n) (E n))) := by
    funext z
    apply (InnerProductSpace.toDual ℝ (E n)).injective
    ext w
    simp only [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      inner_gradY, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    have h2 : HasFDerivAt (fun y : E n => (z.1, y))
        (ContinuousLinearMap.inr ℝ (E n) (E n)) z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hcomp := (hh.differentiable one_ne_zero z).hasFDerivAt.comp z.2 h2
    exact congrArg (fun L => L w) hcomp.fderiv
  rw [heq]
  have hcomp_cont : Continuous (fun z =>
      (fderiv ℝ h z).comp (ContinuousLinearMap.inr ℝ (E n) (E n))) :=
    (((ContinuousLinearMap.compL ℝ (E n) (E n × E n) ℝ).flip
      (ContinuousLinearMap.inr ℝ (E n) (E n))).continuous).comp hf
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp hcomp_cont

private lemma hasCompactSupport_grad_aux {n : ℕ} {g : E n → ℝ} (hgc : HasCompactSupport g) :
    HasCompactSupport (grad g) := by
  refine HasCompactSupport.of_support_subset_isCompact hgc fun x hx => ?_
  by_contra hnot
  rw [notMem_tsupport_iff_eventuallyEq] at hnot
  have hf0 : fderiv ℝ g x = 0 := by rw [hnot.fderiv_eq]; simp
  apply hx
  apply (InnerProductSpace.toDual ℝ (E n)).injective
  ext u
  simp [hf0]

private lemma isProbabilityMeasure_jointLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (jointLaw P X Y t) := by
  have hZ : Measurable fun ω => (X t ω, Y t ω) :=
    (hreg.measurable_X t ht).prodMk (hreg.measurable_Y t ht)
  rw [jointLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance

private lemma memLp_fst_jointLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (Prod.fst : E n × E n → E n) 2 (jointLaw P X Y t) := by
  have hZ : Measurable fun ω => (X t ω, Y t ω) :=
    (hreg.measurable_X t ht).prodMk (hreg.measurable_Y t ht)
  rw [jointLaw_def]
  exact (memLp_map_measure_iff continuous_fst.aestronglyMeasurable hZ.aemeasurable).mpr
    (hreg.memLp_X t ht)

private lemma memLp_snd_jointLaw {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (Prod.snd : E n × E n → E n) 2 (jointLaw P X Y t) := by
  have hZ : Measurable fun ω => (X t ω, Y t ω) :=
    (hreg.measurable_X t ht).prodMk (hreg.measurable_Y t ht)
  rw [jointLaw_def]
  exact (memLp_map_measure_iff continuous_snd.aestronglyMeasurable hZ.aemeasurable).mpr
    (hreg.memLp_Y t ht)

private lemma memLp_gradX_of_reg_aux {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (gradX c) 2 (jointLaw P X Y t) := by
  have : IsProbabilityMeasure (jointLaw P X Y t) := isProbabilityMeasure_jointLaw hreg ht
  have hfst : MemLp (Prod.fst : E n × E n → E n) 2 (jointLaw P X Y t) :=
    memLp_fst_jointLaw hreg ht
  have hsnd : MemLp (Prod.snd : E n × E n → E n) 2 (jointLaw P X Y t) :=
    memLp_snd_jointLaw hreg ht
  rcases hreg.grad_linear_growth with ⟨C, _, hgrowth⟩
  have hdom : MemLp (fun z : E n × E n => C * (1 + ‖z.1‖ + ‖z.2‖)) 2 (jointLaw P X Y t) :=
    (((memLp_const (1 : ℝ)).add hfst.norm).add hsnd.norm).const_mul C
  refine hdom.mono' (continuous_gradX_aux hreg.contDiff_c).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hz := hgrowth z
  linarith [norm_nonneg (gradY c z)]

private lemma memLp_gradY_of_reg_aux {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (gradY c) 2 (jointLaw P X Y t) := by
  have : IsProbabilityMeasure (jointLaw P X Y t) := isProbabilityMeasure_jointLaw hreg ht
  have hfst : MemLp (Prod.fst : E n × E n → E n) 2 (jointLaw P X Y t) :=
    memLp_fst_jointLaw hreg ht
  have hsnd : MemLp (Prod.snd : E n × E n → E n) 2 (jointLaw P X Y t) :=
    memLp_snd_jointLaw hreg ht
  rcases hreg.grad_linear_growth with ⟨C, _, hgrowth⟩
  have hdom : MemLp (fun z : E n × E n => C * (1 + ‖z.1‖ + ‖z.2‖)) 2 (jointLaw P X Y t) :=
    (((memLp_const (1 : ℝ)).add hfst.norm).add hsnd.norm).const_mul C
  refine hdom.mono' (continuous_gradY_aux hreg.contDiff_c).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hz := hgrowth z
  linarith [norm_nonneg (gradX c z)]

private lemma integrable_inner_of_memLp_aux {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : Ω → F} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω => ⟪f ω, g ω⟫_ℝ) P := by
  refine (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f ω) (g ω)

private lemma costFunctional_jointLaw_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hreg : ODERegularity P X Y v₁ v₂ c) {s : ℝ} (hs : 0 ≤ s) :
    costFunctional c (jointLaw P X Y s) = ∫ ω, c (X s ω, Y s ω) ∂P := by
  have hZ : Measurable fun ω => (X s ω, Y s ω) :=
    (hreg.measurable_X s hs).prodMk (hreg.measurable_Y s hs)
  rw [costFunctional_def, jointLaw_def]
  exact integral_map hZ.aemeasurable hreg.contDiff_c.continuous.aestronglyMeasurable

private lemma const_on_Ici_of_deriv_eq_zero {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt f 0 t) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 0 := by
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    exact fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff fun s hs => by
      rw [interior_Ici] at hs
      rw [(hderiv s hs).deriv]
  have hanti : AntitoneOn f (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff fun s hs => by
      rw [interior_Ici] at hs
      rw [(hderiv s hs).deriv]
  exact le_antisymm (hanti Set.self_mem_Ici ht ht) (hmono Set.self_mem_Ici ht ht)

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {t : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have ha' : ContinuousOn (f a) t := hf a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, ContinuousOn (f i) t := fun i hi =>
      hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq]
    exact ha'.add (ih hs')

/-! ### Proposition 2.1: Marginal Preservation -/

/-- General marginal-preserving ODE solutions keep both marginals fixed for all `t ≥ 0`
(Proposition 2.1). -/
theorem prop_marg_pres {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hsol : IsGenODESolution P μ ν X Y v₁ v₂ c) :
    ∀ t ≥ 0, TauCeti.IsCoupling (jointLaw P X Y t) μ ν := by
  intro t ht
  have hZ0 : Measurable fun ω => (X 0 ω, Y 0 ω) :=
    (hsol.reg.measurable_X 0 le_rfl).prodMk (hsol.reg.measurable_Y 0 le_rfl)
  have hZt : Measurable fun ω => (X t ω, Y t ω) :=
    (hsol.reg.measurable_X t ht).prodMk (hsol.reg.measurable_Y t ht)
  have hμ0 : P.map (X 0) = μ := by
    have h := hsol.init_coupling.fst_eq
    rw [jointLaw_def, Measure.fst, Measure.map_map measurable_fst hZ0] at h
    exact h
  have hν0 : P.map (Y 0) = ν := by
    have h := hsol.init_coupling.snd_eq
    rw [jointLaw_def, Measure.snd, Measure.map_map measurable_snd hZ0] at h
    exact h
  have hPXt : IsProbabilityMeasure (P.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hsol.reg.measurable_X t ht).aemeasurable).mpr
      inferInstance
  have hPX0 : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hsol.reg.measurable_X 0 le_rfl).aemeasurable).mpr
      inferInstance
  have hPYt : IsProbabilityMeasure (P.map (Y t)) :=
    (Measure.isProbabilityMeasure_map_iff (hsol.reg.measurable_Y t ht).aemeasurable).mpr
      inferInstance
  have hPY0 : IsProbabilityMeasure (P.map (Y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hsol.reg.measurable_Y 0 le_rfl).aemeasurable).mpr
      inferInstance
  have hfst : P.map (X t) = μ := by
    rw [← hμ0]
    refine measure_ext_of_integral_contDiff_eq fun g hg hgc => ?_
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    rw [integral_map (hsol.reg.measurable_X t ht).aemeasurable hg.continuous.aestronglyMeasurable,
      integral_map (hsol.reg.measurable_X 0 le_rfl).aemeasurable hg.continuous.aestronglyMeasurable]
    refine const_on_Ici_of_deriv_eq_zero (continuousOn_integral_comp_X hsol.reg hg1 hgc)
      (fun s hs => ?_) ht
    have hderiv := hasDerivAt_integral_comp_X hsol.reg hg1 hgc hs
    have hzero : ∫ ω, ⟪grad g (X s ω), v₁ s (X s ω, Y s ω)⟫_ℝ ∂P = 0 := by
      have hZs : Measurable fun ω => (X s ω, Y s ω) :=
        (hsol.reg.measurable_X s hs.le).prodMk (hsol.reg.measurable_Y s hs.le)
      have : IsProbabilityMeasure (jointLaw P X Y s) :=
        isProbabilityMeasure_jointLaw hsol.reg hs.le
      have hG_cont : Continuous (grad g) := continuous_grad_aux hg1
      have hG_cs : HasCompactSupport (grad g) := hasCompactSupport_grad_aux hgc
      obtain ⟨M, hM⟩ := hG_cont.bounded_above_of_compact_support hG_cs
      have hG_sm : StronglyMeasurable[sigmaGen (X s)] (fun ω => grad g (X s ω)) :=
        hG_cont.stronglyMeasurable.comp_measurable (comap_measurable (X s))
      have hG_lp : MemLp (fun ω => grad g (X s ω)) 2 P :=
        MemLp.of_bound
          (hG_cont.measurable.comp (hsol.reg.measurable_X s hs.le)).aestronglyMeasurable
          M (Filter.Eventually.of_forall fun ω => hM (X s ω))
      have hv1_map : MemLp (v₁ s) 2 (P.map fun ω => (X s ω, Y s ω)) := by
        simpa only [jointLaw_def] using hsol.reg.memLp_v₁ s hs.le
      have hA_lp : MemLp (fun ω => v₁ s (X s ω, Y s ω)) 2 P :=
        (memLp_map_measure_iff hv1_map.aestronglyMeasurable hZs.aemeasurable).mp hv1_map
      have horth := integral_inner_condExp_of_stronglyMeasurable
        (hsol.reg.measurable_X s hs.le).comap_le hG_sm hG_lp hA_lp
      rw [horth]
      have hcond := condExp_comp_prodMk_ae_eq_projX (hsol.reg.measurable_X s hs.le)
        (hsol.reg.measurable_Y s hs.le) (hv1_map.integrable one_le_two)
      have hproj0 : projX (jointLaw P X Y s) (v₁ s) =ᵐ[jointLaw P X Y s] 0 :=
        (inTanSpace2_iff _ _ _).mp (hsol.in_tanSpace2 s hs.le) |>.2.2.1
      have hproj0_P :
          (fun ω => projX (P.map fun ω => (X s ω, Y s ω)) (v₁ s) (X s ω, Y s ω)) =ᵐ[P] 0 := by
        rw [jointLaw_def] at hproj0
        exact ae_of_ae_map hZs.aemeasurable hproj0
      have hcond0 : P[fun ω => v₁ s (X s ω, Y s ω) | sigmaGen (X s)] =ᵐ[P] 0 :=
        hcond.symm.trans hproj0_P
      have hint0 : (fun ω => ⟪grad g (X s ω),
          P[fun ω => v₁ s (X s ω, Y s ω) | sigmaGen (X s)] ω⟫_ℝ) =ᵐ[P] 0 := by
        filter_upwards [hcond0] with ω hω
        simp [hω]
      rw [integral_congr_ae hint0]
      simp only [Pi.zero_apply, integral_zero]
    rw [hzero] at hderiv
    exact hderiv
  have hsnd : P.map (Y t) = ν := by
    rw [← hν0]
    refine measure_ext_of_integral_contDiff_eq fun g hg hgc => ?_
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    rw [integral_map (hsol.reg.measurable_Y t ht).aemeasurable hg.continuous.aestronglyMeasurable,
      integral_map (hsol.reg.measurable_Y 0 le_rfl).aemeasurable hg.continuous.aestronglyMeasurable]
    refine const_on_Ici_of_deriv_eq_zero (continuousOn_integral_comp_Y hsol.reg hg1 hgc)
      (fun s hs => ?_) ht
    have hderiv := hasDerivAt_integral_comp_Y hsol.reg hg1 hgc hs
    have hzero : ∫ ω, ⟪grad g (Y s ω), v₂ s (X s ω, Y s ω)⟫_ℝ ∂P = 0 := by
      have hZs : Measurable fun ω => (X s ω, Y s ω) :=
        (hsol.reg.measurable_X s hs.le).prodMk (hsol.reg.measurable_Y s hs.le)
      have : IsProbabilityMeasure (jointLaw P X Y s) :=
        isProbabilityMeasure_jointLaw hsol.reg hs.le
      have hG_cont : Continuous (grad g) := continuous_grad_aux hg1
      have hG_cs : HasCompactSupport (grad g) := hasCompactSupport_grad_aux hgc
      obtain ⟨M, hM⟩ := hG_cont.bounded_above_of_compact_support hG_cs
      have hG_sm : StronglyMeasurable[sigmaGen (Y s)] (fun ω => grad g (Y s ω)) :=
        hG_cont.stronglyMeasurable.comp_measurable (comap_measurable (Y s))
      have hG_lp : MemLp (fun ω => grad g (Y s ω)) 2 P :=
        MemLp.of_bound
          (hG_cont.measurable.comp (hsol.reg.measurable_Y s hs.le)).aestronglyMeasurable
          M (Filter.Eventually.of_forall fun ω => hM (Y s ω))
      have hv2_map : MemLp (v₂ s) 2 (P.map fun ω => (X s ω, Y s ω)) := by
        simpa only [jointLaw_def] using hsol.reg.memLp_v₂ s hs.le
      have hA_lp : MemLp (fun ω => v₂ s (X s ω, Y s ω)) 2 P :=
        (memLp_map_measure_iff hv2_map.aestronglyMeasurable hZs.aemeasurable).mp hv2_map
      have horth := integral_inner_condExp_of_stronglyMeasurable
        (hsol.reg.measurable_Y s hs.le).comap_le hG_sm hG_lp hA_lp
      rw [horth]
      have hcond := condExp_comp_prodMk_ae_eq_projY (hsol.reg.measurable_X s hs.le)
        (hsol.reg.measurable_Y s hs.le) (hv2_map.integrable one_le_two)
      have hproj0 : projY (jointLaw P X Y s) (v₂ s) =ᵐ[jointLaw P X Y s] 0 :=
        (inTanSpace2_iff _ _ _).mp (hsol.in_tanSpace2 s hs.le) |>.2.2.2
      have hproj0_P :
          (fun ω => projY (P.map fun ω => (X s ω, Y s ω)) (v₂ s) (X s ω, Y s ω)) =ᵐ[P] 0 := by
        rw [jointLaw_def] at hproj0
        exact ae_of_ae_map hZs.aemeasurable hproj0
      have hcond0 : P[fun ω => v₂ s (X s ω, Y s ω) | sigmaGen (Y s)] =ᵐ[P] 0 :=
        hcond.symm.trans hproj0_P
      have hint0 : (fun ω => ⟪grad g (Y s ω),
          P[fun ω => v₂ s (X s ω, Y s ω) | sigmaGen (Y s)] ω⟫_ℝ) =ᵐ[P] 0 := by
        filter_upwards [hcond0] with ω hω
        simp [hω]
      rw [integral_congr_ae hint0]
      simp only [Pi.zero_apply, integral_zero]
    rw [hzero] at hderiv
    exact hderiv
  rw [jointLaw_def]
  exact TauCeti.isCoupling_map_prodMk_of_aemeasurable
    (hsol.reg.measurable_X t ht).aemeasurable
    (hsol.reg.measurable_Y t ht).aemeasurable hfst hsnd

/-- Every OCD solution preserves the marginals `μ` and `ν` for all `t ≥ 0`
(corollary of Proposition 2.1). -/
theorem ocd_marg_pres {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hsol : IsOCDSolution P μ ν X Y v₁ v₂ c) :
    ∀ t ≥ 0, TauCeti.IsCoupling (jointLaw P X Y t) μ ν :=
  prop_marg_pres hsol.toIsGenODESolution

/-! ### Proposition 2.2: Monotone Decay of Expected Transport Cost -/

/-- Exact cost dissipation formula for OCD (Proposition 2.2):
`d/dt C(p_t) = -(E_{p_t}[‖S_{p_t,x}[∇_x c]‖²] + E_{p_t}[‖S_{p_t,y}[∇_y c]‖²])`. -/
theorem prop_pos_deriv {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hsol : IsOCDSolution P μ ν X Y v₁ v₂ c) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => costFunctional c (jointLaw P X Y s))
      (-(∫ z, ‖orthX (jointLaw P X Y t) (gradX c) z‖ ^ 2 ∂jointLaw P X Y t +
         ∫ z, ‖orthY (jointLaw P X Y t) (gradY c) z‖ ^ 2 ∂jointLaw P X Y t)) t := by
  have heq : (fun s => costFunctional c (jointLaw P X Y s)) =ᶠ[𝓝 t]
      fun s => ∫ ω, c (X s ω, Y s ω) ∂P := by
    filter_upwards [Ici_mem_nhds ht] with s hs
    exact costFunctional_jointLaw_eq hsol.reg hs
  have hderiv := (hasDerivAt_integral_cost hsol.reg ht).congr_of_eventuallyEq heq
  refine hderiv.congr_deriv ?_
  let p : Measure (E n × E n) := jointLaw P X Y t
  have hZ : Measurable fun ω => (X t ω, Y t ω) :=
    (hsol.reg.measurable_X t ht.le).prodMk (hsol.reg.measurable_Y t ht.le)
  have : IsProbabilityMeasure p := isProbabilityMeasure_jointLaw hsol.reg ht.le
  have hgx_lp : MemLp (gradX c) 2 p := memLp_gradX_of_reg_aux hsol.reg ht.le
  have hgy_lp : MemLp (gradY c) 2 p := memLp_gradY_of_reg_aux hsol.reg ht.le
  have hv1_lp : MemLp (v₁ t) 2 p := hsol.reg.memLp_v₁ t ht.le
  have hv2_lp : MemLp (v₂ t) 2 p := hsol.reg.memLp_v₂ t ht.le
  have hmap : ∫ ω, (⟪gradX c (X t ω, Y t ω), v₁ t (X t ω, Y t ω)⟫_ℝ +
      ⟪gradY c (X t ω, Y t ω), v₂ t (X t ω, Y t ω)⟫_ℝ) ∂P =
      ∫ z, (⟪gradX c z, v₁ t z⟫_ℝ + ⟪gradY c z, v₂ t z⟫_ℝ) ∂p := by
    have hsm : AEStronglyMeasurable
        (fun z => ⟪gradX c z, v₁ t z⟫_ℝ + ⟪gradY c z, v₂ t z⟫_ℝ) p :=
      (hgx_lp.aestronglyMeasurable.inner hv1_lp.aestronglyMeasurable).add
        (hgy_lp.aestronglyMeasurable.inner hv2_lp.aestronglyMeasurable)
    have hsm' : AEStronglyMeasurable
        (fun z => ⟪gradX c z, v₁ t z⟫_ℝ + ⟪gradY c z, v₂ t z⟫_ℝ)
        (P.map fun ω => (X t ω, Y t ω)) := by
      simpa only [p, jointLaw_def] using hsm
    simpa only [p, jointLaw_def] using (integral_map hZ.aemeasurable hsm').symm
  rw [hmap]
  have hae : (fun z => ⟪gradX c z, v₁ t z⟫_ℝ + ⟪gradY c z, v₂ t z⟫_ℝ) =ᵐ[p]
      fun z => (-⟪gradX c z, orthX p (gradX c) z⟫_ℝ) + (-⟪gradY c z, orthY p (gradY c) z⟫_ℝ) := by
    filter_upwards [hsol.vel₁_eq t ht.le, hsol.vel₂_eq t ht.le] with z hz1 hz2
    rw [hz1, hz2, inner_neg_right, inner_neg_right]
  rw [integral_congr_ae hae]
  have horthX_lp : MemLp (orthX p (gradX c)) 2 p := by
    have hpx : MemLp (projX p (gradX c)) 2 p := by
      rw [projX_def]; exact memLp_condExp (mFst_le n) hgx_lp
    have : orthX p (gradX c) = gradX c - projX p (gradX c) := by
      ext z; simp [orthX_apply]
    rw [this]; exact hgx_lp.sub hpx
  have horthY_lp : MemLp (orthY p (gradY c)) 2 p := by
    have hpy : MemLp (projY p (gradY c)) 2 p := by
      rw [projY_def]; exact memLp_condExp (mSnd_le n) hgy_lp
    have : orthY p (gradY c) = gradY c - projY p (gradY c) := by
      ext z; simp [orthY_apply]
    rw [this]; exact hgy_lp.sub hpy
  have hint1 : Integrable (fun z => -⟪gradX c z, orthX p (gradX c) z⟫_ℝ) p :=
    (integrable_inner_of_memLp_aux hgx_lp horthX_lp).neg
  have hint2 : Integrable (fun z => -⟪gradY c z, orthY p (gradY c) z⟫_ℝ) p :=
    (integrable_inner_of_memLp_aux hgy_lp horthY_lp).neg
  rw [integral_add hint1 hint2, integral_neg, integral_neg]
  have hXeq : ∫ z, ⟪gradX c z, orthX p (gradX c) z⟫_ℝ ∂p =
      ∫ z, ‖orthX p (gradX c) z‖ ^ 2 ∂p := by
    simpa only [orthX_apply, projX_def] using
      integral_inner_sub_condExp_eq_norm_sq (mFst_le n) hgx_lp
  have hYeq : ∫ z, ⟪gradY c z, orthY p (gradY c) z⟫_ℝ ∂p =
      ∫ z, ‖orthY p (gradY c) z‖ ^ 2 ∂p := by
    simpa only [orthY_apply, projY_def] using
      integral_inner_sub_condExp_eq_norm_sq (mSnd_le n) hgy_lp
  rw [hXeq, hYeq]
  ring

/-- Non-positivity of the expected transport cost derivative along OCD trajectories
(Proposition 2.2). -/
theorem prop_pos {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hsol : IsOCDSolution P μ ν X Y v₁ v₂ c) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => costFunctional c (jointLaw P X Y s)) t ≤ 0 := by
  rw [(prop_pos_deriv hsol ht).deriv]
  have h1 : 0 ≤ ∫ z, ‖orthX (jointLaw P X Y t) (gradX c) z‖ ^ 2 ∂jointLaw P X Y t :=
    integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ z, ‖orthY (jointLaw P X Y t) (gradY c) z‖ ^ 2 ∂jointLaw P X Y t :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

/-- Expected transport cost is antitone on `[0, ∞)` along any OCD trajectory (Proposition 2.2). -/
theorem prop_pos_antitone {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hsol : IsOCDSolution P μ ν X Y v₁ v₂ c) :
    AntitoneOn (fun s => costFunctional c (jointLaw P X Y s)) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun s => costFunctional c (jointLaw P X Y s)) (Set.Ici 0) :=
    (continuousOn_integral_cost hsol.reg).congr fun s hs => costFunctional_jointLaw_eq hsol.reg hs
  have hdiff : DifferentiableOn ℝ (fun s => costFunctional c (jointLaw P X Y s))
      (interior (Set.Ici (0 : ℝ))) := by
    rw [interior_Ici]
    exact fun s hs => (prop_pos_deriv hsol hs).differentiableAt.differentiableWithinAt
  exact antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff fun s hs => by
    rw [interior_Ici] at hs
    exact prop_pos hsol hs

/-- The cost derivative vanishes at `t > 0` if and only if both OCD velocity components vanish
`p_t`-almost everywhere (Proposition 2.2). -/
theorem prop_pos_deriv_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hsol : IsOCDSolution P μ ν X Y v₁ v₂ c) {t : ℝ} (ht : 0 < t) :
    deriv (fun s => costFunctional c (jointLaw P X Y s)) t = 0 ↔
      v₁ t =ᵐ[jointLaw P X Y t] 0 ∧ v₂ t =ᵐ[jointLaw P X Y t] 0 := by
  let p : Measure (E n × E n) := jointLaw P X Y t
  have : IsProbabilityMeasure p := isProbabilityMeasure_jointLaw hsol.reg ht.le
  have hgx_lp : MemLp (gradX c) 2 p := memLp_gradX_of_reg_aux hsol.reg ht.le
  have hgy_lp : MemLp (gradY c) 2 p := memLp_gradY_of_reg_aux hsol.reg ht.le
  have horthX_lp : MemLp (orthX p (gradX c)) 2 p := by
    have hpx : MemLp (projX p (gradX c)) 2 p := by
      rw [projX_def]; exact memLp_condExp (mFst_le n) hgx_lp
    have : orthX p (gradX c) = gradX c - projX p (gradX c) := by
      ext z; simp [orthX_apply]
    rw [this]; exact hgx_lp.sub hpx
  have horthY_lp : MemLp (orthY p (gradY c)) 2 p := by
    have hpy : MemLp (projY p (gradY c)) 2 p := by
      rw [projY_def]; exact memLp_condExp (mSnd_le n) hgy_lp
    have : orthY p (gradY c) = gradY c - projY p (gradY c) := by
      ext z; simp [orthY_apply]
    rw [this]; exact hgy_lp.sub hpy
  have hsqX_int : Integrable (fun z => ‖orthX p (gradX c) z‖ ^ 2) p := by
    have heq : (fun z => ‖orthX p (gradX c) z‖ ^ 2) =
        (fun z => ‖orthX p (gradX c) z‖) * fun z => ‖orthX p (gradX c) z‖ := by
      ext z; simp [sq]
    rw [heq]
    exact horthX_lp.norm.integrable_mul horthX_lp.norm
  have hsqY_int : Integrable (fun z => ‖orthY p (gradY c) z‖ ^ 2) p := by
    have heq : (fun z => ‖orthY p (gradY c) z‖ ^ 2) =
        (fun z => ‖orthY p (gradY c) z‖) * fun z => ‖orthY p (gradY c) z‖ := by
      ext z; simp [sq]
    rw [heq]
    exact horthY_lp.norm.integrable_mul horthY_lp.norm
  have hnnX : 0 ≤ ∫ z, ‖orthX p (gradX c) z‖ ^ 2 ∂p := integral_nonneg fun _ => sq_nonneg _
  have hnnY : 0 ≤ ∫ z, ‖orthY p (gradY c) z‖ ^ 2 ∂p := integral_nonneg fun _ => sq_nonneg _
  rw [(prop_pos_deriv hsol ht).deriv]
  change -(∫ z, ‖orthX p (gradX c) z‖ ^ 2 ∂p + ∫ z, ‖orthY p (gradY c) z‖ ^ 2 ∂p) = 0 ↔
    v₁ t =ᵐ[p] 0 ∧ v₂ t =ᵐ[p] 0
  rw [neg_eq_zero, add_eq_zero_iff_of_nonneg hnnX hnnY,
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsqX_int,
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hsqY_int]
  constructor
  · rintro ⟨hX0, hY0⟩
    constructor
    · filter_upwards [hsol.vel₁_eq t ht.le, hX0] with z hz1 hz0
      have hnorm : ‖orthX p (gradX c) z‖ = 0 := sq_eq_zero_iff.mp hz0
      have h0 : orthX p (gradX c) z = 0 := norm_eq_zero.mp hnorm
      change v₁ t z = 0
      rw [hz1, show orthX (jointLaw P X Y t) (gradX c) z = 0 from h0, neg_zero]
    · filter_upwards [hsol.vel₂_eq t ht.le, hY0] with z hz2 hz0
      have hnorm : ‖orthY p (gradY c) z‖ = 0 := sq_eq_zero_iff.mp hz0
      have h0 : orthY p (gradY c) z = 0 := norm_eq_zero.mp hnorm
      change v₂ t z = 0
      rw [hz2, show orthY (jointLaw P X Y t) (gradY c) z = 0 from h0, neg_zero]
  · rintro ⟨hv1, hv2⟩
    constructor
    · filter_upwards [hsol.vel₁_eq t ht.le, hv1] with z hz1 hz0
      have h0 : orthX p (gradX c) z = 0 := neg_eq_zero.mp (hz1.symm.trans hz0)
      change ‖orthX p (gradX c) z‖ ^ 2 = 0
      rw [h0, norm_zero, zero_pow two_ne_zero]
    · filter_upwards [hsol.vel₂_eq t ht.le, hv2] with z hz2 hz0
      have h0 : orthY p (gradY c) z = 0 := neg_eq_zero.mp (hz2.symm.trans hz0)
      change ‖orthY p (gradY c) z‖ ^ 2 = 0
      rw [h0, norm_zero, zero_pow two_ne_zero]

/-! ### Proposition 2.3: Instability of Sub-Optimal Couplings -/

/-- Convex perturbation `p_T^ε = (1 - ε) p_T + ε πOpt` of a coupling `p_T` toward `πOpt`
(Proposition 2.3). -/
noncomputable def perturbedCoupling {n : ℕ} (ε : ℝ)
    (pT πOpt : Measure (E n × E n)) : Measure (E n × E n) :=
  ENNReal.ofReal (1 - ε) • pT + ENNReal.ofReal ε • πOpt

lemma perturbedCoupling_def {n : ℕ} (ε : ℝ) (pT πOpt : Measure (E n × E n)) :
    perturbedCoupling ε pT πOpt = ENNReal.ofReal (1 - ε) • pT + ENNReal.ofReal ε • πOpt := by
  rfl

/-- Convex combinations of couplings in `Π(μ, ν)` remain in `Π(μ, ν)` (Proposition 2.3). -/
theorem isCoupling_perturbedCoupling {n : ℕ} {μ ν : Measure (E n)}
    {pT πOpt : Measure (E n × E n)} {ε : ℝ}
    (hpT : TauCeti.IsCoupling pT μ ν) (hπOpt : TauCeti.IsCoupling πOpt μ ν)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    TauCeti.IsCoupling (perturbedCoupling ε pT πOpt) μ ν := by
  have hsum : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]
  have hcpl := (hpT.smul (ENNReal.ofReal (1 - ε))).add (hπOpt.smul (ENNReal.ofReal ε))
  have hcomb : ∀ η : Measure (E n), ENNReal.ofReal (1 - ε) • η + ENNReal.ofReal ε • η = η := by
    intro η
    ext s _
    simp [← add_mul, hsum]
  rw [hcomb μ, hcomb ν] at hcpl
  exact hcpl

/-- Perturbing a sub-optimal coupling toward `πOpt` strictly decreases expected transport cost
(Proposition 2.3). -/
theorem costFunctional_perturbedCoupling_lt {n : ℕ} {c : E n × E n → ℝ}
    {μ ν : Measure (E n)} {πOpt pT : Measure (E n × E n)} {ε : ℝ}
    (hsub : IsSuboptimalCoupling c μ ν πOpt pT)
    (hpT : Integrable c pT) (hπOpt : Integrable c πOpt)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    costFunctional c (perturbedCoupling ε pT πOpt) < costFunctional c pT := by
  rw [perturbedCoupling_def, costFunctional_def]
  have hpT' : Integrable c (ENNReal.ofReal (1 - ε) • pT) :=
    hpT.smul_measure ENNReal.ofReal_ne_top
  have hπOpt' : Integrable c (ENNReal.ofReal ε • πOpt) :=
    hπOpt.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hpT' hπOpt', integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε1.le), ENNReal.toReal_ofReal hε0.le]
  simp only [smul_eq_mul, ← costFunctional_def]
  have hlt : costFunctional c πOpt < costFunctional c pT :=
    ((isSuboptimalCoupling_iff c μ ν πOpt pT).mp hsub).2
  nlinarith

/-- Instability of sub-optimal couplings (Proposition 2.3): any regular OCD trajectory initialized
at `p_T^ε = (1 - ε) p_T + ε πOpt` maintains strictly lower cost than `p_T` and can never revisit
`p_T` at any time `t ≥ 0`. -/
theorem prop_sub_opt {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    {πOpt pT : Measure (E n × E n)} {ε : ℝ}
    (hπOpt_cpl : TauCeti.IsCoupling πOpt μ ν)
    (hsub : IsSuboptimalCoupling c μ ν πOpt pT)
    (hpT_int : Integrable c pT) (hπOpt_int : Integrable c πOpt)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsol : IsOCDSolution P μ ν X Y v₁ v₂ c)
    (hinit : jointLaw P X Y 0 = perturbedCoupling ε pT πOpt) :
    TauCeti.IsCoupling (perturbedCoupling ε pT πOpt) μ ν ∧
    ∀ t ≥ 0,
      costFunctional c (jointLaw P X Y t) < costFunctional c pT ∧
      jointLaw P X Y t ≠ pT ∧
      ∃ A : Set (E n × E n), MeasurableSet A ∧ jointLaw P X Y t A ≠ pT A := by
  refine ⟨isCoupling_perturbedCoupling ((isSuboptimalCoupling_iff _ _ _ _ _).mp hsub).1
    hπOpt_cpl hε0.le hε1.le, fun t ht => ?_⟩
  have hle : costFunctional c (jointLaw P X Y t) ≤ costFunctional c (jointLaw P X Y 0) :=
    prop_pos_antitone hsol Set.self_mem_Ici ht ht
  have hlt0 : costFunctional c (jointLaw P X Y 0) < costFunctional c pT := by
    rw [hinit]
    exact costFunctional_perturbedCoupling_lt hsub hpT_int hπOpt_int hε0 hε1
  have hlt : costFunctional c (jointLaw P X Y t) < costFunctional c pT := lt_of_le_of_lt hle hlt0
  have hne : jointLaw P X Y t ≠ pT := by
    intro heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hex : ∃ A : Set (E n × E n), MeasurableSet A ∧ jointLaw P X Y t A ≠ pT A := by
    by_contra h
    push Not at h
    exact hne (Measure.ext h)
  exact ⟨hlt, hne, hex⟩

/-! ### Theorem 2.4: Weak Vlasov Equation and Continuity Equation -/

/-- Weak Vlasov equation for OCD densities (Theorem 2.4, with the repaired drift sign):
for every `g ∈ C_c^∞(ℝ^{2n})`,
`d/dt ∫ g dp_t = ∫ (⟪∇_x g, -S_{p_t,x}[∇_x c]⟫ + ⟪∇_y g, -S_{p_t,y}[∇_y c]⟫) ρ_t dz`. -/
theorem theorem_vlasov_weak {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hsol : IsOCDSolution P μ ν X Y v₁ v₂ c) {t : ℝ} (ht : 0 < t)
    {ρ : E n × E n → ℝ} (hρ_nonneg : ∀ z, 0 ≤ ρ z) (hρ_int : Integrable ρ volume)
    (hρ_eq : jointLaw P X Y t = volume.withDensity fun z => ENNReal.ofReal (ρ z))
    {g : E n × E n → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) :
    HasDerivAt (fun s => ∫ z, g z ∂jointLaw P X Y s)
      (∫ z, (⟪gradX g z, -orthX (jointLaw P X Y t) (gradX c) z⟫_ℝ +
        ⟪gradY g z, -orthY (jointLaw P X Y t) (gradY c) z⟫_ℝ) * ρ z ∂volume) t := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have heq : (fun s => ∫ z, g z ∂jointLaw P X Y s) =ᶠ[𝓝 t]
      fun s => ∫ ω, g (X s ω, Y s ω) ∂P := by
    filter_upwards [Ici_mem_nhds ht] with s hs
    have hZs : Measurable fun ω => (X s ω, Y s ω) :=
      (hsol.reg.measurable_X s hs).prodMk (hsol.reg.measurable_Y s hs)
    rw [jointLaw_def]
    exact integral_map hZs.aemeasurable hg.continuous.aestronglyMeasurable
  have hderiv := (hasDerivAt_integral_comp_prod hsol.reg hg1 hgc ht).congr_of_eventuallyEq heq
  refine hderiv.congr_deriv ?_
  let p : Measure (E n × E n) := jointLaw P X Y t
  have hZ : Measurable fun ω => (X t ω, Y t ω) :=
    (hsol.reg.measurable_X t ht.le).prodMk (hsol.reg.measurable_Y t ht.le)
  have hv1_sm : AEStronglyMeasurable (v₁ t) p := (hsol.reg.memLp_v₁ t ht.le).aestronglyMeasurable
  have hv2_sm : AEStronglyMeasurable (v₂ t) p := (hsol.reg.memLp_v₂ t ht.le).aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun z => ⟪gradX g z, v₁ t z⟫_ℝ + ⟪gradY g z, v₂ t z⟫_ℝ) p :=
    ((continuous_gradX_aux hg1).aestronglyMeasurable.inner hv1_sm).add
      ((continuous_gradY_aux hg1).aestronglyMeasurable.inner hv2_sm)
  have hmap : ∫ ω, (⟪gradX g (X t ω, Y t ω), v₁ t (X t ω, Y t ω)⟫_ℝ +
      ⟪gradY g (X t ω, Y t ω), v₂ t (X t ω, Y t ω)⟫_ℝ) ∂P =
      ∫ z, (⟪gradX g z, v₁ t z⟫_ℝ + ⟪gradY g z, v₂ t z⟫_ℝ) ∂p := by
    have hsm' : AEStronglyMeasurable
        (fun z => ⟪gradX g z, v₁ t z⟫_ℝ + ⟪gradY g z, v₂ t z⟫_ℝ)
        (P.map fun ω => (X t ω, Y t ω)) := by
      simpa only [p, jointLaw_def] using hsm
    simpa only [p, jointLaw_def] using (integral_map hZ.aemeasurable hsm').symm
  rw [hmap]
  have hae : (fun z => ⟪gradX g z, v₁ t z⟫_ℝ + ⟪gradY g z, v₂ t z⟫_ℝ) =ᵐ[p]
      fun z => ⟪gradX g z, -orthX p (gradX c) z⟫_ℝ + ⟪gradY g z, -orthY p (gradY c) z⟫_ℝ := by
    filter_upwards [hsol.vel₁_eq t ht.le, hsol.vel₂_eq t ht.le] with z hz1 hz2
    rw [hz1, hz2]
  rw [integral_congr_ae hae]
  have hdens : ∫ z, (⟪gradX g z, -orthX p (gradX c) z⟫_ℝ +
        ⟪gradY g z, -orthY p (gradY c) z⟫_ℝ) ∂p =
      ∫ z, (ENNReal.ofReal (ρ z)).toReal •
        (⟪gradX g z, -orthX p (gradX c) z⟫_ℝ +
          ⟪gradY g z, -orthY p (gradY c) z⟫_ℝ) ∂volume := by
    change ∫ z, (⟪gradX g z, -orthX p (gradX c) z⟫_ℝ +
        ⟪gradY g z, -orthY p (gradY c) z⟫_ℝ) ∂jointLaw P X Y t = _
    rw [hρ_eq]
    exact integral_withDensity_eq_integral_toReal_smul₀
      hρ_int.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
  rw [hdens]
  congr 1
  ext z
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nonneg z), mul_comm]

/-- Continuity-equation formulation of OCD (Theorem 2.4) in terms of canonical
`TauCeti.IsContinuityEquation`. -/
theorem theorem_vlasov_continuityEquation {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n} {c : E n × E n → ℝ}
    (hsol : IsOCDSolution P μ ν X Y v₁ v₂ c) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hX_meas : Measurable (Function.uncurry X))
    (hY_meas : Measurable (Function.uncurry Y))
    (hv_meas : Measurable (Function.uncurry fun t z => (v₁ t z, v₂ t z)))
    (hint : ∫⁻ ω, (∫⁻ t in Set.Ioo a b, ‖(v₁ t (X t ω, Y t ω), v₂ t (X t ω, Y t ω))‖ₑ) ∂P < ⊤) :
    TauCeti.IsContinuityEquation (jointLaw P X Y) (fun t z => (v₁ t z, v₂ t z)) a b := by
  let v : ℝ → E n × E n → E n × E n := fun t z => (v₁ t z, v₂ t z)
  let γ : Ω → ℝ → E n × E n := fun ω t => (X t ω, Y t ω)
  have hγ : Measurable (Function.uncurry γ) :=
    (hX_meas.comp measurable_swap).prodMk (hY_meas.comp measurable_swap)
  have hderiv_all : ∀ᵐ ω ∂P, ∀ t > 0, HasDerivAt (γ ω) (v t (γ ω t)) t := by
    filter_upwards [hsol.reg.hasDerivWithinAt_X, hsol.reg.hasDerivWithinAt_Y] with ω hXω hYω t ht
    have hXt : HasDerivAt (fun s => X s ω) (v₁ t (X t ω, Y t ω)) t :=
      (hXω t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hYt : HasDerivAt (fun s => Y s ω) (v₂ t (X t ω, Y t ω)) t :=
      (hYω t ht.le).hasDerivAt (Ici_mem_nhds ht)
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hXt.hasFDerivAt.prodMk hYt.hasFDerivAt).congr_fderiv ?_
    ext r <;> simp [γ, v]
  have hderiv : ∀ᵐ ω ∂P, ∀ᵐ t, t ∈ Set.Ioo a b → HasDerivAt (γ ω) (v t (γ ω t)) t := by
    filter_upwards [hderiv_all] with ω hω
    exact Filter.Eventually.of_forall fun t ht => hω t (lt_trans ha ht.1)
  have hvn_meas : Measurable fun p : Ω × ℝ => ‖v p.2 (γ p.1 p.2)‖ₑ :=
    (hv_meas.comp (measurable_snd.prodMk hγ)).eNorm
  have hlint_meas : Measurable fun ω => ∫⁻ t in Set.Ioo a b, ‖v t (γ ω t)‖ₑ :=
    hvn_meas.lintegral_prod_right'
  have hfin_ae : ∀ᵐ ω ∂P, ∫⁻ t in Set.Ioo a b, ‖v t (γ ω t)‖ₑ < ⊤ :=
    ae_lt_top hlint_meas hint.ne
  have hac : ∀ᵐ ω ∂P, AbsolutelyContinuousOnInterval (γ ω) a b := by
    filter_upwards [hderiv_all, hfin_ae] with ω hω hfin
    have hcont : ContinuousOn (γ ω) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      intro t ht
      exact (hω t (lt_of_lt_of_le ha ht.1)).continuousAt.continuousWithinAt
    have hd : ∀ t ∈ Set.Ioo (min a b) (max a b) \ (∅ : Set ℝ),
        HasDerivAt (γ ω) (v t (γ ω t)) t := by
      intro t ht
      rw [min_eq_left hab.le, max_eq_right hab.le, Set.sdiff_empty] at ht
      exact hω t (lt_trans ha ht.1)
    have hi : IntervalIntegrable (fun t => v t (γ ω t)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
      have hmeas_t : Measurable fun t => v t (γ ω t) :=
        hv_meas.comp (measurable_id.prodMk (hγ.comp measurable_prodMk_left))
      exact ⟨hmeas_t.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr hfin⟩
    exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      Set.countable_empty hd hi
  have hce := TauCeti.isContinuityEquation_map P hγ hv_meas hac hderiv hint
  have hlaw : (fun t => P.map (γ · t)) = jointLaw P X Y := by
    funext t
    rw [jointLaw_def]
  rw [hlaw] at hce
  exact hce

/-! ### Proposition 2.5: Symmetric Positive Semidefinite Cross-Correlation -/

private lemma integral_coord_eq {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {A : Ω → E n} (hA : Integrable A P) (i : Fin n) :
    ∫ ω, A ω i ∂P = (∫ ω, A ω ∂P) i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hA

private lemma condExp_coord_ae_aux {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {A : Ω → E n}
    (hA : MemLp A 2 P) (i : Fin n) :
    (fun ω => P[A | m] ω i) =ᵐ[P] P[fun ω => A ω i | m] :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (hA.integrable one_le_two)

private lemma memLp_coord_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {A : Ω → E n} (hA : MemLp A 2 P) (i : Fin n) :
    MemLp (fun ω => A ω i) 2 P :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hA

private lemma integral_condExp_mul_eq_mul_condExp {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ m₀)
    {n : ℕ} {A : Ω → E n} (hA : MemLp A 2 P) (i j : Fin n) :
    ∫ ω, P[A | m] ω i * A ω j ∂P = ∫ ω, A ω i * P[A | m] ω j ∂P := by
  have hci : MemLp (fun ω => A ω i) 2 P := memLp_coord_aux hA i
  have hcj : MemLp (fun ω => A ω j) 2 P := memLp_coord_aux hA j
  have hL : (fun ω => P[A | m] ω i * A ω j) =ᵐ[P]
      fun ω => P[fun ω' => A ω' i | m] ω * A ω j := by
    filter_upwards [condExp_coord_ae_aux (m := m) hA i] with ω hω
    rw [hω]
  have hR : (fun ω => A ω i * P[A | m] ω j) =ᵐ[P]
      fun ω => A ω i * P[fun ω' => A ω' j | m] ω := by
    filter_upwards [condExp_coord_ae_aux (m := m) hA j] with ω hω
    rw [hω]
  rw [integral_congr_ae hL, integral_congr_ae hR]
  have hinner := inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) hm
    (f := hci.toLp _) (g := hcj.toLp _)
  rw [L2.inner_def, L2.inner_def] at hinner
  have hae1 : (fun ω => ⟪((condExpL2 ℝ ℝ hm (hci.toLp _) : Lp ℝ 2 P) : Ω → ℝ) ω,
      (hcj.toLp _ : Ω → ℝ) ω⟫_ℝ) =ᵐ[P]
      fun ω => P[fun ω' => A ω' i | m] ω * A ω j := by
    filter_upwards [hci.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm, hcj.coeFn_toLp] with ω h1ω h2ω
    simp [h1ω, h2ω, mul_comm]
  have hae2 : (fun ω => ⟪(hci.toLp _ : Ω → ℝ) ω,
      ((condExpL2 ℝ ℝ hm (hcj.toLp _) : Lp ℝ 2 P) : Ω → ℝ) ω⟫_ℝ) =ᵐ[P]
      fun ω => A ω i * P[fun ω' => A ω' j | m] ω := by
    filter_upwards [hci.coeFn_toLp, hcj.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm] with ω h1ω h2ω
    simp [h1ω, h2ω, mul_comm]
  rw [integral_congr_ae hae1, integral_congr_ae hae2] at hinner
  exact hinner

/-- Under an independent initial coupling `p_0 = μ ⊗ ν`, the initial centered cross-correlation
matrix `J_0` vanishes identically. -/
theorem crossCorr_zero_of_prod {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n}
    (hsol : IsL2OCDSolution P μ ν X Y v₁ v₂)
    (hinit : jointLaw P X Y 0 = μ.prod ν) :
    crossCorr P (X 0) (Y 0) = 0 := by
  have hX0_meas : Measurable (X 0) := hsol.reg.measurable_X 0 le_rfl
  have hY0_meas : Measurable (Y 0) := hsol.reg.measurable_Y 0 le_rfl
  have hZ0 : Measurable fun ω => (X 0 ω, Y 0 ω) := hX0_meas.prodMk hY0_meas
  have hX0_int : Integrable (X 0) P := (hsol.reg.memLp_X 0 le_rfl).integrable one_le_two
  have hμ_eq : P.map (X 0) = μ := by
    have h := hsol.init_coupling.fst_eq
    rw [jointLaw_def, Measure.fst, Measure.map_map measurable_fst hZ0] at h
    exact h
  have hν_eq : P.map (Y 0) = ν := by
    have h := hsol.init_coupling.snd_eq
    rw [jointLaw_def, Measure.snd, Measure.map_map measurable_snd hZ0] at h
    exact h
  have hμ_id : Integrable (fun x : E n => x) μ := by
    rw [← hμ_eq]
    exact (integrable_map_measure aestronglyMeasurable_id hX0_meas.aemeasurable).mpr hX0_int
  have hmX : ∫ ω, X 0 ω ∂P = ∫ x, x ∂μ := by
    rw [← hμ_eq]
    simpa using (integral_map hX0_meas.aemeasurable aestronglyMeasurable_id).symm
  have hmY : ∫ ω, Y 0 ω ∂P = ∫ y, y ∂ν := by
    rw [← hν_eq]
    simpa using (integral_map hY0_meas.aemeasurable aestronglyMeasurable_id).symm
  ext i j
  rw [crossCorr_apply, Matrix.zero_apply, hmX, hmY]
  have hcont : Continuous fun z : E n × E n =>
      (z.1 i - (∫ x, x ∂μ) i) * (z.2 j - (∫ y, y ∂ν) j) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).sub continuous_const).mul
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd).sub continuous_const)
  have hmap : ∫ ω, (X 0 ω i - (∫ x, x ∂μ) i) * (Y 0 ω j - (∫ y, y ∂ν) j) ∂P =
      ∫ z, (z.1 i - (∫ x, x ∂μ) i) * (z.2 j - (∫ y, y ∂ν) j) ∂(jointLaw P X Y 0) := by
    rw [jointLaw_def]
    exact (integral_map hZ0.aemeasurable hcont.aestronglyMeasurable).symm
  rw [hmap, hinit,
    integral_prod_mul (f := fun x : E n => x i - (∫ x', x' ∂μ) i)
      (g := fun y : E n => y j - (∫ y', y' ∂ν) j)]
  have hzeroX : ∫ x, (x i - (∫ x', x' ∂μ) i) ∂μ = 0 := by
    have hxi : Integrable (fun x : E n => x i) μ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hμ_id
    rw [integral_sub hxi (integrable_const _), integral_coord_eq hμ_id i, integral_const]
    simp
  rw [hzeroX, zero_mul]

/-- Time derivative of each entry of the centered cross-correlation matrix `J_t` along `L²`-OCD
equals the sum of two conditional covariance residual matrices (Proposition 2.5). -/
theorem prop_spd_deriv {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n}
    (hsol : IsL2OCDSolution P μ ν X Y v₁ v₂)
    {t : ℝ} (ht : 0 < t) (i j : Fin n) :
    HasDerivAt (fun s => crossCorr P (X s) (Y s) i j)
      (condCovResidual P (fun ω => Y t ω - ∫ y, y ∂ν) (sigmaGen (X t)) i j +
        condCovResidual P (fun ω => X t ω - ∫ x, x ∂μ) (sigmaGen (Y t)) i j) t := by
  have hmX : ∀ s ≥ 0, ∫ ω, X s ω ∂P = ∫ x, x ∂μ := by
    intro s hs
    have hcpl := ocd_marg_pres hsol s hs
    have hZs : Measurable fun ω => (X s ω, Y s ω) :=
      (hsol.reg.measurable_X s hs).prodMk (hsol.reg.measurable_Y s hs)
    have hmap : P.map (X s) = μ := by
      have h := hcpl.fst_eq
      rw [jointLaw_def, Measure.fst, Measure.map_map measurable_fst hZs] at h
      exact h
    rw [← hmap]
    simpa using (integral_map (hsol.reg.measurable_X s hs).aemeasurable
      aestronglyMeasurable_id).symm
  have hmY : ∀ s ≥ 0, ∫ ω, Y s ω ∂P = ∫ y, y ∂ν := by
    intro s hs
    have hcpl := ocd_marg_pres hsol s hs
    have hZs : Measurable fun ω => (X s ω, Y s ω) :=
      (hsol.reg.measurable_X s hs).prodMk (hsol.reg.measurable_Y s hs)
    have hmap : P.map (Y s) = ν := by
      have h := hcpl.snd_eq
      rw [jointLaw_def, Measure.snd, Measure.map_map measurable_snd hZs] at h
      exact h
    rw [← hmap]
    simpa using (integral_map (hsol.reg.measurable_Y s hs).aemeasurable
      aestronglyMeasurable_id).symm
  have hderiv := hasDerivAt_crossCorr_entry hsol.reg hmX hmY i j ht
  refine hderiv.congr_deriv ?_
  let p : Measure (E n × E n) := jointLaw P X Y t
  have hXt_meas : Measurable (X t) := hsol.reg.measurable_X t ht.le
  have hYt_meas : Measurable (Y t) := hsol.reg.measurable_Y t ht.le
  have hZt : Measurable fun ω => (X t ω, Y t ω) := hXt_meas.prodMk hYt_meas
  have : IsProbabilityMeasure p := isProbabilityMeasure_jointLaw hsol.reg ht.le
  have hfst_lp : MemLp (Prod.fst : E n × E n → E n) 2 p := memLp_fst_jointLaw hsol.reg ht.le
  have hsnd_lp : MemLp (Prod.snd : E n × E n → E n) 2 p := memLp_snd_jointLaw hsol.reg ht.le
  have hv1_ae_p : v₁ t =ᵐ[p] orthX p Prod.snd :=
    (hsol.vel₁_eq t ht.le).trans (l2Cost_ocd_vel₁_ae_eq hfst_lp hsnd_lp)
  have hv2_ae_p : v₂ t =ᵐ[p] orthY p Prod.fst :=
    (hsol.vel₂_eq t ht.le).trans (l2Cost_ocd_vel₂_ae_eq hfst_lp hsnd_lp)
  have hsnd_int_map : Integrable (Prod.snd : E n × E n → E n) (P.map fun ω => (X t ω, Y t ω)) := by
    simpa only [p, jointLaw_def] using hsnd_lp.integrable one_le_two
  have hfst_int_map : Integrable (Prod.fst : E n × E n → E n) (P.map fun ω => (X t ω, Y t ω)) := by
    simpa only [p, jointLaw_def] using hfst_lp.integrable one_le_two
  have hv1_ae_P : (fun ω => v₁ t (X t ω, Y t ω)) =ᵐ[P]
      fun ω => Y t ω - P[Y t | sigmaGen (X t)] ω := by
    have h1 : (fun ω => v₁ t (X t ω, Y t ω)) =ᵐ[P]
        fun ω => orthX p Prod.snd (X t ω, Y t ω) := by
      have : v₁ t =ᵐ[P.map fun ω => (X t ω, Y t ω)] orthX p Prod.snd := by
        simpa only [p, jointLaw_def] using hv1_ae_p
      exact ae_of_ae_map hZt.aemeasurable this
    have h2 := condExp_comp_prodMk_ae_eq_projX hXt_meas hYt_meas hsnd_int_map
    filter_upwards [h1, h2] with ω h1ω h2ω
    simp only [orthX_apply] at h1ω
    rw [h1ω]
    simpa only [p, jointLaw_def] using congrArg (fun u => Y t ω - u) h2ω
  have hv2_ae_P : (fun ω => v₂ t (X t ω, Y t ω)) =ᵐ[P]
      fun ω => X t ω - P[X t | sigmaGen (Y t)] ω := by
    have h1 : (fun ω => v₂ t (X t ω, Y t ω)) =ᵐ[P]
        fun ω => orthY p Prod.fst (X t ω, Y t ω) := by
      have : v₂ t =ᵐ[P.map fun ω => (X t ω, Y t ω)] orthY p Prod.fst := by
        simpa only [p, jointLaw_def] using hv2_ae_p
      exact ae_of_ae_map hZt.aemeasurable this
    have h2 := condExp_comp_prodMk_ae_eq_projY hXt_meas hYt_meas hfst_int_map
    filter_upwards [h1, h2] with ω h1ω h2ω
    simp only [orthY_apply] at h1ω
    rw [h1ω]
    simpa only [p, jointLaw_def] using congrArg (fun u => X t ω - u) h2ω
  let X' : Ω → E n := fun ω => X t ω - ∫ x, x ∂μ
  let Y' : Ω → E n := fun ω => Y t ω - ∫ y, y ∂ν
  have hX'_lp : MemLp X' 2 P := (hsol.reg.memLp_X t ht.le).sub (memLp_const _)
  have hY'_lp : MemLp Y' 2 P := (hsol.reg.memLp_Y t ht.le).sub (memLp_const _)
  have hcondY' : P[Y' | sigmaGen (X t)] =ᵐ[P] fun ω => P[Y t | sigmaGen (X t)] ω - ∫ y, y ∂ν := by
    have hsub := condExp_sub ((hsol.reg.memLp_Y t ht.le).integrable one_le_two)
      (integrable_const (∫ y, y ∂ν)) (sigmaGen (X t))
    have hconst : P[fun _ : Ω => ∫ y, y ∂ν | sigmaGen (X t)] = fun _ => ∫ y, y ∂ν :=
      condExp_const hXt_meas.comap_le (∫ y, y ∂ν)
    have hY'eq : Y' = Y t - fun _ => ∫ y, y ∂ν := rfl
    rw [hY'eq]
    filter_upwards [hsub] with ω hω
    simpa [hconst] using hω
  have hcondX' : P[X' | sigmaGen (Y t)] =ᵐ[P] fun ω => P[X t | sigmaGen (Y t)] ω - ∫ x, x ∂μ := by
    have hsub := condExp_sub ((hsol.reg.memLp_X t ht.le).integrable one_le_two)
      (integrable_const (∫ x, x ∂μ)) (sigmaGen (Y t))
    have hconst : P[fun _ : Ω => ∫ x, x ∂μ | sigmaGen (Y t)] = fun _ => ∫ x, x ∂μ :=
      condExp_const hYt_meas.comap_le (∫ x, x ∂μ)
    have hX'eq : X' = X t - fun _ => ∫ x, x ∂μ := rfl
    rw [hX'eq]
    filter_upwards [hsub] with ω hω
    simpa [hconst] using hω
  have hae_integrand :
      (fun ω => v₁ t (X t ω, Y t ω) i * (Y t ω j - (∫ y, y ∂ν) j) +
        (X t ω i - (∫ x, x ∂μ) i) * v₂ t (X t ω, Y t ω) j) =ᵐ[P]
      fun ω => (Y' ω i * Y' ω j - P[Y' | sigmaGen (X t)] ω i * Y' ω j) +
        (X' ω i * X' ω j - X' ω i * P[X' | sigmaGen (Y t)] ω j) := by
    filter_upwards [hv1_ae_P, hv2_ae_P, hcondY', hcondX'] with ω h1ω h2ω hcY hcX
    have hv1i : v₁ t (X t ω, Y t ω) i = Y' ω i - P[Y' | sigmaGen (X t)] ω i := by
      have hvec : v₁ t (X t ω, Y t ω) = Y' ω - P[Y' | sigmaGen (X t)] ω := by
        rw [h1ω, hcY]
        simp only [Y']
        abel
      simpa using congrArg (fun u : E n => u i) hvec
    have hv2j : v₂ t (X t ω, Y t ω) j = X' ω j - P[X' | sigmaGen (Y t)] ω j := by
      have hvec : v₂ t (X t ω, Y t ω) = X' ω - P[X' | sigmaGen (Y t)] ω := by
        rw [h2ω, hcX]
        simp only [X']
        abel
      simpa using congrArg (fun u : E n => u j) hvec
    have hYj : Y t ω j - (∫ y, y ∂ν) j = Y' ω j := rfl
    have hXi : X t ω i - (∫ x, x ∂μ) i = X' ω i := rfl
    rw [hv1i, hv2j, hYj, hXi]
    ring
  rw [integral_congr_ae hae_integrand]
  have hY'm_lp : MemLp (P[Y' | sigmaGen (X t)]) 2 P := memLp_condExp hXt_meas.comap_le hY'_lp
  have hX'm_lp : MemLp (P[X' | sigmaGen (Y t)]) 2 P := memLp_condExp hYt_meas.comap_le hX'_lp
  have hY1_int : Integrable (fun ω => Y' ω i * Y' ω j) P :=
    (memLp_coord_aux hY'_lp i).integrable_mul (memLp_coord_aux hY'_lp j)
  have hY2_int : Integrable (fun ω => P[Y' | sigmaGen (X t)] ω i * Y' ω j) P :=
    (memLp_coord_aux hY'm_lp i).integrable_mul (memLp_coord_aux hY'_lp j)
  have hY2'_int : Integrable (fun ω => Y' ω i * P[Y' | sigmaGen (X t)] ω j) P :=
    (memLp_coord_aux hY'_lp i).integrable_mul (memLp_coord_aux hY'm_lp j)
  have hX1_int : Integrable (fun ω => X' ω i * X' ω j) P :=
    (memLp_coord_aux hX'_lp i).integrable_mul (memLp_coord_aux hX'_lp j)
  have hX2_int : Integrable (fun ω => X' ω i * P[X' | sigmaGen (Y t)] ω j) P :=
    (memLp_coord_aux hX'_lp i).integrable_mul (memLp_coord_aux hX'm_lp j)
  have hsubY_int : Integrable (fun ω => Y' ω i * Y' ω j - P[Y' | sigmaGen (X t)] ω i * Y' ω j) P :=
    hY1_int.sub hY2_int
  have hsubX_int : Integrable (fun ω => X' ω i * X' ω j - X' ω i * P[X' | sigmaGen (Y t)] ω j) P :=
    hX1_int.sub hX2_int
  rw [integral_add hsubY_int hsubX_int, condCovResidual_apply, condCovResidual_apply]
  congr 1
  rw [integral_sub hY1_int hY2_int, integral_sub hY1_int hY2'_int,
    integral_condExp_mul_eq_mul_condExp hXt_meas.comap_le hY'_lp i j]

/-- For `L²`-OCD initialized from an independent coupling `μ ⊗ ν`, the centered cross-correlation
matrix `J_t` is symmetric positive semidefinite for every `t ≥ 0` (Proposition 2.5). -/
theorem prop_spd {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n}
    (hsol : IsL2OCDSolution P μ ν X Y v₁ v₂)
    (hinit : jointLaw P X Y 0 = μ.prod ν) :
    ∀ t ≥ 0, (crossCorr P (X t) (Y t)).PosSemidef := by
  have hmX : ∀ s ≥ 0, ∫ ω, X s ω ∂P = ∫ x, x ∂μ := by
    intro s hs
    have hcpl := ocd_marg_pres hsol s hs
    have hZs : Measurable fun ω => (X s ω, Y s ω) :=
      (hsol.reg.measurable_X s hs).prodMk (hsol.reg.measurable_Y s hs)
    have hmap : P.map (X s) = μ := by
      have h := hcpl.fst_eq
      rw [jointLaw_def, Measure.fst, Measure.map_map measurable_fst hZs] at h
      exact h
    rw [← hmap]
    simpa using (integral_map (hsol.reg.measurable_X s hs).aemeasurable
      aestronglyMeasurable_id).symm
  have hmY : ∀ s ≥ 0, ∫ ω, Y s ω ∂P = ∫ y, y ∂ν := by
    intro s hs
    have hcpl := ocd_marg_pres hsol s hs
    have hZs : Measurable fun ω => (X s ω, Y s ω) :=
      (hsol.reg.measurable_X s hs).prodMk (hsol.reg.measurable_Y s hs)
    have hmap : P.map (Y s) = ν := by
      have h := hcpl.snd_eq
      rw [jointLaw_def, Measure.snd, Measure.map_map measurable_snd hZs] at h
      exact h
    rw [← hmap]
    simpa using (integral_map (hsol.reg.measurable_Y s hs).aemeasurable
      aestronglyMeasurable_id).symm
  have hJ0 : crossCorr P (X 0) (Y 0) = 0 := crossCorr_zero_of_prod hsol hinit
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
    condCovResidual P (fun ω => Y s ω - ∫ y, y ∂ν) (sigmaGen (X s)) +
      condCovResidual P (fun ω => X s ω - ∫ x, x ∂μ) (sigmaGen (Y s))
  have hR_psd : ∀ s ≥ 0, (R s).PosSemidef := by
    intro s hs
    have hY' : MemLp (fun ω => Y s ω - ∫ y, y ∂ν) 2 P :=
      (hsol.reg.memLp_Y s hs).sub (memLp_const _)
    have hX' : MemLp (fun ω => X s ω - ∫ x, x ∂μ) 2 P :=
      (hsol.reg.memLp_X s hs).sub (memLp_const _)
    exact (lemma_pos_def_of_rv hY' (hsol.reg.measurable_X s hs)).add
      (lemma_pos_def_of_rv hX' (hsol.reg.measurable_Y s hs))
  intro t ht
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have hdiff0 : crossCorr P (X t) (Y t) j i - crossCorr P (X t) (Y t) i j =
        crossCorr P (X 0) (Y 0) j i - crossCorr P (X 0) (Y 0) i j := by
      refine const_on_Ici_of_deriv_eq_zero
        (f := fun s => crossCorr P (X s) (Y s) j i - crossCorr P (X s) (Y s) i j) ?_ ?_ ht
      · exact (continuousOn_crossCorr_entry hsol.reg hmX hmY j i).sub
          (continuousOn_crossCorr_entry hsol.reg hmX hmY i j)
      · intro s hs
        have hd1 := prop_spd_deriv hsol hs j i
        have hd2 := prop_spd_deriv hsol hs i j
        have hsymm : R s j i = R s i j := by
          have hh := (hR_psd s hs.le).isHermitian
          simpa [Matrix.conjTranspose_apply] using
            congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hh
        have hsub := hd1.sub hd2
        change HasDerivAt (fun r => crossCorr P (X r) (Y r) j i - crossCorr P (X r) (Y r) i j)
          (R s j i - R s i j) s at hsub
        rwa [hsymm, sub_self] at hsub
    rw [hJ0, Matrix.zero_apply, Matrix.zero_apply, sub_self] at hdiff0
    exact sub_eq_zero.mp hdiff0
  · intro v
    let q : ℝ → ℝ := fun s => star v ⬝ᵥ (crossCorr P (X s) (Y s)).mulVec v
    have hq_eq : ∀ s, q s = ∑ i : Fin n, ∑ j : Fin n,
        v i * crossCorr P (X s) (Y s) i j * v j := by
      intro s
      simp only [q, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      congr 1; ext i; congr 1; ext j; ring
    have hq_cont : ContinuousOn q (Set.Ici 0) := by
      have h : ContinuousOn
          (fun s => ∑ i : Fin n, ∑ j : Fin n, v i * crossCorr P (X s) (Y s) i j * v j)
          (Set.Ici 0) :=
        continuousOn_finset_sum_aux Finset.univ fun i _ =>
          continuousOn_finset_sum_aux Finset.univ fun j _ =>
            (continuousOn_const.mul (continuousOn_crossCorr_entry hsol.reg hmX hmY i j)).mul
              continuousOn_const
      exact h.congr fun s _ => hq_eq s
    have hq_deriv : ∀ s > 0, HasDerivAt q (star v ⬝ᵥ (R s).mulVec v) s := by
      intro s hs
      have hsum : HasDerivAt
          (fun r => ∑ i : Fin n, ∑ j : Fin n, v i * crossCorr P (X r) (Y r) i j * v j)
          (∑ i : Fin n, ∑ j : Fin n, v i * R s i j * v j) s := by
        refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
        have hd := prop_spd_deriv hsol hs i j
        exact (hd.const_mul (v i)).mul_const (v j)
      have hfun : q = fun r => ∑ i : Fin n, ∑ j : Fin n,
          v i * crossCorr P (X r) (Y r) i j * v j := funext hq_eq
      rw [hfun]
      refine hsum.congr_deriv ?_
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      congr 1; ext i; congr 1; ext j; ring
    have hmono : MonotoneOn q (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hq_cont ?_ ?_
      · rw [interior_Ici]
        exact fun s hs => (hq_deriv s hs).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hq_deriv s hs).deriv]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hR_psd s hs.le)).2 v
    have hq0 : q 0 = 0 := by
      simp [q, hJ0]
    rw [← hq0]
    exact hmono Set.self_mem_Ici ht ht

/-! ### Theorem 2.6: Sharp Descent and Variational Formulation of `L²`-OCD -/

/-- For any general marginal-preserving ODE solution with quadratic cost `l2Cost`, the cost
derivative simplifies to `-E_{p_t}[⟪Y, v₁⟫ + ⟪X, v₂⟫]` (Theorem 2.6). -/
theorem theorem_sharp_descent_deriv {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure (E n)}
    {X Y : ℝ → Ω → E n} {v₁ v₂ : ℝ → E n × E n → E n}
    (hsol : IsGenODESolution P μ ν X Y v₁ v₂ l2Cost) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => costFunctional l2Cost (jointLaw P X Y s))
      (-(∫ z, (⟪z.2, v₁ t z⟫_ℝ + ⟪z.1, v₂ t z⟫_ℝ) ∂jointLaw P X Y t)) t := by
  have heq : (fun s => costFunctional l2Cost (jointLaw P X Y s)) =ᶠ[𝓝 t]
      fun s => ∫ ω, l2Cost (X s ω, Y s ω) ∂P := by
    filter_upwards [Ici_mem_nhds ht] with s hs
    exact costFunctional_jointLaw_eq hsol.reg hs
  have hderiv := (hasDerivAt_integral_cost hsol.reg ht).congr_of_eventuallyEq heq
  refine hderiv.congr_deriv ?_
  let p : Measure (E n × E n) := jointLaw P X Y t
  have hZ : Measurable fun ω => (X t ω, Y t ω) :=
    (hsol.reg.measurable_X t ht.le).prodMk (hsol.reg.measurable_Y t ht.le)
  have : IsProbabilityMeasure p := isProbabilityMeasure_jointLaw hsol.reg ht.le
  have hfst_lp : MemLp (Prod.fst : E n × E n → E n) 2 p := memLp_fst_jointLaw hsol.reg ht.le
  have hsnd_lp : MemLp (Prod.snd : E n × E n → E n) 2 p := memLp_snd_jointLaw hsol.reg ht.le
  have hv1_lp : MemLp (v₁ t) 2 p := hsol.reg.memLp_v₁ t ht.le
  have hv2_lp : MemLp (v₂ t) 2 p := hsol.reg.memLp_v₂ t ht.le
  have hgx_lp : MemLp (gradX l2Cost) 2 p := memLp_gradX_of_reg_aux hsol.reg ht.le
  have hgy_lp : MemLp (gradY l2Cost) 2 p := memLp_gradY_of_reg_aux hsol.reg ht.le
  have hmap : ∫ ω, (⟪gradX l2Cost (X t ω, Y t ω), v₁ t (X t ω, Y t ω)⟫_ℝ +
      ⟪gradY l2Cost (X t ω, Y t ω), v₂ t (X t ω, Y t ω)⟫_ℝ) ∂P =
      ∫ z, (⟪gradX l2Cost z, v₁ t z⟫_ℝ + ⟪gradY l2Cost z, v₂ t z⟫_ℝ) ∂p := by
    have hsm : AEStronglyMeasurable
        (fun z => ⟪gradX l2Cost z, v₁ t z⟫_ℝ + ⟪gradY l2Cost z, v₂ t z⟫_ℝ) p :=
      (hgx_lp.aestronglyMeasurable.inner hv1_lp.aestronglyMeasurable).add
        (hgy_lp.aestronglyMeasurable.inner hv2_lp.aestronglyMeasurable)
    have hsm' : AEStronglyMeasurable
        (fun z => ⟪gradX l2Cost z, v₁ t z⟫_ℝ + ⟪gradY l2Cost z, v₂ t z⟫_ℝ)
        (P.map fun ω => (X t ω, Y t ω)) := by
      simpa only [p, jointLaw_def] using hsm
    simpa only [p, jointLaw_def] using (integral_map hZ.aemeasurable hsm').symm
  rw [hmap]
  have hsimp : (fun z : E n × E n => ⟪gradX l2Cost z, v₁ t z⟫_ℝ + ⟪gradY l2Cost z, v₂ t z⟫_ℝ) =
      fun z => (⟪z.1, v₁ t z⟫_ℝ - ⟪z.2, v₁ t z⟫_ℝ) + (⟪z.2, v₂ t z⟫_ℝ - ⟪z.1, v₂ t z⟫_ℝ) := by
    ext z
    simp [gradX_l2Cost, gradY_l2Cost, inner_sub_left]
  rw [hsimp]
  have hi11 : Integrable (fun z : E n × E n => ⟪z.1, v₁ t z⟫_ℝ) p :=
    integrable_inner_of_memLp_aux hfst_lp hv1_lp
  have hi21 : Integrable (fun z : E n × E n => ⟪z.2, v₁ t z⟫_ℝ) p :=
    integrable_inner_of_memLp_aux hsnd_lp hv1_lp
  have hi22 : Integrable (fun z : E n × E n => ⟪z.2, v₂ t z⟫_ℝ) p :=
    integrable_inner_of_memLp_aux hsnd_lp hv2_lp
  have hi12 : Integrable (fun z : E n × E n => ⟪z.1, v₂ t z⟫_ℝ) p :=
    integrable_inner_of_memLp_aux hfst_lp hv2_lp
  have hfst_sm : StronglyMeasurable[mFst n] (Prod.fst : E n × E n → E n) :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hsnd_sm : StronglyMeasurable[mSnd n] (Prod.snd : E n × E n → E n) :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hzero1 : ∫ z, ⟪z.1, v₁ t z⟫_ℝ ∂p = 0 := by
    rw [integral_inner_condExp_of_stronglyMeasurable (mFst_le n) hfst_sm hfst_lp hv1_lp]
    have hp0 : p[v₁ t | mFst n] =ᵐ[p] 0 := by
      rw [← projX_def]
      exact ((inTanSpace2_iff _ _ _).mp (hsol.in_tanSpace2 t ht.le)).2.2.1
    have h0 : (fun z : E n × E n => ⟪z.1, p[v₁ t | mFst n] z⟫_ℝ) =ᵐ[p] 0 := by
      filter_upwards [hp0] with z hz
      simp [hz]
    rw [integral_congr_ae h0]
    simp only [Pi.zero_apply, integral_zero]
  have hzero2 : ∫ z, ⟪z.2, v₂ t z⟫_ℝ ∂p = 0 := by
    rw [integral_inner_condExp_of_stronglyMeasurable (mSnd_le n) hsnd_sm hsnd_lp hv2_lp]
    have hp0 : p[v₂ t | mSnd n] =ᵐ[p] 0 := by
      rw [← projY_def]
      exact ((inTanSpace2_iff _ _ _).mp (hsol.in_tanSpace2 t ht.le)).2.2.2
    have h0 : (fun z : E n × E n => ⟪z.2, p[v₂ t | mSnd n] z⟫_ℝ) =ᵐ[p] 0 := by
      filter_upwards [hp0] with z hz
      simp [hz]
    rw [integral_congr_ae h0]
    simp only [Pi.zero_apply, integral_zero]
  have hsub1 : Integrable (fun z : E n × E n => ⟪z.1, v₁ t z⟫_ℝ - ⟪z.2, v₁ t z⟫_ℝ) p :=
    hi11.sub hi21
  have hsub2 : Integrable (fun z : E n × E n => ⟪z.2, v₂ t z⟫_ℝ - ⟪z.1, v₂ t z⟫_ℝ) p :=
    hi22.sub hi12
  rw [integral_add hsub1 hsub2, integral_sub hi11 hi21, integral_sub hi22 hi12,
    hzero1, hzero2, integral_add hi21 hi12]
  ring

/-- The penalized descent objective
`L_p(v) = -(⟪Y, v₁⟫_{L²(p)} + ⟪X, v₂⟫_{L²(p)}) + (1/2) (‖v₁‖²_{L²(p)} + ‖v₂‖²_{L²(p)})`
from Theorem 2.6. -/
noncomputable def sharpDescentObj {n : ℕ} (p : Measure (E n × E n))
    (hX : MemLp (Prod.fst : E n × E n → E n) 2 p)
    (hY : MemLp (Prod.snd : E n × E n → E n) 2 p)
    (v : Lp (E n) 2 p × Lp (E n) 2 p) : ℝ :=
  -(⟪hY.toLp Prod.snd, v.1⟫_ℝ + ⟪hX.toLp Prod.fst, v.2⟫_ℝ) +
    (1 / 2 : ℝ) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)

lemma sharpDescentObj_def {n : ℕ} (p : Measure (E n × E n))
    (hX : MemLp (Prod.fst : E n × E n → E n) 2 p)
    (hY : MemLp (Prod.snd : E n × E n → E n) 2 p)
    (v : Lp (E n) 2 p × Lp (E n) 2 p) :
    sharpDescentObj p hX hY v =
      -(⟪hY.toLp Prod.snd, v.1⟫_ℝ + ⟪hX.toLp Prod.fst, v.2⟫_ℝ) +
        (1 / 2 : ℝ) * (‖v.1‖ ^ 2 + ‖v.2‖ ^ 2) := by
  rfl

/-- Completing-the-square identity for the sharp-descent objective `L_p(v)` (Theorem 2.6). -/
theorem sharpDescentObj_eq_half_sub {n : ℕ} (p : Measure (E n × E n))
    (hX : MemLp (Prod.fst : E n × E n → E n) 2 p)
    (hY : MemLp (Prod.snd : E n × E n → E n) 2 p)
    (v : Lp (E n) 2 p × Lp (E n) 2 p) :
    sharpDescentObj p hX hY v =
      (1 / 2 : ℝ) *
        ((‖v.1 - hY.toLp Prod.snd‖ ^ 2 + ‖v.2 - hX.toLp Prod.fst‖ ^ 2) -
         (‖hY.toLp Prod.snd‖ ^ 2 + ‖hX.toLp Prod.fst‖ ^ 2)) := by
  rw [sharpDescentObj_def, norm_sub_sq_real, norm_sub_sq_real,
    real_inner_comm v.1 (hY.toLp Prod.snd), real_inner_comm v.2 (hX.toLp Prod.fst)]
  ring

/-- Sharp descent and variational formulation of `L²`-OCD (Theorem 2.6):
`(S_{p,x}[Y], S_{p,y}[X])` is the unique minimizer of `sharpDescentObj p hX hY` over
`Tan_{p,2} Π(μ, ν) = ker(P_{p,X}) × ker(P_{p,Y})`. -/
theorem theorem_sharp_descent {n : ℕ} (p : Measure (E n × E n)) [IsProbabilityMeasure p]
    (hX : MemLp (Prod.fst : E n × E n → E n) 2 p)
    (hY : MemLp (Prod.snd : E n × E n → E n) 2 p) :
    let vOpt : Lp (E n) 2 p × Lp (E n) 2 p :=
      (orthXL2 p (hY.toLp Prod.snd), orthYL2 p (hX.toLp Prod.fst))
    vOpt ∈ tanSpace2 p ∧
    (∀ v ∈ tanSpace2 p, sharpDescentObj p hX hY vOpt ≤ sharpDescentObj p hX hY v) ∧
    (∀ v ∈ tanSpace2 p, sharpDescentObj p hX hY v = sharpDescentObj p hX hY vOpt ↔ v = vOpt) ∧
    ((vOpt.1 : E n × E n → E n) =ᵐ[p] orthX p Prod.snd ∧
      (vOpt.2 : E n × E n → E n) =ᵐ[p] orthY p Prod.fst) := by
  intro vOpt
  obtain ⟨hX_mem, hX_min, hX_ae⟩ := lemma_opt_marg_pres_X hY
  obtain ⟨hY_mem, hY_min, hY_ae⟩ := lemma_opt_marg_pres_Y hX
  have hvOpt_mem : vOpt ∈ tanSpace2 p := by
    rw [mem_tanSpace2_iff]
    exact ⟨hX_mem, hY_mem⟩
  refine ⟨hvOpt_mem, ?_, ?_, hX_ae, hY_ae⟩
  · intro v hv
    rcases (mem_tanSpace2_iff).mp hv with ⟨hv1, hv2⟩
    have h1 := (hX_min v.1 hv1).1
    have h2 := (hY_min v.2 hv2).1
    rw [sharpDescentObj_eq_half_sub, sharpDescentObj_eq_half_sub,
      norm_sub_rev vOpt.1, norm_sub_rev vOpt.2, norm_sub_rev v.1, norm_sub_rev v.2]
    dsimp [vOpt]
    linarith
  · intro v hv
    rcases (mem_tanSpace2_iff).mp hv with ⟨hv1, hv2⟩
    have h1_le := (hX_min v.1 hv1).1
    have h1_eq := (hX_min v.1 hv1).2
    have h2_le := (hY_min v.2 hv2).1
    have h2_eq := (hY_min v.2 hv2).2
    rw [sharpDescentObj_eq_half_sub, sharpDescentObj_eq_half_sub,
      norm_sub_rev vOpt.1, norm_sub_rev vOpt.2, norm_sub_rev v.1, norm_sub_rev v.2]
    dsimp [vOpt]
    constructor
    · intro heq
      have heq1 : ‖hY.toLp Prod.snd - v.1‖ ^ 2 =
          ‖hY.toLp Prod.snd - orthXL2 p (hY.toLp Prod.snd)‖ ^ 2 := by linarith
      have heq2 : ‖hX.toLp Prod.fst - v.2‖ ^ 2 =
          ‖hX.toLp Prod.fst - orthYL2 p (hX.toLp Prod.fst)‖ ^ 2 := by linarith
      exact Prod.ext (h1_eq.mp heq1) (h2_eq.mp heq2)
    · intro hveq
      rw [hveq]

end Papers.arxiv_2410_08060

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cinquini, Isacco Beretta, Salvatore
   Ruggieri, Isabel Valera, "A Practical Approach to Causal Inference over Time",
   arXiv:2410.10502 (v1), https://arxiv.org/abs/2410.10502, DOI:
   https://doi.org/10.1609/aaai.v39i14.33626. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10502.Equilibration
public import PaperLib.MeasureTheory.OptimalTransport.MomentCompactness
public import PaperLib.Topology.FixedPoint.Edelstein

import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Markov Operator Contraction and Operator-Level Lasota Theorem

Formalizes the Markov transition operator, second-moment Lyapunov invariance on closed
subsets, strict `W₁` Edelstein contraction on compact Wasserstein moment balls, and the
operator-level Lasota (1989) theorem (`lasota_markovOp_invariant_distribution`) for Appendix A.4 of
`arXiv:2410.10502v1`.

## Main declarations

- `Papers.arxiv_2410_10502.MarkovSDE.markovOp`
- `Papers.arxiv_2410_10502.lasota_markovOp_invariant_distribution`

## Source correspondence

- `appendices/A-difference-equations.tex`: Section A.4.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BigOperators Papers.arxiv_2410_10502

namespace Papers.arxiv_2410_10502

/-- One-step Markov transition operator `μ ↦ ((μ : Measure E) ⊗ η).map (fun p ↦ S.step p.1 p.2)`
associated with a `MarkovSDE` and noise distribution `η`. -/
def MarkovSDE.markovOp {ι : Type*} (S : MarkovSDE ι)
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    (μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
    ProbabilityMeasure (EuclideanSpace ℝ ι) :=
  (μ.prod (⟨η, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι))).map
    (fun p ↦ S.step p.1 p.2)

lemma MarkovSDE.markovOp_def {ι : Type*} (S : MarkovSDE ι)
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    (μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
    S.markovOp η μ =
      (μ.prod (⟨η, inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ ι))).map
        (fun p ↦ S.step p.1 p.2) := rfl

@[simp] lemma MarkovSDE.toMeasure_markovOp {ι : Type*} (S : MarkovSDE ι)
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    (μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
    ((S.markovOp η μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) =
      ((μ : Measure (EuclideanSpace ℝ ι)).prod η).map (fun p ↦ S.step p.1 p.2) := rfl

lemma ae_mem_map_iff_of_aemeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) {s : Set β} (hs : MeasurableSet s) :
    (∀ᵐ y ∂(μ.map f), y ∈ s) ↔ ∀ᵐ x ∂μ, f x ∈ s := by
  simp only [ae_iff]; change (μ.map f) sᶜ = 0 ↔ μ (f ⁻¹' sᶜ) = 0
  rw [Measure.map_apply_of_aemeasurable hf hs.compl]

private lemma measurable_indicator_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {Xset : Set E} (hX : IsClosed Xset) {f : E → E}
    (hf : ContinuousOn f Xset) : Measurable (Xset.indicator f) := by
  classical
  have hrest : Measurable (Xset.domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).measurable
  have hemb : MeasurableEmbedding (Subtype.val : Xset → E) := .subtype_coe hX.measurableSet
  intro A hA
  have hpre : Xset.indicator f ⁻¹' A =
      (Subtype.val '' (Xset.domRestrict f ⁻¹' A)) ∪ (if (0 : E) ∈ A then Xsetᶜ else ∅) := by
    ext x; by_cases hx : x ∈ Xset <;> simp [hx, Set.domRestrict_apply]
  rw [hpre]
  refine (hemb.measurableSet_image.2 (hrest hA)).union ?_
  split_ifs <;> [exact hX.measurableSet.compl; exact .empty]

/-- Measurable step extension agreeing with `S.step` on `Xset × E`. -/
def closedStepMeas {ι : Type*} (S : MarkovSDE ι)
    (Xset : Set (EuclideanSpace ℝ ι)) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  Xset.indicator S.drift p.1 + Xset.indicator S.diffusion p.1 ⊙ p.2

lemma closedStepMeas_eq_step {ι : Type*} (S : MarkovSDE ι)
    (Xset : Set (EuclideanSpace ℝ ι)) {x e : EuclideanSpace ℝ ι} (hx : x ∈ Xset) :
    closedStepMeas S Xset (x, e) = S.step x e := by
  simp [closedStepMeas, hx, MarkovSDE.step_def]

lemma measurable_closedStepMeas {ι : Type*} [Finite ι] (S : MarkovSDE ι)
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset)
    (hdrift : ContinuousOn S.drift Xset) (hdiff : ContinuousOn S.diffusion Xset) :
    Measurable (closedStepMeas S Xset) := by
  let _ := Fintype.ofFinite ι
  exact ((measurable_indicator_of_continuousOn hX hdrift).comp measurable_fst).add
    (continuous_hadamard.measurable.comp
      (((measurable_indicator_of_continuousOn hX hdiff).comp measurable_fst).prodMk measurable_snd))

lemma markovOp_toMeasure_eq_map_closedStepMeas {ι : Type*} (S : MarkovSDE ι)
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    {Xset : Set (EuclideanSpace ℝ ι)} {μ : ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hμ : ∀ᵐ x ∂(μ : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) :
    ((S.markovOp η μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) =
      ((μ : Measure (EuclideanSpace ℝ ι)).prod η).map (closedStepMeas S Xset) := by
  rw [S.toMeasure_markovOp]
  exact Measure.map_congr
    ((Measure.quasiMeasurePreserving_fst.ae hμ).mono fun _ hp ↦
      (closedStepMeas_eq_step S Xset hp).symm)

lemma continuous_step_snd {ι : Type*} [Finite ι] (S : MarkovSDE ι)
    (x : EuclideanSpace ℝ ι) : Continuous fun e : EuclideanSpace ℝ ι ↦ S.step x e := by
  let _ := Fintype.ofFinite ι
  simp_rw [MarkovSDE.step_def]
  exact continuous_const.add (continuous_hadamard.comp (continuous_const.prodMk continuous_id))

lemma markovOp_ae_mem {ι : Type*} [Finite ι] (S : MarkovSDE ι)
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset)
    (hdrift : ContinuousOn S.drift Xset) (hdiff : ContinuousOn S.diffusion Xset)
    (hinv : ∀ x ∈ Xset, ∀ᵐ e ∂η, S.step x e ∈ Xset)
    {μ : ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hμ : ∀ᵐ x ∂(μ : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) :
    ∀ᵐ y ∂((S.markovOp η μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)), y ∈ Xset := by
  let _ := Fintype.ofFinite ι
  have hm := measurable_closedStepMeas S hX hdrift hdiff
  rw [markovOp_toMeasure_eq_map_closedStepMeas S hμ,
    ae_mem_map_iff_of_aemeasurable hm.aemeasurable hX.measurableSet,
    Measure.ae_prod_iff_ae_ae (hX.measurableSet.preimage hm)]
  filter_upwards [hμ] with x hx
  filter_upwards [hinv x hx] with e he
  simpa [closedStepMeas_eq_step S Xset hx] using he

private lemma isClosed_ae_mem_probabilityMeasure {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    {Xset : Set E} (hX : IsClosed Xset) :
    IsClosed {μ : ProbabilityMeasure E | ∀ᵐ x ∂(μ : Measure E), x ∈ Xset} := by
  refine isClosed_iff_clusterPt.2 fun μ hclus ↦ ?_
  let F : Filter (ProbabilityMeasure E) := 𝓝 μ ⊓ 𝓟 {ν | ∀ᵐ x ∂(ν : Measure E), x ∈ Xset}
  have : F.NeBot := hclus
  have hsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (L := F) (μ := μ) (μs := id)
    (tendsto_inf_left tendsto_id) hX
  have hev : ∀ᶠ ν : ProbabilityMeasure E in F, (ν : Measure E) Xset = 1 :=
    (Filter.Eventually.filter_mono inf_le_right (eventually_principal.2 fun _ h ↦ h)).mono
      fun ν hν ↦ (prob_compl_eq_zero_iff hX.measurableSet).1 (ae_iff.1 hν)
  have hlim1 : F.limsup (fun ν : ProbabilityMeasure E ↦ (ν : Measure E) Xset) = 1 :=
    (limsup_congr hev).trans (limsup_const (f := F) (1 : ℝ≥0∞))
  change F.limsup (fun ν : ProbabilityMeasure E ↦ (ν : Measure E) Xset) ≤ (μ : Measure E) Xset
    at hsup
  rw [hlim1] at hsup
  exact ae_iff.2 ((prob_compl_eq_zero_iff hX.measurableSet).2 (le_antisymm prob_le_one hsup))

private lemma isClosed_ae_mem_wassersteinSpace {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [StandardBorelSpace E]
    {Xset : Set E} (hX : IsClosed Xset) :
    IsClosed {μ : TauCeti.WassersteinSpace 1 E |
      ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), x ∈ Xset} :=
  (isClosed_ae_mem_probabilityMeasure hX).preimage
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

private lemma integrable_step_norm_sq {ι : Type*} [Fintype ι] (S : MarkovSDE ι)
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 2 η) (x : EuclideanSpace ℝ ι) :
    Integrable (fun e : EuclideanSpace ℝ ι ↦ ‖S.step x e‖ ^ 2) η := by
  have hm : MemLp (fun e : EuclideanSpace ℝ ι ↦ S.step x e) 2 η := by
    refine ((memLp_const ‖S.drift x‖).add (hη.memLp_id.norm.const_mul ‖S.diffusion x‖)).mono
      (continuous_step_snd S x).aestronglyMeasurable (ae_of_all _ fun e ↦ ?_)
    have hb := (norm_add_le (S.drift x) _).trans
      (add_le_add le_rfl (norm_hadamard_le (S.diffusion x) e))
    simpa [MarkovSDE.step_def, Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖S.drift x‖ + ‖S.diffusion x‖ * ‖e‖)] using hb
  exact (memLp_two_iff_integrable_sq_norm (continuous_step_snd S x).aestronglyMeasurable).1 hm

private lemma hasFiniteMoment_two_and_moment_le_markovOp {ι : Type*} [Fintype ι]
    (S : MarkovSDE ι) {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 2 η) {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset)
    (hdrift : ContinuousOn S.drift Xset) (hdiff : ContinuousOn S.diffusion Xset)
    {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hiii2 : ∀ x ∈ Xset, ∫ e, ‖S.step x e‖ ^ 2 ∂η ≤ α * ‖x‖ ^ 2 + β)
    {μ : ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hμ_supp : ∀ᵐ x ∂(μ : Measure (EuclideanSpace ℝ ι)), x ∈ Xset)
    (hμ_mom : TauCeti.HasFiniteMoment 2 (μ : Measure (EuclideanSpace ℝ ι))) :
    TauCeti.HasFiniteMoment 2
        ((S.markovOp η μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          Measure (EuclideanSpace ℝ ι)) ∧
      moment 2 ((S.markovOp η μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
        Measure (EuclideanSpace ℝ ι)) ≤
        α * moment 2 (μ : Measure (EuclideanSpace ℝ ι)) + β := by
  let E := EuclideanSpace ℝ ι; let mμ : Measure E := (μ : Measure E)
  have hm_step := measurable_closedStepMeas S hX hdrift hdiff
  have hd2 : Measurable fun y : E ↦ edist (0 : E) y ^ (2 : ℝ) :=
    (measurable_const.edist measurable_id).pow_const 2
  have hbound_lin : ∫⁻ y, edist (0 : E) y ^ (2 : ℝ)
      ∂((S.markovOp η μ : ProbabilityMeasure E) : Measure E) ≤
      ENNReal.ofReal α * (∫⁻ x, edist (0 : E) x ^ (2 : ℝ) ∂mμ) + ENNReal.ofReal β := by
    rw [markovOp_toMeasure_eq_map_closedStepMeas S hμ_supp, lintegral_map hd2 hm_step]
    rw [lintegral_prod (fun z : E × E ↦ edist (0 : E) (closedStepMeas S Xset z) ^ (2 : ℝ))
      (hd2.comp hm_step).aemeasurable]
    calc ∫⁻ x, ∫⁻ e, edist (0 : E) (closedStepMeas S Xset (x, e)) ^ (2 : ℝ) ∂η ∂mμ
        ≤ ∫⁻ x, (ENNReal.ofReal α * edist (0 : E) x ^ (2 : ℝ) + ENNReal.ofReal β) ∂mμ := by
          refine lintegral_mono_ae (hμ_supp.mono fun x hx ↦ ?_)
          have hcongr : ∫⁻ e, edist (0 : E) (closedStepMeas S Xset (x, e)) ^ (2 : ℝ) ∂η =
              ∫⁻ e, ENNReal.ofReal (‖S.step x e‖ ^ 2) ∂η := lintegral_congr fun e ↦ by
            rw [closedStepMeas_eq_step S Xset hx, edist_dist, dist_zero_left,
              ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast]; simp
          rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (integrable_step_norm_sq S hη x)
            (ae_of_all _ fun _ ↦ sq_nonneg _)]
          refine (ENNReal.ofReal_le_ofReal (hiii2 x hx)).trans_eq ?_
          rw [ENNReal.ofReal_add (mul_nonneg hα0 (sq_nonneg _)) hβ0, ENNReal.ofReal_mul hα0,
            ENNReal.ofReal_pow (norm_nonneg _), ← dist_zero_left x, ← edist_dist,
            ← ENNReal.rpow_natCast]; simp
      _ = ENNReal.ofReal α * (∫⁻ x, edist (0 : E) x ^ (2 : ℝ) ∂mμ) + ENNReal.ofReal β := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hd2, lintegral_const,
            measure_univ, mul_one]
  have hμ_ne : ∫⁻ x, edist (0 : E) x ^ (2 : ℝ) ∂mμ ≠ ∞ := by
    simpa only [ENNReal.toReal_ofNat] using (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      two_ne_zero ENNReal.ofNat_ne_top (0 : E) mμ).1 hμ_mom
  have hrhs_ne : ENNReal.ofReal α * (∫⁻ x, edist (0 : E) x ^ (2 : ℝ) ∂mμ) +
      ENNReal.ofReal β ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_ne, ENNReal.ofReal_ne_top⟩
  have hmarkov_mom : TauCeti.HasFiniteMoment 2
      ((S.markovOp η μ : ProbabilityMeasure E) : Measure E) :=
    (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
      (0 : E) _).2
      (by simpa only [ENNReal.toReal_ofNat] using ne_top_of_le_ne_top hrhs_ne hbound_lin)
  refine ⟨hmarkov_mom, ?_⟩
  rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by simp, moment_toReal_eq_toReal_lintegral hmarkov_mom,
    moment_toReal_eq_toReal_lintegral hμ_mom]
  have hle_real := ENNReal.toReal_mono hrhs_ne hbound_lin
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_ne) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0, ENNReal.toReal_ofReal hβ0] at hle_real
  simpa only [ENNReal.toReal_ofNat] using hle_real

private lemma integrable_step_diff_norm {ι : Type*} [Fintype ι] (S : MarkovSDE ι)
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 1 η) (x y : EuclideanSpace ℝ ι) :
    Integrable (fun e : EuclideanSpace ℝ ι ↦ ‖S.step x e - S.step y e‖) η := by
  have hcont : Continuous (fun e : EuclideanSpace ℝ ι ↦ ‖S.step x e - S.step y e‖) :=
    ((continuous_step_snd S x).sub (continuous_step_snd S y)).norm
  refine ((integrable_const ‖S.drift x - S.drift y‖).add
    ((memLp_one_iff_integrable.1 hη.memLp_id.norm).const_mul ‖S.diffusion x - S.diffusion y‖)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun e ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), show S.step x e - S.step y e =
    (S.drift x - S.drift y) + (S.diffusion x - S.diffusion y) ⊙ e by
      simp only [MarkovSDE.step_def, hadamard_sub_left]; abel]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_hadamard_le _ _))

private lemma wassersteinEDist_markovOp_lt {ι : Type*} [Fintype ι] (S : MarkovSDE ι)
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 1 η) {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset)
    (hdrift : ContinuousOn S.drift Xset) (hdiff : ContinuousOn S.diffusion Xset)
    (hiii1 : ∀ x ∈ Xset, ∀ y ∈ Xset, x ≠ y → ∫ e, ‖S.step x e - S.step y e‖ ∂η < ‖x - y‖)
    {μ ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ ι)}
    (hμ_supp : ∀ᵐ x ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)), x ∈ Xset)
    (hν_supp : ∀ᵐ y ∂((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)), y ∈ Xset)
    (hne : μ ≠ ν) :
    TauCeti.wassersteinEDist 1
        ((S.markovOp η (μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))
        ((S.markovOp η (ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
          ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) <
      TauCeti.wassersteinEDist 1
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι))
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) := by
  let E := EuclideanSpace ℝ ι
  let mμ : Measure E := ((μ : ProbabilityMeasure E) : Measure E)
  let mν : Measure E := ((ν : ProbabilityMeasure E) : Measure E)
  have hm_step := measurable_closedStepMeas S hX hdrift hdiff
  obtain ⟨π, hπ, hopt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top mμ mν ⟨mμ.prod mν, TauCeti.isCoupling_prod mμ mν⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hW_ne_top := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  have hπ_lin : ∫⁻ z : E × E, edist z.1 z.2 ∂π = TauCeti.wassersteinEDist 1 mμ mν := by
    rw [← hopt, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]; simp
  have hz_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π := by
    refine ⟨(continuous_fst.sub continuous_snd).norm.aestronglyMeasurable, ?_⟩
    have heq : (fun z : E × E ↦ ‖‖z.1 - z.2‖‖ₑ) = fun z : E × E ↦ edist z.1 z.2 := by
      ext z; rw [Real.eNorm_eq_ofReal (norm_nonneg _), edist_dist, dist_eq_norm]
    rw [HasFiniteIntegral, heq, hπ_lin]; exact hW_ne_top.lt_top
  have hπ_supp : ∀ᵐ z ∂π, z.1 ∈ Xset ∧ z.2 ∈ Xset :=
    (hπ.measurePreserving_fst.quasiMeasurePreserving.ae hμ_supp).and
      (hπ.measurePreserving_snd.quasiMeasurePreserving.ae hν_supp)
  have hD_pos : 0 < π {z : E × E | z.1 ∈ Xset ∧ z.2 ∈ Xset ∧ z.1 ≠ z.2} := by
    rw [pos_iff_ne_zero]; intro hD0; apply hne
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    have hD_ae : ∀ᵐ z : E × E ∂π, ¬ (z.1 ∈ Xset ∧ z.2 ∈ Xset ∧ z.1 ≠ z.2) := by
      rw [ae_iff]; simpa only [not_not] using hD0
    have hae_eq : (Prod.fst : E × E → E) =ᵐ[π] Prod.snd := by
      filter_upwards [hπ_supp, hD_ae] with z ⟨h1, h2⟩ hnot
      by_contra hne_z; exact hnot ⟨h1, h2, hne_z⟩
    exact hπ.fst_eq.symm.trans ((Measure.map_congr hae_eq).trans hπ.snd_eq)
  let stepPair : (E × E) × E → E × E := fun w ↦
    (closedStepMeas S Xset (w.1.1, w.2), closedStepMeas S Xset (w.1.2, w.2))
  have hstep_pair_meas : Measurable stepPair :=
    (hm_step.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (hm_step.comp (measurable_fst.snd.prodMk measurable_snd))
  have hπtilde : TauCeti.IsCoupling ((π.prod η).map stepPair)
      ((S.markovOp η (μ : ProbabilityMeasure E) : ProbabilityMeasure E) : Measure E)
      ((S.markovOp η (ν : ProbabilityMeasure E) : ProbabilityMeasure E) : Measure E) := by
    rw [markovOp_toMeasure_eq_map_closedStepMeas S hμ_supp,
      markovOp_toMeasure_eq_map_closedStepMeas S hν_supp]
    exact hπ.map_prod η hm_step hm_step
  let H_enn : E × E → ℝ≥0∞ := fun z ↦
    ∫⁻ e : E, edist (closedStepMeas S Xset (z.1, e)) (closedStepMeas S Xset (z.2, e)) ∂η
  have hW_markov_le : TauCeti.wassersteinEDist 1
      ((S.markovOp η (μ : ProbabilityMeasure E) : ProbabilityMeasure E) : Measure E)
      ((S.markovOp η (ν : ProbabilityMeasure E) : ProbabilityMeasure E) : Measure E) ≤
      ∫⁻ z : E × E, H_enn z ∂π := by
    calc TauCeti.wassersteinEDist 1 _ _
        ≤ eLpNorm (fun z : E × E ↦ edist z.1 z.2) 1 ((π.prod η).map stepPair) :=
          TauCeti.wassersteinEDist_le hπtilde 1
      _ = ∫⁻ z : E × E, edist z.1 z.2 ∂((π.prod η).map stepPair) := by
          rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]; simp
      _ = ∫⁻ z : E × E, H_enn z ∂π :=
          (lintegral_map measurable_edist hstep_pair_meas).trans
            (lintegral_prod _ (measurable_edist.comp hstep_pair_meas).aemeasurable)
  let H : E × E → ℝ := fun z ↦ (H_enn z).toReal
  have hH_meas : Measurable H :=
    (measurable_edist.comp hstep_pair_meas).lintegral_prod_right'.ennreal_toReal
  have hH_eq : ∀ z : E × E, z.1 ∈ Xset → z.2 ∈ Xset →
      H_enn z = ENNReal.ofReal (∫ e, ‖S.step z.1 e - S.step z.2 e‖ ∂η) ∧
      H z = ∫ e, ‖S.step z.1 e - S.step z.2 e‖ ∂η := fun z hz1 hz2 ↦ by
    have hlin_z : H_enn z = ENNReal.ofReal (∫ e, ‖S.step z.1 e - S.step z.2 e‖ ∂η) := by
      have hcongr : H_enn z = ∫⁻ e, ENNReal.ofReal ‖S.step z.1 e - S.step z.2 e‖ ∂η :=
        lintegral_congr fun e ↦ by
          rw [closedStepMeas_eq_step S Xset hz1, closedStepMeas_eq_step S Xset hz2,
            edist_dist, dist_eq_norm]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (integrable_step_diff_norm S hη z.1 z.2)
        (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact ⟨hlin_z, by dsimp [H]; rw [hlin_z, ENNReal.toReal_ofReal
      (integral_nonneg fun _ ↦ norm_nonneg _)]⟩
  have hH_le : ∀ᵐ z ∂π, H z ≤ ‖z.1 - z.2‖ := by
    filter_upwards [hπ_supp] with z ⟨hz1, hz2⟩
    rw [(hH_eq z hz1 hz2).2]
    by_cases hzeq : z.1 = z.2 <;> [simp [hzeq]; exact (hiii1 z.1 hz1 z.2 hz2 hzeq).le]
  have hH_int : Integrable H π := hz_int.mono' hH_meas.aestronglyMeasurable
    (hH_le.mono fun z hz ↦ by rwa [Real.norm_of_nonneg ENNReal.toReal_nonneg])
  have hΔ_pos : 0 < ∫ z : E × E, (‖z.1 - z.2‖ - H z) ∂π := by
    refine (integral_pos_iff_support_of_nonneg_ae (hH_le.mono fun _ h ↦ sub_nonneg.2 h)
      (hz_int.sub hH_int)).2 (hD_pos.trans_le (measure_mono fun z ⟨hz1, hz2, hzne⟩ ↦ ?_))
    rw [Function.mem_support, ne_eq, sub_eq_zero, (hH_eq z hz1 hz2).2]
    exact (hiii1 z.1 hz1 z.2 hz2 hzne).ne'
  have hH_lt_int : ∫ z : E × E, H z ∂π < ∫ z : E × E, ‖z.1 - z.2‖ ∂π := by
    rw [integral_sub hz_int hH_int] at hΔ_pos; linarith
  have hlin_H : ∫⁻ z : E × E, H_enn z ∂π = ENNReal.ofReal (∫ z : E × E, H z ∂π) := by
    have hcongr : H_enn =ᵐ[π] fun z ↦ ENNReal.ofReal (H z) :=
      hπ_supp.mono fun z ⟨hz1, hz2⟩ ↦ by dsimp; rw [(hH_eq z hz1 hz2).1, (hH_eq z hz1 hz2).2]
    rw [lintegral_congr_ae hcongr,
      ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
  have hlin_norm : ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ∂π) =
      TauCeti.wassersteinEDist 1 mμ mν := by
    rw [ofReal_integral_eq_lintegral_ofReal hz_int (ae_of_all _ fun _ ↦ norm_nonneg _),
      show (fun z : E × E ↦ ENNReal.ofReal ‖z.1 - z.2‖) = fun z : E × E ↦ edist z.1 z.2 from
        funext fun z ↦ by rw [edist_dist, dist_eq_norm], hπ_lin]
  calc TauCeti.wassersteinEDist 1 _ _ ≤ ∫⁻ z : E × E, H_enn z ∂π := hW_markov_le
    _ = ENNReal.ofReal (∫ z : E × E, H z ∂π) := hlin_H
    _ < ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ∂π) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
          (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg) hH_lt_int)).2 hH_lt_int
    _ = TauCeti.wassersteinEDist 1 mμ mν := hlin_norm

private lemma hasFiniteMoment_one_markovOp {ι : Type*} [Fintype ι] (S : MarkovSDE ι)
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 2 η) {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset)
    (hdrift : ContinuousOn S.drift Xset) (hdiff : ContinuousOn S.diffusion Xset)
    (hiii1 : ∀ x ∈ Xset, ∀ y ∈ Xset, x ≠ y → ∫ e, ‖S.step x e - S.step y e‖ ∂η < ‖x - y‖)
    {α β : ℝ} (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hiii2 : ∀ x ∈ Xset, ∫ e, ‖S.step x e‖ ^ 2 ∂η ≤ α * ‖x‖ ^ 2 + β)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ Xset)
    {μ : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ ι)}
    (hμ_supp : ∀ᵐ x ∂((μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι)), x ∈ Xset) :
    TauCeti.HasFiniteMoment 1
      ((S.markovOp η (μ : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
        ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) := by
  let E := EuclideanSpace ℝ ι
  let δ₀ : TauCeti.WassersteinSpace 1 E := TauCeti.WassersteinSpace.mk (diracProba x₀)
    (by simpa [diracProba] using TauCeti.hasFiniteMoment_dirac 1 x₀)
  have hδ₀_supp : ∀ᵐ x ∂((δ₀ : ProbabilityMeasure E) : Measure E), x ∈ Xset := by
    rw [TauCeti.WassersteinSpace.coe_mk]; simpa [diracProba] using hx₀
  have hδ₀_mom2 : TauCeti.HasFiniteMoment 2 ((δ₀ : ProbabilityMeasure E) : Measure E) := by
    rw [TauCeti.WassersteinSpace.coe_mk]
    simpa [diracProba] using TauCeti.hasFiniteMoment_dirac 2 x₀
  have hη1 : TauCeti.HasFiniteMoment 1 η := hasFiniteMoment_mono_exponent one_le_two hη
  have hTδ_ne : TauCeti.wassersteinEDist 1
      ((S.markovOp η (δ₀ : ProbabilityMeasure E) : ProbabilityMeasure E) : Measure E)
      (Measure.dirac x₀) ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ _).1
      (hasFiniteMoment_mono_exponent one_le_two
        (hasFiniteMoment_two_and_moment_le_markovOp S hη hX hdrift hdiff hα0 hβ0 hiii2
          hδ₀_supp hδ₀_mom2).1)
  have hle_mu : TauCeti.wassersteinEDist 1
      ((S.markovOp η (μ : ProbabilityMeasure E) : ProbabilityMeasure E) : Measure E)
      ((S.markovOp η (δ₀ : ProbabilityMeasure E) : ProbabilityMeasure E) : Measure E) ≤
      TauCeti.wassersteinEDist 1 ((μ : ProbabilityMeasure E) : Measure E)
        ((δ₀ : ProbabilityMeasure E) : Measure E) := by
    by_cases h : μ = δ₀
    · subst h; simp
    · exact (wassersteinEDist_markovOp_lt S hη1 hX hdrift hdiff hiii1 hμ_supp hδ₀_supp h).le
  have htri : TauCeti.wassersteinEDist 1 (Measure.dirac x₀)
      ((S.markovOp η (μ : ProbabilityMeasure E) : ProbabilityMeasure E) : Measure E) ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top
        (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ δ₀) hle_mu, hTδ_ne⟩)
      (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _)
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ _).2 htri

private lemma edelstein_on_momentBall_supported {ι : Type*} [Fintype ι] (S : MarkovSDE ι)
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 2 η) {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset)
    (hXne : Xset.Nonempty) (hdrift : ContinuousOn S.drift Xset)
    (hdiff : ContinuousOn S.diffusion Xset)
    (hinv : ∀ x ∈ Xset, ∀ᵐ e ∂η, S.step x e ∈ Xset)
    (hiii1 : ∀ x ∈ Xset, ∀ y ∈ Xset, x ≠ y → ∫ e, ‖S.step x e - S.step y e‖ ∂η < ‖x - y‖)
    {α β : ℝ} (hα : α < 1)
    (hiii2 : ∀ x ∈ Xset, ∫ e, ‖S.step x e‖ ^ 2 ∂η ≤ α * ‖x‖ ^ 2 + β) :
    ∃ μ_inf : ProbabilityMeasure (EuclideanSpace ℝ ι),
      (∀ᵐ x ∂(μ_inf : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) ∧
      TauCeti.HasFiniteMoment 2 (μ_inf : Measure (EuclideanSpace ℝ ι)) ∧
      S.markovOp η μ_inf = μ_inf ∧
      ∀ ν₀ : ProbabilityMeasure (EuclideanSpace ℝ ι),
        (∀ᵐ x ∂(ν₀ : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) →
        TauCeti.HasFiniteMoment 2 (ν₀ : Measure (EuclideanSpace ℝ ι)) →
        Tendsto (fun t ↦ (S.markovOp η)^[t] ν₀) atTop (𝓝 μ_inf) := by
  let E := EuclideanSpace ℝ ι; let α' : ℝ := max α 0; let β' : ℝ := max β 1
  have hα'0 : 0 ≤ α' := le_max_right _ _
  have hα'1 : α' < 1 := max_lt hα zero_lt_one
  have hβ'0 : 0 < β' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hiii2' : ∀ x ∈ Xset, ∫ e, ‖S.step x e‖ ^ 2 ∂η ≤ α' * ‖x‖ ^ 2 + β' := fun x hx ↦ by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left α 0) (sq_nonneg ‖x‖)
    linarith [hiii2 x hx, le_max_left β 1]
  have hη1 : TauCeti.HasFiniteMoment 1 η := hasFiniteMoment_mono_exponent one_le_two hη
  obtain ⟨x₀, hx₀⟩ := hXne
  let K₀ : ℝ := max (β' / (1 - α')) (‖x₀‖ ^ 2)
  have hK₀_ge : β' / (1 - α') ≤ K₀ := le_max_left _ _
  let B (K : ℝ) : Set (TauCeti.WassersteinSpace 1 E) :=
    wassersteinMomentBall (E := E) 1 2 K ∩
      {μ : TauCeti.WassersteinSpace 1 E | ∀ᵐ x ∂((μ : ProbabilityMeasure E) : Measure E), x ∈ Xset}
  have hB_compact (K : ℝ) : IsCompact (B K) :=
    (isCompact_wassersteinMomentBall (E := E) (by norm_num : (1 : ℝ≥0∞) < 2)
      ENNReal.ofNat_ne_top K).inter_right (isClosed_ae_mem_wassersteinSpace hX)
  let δ₀ : TauCeti.WassersteinSpace 1 E := TauCeti.WassersteinSpace.mk (diracProba x₀)
    (by simpa [diracProba] using TauCeti.hasFiniteMoment_dirac 1 x₀)
  have hδ₀_mem (K : ℝ) (hK : ‖x₀‖ ^ 2 ≤ K) : δ₀ ∈ B K := by
    refine ⟨mem_wassersteinMomentBall_iff.2 ⟨?_, ?_⟩, ?_⟩
    · rw [TauCeti.WassersteinSpace.coe_mk]
      simpa [diracProba] using TauCeti.hasFiniteMoment_dirac 2 x₀
    · rw [TauCeti.WassersteinSpace.coe_mk]; simpa [diracProba, moment_dirac] using hK
    · change ∀ᵐ x ∂((δ₀ : ProbabilityMeasure E) : Measure E), x ∈ Xset
      rw [TauCeti.WassersteinSpace.coe_mk]; simpa [diracProba] using hx₀
  let stepBall (K : ℝ) (hK : β' / (1 - α') ≤ K) (μ : B K) : B K :=
    let hres := hasFiniteMoment_two_and_moment_le_markovOp S hη hX hdrift hdiff hα'0 hβ'0.le
      hiii2' μ.2.2 (hasFiniteMoment_of_mem_wassersteinMomentBall μ.2.1)
    let hm1 := hasFiniteMoment_one_markovOp S hη hX hdrift hdiff hiii1 hα'0 hβ'0.le hiii2' hx₀
      μ.2.2
    ⟨TauCeti.WassersteinSpace.mk (S.markovOp η (μ.1 : ProbabilityMeasure E)) hm1,
      mem_wassersteinMomentBall_iff.2 ⟨by rw [TauCeti.WassersteinSpace.coe_mk]; exact hres.1, by
        simp only [TauCeti.WassersteinSpace.coe_mk, ENNReal.toReal_ofNat]
        have hm2_le : moment 2 ((μ.1 : ProbabilityMeasure E) : Measure E) ≤ K := by
          simpa only [ENNReal.toReal_ofNat] using moment_le_of_mem_wassersteinMomentBall μ.2.1
        have hstep := add_le_add (mul_le_mul_of_nonneg_left hm2_le hα'0) (le_refl β')
        have hK_inv : α' * K + β' ≤ K := by linarith [(div_le_iff₀ (sub_pos.2 hα'1)).1 hK]
        exact hres.2.trans (hstep.trans hK_inv)⟩,
      by change ∀ᵐ y ∂((TauCeti.WassersteinSpace.mk _ hm1 : ProbabilityMeasure E) : Measure E), _
         rw [TauCeti.WassersteinSpace.coe_mk]; exact markovOp_ae_mem S hX hdrift hdiff hinv μ.2.2⟩
  have hstep_contr (K : ℝ) (hK : β' / (1 - α') ≤ K) : IsEdelsteinContractive (stepBall K hK) := by
    intro μ ν hne
    have hW_lt := wassersteinEDist_markovOp_lt S hη1 hX hdrift hdiff hiii1 μ.2.2 ν.2.2
      (fun h ↦ hne (Subtype.ext h))
    have hW_ne := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ.1 ν.1
    change dist (stepBall K hK μ).1 (stepBall K hK ν).1 < dist μ.1 ν.1
    simp only [TauCeti.WassersteinSpace.dist_def, stepBall, TauCeti.WassersteinSpace.coe_mk]
    exact ENNReal.toReal_strict_mono hW_ne hW_lt
  have hcomp0 : CompactSpace (B K₀) := isCompact_iff_compactSpace.1 (hB_compact K₀)
  have hne0 : Nonempty (B K₀) := ⟨⟨δ₀, hδ₀_mem K₀ (le_max_right _ _)⟩⟩
  let μ_star := (hstep_contr K₀ hK₀_ge).fixedPoint
  have hmarkov_star : S.markovOp η (μ_star.1 : ProbabilityMeasure E) =
      (μ_star.1 : ProbabilityMeasure E) := by
    simpa [stepBall] using congrArg (fun z : B K₀ ↦ (z.1 : ProbabilityMeasure E))
      (hstep_contr K₀ hK₀_ge).isFixedPt_fixedPoint.eq
  refine ⟨(μ_star.1 : ProbabilityMeasure E), μ_star.2.2,
    hasFiniteMoment_of_mem_wassersteinMomentBall μ_star.2.1, hmarkov_star, ?_⟩
  intro ν₀ hν₀_supp hν₀_mom2
  let K₁ : ℝ := max K₀ (moment 2 (ν₀ : Measure E))
  have hK₁_ge : β' / (1 - α') ≤ K₁ := hK₀_ge.trans (le_max_left _ _)
  have hcomp1 : CompactSpace (B K₁) := isCompact_iff_compactSpace.1 (hB_compact K₁)
  have hne1 : Nonempty (B K₁) := ⟨⟨δ₀, hδ₀_mem K₁ ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  let hE1 := hstep_contr K₁ hK₁_ge
  let μ_star1 : B K₁ :=
    ⟨μ_star.1, wassersteinMomentBall_mono_radius 1 2 (le_max_left _ _) μ_star.2.1, μ_star.2.2⟩
  have hfix1 : Function.IsFixedPt (stepBall K₁ hK₁_ge) μ_star1 := by
    apply Subtype.ext; apply TauCeti.WassersteinSpace.ext
    simpa [stepBall, μ_star1] using hmarkov_star
  let ν₀_pt : B K₁ := ⟨TauCeti.WassersteinSpace.mk ν₀ (hasFiniteMoment_mono_exponent one_le_two
    hν₀_mom2), mem_wassersteinMomentBall_iff.2 ⟨by
      rw [TauCeti.WassersteinSpace.coe_mk]; exact hν₀_mom2, by
      simpa only [TauCeti.WassersteinSpace.coe_mk, ENNReal.toReal_ofNat] using
        le_max_right K₀ (moment 2 (ν₀ : Measure E))⟩,
    by change ∀ᵐ x ∂((TauCeti.WassersteinSpace.mk ν₀ _ : ProbabilityMeasure E) : Measure E), _
       rw [TauCeti.WassersteinSpace.coe_mk]; exact hν₀_supp⟩
  have horbit := hE1.tendsto_iterate_of_compactSpace ν₀_pt
  rw [← hE1.eq_fixedPoint_of_isFixedPt hfix1] at horbit
  have hcont_proj : Continuous (fun z : B K₁ ↦ (z.1 : ProbabilityMeasure E)) :=
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.comp continuous_subtype_val
  have hiter_eq : ∀ t : ℕ, (((stepBall K₁ hK₁_ge)^[t] ν₀_pt).1 : ProbabilityMeasure E) =
      (S.markovOp η)^[t] ν₀ := by
    intro t; induction t with
    | zero => simp only [Function.iterate_zero_apply, ν₀_pt, TauCeti.WassersteinSpace.coe_mk]
    | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        simp only [stepBall, TauCeti.WassersteinSpace.coe_mk]
  simpa only [Function.comp_def, hiter_eq, μ_star1] using
    (hcont_proj.tendsto μ_star1).comp horbit

private lemma abs_integral_sub_lt_of_coupling {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (f : BoundedContinuousFunction E ℝ) (μ₁ μ₂ : ProbabilityMeasure E)
    {π : Measure (E × E)} (hct : TauCeti.IsCoupling π (μ₁ : Measure E) (μ₂ : Measure E))
    {ε : ℝ} (hε : 0 < ε) (hdiag : MeasurableSet {z : E × E | z.1 ≠ z.2})
    (hδt : π {z : E × E | z.1 ≠ z.2} ≤ ENNReal.ofReal (ε / (4 * (‖f‖ + 1)))) :
    ‖∫ x, f x ∂(μ₁ : Measure E) - ∫ x, f x ∂(μ₂ : Measure E)‖ < ε / 2 := by
  have : IsProbabilityMeasure π := hct.isProbabilityMeasure
  have hint1 : Integrable (fun z : E × E ↦ f z.1) π := Integrable.of_bound (μ := π)
    (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun z ↦ f.norm_coe_le_norm z.1)
  have hint2 : Integrable (fun z : E × E ↦ f z.2) π := Integrable.of_bound (μ := π)
    (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun z ↦ f.norm_coe_le_norm z.2)
  have hind_int : Integrable ({z : E × E | z.1 ≠ z.2}.indicator fun _ ↦ 2 * ‖f‖) π :=
    (integrable_const (μ := π) (2 * ‖f‖)).indicator hdiag
  rw [← hct.integral_comp_fst f.continuous.aestronglyMeasurable,
    ← hct.integral_comp_snd f.continuous.aestronglyMeasurable, ← integral_sub hint1 hint2]
  have hnorm_le : ‖∫ z, (f z.1 - f z.2) ∂π‖ ≤ π.real {z : E × E | z.1 ≠ z.2} * (2 * ‖f‖) := by
    calc ‖∫ z, (f z.1 - f z.2) ∂π‖ ≤ ∫ z, ‖f z.1 - f z.2‖ ∂π := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ({w : E × E | w.1 ≠ w.2}.indicator fun _ ↦ 2 * ‖f‖) z ∂π :=
          integral_mono (hint1.sub hint2).norm hind_int fun z ↦ by
            by_cases hz : z.1 = z.2
            · simp [hz]
            · simp only [Set.indicator_of_mem (show z ∈ {w : E × E | w.1 ≠ w.2} from hz)]
              exact (norm_sub_le _ _).trans
                (by linarith [f.norm_coe_le_norm z.1, f.norm_coe_le_norm z.2])
      _ = π.real {z : E × E | z.1 ≠ z.2} * (2 * ‖f‖) := by
          rw [integral_indicator hdiag, setIntegral_const, smul_eq_mul]
  have hreal_le : π.real {z : E × E | z.1 ≠ z.2} ≤ ε / (4 * (‖f‖ + 1)) := by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hδt
  have hlt2 : ‖f‖ / (‖f‖ + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  calc ‖∫ z, (f z.1 - f z.2) ∂π‖ ≤ π.real {z : E × E | z.1 ≠ z.2} * (2 * ‖f‖) := hnorm_le
    _ ≤ (ε / (4 * (‖f‖ + 1))) * (2 * ‖f‖) := mul_le_mul_of_nonneg_right hreal_le (by positivity)
    _ = (ε / 2) * (‖f‖ / (‖f‖ + 1)) := by field_simp; ring
    _ < (ε / 2) * 1 := mul_lt_mul_of_pos_left hlt2 (half_pos hε)
    _ = ε / 2 := mul_one _

private lemma markovOp_iterate_tendsto_of_ae_mem {ι : Type*} [Fintype ι] (S : MarkovSDE ι)
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset) (hXne : Xset.Nonempty)
    (hdrift : ContinuousOn S.drift Xset) (hdiff : ContinuousOn S.diffusion Xset)
    (hinv : ∀ x ∈ Xset, ∀ᵐ e ∂η, S.step x e ∈ Xset)
    {μ_inf : ProbabilityMeasure (EuclideanSpace ℝ ι)}
    (hconv_mom2 : ∀ ν₀ : ProbabilityMeasure (EuclideanSpace ℝ ι),
      (∀ᵐ x ∂(ν₀ : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) →
      TauCeti.HasFiniteMoment 2 (ν₀ : Measure (EuclideanSpace ℝ ι)) →
      Tendsto (fun t ↦ (S.markovOp η)^[t] ν₀) atTop (𝓝 μ_inf))
    (μ₀ : ProbabilityMeasure (EuclideanSpace ℝ ι))
    (hμ₀_supp : ∀ᵐ x ∂(μ₀ : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) :
    Tendsto (fun t ↦ (S.markovOp η)^[t] μ₀) atTop (𝓝 μ_inf) := by
  classical
  let E := EuclideanSpace ℝ ι
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f; rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨x₀, hx₀⟩ := hXne
  have htail_lim : Tendsto (fun n : ℕ ↦ (μ₀ : Measure E) {x | (n : ℝ) < ‖x - x₀‖})
      atTop (𝓝 0) := by
    have hanti : Antitone fun n : ℕ ↦ {x : E | (n : ℝ) < ‖x - x₀‖} :=
      fun m n hmn x (hx : (n : ℝ) < ‖x - x₀‖) ↦ lt_of_le_of_lt (by exact_mod_cast hmn) hx
    have hmeas : ∀ n : ℕ, NullMeasurableSet {x : E | (n : ℝ) < ‖x - x₀‖} (μ₀ : Measure E) :=
      fun n ↦ (isOpen_lt continuous_const
        (continuous_id.sub continuous_const).norm).measurableSet.nullMeasurableSet
    have hinter : (⋂ n : ℕ, {x : E | (n : ℝ) < ‖x - x₀‖}) = ∅ := by
      ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall]
      simpa using exists_nat_ge ‖x - x₀‖
    simpa [Function.comp_def, hinter] using
      tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  let δ : ℝ≥0∞ := ENNReal.ofReal (ε / (4 * (‖f‖ + 1)))
  obtain ⟨R, hR⟩ := (ENNReal.tendsto_nhds_zero.1 htail_lim δ
    (ENNReal.ofReal_pos.2 (div_pos hε (by positivity)))).exists
  let T_R : E → E := fun x ↦ if ‖x - x₀‖ ≤ (R : ℝ) then x else x₀
  have hT_meas : Measurable T_R := Measurable.ite
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
    measurable_id measurable_const
  let ν₀ : ProbabilityMeasure E := μ₀.map T_R
  have hν₀_supp : ∀ᵐ x ∂(ν₀ : Measure E), x ∈ Xset := by
    rw [ProbabilityMeasure.toMeasure_map,
      ae_mem_map_iff_of_aemeasurable hT_meas.aemeasurable hX.measurableSet]
    filter_upwards [hμ₀_supp] with x hx; dsimp [T_R]; split_ifs <;> assumption
  have hν₀_mom2 : TauCeti.HasFiniteMoment 2 (ν₀ : Measure E) := by
    refine TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀
      (Metric.isBounded_closedBall (x := x₀) (r := (R : ℝ))) ?_
    rw [ProbabilityMeasure.toMeasure_map,
      ae_mem_map_iff_of_aemeasurable hT_meas.aemeasurable Metric.isClosed_closedBall.measurableSet]
    exact ae_of_all _ fun x ↦ by
      simp only [Metric.mem_closedBall, dist_eq_norm, T_R]; split_ifs with h <;> [exact h; simp]
  have hev_ν := (Metric.tendsto_nhds.1
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
      (hconv_mom2 ν₀ hν₀_supp hν₀_mom2) f)) (ε / 2) (half_pos hε)
  have hm_step := measurable_closedStepMeas S hX hdrift hdiff
  let π₀ : Measure (E × E) := (μ₀ : Measure E).map fun x ↦ (x, T_R x)
  let stepPair : (E × E) × E → E × E := fun w ↦
    (closedStepMeas S Xset (w.1.1, w.2), closedStepMeas S Xset (w.1.2, w.2))
  let π : ℕ → Measure (E × E) := Nat.rec π₀ fun _ prev ↦ (prev.prod η).map stepPair
  have hdiag_meas : MeasurableSet {z : E × E | z.1 ≠ z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet.compl
  have hstepPair_meas : Measurable stepPair :=
    (hm_step.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (hm_step.comp (measurable_fst.snd.prodMk measurable_snd))
  have hπ_prop : ∀ t : ℕ,
      TauCeti.IsCoupling (π t)
        (((S.markovOp η)^[t] μ₀ : ProbabilityMeasure E) : Measure E)
        (((S.markovOp η)^[t] ν₀ : ProbabilityMeasure E) : Measure E) ∧
      (∀ᵐ x ∂(((S.markovOp η)^[t] μ₀ : ProbabilityMeasure E) : Measure E), x ∈ Xset) ∧
      (∀ᵐ x ∂(((S.markovOp η)^[t] ν₀ : ProbabilityMeasure E) : Measure E), x ∈ Xset) ∧
      π t {z : E × E | z.1 ≠ z.2} ≤ δ := by
    intro t; induction t with
    | zero =>
        refine ⟨⟨(Measure.fst_map_prodMk measurable_id' hT_meas).trans Measure.map_id,
          (Measure.snd_map_prodMk measurable_id' hT_meas).trans rfl⟩, hμ₀_supp, hν₀_supp, ?_⟩
        change π₀ {z : E × E | z.1 ≠ z.2} ≤ δ
        rw [Measure.map_apply (measurable_id'.prodMk hT_meas) hdiag_meas]
        refine (measure_mono fun x hx ↦ ?_).trans hR
        change (R : ℝ) < ‖x - x₀‖; by_contra hle; apply hx; simp [T_R, not_lt.1 hle]
    | succ t ih =>
        rcases ih with ⟨hc_t, hμ_t, hν_t, hle_t⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            markovOp_toMeasure_eq_map_closedStepMeas S hμ_t,
            markovOp_toMeasure_eq_map_closedStepMeas S hν_t]
          exact hc_t.map_prod η hm_step hm_step
        · rw [Function.iterate_succ_apply']; exact markovOp_ae_mem S hX hdrift hdiff hinv hμ_t
        · rw [Function.iterate_succ_apply']; exact markovOp_ae_mem S hX hdrift hdiff hinv hν_t
        · change ((π t).prod η).map stepPair {z : E × E | z.1 ≠ z.2} ≤ δ
          rw [Measure.map_apply hstepPair_meas hdiag_meas]
          have hsub : stepPair ⁻¹' {z : E × E | z.1 ≠ z.2} ⊆ {z : E × E | z.1 ≠ z.2} ×ˢ univ :=
            fun w hw ↦ ⟨fun heq ↦ hw (by dsimp [stepPair]; rw [heq]), mem_univ _⟩
          calc ((π t).prod η) (stepPair ⁻¹' {z : E × E | z.1 ≠ z.2})
              ≤ ((π t).prod η) ({z : E × E | z.1 ≠ z.2} ×ˢ univ) := measure_mono hsub
            _ = π t {z : E × E | z.1 ≠ z.2} := by rw [Measure.prod_prod, measure_univ, mul_one]
            _ ≤ δ := hle_t
  filter_upwards [hev_ν] with t ht
  rcases hπ_prop t with ⟨hct, -, -, hδt⟩
  have hdiff_lt := abs_integral_sub_lt_of_coupling f ((S.markovOp η)^[t] μ₀)
    ((S.markovOp η)^[t] ν₀) hct hε hdiag_meas hδt
  rw [Real.dist_eq] at ht ⊢
  calc |∫ x, f x ∂(((S.markovOp η)^[t] μ₀ : ProbabilityMeasure E) : Measure E) -
        ∫ x, f x ∂(μ_inf : Measure E)|
      ≤ |∫ x, f x ∂(((S.markovOp η)^[t] μ₀ : ProbabilityMeasure E) : Measure E) -
          ∫ x, f x ∂(((S.markovOp η)^[t] ν₀ : ProbabilityMeasure E) : Measure E)| +
        |∫ x, f x ∂(((S.markovOp η)^[t] ν₀ : ProbabilityMeasure E) : Measure E) -
          ∫ x, f x ∂(μ_inf : Measure E)| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa [Real.norm_eq_abs] using hdiff_lt) ht
    _ = ε := add_halves ε

/-- Operator-level form of Lasota's (1989) theorem: under
closedness invariance, strict `L¹` contraction (iii.1), and quadratic Lyapunov drift (iii.2),
`S.markovOp η` admits a unique invariant probability measure `μ_inf` supported on `Xset`, to which
`(S.markovOp η)^[t] μ₀` converges weakly for every initial `μ₀` supported on `Xset`. -/
theorem lasota_markovOp_invariant_distribution {ι : Type*} [Fintype ι] (S : MarkovSDE ι)
    {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]
    (hη : TauCeti.HasFiniteMoment 2 η) {Xset : Set (EuclideanSpace ℝ ι)} (hX : IsClosed Xset)
    (hXne : Xset.Nonempty) (hdrift : ContinuousOn S.drift Xset)
    (hdiff : ContinuousOn S.diffusion Xset)
    (hinv : ∀ x ∈ Xset, ∀ᵐ e ∂η, S.step x e ∈ Xset)
    (hiii1 : ∀ x ∈ Xset, ∀ y ∈ Xset, x ≠ y → ∫ e, ‖S.step x e - S.step y e‖ ∂η < ‖x - y‖)
    (hiii2 : ∃ α β : ℝ, α < 1 ∧ ∀ x ∈ Xset, ∫ e, ‖S.step x e‖ ^ 2 ∂η ≤ α * ‖x‖ ^ 2 + β) :
    ∃! μ_inf : ProbabilityMeasure (EuclideanSpace ℝ ι),
      (∀ᵐ x ∂(μ_inf : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) ∧
      S.markovOp η μ_inf = μ_inf ∧
      ∀ μ₀ : ProbabilityMeasure (EuclideanSpace ℝ ι),
        (∀ᵐ x ∂(μ₀ : Measure (EuclideanSpace ℝ ι)), x ∈ Xset) →
        Tendsto (fun t ↦ (S.markovOp η)^[t] μ₀) atTop (𝓝 μ_inf) := by
  rcases hiii2 with ⟨α, β, hα, hiii2⟩
  obtain ⟨μ_inf, hμ_supp, -, hμ_fix, hconv2⟩ :=
    edelstein_on_momentBall_supported S hη hX hXne hdrift hdiff hinv hiii1 hα hiii2
  refine ⟨μ_inf, ⟨hμ_supp, hμ_fix, fun μ₀ hμ₀ ↦
    markovOp_iterate_tendsto_of_ae_mem S hX hXne hdrift hdiff hinv hconv2 μ₀ hμ₀⟩, ?_⟩
  rintro ν ⟨hν_supp, hν_fix, -⟩
  have hconv_ν := markovOp_iterate_tendsto_of_ae_mem S hX hXne hdrift hdiff hinv hconv2 ν hν_supp
  rw [show (fun t ↦ (S.markovOp η)^[t] ν) = fun _ ↦ ν from
    funext fun t ↦ Function.IsFixedPt.iterate hν_fix t] at hconv_ν
  exact tendsto_nhds_unique tendsto_const_nhds hconv_ν

end Papers.arxiv_2410_10502

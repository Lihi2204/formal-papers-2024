module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Target Tracking: Statistics
   of Successive Successful Target Detection in Automotive Radar Networks", arXiv:2411.18252
   (v2), https://arxiv.org/abs/2411.18252. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18252.SectorGeometry
public import TauCeti.Analysis.SpecialFunctions.Exp.Negative
public import TauCeti.Probability.PointProcess.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
public import TauCeti.Probability.PointProcess.Poisson.Laplace
public import TauCeti.Probability.PointProcess.Poisson.Finite
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional
public import TauCeti.Probability.RandomMeasure.Superposition
public import TauCeti.MeasureTheory.Measure.Measurability
public import TauCeti.MeasureTheory.Measure.ProductKernel
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Spatial Point Process Models: Ego-Street PPP, Planar PLP, and Oriented PLCP (`arXiv:2411.18252`)

Genuine point-process constructions and Laplace functionals for the automotive radar network model
from Section II-A and Appendix B of Gourab Ghatak (`arXiv:2411.18252v2`), proved under standard
Lean axioms without axiomatizing paper-specific results:

* **1D Ego-Street PPP**: `egoLineIntensity`, `egoPPPMeasure`,
  `isPoissonRandomMeasure_egoPPPMeasure`, and `laplaceFunctional_egoPPPMeasure` on $(0, R]$, plus
  `unboundedEgoLineIntensity`, `unboundedEgoPPPMeasure`, and
  `laplaceFunctional_unboundedEgoPPPMeasure` on $(0, \infty)$.
* **2D Planar Poisson Line Process (PLP)**: `plpIntensityMeasure`, `plpMeasure`, and
  `isPoissonRandomMeasure_plpMeasure` over `streetParamDomain`.
* **Oriented 2D Poisson Line Cox Process (PLCP)**: `planarLineMeasure`,
  `orientedPlcpDirectedMeasure`, `plcpShell` with `ae_lt_top_orientedPlcpDirectedMeasure_plcpShell`,
  `plcpCondKernel`, `spatialPLCPMeasure`, `lintegral_mul_expNeg_spatialPLCPMeasure`, and
  `laplaceFunctional_spatialPLCPMeasure`.
* **Joint Spatial Probability Space & Shot-Noise Helpers**: `SpatialOmega`, `spatialProb`, and
  `shotNoiseTest`.
-/

public section

namespace Papers.arxiv_2411_18252

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

private lemma sigmaFinite_ofReal_smul {α : Type*} [MeasurableSpace α]
    (c : ℝ) (μ : Measure α) [SigmaFinite μ] : SigmaFinite (ENNReal.ofReal c • μ) :=
  ⟨⟨{ set := spanningSets μ
      set_mem := fun _ ↦ trivial
      finite := fun i ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top μ i)
      spanning := iUnion_spanningSets μ }⟩⟩

/-! ### 1. 1D Ego-Street Poisson Point Process -/

/-- Intensity measure $\delta \lambda_v \cdot \mathrm{Leb}|_{(0, R]}$ for interfering vehicles on
the ego street within radar range $R$. -/
noncomputable def egoLineIntensity (lam_v δ R : ℝ) : Measure ℝ :=
  ENNReal.ofReal (δ * lam_v) • (volume.restrict (Set.Ioc 0 R))
theorem egoLineIntensity_def (lam_v δ R : ℝ) :
    egoLineIntensity lam_v δ R =
      ENNReal.ofReal (δ * lam_v) • (volume.restrict (Set.Ioc 0 R)) := by rfl
@[simp, grind =] theorem egoLineIntensity_apply (lam_v δ R : ℝ) (s : Set ℝ) :
    egoLineIntensity lam_v δ R s =
      ENNReal.ofReal (δ * lam_v) * (volume.restrict (Set.Ioc 0 R)) s := by rfl
instance instIsFiniteMeasureEgoLineIntensity (lam_v δ R : ℝ) :
    IsFiniteMeasure (egoLineIntensity lam_v δ R) := by
  refine ⟨?_⟩
  rw [egoLineIntensity_apply, Measure.restrict_apply_univ, Real.volume_Ioc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Law of the 1D Poisson point process of ego-street interfering vehicles on $(0, R]$. -/
noncomputable def egoPPPMeasure (lam_v δ R : ℝ) : Measure (Measure ℝ) :=
  (egoLineIntensity lam_v δ R).poissonLaw
theorem egoPPPMeasure_def (lam_v δ R : ℝ) :
    egoPPPMeasure lam_v δ R = (egoLineIntensity lam_v δ R).poissonLaw := by rfl
@[simp, grind =] theorem egoPPPMeasure_apply (lam_v δ R : ℝ) (s : Set (Measure ℝ)) :
    egoPPPMeasure lam_v δ R s = (egoLineIntensity lam_v δ R).poissonLaw s := by rfl
instance instIsProbabilityMeasureEgoPPPMeasure (lam_v δ R : ℝ) :
    IsProbabilityMeasure (egoPPPMeasure lam_v δ R) := by
  rw [egoPPPMeasure_def]; infer_instance
theorem isPoissonRandomMeasure_egoPPPMeasure (lam_v δ R : ℝ) :
    IsPoissonRandomMeasure (egoPPPMeasure lam_v δ R) id (egoLineIntensity lam_v δ R) := by
  rw [egoPPPMeasure_def]; exact Measure.isPoissonRandomMeasure_poissonLaw _
theorem laplaceFunctional_egoPPPMeasure (lam_v δ R : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (egoPPPMeasure lam_v δ R).laplaceFunctional id f =
      (ENNReal.expNeg (ENNReal.ofReal (δ * lam_v) *
        ∫⁻ z in Set.Ioc 0 R, 1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [egoPPPMeasure_def, Measure.laplaceFunctional_poissonLaw _ hf, egoLineIntensity_def,
    lintegral_smul_measure, smul_eq_mul]

/-- Unbounded intensity measure $\delta \lambda_v \cdot \mathrm{Leb}|_{(0, \infty)}$ for vehicles
on the ego street. -/
noncomputable def unboundedEgoLineIntensity (lam_v δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (δ * lam_v) • (volume.restrict (Set.Ioi 0))
theorem unboundedEgoLineIntensity_def (lam_v δ : ℝ) :
    unboundedEgoLineIntensity lam_v δ =
      ENNReal.ofReal (δ * lam_v) • (volume.restrict (Set.Ioi 0)) := by rfl
@[simp, grind =] theorem unboundedEgoLineIntensity_apply (lam_v δ : ℝ) (s : Set ℝ) :
    unboundedEgoLineIntensity lam_v δ s =
      ENNReal.ofReal (δ * lam_v) * (volume.restrict (Set.Ioi 0)) s := by rfl
instance instSigmaFiniteUnboundedEgoLineIntensity (lam_v δ : ℝ) :
    SigmaFinite (unboundedEgoLineIntensity lam_v δ) := by
  rw [unboundedEgoLineIntensity_def]; exact sigmaFinite_ofReal_smul _ _

/-- Law of the unbounded 1D ego-street Poisson point process on $(0, \infty)$. -/
noncomputable def unboundedEgoPPPMeasure (lam_v δ : ℝ) : Measure (Measure ℝ) :=
  (unboundedEgoLineIntensity lam_v δ).poissonLaw
theorem unboundedEgoPPPMeasure_def (lam_v δ : ℝ) :
    unboundedEgoPPPMeasure lam_v δ = (unboundedEgoLineIntensity lam_v δ).poissonLaw := by rfl
@[simp, grind =] theorem unboundedEgoPPPMeasure_apply (lam_v δ : ℝ) (s : Set (Measure ℝ)) :
    unboundedEgoPPPMeasure lam_v δ s = (unboundedEgoLineIntensity lam_v δ).poissonLaw s := by rfl
instance instIsProbabilityMeasureUnboundedEgoPPPMeasure (lam_v δ : ℝ) :
    IsProbabilityMeasure (unboundedEgoPPPMeasure lam_v δ) := by
  rw [unboundedEgoPPPMeasure_def]; infer_instance
theorem isPoissonRandomMeasure_unboundedEgoPPPMeasure (lam_v δ : ℝ) :
    IsPoissonRandomMeasure (unboundedEgoPPPMeasure lam_v δ) id
      (unboundedEgoLineIntensity lam_v δ) := by
  rw [unboundedEgoPPPMeasure_def]; exact Measure.isPoissonRandomMeasure_poissonLaw _
theorem laplaceFunctional_unboundedEgoPPPMeasure (lam_v δ : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (unboundedEgoPPPMeasure lam_v δ).laplaceFunctional id f =
      (ENNReal.expNeg (ENNReal.ofReal (δ * lam_v) *
        ∫⁻ z in Set.Ioi 0, 1 - (ENNReal.expNeg (f z) : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [unboundedEgoPPPMeasure_def, Measure.laplaceFunctional_poissonLaw _ hf,
    unboundedEgoLineIntensity_def, lintegral_smul_measure, smul_eq_mul]

/-! ### 2. 2D Planar Poisson Line Process (PLP) -/

/-- Intensity measure $\lambda_L \cdot (\mathrm{Leb} \otimes \mathrm{Leb})|_{\mathcal{D}}$ on
street parameters $(\theta, r) \in [0, 2\pi) \times (0, \infty)$. -/
noncomputable def plpIntensityMeasure (lamL : ℝ) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal lamL • (volume.prod volume).restrict streetParamDomain
theorem plpIntensityMeasure_def (lamL : ℝ) :
    plpIntensityMeasure lamL =
      ENNReal.ofReal lamL • (volume.prod volume).restrict streetParamDomain := by rfl
@[simp, grind =] theorem plpIntensityMeasure_apply (lamL : ℝ) (s : Set (ℝ × ℝ)) :
    plpIntensityMeasure lamL s =
      ENNReal.ofReal lamL * ((volume.prod volume).restrict streetParamDomain) s := by rfl
instance instSigmaFinitePlpIntensityMeasure (lamL : ℝ) :
    SigmaFinite (plpIntensityMeasure lamL) := by
  rw [plpIntensityMeasure_def]; exact sigmaFinite_ofReal_smul _ _
theorem lintegral_plpIntensityMeasure (lamL : ℝ) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂plpIntensityMeasure lamL =
      ENNReal.ofReal lamL *
        ∫⁻ θ in Set.Ico 0 (2 * Real.pi), ∫⁻ r in Set.Ioi 0, g (θ, r) := by
  rw [plpIntensityMeasure_def, lintegral_smul_measure, smul_eq_mul, streetParamDomain_def,
    ← Measure.prod_restrict, lintegral_prod _ hg.aemeasurable]

/-- Law of the 2D planar Poisson line process on the street parameter domain. -/
noncomputable def plpMeasure (lamL : ℝ) : Measure (Measure (ℝ × ℝ)) :=
  (plpIntensityMeasure lamL).poissonLaw
theorem plpMeasure_def (lamL : ℝ) :
    plpMeasure lamL = (plpIntensityMeasure lamL).poissonLaw := by rfl
@[simp, grind =] theorem plpMeasure_apply (lamL : ℝ) (s : Set (Measure (ℝ × ℝ))) :
    plpMeasure lamL s = (plpIntensityMeasure lamL).poissonLaw s := by rfl
instance instIsProbabilityMeasurePlpMeasure (lamL : ℝ) :
    IsProbabilityMeasure (plpMeasure lamL) := by
  rw [plpMeasure_def]; infer_instance
theorem isPoissonRandomMeasure_plpMeasure (lamL : ℝ) :
    IsPoissonRandomMeasure (plpMeasure lamL) id (plpIntensityMeasure lamL) := by
  rw [plpMeasure_def]; exact Measure.isPoissonRandomMeasure_poissonLaw _
theorem laplaceFunctional_plpMeasure (lamL : ℝ) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    (plpMeasure lamL).laplaceFunctional id g =
      (ENNReal.expNeg (ENNReal.ofReal lamL *
        ∫⁻ θ in Set.Ico 0 (2 * Real.pi), ∫⁻ r in Set.Ioi 0,
          1 - (ENNReal.expNeg (g (θ, r)) : ℝ≥0∞)) : ℝ≥0∞) := by
  rw [plpMeasure_def, Measure.laplaceFunctional_poissonLaw _ hg,
    lintegral_plpIntensityMeasure lamL (by fun_prop)]

/-! ### 3. Oriented 2D Poisson Line Cox Process (PLCP) -/

private theorem measurable_planarLineMap_uncurry :
    Measurable fun q : (ℝ × ℝ) × ℝ ↦ (planarLineParam q.1.1 q.1.2 q.2, q.1.1) :=
  (measurable_planarLineParam.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).prodMk
    (measurable_fst.comp measurable_fst)

/-- 1D oriented Lebesgue measure along the street line parameterized by `p = (θ, r)`, lifted to
`EuclideanSpace ℝ (Fin 2) × ℝ` with constant orientation mark `θ`. -/
noncomputable def planarLineMeasure (p : ℝ × ℝ) : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  volume.map (fun v : ℝ ↦ (planarLineParam p.1 p.2 v, p.1))
theorem planarLineMeasure_def (p : ℝ × ℝ) :
    planarLineMeasure p = volume.map (fun v : ℝ ↦ (planarLineParam p.1 p.2 v, p.1)) := by rfl
@[simp, grind =] theorem planarLineMeasure_apply (p : ℝ × ℝ)
    (s : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    planarLineMeasure p s =
      (volume.map (fun v : ℝ ↦ (planarLineParam p.1 p.2 v, p.1))) s := by rfl
instance instSFinitePlanarLineMeasure (p : ℝ × ℝ) : SFinite (planarLineMeasure p) := by
  rw [planarLineMeasure_def]; infer_instance
theorem lintegral_planarLineMeasure (p : ℝ × ℝ)
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂planarLineMeasure p = ∫⁻ v : ℝ, f (planarLineParam p.1 p.2 v, p.1) := by
  rw [planarLineMeasure_def, lintegral_map hf
    (by exact measurable_planarLineMap_uncurry.comp (measurable_const.prodMk measurable_id))]
@[fun_prop] theorem measurable_planarLineMeasure : Measurable planarLineMeasure :=
  TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry measurable_planarLineMap_uncurry

/-- Conditional directing intensity measure on `EuclideanSpace ℝ (Fin 2) × ℝ` generated by a line
realization `μ_L` with linear vehicle intensity `lamP`. -/
noncomputable def orientedPlcpDirectedMeasure (lamP : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  ENNReal.ofReal lamP • μ_L.bind planarLineMeasure
theorem orientedPlcpDirectedMeasure_def (lamP : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    orientedPlcpDirectedMeasure lamP μ_L =
      ENNReal.ofReal lamP • μ_L.bind planarLineMeasure := by rfl
@[simp, grind =] theorem orientedPlcpDirectedMeasure_apply (lamP : ℝ) (μ_L : Measure (ℝ × ℝ))
    (s : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    orientedPlcpDirectedMeasure lamP μ_L s =
      ENNReal.ofReal lamP * (μ_L.bind planarLineMeasure) s := by rfl
theorem lintegral_orientedPlcpDirectedMeasure (lamP : ℝ) (μ_L : Measure (ℝ × ℝ))
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂orientedPlcpDirectedMeasure lamP μ_L =
      ENNReal.ofReal lamP * ∫⁻ p, (∫⁻ v : ℝ, f (planarLineParam p.1 p.2 v, p.1)) ∂μ_L := by
  rw [orientedPlcpDirectedMeasure_def, lintegral_smul_measure, smul_eq_mul,
    Measure.lintegral_bind measurable_planarLineMeasure.aemeasurable hf.aemeasurable]
  exact congrArg _ (lintegral_congr fun p ↦ lintegral_planarLineMeasure p hf)
@[fun_prop] theorem measurable_orientedPlcpDirectedMeasure (lamP : ℝ) :
    Measurable (orientedPlcpDirectedMeasure lamP) := by
  refine Measure.measurable_measure.2 fun s hs ↦ ?_
  simp only [orientedPlcpDirectedMeasure_apply]
  simp_rw [Measure.bind_apply hs measurable_planarLineMeasure.aemeasurable]
  exact measurable_const.mul
    (Measure.measurable_lintegral ((Measure.measurable_coe hs).comp measurable_planarLineMeasure))

/-- Disjoint annular shells partitioning `EuclideanSpace ℝ (Fin 2) × ℝ` so that the conditional
PLCP directing measure has almost surely finite mass on every shell. -/
noncomputable def plcpShell (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  disjointed
    (fun k : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (k + 1 : ℝ) ×ˢ Set.univ) n
theorem plcpShell_def (n : ℕ) :
    plcpShell n =
      disjointed
        (fun k : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (k + 1 : ℝ) ×ˢ Set.univ)
        n := by rfl
@[measurability] theorem measurableSet_plcpShell (n : ℕ) : MeasurableSet (plcpShell n) := by
  rw [plcpShell_def]
  exact MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall.prod MeasurableSet.univ) n
theorem pairwise_disjoint_plcpShell : Pairwise (Function.onFun Disjoint plcpShell) := by
  rw [show plcpShell = disjointed (fun k : ℕ ↦
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (k + 1 : ℝ) ×ˢ Set.univ) from
    funext plcpShell_def]
  exact disjoint_disjointed _
theorem iUnion_plcpShell : (⋃ n, plcpShell n) = Set.univ := by
  simp_rw [plcpShell_def, iUnion_disjointed]
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_ge ‖x.1‖
  exact Set.mem_iUnion.mpr ⟨k, by rw [Metric.mem_closedBall, dist_zero_right]; linarith, trivial⟩

private theorem plcpShell_subset_Icc {n : ℕ} {θ r v : ℝ}
    (hx : (planarLineParam θ r v, θ) ∈ plcpShell n) :
    r ∈ Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) ∧ v ∈ Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
  rw [plcpShell_def] at hx
  have hmem := disjointed_subset
    (fun k : ℕ ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (k + 1 : ℝ) ×ˢ Set.univ) n hx
  have hnorm : ‖planarLineParam θ r v‖ ≤ (n + 1 : ℝ) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem.1
  have hsq : r ^ 2 + v ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
    rw [← norm_sq_planarLineParam θ r v]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hr : r ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg v]
  have hv : v ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by nlinarith [sq_nonneg r]
  have hpos : (0 : ℝ) ≤ n + 1 := by positivity
  rw [sq_le_sq, abs_of_nonneg hpos] at hr hv
  exact ⟨abs_le.mp hr, abs_le.mp hv⟩

theorem ae_lt_top_orientedPlcpDirectedMeasure_plcpShell (lamL lamP : ℝ) :
    ∀ᵐ ω₀ ∂plpMeasure lamL, ∀ n : ℕ,
      orientedPlcpDirectedMeasure lamP ω₀ (plcpShell n) < ⊤ := by
  refine ae_all_iff.mpr fun n ↦ ae_lt_top (f := fun ω₀ ↦
    orientedPlcpDirectedMeasure lamP ω₀ (plcpShell n))
    ((Measure.measurable_coe (measurableSet_plcpShell n)).comp
      (measurable_orientedPlcpDirectedMeasure lamP)) ?_
  have hs := measurableSet_plcpShell n
  have hmean :
      (∫⁻ ω₀, orientedPlcpDirectedMeasure lamP ω₀ (plcpShell n) ∂plpMeasure lamL) =
        ENNReal.ofReal lamP * (ENNReal.ofReal lamL *
          ∫⁻ θ in Set.Ico 0 (2 * Real.pi), ∫⁻ r in Set.Ioi 0, ∫⁻ v : ℝ,
            (plcpShell n).indicator 1 (planarLineParam θ r v, θ)) := by
    have hstep (ω₀ : Measure (ℝ × ℝ)) :
        orientedPlcpDirectedMeasure lamP ω₀ (plcpShell n) =
          ENNReal.ofReal lamP * ∫⁻ p, planarLineMeasure p (plcpShell n) ∂ω₀ := by
      rw [orientedPlcpDirectedMeasure_apply, Measure.bind_apply hs
        measurable_planarLineMeasure.aemeasurable]
    simp_rw [hstep]
    rw [lintegral_const_mul' (ENNReal.ofReal lamP) _ ENNReal.ofReal_ne_top,
      ← Measure.lintegral_join (f := fun p ↦ (planarLineMeasure p) (plcpShell n))
        ((Measure.measurable_coe hs).comp measurable_planarLineMeasure).aemeasurable,
      plpMeasure_def, Measure.join_poissonLaw,
      lintegral_plpIntensityMeasure lamL
        (show Measurable (fun p ↦ (planarLineMeasure p) (plcpShell n)) from
          (Measure.measurable_coe hs).comp measurable_planarLineMeasure)]
    refine congrArg _ (congrArg _ (lintegral_congr fun θ ↦ lintegral_congr fun r ↦ ?_))
    rw [← lintegral_indicator_one hs,
      lintegral_planarLineMeasure (θ, r) (measurable_one.indicator hs)]
  rw [hmean]
  set B : Set ℝ := Set.Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)
  have hB : MeasurableSet B := measurableSet_Icc
  have hbound : ∀ θ r v : ℝ,
      (plcpShell n).indicator (1 : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞)
        (planarLineParam θ r v, θ) ≤ B.indicator 1 r * B.indicator 1 v := by
    intro θ r v
    by_cases hx : (planarLineParam θ r v, θ) ∈ plcpShell n
    · obtain ⟨hr, hv⟩ := plcpShell_subset_Icc hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hr, Set.indicator_of_mem hv]; simp
    · simp [hx]
  have hle_v (θ r : ℝ) :
      (∫⁻ v : ℝ, (plcpShell n).indicator 1 (planarLineParam θ r v, θ)) ≤
        B.indicator 1 r * volume B := by
    calc (∫⁻ v : ℝ, (plcpShell n).indicator 1 (planarLineParam θ r v, θ))
        ≤ ∫⁻ v : ℝ, B.indicator 1 r * B.indicator 1 v := lintegral_mono (hbound θ r)
      _ = B.indicator 1 r * volume B := by
          rw [lintegral_const_mul _ (measurable_one.indicator hB), lintegral_indicator_one hB]
  have hle_r (θ : ℝ) :
      (∫⁻ r in Set.Ioi 0, ∫⁻ v : ℝ, (plcpShell n).indicator 1 (planarLineParam θ r v, θ)) ≤
        volume B * volume B := by
    calc (∫⁻ r in Set.Ioi 0, ∫⁻ v : ℝ, (plcpShell n).indicator 1 (planarLineParam θ r v, θ))
        ≤ ∫⁻ r in Set.Ioi 0, B.indicator 1 r * volume B :=
            setLIntegral_mono' measurableSet_Ioi fun r _ ↦ hle_v θ r
      _ ≤ ∫⁻ r : ℝ, B.indicator 1 r * volume B := setLIntegral_le_lintegral _ _
      _ = volume B * volume B := by
          rw [lintegral_mul_const _ (measurable_one.indicator hB), lintegral_indicator_one hB]
  have hle_θ :
      (∫⁻ θ in Set.Ico 0 (2 * Real.pi), ∫⁻ r in Set.Ioi 0, ∫⁻ v : ℝ,
        (plcpShell n).indicator 1 (planarLineParam θ r v, θ)) ≤
          volume (Set.Ico 0 (2 * Real.pi)) * (volume B * volume B) := by
    calc (∫⁻ θ in Set.Ico 0 (2 * Real.pi), ∫⁻ r in Set.Ioi 0, ∫⁻ v : ℝ,
          (plcpShell n).indicator 1 (planarLineParam θ r v, θ))
        ≤ ∫⁻ _ in Set.Ico 0 (2 * Real.pi), volume B * volume B :=
            setLIntegral_mono' measurableSet_Ico fun θ _ ↦ hle_r θ
      _ = volume (Set.Ico 0 (2 * Real.pi)) * (volume B * volume B) := by
          rw [setLIntegral_const, mul_comm]
  have hB_lt : volume B < ⊤ := by simp [B, Real.volume_Icc]
  have hIco_lt : volume (Set.Ico 0 (2 * Real.pi)) < ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top
  exact ne_of_lt (lt_of_le_of_lt (by gcongr)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hIco_lt (ENNReal.mul_lt_top hB_lt hB_lt)))))

private theorem isProbabilityMeasure_finitePoissonLawOf {X : Type*} [MeasurableSpace X]
    (μ : Measure X) : IsProbabilityMeasure μ.finitePoissonLawOf := by
  by_cases h0 : μ univ = 0
  · have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp h0
    subst hμ; rw [Measure.finitePoissonLawOf_zero]; infer_instance
  · by_cases htop : μ univ = ⊤
    · rw [Measure.finitePoissonLawOf_def, htop, ENNReal.toNNReal_top, finitePoissonLaw_zero]
      infer_instance
    · have : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr htop⟩; infer_instance

theorem measurable_finitePoissonLawOf {X : Type*} [MeasurableSpace X] :
    Measurable (Measure.finitePoissonLawOf (X := X)) := by
  classical
  let S : Set (Measure X) := {μ | 0 < μ univ ∧ μ univ < ⊤}
  have huniv : Measurable fun μ : Measure X ↦ μ univ := Measure.measurable_coe MeasurableSet.univ
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const huniv).inter (measurableSet_lt huniv measurable_const)
  let normProb (μ : S) : ProbabilityMeasure X :=
    ⟨(μ.1 univ)⁻¹ • μ.1, ⟨by
      rw [smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel μ.2.1.ne' μ.2.2.ne⟩⟩
  have hnormProb : Measurable normProb := by
    refine Measurable.subtype_mk (Measure.measurable_measure.2 fun s hs ↦ ?_)
    simp only [smul_apply, smul_eq_mul]
    exact ((huniv.comp measurable_subtype_coe).inv).mul
      ((Measure.measurable_coe hs).comp measurable_subtype_coe)
  have hfS : Measurable fun μ : S ↦ (μ.1).finitePoissonLawOf := by
    have heq : (fun μ : S ↦ (μ.1).finitePoissonLawOf) =
        (fun p : ℝ≥0 × ProbabilityMeasure X ↦ finitePoissonLaw p.1 (p.2 : Measure X)) ∘
          (fun μ : S ↦ ((μ.1 univ).toNNReal, normProb μ)) :=
      funext fun μ ↦ Measure.finitePoissonLawOf_def μ.1
    rw [heq]
    exact measurable_finitePoissonLaw.comp
      ((ENNReal.measurable_toNNReal.comp (huniv.comp measurable_subtype_coe)).prodMk hnormProb)
  refine fun A hA ↦ ?_
  have hpre : Measure.finitePoissonLawOf ⁻¹' A =
      (Subtype.val '' ((fun μ : S ↦ (μ.1).finitePoissonLawOf) ⁻¹' A)) ∪
        (if Measure.dirac 0 ∈ A then Sᶜ else ∅) := by
    ext μ
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists]
    by_cases hμ : μ ∈ S
    · exact ⟨fun h ↦ Or.inl ⟨μ, hμ, h, rfl⟩,
        fun h ↦ h.elim (fun ⟨_, _, hAν, hEq⟩ ↦ hEq ▸ hAν)
          (fun hR ↦ by exfalso; split_ifs at hR; exacts [hR hμ, hR])⟩
    · have hzero : μ.finitePoissonLawOf = Measure.dirac 0 := by
        simp only [S, Set.mem_ofPred_eq, not_and, not_lt] at hμ
        by_cases h0 : μ univ = 0
        · have hm0 : μ = 0 := Measure.measure_univ_eq_zero.mp h0; simp [hm0]
        · have htop : μ univ = ⊤ := le_antisymm le_top (hμ (pos_iff_ne_zero.mpr h0))
          rw [Measure.finitePoissonLawOf_def, htop, ENNReal.toNNReal_top, finitePoissonLaw_zero]
      rw [hzero]; by_cases hdir : Measure.dirac 0 ∈ A <;> simp [hμ, hdir]
  rw [hpre]
  refine ((MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr (hfS hA)).union ?_
  split_ifs; exacts [hS.compl, MeasurableSet.empty]

private theorem measurable_measure_restrict {X : Type*} [MeasurableSpace X]
    {W : Set X} (hW : MeasurableSet W) : Measurable fun ν : Measure X ↦ ν.restrict W := by
  refine Measure.measurable_measure.2 fun s hs ↦ ?_
  simp only [Measure.restrict_apply hs]; exact Measure.measurable_coe (hs.inter hW)

/-- Finite-shell Poisson sampling probability measure on `plcpShell n` for the oriented PLCP. -/
noncomputable def plcpShellLaw (lamP : ℝ) (ω₀ : Measure (ℝ × ℝ)) (n : ℕ) :
    ProbabilityMeasure (Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  ⟨((orientedPlcpDirectedMeasure lamP ω₀).restrict (plcpShell n)).finitePoissonLawOf,
    isProbabilityMeasure_finitePoissonLawOf _⟩
theorem plcpShellLaw_coe (lamP : ℝ) (ω₀ : Measure (ℝ × ℝ)) (n : ℕ) :
    (plcpShellLaw lamP ω₀ n : Measure (Measure (EuclideanSpace ℝ (Fin 2) × ℝ))) =
      ((orientedPlcpDirectedMeasure lamP ω₀).restrict (plcpShell n)).finitePoissonLawOf := by rfl
@[fun_prop] theorem measurable_plcpShellLaw (lamP : ℝ) (n : ℕ) :
    Measurable (fun ω₀ ↦ plcpShellLaw lamP ω₀ n) :=
  Measurable.subtype_mk (measurable_finitePoissonLawOf.comp
    ((measurable_measure_restrict (measurableSet_plcpShell n)).comp
      (measurable_orientedPlcpDirectedMeasure lamP)))

/-- Conditional Markov kernel sending a line configuration `ω₀` to the oriented PLCP law with
intensity `orientedPlcpDirectedMeasure lamP ω₀`. -/
noncomputable def plcpCondKernel (lamP : ℝ) :
    Kernel (Measure (ℝ × ℝ)) (Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) where
  toFun ω₀ :=
    (Measure.infinitePi fun n : ℕ ↦
      (plcpShellLaw lamP ω₀ n :
        Measure (Measure (EuclideanSpace ℝ (Fin 2) × ℝ)))).map Measure.sum
  measurable' :=
    (Measure.measurable_map _ Measure.measurable_sum).comp
      (TauCeti.MeasureTheory.measurable_infinitePi.comp
        (Measurable.of_eval (measurable_plcpShellLaw lamP)))
@[simp, grind =] theorem plcpCondKernel_apply (lamP : ℝ) (ω₀ : Measure (ℝ × ℝ)) :
    plcpCondKernel lamP ω₀ =
      (Measure.infinitePi fun n : ℕ ↦
        (plcpShellLaw lamP ω₀ n :
          Measure (Measure (EuclideanSpace ℝ (Fin 2) × ℝ)))).map Measure.sum := by rfl
instance instIsMarkovKernelPlcpCondKernel (lamP : ℝ) : IsMarkovKernel (plcpCondKernel lamP) := by
  refine ⟨fun ω₀ ↦ ?_⟩
  rw [plcpCondKernel_apply]
  exact ⟨by rw [Measure.map_apply Measure.measurable_sum MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private theorem sum_restrict_plcpShell_eq
    (ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    Measure.sum (fun n ↦ ν.restrict (plcpShell n)) = ν := by
  ext s hs
  rw [Measure.sum_apply _ hs]; simp_rw [Measure.restrict_apply hs]
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ s ∩ plcpShell n) :=
    pairwise_disjoint_plcpShell.mono fun i j hij ↦
      hij.mono Set.inter_subset_right Set.inter_subset_right
  rw [← measure_iUnion hdisj (fun n ↦ hs.inter (measurableSet_plcpShell n)),
    ← Set.inter_iUnion, iUnion_plcpShell, Set.inter_univ]

theorem laplaceFunctional_plcpCondKernel_of_forall_lt_top (lamP : ℝ)
    {ω₀ : Measure (ℝ × ℝ)}
    (hω₀ : ∀ n : ℕ, orientedPlcpDirectedMeasure lamP ω₀ (plcpShell n) < ⊤)
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (plcpCondKernel lamP ω₀).laplaceFunctional id f =
      (ENNReal.expNeg (ENNReal.ofReal lamP * ∫⁻ p, (∫⁻ v : ℝ,
        (1 - (ENNReal.expNeg (f (planarLineParam p.1 p.2 v, p.1)) : ℝ≥0∞))) ∂ω₀) : ℝ≥0∞) := by
  let P : ℕ → Measure (Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) := fun n ↦
    (plcpShellLaw lamP ω₀ n : Measure (Measure (EuclideanSpace ℝ (Fin 2) × ℝ)))
  let μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2) × ℝ) := fun n ↦
    (orientedPlcpDirectedMeasure lamP ω₀).restrict (plcpShell n)
  have hfin : ∀ n, IsFiniteMeasure (μ n) := fun n ↦ isFiniteMeasure_restrict.mpr (hω₀ n).ne
  have hL (n : ℕ) :
      (Measure.infinitePi P).laplaceFunctional (fun ξ ↦ ξ n) f =
        (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂μ n) : ℝ≥0∞) := by
    calc (Measure.infinitePi P).laplaceFunctional (fun ξ ↦ ξ n) f
        = (P n).laplaceFunctional id f := by
          simpa only [Measure.laplaceFunctional_def, Function.comp_apply, id_eq] using
            (measurePreserving_eval_infinitePi P n).lintegral_comp
              (Measure.measurable_expNeg_lintegral measurable_id hf)
      _ = (μ n).finitePoissonLawOf.laplaceFunctional id f := by simp only [P, plcpShellLaw_coe, μ]
      _ = _ := Measure.laplaceFunctional_finitePoissonLawOf (μ n) hf
  have hsum := (iIndepFun_infinitePi (fun _ : ℕ ↦ measurable_id)).laplaceFunctional_sum_eq_expNeg
    (fun n ↦ measurable_pi_apply n) hf hL
  rw [sum_restrict_plcpShell_eq] at hsum
  have hcomp :
      (Measure.infinitePi P).laplaceFunctional (id ∘ Measure.sum) f =
        (Measure.infinitePi P).laplaceFunctional (fun ω ↦ Measure.sum fun i ↦ id (ω i)) f := rfl
  rw [plcpCondKernel_apply, Measure.laplaceFunctional_map _ Measure.measurable_sum measurable_id hf]
  change (Measure.infinitePi P).laplaceFunctional (id ∘ Measure.sum) f = _
  rw [hcomp, hsum, lintegral_orientedPlcpDirectedMeasure lamP ω₀ (by fun_prop)]

/-- Joint probability law of `(ω₀, Φ)` for the planar Poisson line process `ω₀` and the
conditioned oriented Poisson line Cox process `Φ` on `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
noncomputable def spatialPLCPMeasure (lamL lamP : ℝ) :
    Measure (Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :=
  (plpMeasure lamL).compProd (plcpCondKernel lamP)
theorem spatialPLCPMeasure_def (lamL lamP : ℝ) :
    spatialPLCPMeasure lamL lamP = (plpMeasure lamL).compProd (plcpCondKernel lamP) := by rfl
@[simp, grind =] theorem spatialPLCPMeasure_apply (lamL lamP : ℝ)
    (s : Set (Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ))) :
    spatialPLCPMeasure lamL lamP s =
      ((plpMeasure lamL).compProd (plcpCondKernel lamP)) s := by rfl
instance instIsProbabilityMeasureSpatialPLCPMeasure (lamL lamP : ℝ) :
    IsProbabilityMeasure (spatialPLCPMeasure lamL lamP) := by
  rw [spatialPLCPMeasure_def]; infer_instance

theorem lintegral_spatialPLCPMeasure (lamL lamP : ℝ)
    {G : Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ ω, G ω ∂spatialPLCPMeasure lamL lamP =
      ∫⁻ ω₀, ∫⁻ ω₁, G (ω₀, ω₁) ∂plcpCondKernel lamP ω₀ ∂plpMeasure lamL := by
  rw [spatialPLCPMeasure_def, Measure.lintegral_compProd hG]

theorem lintegral_mul_expNeg_spatialPLCPMeasure (lamL lamP : ℝ)
    {h : Measure (ℝ × ℝ) → ℝ≥0∞} (hh : Measurable h)
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, h ω.1 * (ENNReal.expNeg (∫⁻ x, f x ∂ω.2) : ℝ≥0∞) ∂spatialPLCPMeasure lamL lamP =
      ∫⁻ ω₀, h ω₀ * (ENNReal.expNeg (ENNReal.ofReal lamP * ∫⁻ p, (∫⁻ v : ℝ,
        (1 - (ENNReal.expNeg (f (planarLineParam p.1 p.2 v, p.1)) : ℝ≥0∞))) ∂ω₀) : ℝ≥0∞)
        ∂plpMeasure lamL := by
  have hG : Measurable (fun ω : Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ) ↦
      h ω.1 * (ENNReal.expNeg (∫⁻ x, f x ∂ω.2) : ℝ≥0∞)) :=
    (hh.comp measurable_fst).mul (Measure.measurable_expNeg_lintegral measurable_snd hf)
  rw [lintegral_spatialPLCPMeasure lamL lamP hG]
  have hinner (ω₀ : Measure (ℝ × ℝ)) :
      (∫⁻ ω₁, h ω₀ * (ENNReal.expNeg (∫⁻ x, f x ∂ω₁) : ℝ≥0∞) ∂plcpCondKernel lamP ω₀) =
        h ω₀ * (plcpCondKernel lamP ω₀).laplaceFunctional id f := by
    rw [Measure.laplaceFunctional_def]; simp only [id_eq]
    exact lintegral_const_mul _ (Measure.measurable_expNeg_lintegral measurable_id hf)
  simp_rw [hinner]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top_orientedPlcpDirectedMeasure_plcpShell lamL lamP] with ω₀ hω₀
  rw [laplaceFunctional_plcpCondKernel_of_forall_lt_top lamP hω₀ hf]

theorem laplaceFunctional_spatialPLCPMeasure (lamL lamP : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (spatialPLCPMeasure lamL lamP).laplaceFunctional Prod.snd f =
      (ENNReal.expNeg (ENNReal.ofReal lamL *
        ∫⁻ θ in Set.Ico 0 (2 * Real.pi), ∫⁻ r in Set.Ioi 0,
          (1 - (ENNReal.expNeg (ENNReal.ofReal lamP *
            ∫⁻ v : ℝ, (1 - (ENNReal.expNeg (f (planarLineParam θ r v, θ)) : ℝ≥0∞))) :
            ℝ≥0∞))) : ℝ≥0∞) := by
  have hdis := lintegral_mul_expNeg_spatialPLCPMeasure lamL lamP (h := fun _ ↦ 1)
    measurable_const hf
  simp only [one_mul] at hdis
  have htest : Measurable fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      1 - (ENNReal.expNeg (f x) : ℝ≥0∞) := by fun_prop
  have hg : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal lamP *
      ∫⁻ v : ℝ, (1 - (ENNReal.expNeg (f (planarLineParam p.1 p.2 v, p.1)) : ℝ≥0∞)) := by
    have hq (p : ℝ × ℝ) :
        (∫⁻ v : ℝ, (1 - (ENNReal.expNeg (f (planarLineParam p.1 p.2 v, p.1)) : ℝ≥0∞))) =
          ∫⁻ x, (1 - (ENNReal.expNeg (f x) : ℝ≥0∞)) ∂planarLineMeasure p :=
      (lintegral_planarLineMeasure p htest).symm
    simp_rw [hq]
    exact measurable_const.mul
      ((Measure.measurable_lintegral htest).comp measurable_planarLineMeasure)
  have hmul (ω₀ : Measure (ℝ × ℝ)) :
      ENNReal.ofReal lamP * ∫⁻ p, (∫⁻ v : ℝ,
        (1 - (ENNReal.expNeg (f (planarLineParam p.1 p.2 v, p.1)) : ℝ≥0∞))) ∂ω₀ =
      ∫⁻ p, ENNReal.ofReal lamP * (∫⁻ v : ℝ,
        (1 - (ENNReal.expNeg (f (planarLineParam p.1 p.2 v, p.1)) : ℝ≥0∞))) ∂ω₀ :=
    (lintegral_const_mul' (ENNReal.ofReal lamP) _ ENNReal.ofReal_ne_top).symm
  rw [Measure.laplaceFunctional_def, hdis]
  simp_rw [hmul]
  simpa only [Measure.laplaceFunctional_def, id_eq] using laplaceFunctional_plpMeasure lamL hg

/-! ### 4. Joint Spatial Probability Space -/

/-- Joint probability space `SpatialOmega` carrying the 1D ego-street PPP and the 2D oriented
PLCP (line process + Cox point process). -/
public abbrev SpatialOmega : Type :=
  Measure ℝ × (Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2) × ℝ))

/-- Joint spatial probability law
`(egoPPPMeasure lam_v δ R).prod (spatialPLCPMeasure lam_L (δ * lam_v))`. -/
noncomputable def spatialProb (lam_L lam_v δ R : ℝ) : Measure SpatialOmega :=
  (egoPPPMeasure lam_v δ R).prod (spatialPLCPMeasure lam_L (δ * lam_v))
theorem spatialProb_def (lam_L lam_v δ R : ℝ) :
    spatialProb lam_L lam_v δ R =
      (egoPPPMeasure lam_v δ R).prod (spatialPLCPMeasure lam_L (δ * lam_v)) := by rfl
@[simp, grind =] theorem spatialProb_apply (lam_L lam_v δ R : ℝ) (s : Set SpatialOmega) :
    spatialProb lam_L lam_v δ R s =
      ((egoPPPMeasure lam_v δ R).prod (spatialPLCPMeasure lam_L (δ * lam_v))) s := by rfl
instance instIsProbabilityMeasureSpatialProb (lam_L lam_v δ R : ℝ) :
    IsProbabilityMeasure (spatialProb lam_L lam_v δ R) := by
  rw [spatialProb_def]; infer_instance
theorem lintegral_spatialProb (lam_L lam_v δ R : ℝ)
    {G : SpatialOmega → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂spatialProb lam_L lam_v δ R =
      ∫⁻ ω_ego, ∫⁻ ω_plcp, G (ω_ego, ω_plcp)
        ∂spatialPLCPMeasure lam_L (δ * lam_v) ∂egoPPPMeasure lam_v δ R := by
  rw [spatialProb_def, MeasureTheory.lintegral_prod _ hG.aemeasurable]

/-! ### 5. Shot-Noise Test Function Helpers -/

/-- Logarithmic shot-noise test function $x \mapsto -\log(T(x)^l)$ in `ℝ≥0∞`, converting
multiplicative conditional detection functionals $\prod T(x)^l$ into Laplace functionals. -/
noncomputable def shotNoiseTest {X : Type*} (T : X → ℝ) (l : ℕ) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (-Real.log (T x ^ l))
theorem shotNoiseTest_def {X : Type*} (T : X → ℝ) (l : ℕ) :
    shotNoiseTest T l = fun x ↦ ENNReal.ofReal (-Real.log (T x ^ l)) := by rfl
@[simp, grind =] theorem shotNoiseTest_apply {X : Type*} (T : X → ℝ) (l : ℕ) (x : X) :
    shotNoiseTest T l x = ENNReal.ofReal (-Real.log (T x ^ l)) := by rfl
@[fun_prop] theorem measurable_shotNoiseTest {X : Type*} [MeasurableSpace X]
    {T : X → ℝ} (hT : Measurable T) (l : ℕ) : Measurable (shotNoiseTest T l) := by
  rw [shotNoiseTest_def]
  exact ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp (hT.pow_const l)).neg)

theorem expNeg_shotNoiseTest_eq_ofReal_pow {X : Type*} (T : X → ℝ) (l : ℕ) (x : X)
    (hpos : 0 < T x) (hle : T x ≤ 1) :
    (ENNReal.expNeg (shotNoiseTest T l x) : ℝ≥0∞) = ENNReal.ofReal (T x ^ l) := by
  have hpow_pos : 0 < T x ^ l := pow_pos hpos l
  have hpow_le : T x ^ l ≤ 1 := pow_le_one₀ hpos.le hle
  have hneg_nonneg : 0 ≤ -Real.log (T x ^ l) :=
    neg_nonneg.mpr (Real.log_nonpos hpow_pos.le hpow_le)
  rw [shotNoiseTest_apply, ENNReal.ofReal_eq_coe_nnreal hneg_nonneg, ENNReal.expNeg_coe]
  simp only [NNReal.coe_mk, neg_neg, Real.exp_log hpow_pos]
  rw [ENNReal.ofReal_eq_coe_nnreal hpow_pos.le, Real.toNNReal_of_nonneg hpow_pos.le]

theorem one_sub_expNeg_shotNoiseTest_eq {X : Type*} (T : X → ℝ) (l : ℕ) (x : X)
    (hpos : 0 < T x) (hle : T x ≤ 1) :
    1 - (ENNReal.expNeg (shotNoiseTest T l x) : ℝ≥0∞) = ENNReal.ofReal (1 - T x ^ l) := by
  rw [expNeg_shotNoiseTest_eq_ofReal_pow T l x hpos hle, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg hpos.le l)]

theorem shotNoiseTest_eq_natCast_mul {X : Type*} (T : X → ℝ) (l : ℕ) (x : X) :
    shotNoiseTest T l x = (l : ℝ≥0∞) * shotNoiseTest T 1 x := by
  simp only [shotNoiseTest_apply, pow_one, Real.log_pow, neg_mul_eq_mul_neg]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg l), ENNReal.ofReal_natCast]

end Papers.arxiv_2411_18252

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Christos H. Papadimitriou, Georgios Piliouras, Bary S. R. Pradelski, "No-regret learning in
   harmonic games: Extrapolation in the face of conflicting interests", arXiv:2412.20203 (v1),
   https://arxiv.org/abs/2412.20203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20203.ContinuousFTRL
public import Papers.arxiv_2412_20203.MatchingPennies
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Dynamics.Flow.Variational
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poincaré Recurrence of Continuous-Time FTRL in Harmonic Games (`arXiv:2412.20203v1`)

Formalization of Liouville's theorem, Poincaré's recurrence theorem, divergence-free and
unconditional volume-preservation of the reduced FTRL flow `diffFlow` on payoff-difference
space, and the main continuous-time recurrence theorem (`thm:recurrence`) for harmonic games
under standard Lean axioms.

## Main declarations

- **Liouville's theorem (`vectorFieldDiv`, `det_fderiv_flowOfLipschitz_eq_one`,
  `volume_image_flowOfLipschitz_of_div_eq_zero`,
  `measurePreserving_flowOfLipschitz_of_div_eq_zero`)**: Divergence of a vector field via
  `LinearMap.trace`, its coordinate partial-derivative formula on `EuclideanSpace ℝ κ`, and
  volume-preservation for globally Lipschitz `C¹` divergence-free flows.
- **Poincaré recurrence (`IsRecurrentFlowPt`, `isRecurrentFlowPt_iff_exists_tendsto`,
  `ae_isRecurrentFlowPt_of_measurePreserving_bounded`)**: Almost-everywhere recurrence for
  volume-preserving flows with bounded orbits.
- **Volume-preservation of `diffFlow` (`vectorFieldDiv_diffVectorField_eq_zero`,
  `measurePreserving_diffFlow`)**: Smooth-case vanishing divergence of `diffVectorField` and
  unconditional volume-preservation of `diffFlow` for arbitrary `IsRegularizerProfile h` via
  Gauss–Seidel block-shear splitting.
- **Main recurrence theorem (`ae_recurrent_diffFlow_of_isHarmonic`,
  `ae_recurrent_ftrlPrimalCurve_of_isHarmonic`,
  `ae_recurrent_ftrlPrimalCurve_pushforward_of_isHarmonic`,
  `exists_recurrent_ftrl_harmonic_witness`)**: Poincaré recurrence of continuous-time FTRL in
  harmonic games in payoff-difference space, dual space, and pushforward strategy space, plus
  a concrete Matching Pennies witness.

## Source correspondence

- `Appendix/App-Continuous.tex:23-27` (Liouville's theorem): `vectorFieldDiv`,
  `vectorFieldDiv_eq_sum_fderiv`, `volume_image_flowOfLipschitz_of_div_eq_zero`,
  `measurePreserving_flowOfLipschitz_of_div_eq_zero`.
- `Appendix/App-Continuous.tex:29-38` (Poincaré recurrence theorem): `IsRecurrentFlowPt`,
  `isRecurrentFlowPt_iff_exists_tendsto`, `ae_isRecurrentFlowPt_of_measurePreserving_bounded`.
- `Appendix/App-Continuous.tex:296-325`, `Body/Dynamics.tex:120-125` (`thm:recurrence`):
  `vectorFieldDiv_diffVectorField_eq_zero`, `measurePreserving_diffFlow`,
  `ae_recurrent_diffFlow_of_isHarmonic`, `ae_recurrent_ftrlPrimalCurve_of_isHarmonic`,
  `ae_recurrent_ftrlPrimalCurve_pushforward_of_isHarmonic`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_20203

section Liouville

/-- Divergence of a vector field `v : E → E` at `x`, defined as the trace of its Fréchet
derivative (`App-Continuous.tex:23`). -/
def vectorFieldDiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap

/-- Unfolding formula for `vectorFieldDiv`. -/
theorem vectorFieldDiv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (x : E) :
    vectorFieldDiv v x = LinearMap.trace ℝ E (fderiv ℝ v x).toLinearMap := by
  rfl

/-- Coordinate partial-derivative formula for `vectorFieldDiv` on `EuclideanSpace ℝ κ`
(`App-Continuous.tex:23`). -/
theorem vectorFieldDiv_eq_sum_fderiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ κ)
    (hv : DifferentiableAt ℝ v x) :
    vectorFieldDiv v x =
      ∑ a : κ, fderiv ℝ (fun y ↦ v y a) x (EuclideanSpace.single a 1) := by
  rw [vectorFieldDiv_def]
  let b := (EuclideanSpace.basisFun κ ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcomp : fderiv ℝ (fun y ↦ v y a) x =
      (EuclideanSpace.proj (𝕜 := ℝ) a).comp (fderiv ℝ v x) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply, Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

open scoped Matrix.Norms.Operator in
/-- Along a globally Lipschitz `C¹` divergence-free vector field, the Jacobian determinant of
its flow equals `1` everywhere. -/
theorem det_fderiv_flowOfLipschitz_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ 1 v) (hdiv : ∀ x, vectorFieldDiv v x = 0) (t : ℝ) (x : E) :
    LinearMap.det (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x).toLinearMap = 1 := by
  let Φ := TauCeti.flowOfLipschitz v hv
  let b := Module.finBasis ℝ E
  let L : (E →L[ℝ] E) →L[ℝ] Matrix (Fin (Module.finrank ℝ E))
      (Fin (Module.finrank ℝ E)) ℝ :=
    { (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ) with
      cont := ((LinearMap.toMatrix b b).toLinearMap.comp
        (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional }
  have hL_apply (f : E →L[ℝ] E) : L f = LinearMap.toMatrix b b f.toLinearMap := rfl
  have hL_comp (f g : E →L[ℝ] E) : L (f.comp g) = L f * L g := by
    rw [hL_apply, hL_apply, hL_apply]
    exact LinearMap.toMatrix_comp b b b f.toLinearMap g.toLinearMap
  have hL_id : L (ContinuousLinearMap.id ℝ E) = 1 := by
    rw [hL_apply]; exact LinearMap.toMatrix_id b
  let A : ℝ → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun τ ↦ L (fderiv ℝ (Φ τ) x)
  have hdiff : ∀ s, Differentiable ℝ (Φ s) := TauCeti.differentiable_flowOfLipschitz_apply hv hvs
  have hunit (τ : ℝ) : IsUnit (A τ).det := by
    have hmul : L (fderiv ℝ (Φ (-τ)) (Φ τ x)) * A τ = 1 := by
      rw [← hL_comp, Flow.fderiv_neg_comp (hdiff (-τ) _) (hdiff τ x), hL_id]
    have hdet : (L (fderiv ℝ (Φ (-τ)) (Φ τ x))).det * (A τ).det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_exists_inv'.mpr ⟨_, hdet⟩
  have hderiv (τ : ℝ) : HasDerivAt (fun s ↦ (A s).det) 0 τ := by
    have hA : HasDerivAt A (L (fderiv ℝ v (Φ τ x)) * A τ) τ :=
      (L.hasFDerivAt.comp_hasDerivAt τ
        (TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv hvs x τ)).congr_deriv (hL_comp _ _)
    have hdet := (Matrix.hasFDerivAt_det (hunit τ)).comp_hasDerivAt τ hA
    have hval : ((A τ).det •
        (⟨Matrix.traceLinearMap (Fin (Module.finrank ℝ E)) ℝ ℝ,
          continuous_id.matrix_trace⟩ : Matrix _ _ ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix (Fin (Module.finrank ℝ E))
          (Fin (Module.finrank ℝ E)) ℝ) (A τ)⁻¹))
        (L (fderiv ℝ v (Φ τ x)) * A τ) = 0 := by
      change (A τ).det * Matrix.trace ((A τ)⁻¹ * (L (fderiv ℝ v (Φ τ x)) * A τ)) = 0
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ (hunit τ),
        one_mul, hL_apply, ← LinearMap.trace_eq_matrix_trace ℝ b, ← vectorFieldDiv_def,
        hdiv (Φ τ x), mul_zero]
    exact hval ▸ hdet
  have hconst : (A t).det = (A 0).det :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hderiv τ).differentiableAt)
      (fun τ ↦ (hderiv τ).deriv) t 0
  have h0 : (A 0).det = 1 := by
    have hΦ0 : Φ 0 = id := funext (Φ.map_zero_apply)
    simp only [A, hΦ0, fderiv_id, hL_id, Matrix.det_one]
  rw [← LinearMap.det_toMatrix b, ← hL_apply]
  exact hconst.trans h0

/-- **Liouville's theorem (image-volume form)** (`App-Continuous.tex:25-27`): the flow of a
globally Lipschitz `C¹` divergence-free vector field preserves the volume of every measurable
set. -/
theorem volume_image_flowOfLipschitz_of_div_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (hdiv : ∀ x, vectorFieldDiv v x = 0) (t : ℝ) {s : Set E} (hs : MeasurableSet s) :
    volume (TauCeti.flowOfLipschitz v hv t '' s) = volume s := by
  have hdiff := TauCeti.differentiable_flowOfLipschitz_apply hv hvs t
  have hinj : InjOn (TauCeti.flowOfLipschitz v hv t) s :=
    ((TauCeti.flowOfLipschitz v hv).toHomeomorph t).injective.injOn
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (μ := (volume : Measure E))
    hs (fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt) hinj
  rw [← hjac]
  have hdet : ∀ x, ENNReal.ofReal |(fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x).det| = 1 := by
    intro x
    have h1 : (fderiv ℝ (TauCeti.flowOfLipschitz v hv t) x).det = 1 :=
      det_fderiv_flowOfLipschitz_eq_one hv hvs hdiv t x
    simp [h1]
  simp_rw [hdet]
  exact setLIntegral_one s

/-- **Liouville's theorem (`MeasurePreserving` form)** (`App-Continuous.tex:25-27`): for a
globally Lipschitz `C¹` divergence-free vector field, `TauCeti.flowOfLipschitz v hv t` is
`MeasurePreserving` for every `t : ℝ`. -/
theorem measurePreserving_flowOfLipschitz_of_div_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v)
    (hdiv : ∀ x, vectorFieldDiv v x = 0) (t : ℝ) :
    MeasurePreserving (TauCeti.flowOfLipschitz v hv t) volume volume := by
  let Φ := TauCeti.flowOfLipschitz v hv
  have hmeas : Measurable (Φ t) := (Φ.toHomeomorph t).continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre : Φ t ⁻¹' s = Φ (-t) '' s := by
    ext x
    constructor
    · intro hx
      exact ⟨Φ t x, hx, Φ.map_neg_apply_map t x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, Flow.map_apply_map_neg] using hy
  rw [hpre]
  exact volume_image_flowOfLipschitz_of_div_eq_zero hv hvs hdiv (-t) hs

end Liouville

section PoincareRecurrence

/-- A point `x` is recurrent under a flow `Φ` if for every neighborhood `U` of `x` there is a
strictly increasing diverging sequence of times `t n → ∞` with `Φ (t n) x ∈ U`
(`App-Continuous.tex:29-33`). -/
def IsRecurrentFlowPt {E : Type*} [TopologicalSpace E] (Φ : Flow ℝ E) (x : E) : Prop :=
  ∀ U ∈ 𝓝 x, ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ ∀ n, Φ (t n) x ∈ U

/-- Unfolding formula for `IsRecurrentFlowPt`. -/
theorem isRecurrentFlowPt_def {E : Type*} [TopologicalSpace E] (Φ : Flow ℝ E) (x : E) :
    IsRecurrentFlowPt Φ x =
      (∀ U ∈ 𝓝 x, ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ ∀ n, Φ (t n) x ∈ U) := by
  rfl

/-- Characterization of `IsRecurrentFlowPt`. -/
@[simp]
theorem isRecurrentFlowPt_iff {E : Type*} [TopologicalSpace E] {Φ : Flow ℝ E} {x : E} :
    IsRecurrentFlowPt Φ x ↔
      ∀ U ∈ 𝓝 x, ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧ ∀ n, Φ (t n) x ∈ U := by
  exact Iff.rfl

/-- Sequential characterization of `IsRecurrentFlowPt` on a pseudo-metric space: `x` is
recurrent iff there is a single strictly increasing diverging sequence `t n → ∞` along which
`Φ (t n) x → x`. -/
theorem isRecurrentFlowPt_iff_exists_tendsto {E : Type*} [PseudoMetricSpace E]
    (Φ : Flow ℝ E) (x : E) :
    IsRecurrentFlowPt Φ x ↔
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun n ↦ Φ (t n) x) atTop (𝓝 x) := by
  constructor
  · intro hrec
    have hex : ∀ (k : ℕ) (M : ℝ), ∃ τ : ℝ, M < τ ∧
        Φ τ x ∈ Metric.ball x (1 / ((k : ℝ) + 1)) := by
      intro k M
      have hmem : Metric.ball x (1 / ((k : ℝ) + 1)) ∈ 𝓝 x :=
        Metric.ball_mem_nhds x (by positivity)
      obtain ⟨s, _, hstend, hsU⟩ := hrec _ hmem
      obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp hstend) (M + 1)
      exact ⟨s N, by linarith [hN N le_rfl], hsU N⟩
    let step : ℕ → ℝ → ℝ := fun k M ↦ Classical.choose (hex k M)
    have hstep_gt (k : ℕ) (M : ℝ) : M < step k M := (Classical.choose_spec (hex k M)).1
    have hstep_ball (k : ℕ) (M : ℝ) :
        Φ (step k M) x ∈ Metric.ball x (1 / ((k : ℝ) + 1)) :=
      (Classical.choose_spec (hex k M)).2
    let t : ℕ → ℝ := Nat.rec (step 0 0) (fun k prev ↦ step (k + 1) (max prev ((k : ℝ) + 1)))
    have ht_mono : StrictMono t := strictMono_nat_of_lt_succ fun k ↦
      (le_max_left (t k) ((k : ℝ) + 1)).trans_lt (hstep_gt (k + 1) _)
    have ht_ge (n : ℕ) : (n : ℝ) < t n := by
      cases n with
      | zero => simpa [t] using hstep_gt 0 0
      | succ k =>
        have h := (le_max_right (t k) ((k : ℝ) + 1)).trans_lt (hstep_gt (k + 1) _)
        simpa [t, Nat.cast_succ] using h
    have ht_top : Tendsto t atTop atTop :=
      tendsto_atTop_mono (fun n ↦ (ht_ge n).le) tendsto_natCast_atTop_atTop
    have ht_ball (n : ℕ) : dist (Φ (t n) x) x < 1 / ((n : ℝ) + 1) := by
      cases n with
      | zero => simpa [t, Metric.mem_ball] using hstep_ball 0 0
      | succ k =>
        simpa [t, Metric.mem_ball, Nat.cast_succ] using
          hstep_ball (k + 1) (max (t k) ((k : ℝ) + 1))
    refine ⟨t, ht_mono, ht_top, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (ht_ball n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
  · rintro ⟨t, hmono, htop, htend⟩ U hU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually hU)
    refine ⟨fun n ↦ t (n + N), fun a b hab ↦ hmono (Nat.add_lt_add_right hab N),
      htop.comp (tendsto_add_atTop_nat N), fun n ↦ hN (n + N) (Nat.le_add_left N n)⟩

private lemma flow_iterate_one {E : Type*} [TopologicalSpace E] (Φ : Flow ℝ E) (x : E) (n : ℕ) :
    (Φ 1)^[n] x = Φ (n : ℝ) x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Φ.map_add, Nat.cast_succ, add_comm]

private lemma measurePreserving_restrict_of_preimage_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → α} (hf : MeasurePreserving f μ μ) {s : Set α}
    (hs : MeasurableSet s) (hinv : f ⁻¹' s = s) :
    MeasurePreserving f (μ.restrict s) (μ.restrict s) := by
  refine ⟨hf.measurable, ?_⟩
  ext t ht
  rw [Measure.map_apply hf.measurable ht, Measure.restrict_apply (hf.measurable ht),
    Measure.restrict_apply ht]
  conv_lhs => rw [← hinv, ← Set.preimage_inter]
  exact hf.measure_preimage (ht.inter hs).nullMeasurableSet

/-- **Poincaré's recurrence theorem** (`App-Continuous.tex:36-38`): if a continuous flow on a
finite-dimensional real normed space preserves volume and every orbit is bounded, then
almost every point is recurrent. -/
theorem ae_isRecurrentFlowPt_of_measurePreserving_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    (Φ : Flow ℝ E) (hmp : ∀ t : ℝ, MeasurePreserving (Φ t) volume volume)
    (hbdd : ∀ x : E, ∃ R : ℝ, ∀ t : ℝ, ‖Φ t x‖ ≤ R) :
    ∀ᵐ x ∂(volume : Measure E), IsRecurrentFlowPt Φ x := by
  let B : ℕ → Set E := fun R ↦ {x | ∀ t : ℝ, ‖Φ t x‖ ≤ (R : ℝ)}
  have hB_closed (R : ℕ) : IsClosed (B R) := by
    have hEq : B R = ⋂ t : ℝ, {x : E | ‖Φ t x‖ ≤ (R : ℝ)} := by ext x; simp [B]
    rw [hEq]
    exact isClosed_iInter fun t ↦
      isClosed_le ((Φ.continuous continuous_const continuous_id).norm) continuous_const
  have hB_meas (R : ℕ) : MeasurableSet (B R) := (hB_closed R).measurableSet
  have hB_lt_top (R : ℕ) : (volume : Measure E) (B R) < ⊤ := by
    refine (measure_mono ?_).trans_lt (measure_closedBall_lt_top (x := (0 : E)) (r := (R : ℝ)))
    intro x hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using hx 0
  have hB_inv (R : ℕ) : Φ 1 ⁻¹' B R = B R := by
    ext x
    constructor
    · intro hx t
      have h := hx (t - 1)
      rw [← Φ.map_add] at h
      simpa [sub_add_cancel] using h
    · intro hx t
      rw [← Φ.map_add]
      exact hx (t + 1)
  have hrec_B (R : ℕ) : ∀ᵐ x ∂((volume : Measure E).restrict (B R)), IsRecurrentFlowPt Φ x := by
    have _ : IsFiniteMeasure ((volume : Measure E).restrict (B R)) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hB_lt_top R⟩
    have hmpR : MeasurePreserving (Φ 1) ((volume : Measure E).restrict (B R))
        ((volume : Measure E).restrict (B R)) :=
      measurePreserving_restrict_of_preimage_eq (hmp 1) (hB_meas R) (hB_inv R)
    filter_upwards [hmpR.conservative.ae_frequently_mem_of_mem_nhds] with x hx U hU
    obtain ⟨k, hk_mono, hk_mem⟩ := Filter.extraction_of_frequently_atTop (hx U hU)
    refine ⟨fun n ↦ (k n : ℝ), fun a b hab ↦ Nat.cast_lt.mpr (hk_mono hab),
      tendsto_natCast_atTop_atTop.comp hk_mono.tendsto_atTop, fun n ↦ ?_⟩
    rw [← flow_iterate_one]
    exact hk_mem n
  have huniv : (⋃ R : ℕ, B R) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨C, hC⟩ := hbdd x
    exact ⟨Nat.ceil (max C 0), fun t ↦
      (hC t).trans ((le_max_left C 0).trans (Nat.le_ceil _))⟩
  rw [ae_iff]
  have hdecomp : {x : E | ¬ IsRecurrentFlowPt Φ x} =
      ⋃ R : ℕ, {x : E | ¬ IsRecurrentFlowPt Φ x} ∩ B R := by
    rw [← Set.inter_iUnion, huniv, Set.inter_univ]
  rw [hdecomp]
  refine measure_iUnion_null fun R ↦ ?_
  have h0 := (ae_restrict_iff' (hB_meas R)).mp (hrec_B R)
  rw [ae_iff] at h0
  convert h0 using 2
  ext x
  simp [and_comm]

end PoincareRecurrence

section DiffFlowVolumePreserving

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- Player `i`'s coordinates of `diffVectorField` depend only on the coordinates of players
`j ≠ i` (`App-Continuous.tex:321-324`). -/
theorem diffVectorField_eq_of_eq_ne (u : ι → (∀ j, A j) → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (a₀ : ∀ i, A i) {z z' : DiffSpace A a₀}
    {i : ι} (hz : ∀ q : Σ j, {b : A j // b ≠ a₀ j}, q.1 ≠ i → z' q = z q)
    (b : {c : A i // c ≠ a₀ i}) :
    diffVectorField u h a₀ z' ⟨i, b⟩ = diffVectorField u h a₀ z ⟨i, b⟩ := by
  have heff : ∀ j, j ≠ i → effMirrorProd h a₀ z' j = effMirrorProd h a₀ z j := by
    intro j hj
    rw [effMirrorProd_apply, effMirrorProd_apply]
    congr 1
    ext a
    rw [coeDiff_apply, coeDiff_apply]
    split_ifs with ha
    · rfl
    · exact hz ⟨j, ⟨a, ha⟩⟩ hj
  have hp := playerPayoffField_eq_of_eq_ne u i heff
  rw [diffVectorField_apply, diffVectorField_apply, hp]

/-- Each diagonal directional derivative of `diffVectorField` vanishes identically
(`App-Continuous.tex:312-324`). -/
theorem hasDerivAt_diffVectorField_diag (u : ι → (∀ j, A j) → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (a₀ : ∀ i, A i) (z : DiffSpace A a₀)
    (p : Σ i, {b : A i // b ≠ a₀ i}) :
    HasDerivAt (fun t : ℝ ↦ diffVectorField u h a₀ (z + t • EuclideanSpace.single p 1) p) 0 0 := by
  have hconst : (fun t : ℝ ↦ diffVectorField u h a₀ (z + t • EuclideanSpace.single p 1) p) =
      fun _ ↦ diffVectorField u h a₀ z p := by
    funext t
    rcases p with ⟨i, b⟩
    refine diffVectorField_eq_of_eq_ne u h a₀ (fun q hqi ↦ ?_) b
    have hqp : q ≠ ⟨i, b⟩ := fun hq ↦ hqi (congrArg Sigma.fst hq)
    simp [hqp]
  rw [hconst]
  exact hasDerivAt_const 0 _

/-- Smooth-case vanishing divergence of `diffVectorField` (`App-Continuous.tex:312-324`):
whenever `diffVectorField u h a₀` is differentiable at `z`, its divergence is `0`. -/
theorem vectorFieldDiv_diffVectorField_eq_zero_of_differentiableAt (u : ι → (∀ j, A j) → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (a₀ : ∀ i, A i) (z : DiffSpace A a₀)
    (hdiff : DifferentiableAt ℝ (diffVectorField u h a₀) z) :
    vectorFieldDiv (diffVectorField u h a₀) z = 0 := by
  rw [vectorFieldDiv_eq_sum_fderiv _ z hdiff]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hcoord : DifferentiableAt ℝ (fun w ↦ diffVectorField u h a₀ w p) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) p).differentiableAt.comp z hdiff
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single p 1)
      (EuclideanSpace.single p 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p (1 : ℝ))).const_add z
  have hcomp := hcoord.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  exact hcomp.unique (hasDerivAt_diffVectorField_diag u h a₀ z p)

private lemma differentiable_finsetProd {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset κ) (f : κ → E → ℝ) (hf : ∀ k ∈ s, Differentiable ℝ (f k)) :
    Differentiable ℝ (fun x ↦ ∏ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hks ih =>
    have heq : (fun x ↦ ∏ j ∈ insert k s, f j x) = fun x ↦ f k x * ∏ j ∈ s, f j x :=
      funext fun x ↦ Finset.prod_insert hks
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiable_playerPayoffField (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    Differentiable ℝ (playerPayoffField u i) := by
  have hcoord (b : A i) : Differentiable ℝ (fun x : StrategyAmbient A ↦
      playerPayoffField u i x b) := by
    have heq : (fun x : StrategyAmbient A ↦ playerPayoffField u i x b) =
        fun x ↦ ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j ↦ a i = b),
          (∏ j ∈ Finset.univ.erase i, x j (a j)) * u i a :=
      funext fun x ↦ playerPayoffField_apply_eq_sum u i x b
    rw [heq]
    refine Differentiable.fun_sum fun a _ ↦
      (differentiable_finsetProd _ _ fun j _ ↦ ?_).mul_const _
    have h1 : Differentiable ℝ (fun x : StrategyAmbient A ↦ x j) :=
      (PiLp.proj (p := 2) (fun k : ι ↦ EuclideanSpace ℝ (A k)) j).differentiable
    exact (EuclideanSpace.proj (𝕜 := ℝ) (a j)).differentiable.comp h1
  intro x
  have hpi : DifferentiableAt ℝ (fun y : StrategyAmbient A ↦ (playerPayoffField u i y).ofLp) x :=
    differentiableAt_pi.mpr fun b ↦ hcoord b x
  exact (EuclideanSpace.equiv (A i) ℝ).symm.differentiableAt.comp x hpi

/-- Smooth-case vanishing divergence of `diffVectorField` under differentiability of the
effective mirror map `effMirrorProd h a₀` (`App-Continuous.tex:312-324`). -/
theorem vectorFieldDiv_diffVectorField_eq_zero (u : ι → (∀ j, A j) → ℝ)
    (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ) (a₀ : ∀ i, A i) (z : DiffSpace A a₀)
    (heff : DifferentiableAt ℝ (effMirrorProd h a₀) z) :
    vectorFieldDiv (diffVectorField u h a₀) z = 0 := by
  have hpf : DifferentiableAt ℝ (payoffField u) (effMirrorProd h a₀ z) := by
    have hpi : DifferentiableAt ℝ (fun x : StrategyAmbient A ↦ (payoffField u x).ofLp)
        (effMirrorProd h a₀ z) :=
      differentiableAt_pi.mpr fun i ↦ differentiable_playerPayoffField u i _
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun i ↦ EuclideanSpace ℝ (A i))).symm
    exact e.differentiableAt.comp _ hpi
  have hdiff : DifferentiableAt ℝ (diffVectorField u h a₀) z :=
    (piDiffProd a₀).differentiableAt.comp _ (hpf.comp z heff)
  exact vectorFieldDiv_diffVectorField_eq_zero_of_differentiableAt u h a₀ z hdiff

/-! ### Unconditional volume-preservation via Gauss–Seidel block-shear splitting -/

private lemma measurePreserving_prod_shear {α β : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] [FiniteDimensional ℝ α] [MeasureSpace α] [BorelSpace α]
    [Measure.IsAddHaarMeasure (volume : Measure α)]
    [MeasureSpace β] [SigmaFinite (volume : Measure β)]
    {f : β → α} (hf : Measurable f) :
    MeasurePreserving (fun p : α × β ↦ (p.1 + f p.2, p.2)) volume volume := by
  have hmeas : Measurable (fun p : α × β ↦ (p.1 + f p.2, p.2)) :=
    (measurable_fst.add (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hmeas hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y ↦ ?_
  have hpre : (Prod.mk · y) ⁻¹' ((fun p : α × β ↦ (p.1 + f p.2, p.2)) ⁻¹' s) =
      (· + f y) ⁻¹' ((Prod.mk · y) ⁻¹' s) := rfl
  rw [hpre, MeasureTheory.measure_preimage_add_right]

private lemma measurePreserving_block_shear {κ : Type*} [Fintype κ]
    (p : κ → Prop) {g : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    (hg_meas : Measurable g) (hg_zero : ∀ z k, ¬ p k → g z k = 0)
    (hg_indep : ∀ z z', (∀ k, ¬ p k → z' k = z k) → g z' = g z) :
    MeasurePreserving (fun z ↦ z + g z) volume volume := by
  classical
  let e₁ : EuclideanSpace ℝ κ ≃ᵐ (κ → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).toHomeomorph.toMeasurableEquiv
  let e₂ : (κ → ℝ) ≃ᵐ ({k // p k} → ℝ) × ({k // ¬ p k} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : κ ↦ ℝ) p
  let e : EuclideanSpace ℝ κ ≃ᵐ ({k // p k} → ℝ) × ({k // ¬ p k} → ℝ) := e₁.trans e₂
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : κ ↦ ℝ) p).comp
      (PiLp.volume_preserving_ofLp κ)
  let lift : ({k // ¬ p k} → ℝ) → EuclideanSpace ℝ κ := fun y ↦ e.symm (0, y)
  have hlift_meas : Measurable lift :=
    e.symm.measurable.comp (measurable_const.prodMk measurable_id)
  let f : ({k // ¬ p k} → ℝ) → ({k // p k} → ℝ) := fun y k ↦ g (lift y) k.1
  have hf_meas : Measurable f := Measurable.of_eval fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k.1).continuous.measurable.comp (hg_meas.comp hlift_meas)
  have hconj : (fun z ↦ z + g z) =
      e.symm ∘ (fun q : ({k // p k} → ℝ) × ({k // ¬ p k} → ℝ) ↦ (q.1 + f q.2, q.2)) ∘ e := by
    funext z
    apply e.injective
    rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply]
    have hg_eq : g (lift (e z).2) = g z := by
      refine hg_indep z (lift (e z).2) fun k hk ↦ ?_
      change (e (e.symm (0, (e z).2))).2 ⟨k, hk⟩ = (e z).2 ⟨k, hk⟩
      rw [e.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · funext ⟨k, hk⟩
      change z k + g z k = z k + g (lift (e z).2) k
      rw [hg_eq]
    · funext ⟨k, hk⟩
      change z k + g z k = z k
      rw [hg_zero z k hk, add_zero]
  rw [hconj]
  exact he_mp.symm.comp ((measurePreserving_prod_shear hf_meas).comp he_mp)

private def projPlayer (a₀ : ∀ i, A i) (i : ι) (w : DiffSpace A a₀) : DiffSpace A a₀ :=
  WithLp.toLp 2 fun q ↦ if q.1 = i then w q else 0

private def projList (a₀ : ∀ i, A i) (l : List ι) (w : DiffSpace A a₀) : DiffSpace A a₀ :=
  WithLp.toLp 2 fun q ↦ if q.1 ∈ l then w q else 0

private lemma norm_projPlayer_le (a₀ : ∀ i, A i) (i : ι) (w : DiffSpace A a₀) :
    ‖projPlayer a₀ i w‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ ↦ ?_)
  dsimp [projPlayer]
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

private lemma norm_projList_le (a₀ : ∀ i, A i) (l : List ι) (w : DiffSpace A a₀) :
    ‖projList a₀ l w‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ ↦ ?_)
  dsimp [projList]
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

private def playerShear (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (a₀ : ∀ i, A i) (i : ι) (s : ℝ) (z : DiffSpace A a₀) : DiffSpace A a₀ :=
  z + s • projPlayer a₀ i (diffVectorField u h a₀ z)

private lemma measurePreserving_playerShear (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (i : ι) (s : ℝ) :
    MeasurePreserving (playerShear u h a₀ i s) volume volume := by
  have hcont : Continuous (fun z ↦ s • projPlayer a₀ i (diffVectorField u h a₀ z)) := by
    have hW : Continuous (diffVectorField u h a₀) :=
      (exists_lipschitzWith_diffVectorField u a₀ hr).choose_spec.continuous
    refine (continuous_const : Continuous fun _ : DiffSpace A a₀ ↦ s).smul ?_
    have hpi : Continuous (fun z ↦ fun q : Σ j, {b : A j // b ≠ a₀ j} ↦
        if q.1 = i then diffVectorField u h a₀ z q else 0) :=
      continuous_pi fun q ↦ by
        split_ifs
        · exact (EuclideanSpace.proj (𝕜 := ℝ) q).continuous.comp hW
        · exact continuous_const
    exact (PiLp.continuous_toLp 2 _).comp hpi
  refine measurePreserving_block_shear (fun q : Σ j, {b : A j // b ≠ a₀ j} ↦ q.1 = i)
    hcont.measurable (fun z q hq ↦ by simp [projPlayer, hq]) (fun z z' hzz' ↦ ?_)
  ext ⟨j, b⟩
  simp only [PiLp.smul_apply, smul_eq_mul, projPlayer]
  split_ifs with hj
  · subst hj
    rw [diffVectorField_eq_of_eq_ne u h a₀ hzz' b]
  · rfl

private def gsFold (u : ι → (∀ j, A j) → ℝ) (h : ∀ i, EuclideanSpace ℝ (A i) → ℝ)
    (a₀ : ∀ i, A i) : List ι → ℝ → DiffSpace A a₀ → DiffSpace A a₀
  | [], _, z => z
  | i :: l, s, z => gsFold u h a₀ l s (playerShear u h a₀ i s z)

private lemma measurePreserving_gsFold (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (l : List ι) (s : ℝ) :
    MeasurePreserving (gsFold u h a₀ l s) volume volume := by
  induction l with
  | nil => exact MeasurePreserving.id volume
  | cons i l ih => exact ih.comp (measurePreserving_playerShear u a₀ hr i s)

private lemma exists_bound_diffVectorField (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : DiffSpace A a₀, ‖diffVectorField u h a₀ z‖ ≤ M := by
  have hcomp : IsCompact (strategySpace A) := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun i : ι ↦ EuclideanSpace ℝ (A i))
    have hpre : strategySpace A = e ⁻¹' Set.univ.pi (fun i ↦ simplexSet (A i)) := by
      ext x; simp [mem_strategySpace_iff, e]
    rw [hpre]
    exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_univ_pi fun i ↦ simplexSet_isCompact _)
  have hcont : Continuous (fun x : StrategyAmbient A ↦ piDiffProd a₀ (payoffField u x)) := by
    refine (piDiffProd a₀).continuous.comp ?_
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ continuous_playerPayoffField u i)
  obtain ⟨M, hM⟩ := (hcomp.image hcont).isBounded.subset_closedBall 0
  refine ⟨max M 0, le_max_right _ _, fun z ↦ ?_⟩
  have hmem := hM ⟨effMirrorProd h a₀ z, effMirrorProd_mem_strategySpace a₀ hr z, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left _ _)

private lemma norm_gsFold_sub_le (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} {L : ℝ≥0} {M : ℝ}
    (hL : LipschitzWith L (diffVectorField u h a₀))
    (hbound : ∀ z, ‖diffVectorField u h a₀ z‖ ≤ M)
    (l : List ι) (hl : l.Nodup) (s : ℝ) (z : DiffSpace A a₀) :
    ‖gsFold u h a₀ l s z - (z + s • projList a₀ l (diffVectorField u h a₀ z))‖ ≤
      (l.length : ℝ) * (L : ℝ) * M * s ^ 2 := by
  induction l generalizing z with
  | nil =>
    have h0 : projList a₀ [] (diffVectorField u h a₀ z) = 0 := by ext q; simp [projList]
    simp [gsFold, h0]
  | cons i l ih =>
    rcases List.nodup_cons.mp hl with ⟨hi_not, hl_nd⟩
    let z₁ := playerShear u h a₀ i s z
    have hsplit (w : DiffSpace A a₀) :
        projList a₀ (i :: l) w = projPlayer a₀ i w + projList a₀ l w := by
      ext q
      simp only [projList, projPlayer, PiLp.add_apply, List.mem_cons]
      by_cases hqi : q.1 = i
      · subst hqi; simp [hi_not]
      · simp [hqi]
    have hdiff_eq : gsFold u h a₀ (i :: l) s z -
          (z + s • projList a₀ (i :: l) (diffVectorField u h a₀ z)) =
        (gsFold u h a₀ l s z₁ - (z₁ + s • projList a₀ l (diffVectorField u h a₀ z₁))) +
          s • projList a₀ l (diffVectorField u h a₀ z₁ - diffVectorField u h a₀ z) := by
      have hproj_sub : projList a₀ l (diffVectorField u h a₀ z₁ - diffVectorField u h a₀ z) =
          projList a₀ l (diffVectorField u h a₀ z₁) - projList a₀ l (diffVectorField u h a₀ z) := by
        ext q; dsimp [projList]; split_ifs <;> simp
      rw [hproj_sub, hsplit, smul_add, smul_sub]
      dsimp [gsFold, z₁, playerShear]
      abel
    have h1 := ih hl_nd z₁
    have hz1 : ‖z₁ - z‖ ≤ |s| * M := by
      have : z₁ - z = s • projPlayer a₀ i (diffVectorField u h a₀ z) := by
        dsimp [z₁, playerShear]; abel
      rw [this, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_projPlayer_le a₀ i _).trans (hbound z)) (abs_nonneg s)
    have h2 : ‖s • projList a₀ l (diffVectorField u h a₀ z₁ - diffVectorField u h a₀ z)‖ ≤
        (L : ℝ) * M * s ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hlip : ‖diffVectorField u h a₀ z₁ - diffVectorField u h a₀ z‖ ≤
          (L : ℝ) * ‖z₁ - z‖ := by
        simpa [dist_eq_norm] using hL.dist_le_mul z₁ z
      calc |s| * ‖projList a₀ l (diffVectorField u h a₀ z₁ - diffVectorField u h a₀ z)‖
          ≤ |s| * ‖diffVectorField u h a₀ z₁ - diffVectorField u h a₀ z‖ :=
            mul_le_mul_of_nonneg_left (norm_projList_le a₀ l _) (abs_nonneg s)
        _ ≤ |s| * ((L : ℝ) * (|s| * M)) :=
            mul_le_mul_of_nonneg_left
              (hlip.trans (mul_le_mul_of_nonneg_left hz1 L.2)) (abs_nonneg s)
        _ = (L : ℝ) * M * s ^ 2 := by rw [← sq_abs s]; ring
    rw [hdiff_eq]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ (l.length : ℝ) * (L : ℝ) * M * s ^ 2 + (L : ℝ) * M * s ^ 2 := add_le_add h1 h2
      _ = ((i :: l).length : ℝ) * (L : ℝ) * M * s ^ 2 := by simp; ring

private lemma norm_gsFold_lip (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L (diffVectorField u h a₀)) (l : List ι) (s : ℝ)
    (z z' : DiffSpace A a₀) :
    ‖gsFold u h a₀ l s z - gsFold u h a₀ l s z'‖ ≤
      Real.exp ((l.length : ℝ) * (L : ℝ) * |s|) * ‖z - z'‖ := by
  induction l generalizing z z' with
  | nil => simp [gsFold]
  | cons i l ih =>
    have hstep : ‖playerShear u h a₀ i s z - playerShear u h a₀ i s z'‖ ≤
        Real.exp ((L : ℝ) * |s|) * ‖z - z'‖ := by
      have heq : playerShear u h a₀ i s z - playerShear u h a₀ i s z' =
          (z - z') +
            s • projPlayer a₀ i (diffVectorField u h a₀ z - diffVectorField u h a₀ z') := by
        have hp : projPlayer a₀ i (diffVectorField u h a₀ z - diffVectorField u h a₀ z') =
            projPlayer a₀ i (diffVectorField u h a₀ z) -
              projPlayer a₀ i (diffVectorField u h a₀ z') := by
          ext q; dsimp [projPlayer]; split_ifs <;> simp
        rw [hp, smul_sub]; dsimp [playerShear]; abel
      rw [heq]
      have hlip : ‖diffVectorField u h a₀ z - diffVectorField u h a₀ z'‖ ≤
          (L : ℝ) * ‖z - z'‖ := by
        simpa [dist_eq_norm] using hL.dist_le_mul z z'
      have h2 : ‖s • projPlayer a₀ i (diffVectorField u h a₀ z - diffVectorField u h a₀ z')‖ ≤
          |s| * ((L : ℝ) * ‖z - z'‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_projPlayer_le a₀ i _).trans hlip) (abs_nonneg s)
      have hexp : 1 + (L : ℝ) * |s| ≤ Real.exp ((L : ℝ) * |s|) := by
        linarith [Real.add_one_le_exp ((L : ℝ) * |s|)]
      calc ‖(z - z') + _‖ ≤ ‖z - z'‖ + |s| * ((L : ℝ) * ‖z - z'‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl h2)
        _ = (1 + (L : ℝ) * |s|) * ‖z - z'‖ := by ring
        _ ≤ Real.exp ((L : ℝ) * |s|) * ‖z - z'‖ :=
            mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
    calc ‖gsFold u h a₀ (i :: l) s z - gsFold u h a₀ (i :: l) s z'‖
        ≤ Real.exp ((l.length : ℝ) * (L : ℝ) * |s|) *
            ‖playerShear u h a₀ i s z - playerShear u h a₀ i s z'‖ := ih _ _
      _ ≤ Real.exp ((l.length : ℝ) * (L : ℝ) * |s|) *
            (Real.exp ((L : ℝ) * |s|) * ‖z - z'‖) :=
          mul_le_mul_of_nonneg_left hstep (Real.exp_nonneg _)
      _ = Real.exp (((i :: l).length : ℝ) * (L : ℝ) * |s|) * ‖z - z'‖ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; simp; ring

private lemma norm_diffFlow_sub_euler_le (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h)
    {L : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hL : LipschitzWith L (diffVectorField u h a₀))
    (hbound : ∀ z, ‖diffVectorField u h a₀ z‖ ≤ M) (s : ℝ) (z : DiffSpace A a₀) :
    ‖diffFlow u a₀ hr s z - (z + s • diffVectorField u h a₀ z)‖ ≤ (L : ℝ) * M * s ^ 2 := by
  have hcont : Continuous (fun τ : ℝ ↦ diffVectorField u h a₀ (diffFlow u a₀ hr τ z)) :=
    hL.continuous.comp ((diffFlow u a₀ hr).continuous continuous_id continuous_const)
  have hint (r : ℝ) : diffFlow u a₀ hr r z - z =
      ∫ τ in (0 : ℝ)..r, diffVectorField u h a₀ (diffFlow u a₀ hr τ z) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_diffFlow u a₀ hr z τ) (hcont.intervalIntegrable 0 r)
    rw [diffFlow_zero] at hftc
    exact hftc.symm
  have hsub : diffFlow u a₀ hr s z - (z + s • diffVectorField u h a₀ z) =
      ∫ τ in (0 : ℝ)..s, (diffVectorField u h a₀ (diffFlow u a₀ hr τ z) -
        diffVectorField u h a₀ z) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 s) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, ← hint s]
    abel
  rw [hsub]
  have hbound_int : ∀ τ ∈ Set.uIoc (0 : ℝ) s,
      ‖diffVectorField u h a₀ (diffFlow u a₀ hr τ z) - diffVectorField u h a₀ z‖ ≤
        (L : ℝ) * M * |s| := by
    intro τ hτ
    have hτs : |τ| ≤ |s| := by
      have hdist := Real.dist_le_of_mem_uIcc (Set.uIoc_subset_uIcc hτ) Set.left_mem_uIcc
      simpa [Real.dist_eq] using hdist
    have hflow_sub : ‖diffFlow u a₀ hr τ z - z‖ ≤ M * |τ| := by
      rw [hint τ]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
        (fun r _ ↦ hbound (diffFlow u a₀ hr r z))
      simpa [sub_zero] using hle
    have hlip : ‖diffVectorField u h a₀ (diffFlow u a₀ hr τ z) - diffVectorField u h a₀ z‖ ≤
        (L : ℝ) * ‖diffFlow u a₀ hr τ z - z‖ := by
      simpa [dist_eq_norm] using hL.dist_le_mul (diffFlow u a₀ hr τ z) z
    calc _ ≤ (L : ℝ) * (M * |τ|) := hlip.trans (mul_le_mul_of_nonneg_left hflow_sub L.2)
      _ ≤ (L : ℝ) * (M * |s|) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hτs hM) L.2
      _ = (L : ℝ) * M * |s| := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound_int
  calc ‖∫ τ in (0 : ℝ)..s, (diffVectorField u h a₀ (diffFlow u a₀ hr τ z) -
        diffVectorField u h a₀ z)‖
      ≤ (L : ℝ) * M * |s| * |s - 0| := hle
    _ = (L : ℝ) * M * s ^ 2 := by rw [sub_zero, mul_assoc, ← sq, sq_abs]

private lemma measurePreserving_of_uniform_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    (Φ : E ≃ₜ E) (f g : ℕ → E → E)
    (hf_mp : ∀ n, MeasurePreserving (f n) volume volume)
    (hg_mp : ∀ n, MeasurePreserving (g n) volume volume)
    (hf_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, dist (f n x) (Φ x) < ε)
    (hg_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, dist (g n x) (Φ.symm x) < ε) :
    MeasurePreserving Φ volume volume := by
  have hle_compact : ∀ (Ψ : E ≃ₜ E) (fn : ℕ → E → E),
      (∀ n, MeasurePreserving (fn n) volume volume) →
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, dist (fn n x) (Ψ x) < ε) →
      ∀ K : Set E, IsCompact K → (volume : Measure E) K ≤ volume (Ψ '' K) := by
    intro Ψ fn hmp hunif K hK
    have hKc : IsCompact (Ψ '' K) := hK.image Ψ.continuous
    rw [hKc.measure_eq_iInf_isOpen]
    refine le_iInf fun U ↦ le_iInf fun hKU ↦ le_iInf fun hU ↦ ?_
    obtain ⟨δ, hδ, hthick⟩ := hKc.exists_thickening_subset_open hU hKU
    obtain ⟨N, hN⟩ := hunif δ hδ
    have hsub : K ⊆ fn N ⁻¹' U := fun x hx ↦ hthick <|
      Metric.mem_thickening_iff.mpr ⟨Ψ x, ⟨x, hx, rfl⟩, hN N le_rfl x⟩
    exact (measure_mono hsub).trans_eq
      ((hmp N).measure_preimage hU.measurableSet.nullMeasurableSet)
  have heq_compact (K : Set E) (hK : IsCompact K) :
      (volume : Measure E) (Φ '' K) = volume K := by
    refine le_antisymm ?_ (hle_compact Φ f hf_mp hf_unif K hK)
    have h1 := hle_compact Φ.symm g hg_mp hg_unif (Φ '' K) (hK.image Φ.continuous)
    simpa [Set.image_image] using h1
  have heq_open (U : Set E) (hU : IsOpen U) :
      (Measure.map Φ volume) U = (volume : Measure E) U := by
    rw [Measure.map_apply Φ.continuous.measurable hU.measurableSet]
    have hU' : IsOpen (Φ ⁻¹' U) := hU.preimage Φ.continuous
    rw [hU'.measure_eq_iSup_isCompact (μ := (volume : Measure E)),
      hU.measure_eq_iSup_isCompact (μ := (volume : Measure E))]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
      rw [← heq_compact K hK]
      exact le_iSup₂_of_le (Φ '' K) (Set.image_subset_iff.mpr hKU)
        (le_iSup_of_le (hK.image Φ.continuous) le_rfl)
    · refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
      have hK' : IsCompact (Φ.symm '' K) := hK.image Φ.symm.continuous
      have hsub : Φ.symm '' K ⊆ Φ ⁻¹' U := by
        rintro _ ⟨y, hy, rfl⟩; simpa using hKU hy
      have himg : Φ '' (Φ.symm '' K) = K := by simp [Set.image_image]
      rw [← himg, heq_compact _ hK']
      exact le_iSup₂_of_le (Φ.symm '' K) hsub (le_iSup_of_le hK' le_rfl)
  refine ⟨Φ.continuous.measurable, ?_⟩
  refine Measure.ext_of_generateFrom_of_iUnion (C := {U : Set E | IsOpen U})
    (B := fun n : ℕ ↦ Metric.ball (0 : E) n)
    (BorelSpace.measurable_eq (α := E)) isPiSystem_isOpen
    (by ext x; simp only [Set.mem_iUnion, Metric.mem_ball, Set.mem_univ, iff_true];
        exact exists_nat_gt (dist x 0))
    (fun n ↦ Metric.isOpen_ball)
    (fun n ↦ by
      rw [heq_open _ Metric.isOpen_ball]
      exact measure_ball_lt_top.ne)
    (fun U hU ↦ heq_open U hU)

/-- **Unconditional volume-preservation of `diffFlow`** (`App-Continuous.tex:302`):
for EVERY `IsRegularizerProfile h` (without assuming differentiability of the mirror map),
the reduced FTRL flow `diffFlow u a₀ hr t` preserves Lebesgue measure on `DiffSpace A a₀`. -/
theorem measurePreserving_diffFlow (u : ι → (∀ j, A j) → ℝ) (a₀ : ∀ i, A i)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) (t : ℝ) :
    MeasurePreserving (diffFlow u a₀ hr t) volume volume := by
  let players : List ι := Finset.univ.toList
  have hnd : players.Nodup := Finset.nodup_toList Finset.univ
  have hmem_all : ∀ i : ι, i ∈ players := fun i ↦ Finset.mem_toList.mpr (Finset.mem_univ i)
  obtain ⟨L, hL⟩ := exists_lipschitzWith_diffVectorField u a₀ hr
  obtain ⟨M, hM, hbound⟩ := exists_bound_diffVectorField u a₀ hr
  let C : ℝ := ((players.length : ℝ) + 1) * (L : ℝ) * M
  have hC : 0 ≤ C := by positivity
  have hstep_err (s : ℝ) (z : DiffSpace A a₀) :
      ‖gsFold u h a₀ players s z - diffFlow u a₀ hr s z‖ ≤ C * s ^ 2 := by
    have hproj : projList a₀ players (diffVectorField u h a₀ z) = diffVectorField u h a₀ z := by
      ext q; simp [projList, hmem_all q.1]
    have h1 := norm_gsFold_sub_le u a₀ hL hbound players hnd s z
    rw [hproj] at h1
    have h2 := norm_diffFlow_sub_euler_le u a₀ hr hM hL hbound s z
    have htri := norm_sub_le_norm_sub_add_norm_sub (gsFold u h a₀ players s z)
      (z + s • diffVectorField u h a₀ z) (diffFlow u a₀ hr s z)
    rw [norm_sub_rev (z + s • diffVectorField u h a₀ z)] at htri
    calc _ ≤ (players.length : ℝ) * (L : ℝ) * M * s ^ 2 + (L : ℝ) * M * s ^ 2 :=
          htri.trans (add_le_add h1 h2)
      _ = C * s ^ 2 := by dsimp [C]; ring
  have hiter (s : ℝ) (k : ℕ) (z : DiffSpace A a₀) :
      ‖(gsFold u h a₀ players s)^[k] z - diffFlow u a₀ hr ((k : ℝ) * s) z‖ ≤
        (k : ℝ) * Real.exp ((k : ℝ) * (players.length : ℝ) * (L : ℝ) * |s|) * (C * s ^ 2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let E := Real.exp ((players.length : ℝ) * (L : ℝ) * |s|)
      have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
      have hEk : Real.exp (((k + 1 : ℕ) : ℝ) * (players.length : ℝ) * (L : ℝ) * |s|) =
          E * Real.exp ((k : ℝ) * (players.length : ℝ) * (L : ℝ) * |s|) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have hEk1 : 1 ≤ Real.exp (((k + 1 : ℕ) : ℝ) * (players.length : ℝ) * (L : ℝ) * |s|) :=
        Real.one_le_exp (by positivity)
      have hflow : diffFlow u a₀ hr (((k + 1 : ℕ) : ℝ) * s) z =
          diffFlow u a₀ hr s (diffFlow u a₀ hr ((k : ℝ) * s) z) := by
        rw [← (diffFlow u a₀ hr).map_add]; congr 1; push_cast; ring
      rw [Function.iterate_succ_apply', hflow]
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (gsFold u h a₀ players s ((gsFold u h a₀ players s)^[k] z))
        (gsFold u h a₀ players s (diffFlow u a₀ hr ((k : ℝ) * s) z))
        (diffFlow u a₀ hr s (diffFlow u a₀ hr ((k : ℝ) * s) z))
      have h1 := (norm_gsFold_lip u a₀ hL players s _ _).trans
        (mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _))
      have h2 := hstep_err s (diffFlow u a₀ hr ((k : ℝ) * s) z)
      calc _ ≤ E * ((k : ℝ) * Real.exp ((k : ℝ) * (players.length : ℝ) * (L : ℝ) * |s|) *
              (C * s ^ 2)) + C * s ^ 2 := htri.trans (add_le_add h1 h2)
        _ ≤ (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * (players.length : ℝ) * (L : ℝ) * |s|) *
              (C * s ^ 2) +
            Real.exp (((k + 1 : ℕ) : ℝ) * (players.length : ℝ) * (L : ℝ) * |s|) *
              (C * s ^ 2) := by
            rw [hEk]
            have hle2 : C * s ^ 2 ≤
                E * Real.exp ((k : ℝ) * (players.length : ℝ) * (L : ℝ) * |s|) * (C * s ^ 2) :=
              le_mul_of_one_le_left (by positivity) (hEk ▸ hEk1)
            linarith
        _ = ((k + 1 : ℕ) : ℝ) *
              Real.exp (((k + 1 : ℕ) : ℝ) * (players.length : ℝ) * (L : ℝ) * |s|) *
              (C * s ^ 2) := by push_cast; ring
  have hunif (τ : ℝ) : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : DiffSpace A a₀,
      dist ((gsFold u h a₀ players (τ / (n + 1 : ℝ)))^[n + 1] z) (diffFlow u a₀ hr τ z) < ε := by
    intro ε hε
    let Kτ : ℝ := Real.exp ((players.length : ℝ) * (L : ℝ) * |τ|) * C * τ ^ 2
    have hKτ : 0 ≤ Kτ := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (Kτ / ε)
    refine ⟨N, fun n hn z ↦ ?_⟩
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h := hiter (τ / (n + 1 : ℝ)) (n + 1) z
    have hts : ((n + 1 : ℕ) : ℝ) * (τ / (n + 1 : ℝ)) = τ := by
      push_cast; exact mul_div_cancel₀ τ hn1.ne'
    have habs : ((n + 1 : ℕ) : ℝ) * (players.length : ℝ) * (L : ℝ) * |τ / (n + 1 : ℝ)| =
        (players.length : ℝ) * (L : ℝ) * |τ| := by
      rw [abs_div, abs_of_pos hn1]; push_cast; field_simp [hn1.ne']
    rw [hts, habs] at h
    rw [dist_eq_norm]
    have hbound_n : ((n + 1 : ℕ) : ℝ) * Real.exp ((players.length : ℝ) * (L : ℝ) * |τ|) *
        (C * (τ / (n + 1 : ℝ)) ^ 2) = Kτ / (n + 1 : ℝ) := by
      dsimp [Kτ]; push_cast; field_simp [hn1.ne']
    rw [hbound_n] at h
    have hdiv_lt : Kτ / (n + 1 : ℝ) < ε := by
      rw [div_lt_iff₀ hn1]
      have hN' : Kτ / ε < (n + 1 : ℝ) := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
      have hmul := (div_lt_iff₀ hε).mp hN'
      linarith
    exact h.trans_lt hdiv_lt
  exact measurePreserving_of_uniform_limit ((diffFlow u a₀ hr).toHomeomorph t)
    (fun n ↦ (gsFold u h a₀ players (t / (n + 1 : ℝ)))^[n + 1])
    (fun n ↦ (gsFold u h a₀ players ((-t) / (n + 1 : ℝ)))^[n + 1])
    (fun n ↦ (measurePreserving_gsFold u a₀ hr players _).iterate (n + 1))
    (fun n ↦ (measurePreserving_gsFold u a₀ hr players _).iterate (n + 1))
    (hunif t) (hunif (-t))

end DiffFlowVolumePreserving

section MainRecurrence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- **Main recurrence theorem in payoff-difference space (`thm:recurrence`,
`Body/Dynamics.tex:120-125`, `App-Continuous.tex:296-325`)**: in any harmonic game, for
Lebesgue-almost every `z₀ : DiffSpace A a₀`, both `diffFlow u a₀ hr` and the lifted primal
FTRL curve return arbitrarily close to their starting point along a strictly increasing
diverging sequence of times. -/
theorem ae_recurrent_diffFlow_of_isHarmonic {u : ι → (∀ j, A j) → ℝ} (hH : IsHarmonic u)
    (a₀ : ∀ i, A i) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) :
    ∀ᵐ z₀ ∂(volume : Measure (DiffSpace A a₀)),
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun n ↦ diffFlow u a₀ hr (t n) z₀) atTop (𝓝 z₀) ∧
        Tendsto (fun n ↦ ftrlPrimalCurve u hr (coeDiff a₀ z₀) (t n)) atTop
          (𝓝 (ftrlPrimalCurve u hr (coeDiff a₀ z₀) 0)) := by
  have _ : ∀ i, Nonempty (A i) := fun i ↦ ⟨a₀ i⟩
  obtain ⟨m, q, hsc⟩ := (isHarmonic_iff_exists_strategicCenter u).mp hH
  have hrec := ae_isRecurrentFlowPt_of_measurePreserving_bounded (diffFlow u a₀ hr)
    (measurePreserving_diffFlow u a₀ hr)
    (bounded_diffFlow_of_isStrategicCenter u a₀ hr hsc)
  filter_upwards [hrec] with z₀ hz₀
  obtain ⟨t, hmono, htop, htend⟩ := (isRecurrentFlowPt_iff_exists_tendsto _ z₀).mp hz₀
  refine ⟨t, hmono, htop, htend, ?_⟩
  have hprimal (s : ℝ) : ftrlPrimalCurve u hr (coeDiff a₀ z₀) s =
      effMirrorProd h a₀ (diffFlow u a₀ hr s z₀) := by
    rw [ftrlPrimalCurve_eq_effMirrorProd_diffFlow u a₀ hr, piDiffProd_coeDiff]
  simp_rw [hprimal, diffFlow_zero]
  exact ((continuous_effMirrorProd a₀ hr).tendsto z₀).comp htend

omit [DecidableEq ι] in
private lemma quasiMeasurePreserving_piDiffProd (a₀ : ∀ i, A i) :
    QuasiMeasurePreserving (piDiffProd a₀) (volume : Measure (StrategyAmbient A))
      (volume : Measure (DiffSpace A a₀)) := by
  let eLin : StrategyAmbient A ≃ₗ[ℝ] WithLp 2 (DiffSpace A a₀ × EuclideanSpace ℝ ι) :=
    { toFun := fun y ↦ WithLp.toLp 2 (piDiffProd a₀ y, WithLp.toLp 2 fun i ↦ y i (a₀ i))
      map_add' := fun y y' ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (map_add (piDiffProd a₀) y y') (by ext i; simp)
      map_smul' := fun c y ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext (map_smul (piDiffProd a₀) c y) (by ext i; simp)
      invFun := fun p ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun a ↦
        (if h : a = a₀ i then 0 else p.ofLp.1 ⟨i, ⟨a, h⟩⟩) + p.ofLp.2 i
      left_inv := fun y ↦ by
        ext i a
        change (if h : a = a₀ i then 0 else piDiffProd a₀ y ⟨i, ⟨a, h⟩⟩) + y i (a₀ i) = y i a
        split_ifs with ha
        · subst ha; simp
        · simp
      right_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2
        refine Prod.ext ?_ ?_
        · ext ⟨i, ⟨b, hb⟩⟩
          simp [piDiffProd_apply, hb]
        · ext i
          simp }
  let e : StrategyAmbient A ≃L[ℝ] WithLp 2 (DiffSpace A a₀ × EuclideanSpace ℝ ι) :=
    eLin.toContinuousLinearEquiv
  have hinv : Measure.IsAddLeftInvariant
      (Measure.map e (volume : Measure (StrategyAmbient A))) := by
    refine ⟨fun y ↦ ?_⟩
    rw [Measure.map_map (continuous_const_add y).measurable e.continuous.measurable]
    have hcomp_add : (y + ·) ∘ (e : StrategyAmbient A → _) =
        (e : StrategyAmbient A → _) ∘ (e.symm y + ·) := by
      funext x; simp [map_add]
    rw [hcomp_add, ← Measure.map_map e.continuous.measurable
      (continuous_const_add (e.symm y)).measurable, map_add_left_eq_self]
  have hfin : IsFiniteMeasureOnCompacts
      (Measure.map e (volume : Measure (StrategyAmbient A))) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply e.continuous.measurable hK.isClosed.measurableSet]
    exact (e.toHomeomorph.isCompact_preimage.mpr hK).measure_lt_top
  have he_qmp : QuasiMeasurePreserving e (volume : Measure (StrategyAmbient A))
      (volume : Measure (WithLp 2 (DiffSpace A a₀ × EuclideanSpace ℝ ι))) :=
    ⟨e.continuous.measurable.aemeasurable,
      Measure.absolutelyContinuous_isAddHaarMeasure
        (Measure.map e (volume : Measure (StrategyAmbient A))) volume⟩
  have hofLp_qmp : QuasiMeasurePreserving
      (@WithLp.ofLp 2 (DiffSpace A a₀ × EuclideanSpace ℝ ι)) volume volume :=
    (WithLp.volume_preserving_ofLp (U := DiffSpace A a₀) (V := EuclideanSpace ℝ ι))
      |>.quasiMeasurePreserving
  have hcomp : piDiffProd a₀ =
      Prod.fst ∘ (@WithLp.ofLp 2 (DiffSpace A a₀ × EuclideanSpace ℝ ι)) ∘ e := rfl
  rw [hcomp]
  exact (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
    (hofLp_qmp.comp he_qmp)

/-- **Main recurrence theorem in dual space (`thm:recurrence`, `Body/Dynamics.tex:120-125`)**:
in any harmonic game, for Lebesgue-almost every dual initial condition `y₀ : StrategyAmbient A`,
the primal FTRL trajectory `ftrlPrimalCurve u hr y₀` returns arbitrarily close to its starting
point `ftrlPrimalCurve u hr y₀ 0` infinitely often along a strictly increasing diverging
sequence of times. -/
theorem ae_recurrent_ftrlPrimalCurve_of_isHarmonic [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} (hH : IsHarmonic u)
    {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ} (hr : IsRegularizerProfile h) :
    ∀ᵐ y₀ ∂(volume : Measure (StrategyAmbient A)),
      ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun n ↦ ftrlPrimalCurve u hr y₀ (t n)) atTop
          (𝓝 (ftrlPrimalCurve u hr y₀ 0)) := by
  let a₀ : ∀ i, A i := fun i ↦ Classical.arbitrary (A i)
  have hrec := (quasiMeasurePreserving_piDiffProd a₀).ae
    (ae_recurrent_diffFlow_of_isHarmonic hH a₀ hr)
  filter_upwards [hrec] with y₀ hy₀
  obtain ⟨t, hmono, htop, htend, _⟩ := hy₀
  refine ⟨t, hmono, htop, ?_⟩
  simp_rw [ftrlPrimalCurve_eq_effMirrorProd_diffFlow u a₀ hr y₀, diffFlow_zero]
  exact ((continuous_effMirrorProd a₀ hr).tendsto (piDiffProd a₀ y₀)).comp htend

private lemma ae_map_of_ae_continuous {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [IsLocallyFiniteMeasure (volume : Measure X)]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Continuous f) {P : Y → Prop}
    (hP : ∀ᵐ x ∂(volume : Measure X), P (f x)) :
    ∀ᵐ y ∂((volume : Measure X).map f), P y := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hK_ex (m k : ℕ) : ∃ K : Set X, K ⊆ Metric.closedBall (0 : X) m \ N ∧
      IsCompact K ∧ (volume : Measure X) ((Metric.closedBall (0 : X) m \ N) \ K) <
        ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    have hmeas_mn : MeasurableSet (Metric.closedBall (0 : X) m \ N) :=
      Metric.isClosed_closedBall.measurableSet.diff hN_meas
    have hlt : (volume : Measure X) (Metric.closedBall (0 : X) m \ N) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt measure_closedBall_lt_top).ne
    have hpos : (0 : ENNReal) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact hmeas_mn.exists_isCompact_sdiff_lt hlt hpos.ne'
  choose K hK_sub hK_comp hK_lt using hK_ex
  let G : Set X := ⋃ m : ℕ, ⋃ k : ℕ, K m k
  have hG_sub : G ⊆ Nᶜ := by
    rintro x hx
    rcases Set.mem_iUnion.mp hx with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨k, hk⟩
    exact (hK_sub m k hk).2
  have hGc_zero : (volume : Measure X) Gᶜ = 0 := by
    have hcov : Gᶜ ⊆ N ∪ ⋃ m : ℕ, ⋂ k : ℕ, (Metric.closedBall (0 : X) m \ N) \ K m k := by
      intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inl hxN
      · right
        obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
        refine Set.mem_iUnion.mpr ⟨m, Set.mem_iInter.mpr fun k ↦ ⟨⟨?_, hxN⟩, fun hxk ↦ hx ?_⟩⟩
        · simpa [Metric.mem_closedBall, dist_zero_right] using hm.le
        · exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨k, hxk⟩⟩
    refine measure_mono_null hcov (measure_union_null hN_zero (measure_iUnion_null fun m ↦ ?_))
    refine le_antisymm ?_ zero_le
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact le_top
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hε.ne' hε_top)
    calc (volume : Measure X) (⋂ j : ℕ, (Metric.closedBall (0 : X) m \ N) \ K m j)
        ≤ (volume : Measure X) ((Metric.closedBall (0 : X) m \ N) \ K m k) :=
          measure_mono (Set.iInter_subset _ k)
      _ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := (hK_lt m k).le
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hk.le
      _ = ε := ENNReal.ofReal_toReal hε_top
  let M : Set Y := (f '' G)ᶜ
  have hM_meas : MeasurableSet M := by
    have himg : f '' G = ⋃ m : ℕ, ⋃ k : ℕ, f '' K m k := by
      simp only [G, Set.image_iUnion]
    exact (himg ▸ MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun k ↦
      ((hK_comp m k).image hf).isClosed.measurableSet).compl
  have hsub_M : {y : Y | ¬ P y} ⊆ M := by
    intro y hy hyG
    rcases hyG with ⟨x, hxG, rfl⟩
    have hxN : x ∉ N := hG_sub hxG
    exact hy (by_contra fun hnp ↦ hxN (hN_sub hnp))
  rw [ae_iff]
  refine measure_mono_null hsub_M ?_
  rw [Measure.map_apply hf.measurable hM_meas]
  refine measure_mono_null (show f ⁻¹' M ⊆ Gᶜ from fun x hx hxG ↦ hx ⟨x, hxG, rfl⟩) hGc_zero

/-- **Main recurrence theorem in pushforward strategy space (`thm:recurrence`,
`Body/Dynamics.tex:120-125`, `App-Continuous.tex:308,324`)**: for
`volume.map (effMirrorProd h a₀)`-almost every initial strategy `x₀` in the range of
`jointMirrorMap h`, there is a dual lift `y₀` with `jointMirrorMap h y₀ = x₀` whose FTRL
trajectory returns arbitrarily close to `x₀` infinitely often. -/
theorem ae_recurrent_ftrlPrimalCurve_pushforward_of_isHarmonic {u : ι → (∀ j, A j) → ℝ}
    (hH : IsHarmonic u) (a₀ : ∀ i, A i) {h : ∀ i, EuclideanSpace ℝ (A i) → ℝ}
    (hr : IsRegularizerProfile h) :
    ∀ᵐ x₀ ∂((volume : Measure (DiffSpace A a₀)).map (effMirrorProd h a₀)),
      x₀ ∈ Set.range (jointMirrorMap h) ∧
        ∃ y₀ : StrategyAmbient A, jointMirrorMap h y₀ = x₀ ∧
          ∃ t : ℕ → ℝ, StrictMono t ∧ Tendsto t atTop atTop ∧
            Tendsto (fun n ↦ ftrlPrimalCurve u hr y₀ (t n)) atTop (𝓝 x₀) := by
  refine ae_map_of_ae_continuous (continuous_effMirrorProd a₀ hr) ?_
  filter_upwards [ae_recurrent_diffFlow_of_isHarmonic hH a₀ hr] with z₀ ⟨t, hmono, htop, _, hp⟩
  refine ⟨⟨coeDiff a₀ z₀, rfl⟩, coeDiff a₀ z₀, rfl, t, hmono, htop, ?_⟩
  have h0 : ftrlPrimalCurve u hr (coeDiff a₀ z₀) 0 = effMirrorProd h a₀ z₀ := by
    rw [ftrlPrimalCurve_eq_effMirrorProd_diffFlow u a₀ hr, piDiffProd_coeDiff, diffFlow_zero]
  exact h0 ▸ hp

/-- Concrete non-vacuity witness instantiating `thm:recurrence` on Matching Pennies with the
entropic regularizer `negEntropyVec`: there exists a dual initial condition `y₀` whose entropic
FTRL trajectory returns arbitrarily close to its initial strategy along a strictly increasing
diverging sequence of times. -/
theorem exists_recurrent_ftrl_harmonic_witness :
    ∃ (y₀ : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)) (t : ℕ → ℝ),
      StrictMono t ∧ Tendsto t atTop atTop ∧
        Tendsto (fun n ↦ ftrlPrimalCurve GameTheory.matchingPenniesPayoff
          (isRegularizerProfile_negEntropy (A := fun _ : Fin 2 ↦ Fin 2)) y₀ (t n))
          atTop (𝓝 (ftrlPrimalCurve GameTheory.matchingPenniesPayoff
            (isRegularizerProfile_negEntropy (A := fun _ : Fin 2 ↦ Fin 2)) y₀ 0)) := by
  have hae := ae_recurrent_ftrlPrimalCurve_of_isHarmonic isHarmonic_matchingPennies
    (isRegularizerProfile_negEntropy (A := fun _ : Fin 2 ↦ Fin 2))
  exact hae.exists

end MainRecurrence

end Papers.arxiv_2412_20203
end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arne Bouillon, Toon Ingelaere, Giovanni
   Samaey, "Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman methods",
   arXiv:2405.10146, https://arxiv.org/abs/2405.10146. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeckCovariance
public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Papers.arxiv_2405_10146.MethodInstantiations

import Mathlib.Probability.Independence.InfinitePi

/-!
# Section 7.1 Scaling Experiment: Ornstein–Uhlenbeck State Estimation with DEnKF

Formalization of the Ornstein–Uhlenbeck state-estimation scaling example
(Section 7.1, `ms.tex:457–476`) of Arne Bouillon, Toon
Ingelaere, and Giovanni Samaey, *Single-ensemble multilevel Monte Carlo for discrete ensemble Kalman
methods* (`arXiv:2405.10146v2`, `ms.tex`), proved under standard
Lean axioms:

1. **Exact forward model and Milstein hierarchy**: on the canonical Wiener path space
   `ouOmega = C(ℝ≥0, ℝ)` equipped with `ouMeasure = ProbabilityTheory.canonicalWienerMeasure`,
   the SDE $\mathrm{d}u = -u\,\mathrm{d}t + \tfrac{1}{2}\,\mathrm{d}W_t$ over $[n, n + 1]$ is
   represented pathwise via the measure-preserving Brownian increment shift
   `wienerShift n` (`t ↦ ω (t + n) - ω n`) by `ouExactModelStep n` (with exact Gaussian
   innovation law `ouExactGaussianNoiseStep n ~ N(0, (σ²/2)(1 - e^{-2}))`) and approximated by
   the dyadic Milstein hierarchy `ouMilsteinModelStep n ℓ` at step size $\Delta t_\ell = 2^{-\ell}$
   and cost `ouCost ℓ = 2^ℓ`, with unit-interval increment paths `wienerUnitIncrement n` and
   update noises `ouNoise n` proved mutually independent across cycles `n`.
2. **Verification of Assumption 1 (`β = 2`, `γ = 1`)**: `isModelHierarchy_ouMilsteinStep`
   (and single-cycle template `isModelHierarchy_ouMilstein`) and `isModelHierarchyCostLower_ouCost`
   via Paley–Wiener–Zygmund $L^2$ kernel error estimates, `measurePreserving_wienerShift`, and
   Gaussian $L^p$ scaling.
3. **End-to-end DEnKF multilevel and single-level rates**:
   `ou_denkf_multilevel_convergence_and_cost`,
   `ou_denkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`,
   `ou_denkf_mlEnsembleQoI_error_asymptoticLe_cost_rpow`,
   `ou_denkf_singleLevel_convergence_and_cost`, and
   `ou_denkf_slEnsembleQoI_error_asymptoticLe_cost_rpow` realizing the Section 7.1 predictions
   $\mathrm{RMSE} \lesssim (\mathrm{Cost}^{\mathrm{ML}})^{-1/2}$ (up to Remark 3's $\delta > 0$)
   and $\mathrm{RMSE} \lesssim (\mathrm{Cost}^{\mathrm{SL}})^{-1/3}$.

## Source correspondence

Anchored to `ms.tex`, Section 7.1:
* Equation (26) (`ms.tex:459`, $\mathrm{d}u = -u\,\mathrm{d}t + \tfrac{1}{2}\,\mathrm{d}W_t$,
  $u(0) = 1$, $H = 1$, $\Gamma = 0.04 I$): `ouInitState`, `ouObsH`, `ouGamma`, `ouGamma_posDef`,
  `wienerShift`, `measurePreserving_wienerShift`, `wienerUnitIncrement`,
  `iIndepFun_wienerUnitIncrement`, `ouExactGaussianNoise`, `ouExactGaussianNoiseStep`,
  `hasLaw_ouExactGaussianNoise`, `ouExactModel`, `ouExactModelStep`, `ouExactModel_eq`,
  `ouMilsteinGridPt`, `ouMilsteinSteps`, `ouMilsteinModel`, `ouMilsteinModelStep`, `ouCost`,
  `ouNoise`, `hasLaw_ouNoise`, `iIndepFun_ouNoise`.
* Convergence and cost parameters $\beta = 2$, $\gamma = 1$: `isModelHierarchy_ouMilstein`,
  `isModelHierarchy_ouMilsteinStep`, `isModelHierarchyCostLower_ouCost`.
* DEnKF multilevel & single-level predictions: `ou_denkf_multilevel_convergence_and_cost`,
  `ou_denkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub`,
  `ou_denkf_mlEnsembleQoI_error_asymptoticLe_cost_rpow`,
  `ou_denkf_mlEnsembleQoI_error_asymptoticLe_cost_inv_sqrt_mul_log`,
  `ou_denkf_singleLevel_convergence_and_cost`,
  `ou_denkf_slEnsembleQoI_error_asymptoticLe_cost_rpow`.

## Formalization Notes

* The single-cycle `[0, 1]` templates `ouExactModel` and `ouMilsteinModel` match the
  step-independent framework signature (`ms.tex:181`), while `ouExactModelStep n`,
  `ouMilsteinModelStep n`, and `ouNoise n` shift the Brownian path by `wienerShift n` so each
  assimilation cycle `n` uses independent Wiener increments on `[n, n + 1]` (`ms.tex:460,473`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set TauCeti.Probability
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2405_10146

open ProbabilityTheory

/-! ### 1. Problem Setup, Exact Forward Operator, and Milstein Hierarchy -/

section ProblemSetup

/-- Canonical Wiener path space `C(ℝ≥0, ℝ)` for the Section 7.1 Ornstein–Uhlenbeck example. -/
abbrev ouOmega : Type := C(ℝ≥0, ℝ)

/-- Canonical Wiener probability measure on `ouOmega`. -/
abbrev ouMeasure : Measure ouOmega := ProbabilityTheory.canonicalWienerMeasure

/-- Cost `2^ℓ` of one Milstein evaluation at level `ℓ` (Section 7.1, `γ = 1`). -/
def ouCost (ℓ : ℕ) : ℝ := (2 : ℝ) ^ ℓ

/-- Definitional expansion of `ouCost`. -/
theorem ouCost_def (ℓ : ℕ) : ouCost ℓ = (2 : ℝ) ^ ℓ := by unfold ouCost; rfl

/-- Observation matrix `H = 1` on `ℝ^1`. -/
def ouObsH : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Definitional expansion of `ouObsH`. -/
theorem ouObsH_def : ouObsH = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by unfold ouObsH; rfl

/-- Observation noise covariance `Γ = 0.04 I` on `ℝ^1`. -/
def ouGamma : Matrix (Fin 1) (Fin 1) ℝ := (0.04 : ℝ) • 1

/-- Definitional expansion of `ouGamma`. -/
theorem ouGamma_def : ouGamma = (0.04 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  unfold ouGamma; rfl

/-- Initial state `u(0) = 1` in `EuclideanSpace ℝ (Fin 1)`. -/
def ouInitState (_ : ouOmega) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

/-- Definitional expansion of `ouInitState`. -/
theorem ouInitState_def :
    ouInitState = fun _ : ouOmega ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  unfold ouInitState; rfl

/-- Pointwise evaluation formula for `ouInitState`. -/
@[simp, grind =]
theorem ouInitState_apply (ω : ouOmega) :
    ouInitState ω = WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  unfold ouInitState; rfl

/-- Continuous path increment-shift operator `t ↦ ω (t + n) - ω n` mapping `[n, ∞)` to
`[0, ∞)`. -/
@[expose] def wienerShift (n : ℕ) (ω : ouOmega) : ouOmega :=
  ⟨fun t ↦ ω (t + n) - ω n, by fun_prop⟩

/-- Definitional expansion of `wienerShift`. -/
theorem wienerShift_def (n : ℕ) (ω : ouOmega) :
    wienerShift n ω = ⟨fun t ↦ ω (t + n) - ω n, by fun_prop⟩ := by
  unfold wienerShift; rfl

/-- Pointwise evaluation of `wienerShift`. -/
@[simp, grind =]
theorem wienerShift_apply (n : ℕ) (ω : ouOmega) (t : ℝ≥0) :
    wienerShift n ω t = ω (t + n) - ω n := by
  unfold wienerShift; rfl

/-- Continuity of `wienerShift n` on `ouOmega`. -/
theorem continuous_wienerShift (n : ℕ) : Continuous (wienerShift n) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    have h1 : Continuous (fun p : ouOmega × ℝ≥0 ↦ p.1 (p.2 + n)) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
    have h2 : Continuous (fun p : ouOmega × ℝ≥0 ↦ p.1 (n : ℝ≥0)) :=
      continuous_eval.comp (continuous_fst.prodMk continuous_const)
    exact h1.sub h2)

/-- Measurability of `wienerShift n` on `ouOmega`. -/
theorem measurable_wienerShift (n : ℕ) : Measurable (wienerShift n) :=
  (continuous_wienerShift n).measurable

/-- Unit-interval Brownian increment path `t ↦ ω (n + t) - ω n` on `[0, 1]` for cycle `n`. -/
def wienerUnitIncrement (n : ℕ) (ω : ouOmega) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ ω ((n : ℝ≥0) + (t : ℝ).toNNReal) - ω n, by fun_prop⟩

/-- Definitional expansion of `wienerUnitIncrement`. -/
theorem wienerUnitIncrement_def (n : ℕ) (ω : ouOmega) :
    wienerUnitIncrement n ω =
      ⟨fun t ↦ ω ((n : ℝ≥0) + (t : ℝ).toNNReal) - ω n, by fun_prop⟩ := by
  unfold wienerUnitIncrement; rfl

/-- Pointwise evaluation of `wienerUnitIncrement`. -/
@[simp, grind =]
theorem wienerUnitIncrement_apply (n : ℕ) (ω : ouOmega) (t : unitInterval) :
    wienerUnitIncrement n ω t = ω ((n : ℝ≥0) + (t : ℝ).toNNReal) - ω n := by
  unfold wienerUnitIncrement; rfl

/-- Continuity of `wienerUnitIncrement n`. -/
theorem continuous_wienerUnitIncrement (n : ℕ) : Continuous (wienerUnitIncrement n) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    have h1 : Continuous (fun p : ouOmega × unitInterval ↦
        p.1 ((n : ℝ≥0) + (p.2 : ℝ).toNNReal)) :=
      continuous_eval.comp (continuous_fst.prodMk (continuous_const.add (by fun_prop)))
    have h2 : Continuous (fun p : ouOmega × unitInterval ↦ p.1 (n : ℝ≥0)) :=
      continuous_eval.comp (continuous_fst.prodMk continuous_const)
    exact h1.sub h2)

/-- Measurability of `wienerUnitIncrement n`. -/
theorem measurable_wienerUnitIncrement (n : ℕ) : Measurable (wienerUnitIncrement n) :=
  (continuous_wienerUnitIncrement n).measurable

/-- Shifting `canonicalWienerMeasure` to `[n, ∞)` via `wienerShift n` preserves `ouMeasure`. -/
theorem measurePreserving_wienerShift (n : ℕ) :
    MeasurePreserving (wienerShift n) ouMeasure ouMeasure := by
  refine ⟨measurable_wienerShift n, ?_⟩
  have hglue : ouMeasure = (ouMeasure.prod ouMeasure).map (fun p ↦ gluePath n p.1 p.2) :=
    (map_gluePath_canonicalWienerMeasure n).symm
  have hcomp :
      (wienerShift n) ∘ (fun p : ouOmega × ouOmega ↦ gluePath n p.1 p.2) =ᵐ[
        ouMeasure.prod ouMeasure] Prod.snd := by
    have hz : ∀ᵐ ω ∂ouMeasure, ω 0 = 0 := by
      have hm : Measurable (fun ω : ouOmega ↦ ω 0) :=
        (continuous_eval.comp (continuous_id.prodMk continuous_const)).measurable
      have h0 : HasLaw (fun ω : ouOmega ↦ ω 0) (gaussianReal 0 0) ouMeasure := by
        simpa using isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval 0
      rw [ae_iff]
      calc ouMeasure {ω | ¬ω 0 = 0}
          = ouMeasure ((fun ω : ouOmega ↦ ω 0) ⁻¹' ({0}ᶜ : Set ℝ)) := rfl
        _ = (ouMeasure.map (fun ω : ouOmega ↦ ω 0)) ({0}ᶜ : Set ℝ) :=
            (Measure.map_apply hm (measurableSet_singleton 0).compl).symm
        _ = 0 := by rw [h0.map_eq, gaussianReal_zero_var]; simp
    have hz_prod : ∀ᵐ p : ouOmega × ouOmega ∂(ouMeasure.prod ouMeasure), p.2 0 = 0 :=
      Measure.quasiMeasurePreserving_snd.ae hz
    filter_upwards [hz_prod] with p hp
    ext t
    simp only [Function.comp_apply, wienerShift_apply, gluePath_apply]
    have hmin1 : min (t + (n : ℝ≥0)) (n : ℝ≥0) = (n : ℝ≥0) := min_eq_right le_add_self
    have hmin2 : min (n : ℝ≥0) (n : ℝ≥0) = (n : ℝ≥0) := min_self _
    rw [hmin1, hmin2, add_tsub_cancel_right, tsub_self, hp, sub_zero, sub_self, add_zero]
    ring
  calc ouMeasure.map (wienerShift n)
      = ((ouMeasure.prod ouMeasure).map (fun p ↦ gluePath n p.1 p.2)).map (wienerShift n) := by
          conv_lhs => rw [hglue]
    _ = (ouMeasure.prod ouMeasure).map
          ((wienerShift n) ∘ fun p : ouOmega × ouOmega ↦ gluePath n p.1 p.2) := by
          rw [Measure.map_map (measurable_wienerShift n) (measurable_uncurry_gluePath n)]
    _ = (ouMeasure.prod ouMeasure).map Prod.snd := Measure.map_congr hcomp
    _ = (ouMeasure.prod ouMeasure).snd := rfl
    _ = ouMeasure := by simp

private lemma iIndepFun_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {g : α → β} (hg : Measurable g)
    {ι : Type*} {γ : ι → Type*} [mγ : ∀ i, MeasurableSpace (γ i)]
    {f : ∀ i, β → γ i} (hf : ∀ i, Measurable (f i))
    (h : iIndepFun (fun i x ↦ f i (g x)) μ) :
    iIndepFun f (μ.map g) := by
  rw [iIndepFun_iff] at h ⊢
  intro s A hA
  choose B hB hBeq using fun i hi ↦ hA i hi
  have hAm : ∀ i ∈ s, MeasurableSet (A i) := fun i hi ↦ by
    rw [← hBeq i hi]; exact (hB i hi).preimage (hf i)
  rw [Measure.map_apply hg (Finset.measurableSet_biInter s hAm), Set.preimage_iInter₂]
  have hBm : ∀ i ∈ s, MeasurableSet[(mγ i).comap (fun x ↦ f i (g x))] (g ⁻¹' A i) :=
    fun i hi ↦ ⟨B i hi, hB i hi, by rw [← hBeq i hi]; rfl⟩
  rw [h s hBm]
  exact Finset.prod_congr rfl fun i hi ↦ (Measure.map_apply hg (hAm i hi)).symm

/-- Under `ouMeasure`, the unit-interval Brownian increment paths `wienerUnitIncrement n` are
mutually independent across assimilation steps `n`. -/
theorem iIndepFun_wienerUnitIncrement : iIndepFun wienerUnitIncrement ouMeasure := by
  let center : C(unitInterval, ℝ) → C(unitInterval, ℝ) :=
    fun γ ↦ ⟨fun t ↦ γ t - γ 0, by fun_prop⟩
  have hcenter_cont : Continuous center :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      have h1 : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦ p.1 p.2) :=
        continuous_eval
      have h2 : Continuous (fun p : C(unitInterval, ℝ) × unitInterval ↦ p.1 0) :=
        continuous_eval.comp (continuous_fst.prodMk continuous_const)
      exact h1.sub h2)
  have hcenter_meas : Measurable center := hcenter_cont.measurable
  have hcomp_eq : ∀ n (γ : ℕ → C(unitInterval, ℝ)),
      wienerUnitIncrement n (gluedWienerPath γ) = center (γ n) := fun n γ ↦ by
    ext t
    simp only [wienerUnitIncrement_apply, gluedWienerPath_apply, center, ContinuousMap.coe_mk]
    let r : ℝ≥0 := (n : ℝ≥0) + (t : ℝ).toNNReal
    have htle : (t : ℝ).toNNReal ≤ 1 := by simpa using Real.toNNReal_le_toNNReal t.2.2
    have ht : r ∈ Set.Icc (n : ℝ≥0) ((n : ℝ≥0) + 1) :=
      ⟨le_self_add, add_le_add_right htle _⟩
    change gluedWienerProcess r γ - gluedWienerProcess (n : ℝ≥0) γ = γ n t - γ n 0
    rw [gluedWienerProcess_eq_on_Icc n ht γ, gluedWienerProcess_natCast]
    have ht_real : (r : ℝ) = (n : ℝ) + t.1 := by
      simp [r, Real.coe_toNNReal t.1 t.2.1]
    have ht_eq : (⟨(r : ℝ) - (n : ℝ), by
        rw [ht_real, add_sub_cancel_left]; exact t.2⟩ : unitInterval) = t := by
      apply Subtype.ext
      dsimp only
      rw [ht_real, add_sub_cancel_left]
    rw [ht_eq, add_sub_cancel_left]
  have hindep_pi : iIndepFun (fun n (γ : ℕ → C(unitInterval, ℝ)) ↦ center (γ n))
      stdWienerInfinitePi := by
    rw [stdWienerInfinitePi_def]
    exact iIndepFun_infinitePi (X := fun _ ↦ center) (fun _ ↦ hcenter_meas)
  have hcomp_fun : (fun n (γ : ℕ → C(unitInterval, ℝ)) ↦
      wienerUnitIncrement n (gluedWienerPath γ)) = fun n γ ↦ center (γ n) := by
    funext n γ
    exact hcomp_eq n γ
  have hindep_comp : iIndepFun (fun n γ ↦ wienerUnitIncrement n (gluedWienerPath γ))
      stdWienerInfinitePi := by
    rw [hcomp_fun]
    exact hindep_pi
  dsimp only [ouMeasure]
  rw [canonicalWienerMeasure_def]
  exact iIndepFun_map measurable_gluedWienerPath measurable_wienerUnitIncrement hindep_comp

/-- Standard normal update-noise sequence on `ouOmega`, given by the `[n, n + 1]` Brownian
increment `W(n + 1) - W(n)`. -/
def ouNoise (n : ℕ) (ω : ouOmega) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ ω ((n : ℝ≥0) + 1) - ω (n : ℝ≥0))

/-- Definitional expansion of `ouNoise`. -/
theorem ouNoise_def (n : ℕ) (ω : ouOmega) :
    ouNoise n ω = WithLp.toLp 2 (fun _ : Fin 1 ↦ ω ((n : ℝ≥0) + 1) - ω (n : ℝ≥0)) := by
  unfold ouNoise; rfl

/-- Exact unit-time Ornstein–Uhlenbeck stochastic innovation $\xi = \int_0^1 e^{-(1-s)} \tfrac{1}{2}
\,\mathrm{d}W_s$ from `u(0) = 0`. -/
def ouExactGaussianNoise (ω : ouOmega) : ℝ :=
  ornsteinUhlenbeckPathwise 1 0 (1 / 2 : ℝ) 0 (fun t (ω' : ouOmega) ↦ ω' t) 1 ω

/-- Definitional expansion of `ouExactGaussianNoise`. -/
theorem ouExactGaussianNoise_def (ω : ouOmega) :
    ouExactGaussianNoise ω =
      ornsteinUhlenbeckPathwise 1 0 (1 / 2 : ℝ) 0 (fun t (ω' : ouOmega) ↦ ω' t) 1 ω := by
  unfold ouExactGaussianNoise; rfl

/-- Step-indexed exact Ornstein–Uhlenbeck stochastic innovation on `[n, n + 1]`. -/
def ouExactGaussianNoiseStep (n : ℕ) (ω : ouOmega) : ℝ :=
  ouExactGaussianNoise (wienerShift n ω)

/-- Definitional expansion of `ouExactGaussianNoiseStep`. -/
theorem ouExactGaussianNoiseStep_def (n : ℕ) (ω : ouOmega) :
    ouExactGaussianNoiseStep n ω = ouExactGaussianNoise (wienerShift n ω) := by
  unfold ouExactGaussianNoiseStep; rfl

/-- Single-cycle `[0, 1]` template for the exact forward operator $\mathcal{G}(u)$ evolving
$\mathrm{d}u = -u\,\mathrm{d}t + \tfrac{1}{2}\,\mathrm{d}W_t$ over $\Delta t = 1$. -/
def ouExactModel (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦
    ornsteinUhlenbeckPathwise 1 0 (1 / 2 : ℝ) (u 0) (fun t (ω' : ouOmega) ↦ ω' t) 1 ω

/-- Definitional expansion of `ouExactModel`. -/
theorem ouExactModel_def (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) :
    ouExactModel u ω = WithLp.toLp 2 fun _ ↦
      ornsteinUhlenbeckPathwise 1 0 (1 / 2 : ℝ) (u 0) (fun t (ω' : ouOmega) ↦ ω' t) 1 ω := by
  unfold ouExactModel; rfl

/-- Step-indexed exact forward operator $\mathcal{G}_n(u)$ evolving
$\mathrm{d}u = -u\,\mathrm{d}t + \tfrac{1}{2}\,\mathrm{d}W_t$ over `[n, n + 1]`
(`ms.tex:460,473`). -/
def ouExactModelStep (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) :
    EuclideanSpace ℝ (Fin 1) :=
  ouExactModel u (wienerShift n ω)

/-- Definitional expansion of `ouExactModelStep`. -/
theorem ouExactModelStep_def (n : ℕ) (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) :
    ouExactModelStep n u ω = ouExactModel u (wienerShift n ω) := by
  unfold ouExactModelStep; rfl

/-- Dyadic time grid point $t_k^\ell = k 2^{-\ell}$ at refinement level `ℓ`. -/
@[expose] def ouMilsteinGridPt (ℓ k : ℕ) : ℝ≥0 := (k : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ ℓ

/-- Definitional expansion of `ouMilsteinGridPt`. -/
theorem ouMilsteinGridPt_def (ℓ k : ℕ) :
    ouMilsteinGridPt ℓ k = (k : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ ℓ := by
  unfold ouMilsteinGridPt; rfl

/-- `m` steps of the Milstein discretization (reducing to Euler–Maruyama for additive noise
$\sigma = \tfrac{1}{2}$) at resolution $\Delta t_\ell = 2^{-\ell}$. -/
@[expose] def ouMilsteinSteps (ℓ : ℕ) : ℕ → ℝ → ouOmega → ℝ
  | 0, x, _ => x
  | m + 1, x, ω =>
      let h : ℝ := (2⁻¹ : ℝ) ^ ℓ
      let prev := ouMilsteinSteps ℓ m x ω
      (1 - h) * prev + (1 / 2 : ℝ) * (ω (ouMilsteinGridPt ℓ (m + 1)) - ω (ouMilsteinGridPt ℓ m))

/-- Single-cycle `[0, 1]` template for the level-`ℓ` Milstein forward model $\mathcal{G}_\ell(u)$
over $\Delta t = 1$ (`2 ^ ℓ` steps of size `2 ^ (-ℓ)`). -/
@[expose] def ouMilsteinModel (ℓ : ℕ) (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ ouMilsteinSteps ℓ (2 ^ ℓ) (u 0) ω

/-- Definitional expansion of `ouMilsteinModel`. -/
theorem ouMilsteinModel_def (ℓ : ℕ) (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) :
    ouMilsteinModel ℓ u ω = WithLp.toLp 2 fun _ ↦ ouMilsteinSteps ℓ (2 ^ ℓ) (u 0) ω := by
  unfold ouMilsteinModel; rfl

/-- Step-indexed level-`ℓ` Milstein forward model $\mathcal{G}_{n,\ell}(u)$ over `[n, n + 1]`
(`2 ^ ℓ` steps of size `2 ^ (-ℓ)`). -/
@[expose] def ouMilsteinModelStep (n ℓ : ℕ) (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) :
    EuclideanSpace ℝ (Fin 1) :=
  ouMilsteinModel ℓ u (wienerShift n ω)

/-- Definitional expansion of `ouMilsteinModelStep`. -/
theorem ouMilsteinModelStep_def (n ℓ : ℕ) (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) :
    ouMilsteinModelStep n ℓ u ω = ouMilsteinModel ℓ u (wienerShift n ω) := by
  unfold ouMilsteinModelStep; rfl

/-- Zero-initial-state noise generated by `2 ^ ℓ` Milstein steps at level `ℓ`. -/
def ouMilsteinNoise (ℓ : ℕ) (ω : ouOmega) : ℝ := ouMilsteinSteps ℓ (2 ^ ℓ) 0 ω

/-- Definitional expansion of `ouMilsteinNoise`. -/
theorem ouMilsteinNoise_def (ℓ : ℕ) (ω : ouOmega) :
    ouMilsteinNoise ℓ ω = ouMilsteinSteps ℓ (2 ^ ℓ) 0 ω := by
  unfold ouMilsteinNoise; rfl

/-- Step-indexed zero-initial-state Milstein noise on `[n, n + 1]` at level `ℓ`. -/
def ouMilsteinNoiseStep (n ℓ : ℕ) (ω : ouOmega) : ℝ :=
  ouMilsteinNoise ℓ (wienerShift n ω)

/-- Definitional expansion of `ouMilsteinNoiseStep`. -/
theorem ouMilsteinNoiseStep_def (n ℓ : ℕ) (ω : ouOmega) :
    ouMilsteinNoiseStep n ℓ ω = ouMilsteinNoise ℓ (wienerShift n ω) := by
  unfold ouMilsteinNoiseStep; rfl

/-- Positive definiteness of the observation covariance `ouGamma = 0.04 I`. -/
theorem ouGamma_posDef : ouGamma.PosDef := by
  rw [ouGamma_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- Exact decomposition $\mathcal{G}(u) = e^{-1} u + \xi$ (`ms.tex:473`). -/
theorem ouExactModel_eq (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) :
    ouExactModel u ω = WithLp.toLp 2 fun _ ↦ Real.exp (-1) * u 0 + ouExactGaussianNoise ω := by
  ext i
  fin_cases i
  simp only [ouExactModel_def, ouExactGaussianNoise_def, ornsteinUhlenbeckPathwise_apply,
    NNReal.coe_one, mul_one, sub_zero, mul_zero, zero_add]
  ring

/-- Explicit closed form for the variance $\frac{(1/2)^2}{2}(1 - e^{-2})$ of `ouExactGaussianNoise`
(`ms.tex:473`). -/
theorem coe_ouExactGaussianNoise_var :
    (ornsteinUhlenbeckVar 1 (1 / 2 : ℝ) 1 : ℝ) = ((1 / 2 : ℝ) ^ 2 / 2) * (1 - Real.exp (-2)) := by
  rw [coe_ornsteinUhlenbeckVar one_pos zero_le_one]
  ring_nf

/-- Gaussian distribution $\xi \sim \mathcal{N}(0, \tfrac{\sigma^2}{2}(1 - e^{-2}))$ of
`ouExactGaussianNoise` under `ouMeasure` (`ms.tex:473`). -/
theorem hasLaw_ouExactGaussianNoise :
    HasLaw ouExactGaussianNoise (gaussianReal 0 (ornsteinUhlenbeckVar 1 (1 / 2 : ℝ) 1))
      ouMeasure := by
  rw [show ouExactGaussianNoise = fun ω ↦
      ornsteinUhlenbeckPathwise 1 0 (1 / 2 : ℝ) 0 (fun t (ω' : ouOmega) ↦ ω' t) 1 ω from
    funext ouExactGaussianNoise_def]
  simpa only [ornsteinUhlenbeckMean_apply, NNReal.coe_one, mul_one,
    sub_zero, mul_zero, zero_add] using
    isBrownianReal_eval_canonicalWienerMeasure.hasLaw_ornsteinUhlenbeckPathwise one_pos 0
      (1 / 2 : ℝ) 0 1

/-- Gaussian distribution of the `[n, n + 1]` innovation `ouExactGaussianNoiseStep n` under
`ouMeasure`. -/
theorem hasLaw_ouExactGaussianNoiseStep (n : ℕ) :
    HasLaw (ouExactGaussianNoiseStep n) (gaussianReal 0 (ornsteinUhlenbeckVar 1 (1 / 2 : ℝ) 1))
      ouMeasure := by
  rw [show ouExactGaussianNoiseStep n = ouExactGaussianNoise ∘ wienerShift n from
    funext (ouExactGaussianNoiseStep_def n)]
  exact hasLaw_ouExactGaussianNoise.comp (measurePreserving_wienerShift n).hasLaw

/-- Under `ouMeasure`, each `ouNoise n` has standard Gaussian law on `EuclideanSpace ℝ (Fin 1)`. -/
theorem hasLaw_ouNoise (n : ℕ) :
    HasLaw (ouNoise n) (stdGaussian (EuclideanSpace ℝ (Fin 1))) ouMeasure := by
  let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  have hf_cont : Continuous f :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
  have hf_meas : Measurable f := hf_cont.measurable
  have h1 : HasLaw (fun ω : ouOmega ↦ ω 1) (gaussianReal 0 1) ouMeasure := by
    simpa only [NNReal.coe_one] using isPreBrownianReal_eval_canonicalWienerMeasure.hasLaw_eval 1
  have h1_shift :
      HasLaw (fun ω : ouOmega ↦ wienerShift n ω 1) (gaussianReal 0 1) ouMeasure :=
    h1.comp (measurePreserving_wienerShift n).hasLaw
  have hmap : (gaussianReal 0 1).map f = stdGaussian (EuclideanSpace ℝ (Fin 1)) := by
    apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin 1))
    ext t
    rw [charFun_stdGaussian, charFun_apply, integral_map hf_meas.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop))]
    have hinn : ∀ x : ℝ, (inner ℝ (f x) t : ℂ) * Complex.I = ((t 0 : ℂ) * x) * Complex.I :=
      fun x ↦ by
        congr 1
        have hre : inner ℝ (f x) t = t 0 * x := by
          simp only [f, PiLp.inner_apply, Fin.sum_univ_one]
          rfl
        exact_mod_cast hre
    have hnorm : ‖t‖ ^ 2 = (t 0) ^ 2 := by
      have hsq : ‖t‖ ^ 2 = ∑ i : Fin 1, (t i) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℝ) t
      rw [hsq, Fin.sum_univ_one]
    simp_rw [hinn, ← charFun_apply_real, charFun_gaussianReal, ← Complex.ofReal_pow, hnorm]
    simp [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
      zero_sub, neg_div]
  rw [show ouNoise n = f ∘ (fun ω : ouOmega ↦ wienerShift n ω 1) from funext fun ω ↦ by
    simp [ouNoise_def, f, wienerShift_apply, add_comm]]
  exact ⟨hf_meas.aemeasurable.comp_aemeasurable h1_shift.aemeasurable, by
    rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable h1_shift.aemeasurable,
      h1_shift.map_eq, hmap]⟩

/-- Mutual independence of the `[n, n + 1]` update noises `ouNoise n` across cycles `n`. -/
theorem iIndepFun_ouNoise : iIndepFun ouNoise ouMeasure := by
  let proj : C(unitInterval, ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun γ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ γ 1)
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun _ ↦ continuous_eval.comp (continuous_id.prodMk continuous_const))
  have heq : ouNoise = fun n ω ↦ proj (wienerUnitIncrement n ω) := by
    ext n ω i; fin_cases i
    simp [ouNoise_def, proj, wienerUnitIncrement_apply]
  rw [heq]
  exact iIndepFun_wienerUnitIncrement.comp (fun _ ↦ proj) (fun _ ↦ hproj_cont.measurable)

/-- Filtering quantity of interest $\Theta^\dagger[\bar u_N] = \mathbb{E}[\bar u_N]$ for the
Section 7.1 Ornstein–Uhlenbeck example (`ms.tex:475`). -/
abbrev ouThetaDag :
    (ouOmega → EuclideanSpace ℝ (Fin 1)) → (ouOmega → EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) :=
  fun u _ ↦ meanVec ouMeasure u

/-- Empirical filtering quantity of interest $\widehat\Theta^\dagger(\bm u_N) = E(\bm u_N)$
(`ms.tex:475`). -/
abbrev ouThetaHatDag {Ω' : Type} {J : ℕ} :
    (Fin J → Ω' → EuclideanSpace ℝ (Fin 1)) → (Fin J → Ω' → EuclideanSpace ℝ (Fin 1)) →
      Ω' → EuclideanSpace ℝ (Fin 1) :=
  fun u _ ↦ sampleMeanVec u

end ProblemSetup

/-! ### 2. Elementary Exponential, Milstein Recursion, and Wiener Kernel Estimates -/

section Helpers

private lemma norm_toLp_fin1 (x : ℝ) :
    ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ = |x| := by
  have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ ^ 2 = |x| ^ 2 := by
    have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 1 ↦ ℝ) (WithLp.toLp 2 (fun _ : Fin 1 ↦ x))
    simpa [Fin.sum_univ_one, Real.norm_eq_abs] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)), abs_nonneg x]

private lemma toLp_fin1_sub (x y : ℝ) :
    WithLp.toLp 2 (fun _ : Fin 1 ↦ x) - WithLp.toLp 2 (fun _ : Fin 1 ↦ y) =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ x - y) := rfl

private lemma one_sub_mul_le_pow {y : ℝ} (hy1 : y ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * y ≤ (1 - y) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
      have h1 : 0 ≤ 1 - y := sub_nonneg.mpr hy1
      calc 1 - ((k + 1 : ℕ) : ℝ) * y = (1 - (k : ℝ) * y) * (1 - y) - (k : ℝ) * y ^ 2 := by
            push_cast; ring
        _ ≤ (1 - (k : ℝ) * y) * (1 - y) :=
            sub_le_self _ (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg y))
        _ ≤ (1 - y) ^ k * (1 - y) := mul_le_mul_of_nonneg_right ih h1
        _ = (1 - y) ^ (k + 1) := (pow_succ (1 - y) k).symm

private lemma det_milstein_error_bound (ℓ m : ℕ) (hm : m ≤ 2 ^ ℓ) :
    |(1 - (2⁻¹ : ℝ) ^ ℓ) ^ m - Real.exp (-((m : ℝ) * (2⁻¹ : ℝ) ^ ℓ))| ≤ (2⁻¹ : ℝ) ^ ℓ := by
  let h : ℝ := (2⁻¹ : ℝ) ^ ℓ
  have hh_pos : 0 < h := pow_pos (by norm_num) ℓ
  have hh_le : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1h_nn : 0 ≤ 1 - h := sub_nonneg.mpr hh_le
  have h_up : (1 - h) ^ m ≤ Real.exp (-((m : ℝ) * h)) := by
    have h1 : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
    calc (1 - h) ^ m ≤ (Real.exp (-h)) ^ m := pow_le_pow_left₀ h1h_nn h1 m
      _ = Real.exp (-((m : ℝ) * h)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h_lo_step : (1 - h ^ 2) * Real.exp (-h) ≤ 1 - h := by
    have hadd : 1 + h ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
    have hexp_mul : (1 + h) * Real.exp (-h) ≤ 1 := by
      calc (1 + h) * Real.exp (-h)
          ≤ Real.exp h * Real.exp (-h) :=
            mul_le_mul_of_nonneg_right hadd (Real.exp_pos (-h)).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 - h ^ 2) * Real.exp (-h) = (1 - h) * ((1 + h) * Real.exp (-h)) := by ring
      _ ≤ (1 - h) * 1 := mul_le_mul_of_nonneg_left hexp_mul h1h_nn
      _ = 1 - h := mul_one _
  have h_pow_step : (1 - h ^ 2) ^ m * Real.exp (-((m : ℝ) * h)) ≤ (1 - h) ^ m := by
    have h1h2_nn : 0 ≤ 1 - h ^ 2 := by nlinarith
    have hmul_nn : 0 ≤ (1 - h ^ 2) * Real.exp (-h) := mul_nonneg h1h2_nn (Real.exp_pos (-h)).le
    have hpow := pow_le_pow_left₀ hmul_nn h_lo_step m
    rwa [mul_pow, ← Real.exp_nat_mul, show (m : ℝ) * -h = -((m : ℝ) * h) by ring] at hpow
  have h_bern : 1 - (m : ℝ) * h ^ 2 ≤ (1 - h ^ 2) ^ m :=
    one_sub_mul_le_pow (by nlinarith) m
  have h_prod : (1 - (m : ℝ) * h ^ 2) * Real.exp (-((m : ℝ) * h)) ≤ (1 - h) ^ m :=
    (mul_le_mul_of_nonneg_right h_bern (Real.exp_pos _).le).trans h_pow_step
  have hmh_le : (m : ℝ) * h ≤ 1 := by
    have hm' : (m : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hm
    have h2 : (2 : ℝ) ^ ℓ * h = 1 := by
      dsimp only [h]; rw [← mul_pow]; norm_num
    calc (m : ℝ) * h ≤ (2 : ℝ) ^ ℓ * h := mul_le_mul_of_nonneg_right hm' hh_pos.le
      _ = 1 := h2
  have hexp_le : Real.exp (-((m : ℝ) * h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m, hh_pos])
  have hmh_nn : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh_pos.le
  have hexp_tail : ((m : ℝ) * h) * h * Real.exp (-((m : ℝ) * h)) ≤ h := by
    calc ((m : ℝ) * h) * h * Real.exp (-((m : ℝ) * h))
        ≤ (1 * h) * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hmh_le hh_pos.le) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ = h := by ring
  have h_lo : Real.exp (-((m : ℝ) * h)) - h ≤ (1 - h) ^ m := by linarith
  change |(1 - h) ^ m - Real.exp (-((m : ℝ) * h))| ≤ h
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma abs_exp_sub_exp_le_of_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp a), abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hexp_le : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  have hdiff : 1 + (a - b) ≤ Real.exp (a - b) := by linarith [Real.add_one_le_exp (a - b)]
  have hprod : Real.exp b * (1 + (a - b)) ≤ Real.exp a := by
    have h1 := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos b).le
    rwa [← Real.exp_add, show b + (a - b) = a by ring] at h1
  have h1 : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by linarith
  have h2 : Real.exp b * (b - a) ≤ b - a :=
    mul_le_of_le_one_left (sub_nonneg.mpr hab) (Real.exp_le_one_iff.mpr hb)
  rw [abs_of_nonpos (sub_nonpos.mpr hexp_le), neg_sub,
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  exact h1.trans h2

private lemma ouMilsteinSteps_eq (ℓ m : ℕ) (x : ℝ) (ω : ouOmega) :
    ouMilsteinSteps ℓ m x ω =
      (1 - (2⁻¹ : ℝ) ^ ℓ) ^ m * x +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range m,
          (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (m - 1 - k) *
            (ω (ouMilsteinGridPt ℓ (k + 1)) - ω (ouMilsteinGridPt ℓ k)) := by
  let h : ℝ := (2⁻¹ : ℝ) ^ ℓ
  induction m with
  | zero => simp [ouMilsteinSteps]
  | succ m ih =>
      rw [ouMilsteinSteps]
      rw [ih, Finset.sum_range_succ]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul]
      have hshift :
          (1 - h) * ∑ k ∈ Finset.range m, (1 - h) ^ (m - 1 - k) *
              (ω (ouMilsteinGridPt ℓ (k + 1)) - ω (ouMilsteinGridPt ℓ k)) =
            ∑ k ∈ Finset.range m, (1 - h) ^ (m - k) *
              (ω (ouMilsteinGridPt ℓ (k + 1)) - ω (ouMilsteinGridPt ℓ k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < m := Finset.mem_range.mp hk
        rw [← mul_assoc, ← pow_succ', show m - 1 - k + 1 = m - k by omega]
      change (1 - h) * ((1 - h) ^ m * x + (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, _) +
          (1 / 2 : ℝ) * (ω (ouMilsteinGridPt ℓ (m + 1)) - ω (ouMilsteinGridPt ℓ m)) =
        (1 - h) ^ (m + 1) * x + (1 / 2 : ℝ) * (∑ k ∈ Finset.range m, _ + _)
      calc (1 - h) * ((1 - h) ^ m * x + (1 / 2 : ℝ) * ∑ k ∈ Finset.range m, _) +
            (1 / 2 : ℝ) * (ω (ouMilsteinGridPt ℓ (m + 1)) - ω (ouMilsteinGridPt ℓ m))
          = ((1 - h) * (1 - h) ^ m) * x +
              (1 / 2 : ℝ) * ((1 - h) * ∑ k ∈ Finset.range m, _ +
                (ω (ouMilsteinGridPt ℓ (m + 1)) - ω (ouMilsteinGridPt ℓ m))) := by ring
        _ = (1 - h) ^ (m + 1) * x + (1 / 2 : ℝ) * (∑ k ∈ Finset.range m, _ + _) := by
            rw [← pow_succ', hshift]

private lemma ouMilsteinNoise_eq_sum (ℓ : ℕ) (ω : ouOmega) :
    ouMilsteinNoise ℓ ω =
      (1 / 2 : ℝ) * ∑ k : Fin (2 ^ ℓ),
        (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - k.1) *
          (ω (ouMilsteinGridPt ℓ (k.1 + 1)) - ω (ouMilsteinGridPt ℓ k.1)) := by
  rw [ouMilsteinNoise_def, ouMilsteinSteps_eq, mul_zero, zero_add,
    ← Fin.sum_univ_eq_sum_range]

private lemma ouMilsteinModel_eq (ℓ : ℕ) (u : EuclideanSpace ℝ (Fin 1)) (ω : ouOmega) :
    ouMilsteinModel ℓ u ω =
      WithLp.toLp 2 fun _ ↦ (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ) * u 0 + ouMilsteinNoise ℓ ω := by
  ext i
  fin_cases i
  simp only [ouMilsteinModel_def, ouMilsteinNoise_def, ouMilsteinSteps_eq, mul_zero, zero_add]

private lemma continuous_ouMilsteinNoise (ℓ : ℕ) : Continuous (ouMilsteinNoise ℓ) := by
  have h : ouMilsteinNoise ℓ = fun ω : ouOmega ↦
      (1 / 2 : ℝ) * ∑ k : Fin (2 ^ ℓ),
        (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - k.1) *
          (ω (ouMilsteinGridPt ℓ (k.1 + 1)) - ω (ouMilsteinGridPt ℓ k.1)) :=
    funext (ouMilsteinNoise_eq_sum ℓ)
  rw [h]
  fun_prop

private lemma timeMeasure_ae_mem_Ioc :
    ∀ᵐ s ∂(timeMeasure (1 : ℝ≥0)), s ∈ Set.Ioc (0 : ℝ≥0) 1 := by
  have h : ∀ᵐ s ∂(timeMeasure (1 : ℝ≥0)).restrict (Set.Ioc (0 : ℝ≥0) 1),
      s ∈ Set.Ioc (0 : ℝ≥0) 1 :=
    ae_restrict_mem (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := 1))
  rwa [timeMeasure_restrict, min_self] at h

private lemma memLp_ouExactKernel :
    MemLp ((Set.Ioc (0 : ℝ≥0) 1).indicator fun s : ℝ≥0 ↦ Real.exp (-((1 : ℝ) - s))) 2
      (timeMeasure (1 : ℝ≥0)) := by
  have hmeas : AEStronglyMeasurable
      ((Set.Ioc (0 : ℝ≥0) 1).indicator fun s : ℝ≥0 ↦ Real.exp (-((1 : ℝ) - s)))
      (timeMeasure (1 : ℝ≥0)) := by
    have hc : Continuous fun s : ℝ≥0 ↦ Real.exp (-((1 : ℝ) - (s : ℝ))) := by fun_prop
    exact (hc.measurable.indicator measurableSet_Ioc).aestronglyMeasurable
  refine MemLp.of_bound hmeas 1 (Eventually.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) 1
  · rw [Set.indicator_of_mem hs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [show (s : ℝ) ≤ 1 from hs.2])
  · rw [Set.indicator_of_notMem hs, norm_zero]
    exact zero_le_one

private noncomputable def ouExactKernel : Lp ℝ 2 (timeMeasure (1 : ℝ≥0)) :=
  memLp_ouExactKernel.toLp
    ((Set.Ioc (0 : ℝ≥0) 1).indicator fun s : ℝ≥0 ↦ Real.exp (-((1 : ℝ) - s)))

private lemma ouExactKernel_ae_eq :
    ⇑ouExactKernel =ᵐ[timeMeasure (1 : ℝ≥0)] fun s : ℝ≥0 ↦ Real.exp (-((1 : ℝ) - s)) := by
  filter_upwards [memLp_ouExactKernel.coeFn_toLp, timeMeasure_ae_mem_Ioc] with s hs_coe hs_mem
  dsimp only [ouExactKernel]
  rw [hs_coe, Set.indicator_of_mem hs_mem]

private noncomputable def ouMilsteinKernel (ℓ : ℕ) : Lp ℝ 2 (timeMeasure (1 : ℝ≥0)) :=
  ∑ k : Fin (2 ^ ℓ),
    indicatorConstLp 2 (s := Set.Ioc (ouMilsteinGridPt ℓ k.1) (ouMilsteinGridPt ℓ (k.1 + 1)))
      measurableSet_Ioc (measure_ne_top _ _) ((1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - k.1))

private lemma coeFn_sum_Lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {ι : Type*} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero E 2 μ] with x hx
      simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hih
      rw [hadd, Pi.add_apply, hih]

private lemma ouMilsteinGridPt_le_one (ℓ : ℕ) {k : ℕ} (hk : k ≤ 2 ^ ℓ) :
    ouMilsteinGridPt ℓ k ≤ 1 := by
  rw [ouMilsteinGridPt_def]
  have hk' : (k : ℝ≥0) ≤ ((2 ^ ℓ : ℕ) : ℝ≥0) := Nat.cast_le.mpr hk
  calc (k : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ ℓ ≤ ((2 ^ ℓ : ℕ) : ℝ≥0) * (2⁻¹ : ℝ≥0) ^ ℓ :=
        mul_le_mul_of_nonneg_right hk' (by positivity)
    _ = ((2 : ℝ≥0) * 2⁻¹) ^ ℓ := by push_cast; rw [← mul_pow]
    _ = 1 := by simp

private lemma ouMilsteinGridPt_mono (ℓ : ℕ) {a b : ℕ} (hab : a ≤ b) :
    ouMilsteinGridPt ℓ a ≤ ouMilsteinGridPt ℓ b := by
  rw [ouMilsteinGridPt_def, ouMilsteinGridPt_def]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)

private lemma exists_ouMilstein_cell (ℓ : ℕ) {s : ℝ≥0} (hs : s ∈ Set.Ioc (0 : ℝ≥0) 1) :
    ∃ k : Fin (2 ^ ℓ), s ∈ Set.Ioc (ouMilsteinGridPt ℓ k.1) (ouMilsteinGridPt ℓ (k.1 + 1)) := by
  have hs0 : (0 : ℝ) < s := hs.1
  have hs1 : (s : ℝ) ≤ 1 := hs.2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := pow_pos zero_lt_two ℓ
  set c : ℕ := Nat.ceil ((s : ℝ) * (2 : ℝ) ^ ℓ)
  have hc_pos : 0 < c := Nat.ceil_pos.mpr (mul_pos hs0 h2pos)
  have hc_le : c ≤ 2 ^ ℓ := by
    refine Nat.ceil_le.mpr ?_
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using (mul_le_of_le_one_left h2pos.le hs1)
  refine ⟨⟨c - 1, by omega⟩, ?_, ?_⟩
  · have hlt : c - 1 < c := Nat.sub_lt hc_pos zero_lt_one
    have hmul : ((c - 1 : ℕ) : ℝ) < (s : ℝ) * (2 : ℝ) ^ ℓ := Nat.lt_ceil.mp hlt
    rw [ouMilsteinGridPt_def, ← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    have hinv : (2⁻¹ : ℝ) ^ ℓ = ((2 : ℝ) ^ ℓ)⁻¹ := by rw [inv_pow]
    rw [hinv, mul_inv_lt_iff₀ h2pos]
    exact hmul
  · have hmul : (s : ℝ) * (2 : ℝ) ^ ℓ ≤ (c : ℝ) := Nat.le_ceil _
    rw [ouMilsteinGridPt_def, ← NNReal.coe_le_coe, Nat.sub_add_cancel hc_pos, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
    have hinv : (2⁻¹ : ℝ) ^ ℓ = ((2 : ℝ) ^ ℓ)⁻¹ := by rw [inv_pow]
    rw [hinv, le_mul_inv_iff₀ h2pos]
    exact hmul

private lemma ouMilsteinKernel_ae_cell (ℓ : ℕ) :
    ∀ᵐ s ∂(timeMeasure (1 : ℝ≥0)), ∀ k : Fin (2 ^ ℓ),
      s ∈ Set.Ioc (ouMilsteinGridPt ℓ k.1) (ouMilsteinGridPt ℓ (k.1 + 1)) →
        ⇑(ouMilsteinKernel ℓ) s = (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - k.1) := by
  let g : Fin (2 ^ ℓ) → Lp ℝ 2 (timeMeasure (1 : ℝ≥0)) := fun j ↦
    indicatorConstLp 2 (s := Set.Ioc (ouMilsteinGridPt ℓ j.1) (ouMilsteinGridPt ℓ (j.1 + 1)))
      measurableSet_Ioc (measure_ne_top _ _) ((1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - j.1))
  have hind : ∀ᵐ s ∂(timeMeasure (1 : ℝ≥0)), ∀ j : Fin (2 ^ ℓ),
      ⇑(g j) s =
        (Set.Ioc (ouMilsteinGridPt ℓ j.1) (ouMilsteinGridPt ℓ (j.1 + 1))).indicator
          (fun _ ↦ (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - j.1)) s :=
    Filter.eventually_all.mpr fun _ ↦ indicatorConstLp_coeFn
  filter_upwards [coeFn_sum_Lp Finset.univ g, hind] with s hsum h_ind k hs_mem
  change ⇑(∑ j : Fin (2 ^ ℓ), g j) s = _
  rw [hsum]
  calc ∑ j : Fin (2 ^ ℓ), ⇑(g j) s
      = ∑ j : Fin (2 ^ ℓ),
          (Set.Ioc (ouMilsteinGridPt ℓ j.1) (ouMilsteinGridPt ℓ (j.1 + 1))).indicator
            (fun _ ↦ (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - j.1)) s :=
          Finset.sum_congr rfl fun j _ ↦ h_ind j
    _ = (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - k.1) := by
          rw [Finset.sum_eq_single k]
          · exact Set.indicator_of_mem hs_mem _
          · intro j _ hjk
            apply Set.indicator_of_notMem
            intro hsj
            rcases Nat.lt_trichotomy j.1 k.1 with hlt | heq | hgt
            · have hle : ouMilsteinGridPt ℓ (j.1 + 1) ≤ ouMilsteinGridPt ℓ k.1 :=
                ouMilsteinGridPt_mono ℓ hlt
              exact absurd (hs_mem.1.trans_le (hsj.2.trans hle)) (lt_irrefl _)
            · exact hjk (Fin.ext heq)
            · have hle : ouMilsteinGridPt ℓ (k.1 + 1) ≤ ouMilsteinGridPt ℓ j.1 :=
                ouMilsteinGridPt_mono ℓ hgt
              exact absurd (hsj.1.trans_le (hs_mem.2.trans hle)) (lt_irrefl _)
          · intro hk_nmem; exact absurd (Finset.mem_univ k) hk_nmem

private lemma norm_ouMilsteinKernel_le (ℓ : ℕ) : ‖ouMilsteinKernel ℓ‖ ≤ 1 := by
  let h : ℝ := (2⁻¹ : ℝ) ^ ℓ
  have hh_pos : 0 < h := pow_pos (by norm_num) ℓ
  have hh_le : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1h_nn : 0 ≤ 1 - h := sub_nonneg.mpr hh_le
  have h1h_le : 1 - h ≤ 1 := by linarith
  have hae : ∀ᵐ s ∂(timeMeasure (1 : ℝ≥0)), ‖⇑(ouMilsteinKernel ℓ) s‖ ≤ (1 : ℝ) := by
    filter_upwards [timeMeasure_ae_mem_Ioc, ouMilsteinKernel_ae_cell ℓ] with s hs_mem hs_cell
    obtain ⟨k, hk⟩ := exists_ouMilstein_cell ℓ hs_mem
    rw [hs_cell k hk, Real.norm_of_nonneg (pow_nonneg h1h_nn _)]
    exact pow_le_one₀ h1h_nn h1h_le
  have hbound :=
    eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable (ouMilsteinKernel ℓ)) hae
  rw [Lp.norm_def]
  have hle : (eLpNorm (⇑(ouMilsteinKernel ℓ)) 2 (timeMeasure (1 : ℝ≥0))).toReal ≤ 1 := by
    calc (eLpNorm (⇑(ouMilsteinKernel ℓ)) 2 (timeMeasure (1 : ℝ≥0))).toReal
        ≤ (timeMeasure (1 : ℝ≥0) Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal 1).toReal :=
          ENNReal.toReal_mono
            (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
              ENNReal.ofReal_ne_top)
            hbound
      _ = 1 := by simp [timeMeasure_univ]
  exact hle

private lemma norm_ouMilsteinKernel_sub_ouExactKernel_le (ℓ : ℕ) :
    ‖ouMilsteinKernel ℓ - ouExactKernel‖ ≤ 2 * (2⁻¹ : ℝ) ^ ℓ := by
  let h : ℝ := (2⁻¹ : ℝ) ^ ℓ
  have hh_pos : 0 < h := pow_pos (by norm_num) ℓ
  have hae : ∀ᵐ s ∂(timeMeasure (1 : ℝ≥0)),
      ‖⇑(ouMilsteinKernel ℓ - ouExactKernel) s‖ ≤ 2 * h := by
    filter_upwards [timeMeasure_ae_mem_Ioc, ouMilsteinKernel_ae_cell ℓ,
      ouExactKernel_ae_eq, Lp.coeFn_sub (ouMilsteinKernel ℓ) ouExactKernel] with
      s hs_mem hs_cell hs_ex hsub
    obtain ⟨k, hk⟩ := exists_ouMilstein_cell ℓ hs_mem
    rw [hsub, Pi.sub_apply, hs_cell k hk, hs_ex, Real.norm_eq_abs]
    let m : ℕ := 2 ^ ℓ - 1 - k.1
    have hm_le : m ≤ 2 ^ ℓ := by omega
    have hdet := det_milstein_error_bound ℓ m hm_le
    have hm_val : (m : ℝ) * h = 1 - ((k.1 + 1 : ℕ) : ℝ) * h := by
      have hk_le : k.1 + 1 ≤ 2 ^ ℓ := k.isLt
      have h2h : ((2 ^ ℓ : ℕ) : ℝ) * h = 1 := by
        dsimp only [h]; push_cast; rw [← mul_pow]; norm_num
      have hm_cast : (m : ℝ) = ((2 ^ ℓ : ℕ) : ℝ) - ((k.1 + 1 : ℕ) : ℝ) := by
        have hm_nat : m = 2 ^ ℓ - (k.1 + 1) := by omega
        rw [hm_nat, Nat.cast_sub hk_le]
      rw [hm_cast, sub_mul, h2h]
    have hexp_lip : |Real.exp (-((m : ℝ) * h)) - Real.exp (-((1 : ℝ) - s))| ≤ h := by
      have ha : -((m : ℝ) * h) ≤ 0 := neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg m) hh_pos.le)
      have hb : -((1 : ℝ) - s) ≤ 0 := by linarith [show (s : ℝ) ≤ 1 from hs_mem.2]
      refine (abs_exp_sub_exp_le_of_nonpos ha hb).trans ?_
      have hdiff : -((m : ℝ) * h) - -((1 : ℝ) - s) = (1 - (s : ℝ)) - (m : ℝ) * h := by ring
      have hdiff2 : (1 - (s : ℝ)) - (m : ℝ) * h = ((k.1 + 1 : ℕ) : ℝ) * h - s := by
        rw [hm_val]; ring
      have hk_lo : (k.1 : ℝ) * h < s := by
        have hlo : (ouMilsteinGridPt ℓ k.1 : ℝ) < s := NNReal.coe_lt_coe.mpr hk.1
        simpa only [ouMilsteinGridPt_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
          NNReal.coe_inv, NNReal.coe_ofNat] using hlo
      have hk_hi : (s : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * h := by
        have hhi : (s : ℝ) ≤ ouMilsteinGridPt ℓ (k.1 + 1) := NNReal.coe_le_coe.mpr hk.2
        simpa only [ouMilsteinGridPt_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
          NNReal.coe_inv, NNReal.coe_ofNat] using hhi
      rw [hdiff, hdiff2, abs_of_nonneg (sub_nonneg.mpr hk_hi)]
      push_cast
      linarith
    calc |(1 - h) ^ m - Real.exp (-((1 : ℝ) - s))|
        ≤ |(1 - h) ^ m - Real.exp (-((m : ℝ) * h))| +
            |Real.exp (-((m : ℝ) * h)) - Real.exp (-((1 : ℝ) - s))| := abs_sub_le _ _ _
      _ ≤ h + h := add_le_add hdet hexp_lip
      _ = 2 * h := by ring
  have hbound :=
    eLpNorm_le_of_ae_bound (p := 2)
      (Lp.aestronglyMeasurable (ouMilsteinKernel ℓ - ouExactKernel)) hae
  rw [Lp.norm_def]
  calc (eLpNorm (⇑(ouMilsteinKernel ℓ - ouExactKernel)) 2 (timeMeasure (1 : ℝ≥0))).toReal
      ≤ (timeMeasure (1 : ℝ≥0) Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ *
          ENNReal.ofReal (2 * h)).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
            ENNReal.ofReal_ne_top)
          hbound
    _ = 2 * h := by
        simp [timeMeasure_univ, hh_pos.le]

private lemma ouExactGaussianNoise_ae_eq_wienerIntegral :
    ouExactGaussianNoise =ᵐ[ouMeasure] fun ω ↦
      (1 / 2 : ℝ) *
        (isBrownianReal_eval_canonicalWienerMeasure.toIsPreBrownianReal.wienerIntegralL2
          1 ouExactKernel ω) := by
  have h :=
    isBrownianReal_eval_canonicalWienerMeasure.ornsteinUhlenbeckPathwise_ae_eq_wienerIntegralL2
      1 0 (1 / 2 : ℝ) 0 1
      (by simpa only [neg_one_mul, NNReal.coe_one] using ouExactKernel_ae_eq)
  filter_upwards [h] with ω hω
  simpa only [ouExactGaussianNoise_def, ornsteinUhlenbeckMean_apply, sub_self, mul_zero,
    zero_add] using hω

private lemma ouMilsteinNoise_ae_eq_wienerIntegral (ℓ : ℕ) :
    ouMilsteinNoise ℓ =ᵐ[ouMeasure] fun ω ↦
      (1 / 2 : ℝ) *
        (isBrownianReal_eval_canonicalWienerMeasure.toIsPreBrownianReal.wienerIntegralL2
          1 (ouMilsteinKernel ℓ) ω) := by
  let hB := isBrownianReal_eval_canonicalWienerMeasure.toIsPreBrownianReal
  let term : Fin (2 ^ ℓ) → Lp ℝ 2 ouMeasure := fun k ↦
    ((1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - k.1)) •
      (hB.toL2 (ouMilsteinGridPt ℓ (k.1 + 1)) - hB.toL2 (ouMilsteinGridPt ℓ k.1))
  have hI_eq : hB.wienerIntegralL2 1 (ouMilsteinKernel ℓ) = ∑ k : Fin (2 ^ ℓ), term k := by
    rw [ouMilsteinKernel, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : ouMilsteinGridPt ℓ k.1 ≤ ouMilsteinGridPt ℓ (k.1 + 1) :=
      ouMilsteinGridPt_mono ℓ (Nat.le_succ _)
    have hk_one : ouMilsteinGridPt ℓ (k.1 + 1) ≤ 1 := ouMilsteinGridPt_le_one ℓ k.isLt
    have hk0_one : ouMilsteinGridPt ℓ k.1 ≤ 1 := hk_le.trans hk_one
    rw [hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le 1 hk_le _, min_eq_left hk_one,
      min_eq_left hk0_one]
  have htoL2 : ∀ᵐ ω ∂ouMeasure, ∀ k : Fin (2 ^ ℓ),
      ⇑(hB.toL2 (ouMilsteinGridPt ℓ (k.1 + 1))) ω = ω (ouMilsteinGridPt ℓ (k.1 + 1)) ∧
      ⇑(hB.toL2 (ouMilsteinGridPt ℓ k.1)) ω = ω (ouMilsteinGridPt ℓ k.1) :=
    Filter.eventually_all.mpr fun k ↦
      (hB.coeFn_toL2 (ouMilsteinGridPt ℓ (k.1 + 1))).and (hB.coeFn_toL2 (ouMilsteinGridPt ℓ k.1))
  have hsmul : ∀ᵐ ω ∂ouMeasure, ∀ k : Fin (2 ^ ℓ),
      ⇑(term k) ω =
        (1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - k.1) *
          (⇑(hB.toL2 (ouMilsteinGridPt ℓ (k.1 + 1))) ω -
            ⇑(hB.toL2 (ouMilsteinGridPt ℓ k.1)) ω) := by
    refine Filter.eventually_all.mpr fun k ↦ ?_
    filter_upwards [Lp.coeFn_smul ((1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - k.1))
        (hB.toL2 (ouMilsteinGridPt ℓ (k.1 + 1)) - hB.toL2 (ouMilsteinGridPt ℓ k.1)),
      Lp.coeFn_sub (hB.toL2 (ouMilsteinGridPt ℓ (k.1 + 1)))
        (hB.toL2 (ouMilsteinGridPt ℓ k.1))] with ω hs hsub
    change ⇑(((1 - (2⁻¹ : ℝ) ^ ℓ) ^ (2 ^ ℓ - 1 - k.1)) •
        (hB.toL2 (ouMilsteinGridPt ℓ (k.1 + 1)) - hB.toL2 (ouMilsteinGridPt ℓ k.1))) ω = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply]
  filter_upwards [coeFn_sum_Lp Finset.univ term, htoL2, hsmul] with ω hsum h2 hsm
  rw [ouMilsteinNoise_eq_sum, hI_eq, hsum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hsm k, (h2 k).1, (h2 k).2]

private lemma memLpGeTwo_and_rvLpNorm_of_ae_eq_half_wienerIntegral {Z : ouOmega → ℝ}
    (hZ_meas : AEMeasurable Z ouMeasure) (f : Lp ℝ 2 (timeMeasure (1 : ℝ≥0)))
    (hZ_ae : Z =ᵐ[ouMeasure] fun ω ↦
      (1 / 2 : ℝ) *
        (isBrownianReal_eval_canonicalWienerMeasure.toIsPreBrownianReal.wienerIntegralL2
          1 f ω)) :
    MemLpGeTwo ouMeasure Z ∧
      ∀ {p : ℝ}, 2 ≤ p →
        rvLpNorm ouMeasure p Z = ((1 / 2 : ℝ) * ‖f‖) * rvLpNorm (gaussianReal 0 1) p id := by
  let hB := isBrownianReal_eval_canonicalWienerMeasure.toIsPreBrownianReal
  let W := hB.wienerIntegralL2 1 f
  have hW : HasLaw (⇑W) (gaussianReal 0 (‖f‖₊ ^ 2)) ouMeasure := hB.hasLaw_wienerIntegralL2 1 f
  let σ : ℝ := (1 / 2 : ℝ) * ‖f‖
  have hσ_nn : 0 ≤ σ := mul_nonneg (by norm_num) (norm_nonneg f)
  have hmul : Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * x) := continuous_const_mul _
  have hσ_mul : Continuous (fun x : ℝ ↦ σ * x) := continuous_const_mul _
  have hvar : NNReal.mk ((1 / 2 : ℝ) ^ 2) (sq_nonneg _) * ‖f‖₊ ^ 2 =
      NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1 := by
    ext; simp [σ]; ring
  have hZ_law : HasLaw Z ((gaussianReal 0 1).map (fun x : ℝ ↦ σ * x)) ouMeasure := by
    refine ⟨hZ_meas, ?_⟩
    rw [Measure.map_congr hZ_ae,
      show (fun ω ↦ (1 / 2 : ℝ) * W ω) = (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ∘ (⇑W) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hmul.measurable.aemeasurable hW.aemeasurable,
      hW.map_eq, gaussianReal_map_const_mul, gaussianReal_map_const_mul, hvar]
    simp only [mul_zero]
  have hZ_gauss :
      HasLaw Z (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * 1)) ouMeasure := by
    refine ⟨hZ_law.aemeasurable, ?_⟩
    rw [hZ_law.map_eq, gaussianReal_map_const_mul, mul_zero]
  refine ⟨fun p _ ↦
      hZ_gauss.memLp (memLp_id_gaussianReal' (ENNReal.ofReal p) ENNReal.ofReal_ne_top),
    fun {p} hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hint : ∫ ω, ‖Z ω‖ ^ p ∂ouMeasure = σ ^ p * ∫ x, ‖x‖ ^ p ∂(gaussianReal 0 1) := by
    have hmapZ : ∫ x : ℝ, ‖x‖ ^ p ∂(ouMeasure.map Z) = ∫ ω, ‖Z ω‖ ^ p ∂ouMeasure :=
      integral_map hZ_law.aemeasurable (by fun_prop)
    rw [← hmapZ, hZ_law.map_eq, integral_map hσ_mul.measurable.aemeasurable (by fun_prop)]
    calc ∫ x, ‖σ * x‖ ^ p ∂(gaussianReal 0 1)
        = ∫ x, σ ^ p * ‖x‖ ^ p ∂(gaussianReal 0 1) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [norm_mul, Real.norm_of_nonneg hσ_nn, Real.mul_rpow hσ_nn (norm_nonneg x)]
      _ = σ ^ p * ∫ x, ‖x‖ ^ p ∂(gaussianReal 0 1) := integral_const_mul _ _
  rw [rvLpNorm_def, rvLpNorm_def, hint,
    Real.mul_rpow (Real.rpow_nonneg hσ_nn p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul hσ_nn, mul_one_div_cancel hp0.ne', Real.rpow_one]
  dsimp only [σ, id_eq]

private lemma asymptoticEquiv_rpow {f g : ℝ → ℝ} (hfg : AsymptoticEquiv f g)
    (hg_pos : ∀ ε, 0 < ε → 0 < g ε) (r : ℝ) :
    AsymptoticEquiv (fun ε ↦ f ε ^ r) (fun ε ↦ g ε ^ r) := by
  obtain ⟨h1, h2⟩ := asymptoticEquiv_iff.mp hfg
  obtain ⟨ε₁, hε₁, c₁, hc₁, H₁⟩ := asymptoticLe_iff.mp h1
  obtain ⟨ε₂, hε₂, c₂, hc₂, H₂⟩ := asymptoticLe_iff.mp h2
  let ε₀ : ℝ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  have hf_pos : ∀ ε, 0 < ε → ε ≤ ε₀ → 0 < f ε := fun ε hε_pos hε ↦ by
    have hle := H₂ ε hε_pos (hε.trans (min_le_right _ _))
    have hg0 : 0 < g ε := hg_pos ε hε_pos
    nlinarith [hc₂]
  rw [asymptoticEquiv_iff]
  rcases le_or_gt 0 r with hr | hr
  · refine ⟨asymptoticLe_iff.mpr ⟨ε₀, hε₀, c₁ ^ r, Real.rpow_pos_of_pos hc₁ r,
        fun ε hε_pos hε ↦ ?_⟩,
      asymptoticLe_iff.mpr ⟨ε₀, hε₀, c₂ ^ r, Real.rpow_pos_of_pos hc₂ r, fun ε hε_pos hε ↦ ?_⟩⟩
    · have hf0 := hf_pos ε hε_pos hε
      calc f ε ^ r ≤ (c₁ * g ε) ^ r :=
            Real.rpow_le_rpow hf0.le (H₁ ε hε_pos (hε.trans (min_le_left _ _))) hr
        _ = c₁ ^ r * g ε ^ r := Real.mul_rpow hc₁.le (hg_pos ε hε_pos).le
    · have hg0 := hg_pos ε hε_pos
      calc g ε ^ r ≤ (c₂ * f ε) ^ r :=
            Real.rpow_le_rpow hg0.le (H₂ ε hε_pos (hε.trans (min_le_right _ _))) hr
        _ = c₂ ^ r * f ε ^ r := Real.mul_rpow hc₂.le (hf_pos ε hε_pos hε).le
  · refine ⟨asymptoticLe_iff.mpr ⟨ε₀, hε₀, c₂ ^ (-r), Real.rpow_pos_of_pos hc₂ (-r),
        fun ε hε_pos hε ↦ ?_⟩,
      asymptoticLe_iff.mpr ⟨ε₀, hε₀, c₁ ^ (-r), Real.rpow_pos_of_pos hc₁ (-r),
        fun ε hε_pos hε ↦ ?_⟩⟩
    · have hf0 := hf_pos ε hε_pos hε
      have hg0 := hg_pos ε hε_pos
      have hle : (c₂ * f ε) ^ r ≤ g ε ^ r :=
        Real.rpow_le_rpow_of_nonpos hg0 (H₂ ε hε_pos (hε.trans (min_le_right _ _))) hr.le
      rw [Real.mul_rpow hc₂.le hf0.le] at hle
      calc f ε ^ r = c₂ ^ (-r) * (c₂ ^ r * f ε ^ r) := by
            rw [← mul_assoc, ← Real.rpow_add hc₂, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ c₂ ^ (-r) * g ε ^ r := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hc₂.le _)
    · have hf0 := hf_pos ε hε_pos hε
      have hg0 := hg_pos ε hε_pos
      have hle : (c₁ * g ε) ^ r ≤ f ε ^ r :=
        Real.rpow_le_rpow_of_nonpos hf0 (H₁ ε hε_pos (hε.trans (min_le_left _ _))) hr.le
      rw [Real.mul_rpow hc₁.le hg0.le] at hle
      calc g ε ^ r = c₁ ^ (-r) * (c₁ ^ r * g ε ^ r) := by
            rw [← mul_assoc, ← Real.rpow_add hc₁, neg_add_cancel, Real.rpow_zero, one_mul]
        _ ≤ c₁ ^ (-r) * f ε ^ r := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hc₁.le _)

private lemma asymptoticLe_rpow_of_asymptoticEquiv_rpow {f cost : ℝ → ℝ} {a r : ℝ}
    (hf : AsymptoticLe f (fun ε ↦ ε ^ (a * r)))
    (hcost : AsymptoticEquiv cost (fun ε ↦ ε ^ a)) :
    AsymptoticLe f (fun ε ↦ cost ε ^ r) := by
  have hpow := (asymptoticEquiv_iff.mp
    (asymptoticEquiv_rpow hcost (fun ε hε ↦ Real.rpow_pos_of_pos hε a) r)).2
  have hconv : AsymptoticLe (fun ε ↦ ε ^ (a * r)) (fun ε ↦ (ε ^ a) ^ r) :=
    asymptoticLe_of_forall_le fun ε hε ↦ by rw [← Real.rpow_mul hε.le]
  exact asymptoticLe_trans hf (asymptoticLe_trans hconv hpow)

end Helpers

/-! ### 3. Verification of Assumption 1 (`β = 2`, `γ = 1`) and End-to-End DEnKF Theorems -/

section ScalingVerification

/-- Upper bound `rvLpNorm ouMeasure p ouMilsteinNoise ℓ ≤ (1/2) * rvLpNorm (gaussianReal 0 1) p id`
uniform across refinement levels `ℓ`. -/
private lemma memLpGeTwo_and_rvLpNorm_ouMilsteinNoise (ℓ : ℕ) :
    MemLpGeTwo ouMeasure (ouMilsteinNoise ℓ) ∧
      ∀ {p : ℝ}, 2 ≤ p →
        rvLpNorm ouMeasure p (ouMilsteinNoise ℓ) ≤
          (1 / 2 : ℝ) * rvLpNorm (gaussianReal 0 1) p id := by
  obtain ⟨hmem, hnorm⟩ := memLpGeTwo_and_rvLpNorm_of_ae_eq_half_wienerIntegral
    (continuous_ouMilsteinNoise ℓ).measurable.aemeasurable (ouMilsteinKernel ℓ)
    (ouMilsteinNoise_ae_eq_wienerIntegral ℓ)
  refine ⟨hmem, fun {p} hp ↦ ?_⟩
  rw [hnorm hp]
  have hbd : (1 / 2 : ℝ) * ‖ouMilsteinKernel ℓ‖ ≤ 1 / 2 := by
    linarith [norm_ouMilsteinKernel_le ℓ]
  exact mul_le_mul_of_nonneg_right hbd (rvLpNorm_nonneg _ _ _)

/-- Exact Gaussian $L^p$ error bound for the Ornstein–Uhlenbeck Milstein innovation difference:
`rvLpNorm ouMeasure p (ouMilsteinNoise ℓ - ouExactGaussianNoise) ≤`
`rvLpNorm (gaussianReal 0 1) p id * 2^(-ℓ)`. -/
private lemma memLpGeTwo_and_rvLpNorm_ouMilsteinNoise_sub (ℓ : ℕ) :
    MemLpGeTwo ouMeasure (fun ω ↦ ouMilsteinNoise ℓ ω - ouExactGaussianNoise ω) ∧
      ∀ {p : ℝ}, 2 ≤ p →
        rvLpNorm ouMeasure p (fun ω ↦ ouMilsteinNoise ℓ ω - ouExactGaussianNoise ω) ≤
          rvLpNorm (gaussianReal 0 1) p id * (2⁻¹ : ℝ) ^ ℓ := by
  let hB := isBrownianReal_eval_canonicalWienerMeasure.toIsPreBrownianReal
  have hae : (fun ω ↦ ouMilsteinNoise ℓ ω - ouExactGaussianNoise ω) =ᵐ[ouMeasure] fun ω ↦
      (1 / 2 : ℝ) * (hB.wienerIntegralL2 1 (ouMilsteinKernel ℓ - ouExactKernel) ω) := by
    have hmap : hB.wienerIntegralL2 1 (ouMilsteinKernel ℓ - ouExactKernel) =
        hB.wienerIntegralL2 1 (ouMilsteinKernel ℓ) - hB.wienerIntegralL2 1 ouExactKernel :=
      map_sub _ _ _
    filter_upwards [ouMilsteinNoise_ae_eq_wienerIntegral ℓ,
      ouExactGaussianNoise_ae_eq_wienerIntegral,
      Lp.coeFn_sub (hB.wienerIntegralL2 1 (ouMilsteinKernel ℓ))
        (hB.wienerIntegralL2 1 ouExactKernel)] with ω hm he hsub
    rw [hm, he, hmap, hsub, Pi.sub_apply]
    ring
  have hmeas : AEMeasurable (fun ω ↦ ouMilsteinNoise ℓ ω - ouExactGaussianNoise ω) ouMeasure :=
    (continuous_ouMilsteinNoise ℓ).measurable.aemeasurable.sub
      hasLaw_ouExactGaussianNoise.aemeasurable
  obtain ⟨hmem, hnorm⟩ := memLpGeTwo_and_rvLpNorm_of_ae_eq_half_wienerIntegral hmeas
    (ouMilsteinKernel ℓ - ouExactKernel) hae
  refine ⟨hmem, fun {p} hp ↦ ?_⟩
  rw [hnorm hp]
  have hbd : (1 / 2 : ℝ) * ‖ouMilsteinKernel ℓ - ouExactKernel‖ ≤ (2⁻¹ : ℝ) ^ ℓ := by
    linarith [norm_ouMilsteinKernel_sub_ouExactKernel_le ℓ]
  calc (1 / 2 : ℝ) * ‖ouMilsteinKernel ℓ - ouExactKernel‖ * rvLpNorm (gaussianReal 0 1) p id
      ≤ (2⁻¹ : ℝ) ^ ℓ * rvLpNorm (gaussianReal 0 1) p id :=
        mul_le_mul_of_nonneg_right hbd (rvLpNorm_nonneg _ _ _)
    _ = rvLpNorm (gaussianReal 0 1) p id * (2⁻¹ : ℝ) ^ ℓ := mul_comm _ _

/-- Shared verification of Assumption 1 (`β = 2`, `γ = 1`) for the exact OU and dyadic Milstein
operators composed with any `ouMeasure`-preserving path transformation `φ`. -/
private lemma isModelHierarchy_ouMilsteinWith {φ : ouOmega → ouOmega}
    (hφ : MeasurePreserving φ ouMeasure ouMeasure) :
    IsModelHierarchy ouMeasure (fun u ω ↦ ouExactModel u (φ ω))
      (fun ℓ u ω ↦ ouMilsteinModel ℓ u (φ ω)) ouCost 2 1 := by
  rw [isModelHierarchy_iff]
  refine ⟨zero_lt_two, fun ℓ ↦ by rw [ouCost_def]; positivity, fun p hp u₀ hu₀ ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let C_g : ℝ := (1 / 2 : ℝ) * rvLpNorm (gaussianReal 0 1) p id
  let C_u : ℝ := 1 + rvLpNorm ouMeasure p u₀
  let C_2 : ℝ := C_u + C_g + 1
  let C_3 : ℝ := C_u + rvLpNorm (gaussianReal 0 1) p id + 1
  have hC_g_nn : 0 ≤ C_g := mul_nonneg (by norm_num) (rvLpNorm_nonneg _ _ _)
  have hC_u_pos : 0 < C_u := add_pos_of_pos_of_nonneg zero_lt_one (rvLpNorm_nonneg _ _ _)
  have hC_2_pos : 0 < C_2 := by dsimp only [C_2]; positivity
  have hC_3_pos : 0 < C_3 := by
    dsimp only [C_3]
    linarith [hC_u_pos, rvLpNorm_nonneg (gaussianReal 0 1) p (id : ℝ → ℝ)]
  have hex_noise_mem : MemLpGeTwo ouMeasure ouExactGaussianNoise := by
    obtain ⟨hmem, -⟩ := memLpGeTwo_and_rvLpNorm_of_ae_eq_half_wienerIntegral
      hasLaw_ouExactGaussianNoise.aemeasurable ouExactKernel
      ouExactGaussianNoise_ae_eq_wienerIntegral
    exact hmem
  refine ⟨1, zero_lt_one, 1, zero_lt_one, C_2, hC_2_pos, C_3, hC_3_pos, 1, zero_lt_one, p, hp,
    fun Ω' _ P' _ π hπ u₁ u₂ hu₁ hu₂ hb₁ hb₂ ℓ ↦ ?_⟩
  let π' : Ω' → ouOmega := φ ∘ π
  have hπ' : MeasurePreserving π' P' ouMeasure := hφ.comp hπ
  let h : ℝ := (2⁻¹ : ℝ) ^ ℓ
  let α : ℝ := (1 - h) ^ (2 ^ ℓ)
  have hh_pos : 0 < h := pow_pos (by norm_num) ℓ
  have hh_le : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hα_nn : 0 ≤ α := pow_nonneg (sub_nonneg.mpr hh_le) _
  have hα_le : α ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hh_le) (by linarith)
  obtain ⟨hmil_mem, hmil_bd⟩ := memLpGeTwo_and_rvLpNorm_ouMilsteinNoise ℓ
  obtain ⟨hdiff_mem, hdiff_bd⟩ := memLpGeTwo_and_rvLpNorm_ouMilsteinNoise_sub ℓ
  have htoLp_mil : MemLpGeTwo P'
      (fun ω' ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ouMilsteinNoise ℓ (π' ω'))) := by
    have hcont : Continuous
        (fun ω : ouOmega ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ouMilsteinNoise ℓ ω)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
        (continuous_pi fun _ ↦ continuous_ouMilsteinNoise ℓ)
    have hae : AEStronglyMeasurable
        (fun ω' ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ouMilsteinNoise ℓ (π' ω'))) P' :=
      hcont.measurable.aestronglyMeasurable.comp_measurePreserving hπ'
    refine (hmil_mem.comp_measurePreserving hπ').of_norm_le hae fun ω' ↦ ?_
    simp only [norm_toLp_fin1, Function.comp_apply, Real.norm_eq_abs, le_rfl]
  have htoLp_ex : MemLpGeTwo P'
      (fun ω' ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ouExactGaussianNoise (π' ω'))) := by
    have h1 : MemLpGeTwo P' (ouExactGaussianNoise ∘ π') := hex_noise_mem.comp_measurePreserving hπ'
    have hcont : Continuous (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
    have hae : AEStronglyMeasurable
        (fun ω' ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ouExactGaussianNoise (π' ω'))) P' :=
      hcont.comp_aestronglyMeasurable h1.aestronglyMeasurable
    refine h1.of_norm_le hae fun ω' ↦ ?_
    simp only [norm_toLp_fin1, Function.comp_apply, Real.norm_eq_abs, le_rfl]
  have hmil_repr : ∀ u : Ω' → EuclideanSpace ℝ (Fin 1),
      evalModel (fun u₀ ω ↦ ouMilsteinModel ℓ u₀ (φ ω)) π u =
        fun ω' ↦ α • u ω' + WithLp.toLp 2 (fun _ : Fin 1 ↦ ouMilsteinNoise ℓ (π' ω')) :=
    fun u ↦ funext fun ω' ↦ by
      ext i; fin_cases i
      simp [evalModel_apply, ouMilsteinModel_eq, α, h, π']
  have hex_repr : ∀ u : Ω' → EuclideanSpace ℝ (Fin 1),
      evalModel (fun u₀ ω ↦ ouExactModel u₀ (φ ω)) π u =
        fun ω' ↦ Real.exp (-1) • u ω' +
          WithLp.toLp 2 (fun _ : Fin 1 ↦ ouExactGaussianNoise (π' ω')) :=
    fun u ↦ funext fun ω' ↦ by
      ext i; fin_cases i
      simp [evalModel_apply, ouExactModel_eq, π']
  have hu₁_norm : rvLpNorm P' p u₁ ≤ C_u := by
    have htri := rvLpNorm_add_le hp1 ((hu₁.sub (hu₀.comp_measurePreserving hπ)).memLp p hp)
      ((hu₀.comp_measurePreserving hπ).memLp p hp)
    have hsum : (fun ω ↦ u₁ ω - (u₀ ∘ π) ω + (u₀ ∘ π) ω) = u₁ :=
      funext fun ω' ↦ sub_add_cancel _ _
    have hb₁' : rvLpNorm P' p (fun ω ↦ u₁ ω - (u₀ ∘ π) ω) ≤ 1 := hb₁
    rw [hsum, rvLpNorm_comp_measurePreserving hu₀.aestronglyMeasurable hπ] at htri
    dsimp only [C_u]
    linarith [hb₁']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmil_repr u₁]; exact (hu₁.smul α).add htoLp_mil
  · rw [hex_repr u₁]; exact (hu₁.smul (Real.exp (-1))).add htoLp_ex
  · rw [hmil_repr u₁, hmil_repr u₂,
      show (fun ω' ↦ α • u₁ ω' + WithLp.toLp 2 (fun _ : Fin 1 ↦ ouMilsteinNoise ℓ (π' ω'))) -
          (fun ω' ↦ α • u₂ ω' + WithLp.toLp 2 (fun _ : Fin 1 ↦ ouMilsteinNoise ℓ (π' ω'))) =
          fun ω' ↦ α • (u₁ - u₂) ω' from funext fun ω' ↦ by
        simp only [Pi.sub_apply, smul_sub]; abel,
      rvLpNorm_smul hp0, Real.norm_of_nonneg hα_nn, one_mul]
    exact mul_le_of_le_one_left (rvLpNorm_nonneg _ _ _) hα_le
  · rw [hmil_repr u₁]
    have htri := rvLpNorm_add_le hp1 ((hu₁.smul α).memLp p hp) (htoLp_mil.memLp p hp)
    have hns : rvLpNorm P' p (fun ω' ↦ α • u₁ ω') ≤ C_u := by
      rw [rvLpNorm_smul hp0, Real.norm_of_nonneg hα_nn]
      exact (mul_le_of_le_one_left (rvLpNorm_nonneg _ _ _) hα_le).trans hu₁_norm
    have hn_noise : rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2
        (fun _ : Fin 1 ↦ ouMilsteinNoise ℓ (π' ω'))) ≤ C_g := by
      have heq_norm : rvLpNorm P' p
          (fun ω' ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ouMilsteinNoise ℓ (π' ω'))) =
          rvLpNorm ouMeasure p (ouMilsteinNoise ℓ) := by
        rw [← rvLpNorm_comp_measurePreserving
          (continuous_ouMilsteinNoise ℓ).measurable.aestronglyMeasurable hπ',
          rvLpNorm_def, rvLpNorm_def]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
        simp_rw [norm_toLp_fin1, Function.comp_apply, Real.norm_eq_abs]
      rw [heq_norm]; exact hmil_bd hp
    linarith
  · rw [hmil_repr u₁, hex_repr u₁]
    have hsplit : ((fun ω' ↦ α • u₁ ω' + WithLp.toLp 2
          (fun _ : Fin 1 ↦ ouMilsteinNoise ℓ (π' ω'))) -
          (fun ω' ↦ Real.exp (-1) • u₁ ω' + WithLp.toLp 2
          (fun _ : Fin 1 ↦ ouExactGaussianNoise (π' ω')))) =
        fun ω' ↦ (α - Real.exp (-1)) • u₁ ω' +
          WithLp.toLp 2 (fun _ : Fin 1 ↦ (ouMilsteinNoise ℓ - ouExactGaussianNoise) (π' ω')) := by
      ext ω' i; fin_cases i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    rw [hsplit]
    have htoLp_diff : MemLpGeTwo P' (fun ω' ↦ WithLp.toLp 2
        (fun _ : Fin 1 ↦ (ouMilsteinNoise ℓ - ouExactGaussianNoise) (π' ω'))) := by
      have hae : AEStronglyMeasurable (fun ω' ↦ WithLp.toLp 2
          (fun _ : Fin 1 ↦ (ouMilsteinNoise ℓ - ouExactGaussianNoise) (π' ω'))) P' := by
        have hcont : Continuous (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
          (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦ continuous_id)
        exact hcont.comp_aestronglyMeasurable
          (hdiff_mem.comp_measurePreserving hπ').aestronglyMeasurable
      refine (hdiff_mem.comp_measurePreserving hπ').of_norm_le hae fun ω' ↦ ?_
      simp only [norm_toLp_fin1, Function.comp_apply, Pi.sub_apply, Real.norm_eq_abs, le_rfl]
    have htri := rvLpNorm_add_le hp1 ((hu₁.smul (α - Real.exp (-1))).memLp p hp)
      (htoLp_diff.memLp p hp)
    have hdet : |α - Real.exp (-1)| ≤ h := by
      simpa only [α, h, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, show (2 : ℝ) * 2⁻¹ = 1 by norm_num,
        one_pow] using det_milstein_error_bound ℓ (2 ^ ℓ) le_rfl
    have h1 : rvLpNorm P' p (fun ω' ↦ (α - Real.exp (-1)) • u₁ ω') ≤ C_u * h := by
      rw [rvLpNorm_smul hp0, Real.norm_eq_abs]
      calc |α - Real.exp (-1)| * rvLpNorm P' p u₁
          ≤ h * C_u := mul_le_mul hdet hu₁_norm (rvLpNorm_nonneg _ _ _) hh_pos.le
        _ = C_u * h := mul_comm _ _
    have h2 : rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2
        (fun _ : Fin 1 ↦ (ouMilsteinNoise ℓ - ouExactGaussianNoise) (π' ω'))) ≤
        rvLpNorm (gaussianReal 0 1) p id * h := by
      have heq_norm : rvLpNorm P' p (fun ω' ↦ WithLp.toLp 2
          (fun _ : Fin 1 ↦ (ouMilsteinNoise ℓ - ouExactGaussianNoise) (π' ω'))) =
          rvLpNorm ouMeasure p (fun ω ↦ ouMilsteinNoise ℓ ω - ouExactGaussianNoise ω) := by
        rw [← rvLpNorm_comp_measurePreserving hdiff_mem.aestronglyMeasurable hπ',
          rvLpNorm_def, rvLpNorm_def]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
        simp_rw [norm_toLp_fin1, Function.comp_apply, Pi.sub_apply, Real.norm_eq_abs]
      rw [heq_norm]; exact hdiff_bd hp
    have hexp_h : (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ) / 2) = h := by
      have hdiv : -(2 : ℝ) * (ℓ : ℝ) / 2 = -(ℓ : ℝ) := by ring
      rw [hdiv, Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow]
    rw [hexp_h]
    calc rvLpNorm P' p _ ≤ C_u * h + rvLpNorm (gaussianReal 0 1) p id * h :=
          htri.trans (add_le_add h1 h2)
      _ ≤ C_3 * h := by dsimp only [C_3]; nlinarith [hh_pos]
  · rw [ouCost_def, one_mul, one_mul, Real.rpow_natCast]

/-- **Assumption 1 for Section 7.1 Ornstein–Uhlenbeck Milstein (single-cycle `[0, 1]` template)**:
the dyadic Milstein hierarchy `ouMilsteinModel` approximates `ouExactModel` on `ouMeasure` with
strong convergence exponent `β = 2` and cost exponent `γ = 1` (`ms.tex:473–475`). -/
theorem isModelHierarchy_ouMilstein :
    IsModelHierarchy ouMeasure ouExactModel ouMilsteinModel ouCost 2 1 :=
  isModelHierarchy_ouMilsteinWith (MeasurePreserving.id ouMeasure)

/-- **Assumption 1 for Section 7.1 Ornstein–Uhlenbeck Milstein on `[n, n + 1]`**:
at every assimilation step `n`, `ouMilsteinModelStep n` approximates `ouExactModelStep n` on
`ouMeasure` with uniform constants, strong convergence exponent `β = 2`, and cost exponent
`γ = 1` (`ms.tex:460,473–475`). -/
theorem isModelHierarchy_ouMilsteinStep (n : ℕ) :
    IsModelHierarchy ouMeasure (ouExactModelStep n) (ouMilsteinModelStep n) ouCost 2 1 := by
  have h := isModelHierarchy_ouMilsteinWith (measurePreserving_wienerShift n)
  rwa [show (fun u ω ↦ ouExactModel u (wienerShift n ω)) = ouExactModelStep n from
      funext₂ fun u ω ↦ (ouExactModelStep_def n u ω).symm,
    show (fun ℓ u ω ↦ ouMilsteinModel ℓ u (wienerShift n ω)) = ouMilsteinModelStep n from
      funext₃ fun ℓ u ω ↦ (ouMilsteinModelStep_def n ℓ u ω).symm] at h

/-- Cost lower scaling `1 * 2 ^ (1 * ℓ) ≤ ouCost ℓ` for Section 7.1 (`γ = 1`). -/
theorem isModelHierarchyCostLower_ouCost : IsModelHierarchyCostLower ouCost 1 :=
  ⟨1, zero_lt_one, fun ℓ ↦ by rw [ouCost_def, one_mul, one_mul, Real.rpow_natCast]⟩

private lemma isEstimatorRegular_ouThetaDag (N : ℕ) :
    IsEstimatorRegular ouMeasure (IsStepHierarchyMember N ouExactModelStep ouMilsteinModelStep)
      ouThetaDag (fun {_} _ {_} ↦ ouThetaHatDag) :=
  isEstimatorRegular_meanVec_state

private lemma memLpGeTwo_ouInitState : MemLpGeTwo ouMeasure ouInitState := by
  rw [ouInitState_def]
  exact MemLpGeTwo.const _

/-- **Section 7.1 Multilevel DEnKF Scaling (Theorem 1, `ms.tex:268`)**:
for the Ornstein–Uhlenbeck state-estimation hierarchy (`β = 2`, `γ = 1`) with independent
`[n, n + 1]` Wiener increments (`ouExactModelStep`, `ouMilsteinModelStep`, `ouNoise`) and
particle-mean QoI `ouThetaDag`, DEnKF achieves $L^p$ error `≲ ε * (log₂ ε⁻¹)^N` at total cost
`≂ ε ^ (-2)`. -/
theorem ou_denkf_multilevel_convergence_and_cost (y : ℕ → EuclideanSpace ℝ (Fin 1))
    {N : ℕ} (hN : 0 < N) {cJ : ℝ} (hcJ : 0 < cJ) :
    let Ψ := denkfUpdate (dξ := 1) ouObsH ouGamma y
    mlConvergenceErrorPropStep ouMeasure ouExactModelStep ouMilsteinModelStep (denkfTheta ouMeasure)
      (fun {_} _ {_} ↦ denkfThetaHat) ouThetaDag (fun {_} _ {_} ↦ ouThetaHatDag) Ψ
      ouInitState ouNoise N 2 1 cJ ∧
    AsymptoticEquiv (fun ε ↦ mlAlgorithmCost ouCost N (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε))
      (fun ε ↦ ε ^ (-2 : ℝ)) := by
  have h := denkf_multilevel_convergence_and_cost_step
    (fun n _ ↦ isModelHierarchy_ouMilsteinStep n) isModelHierarchyCostLower_ouCost
    ouObsH ouGamma_posDef y (Θdag := ouThetaDag) (thetaHatDag := fun {_} _ {_} ↦ ouThetaHatDag)
    (isEstimatorRegular_ouThetaDag N) memLpGeTwo_ouInitState (fun n _ ↦ hasLaw_ouNoise n) hN hcJ
  exact ⟨h.1, h.2.1 (by norm_num)⟩

/-- **Section 7.1 Remark 3 DEnKF Error Rate**: `RMSE ≲ ε ^ (1 - δ)` for every `δ > 0`. -/
theorem ou_denkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub
    (y : ℕ → EuclideanSpace ℝ (Fin 1)) (N : ℕ) {cJ : ℝ} (hcJ : 0 < cJ)
    {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let Ψ := denkfUpdate (dξ := 1) ouObsH ouGamma y
    mlConvergenceRpowPropStep ouMeasure ouExactModelStep ouMilsteinModelStep (denkfTheta ouMeasure)
      (fun {_} _ {_} ↦ denkfThetaHat) ouThetaDag (fun {_} _ {_} ↦ ouThetaHatDag) Ψ
      ouInitState ouNoise N 2 1 cJ p δ :=
  denkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub_step
    (fun n _ ↦ isModelHierarchy_ouMilsteinStep n) ouObsH ouGamma_posDef y
    (Θdag := ouThetaDag) (thetaHatDag := fun {_} _ {_} ↦ ouThetaHatDag)
    (isEstimatorRegular_ouThetaDag N) memLpGeTwo_ouInitState (fun n _ ↦ hasLaw_ouNoise n) hcJ hp hδ

/-- **Section 7.1 Multilevel Cost-to-Error Exponent (`ms.tex:475`)**: for every `δ > 0`,
`RMSE ≲ (Cost^ML) ^ (-(1 - δ) / 2)`, asymptotically approaching `(Cost^ML) ^ (-1 / 2)`. -/
theorem ou_denkf_mlEnsembleQoI_error_asymptoticLe_cost_rpow (y : ℕ → EuclideanSpace ℝ (Fin 1))
    {N : ℕ} (hN : 0 < N) {cJ : ℝ} (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) {δ : ℝ} (hδ : 0 < δ) :
    let Ψ := denkfUpdate (dξ := 1) ouObsH ouGamma y
    AsymptoticLe
      (fun ε ↦ rvLpNorm (mlEnsembleMeasure ouMeasure (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε)) p
        (fun ωs ↦ mlEnsembleQoIStep ouMilsteinModelStep (fun {_} _ {_} ↦ denkfThetaHat)
          (fun {_} _ {_} ↦ ouThetaHatDag) Ψ ouInitState
          ouNoise (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε) N ωs -
          meanFieldQoIStep ouExactModelStep (denkfTheta ouMeasure) ouThetaDag Ψ
            ouInitState ouNoise N))
      (fun ε ↦ (mlAlgorithmCost ouCost N (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε)) ^
        (-(1 - δ) / 2)) := by
  have herr := ou_denkf_mlEnsembleQoI_error_asymptoticLe_rpow_one_sub y N hcJ hp hδ
  have hcost := (ou_denkf_multilevel_convergence_and_cost y hN hcJ).2
  have herr' : AsymptoticLe
      (fun ε ↦ rvLpNorm (mlEnsembleMeasure ouMeasure (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε)) p
        (fun ωs ↦ mlEnsembleQoIStep ouMilsteinModelStep (fun {_} _ {_} ↦ denkfThetaHat)
          (fun {_} _ {_} ↦ ouThetaHatDag) (denkfUpdate (dξ := 1) ouObsH ouGamma y) ouInitState
          ouNoise (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε) N ωs -
          meanFieldQoIStep ouExactModelStep (denkfTheta ouMeasure) ouThetaDag
            (denkfUpdate (dξ := 1) ouObsH ouGamma y) ouInitState ouNoise N))
      (fun ε ↦ ε ^ ((-2 : ℝ) * (-(1 - δ) / 2))) := by
    simpa only [show (-2 : ℝ) * (-(1 - δ) / 2) = 1 - δ by ring] using herr
  exact asymptoticLe_rpow_of_asymptoticEquiv_rpow herr' hcost

/-- **Section 7.1 Multilevel Cost-to-Error Rate with Logarithmic Factor (`ms.tex:475`)**:
`RMSE ≲ (Cost^ML) ^ (-1 / 2) * (log₂ ε⁻¹) ^ N`. -/
theorem ou_denkf_mlEnsembleQoI_error_asymptoticLe_cost_inv_sqrt_mul_log
    (y : ℕ → EuclideanSpace ℝ (Fin 1)) {N : ℕ} (hN : 0 < N) {cJ : ℝ} (hcJ : 0 < cJ)
    {p : ℝ} (hp : 2 ≤ p) :
    let Ψ := denkfUpdate (dξ := 1) ouObsH ouGamma y
    AsymptoticLe
      (fun ε ↦ rvLpNorm (mlEnsembleMeasure ouMeasure (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε)) p
        (fun ωs ↦ mlEnsembleQoIStep ouMilsteinModelStep (fun {_} _ {_} ↦ denkfThetaHat)
          (fun {_} _ {_} ↦ ouThetaHatDag) Ψ ouInitState
          ouNoise (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε) N ωs -
          meanFieldQoIStep ouExactModelStep (denkfTheta ouMeasure) ouThetaDag Ψ
            ouInitState ouNoise N))
      (fun ε ↦ (mlAlgorithmCost ouCost N (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε)) ^
          (-1 / 2 : ℝ) * (Real.logb 2 ε⁻¹) ^ N) := by
  have hmain := ou_denkf_multilevel_convergence_and_cost y hN hcJ
  have herr := hmain.1 p hp
  have hcost := hmain.2
  have heps : AsymptoticLe (fun ε ↦ ε)
      (fun ε ↦ (mlAlgorithmCost ouCost N (mlNumLevels 2 ε) (mlSampleCount cJ 2 1 ε)) ^
        (-1 / 2 : ℝ)) :=
    asymptoticLe_rpow_of_asymptoticEquiv_rpow
      (by simpa only [show (-2 : ℝ) * (-1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] using
        asymptoticLe_refl (fun ε : ℝ ↦ ε))
      hcost
  have hlog_nn : ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ (Real.logb 2 ε⁻¹) ^ N :=
    ⟨1, zero_lt_one, fun ε hε0 hε1 ↦
      pow_nonneg (Real.logb_nonneg one_lt_two ((one_le_inv₀ hε0).mpr hε1)) N⟩
  have heps_nn : ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → 0 ≤ ε :=
    ⟨1, zero_lt_one, fun _ hε0 _ ↦ hε0.le⟩
  exact asymptoticLe_trans herr (asymptoticLe_mul heps (asymptoticLe_refl _) heps_nn hlog_nn)

/-- **Section 7.1 Single-Level DEnKF Scaling (Theorem 2, `ms.tex:293`)**:
for the Ornstein–Uhlenbeck state-estimation hierarchy (`β = 2`, `γ = 1`) with independent
`[n, n + 1]` Wiener increments (`ouExactModelStep`, `ouMilsteinModelStep`, `ouNoise`) and
particle-mean QoI `ouThetaDag`, single-level DEnKF achieves $L^p$ error `≲ ε` at total cost
`≂ ε ^ (-3)`. -/
theorem ou_denkf_singleLevel_convergence_and_cost (y : ℕ → EuclideanSpace ℝ (Fin 1))
    {N : ℕ} (hN : 0 < N) {cJ : ℝ} (hcJ : 0 < cJ) :
    let Ψ := denkfUpdate (dξ := 1) ouObsH ouGamma y
    (∀ p : ℝ, 2 ≤ p →
      AsymptoticLe
        (fun ε ↦ rvLpNorm (slEnsembleMeasure ouMeasure (slSampleCount cJ ε)) p
          (fun ωs ↦ slEnsembleQoIStep ouMilsteinModelStep (fun {_} _ {_} ↦ denkfThetaHat)
            (fun {_} _ {_} ↦ ouThetaHatDag) Ψ ouInitState
            ouNoise (mlNumLevels 2 ε) (slSampleCount cJ ε) N ωs -
            meanFieldQoIStep ouExactModelStep (denkfTheta ouMeasure) ouThetaDag Ψ
              ouInitState ouNoise N))
        id) ∧
    AsymptoticEquiv (fun ε ↦ slAlgorithmCost ouCost N (mlNumLevels 2 ε) (slSampleCount cJ ε))
      (fun ε ↦ ε ^ (-3 : ℝ)) := by
  have h := denkf_singleLevel_convergence_and_cost_step
    (fun n _ ↦ isModelHierarchy_ouMilsteinStep n) isModelHierarchyCostLower_ouCost
    ouObsH ouGamma_posDef y (Θdag := ouThetaDag) (thetaHatDag := fun {_} _ {_} ↦ ouThetaHatDag)
    (isEstimatorRegular_ouThetaDag N) memLpGeTwo_ouInitState (fun n _ ↦ hasLaw_ouNoise n) hN hcJ
  refine ⟨h.1, ?_⟩
  simpa only [show -(2 + 2 * (1 : ℝ) / 2) = -3 by norm_num] using h.2

/-- **Section 7.1 Single-Level Cost-to-Error Rate (`ms.tex:475`)**:
`RMSE ≲ (Cost^SL) ^ (-1 / 3)`. -/
theorem ou_denkf_slEnsembleQoI_error_asymptoticLe_cost_rpow (y : ℕ → EuclideanSpace ℝ (Fin 1))
    {N : ℕ} (hN : 0 < N) {cJ : ℝ} (hcJ : 0 < cJ) {p : ℝ} (hp : 2 ≤ p) :
    let Ψ := denkfUpdate (dξ := 1) ouObsH ouGamma y
    AsymptoticLe
      (fun ε ↦ rvLpNorm (slEnsembleMeasure ouMeasure (slSampleCount cJ ε)) p
        (fun ωs ↦ slEnsembleQoIStep ouMilsteinModelStep (fun {_} _ {_} ↦ denkfThetaHat)
          (fun {_} _ {_} ↦ ouThetaHatDag) Ψ ouInitState
          ouNoise (mlNumLevels 2 ε) (slSampleCount cJ ε) N ωs -
          meanFieldQoIStep ouExactModelStep (denkfTheta ouMeasure) ouThetaDag Ψ
            ouInitState ouNoise N))
      (fun ε ↦ (slAlgorithmCost ouCost N (mlNumLevels 2 ε) (slSampleCount cJ ε)) ^
        (-1 / 3 : ℝ)) := by
  have hmain := ou_denkf_singleLevel_convergence_and_cost y hN hcJ
  have herr : AsymptoticLe
      (fun ε ↦ rvLpNorm (slEnsembleMeasure ouMeasure (slSampleCount cJ ε)) p
        (fun ωs ↦ slEnsembleQoIStep ouMilsteinModelStep (fun {_} _ {_} ↦ denkfThetaHat)
          (fun {_} _ {_} ↦ ouThetaHatDag) (denkfUpdate (dξ := 1) ouObsH ouGamma y) ouInitState
          ouNoise (mlNumLevels 2 ε) (slSampleCount cJ ε) N ωs -
          meanFieldQoIStep ouExactModelStep (denkfTheta ouMeasure) ouThetaDag
            (denkfUpdate (dξ := 1) ouObsH ouGamma y) ouInitState ouNoise N))
      (fun ε ↦ ε ^ ((-3 : ℝ) * (-1 / 3 : ℝ))) := by
    have hlin : AsymptoticLe
        (fun ε ↦ rvLpNorm (slEnsembleMeasure ouMeasure (slSampleCount cJ ε)) p
          (fun ωs ↦ slEnsembleQoIStep ouMilsteinModelStep (fun {_} _ {_} ↦ denkfThetaHat)
            (fun {_} _ {_} ↦ ouThetaHatDag) (denkfUpdate (dξ := 1) ouObsH ouGamma y) ouInitState
            ouNoise (mlNumLevels 2 ε) (slSampleCount cJ ε) N ωs -
            meanFieldQoIStep ouExactModelStep (denkfTheta ouMeasure) ouThetaDag
              (denkfUpdate (dξ := 1) ouObsH ouGamma y) ouInitState ouNoise N))
        (fun ε : ℝ ↦ ε) := hmain.1 p hp
    simpa only [show (-3 : ℝ) * (-1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] using hlin
  exact asymptoticLe_rpow_of_asymptoticEquiv_rpow herr hmain.2

end ScalingVerification

end Papers.arxiv_2405_10146

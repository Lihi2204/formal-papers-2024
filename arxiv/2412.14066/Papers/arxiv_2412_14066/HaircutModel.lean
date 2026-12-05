module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Pehrson, "Computing Your Ideal
   Haircut Routine", arXiv:2412.14066, https://arxiv.org/abs/2412.14066. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2412_14066.Defs
public import Papers.arxiv_2412_14066.Markov
public import Papers.arxiv_2412_14066.TimingExponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Haircut Model: Deterministic ODE, Growing Process, and Piecewise Haircut Marginal

This module formalizes Section 3 of `arXiv:2412.14066` (*Computing Your Ideal Haircut Routine* by
Blake Pehrson) using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section 3.2 (Deterministic hair growth model)**:
  * `Papers.«arxiv-2412.14066».deterministicHairLength_zero`
  * `Papers.«arxiv-2412.14066».hasDerivAt_deterministicHairLength`
  * `Papers.«arxiv-2412.14066».eq_deterministicHairLength_of_hasDerivAt`
  * `Papers.«arxiv-2412.14066».tendsto_deterministicHairLength_atTop`
* **Section 3.3 (Growing process and Remark 7)**:
  * `Papers.«arxiv-2412.14066».condExp_indicator_inter_growingProcess`,
    `Papers.«arxiv-2412.14066».condExp_indicator_future_sup_eq_present_growingProcess`,
    `Papers.«arxiv-2412.14066».condIndepFun_growingProcess`,
    `Papers.«arxiv-2412.14066».condIndepFun_growingProcess_of_expMeasure`
  * `Papers.«arxiv-2412.14066».measureReal_startedGrowingProcess_le_of_expMeasure`,
    `Papers.«arxiv-2412.14066».cdf_startedGrowingProcess_of_expMeasure`,
    `Papers.«arxiv-2412.14066».hasLaw_startedGrowingProcess_of_expMeasure`,
    `Papers.«arxiv-2412.14066».memLp_startedGrowingProcess_of_expMeasure`,
    `Papers.«arxiv-2412.14066».integral_startedGrowingProcess_of_expMeasure`,
    `Papers.«arxiv-2412.14066».integral_startedGrowingProcess_eq_deterministicHairLength`,
    `Papers.«arxiv-2412.14066».variance_startedGrowingProcess_of_expMeasure`,
    `Papers.«arxiv-2412.14066».variance_startedGrowingProcess_eq_of_expMeasure`
* **Section 3.4 (Haircuts, Proposition 3, Remark 8, Theorem 2)**:
  * `Papers.«arxiv-2412.14066».growingProcess_le_mul`,
    `Papers.«arxiv-2412.14066».applyHaircut_growingProcess_eq_of_gt`,
    `Papers.«arxiv-2412.14066».identDistrib_applyHaircut_growingProcess_of_gt`,
    `Papers.«arxiv-2412.14066».identDistrib_applyHaircut_growingProcess_at_time`,
    `Papers.«arxiv-2412.14066».identDistrib_applyHaircut_growingProcess_future`
  * `Papers.«arxiv-2412.14066».identDistrib_haircutProcess_of_lt`,
    `Papers.«arxiv-2412.14066».identDistrib_haircutProcess_slice_of_expMeasure`,
    `Papers.«arxiv-2412.14066».identDistrib_haircutProcess_of_expMeasure`

## Source correspondence

* `main.tex`:
  * Section 3.2 (`main.tex:374-390`): deterministic ODE, uniqueness, and limit.
  * `\label{rem:growing remark}` (`main.tex:406-422`): Markov property, CDF, expectation,
    variance.
  * `\label{prop:cdf at haircut time}` (`main.tex:461-486`):
    `identDistrib_applyHaircut_growingProcess_at_time`.
  * `\label{rem:potent haircut}` (`main.tex:487-493`):
    `growingProcess_le_mul`, `applyHaircut_growingProcess_eq_of_gt`,
    `identDistrib_applyHaircut_growingProcess_of_gt`.
  * Single-haircut continuation (`main.tex:500-507`):
    `identDistrib_applyHaircut_growingProcess_future`.
  * `\label{the:haircut process piecwise marginal}` (`main.tex:515-521`):
    `identDistrib_haircutProcess_slice_of_expMeasure`,
    `identDistrib_haircutProcess_of_expMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_14066

open TauCeti.Probability

section DeterministicHairGrowth

/-- Initial value of the deterministic hair-length ODE solution: `X(0) = X₀`. -/
@[simp]
theorem deterministicHairLength_zero (r lam X₀ : ℝ) :
    deterministicHairLength r lam X₀ 0 = X₀ := by
  rw [deterministicHairLength_def]
  simp

/-- For `λ ≠ 0`, `deterministicHairLength r lam X₀` solves `X'(t) = r - λ X(t)`. -/
theorem hasDerivAt_deterministicHairLength {r lam : ℝ} (hlam : lam ≠ 0) (X₀ t : ℝ) :
    HasDerivAt (deterministicHairLength r lam X₀)
      (r - lam * deterministicHairLength r lam X₀ t) t := by
  have hfun : deterministicHairLength r lam X₀ =
      fun x : ℝ ↦ (r / lam) * (1 - Real.exp (-(lam * x))) + X₀ * Real.exp (-(lam * x)) :=
    funext (deterministicHairLength_def r lam X₀)
  rw [hfun]
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam * x)))
      (Real.exp (-(lam * t)) * (-lam)) t := by
    simpa [neg_mul] using (hasDerivAt_const_mul (-lam) (x := t)).exp
  have h1 : HasDerivAt (fun x : ℝ ↦ (r / lam) * (1 - Real.exp (-(lam * x))))
      ((r / lam) * (0 - Real.exp (-(lam * t)) * (-lam))) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub hexp).const_mul (r / lam)
  have h2 : HasDerivAt (fun x : ℝ ↦ X₀ * Real.exp (-(lam * x)))
      (X₀ * (Real.exp (-(lam * t)) * (-lam))) t :=
    hexp.const_mul X₀
  convert h1.add h2 using 1
  field_simp
  ring

/-- Uniqueness on `[0, ∞)` for the deterministic hair-length ODE `X'(t) = r - λ X(t)` with
initial condition `X(0) = X₀` when `λ ≠ 0`. -/
theorem eq_deterministicHairLength_of_hasDerivAt {r lam X₀ : ℝ} (hlam : lam ≠ 0)
    {X : ℝ → ℝ} (hX0 : X 0 = X₀) (hderiv : ∀ t ≥ 0, HasDerivAt X (r - lam * X t) t) :
    ∀ t ≥ 0, X t = deterministicHairLength r lam X₀ t := by
  let Y := deterministicHairLength r lam X₀
  let F : ℝ → ℝ := fun x ↦ (X x - Y x) * Real.exp (lam * x)
  have hF_deriv : ∀ x ≥ 0, HasDerivAt F 0 x := fun x hx ↦ by
    have hXY : HasDerivAt (fun u ↦ X u - Y u)
        ((r - lam * X x) - (r - lam * Y x)) x :=
      (hderiv x hx).sub (hasDerivAt_deterministicHairLength hlam X₀ x)
    have hE : HasDerivAt (fun u ↦ Real.exp (lam * u)) (Real.exp (lam * x) * lam) x := by
      simpa using (hasDerivAt_const_mul lam (x := x)).exp
    convert hXY.mul hE using 1
    ring
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hX0.trans (deterministicHairLength_zero r lam X₀).symm
  · have hcont : ContinuousOn F (Icc 0 t) := fun x hx ↦
      (hF_deriv x hx.1).continuousAt.continuousWithinAt
    have hIoo : ∀ x ∈ Ioo 0 t, HasDerivAt F 0 x := fun x hx ↦ hF_deriv x hx.1.le
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) ht_pos hcont hIoo
    have hFt0 : F t = F 0 := by
      have h0 : (F t - F 0) / (t - 0) = 0 := hc.symm
      rw [div_eq_zero_iff] at h0
      exact sub_eq_zero.mp (h0.resolve_right (sub_ne_zero.mpr ht_pos.ne'))
    have hF0 : F 0 = 0 := by
      simp [F, Y, hX0, deterministicHairLength_zero]
    rw [hF0] at hFt0
    rcases mul_eq_zero.mp hFt0 with hsub | hexp
    · exact sub_eq_zero.mp hsub
    · exact absurd hexp (Real.exp_ne_zero _)

/-- Long-time equilibrium limit `lim_{t → ∞} X(t) = r / λ` for `λ > 0`. -/
theorem tendsto_deterministicHairLength_atTop {r lam : ℝ} (hlam : 0 < lam) (X₀ : ℝ) :
    Tendsto (deterministicHairLength r lam X₀) atTop (𝓝 (r / lam)) := by
  have hfun : deterministicHairLength r lam X₀ =
      fun t : ℝ ↦ (r / lam) * (1 - Real.exp (-(lam * t))) + X₀ * Real.exp (-(lam * t)) :=
    funext (deterministicHairLength_def r lam X₀)
  rw [hfun]
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(lam * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)
  have hlim : Tendsto
      (fun t : ℝ ↦ (r / lam) * (1 - Real.exp (-(lam * t))) + X₀ * Real.exp (-(lam * t)))
      atTop (𝓝 ((r / lam) * (1 - 0) + X₀ * 0)) :=
    ((tendsto_const_nhds.sub hexp).const_mul (r / lam)).add (hexp.const_mul X₀)
  simpa using hlim

end DeterministicHairGrowth

section GrowingProcess

section Markov

variable {Ω : Type*}

/-- Past path `(G_u)_{u ≤ s}` of a growing process up to time `s`. -/
def growingPastProcess (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : Set.Iic s → ℝ :=
  fun u ↦ (growingProcess r X u ω : ℝ)

lemma growingPastProcess_def (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    growingPastProcess r X s ω = fun u : Set.Iic s ↦ (growingProcess r X u ω : ℝ) :=
  (rfl)

@[simp]
lemma growingPastProcess_apply (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω)
    (u : Set.Iic s) : growingPastProcess r X s ω u = (growingProcess r X u ω : ℝ) :=
  (rfl)

/-- Future path `(G_t)_{t ≥ s}` of a growing process from time `s` onward. -/
def growingFutureProcess (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) : Set.Ici s → ℝ :=
  fun t ↦ (growingProcess r X t ω : ℝ)

lemma growingFutureProcess_def (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    growingFutureProcess r X s ω = fun t : Set.Ici s ↦ (growingProcess r X t ω : ℝ) :=
  (rfl)

@[simp]
lemma growingFutureProcess_apply (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω)
    (t : Set.Ici s) : growingFutureProcess r X s ω t = (growingProcess r X t ω : ℝ) :=
  (rfl)

/-- σ-algebra generated by the past `(G_u)_{u ≤ s}` of a growing process. -/
@[implicit_reducible]
def growingPastSigma (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (growingPastProcess r X s) inferInstance

lemma growingPastSigma_def (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) :
    growingPastSigma r X s = MeasurableSpace.comap (growingPastProcess r X s) inferInstance :=
  (rfl)

/-- σ-algebra generated by the present state `G_s` of a growing process. -/
@[implicit_reducible]
def growingPresentSigma (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (growingProcess r X s ω : ℝ)) inferInstance

lemma growingPresentSigma_def (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) :
    growingPresentSigma r X s =
      MeasurableSpace.comap (fun ω ↦ (growingProcess r X s ω : ℝ)) inferInstance :=
  (rfl)

/-- σ-algebra generated by the future `(G_t)_{t ≥ s}` of a growing process. -/
@[implicit_reducible]
def growingFutureSigma (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (growingFutureProcess r X s) inferInstance

lemma growingFutureSigma_def (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) :
    growingFutureSigma r X s = MeasurableSpace.comap (growingFutureProcess r X s) inferInstance :=
  (rfl)

private lemma growingPastProcess_eq_resettingPastProcess (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0)
    (s : ℝ≥0) :
    growingPastProcess r X s = resettingPastProcess (fun z : ℝ≥0 ↦ (r : ℝ) * z) X s := by
  funext ω u
  rw [growingPastProcess_apply, growingProcess_apply, NNReal.coe_mul, resettingPastProcess_apply]

private lemma growingFutureProcess_eq_resettingFutureProcess (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0)
    (s : ℝ≥0) :
    growingFutureProcess r X s = resettingFutureProcess (fun z : ℝ≥0 ↦ (r : ℝ) * z) X s := by
  funext ω t
  rw [growingFutureProcess_apply, growingProcess_apply, NNReal.coe_mul,
    resettingFutureProcess_apply]

private lemma growingPastSigma_eq_resettingPastSigma (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) :
    growingPastSigma r X s = resettingPastSigma (fun z : ℝ≥0 ↦ (r : ℝ) * z) X s := by
  rw [growingPastSigma_def, resettingPastSigma_def, growingPastProcess_eq_resettingPastProcess]

private lemma growingPresentSigma_eq_resettingPresentSigma (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0)
    (s : ℝ≥0) :
    growingPresentSigma r X s = resettingPresentSigma (fun z : ℝ≥0 ↦ (r : ℝ) * z) X s := by
  rw [growingPresentSigma_def, resettingPresentSigma_def]
  congr 1
  funext ω
  rw [growingProcess_apply, NNReal.coe_mul, resettingProcess_def]

private lemma growingFutureSigma_eq_resettingFutureSigma (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) :
    growingFutureSigma r X s = resettingFutureSigma (fun z : ℝ≥0 ↦ (r : ℝ) * z) X s := by
  rw [growingFutureSigma_def, resettingFutureSigma_def,
    growingFutureProcess_eq_resettingFutureProcess]

private lemma measurable_scale (r : ℝ≥0) : Measurable (fun z : ℝ≥0 ↦ (r : ℝ) * z) :=
  measurable_const.mul measurable_coe_nnreal_real

private lemma injective_scale {r : ℝ≥0} (hr : 0 < r) :
    Function.Injective (fun z : ℝ≥0 ↦ (r : ℝ) * z) := fun _ _ hab ↦
  NNReal.coe_inj.mp (mul_left_cancel₀ (NNReal.coe_pos.mpr hr).ne' hab)

section Measurability

variable [MeasurableSpace Ω] {X : ℕ → Ω → ℝ≥0}

@[fun_prop]
lemma measurable_growingPastProcess (r : ℝ≥0) (hX : ∀ n, Measurable (X n)) (s : ℝ≥0) :
    Measurable (growingPastProcess r X s) := by
  rw [funext (growingPastProcess_def r X s)]
  exact measurable_pi_iff.2 fun u ↦ (measurable_growingProcess r hX u).coe_nnreal_real

@[fun_prop]
lemma measurable_growingFutureProcess (r : ℝ≥0) (hX : ∀ n, Measurable (X n)) (s : ℝ≥0) :
    Measurable (growingFutureProcess r X s) := by
  rw [funext (growingFutureProcess_def r X s)]
  exact measurable_pi_iff.2 fun t ↦ (measurable_growingProcess r hX t).coe_nnreal_real

lemma growingPastSigma_le (r : ℝ≥0) (hX : ∀ n, Measurable (X n)) (s : ℝ≥0) :
    growingPastSigma r X s ≤ (inferInstance : MeasurableSpace Ω) :=
  (measurable_growingPastProcess r hX s).comap_le

lemma growingPresentSigma_le (r : ℝ≥0) (hX : ∀ n, Measurable (X n)) (s : ℝ≥0) :
    growingPresentSigma r X s ≤ (inferInstance : MeasurableSpace Ω) :=
  (measurable_growingProcess r hX s).coe_nnreal_real.comap_le

lemma growingFutureSigma_le (r : ℝ≥0) (hX : ∀ n, Measurable (X n)) (s : ℝ≥0) :
    growingFutureSigma r X s ≤ (inferInstance : MeasurableSpace Ω) :=
  (measurable_growingFutureProcess r hX s).comap_le

end Measurability

/-- For `0 < r`, `growingProcess r X` is a resetting process induced by the injective scaling map
`z ↦ r * z`, so past and future factor conditionally given the present state `G_s`. -/
theorem condExp_indicator_inter_growingProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ≥0} (hr : 0 < r)
    {X : ℕ → Ω → ℝ≥0} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} < 1) (s : ℝ≥0)
    {A B : Set Ω} (hA : MeasurableSet[growingPastSigma r X s] A)
    (hB : MeasurableSet[growingFutureSigma r X s] B) :
    P[(A ∩ B).indicator (fun _ ↦ (1 : ℝ)) | growingPresentSigma r X s] =ᵐ[P]
      P[A.indicator (fun _ ↦ (1 : ℝ)) | growingPresentSigma r X s] *
        P[B.indicator (fun _ ↦ (1 : ℝ)) | growingPresentSigma r X s] := by
  rw [growingPresentSigma_eq_resettingPresentSigma]
  rw [growingPastSigma_eq_resettingPastSigma] at hA
  rw [growingFutureSigma_eq_resettingFutureSigma] at hB
  exact condExp_indicator_inter_resettingProcess_of_injective
    (measurable_scale r) (injective_scale hr) hX hindep hid hpos s hA hB

/-- Conditioning a future event of `growingProcess r X` (`0 < r`) on the past and present equals
conditioning on the present state `G_s`. -/
theorem condExp_indicator_future_sup_eq_present_growingProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ≥0} (hr : 0 < r)
    {X : ℕ → Ω → ℝ≥0} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} < 1) (s : ℝ≥0)
    {B : Set Ω} (hB : MeasurableSet[growingFutureSigma r X s] B) :
    P[B.indicator (fun _ ↦ (1 : ℝ)) |
        growingPastSigma r X s ⊔ growingPresentSigma r X s] =ᵐ[P]
      P[B.indicator (fun _ ↦ (1 : ℝ)) | growingPresentSigma r X s] := by
  rw [growingPastSigma_eq_resettingPastSigma, growingPresentSigma_eq_resettingPresentSigma]
  rw [growingFutureSigma_eq_resettingFutureSigma] at hB
  exact condExp_indicator_future_sup_eq_present_resettingProcess_of_injective
    (measurable_scale r) (injective_scale hr) hX hindep hid hpos s hB

/-- On a standard Borel space, a growing process with growth rate `r > 0` is Markov: past and
future are conditionally independent given the present `G_s`. -/
theorem condIndepFun_growingProcess {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ≥0} (hr : 0 < r)
    {X : ℕ → Ω → ℝ≥0} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hpos : P {ω | X 0 ω = 0} < 1) (s : ℝ≥0) :
    CondIndepFun (growingPresentSigma r X s) (growingPresentSigma_le r hX s)
      (growingPastProcess r X s) (growingFutureProcess r X s) P := by
  rw [condIndepFun_iff _ _ _ _ (measurable_growingPastProcess r hX s)
    (measurable_growingFutureProcess r hX s)]
  exact fun _ _ hA hB ↦
    condExp_indicator_inter_growingProcess hr hX hindep hid hpos s hA hB

/-- Markov property of a growing process with i.i.d. `exp(λ)` inter-renewal times. -/
theorem condIndepFun_growingProcess_of_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ≥0} (hr : 0 < r)
    {X : ℕ → Ω → ℝ≥0} {lam : ℝ} (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P) (s : ℝ≥0) :
    CondIndepFun (growingPresentSigma r X s) (growingPresentSigma_le r hX s)
      (growingPastProcess r X s) (growingFutureProcess r X s) P := by
  have hid (n : ℕ) := (hlaw n).identDistrib_nnreal (hlaw 0)
  have hpos : P {ω | X 0 ω = 0} < 1 := by
    have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
    have hlt : P {ω | X 0 ω = 0} = 0 := by
      have hae : ∀ᵐ ω ∂P, (0 : ℝ) < (X 0 ω : ℝ) := ae_pos_of_hasLaw_expMeasure (hlaw 0)
      refine measure_mono_null (fun ω (hω : X 0 ω = 0) ↦ ?_) (ae_iff.1 hae)
      simp [hω]
    rw [hlt]; exact zero_lt_one
  exact condIndepFun_growingProcess hr hX hindep hid hpos s

end Markov

section StartedGrowingProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

private lemma measure_Ioi_nnreal_pos_of_exp {Y : Ω → ℝ≥0}
    (hY : HasLaw (fun ω ↦ (Y ω : ℝ)) (expMeasure lam) P) (α : ℝ≥0) :
    0 < P {ω | α < Y ω} := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure hY
  have := isProbabilityMeasure_expMeasure hlam
  have heq : {ω | α < Y ω} = {ω | (α : ℝ) < (Y ω : ℝ)} := by
    ext ω; exact NNReal.coe_lt_coe.symm
  rw [heq, hY.measure_eq (p := fun y : ℝ ↦ (α : ℝ) < y) measurableSet_Ioi, Set.Ioi_def,
    measure_Ioi_expMeasure hlam α, ite_eq_left_iff.mpr (fun h ↦ absurd α.coe_nonneg h)]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private lemma aemeasurable_startedGrowingProcess_real (hX : ∀ n, Measurable (X n))
    (hindep : iIndepFun X P) (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (r α t : ℝ≥0) :
    AEMeasurable (fun ω ↦ (startedGrowingProcess r X α t ω : ℝ)) P := by
  have hst : AEMeasurable (startedTimingProcess X (α / r) t) P :=
    aemeasurable_startedTimingProcess hX hindep
      (fun n ↦ (hlaw n).identDistrib_nnreal (hlaw 0))
      (measure_Ioi_nnreal_pos_of_exp (hlaw 0) (α / r)) t
  have hfun : (fun ω ↦ (startedGrowingProcess r X α t ω : ℝ)) =
      fun ω ↦ (r : ℝ) * (startedTimingProcess X (α / r) t ω : ℝ) := by
    funext ω; rw [startedGrowingProcess_apply, NNReal.coe_mul]
  rw [hfun]
  exact measurable_const.aemeasurable.mul (measurable_coe_nnreal_real.comp_aemeasurable hst)

/-- Marginal probability `P[G_t^α ≤ g]` of the started growing process. -/
theorem measureReal_startedGrowingProcess_le_of_expMeasure {r : ℝ≥0} (hr : 0 < r)
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) (g : ℝ) :
    P.real {ω | (startedGrowingProcess r X α t ω : ℝ) ≤ g} =
      if g < 0 then 0
      else if g < (t : ℝ) * r then 1 - Real.exp (-(lam * g / r))
      else if g < (t : ℝ) * r + α then 1 - Real.exp (-(lam * t))
      else 1 := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hset : {ω | (startedGrowingProcess r X α t ω : ℝ) ≤ g} =
      {ω | (startedTimingProcess X (α / r) t ω : ℝ) ≤ g / r} := by
    ext ω
    simp only [mem_ofPred_eq, startedGrowingProcess_apply, NNReal.coe_mul]
    rw [mul_comm (r : ℝ), ← le_div_iff₀ hr_pos]
  rw [hset, measureReal_startedTimingProcess_le_of_expMeasure hX hindep hlaw (α / r) t (g / r)]
  have h1 : (g / (r : ℝ) < 0) ↔ g < 0 := by rw [div_lt_iff₀ hr_pos, zero_mul]
  have h2 : (g / (r : ℝ) < (t : ℝ)) ↔ g < (t : ℝ) * r := div_lt_iff₀ hr_pos
  have h3 : (g / (r : ℝ) < (t : ℝ) + ((α / r : ℝ≥0) : ℝ)) ↔ g < (t : ℝ) * r + α := by
    rw [NNReal.coe_div, div_lt_iff₀ hr_pos, add_mul, div_mul_cancel₀ _ hr_pos.ne']
  have h_exp : lam * (g / (r : ℝ)) = lam * g / r := (mul_div_assoc lam g r).symm
  simp only [h1, h2, h3, h_exp]

/-- Cumulative distribution function of `G_t^α`. -/
theorem cdf_startedGrowingProcess_of_expMeasure {r : ℝ≥0} (hr : 0 < r)
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) (g : ℝ) :
    cdf (P.map (fun ω ↦ (startedGrowingProcess r X α t ω : ℝ))) g =
      if g < 0 then 0
      else if g < (t : ℝ) * r then 1 - Real.exp (-(lam * g / r))
      else if g < (t : ℝ) * r + α then 1 - Real.exp (-(lam * t))
      else 1 := by
  rw [Measure.cdf_map P _ (aemeasurable_startedGrowingProcess_real hX hindep hlaw r α t)]
  exact measureReal_startedGrowingProcess_le_of_expMeasure hr hX hindep hlaw α t g

/-- Law characterization of the started growing process `G_t^α = r Z_t^{α/r}`. -/
theorem hasLaw_startedGrowingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (r α t : ℝ≥0) :
    HasLaw (fun ω ↦ (startedGrowingProcess r X α t ω : ℝ))
      (((expMeasure lam).map (fun x : ℝ ↦ if (t : ℝ) < x then (t : ℝ) + (α : ℝ) / r else x)).map
        (fun y ↦ (r : ℝ) * y)) P := by
  have hZ := hasLaw_startedTimingProcess_of_expMeasure hX hindep hlaw (α / r) t
  rw [NNReal.coe_div] at hZ
  have hcomp : (fun ω ↦ (startedGrowingProcess r X α t ω : ℝ)) =
      (fun y : ℝ ↦ (r : ℝ) * y) ∘ (fun ω ↦ (startedTimingProcess X (α / r) t ω : ℝ)) := by
    funext ω; simp [startedGrowingProcess_apply]
  rw [hcomp]
  exact (hasLaw_map (measurable_const_mul (r : ℝ)).aemeasurable).comp hZ

/-- Square-integrability `MemLp · 2 P` of the started growing process `G_t^α`. -/
theorem memLp_startedGrowingProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (r α t : ℝ≥0) :
    MemLp (fun ω ↦ (startedGrowingProcess r X α t ω : ℝ)) 2 P := by
  have hfun : (fun ω ↦ (startedGrowingProcess r X α t ω : ℝ)) =
      fun ω ↦ (r : ℝ) • (startedTimingProcess X (α / r) t ω : ℝ) := by
    funext ω; simp [startedGrowingProcess_apply, smul_eq_mul]
  rw [hfun]
  exact (memLp_startedTimingProcess_of_expMeasure hX hindep hlaw (α / r) t).const_smul (r : ℝ)

/-- Expectation `𝔼[G_t^α] = (r / λ)(1 - e^{-λ t}) + α e^{-λ t}`. -/
theorem integral_startedGrowingProcess_of_expMeasure {r : ℝ≥0} (hr : 0 < r)
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) :
    ∫ ω, (startedGrowingProcess r X α t ω : ℝ) ∂P =
      (r / lam) * (1 - Real.exp (-(lam * t))) + (α : ℝ) * Real.exp (-(lam * t)) := by
  have hr_ne : (r : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  have hfun : (fun ω ↦ (startedGrowingProcess r X α t ω : ℝ)) =
      fun ω ↦ (r : ℝ) * (startedTimingProcess X (α / r) t ω : ℝ) := by
    funext ω; rw [startedGrowingProcess_apply, NNReal.coe_mul]
  rw [hfun, integral_const_mul,
    integral_startedTimingProcess_of_expMeasure hX hindep hlaw (α / r) t, NNReal.coe_div]
  field_simp

/-- The expectation of `G_t^α` matches the deterministic hair-length ODE solution
`deterministicHairLength r lam α t`. -/
theorem integral_startedGrowingProcess_eq_deterministicHairLength {r : ℝ≥0} (hr : 0 < r)
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) :
    ∫ ω, (startedGrowingProcess r X α t ω : ℝ) ∂P =
      deterministicHairLength r lam α t := by
  rw [integral_startedGrowingProcess_of_expMeasure hr hX hindep hlaw α t,
    deterministicHairLength_def]

omit [IsProbabilityMeasure P] in
/-- Variance scaling relation `Var[G_t^α] = r² Var[Z_t^{α/r}]`. -/
theorem variance_startedGrowingProcess_of_expMeasure (r α t : ℝ≥0) :
    Var[fun ω ↦ (startedGrowingProcess r X α t ω : ℝ); P] =
      (r : ℝ) ^ 2 * Var[fun ω ↦ (startedTimingProcess X (α / r) t ω : ℝ); P] := by
  have hfun : (fun ω ↦ (startedGrowingProcess r X α t ω : ℝ)) =
      fun ω ↦ (r : ℝ) * (startedTimingProcess X (α / r) t ω : ℝ) := by
    funext ω; rw [startedGrowingProcess_apply, NNReal.coe_mul]
  rw [hfun, variance_const_mul]

/-- Closed-form variance of the started growing process `G_t^α` for `r > 0`. -/
theorem variance_startedGrowingProcess_eq_of_expMeasure {r : ℝ≥0} (hr : 0 < r)
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (α t : ℝ≥0) :
    Var[fun ω ↦ (startedGrowingProcess r X α t ω : ℝ); P] =
      (1 / lam ^ 2) * ((r : ℝ) ^ 2 + Real.exp (-(t * lam)) *
          ((α : ℝ) ^ 2 * lam ^ 2 + 2 * t * r * α * lam ^ 2 -
            2 * r * α * lam - 2 * t * r ^ 2 * lam) +
        Real.exp (-(2 * t * lam)) *
          (2 * r * α * lam - (r : ℝ) ^ 2 - (α : ℝ) ^ 2 * lam ^ 2)) := by
  have hr_ne : (r : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hr).ne'
  rw [variance_startedGrowingProcess_of_expMeasure,
    variance_startedTimingProcess_of_expMeasure hX hindep hlaw (α / r) t, NNReal.coe_div]
  field_simp

end StartedGrowingProcess

end GrowingProcess

section Haircuts

section SingleHaircut

variable {Ω : Type*}

/-- Pointwise upper bound `G_s ≤ r * s` for a growing process. -/
theorem growingProcess_le_mul (r : ℝ≥0) (X : ℕ → Ω → ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    growingProcess r X s ω ≤ r * s := by
  rw [growingProcess_apply]
  exact mul_le_mul_of_nonneg_left (timingProcess_le_self s ω) zero_le

/-- When `r * s < ℓ`, a haircut `(ℓ, s)` at time `s` leaves `G_s` unchanged pathwise. -/
theorem applyHaircut_growingProcess_eq_of_gt {r : ℝ≥0} {X : ℕ → Ω → ℝ≥0} {ℓ s : ℝ≥0}
    (hgt : r * s < ℓ) (ω : Ω) :
    applyHaircut r X ℓ s (growingProcess r X) s ω = growingProcess r X s ω := by
  rw [applyHaircut_at_time]
  exact min_eq_left ((growingProcess_le_mul r X s ω).trans hgt.le)

/-- When `r * s < ℓ`, the post-haircut state `(ℓ, s).G_s` is identically distributed to `G_s`. -/
theorem identDistrib_applyHaircut_growingProcess_of_gt [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ≥0} (hX : ∀ n, Measurable (X n)) {r ℓ s : ℝ≥0} (hgt : r * s < ℓ) :
    IdentDistrib (fun ω ↦ (applyHaircut r X ℓ s (growingProcess r X) s ω : ℝ))
      (fun ω ↦ (growingProcess r X s ω : ℝ)) P P := by
  have hae : (fun ω ↦ (applyHaircut r X ℓ s (growingProcess r X) s ω : ℝ)) =ᵐ[P]
      fun ω ↦ (growingProcess r X s ω : ℝ) :=
    Eventually.of_forall fun ω ↦
      congrArg NNReal.toReal (applyHaircut_growingProcess_eq_of_gt hgt ω)
  exact IdentDistrib.of_ae_eq
    ((measurable_applyHaircut r ℓ s hX (measurable_growingProcess r hX) s).coe_nnreal_real
      ).aemeasurable hae

/-- For `r > 0` and `ℓ ≤ r * s`, the state of the haircut process at haircut time `s` has the same
law as `G_{ℓ/r}`. -/
theorem identDistrib_applyHaircut_growingProcess_at_time [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0} {lam : ℝ}
    {r ℓ s : ℝ≥0} (hr : 0 < r) (hle : ℓ ≤ r * s)
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P) :
    IdentDistrib (fun ω ↦ (applyHaircut r X ℓ s (growingProcess r X) s ω : ℝ))
      (fun ω ↦ (growingProcess r X (ℓ / r) ω : ℝ)) P P := by
  have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hle_div : ℓ / r ≤ s := (div_le_iff₀ hr).mpr (by simpa [mul_comm] using hle)
  have hle_div_real : ((ℓ / r : ℝ≥0) : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hle_div
  have hZ_s := hasLaw_timingProcess_min_expMeasure hX hindep hlaw s
  have hZ_div := hasLaw_timingProcess_min_expMeasure hX hindep hlaw (ℓ / r)
  have hmin_meas : Measurable (fun y : ℝ ↦ min y ((ℓ / r : ℝ≥0) : ℝ)) :=
    measurable_id.min measurable_const
  have hs_meas : Measurable (fun x : ℝ ↦ min x (s : ℝ)) := measurable_id.min measurable_const
  have hZ_s_min :
      HasLaw (fun ω ↦ min (timingProcess X s ω : ℝ) ((ℓ / r : ℝ≥0) : ℝ))
        ((expMeasure lam).map (fun x : ℝ ↦ min x ((ℓ / r : ℝ≥0) : ℝ))) P := by
    have hcomp := (hasLaw_map hmin_meas.aemeasurable).comp hZ_s
    have hmap : (((expMeasure lam).map (fun x : ℝ ↦ min x (s : ℝ))).map
        (fun y : ℝ ↦ min y ((ℓ / r : ℝ≥0) : ℝ))) =
        (expMeasure lam).map (fun x : ℝ ↦ min x ((ℓ / r : ℝ≥0) : ℝ)) := by
      rw [Measure.map_map hmin_meas hs_meas]
      congr 1; funext x
      rw [Function.comp_apply, min_assoc, min_eq_right hle_div_real]
    rw [hmap] at hcomp
    exact hcomp
  have hid_min :
      IdentDistrib (fun ω ↦ min (timingProcess X s ω : ℝ) ((ℓ / r : ℝ≥0) : ℝ))
        (fun ω ↦ (timingProcess X (ℓ / r) ω : ℝ)) P P :=
    hZ_s_min.identDistrib hZ_div
  have hid_scaled := hid_min.comp (measurable_const_mul (r : ℝ))
  have hL : ((fun y : ℝ ↦ (r : ℝ) * y) ∘
      fun ω ↦ min (timingProcess X s ω : ℝ) ((ℓ / r : ℝ≥0) : ℝ)) =
      fun ω ↦ (applyHaircut r X ℓ s (growingProcess r X) s ω : ℝ) := by
    funext ω
    simp only [Function.comp_apply, applyHaircut_at_time, growingProcess_apply, NNReal.coe_min,
      NNReal.coe_mul, NNReal.coe_div]
    rw [mul_min_of_nonneg _ _ hr_pos.le, mul_div_cancel₀ _ hr_pos.ne']
  have hR : ((fun y : ℝ ↦ (r : ℝ) * y) ∘ fun ω ↦ (timingProcess X (ℓ / r) ω : ℝ)) =
      fun ω ↦ (growingProcess r X (ℓ / r) ω : ℝ) := by
    funext ω; simp [growingProcess_apply]
  rwa [hL, hR] at hid_scaled

end SingleHaircut

section HistoryMeasurability

private lemma dyadicExceedIdx_exists (T : ℝ≥0) (u : Set.Iic T) (n : ℕ) (N : Set.Iic T → ℕ) :
    ∃ k : ℕ, u.1 < (k : ℝ≥0) / 2 ^ n ∨
      N ⟨u.1 - (k : ℝ≥0) / 2 ^ n, mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 u.2))⟩ ≠ N u := by
  obtain ⟨k, hk⟩ := exists_nat_gt (u.1 * 2 ^ n)
  exact ⟨k, Or.inl ((lt_div_iff₀ (pow_pos two_pos n)).2 hk)⟩

private def dyadicExceedIdx (T : ℝ≥0) (u : Set.Iic T) (n : ℕ) (N : Set.Iic T → ℕ) : ℕ :=
  @Nat.find (fun k : ℕ ↦
      u.1 < (k : ℝ≥0) / 2 ^ n ∨
      N ⟨u.1 - (k : ℝ≥0) / 2 ^ n, mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 u.2))⟩ ≠ N u)
    (fun _ ↦ Classical.propDecidable _) (dyadicExceedIdx_exists T u n N)

private lemma dyadicExceedIdx_spec (T : ℝ≥0) (u : Set.Iic T) (n : ℕ) (N : Set.Iic T → ℕ) :
    u.1 < (dyadicExceedIdx T u n N : ℝ≥0) / 2 ^ n ∨
      N ⟨u.1 - (dyadicExceedIdx T u n N : ℝ≥0) / 2 ^ n,
        mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 u.2))⟩ ≠ N u :=
  @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (dyadicExceedIdx_exists T u n N)

private lemma dyadicExceedIdx_min (T : ℝ≥0) (u : Set.Iic T) (n : ℕ) (N : Set.Iic T → ℕ)
    {j : ℕ} (hj : j < dyadicExceedIdx T u n N) :
    ¬ (u.1 < (j : ℝ≥0) / 2 ^ n ∨
      N ⟨u.1 - (j : ℝ≥0) / 2 ^ n, mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 u.2))⟩ ≠ N u) :=
  @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) (dyadicExceedIdx_exists T u n N) j hj

private lemma dyadicExceedIdx_le (T : ℝ≥0) (u : Set.Iic T) (n : ℕ) (N : Set.Iic T → ℕ)
    {m : ℕ} (hm : u.1 < (m : ℝ≥0) / 2 ^ n ∨
      N ⟨u.1 - (m : ℝ≥0) / 2 ^ n, mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 u.2))⟩ ≠ N u) :
    dyadicExceedIdx T u n N ≤ m :=
  @Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) (dyadicExceedIdx_exists T u n N) m hm

private lemma measurable_dyadicExceedIdx (T : ℝ≥0) (u : Set.Iic T) (n : ℕ) :
    Measurable (dyadicExceedIdx T u n) := by
  let cond : (Set.Iic T → ℕ) → ℕ → Prop := fun N k ↦
    u.1 < (k : ℝ≥0) / 2 ^ n ∨
    N ⟨u.1 - (k : ℝ≥0) / 2 ^ n, mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 u.2))⟩ ≠ N u
  have hcond_meas (k : ℕ) : MeasurableSet {N : Set.Iic T → ℕ | cond N k} := by
    by_cases hlt : u.1 < (k : ℝ≥0) / 2 ^ n
    · have huniv : {N : Set.Iic T → ℕ | cond N k} = univ :=
        eq_univ_of_forall fun _ ↦ Or.inl hlt
      rw [huniv]; exact MeasurableSet.univ
    · let w : Set.Iic T :=
        ⟨u.1 - (k : ℝ≥0) / 2 ^ n, mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 u.2))⟩
      have hsub : {N : Set.Iic T → ℕ | cond N k} =
          {N : Set.Iic T → ℕ | N w = N u}ᶜ := by
        ext N; simp [cond, w, hlt]
      rw [hsub]
      exact (measurableSet_eq_fun (measurable_pi_apply w) (measurable_pi_apply u)).compl
  refine measurable_to_countable' fun m ↦ ?_
  have hpre : dyadicExceedIdx T u n ⁻¹' {m} =
      {N : Set.Iic T → ℕ | cond N m} ∩ ⋂ j : ℕ, ⋂ (_ : j < m), {N | cond N j}ᶜ := by
    ext N
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
      mem_ofPred_eq]
    constructor
    · intro hm
      rw [← hm]
      exact ⟨dyadicExceedIdx_spec T u n N, fun j hj ↦ dyadicExceedIdx_min T u n N hj⟩
    · rintro ⟨hm, hmin⟩
      exact le_antisymm (dyadicExceedIdx_le T u n N hm)
        (le_of_not_gt fun hlt ↦ hmin _ hlt (dyadicExceedIdx_spec T u n N))
  rw [hpre]
  exact (hcond_meas m).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hcond_meas j).compl)

/-- Measurable recovery of `timingProcess X u` from the count history on `[0, T]` (used on
nonexplosive paths). -/
def historyTiming (T : ℝ≥0) (u : Set.Iic T) (N : Set.Iic T → ℕ) : ℝ≥0 :=
  ENNReal.toNNReal (⨅ n : ℕ, ((dyadicExceedIdx T u n N : ℝ≥0∞) / 2 ^ n))

lemma measurable_historyTiming (T : ℝ≥0) (u : Set.Iic T) :
    Measurable (historyTiming T u) := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun n ↦ ?_)
  exact ((Measurable.of_discrete (f := fun m : ℕ ↦ (m : ℝ≥0∞))).comp
    (measurable_dyadicExceedIdx T u n)).div_const _

private lemma le_timingProcess_iff_renewalCountNat {Ω : Type*} {X : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop) (u x : ℝ≥0) :
    x ≤ timingProcess X u ω ↔ x ≤ u ∧ renewalCountNat X (u - x) ω = renewalCountNat X u ω := by
  set m := renewalCountNat X u ω
  have hm_le : arrival X m ω ≤ u := arrival_renewalCountNat_le hω u
  have hm_lt : u < arrival X (m + 1) ω := lt_arrival_renewalCountNat_succ hω u
  have hz : timingProcess X u ω = u - arrival X m ω := timingProcess_eq_sub_arrival hω u
  rw [hz]
  constructor
  · intro hxu
    have hxu' : x ≤ u := hxu.trans tsub_le_self
    have harr : arrival X m ω ≤ u - x :=
      le_tsub_of_add_le_left ((le_tsub_iff_right hm_le).mp hxu)
    have hlt' : u - x < arrival X (m + 1) ω := tsub_le_self.trans_lt hm_lt
    exact ⟨hxu', (renewalCountNat_eq_iff hω).2 ⟨harr, hlt'⟩⟩
  · rintro ⟨hxu, heq⟩
    have harr : arrival X m ω ≤ u - x := ((renewalCountNat_eq_iff hω).1 heq).1
    exact le_tsub_of_add_le_right ((le_tsub_iff_left hxu).mp harr)

lemma historyTiming_eq_timingProcess {Ω : Type*} {X : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop) {T : ℝ≥0} (u : Set.Iic T) :
    historyTiming T u (fun w : Set.Iic T ↦ renewalCountNat X w.1 ω) =
      timingProcess X u.1 ω := by
  set N : Set.Iic T → ℕ := fun w ↦ renewalCountNat X w.1 ω
  set z := timingProcess X u.1 ω
  have hiff (x : ℝ≥0) :
      (u.1 < x ∨ N ⟨u.1 - x, mem_Iic.2 (tsub_le_self.trans (mem_Iic.1 u.2))⟩ ≠ N u) ↔
        z < x := by
    have h := le_timingProcess_iff_renewalCountNat hω u.1 x
    rw [← not_iff_not, not_lt, not_or, not_lt, not_ne_iff]
    exact h.symm
  have hlower (n : ℕ) : (z : ℝ≥0∞) ≤ (dyadicExceedIdx T u n N : ℝ≥0∞) / 2 ^ n := by
    have hspec := dyadicExceedIdx_spec T u n N
    have hlt : z < (dyadicExceedIdx T u n N : ℝ≥0) / 2 ^ n := (hiff _).mp hspec
    exact (ENNReal.coe_le_coe.mpr hlt.le).trans_eq (by simp)
  have hupper (n : ℕ) :
      ((dyadicExceedIdx T u n N : ℝ≥0∞) / 2 ^ n) ≤ (z : ℝ≥0∞) + (1 / 2 ^ n : ℝ≥0∞) := by
    set k := dyadicExceedIdx T u n N
    have hle_real : (k : ℝ≥0) / 2 ^ n ≤ z + 1 / 2 ^ n := by
      rcases eq_or_ne k 0 with hk0 | hkne
      · simp [hk0]
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkne
        have hj_not := dyadicExceedIdx_min T u n N (hj ▸ Nat.lt_succ_self j)
        have hj_le : (j : ℝ≥0) / 2 ^ n ≤ z := not_lt.mp ((not_iff_not.mpr (hiff _)).mp hj_not)
        rw [hj, Nat.cast_succ, add_div]
        exact add_le_add_left hj_le _
    have hcast : ((k : ℝ≥0∞) / 2 ^ n) = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by simp
    have hcast2 : (z : ℝ≥0∞) + (1 / 2 ^ n : ℝ≥0∞) = ((z + 1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by simp
    rw [hcast, hcast2]
    exact ENNReal.coe_le_coe.mpr hle_real
  have hinf_ge : (z : ℝ≥0∞) ≤ ⨅ n : ℕ, ((dyadicExceedIdx T u n N : ℝ≥0∞) / 2 ^ n) :=
    le_iInf hlower
  have hinf_ne_top : (⨅ n : ℕ, ((dyadicExceedIdx T u n N : ℝ≥0∞) / 2 ^ n)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) ((iInf_le _ 0).trans (hupper 0))
  have hle_z : historyTiming T u N ≤ z := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hpow : ∃ n : ℕ, (1 / 2 : ℝ≥0) ^ n < ε :=
      exists_pow_lt_of_lt_one hε (by norm_num)
    obtain ⟨n, hn⟩ := hpow
    have hle1 : ⨅ m : ℕ, ((dyadicExceedIdx T u m N : ℝ≥0∞) / 2 ^ m) ≤
        (z : ℝ≥0∞) + (1 / 2 ^ n : ℝ≥0∞) :=
      (iInf_le _ n).trans (hupper n)
    have hle2 : historyTiming T u N ≤ z + 1 / 2 ^ n := by
      rw [historyTiming, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hinf_ne_top]
      simpa using hle1
    exact hle2.trans (add_le_add_right (by simpa [one_div, inv_pow] using hn.le) z)
  have hge_z : z ≤ historyTiming T u N := by
    rw [historyTiming, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hinf_ne_top]
    exact hinf_ge
  exact le_antisymm hle_z hge_z

private def historyHaircutSeq (T r ℓ s i : ℝ≥0) :
    ℕ → Set.Iic T → (Set.Iic T → ℕ) → ℝ≥0
  | 0 => fun u N ↦ r * historyTiming T u N
  | k + 1 => fun u N ↦
    let v := s + k * i
    if hvt : v ≤ T then
      if u.1 < v then historyHaircutSeq T r ℓ s i k u N
      else if u.1 = v ∨ N u = N ⟨v, mem_Iic.2 hvt⟩ then
        min (historyHaircutSeq T r ℓ s i k ⟨v, mem_Iic.2 hvt⟩ N) ℓ + r * (u.1 - v)
      else r * historyTiming T u N
    else historyHaircutSeq T r ℓ s i k u N

private lemma measurable_historyHaircutSeq (T r ℓ s i : ℝ≥0) (k : ℕ) (u : Set.Iic T) :
    Measurable (historyHaircutSeq T r ℓ s i k u) := by
  induction k generalizing u with
  | zero => exact (measurable_historyTiming T u).const_mul r
  | succ k ih =>
    simp only [historyHaircutSeq]
    by_cases hvt : s + k * i ≤ T
    · simp only [hvt, ↓reduceDIte]
      by_cases hlt : u.1 < s + k * i
      · simp only [hlt, ↓reduceIte]; exact ih u
      · simp only [hlt, ↓reduceIte]
        let vIic : Set.Iic T := ⟨s + k * i, mem_Iic.2 hvt⟩
        by_cases heq : u.1 = s + k * i
        · simp only [heq, true_or, ↓reduceIte]
          exact (((ih vIic).min measurable_const).add_const _)
        · simp only [heq, false_or]
          refine Measurable.ite ?_
            (((ih vIic).min measurable_const).add_const _)
            ((measurable_historyTiming T u).const_mul r)
          exact measurableSet_eq_fun (measurable_pi_apply u) (measurable_pi_apply vIic)
    · simp only [hvt, ↓reduceDIte]; exact ih u

private lemma haircutSeq_eq_historyHaircutSeq {Ω : Type*} {X : ℕ → Ω → ℝ≥0} {ω : Ω}
    (hω : Tendsto (fun n ↦ arrival X n ω) atTop atTop) (T r ℓ s i : ℝ≥0) (k : ℕ)
    (u : Set.Iic T) :
    haircutSeq r X (regularHaircut ℓ s i) k u.1 ω =
      historyHaircutSeq T r ℓ s i k u (fun w : Set.Iic T ↦ renewalCountNat X w.1 ω) := by
  induction k generalizing u with
  | zero =>
    rw [haircutSeq_zero, growingProcess_apply]
    dsimp only [historyHaircutSeq]
    rw [historyTiming_eq_timingProcess hω u]
  | succ k ih =>
    rw [haircutSeq_succ, regularHaircut_apply]
    simp only [historyHaircutSeq]
    by_cases hvt : s + k * i ≤ T
    · simp only [hvt, ↓reduceDIte]
      by_cases hlt : u.1 < s + k * i
      · simp only [hlt, ↓reduceIte, applyHaircut_of_lt hlt]; exact ih u
      · simp only [hlt, ↓reduceIte]
        have hle : s + k * i ≤ u.1 := not_lt.mp hlt
        by_cases heq : u.1 = s + k * i
        · simp only [heq, true_or, ↓reduceIte, tsub_self, mul_zero, add_zero,
            applyHaircut_at_time]
          exact congrArg (min · ℓ) (ih ⟨s + k * i, mem_Iic.2 hvt⟩)
        · simp only [heq, false_or]
          rw [applyHaircut_eq_on_Ici hle (renewalExcess_pos hω (s + k * i))]
          have hiff : u.1 - (s + k * i) < renewalExcess X (s + k * i) ω ↔
              renewalCountNat X u.1 ω = renewalCountNat X (s + k * i) ω := by
            set m := renewalCountNat X (s + k * i) ω
            have hm_le : arrival X m ω ≤ s + k * i := arrival_renewalCountNat_le hω (s + k * i)
            have h1 : u.1 - (s + k * i) < renewalExcess X (s + k * i) ω ↔
                u.1 < arrival X (m + 1) ω := by
              rw [← add_renewalExcess hω (s + k * i)]
              constructor
              · intro h
                have h2 := add_lt_add_right h (s + k * i)
                rwa [add_tsub_cancel_of_le hle] at h2
              · intro h
                rw [tsub_lt_iff_left hle]
                exact h
            rw [h1, renewalCountNat_eq_iff hω]
            exact ⟨fun h ↦ ⟨hm_le.trans hle, h⟩, fun h ↦ h.2⟩
          by_cases hex : u.1 - (s + k * i) < renewalExcess X (s + k * i) ω
          · simp only [hex, hiff.mp hex, ↓reduceIte, ih ⟨s + k * i, mem_Iic.2 hvt⟩]
          · have hne : renewalCountNat X u.1 ω ≠ renewalCountNat X (s + k * i) ω :=
              hiff.not.mp hex
            simp only [hex, hne, ↓reduceIte]
            have htp := timingProcess_add_eq_renewalRestart hω (s + k * i) (u.1 - (s + k * i))
            rw [add_tsub_cancel_of_le hle,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hex)] at htp
            rw [← htp, historyTiming_eq_timingProcess hω u]
    · simp only [hvt, ↓reduceDIte, applyHaircut_of_lt (u.2.trans_lt (not_le.mp hvt))]
      exact ih u

end HistoryMeasurability

section RegularHaircuts

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ≥0} {lam : ℝ}

private def combineRestart (p : ℝ × (ℕ → ℝ≥0)) : ℕ → ℝ≥0
  | 0 => p.1.toNNReal
  | k + 1 => p.2 k

private lemma measurable_combineRestart : Measurable combineRestart := by
  refine Measurable.of_eval fun k ↦ ?_
  cases k with
  | zero => exact measurable_real_toNNReal.comp measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

omit [MeasurableSpace Ω] in
private lemma combineRestart_renewalExcess_unusedTail (t : ℝ≥0) (ω : Ω) :
    combineRestart ((renewalExcess X t ω : ℝ), renewalUnusedTail X t ω) =
      fun k ↦ renewalRestart X t k ω := by
  funext k
  cases k with
  | zero => simp [combineRestart, renewalRestart_zero]
  | succ k =>
    simp only [combineRestart, renewalUnusedTail_apply, renewalRestart_succ]
    rw [Nat.add_right_comm]

lemma indepFun_renewalRestart_of_ae_history {α : Type*} [MeasurableSpace α]
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    (t : ℝ≥0) {F : Ω → α} {φ : (Set.Iic t → ℕ) → α} (hφ : Measurable φ)
    (hF : F =ᵐ[P] fun ω ↦ φ (fun w : Set.Iic t ↦ renewalCountNat X w.1 ω)) :
    IndepFun F (fun ω k ↦ renewalRestart X t k ω) P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lamNN) P := hlaw
  have h0 := indepFun_renewalExcess_renewalUnusedTail_history_of_expMeasure hX hindep hlawNN t
  have hind := h0.symm.comp hφ measurable_combineRestart
  have hR : (combineRestart ∘ fun ω ↦ ((renewalExcess X t ω : ℝ), renewalUnusedTail X t ω)) =
      fun ω k ↦ renewalRestart X t k ω := by
    funext ω; exact combineRestart_renewalExcess_unusedTail t ω
  rw [hR] at hind
  exact hind.congr hF.symm EventuallyEq.rfl

private def futurePathMap (r : ℝ≥0) (p : ℝ≥0 × (ℕ → ℝ≥0)) (δ : ℝ≥0) : ℝ :=
  if δ < p.2 0 then (p.1 : ℝ) + r * δ
  else (r : ℝ) * (timingProcess (fun k (_ : Unit) ↦ p.2 k) δ () : ℝ)

private lemma measurable_futurePathMap (r : ℝ≥0) : Measurable (futurePathMap r) := by
  refine measurable_pi_iff.2 fun δ ↦ ?_
  have hcond : MeasurableSet {p : ℝ≥0 × (ℕ → ℝ≥0) | δ < p.2 0} :=
    measurableSet_lt measurable_const ((measurable_pi_apply 0).comp measurable_snd)
  have h1 : Measurable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦ (p.1 : ℝ) + r * δ) :=
    measurable_coe_nnreal_real.comp measurable_fst |>.add_const _
  have h2 : Measurable (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
      (r : ℝ) * (timingProcess (fun k (_ : Unit) ↦ p.2 k) δ () : ℝ)) := by
    have htp : (fun p : ℝ≥0 × (ℕ → ℝ≥0) ↦
        (r : ℝ) * (timingProcess (fun k (_ : Unit) ↦ p.2 k) δ () : ℝ)) =
        fun p ↦ (r : ℝ) *
          (timingProcess (fun k (q : ℝ≥0 × (ℕ → ℝ≥0)) ↦ q.2 k) δ p : ℝ) := by
      funext p; simp [timingProcess_def, arrival_def]
    rw [htp]
    exact ((measurable_timingProcess (fun k ↦ (measurable_pi_apply k).comp measurable_snd) δ
      ).coe_nnreal_real).const_mul _
  exact Measurable.ite hcond h1 h2

private lemma identDistrib_applyHaircut_future_of_identDistrib
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s u : ℝ≥0} {H : ℝ≥0 → Ω → ℝ≥0} (hH : ∀ t, Measurable (H t))
    (hH_ind : IndepFun (fun ω ↦ min (H s ω) ℓ) (fun ω k ↦ renewalRestart X s k ω) P)
    (hH_id : IdentDistrib (fun ω ↦ min (H s ω) ℓ) (growingProcess r X u) P P) :
    IdentDistrib
      (fun ω (δ : ℝ≥0) ↦ (applyHaircut r X ℓ s H (s + δ) ω : ℝ))
      (fun ω (δ : ℝ≥0) ↦ (growingProcess r X (u + δ) ω : ℝ)) P P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lamNN) P := hlaw
  have hae_nonexp := ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN
  have hu_ae : growingProcess r X u =ᵐ[P]
      fun ω ↦ r * historyTiming u ⟨u, le_rfl⟩ (fun w ↦ renewalCountNat X w.1 ω) := by
    filter_upwards [hae_nonexp] with ω hω
    rw [growingProcess_apply, historyTiming_eq_timingProcess hω ⟨u, le_rfl⟩]
  have hu_ind : IndepFun (growingProcess r X u) (fun ω k ↦ renewalRestart X u k ω) P :=
    indepFun_renewalRestart_of_ae_history hX hindep hlaw u
      ((measurable_historyTiming u ⟨u, le_rfl⟩).const_mul r) hu_ae
  have hrest_s := identDistrib_renewalRestart_of_expMeasure hX hindep hlawNN s
  have hrest_u := identDistrib_renewalRestart_of_expMeasure hX hindep hlawNN u
  have hpair_id :
      IdentDistrib
        (fun ω ↦ (min (H s ω) ℓ, fun k ↦ renewalRestart X s k ω))
        (fun ω ↦ (growingProcess r X u ω, fun k ↦ renewalRestart X u k ω)) P P :=
    hH_id.prodMk (hrest_s.trans hrest_u.symm) hH_ind hu_ind
  have hmap_id := hpair_id.comp (measurable_futurePathMap r)
  have hL_meas : Measurable
      (fun ω (δ : ℝ≥0) ↦ (applyHaircut r X ℓ s H (s + δ) ω : ℝ)) :=
    measurable_pi_iff.2 fun δ ↦ (measurable_applyHaircut r ℓ s hX hH (s + δ)).coe_nnreal_real
  have hR_meas : Measurable
      (fun ω (δ : ℝ≥0) ↦ (growingProcess r X (u + δ) ω : ℝ)) :=
    measurable_pi_iff.2 fun δ ↦ (measurable_growingProcess r hX (u + δ)).coe_nnreal_real
  have hL_ae :
      (fun ω (δ : ℝ≥0) ↦ (applyHaircut r X ℓ s H (s + δ) ω : ℝ)) =ᵐ[P]
        (futurePathMap r ∘ fun ω ↦ (min (H s ω) ℓ, fun k ↦ renewalRestart X s k ω)) := by
    filter_upwards [hae_nonexp] with ω hω
    funext δ
    simp only [Function.comp_apply, futurePathMap]
    have hex_pos : 0 < renewalExcess X s ω := renewalExcess_pos hω s
    rcases eq_or_ne δ 0 with rfl | hδ
    · rw [add_zero, applyHaircut_at_time, renewalRestart_zero,
        ite_eq_left_iff.mpr (fun h ↦ absurd hex_pos h), NNReal.coe_zero, mul_zero, add_zero]
    · rw [applyHaircut_eq_on_Ici le_self_add hex_pos, add_tsub_cancel_left, renewalRestart_zero]
      split_ifs with hlt
      · simp
      · have htp : timingProcess (fun k (_ : Unit) ↦ renewalRestart X s k ω) δ () =
            timingProcess (renewalRestart X s) δ ω := by
          simp [timingProcess_def, arrival_def]
        rw [htp, NNReal.coe_mul]
  have hR_ae :
      (futurePathMap r ∘ fun ω ↦ (growingProcess r X u ω, fun k ↦ renewalRestart X u k ω)) =ᵐ[P]
        (fun ω (δ : ℝ≥0) ↦ (growingProcess r X (u + δ) ω : ℝ)) := by
    filter_upwards [hae_nonexp] with ω hω
    funext δ
    simp only [Function.comp_apply, futurePathMap, growingProcess_apply, renewalRestart_zero]
    rw [timingProcess_add_eq_renewalRestart hω u δ]
    split_ifs with hlt
    · simp [mul_add]
    · have htp : timingProcess (fun k (_ : Unit) ↦ renewalRestart X u k ω) δ () =
          timingProcess (renewalRestart X u) δ ω := by
        simp [timingProcess_def, arrival_def]
      rw [htp, NNReal.coe_mul]
  exact (IdentDistrib.of_ae_eq hL_meas.aemeasurable hL_ae).trans
    (hmap_id.trans (IdentDistrib.of_ae_eq (measurable_futurePathMap r |>.comp
      ((measurable_growingProcess r hX u).prodMk
        (Measurable.of_eval fun k ↦ measurable_renewalRestart hX u k))).aemeasurable hR_ae))

/-- For `0 < r` and `ℓ ≤ r * s`, the post-haircut process `((ℓ, s).G_{s + δ})_{δ ≥ 0}` has the
same process law as `(G_{ℓ/r + δ})_{δ ≥ 0}`. -/
theorem identDistrib_applyHaircut_growingProcess_future
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s : ℝ≥0} (hr : 0 < r) (hle : ℓ ≤ r * s) :
    IdentDistrib
      (fun ω (δ : ℝ≥0) ↦ (applyHaircut r X ℓ s (growingProcess r X) (s + δ) ω : ℝ))
      (fun ω (δ : ℝ≥0) ↦ (growingProcess r X (ℓ / r + δ) ω : ℝ)) P P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lamNN) P := hlaw
  have hae_nonexp := ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN
  have hs_ae : (fun ω ↦ min (growingProcess r X s ω) ℓ) =ᵐ[P]
      fun ω ↦ min (r * historyTiming s ⟨s, mem_Iic.2 le_rfl⟩
        (fun w ↦ renewalCountNat X w.1 ω)) ℓ := by
    filter_upwards [hae_nonexp] with ω hω
    rw [growingProcess_apply, historyTiming_eq_timingProcess hω ⟨s, mem_Iic.2 le_rfl⟩]
  have hind : IndepFun (fun ω ↦ min (growingProcess r X s ω) ℓ)
      (fun ω k ↦ renewalRestart X s k ω) P :=
    indepFun_renewalRestart_of_ae_history hX hindep hlaw s
      (((measurable_historyTiming s ⟨s, mem_Iic.2 le_rfl⟩).const_mul r).min measurable_const)
      hs_ae
  have hid_real := identDistrib_applyHaircut_growingProcess_at_time hr hle hX hindep hlaw
  have hid_nnreal :
      IdentDistrib (fun ω ↦ min (growingProcess r X s ω) ℓ) (growingProcess r X (ℓ / r)) P P := by
    have hcomp := hid_real.comp measurable_real_toNNReal
    have hL : (Real.toNNReal ∘ fun ω ↦ (applyHaircut r X ℓ s (growingProcess r X) s ω : ℝ)) =
        fun ω ↦ min (growingProcess r X s ω) ℓ := by
      funext ω; rw [Function.comp_apply, applyHaircut_at_time, Real.toNNReal_coe]
    have hR : (Real.toNNReal ∘ fun ω ↦ (growingProcess r X (ℓ / r) ω : ℝ)) =
        fun ω ↦ growingProcess r X (ℓ / r) ω := by
      funext ω; rw [Function.comp_apply, Real.toNNReal_coe]
    rwa [hL, hR] at hcomp
  exact identDistrib_applyHaircut_future_of_identDistrib hX hindep hlaw
    (measurable_growingProcess r hX) hind hid_nnreal

private lemma identDistrib_haircutSeq_future_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i : ℝ≥0} (hr : 0 < r) (hle : ℓ ≤ r * s) (n : ℕ) :
    IdentDistrib
      (fun ω (δ : ℝ≥0) ↦
        (haircutSeq r X (regularHaircut ℓ s i) (n + 1) (s + n * i + δ) ω : ℝ))
      (fun ω (δ : ℝ≥0) ↦ (growingProcess r X (ℓ / r + δ) ω : ℝ)) P P := by
  have hlam : 0 < lam := pos_of_hasLaw_expMeasure (hlaw 0)
  let lamNN : ℝ≥0 := ⟨lam, hlam.le⟩
  have hlawNN : ∀ k, HasLaw (fun ω ↦ (X k ω : ℝ)) (expMeasure lamNN) P := hlaw
  have hae_nonexp := ae_tendsto_arrival_atTop_of_expMeasure hindep hlawNN
  have step : ∀ k : ℕ,
      IdentDistrib
        (fun ω ↦ min (haircutSeq r X (regularHaircut ℓ s i) k (s + k * i) ω) ℓ)
        (growingProcess r X (ℓ / r)) P P ∧
      IdentDistrib
        (fun ω (δ : ℝ≥0) ↦
          (haircutSeq r X (regularHaircut ℓ s i) (k + 1) (s + k * i + δ) ω : ℝ))
        (fun ω (δ : ℝ≥0) ↦ (growingProcess r X (ℓ / r + δ) ω : ℝ)) P P := by
    intro k
    induction k with
    | zero =>
      have hid0_real := identDistrib_applyHaircut_growingProcess_at_time hr hle hX hindep hlaw
      have hid0 :
          IdentDistrib
            (fun ω ↦ min (haircutSeq r X (regularHaircut ℓ s i) 0 s ω) ℓ)
            (growingProcess r X (ℓ / r)) P P := by
        have hcomp := hid0_real.comp measurable_real_toNNReal
        have hL :
            (Real.toNNReal ∘ fun ω ↦ (applyHaircut r X ℓ s (growingProcess r X) s ω : ℝ)) =
            fun ω ↦ min (haircutSeq r X (regularHaircut ℓ s i) 0 s ω) ℓ := by
          funext ω
          rw [Function.comp_apply, applyHaircut_at_time, Real.toNNReal_coe, haircutSeq_zero]
        have hR : (Real.toNNReal ∘ fun ω ↦ (growingProcess r X (ℓ / r) ω : ℝ)) =
            fun ω ↦ growingProcess r X (ℓ / r) ω := by
          funext ω; rw [Function.comp_apply, Real.toNNReal_coe]
        rwa [hL, hR] at hcomp
      have h0_ae :
          (fun ω ↦ min (haircutSeq r X (regularHaircut ℓ s i) 0 s ω) ℓ) =ᵐ[P]
            fun ω ↦ min (historyHaircutSeq s r ℓ s i 0
              ⟨s, mem_Iic.2 le_rfl⟩ (fun w ↦ renewalCountNat X w.1 ω)) ℓ := by
        filter_upwards [hae_nonexp] with ω hω
        rw [haircutSeq_eq_historyHaircutSeq hω s r ℓ s i 0 ⟨s, mem_Iic.2 le_rfl⟩]
      have hind0 :
          IndepFun (fun ω ↦ min (haircutSeq r X (regularHaircut ℓ s i) 0 s ω) ℓ)
            (fun ω k ↦ renewalRestart X s k ω) P :=
        indepFun_renewalRestart_of_ae_history hX hindep hlaw s
          ((measurable_historyHaircutSeq s r ℓ s i 0 ⟨s, mem_Iic.2 le_rfl⟩).min
            measurable_const)
          h0_ae
      have hfut0 := identDistrib_applyHaircut_future_of_identDistrib hX hindep hlaw
        (measurable_haircutSeq r hX (regularHaircut ℓ s i) 0) hind0 hid0
      rw [Nat.cast_zero, zero_mul, add_zero]
      refine ⟨hid0, ?_⟩
      rw [haircutSeq_succ, regularHaircut_apply, Nat.cast_zero, zero_mul, add_zero]
      exact hfut0
    | succ k ih =>
      have hsucc_time : s + k * i + i = s + (k + 1) * i := by
        rw [add_mul, one_mul, add_assoc]
      have hmin_ell : Measurable (fun x : ℝ ↦ min x (ℓ : ℝ)) :=
        measurable_id.min measurable_const
      have heval_i := (ih.2.comp (measurable_pi_apply i)).comp hmin_ell
      have hmin_at_i :
          IdentDistrib
            (fun ω ↦ min
              (haircutSeq r X (regularHaircut ℓ s i) (k + 1) (s + (k + 1) * i) ω) ℓ)
            (growingProcess r X (ℓ / r)) P P := by
        have hL_eq :
            ((fun x : ℝ ↦ min x (ℓ : ℝ)) ∘ ((fun f : ℝ≥0 → ℝ ↦ f i) ∘
              fun ω δ ↦ (haircutSeq r X (regularHaircut ℓ s i) (k + 1)
                (s + ↑k * i + δ) ω : ℝ))) =
            fun ω ↦ ((min (haircutSeq r X (regularHaircut ℓ s i) (k + 1)
              (s + (k + 1) * i) ω) ℓ : ℝ≥0) : ℝ) := by
          funext ω
          simp only [Function.comp_apply, hsucc_time, NNReal.coe_min]
        have hR_eq :
            ((fun x : ℝ ↦ min x (ℓ : ℝ)) ∘ ((fun f : ℝ≥0 → ℝ ↦ f i) ∘
              fun ω δ ↦ (growingProcess r X (ℓ / r + δ) ω : ℝ))) =
            fun ω ↦ (applyHaircut r X ℓ (ℓ / r + i) (growingProcess r X)
              (ℓ / r + i) ω : ℝ) := by
          funext ω
          simp only [Function.comp_apply, applyHaircut_at_time, NNReal.coe_min]
        have heval_i' :
            IdentDistrib
              (fun ω ↦ ((min (haircutSeq r X (regularHaircut ℓ s i) (k + 1)
                (s + (k + 1) * i) ω) ℓ : ℝ≥0) : ℝ))
              (fun ω ↦ (applyHaircut r X ℓ (ℓ / r + i) (growingProcess r X)
                (ℓ / r + i) ω : ℝ)) P P := by
          rwa [hL_eq, hR_eq] at heval_i
        have hle_i : ℓ ≤ r * (ℓ / r + i) := by
          calc ℓ = r * (ℓ / r) := (mul_div_cancel₀ ℓ hr.ne').symm
            _ ≤ r * (ℓ / r + i) := mul_le_mul_of_nonneg_left le_self_add zero_le
        have hprop3 := identDistrib_applyHaircut_growingProcess_at_time hr hle_i hX hindep hlaw
        have hcomb := heval_i'.trans hprop3
        have hcomp := hcomb.comp measurable_real_toNNReal
        have hL_nn : (Real.toNNReal ∘ fun ω ↦
            ((min (haircutSeq r X (regularHaircut ℓ s i) (k + 1)
              (s + (k + 1) * i) ω) ℓ : ℝ≥0) : ℝ)) =
            fun ω ↦ min (haircutSeq r X (regularHaircut ℓ s i) (k + 1)
              (s + (k + 1) * i) ω) ℓ := by
          funext ω; rw [Function.comp_apply, Real.toNNReal_coe]
        have hR_nn : (Real.toNNReal ∘ fun ω ↦ (growingProcess r X (ℓ / r) ω : ℝ)) =
            fun ω ↦ growingProcess r X (ℓ / r) ω := by
          funext ω; rw [Function.comp_apply, Real.toNNReal_coe]
        rwa [hL_nn, hR_nn] at hcomp
      have hk1_ae :
          (fun ω ↦ min
            (haircutSeq r X (regularHaircut ℓ s i) (k + 1) (s + (k + 1) * i) ω) ℓ) =ᵐ[P]
            fun ω ↦ min (historyHaircutSeq (s + (k + 1) * i) r ℓ s i (k + 1)
              ⟨s + (k + 1) * i, mem_Iic.2 le_rfl⟩
              (fun w ↦ renewalCountNat X w.1 ω)) ℓ := by
        filter_upwards [hae_nonexp] with ω hω
        rw [haircutSeq_eq_historyHaircutSeq hω (s + (k + 1) * i) r ℓ s i (k + 1)
          ⟨s + (k + 1) * i, mem_Iic.2 le_rfl⟩]
      have hind_k1 :
          IndepFun
            (fun ω ↦ min
              (haircutSeq r X (regularHaircut ℓ s i) (k + 1) (s + (k + 1) * i) ω) ℓ)
            (fun ω j ↦ renewalRestart X (s + (k + 1) * i) j ω) P :=
        indepFun_renewalRestart_of_ae_history hX hindep hlaw (s + (k + 1) * i)
          ((measurable_historyHaircutSeq (s + (k + 1) * i) r ℓ s i (k + 1)
            ⟨s + (k + 1) * i, mem_Iic.2 le_rfl⟩).min measurable_const)
          hk1_ae
      have hfut_k1 := identDistrib_applyHaircut_future_of_identDistrib hX hindep hlaw
        (measurable_haircutSeq r hX (regularHaircut ℓ s i) (k + 1)) hind_k1 hmin_at_i
      rw [Nat.cast_add, Nat.cast_one]
      refine ⟨hmin_at_i, ?_⟩
      rw [haircutSeq_succ, regularHaircut_apply, Nat.cast_add, Nat.cast_one]
      exact hfut_k1
  exact (step n).2

omit [IsProbabilityMeasure P] in
/-- Before the first haircut (`t < s`), the regular haircut process agrees with the growing
process and therefore has the same marginal distribution. -/
theorem identDistrib_haircutProcess_of_lt
    (hX : ∀ n, Measurable (X n)) {r ℓ s i t : ℝ≥0} (ht : t < s) :
    IdentDistrib
      (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ))
      (fun ω ↦ (growingProcess r X t ω : ℝ)) P P := by
  have heq : (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ)) =
      fun ω ↦ (growingProcess r X t ω : ℝ) := by
    funext ω; rw [haircutProcess_eq_growing_of_lt ht ω]
  rw [heq]
  exact IdentDistrib.refl (measurable_growingProcess r hX t).coe_nnreal_real.aemeasurable

/-- For a regular haircut sequence `(ℓ, s + k i)_{k ∈ ℕ}` with `r > 0`, `i > 0`, and `ℓ ≤ r * s`,
the slice of the haircut process on `[s + n i, s + (n + 1) i)` (for every `n : ℕ`, including
`n = 0`) has the exact same process law on `Set.Ico 0 i → ℝ` as `(G_{ℓ/r + δ})_{δ ∈ [0, i)}`. -/
theorem identDistrib_haircutProcess_slice_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i : ℝ≥0} (hr : 0 < r) (hi : 0 < i) (hle : ℓ ≤ r * s) (n : ℕ) :
    IdentDistrib
      (fun ω (δ : Set.Ico 0 i) ↦
        (haircutProcess r X (regularHaircut ℓ s i) (s + n * i + δ.1) ω : ℝ))
      (fun ω (δ : Set.Ico 0 i) ↦ (growingProcess r X (ℓ / r + δ.1) ω : ℝ)) P P := by
  have hfut := identDistrib_haircutSeq_future_of_expMeasure hX hindep hlaw hr hle (i := i) n
  have hres_meas : Measurable (fun (f : ℝ≥0 → ℝ) (δ : Set.Ico 0 i) ↦ f δ.1) :=
    measurable_pi_iff.2 fun δ ↦ measurable_pi_apply δ.1
  have hcomp := hfut.comp hres_meas
  have hL' : ((fun (f : ℝ≥0 → ℝ) (δ : Set.Ico 0 i) ↦ f δ.1) ∘
      fun ω (δ : ℝ≥0) ↦
        (haircutSeq r X (regularHaircut ℓ s i) (n + 1) (s + n * i + δ) ω : ℝ)) =
      fun ω (δ : Set.Ico 0 i) ↦
        (haircutProcess r X (regularHaircut ℓ s i) (s + n * i + δ.1) ω : ℝ) := by
    funext ω δ
    have hmem : s + n * i + δ.1 ∈ Ico (s + n * i) (s + (n + 1) * i) := by
      refine ⟨le_self_add, ?_⟩
      rw [add_mul, one_mul, add_assoc]
      exact add_lt_add_right (add_lt_add_right δ.2.2 _) s
    exact congrArg NNReal.toReal (haircutProcess_eq_of_regular hi n hmem ω).symm
  have hR' : ((fun (f : ℝ≥0 → ℝ) (δ : Set.Ico 0 i) ↦ f δ.1) ∘
      fun ω (δ : ℝ≥0) ↦ (growingProcess r X (ℓ / r + δ) ω : ℝ)) =
      fun ω (δ : Set.Ico 0 i) ↦ (growingProcess r X (ℓ / r + δ.1) ω : ℝ) :=
    rfl
  rwa [hL', hR'] at hcomp

/-- For every `t ∈ [s + n i, s + (n + 1) i)`, `H_t` has the same marginal distribution as
`G_{ℓ/r + (t - (s + n i))}`. -/
theorem identDistrib_haircutProcess_of_expMeasure
    (hX : ∀ n, Measurable (X n)) (hindep : iIndepFun X P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (X n ω : ℝ)) (expMeasure lam) P)
    {r ℓ s i : ℝ≥0} (hr : 0 < r) (hi : 0 < i) (hle : ℓ ≤ r * s) (n : ℕ)
    {t : ℝ≥0} (ht : t ∈ Set.Ico (s + n * i) (s + (n + 1) * i)) :
    IdentDistrib
      (fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ))
      (fun ω ↦ (growingProcess r X (ℓ / r + (t - (s + n * i))) ω : ℝ)) P P := by
  have hδ_lt : t - (s + n * i) < i := by
    rw [tsub_lt_iff_left ht.1, add_comm]
    have ht2 := ht.2
    rwa [add_mul, one_mul, ← add_assoc, add_comm (s + (n : ℝ≥0) * i) i] at ht2
  let δ : Set.Ico 0 i := ⟨t - (s + n * i), zero_le, hδ_lt⟩
  have hslice := (identDistrib_haircutProcess_slice_of_expMeasure
    hX hindep hlaw hr hi hle n).comp (measurable_pi_apply δ)
  have hadd : s + n * i + δ.1 = t := add_tsub_cancel_of_le ht.1
  have hL : ((fun f : Set.Ico 0 i → ℝ ↦ f δ) ∘
      fun ω (δ : Set.Ico 0 i) ↦
        (haircutProcess r X (regularHaircut ℓ s i) (s + n * i + δ.1) ω : ℝ)) =
      fun ω ↦ (haircutProcess r X (regularHaircut ℓ s i) t ω : ℝ) := by
    funext ω
    simp only [Function.comp_apply, δ, hadd]
  have hR : ((fun f : Set.Ico 0 i → ℝ ↦ f δ) ∘
      fun ω (δ : Set.Ico 0 i) ↦ (growingProcess r X (ℓ / r + δ.1) ω : ℝ)) =
      fun ω ↦ (growingProcess r X (ℓ / r + (t - (s + n * i))) ω : ℝ) :=
    rfl
  rwa [hL, hR] at hslice

end RegularHaircuts

end Haircuts

end Papers.arxiv_2412_14066

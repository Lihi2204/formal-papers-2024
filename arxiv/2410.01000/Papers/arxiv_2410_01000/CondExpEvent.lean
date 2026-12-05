module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Adenyo, Mireille E. Schnitzer,
   David Berger, Jason R. Guertin, Bernard Candas, and Denis Talbot, "Longitudinal efficient
   adjustment sets for time-varying treatment effect estimation in nonparametric causal
   graphical models" (arXiv metadata title: "Efficient adjustment sets for time-dependent
   treatment effect estimation in nonparametric causal graphical model"), arXiv:2410.01000v2,
   https://arxiv.org/abs/2410.01000. Original paper copyright (c) 2025 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BayesianNetwork

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Event-Restricted Conditional Expectations and Conditional-Independence Invariance

Measure-theoretic foundations for longitudinal causal adjustment sets on arbitrary probability
spaces `(Ω, mΩ, P)` under standard Lean axioms: Radon–Nikodym conditional expectation restricted
to a measurable event (`condExpOnEvent`) and drop-information invariance under sub-$\sigma$-algebra
conditional independence (`SubsigmaCondIndep`).

## Main declarations

- `Papers.«arxiv-2410.01000».condExpOnEvent`
- `Papers.«arxiv-2410.01000».stronglyMeasurable_condExpOnEvent`
- `Papers.«arxiv-2410.01000».condExp_indicator_one_mul_condExpOnEvent`
- `Papers.«arxiv-2410.01000».integrable_indicator_condExpOnEvent`
- `Papers.«arxiv-2410.01000».setIntegral_inter_condExpOnEvent`
- `Papers.«arxiv-2410.01000».condExp_indicator_condExpOnEvent`
- `Papers.«arxiv-2410.01000».integral_indicator_mul_condExpOnEvent`
- `Papers.«arxiv-2410.01000».condExp_ae_eq_of_subsigmaCondIndep`
- `Papers.«arxiv-2410.01000».indicator_condExpOnEvent_ae_eq_indicator_condExp`
- `Papers.«arxiv-2410.01000».mul_condExpOnEvent_ae_eq_of_subsigmaCondIndep`
- `Papers.«arxiv-2410.01000».condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep`
- `Papers.«arxiv-2410.01000».condExpOnEvent_ae_eq_of_subsigmaCondIndep`

## Source correspondence

`Main.tex` (`arXiv:2410.01000v2`), Sections 2–4 and Appendix:
- Section 2 (`\label{dfn1}`, `\label{eq:id1}`) and Section 3 (`\label{dfn2}`, `\label{eq:id2}`):
  event-restricted iterated conditional expectations `condExpOnEvent` and conditional-independence
  simplification `condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep`.
-/

public section

namespace Papers.arxiv_2410_01000

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators ENNReal ProbabilityTheory Topology

/-- Conditional expectation of `f` given a sub-$\sigma$-algebra `m` and an event `E`, defined on
all of `Ω` as the `m`-measurable Radon–Nikodym ratio
`P[E.indicator f | m] / P[E.indicator (fun _ ↦ 1) | m]`. -/
noncomputable def condExpOnEvent {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) (E : Set Ω) (f : Ω → ℝ) : Ω → ℝ :=
  P[E.indicator f | m] / P[E.indicator (fun _ ↦ (1 : ℝ)) | m]

lemma condExpOnEvent_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) (E : Set Ω) (f : Ω → ℝ) :
    condExpOnEvent P m E f =
      P[E.indicator f | m] / P[E.indicator (fun _ ↦ (1 : ℝ)) | m] := by rfl

@[simp, grind =]
lemma condExpOnEvent_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) (E : Set Ω) (f : Ω → ℝ) (ω : Ω) :
    condExpOnEvent P m E f ω =
      P[E.indicator f | m] ω / P[E.indicator (fun _ ↦ (1 : ℝ)) | m] ω := by rfl

@[simp]
lemma condExpOnEvent_empty {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) (f : Ω → ℝ) :
    condExpOnEvent P m ∅ f = 0 := by
  ext ω; simp

@[simp]
lemma condExpOnEvent_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) (E : Set Ω) :
    condExpOnEvent P m E 0 = 0 := by
  ext ω; simp

@[simp]
lemma condExpOnEvent_univ {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) (f : Ω → ℝ) :
    condExpOnEvent P m Set.univ f = P[f | m] := by
  ext ω; simp [condExp_const hm (1 : ℝ)]

/-- `condExpOnEvent P m E f` is strongly measurable with respect to `m`. -/
theorem stronglyMeasurable_condExpOnEvent {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) (E : Set Ω) (f : Ω → ℝ) :
    StronglyMeasurable[m] (condExpOnEvent P m E f) :=
  ((stronglyMeasurable_condExp (μ := P) (m := m)).measurable.div
    (stronglyMeasurable_condExp (μ := P) (m := m)).measurable).stronglyMeasurable

/-- `condExpOnEvent P m E f` is measurable with respect to `m`. -/
theorem measurable_condExpOnEvent {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (m : MeasurableSpace Ω) (E : Set Ω) (f : Ω → ℝ) :
    Measurable[m] (condExpOnEvent P m E f) :=
  (stronglyMeasurable_condExpOnEvent P m E f).measurable

/-- Almost-everywhere congruence on `E.indicator` for `condExpOnEvent`. -/
theorem condExpOnEvent_congr_ae_indicator {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (E : Set Ω) {f g : Ω → ℝ}
    (hfg : E.indicator f =ᵐ[P] E.indicator g) :
    condExpOnEvent P m E f =ᵐ[P] condExpOnEvent P m E g := by
  filter_upwards [condExp_congr_ae (m := m) hfg] with ω hω
  rw [condExpOnEvent_apply, condExpOnEvent_apply, hω]

/-- Almost-everywhere congruence for `condExpOnEvent`. -/
theorem condExpOnEvent_congr_ae {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (E : Set Ω) {f g : Ω → ℝ} (hfg : f =ᵐ[P] g) :
    condExpOnEvent P m E f =ᵐ[P] condExpOnEvent P m E g :=
  condExpOnEvent_congr_ae_indicator m E hfg.indicator

/-- Constant scalar multiplication pulls out of `condExpOnEvent` almost everywhere. -/
theorem condExpOnEvent_const_mul {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (E : Set Ω) (c : ℝ) (f : Ω → ℝ) :
    condExpOnEvent P m E (fun ω ↦ c * f ω) =ᵐ[P] fun ω ↦ c * condExpOnEvent P m E f ω := by
  have hind : E.indicator (fun ω ↦ c * f ω) = c • E.indicator f := by
    ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  rw [condExpOnEvent_def, hind]
  filter_upwards [condExp_smul c (E.indicator f) m] with ω hω
  simp only [Pi.div_apply, Pi.smul_apply, smul_eq_mul] at hω ⊢
  rw [hω, condExpOnEvent_apply, mul_div_assoc]

/-- Linearity of `condExpOnEvent` over addition for integrable restricted functions. -/
theorem condExpOnEvent_add {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (E : Set Ω) {f g : Ω → ℝ} (hf : Integrable (E.indicator f) P)
    (hg : Integrable (E.indicator g) P) :
    condExpOnEvent P m E (f + g) =ᵐ[P] condExpOnEvent P m E f + condExpOnEvent P m E g := by
  have hind : E.indicator (f + g) = E.indicator f + E.indicator g := E.indicator_add f g
  rw [condExpOnEvent_def, hind]
  filter_upwards [condExp_add hf hg m] with ω hω
  simp only [Pi.div_apply, Pi.add_apply] at hω ⊢
  rw [hω, condExpOnEvent_apply, condExpOnEvent_apply, add_div]

/-- Linearity of `condExpOnEvent` over subtraction for integrable restricted functions. -/
theorem condExpOnEvent_sub {Ω : Type*} (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (E : Set Ω) {f g : Ω → ℝ} (hf : Integrable (E.indicator f) P)
    (hg : Integrable (E.indicator g) P) :
    condExpOnEvent P m E (f - g) =ᵐ[P] condExpOnEvent P m E f - condExpOnEvent P m E g := by
  have hind : E.indicator (f - g) = E.indicator f - E.indicator g := E.indicator_sub f g
  rw [condExpOnEvent_def, hind]
  filter_upwards [condExp_sub hf hg m] with ω hω
  simp only [Pi.div_apply, Pi.sub_apply] at hω ⊢
  rw [hω, condExpOnEvent_apply, condExpOnEvent_apply, sub_div]

/-- An `m`-strongly measurable function evaluates under `condExpOnEvent` to itself wherever the
conditional probability of `E` given `m` is nonzero. -/
theorem condExpOnEvent_of_stronglyMeasurable {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E) {g : Ω → ℝ}
    (hg_meas : StronglyMeasurable[m] g) (hg_int : Integrable (E.indicator g) P)
    (hpos : ∀ᵐ ω ∂P, P[E.indicator (fun _ ↦ (1 : ℝ)) | m] ω ≠ 0) :
    condExpOnEvent P m E g =ᵐ[P] g := by
  have hprod : E.indicator g = g * E.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  have hpull : P[E.indicator g | m] =ᵐ[P] g * P[E.indicator (fun _ ↦ (1 : ℝ)) | m] := by
    rw [hprod]
    exact condExp_mul_of_stronglyMeasurable_left hg_meas (hprod ▸ hg_int)
      ((integrable_const 1).indicator hE)
  filter_upwards [hpull, hpos] with ω hω hne
  rw [condExpOnEvent_apply, hω, Pi.mul_apply, mul_div_cancel_right₀ _ hne]

private lemma condExp_indicator_eq_zero_ae_of_one {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {E : Set Ω} (hE : MeasurableSet E)
    {f : Ω → ℝ} (hf : Integrable (E.indicator f) P) :
    ∀ᵐ ω ∂P, P[E.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0 → P[E.indicator f | m] ω = 0 := by
  set v : Ω → ℝ := P[E.indicator (fun _ ↦ (1 : ℝ)) | m]
  let N : Set Ω := v ⁻¹' Set.Iic (0 : ℝ)
  have hN_m : MeasurableSet[m] N := stronglyMeasurable_condExp.measurable measurableSet_Iic
  have hv_nn : 0 ≤ᵐ[P] v :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  have hv_zero_N : v =ᵐ[P.restrict N] 0 := by
    filter_upwards [ae_restrict_of_ae hv_nn, ae_restrict_mem (hm _ hN_m)] with ω h1 h2
    exact le_antisymm h2 h1
  have hint_N : ∫ ω in N, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = 0 := by
    rw [← setIntegral_condExp hm ((integrable_const 1).indicator hE) hN_m,
      integral_congr_ae hv_zero_N]
    simp
  have hE_N : E.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P.restrict N] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      ((integrable_const 1).indicator hE).integrableOn).mp hint_N
  have hnotE : ∀ᵐ ω ∂P, ω ∈ N → ω ∉ E := by
    rw [← ae_restrict_iff' (hm _ hN_m)]
    filter_upwards [hE_N] with ω hω hmem
    simp [hmem] at hω
  have hae_mul : E.indicator f =ᵐ[P] Nᶜ.indicator (fun _ ↦ (1 : ℝ)) * E.indicator f := by
    filter_upwards [hnotE] with ω hω
    by_cases hN : ω ∈ N
    · simp [hN, hω hN]
    · simp [hN]
  have hsm_Nc : StronglyMeasurable[m] (Nᶜ.indicator fun _ ↦ (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hN_m.compl
  have hint_prod : Integrable (Nᶜ.indicator (fun _ ↦ (1 : ℝ)) * E.indicator f) P := by
    have heq : Nᶜ.indicator (fun _ ↦ (1 : ℝ)) * E.indicator f = Nᶜ.indicator (E.indicator f) := by
      ext ω; by_cases hω : ω ∈ Nᶜ <;> simp [hω]
    exact heq ▸ hf.indicator (hm _ hN_m.compl)
  have hpull : P[E.indicator f | m] =ᵐ[P]
      Nᶜ.indicator (fun _ ↦ (1 : ℝ)) * P[E.indicator f | m] :=
    (condExp_congr_ae hae_mul).trans
      (condExp_mul_of_stronglyMeasurable_left hsm_Nc hint_prod hf)
  filter_upwards [hpull] with ω hω hv0
  have hmemN : ω ∈ N := le_of_eq hv0
  simpa [hmemN] using hω

/-- Unconditional Radon–Nikodym cancellation
`P[1_E | m] * condExpOnEvent P m E f =ᵐ[P] P[1_E f | m]` on any finite measure space without
positivity assumptions. -/
theorem condExp_indicator_one_mul_condExpOnEvent {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {E : Set Ω} (hE : MeasurableSet E)
    {f : Ω → ℝ} (hf : Integrable (E.indicator f) P) :
    P[E.indicator (fun _ ↦ (1 : ℝ)) | m] * condExpOnEvent P m E f =ᵐ[P] P[E.indicator f | m] := by
  filter_upwards [condExp_indicator_eq_zero_ae_of_one hm hE hf] with ω hzero
  rw [Pi.mul_apply, condExpOnEvent_apply]
  by_cases hv : P[E.indicator (fun _ ↦ (1 : ℝ)) | m] ω = 0
  · rw [hv, zero_mul, hzero hv]
  · exact mul_div_cancel₀ _ hv

/-- Restricting `condExpOnEvent P m E f` back to `E` yields a `P`-integrable function whenever
`E.indicator f` is integrable. -/
theorem integrable_indicator_condExpOnEvent {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {E : Set Ω} (hE : MeasurableSet E)
    {f : Ω → ℝ} (hf : Integrable (E.indicator f) P) :
    Integrable (E.indicator (condExpOnEvent P m E f)) P := by
  set g : Ω → ℝ := condExpOnEvent P m E f
  set v : Ω → ℝ := P[E.indicator (fun _ ↦ (1 : ℝ)) | m]
  set u : Ω → ℝ := P[E.indicator f | m]
  have hg_m : StronglyMeasurable[m] g := stronglyMeasurable_condExpOnEvent P m E f
  have hvg : v * g =ᵐ[P] u := condExp_indicator_one_mul_condExpOnEvent hm hE hf
  have hv_nn : 0 ≤ᵐ[P] v :=
    condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
  let B : ℕ → Set Ω := fun n ↦ (fun ω ↦ ‖g ω‖) ⁻¹' Set.Iic (n : ℝ)
  have hB_m : ∀ n, MeasurableSet[m] (B n) := fun n ↦
    hg_m.norm.measurable measurableSet_Iic
  let φ : ℕ → Ω → ℝ := fun n ↦ E.indicator ((B n).indicator fun ω ↦ ‖g ω‖)
  have hφ_nn : ∀ n ω, 0 ≤ φ n ω := fun n ω ↦
    Set.indicator_nonneg (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _) ω
  have hφ_int : ∀ n, Integrable (φ n) P := fun n ↦ by
    let ψ : Ω → ℝ := (B n).indicator fun ω ↦ ‖g ω‖
    have hψ_bdd : Integrable ψ P := by
      refine Integrable.mono' (integrable_const (n : ℝ))
        ((hg_m.norm.indicator (hB_m n)).mono hm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ B n
      · have hle : ‖g ω‖ ≤ (n : ℝ) := hω
        simpa [ψ, Set.indicator_of_mem hω] using hle
      · simp [ψ, hω]
    exact hψ_bdd.indicator hE
  have hφ_int_bound : ∀ n, ∫ ω, φ n ω ∂P ≤ ∫ ω, ‖u ω‖ ∂P := fun n ↦ by
    let ψ : Ω → ℝ := (B n).indicator fun ω ↦ ‖g ω‖
    have hψ_m : StronglyMeasurable[m] ψ := hg_m.norm.indicator (hB_m n)
    have hφ_eq : φ n = E.indicator (fun _ ↦ (1 : ℝ)) * ψ := by
      ext ω; by_cases hω : ω ∈ E <;> simp [φ, ψ, hω]
    have hpull : P[φ n | m] =ᵐ[P] v * ψ := by
      rw [hφ_eq]
      exact condExp_mul_of_stronglyMeasurable_right hψ_m (hφ_eq ▸ hφ_int n)
        ((integrable_const 1).indicator hE)
    calc ∫ ω, φ n ω ∂P = ∫ ω, P[φ n | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, (v * ψ) ω ∂P := integral_congr_ae hpull
      _ ≤ ∫ ω, ‖u ω‖ ∂P := by
        refine integral_mono_ae (integrable_condExp.congr hpull) integrable_condExp.norm ?_
        filter_upwards [hv_nn, hvg] with ω hvω hvgω
        by_cases hω : ω ∈ B n
        · simp only [Pi.mul_apply, ψ, Set.indicator_of_mem hω]
          have heq : v ω * ‖g ω‖ = ‖u ω‖ := by
            calc v ω * ‖g ω‖ = ‖v ω‖ * ‖g ω‖ := by rw [Real.norm_of_nonneg hvω]
              _ = ‖(v * g) ω‖ := (norm_mul _ _).symm
              _ = ‖u ω‖ := by rw [hvgω]
          exact le_of_eq heq
        · simp [ψ, hω]
  have hmono : Monotone (fun n ω ↦ ENNReal.ofReal (φ n ω)) := fun m₁ m₂ hm₁₂ ω ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hEω : ω ∈ E
    · by_cases hB₁ : ω ∈ B m₁
      · have hB₂ : ω ∈ B m₂ := le_trans (hB₁ : ‖g ω‖ ≤ (m₁ : ℝ)) (Nat.cast_le.mpr hm₁₂)
        simp [φ, hEω, hB₁, hB₂]
      · simp only [φ, Set.indicator_of_mem hEω, Set.indicator_of_notMem hB₁]
        exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) ω
    · simp [φ, hEω]
  have hsup : ∀ ω, (⨆ n, ENNReal.ofReal (φ n ω)) = ‖E.indicator g ω‖ₑ := fun ω ↦ by
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hEω : ω ∈ E <;> by_cases hBω : ω ∈ B n <;> simp [φ, hEω, hBω]
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖g ω‖
      refine le_trans ?_ (le_iSup (fun n ↦ ENNReal.ofReal (φ n ω)) N)
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hBN : ω ∈ B N := hN
      by_cases hEω : ω ∈ E <;> simp [φ, hEω, hBN]
  refine ⟨((hg_m.mono hm).indicator hE).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simp_rw [← hsup]
  have hmeas_φ : ∀ n, Measurable (fun ω ↦ ENNReal.ofReal (φ n ω)) := fun n ↦
    (((hg_m.norm.indicator (hB_m n)).mono hm).indicator hE).measurable.ennreal_ofReal
  rw [lintegral_iSup hmeas_φ hmono]
  refine lt_of_le_of_lt (b := ENNReal.ofReal (∫ ω, ‖u ω‖ ∂P)) (iSup_le fun n ↦ ?_)
    ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal (hφ_int n) (Filter.Eventually.of_forall (hφ_nn n))]
  exact ENNReal.ofReal_le_ofReal (hφ_int_bound n)

/-- Over every `m`-measurable set `U`, `condExpOnEvent P m E f` has the same integral on `U ∩ E`
as `f`. -/
theorem setIntegral_inter_condExpOnEvent {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {E : Set Ω} (hE : MeasurableSet E)
    {f : Ω → ℝ} (hf : Integrable (E.indicator f) P) {U : Set Ω} (hU : MeasurableSet[m] U) :
    ∫ ω in U ∩ E, condExpOnEvent P m E f ω ∂P = ∫ ω in U ∩ E, f ω ∂P := by
  set g : Ω → ℝ := condExpOnEvent P m E f
  set v : Ω → ℝ := P[E.indicator (fun _ ↦ (1 : ℝ)) | m]
  set u : Ω → ℝ := P[E.indicator f | m]
  have hg_m : StronglyMeasurable[m] g := stronglyMeasurable_condExpOnEvent P m E f
  have hEg_int : Integrable (E.indicator g) P := integrable_indicator_condExpOnEvent hm hE hf
  have hvg : v * g =ᵐ[P] u := condExp_indicator_one_mul_condExpOnEvent hm hE hf
  let B : ℕ → Set Ω := fun n ↦ (fun ω ↦ ‖g ω‖) ⁻¹' Set.Iic (n : ℝ)
  have hB_m : ∀ n, MeasurableSet[m] (B n) := fun n ↦ hg_m.norm.measurable measurableSet_Iic
  let F : ℕ → Ω → ℝ := fun n ↦ (U ∩ B n).indicator (E.indicator g)
  let G : ℕ → Ω → ℝ := fun n ↦ (U ∩ B n).indicator u
  have hFG_eq : ∀ n, ∫ ω, F n ω ∂P = ∫ ω, G n ω ∂P := fun n ↦ by
    let ψ : Ω → ℝ := (U ∩ B n).indicator g
    have hψ_m : StronglyMeasurable[m] ψ := hg_m.indicator (hU.inter (hB_m n))
    have hF_prod : F n = E.indicator (fun _ ↦ (1 : ℝ)) * ψ := by
      ext ω; by_cases hEω : ω ∈ E <;> by_cases hUB : ω ∈ U ∩ B n <;> simp [F, ψ, hEω, hUB]
    have hpull : P[F n | m] =ᵐ[P] v * ψ := by
      rw [hF_prod]
      exact condExp_mul_of_stronglyMeasurable_right hψ_m
        (hF_prod ▸ hEg_int.indicator (hm _ (hU.inter (hB_m n))))
        ((integrable_const 1).indicator hE)
    have hvψ : v * ψ =ᵐ[P] G n := by
      filter_upwards [hvg] with ω hω
      by_cases hUB : ω ∈ U ∩ B n <;> simp [ψ, G, hUB, ← hω]
    calc ∫ ω, F n ω ∂P = ∫ ω, P[F n | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, G n ω ∂P := integral_congr_ae (hpull.trans hvψ)
  have hB_ev : ∀ ω, ∀ᶠ n in atTop, ω ∈ B n := fun ω ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge ‖g ω‖
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ le_trans hN (Nat.cast_le.mpr hn)⟩
  have hF_lim :
      Tendsto (fun n ↦ ∫ ω, F n ω ∂P) atTop (𝓝 (∫ ω, U.indicator (E.indicator g) ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ ‖E.indicator g ω‖)
      (fun n ↦ (hEg_int.indicator (hm _ (hU.inter (hB_m n)))).aestronglyMeasurable)
      hEg_int.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        by_cases hUB : ω ∈ U ∩ B n <;> simp [F, hUB])
      (Filter.Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [hB_ev ω] with n hn
        by_cases hUω : ω ∈ U <;> simp [F, hUω, hn])
  have hG_lim : Tendsto (fun n ↦ ∫ ω, G n ω ∂P) atTop (𝓝 (∫ ω, U.indicator u ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ ‖u ω‖)
      (fun n ↦ (integrable_condExp.indicator (hm _ (hU.inter (hB_m n)))).aestronglyMeasurable)
      integrable_condExp.norm
      (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
        by_cases hUB : ω ∈ U ∩ B n <;> simp [G, hUB])
      (Filter.Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [hB_ev ω] with n hn
        by_cases hUω : ω ∈ U <;> simp [G, hUω, hn])
  have hlim_eq : ∫ ω, U.indicator (E.indicator g) ω ∂P = ∫ ω, U.indicator u ω ∂P :=
    tendsto_nhds_unique hF_lim (by simpa only [hFG_eq] using hG_lim)
  have hU_Ω : MeasurableSet U := hm _ hU
  calc ∫ ω in U ∩ E, g ω ∂P
      = ∫ ω in U, E.indicator g ω ∂P := (setIntegral_indicator hE).symm
    _ = ∫ ω, U.indicator (E.indicator g) ω ∂P := (integral_indicator hU_Ω).symm
    _ = ∫ ω, U.indicator u ω ∂P := hlim_eq
    _ = ∫ ω in U, u ω ∂P := integral_indicator hU_Ω
    _ = ∫ ω in U, E.indicator f ω ∂P := setIntegral_condExp hm hf hU
    _ = ∫ ω in U ∩ E, f ω ∂P := setIntegral_indicator hE

/-- Conditional expectation given `m` of `E.indicator (condExpOnEvent P m E f)` recovers
`P[E.indicator f | m]`. -/
theorem condExp_indicator_condExpOnEvent {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {E : Set Ω} (hE : MeasurableSet E)
    {f : Ω → ℝ} (hf : Integrable (E.indicator f) P) :
    P[E.indicator (condExpOnEvent P m E f) | m] =ᵐ[P] P[E.indicator f | m] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_indicator_condExpOnEvent hm hE hf)
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun U hU _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp hm hf hU, setIntegral_indicator hE, setIntegral_indicator hE,
    setIntegral_inter_condExpOnEvent hm hE hf hU]

/-- Integrating `E.indicator (w * condExpOnEvent P m E f)` against an `m`-measurable weight `w`
equals integrating `E.indicator (w * f)`. -/
theorem integral_indicator_mul_condExpOnEvent {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ) {E : Set Ω} (hE : MeasurableSet E)
    {f w : Ω → ℝ} (hf : Integrable (E.indicator f) P) (hw_meas : StronglyMeasurable[m] w)
    (hwf_int : Integrable (E.indicator (w * f)) P)
    (hwg_int : Integrable (E.indicator (w * condExpOnEvent P m E f)) P) :
    ∫ ω, E.indicator (w * condExpOnEvent P m E f) ω ∂P = ∫ ω, E.indicator (w * f) ω ∂P := by
  have h1 : E.indicator (w * condExpOnEvent P m E f) =
      w * E.indicator (condExpOnEvent P m E f) := by
    ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  have h2 : E.indicator (w * f) = w * E.indicator f := by
    ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  have hp1 : P[w * E.indicator (condExpOnEvent P m E f) | m] =ᵐ[P]
      w * P[E.indicator (condExpOnEvent P m E f) | m] :=
    condExp_mul_of_stronglyMeasurable_left hw_meas (h1 ▸ hwg_int)
      (integrable_indicator_condExpOnEvent hm hE hf)
  have hp2 : P[w * E.indicator f | m] =ᵐ[P] w * P[E.indicator f | m] :=
    condExp_mul_of_stronglyMeasurable_left hw_meas (h2 ▸ hwf_int) hf
  rw [h1, h2, ← integral_condExp hm (f := w * E.indicator (condExpOnEvent P m E f)),
    ← integral_condExp hm (f := w * E.indicator f)]
  exact integral_congr_ae <| hp1.trans <|
    (EventuallyEq.mul .rfl (condExp_indicator_condExpOnEvent hm hE hf)).trans hp2.symm

/-- Conditional-independence drop-information for integrable `m₁`-strongly measurable random
variables under `SubsigmaCondIndep`. -/
theorem condExp_ae_eq_of_subsigmaCondIndep {Ω : Type*} {m' m₁ m₂ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm' : m' ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (hCI : SubsigmaCondIndep m' m₁ m₂ P) {f : Ω → ℝ} (hf_meas : StronglyMeasurable[m₁] f)
    (hf_int : Integrable f P) :
    P[f | m₂ ⊔ m'] =ᵐ[P] P[f | m'] := by
  have hm_sup : m₂ ⊔ m' ≤ mΩ := sup_le hm₂ hm'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_sup hf_int
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_condExp.aestronglyMeasurable.mono le_sup_right)).symm
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ ∫ x in s, P[f | m'] x ∂P = ∫ x in s, f x ∂P)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m₂ m')
    (MeasurableSpace.isPiSystem_inter_measurableSet m₂ m') (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨t₂, t', ht₂, ht', rfl⟩
    let g₂ : Ω → ℝ := t₂.indicator fun _ ↦ (1 : ℝ)
    have hg₂_int : Integrable g₂ P := (integrable_const 1).indicator (hm₂ _ ht₂)
    have hfg₂_int : Integrable (f * g₂) P := by
      have heq : f * g₂ = t₂.indicator f := by ext ω; by_cases hω : ω ∈ t₂ <;> simp [g₂, hω]
      exact heq ▸ hf_int.indicator (hm₂ _ ht₂)
    have hce_g₂ : P[g₂ | m₁ ⊔ m'] =ᵐ[P] P[g₂ | m'] :=
      (subsigmaCondIndep_iff_condExp_indicator_eq hm' hm₂ hm₁).mp hCI.symm ht₂
    have hg₂_nn : 0 ≤ᵐ[P] P[g₂ | m'] :=
      condExp_nonneg (Filter.Eventually.of_forall fun ω ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    have hg₂_le1 : P[g₂ | m'] ≤ᵐ[P] fun _ ↦ (1 : ℝ) :=
      condExp_le_nonneg_const zero_le_one (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ t₂ <;> simp [g₂, hω])
    have hce_g₂_int : Integrable (P[g₂ | m']) P := integrable_condExp
    have hf_ceg₂_int : Integrable (f * P[g₂ | m']) P := by
      refine Integrable.mono' hf_int.norm
        ((hf_meas.mono hm₁).aestronglyMeasurable.mul hce_g₂_int.aestronglyMeasurable) ?_
      filter_upwards [hg₂_nn, hg₂_le1] with ω h0 h1
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg h0]
      exact mul_le_of_le_one_right (norm_nonneg (f ω)) h1
    have hce_f_g₂_int : Integrable (P[f | m'] * g₂) P := by
      have heq : P[f | m'] * g₂ = t₂.indicator (P[f | m']) := by
        ext ω; by_cases hω : ω ∈ t₂ <;> simp [g₂, hω]
      exact heq ▸ integrable_condExp.indicator (hm₂ _ ht₂)
    have hpull₁ : P[f * g₂ | m₁ ⊔ m'] =ᵐ[P] f * P[g₂ | m'] :=
      (condExp_mul_of_stronglyMeasurable_left
        (hf_meas.mono (le_sup_left : m₁ ≤ m₁ ⊔ m')) hfg₂_int hg₂_int).trans
        (EventuallyEq.mul .rfl hce_g₂)
    have hpull₂ : P[f * P[g₂ | m'] | m'] =ᵐ[P] P[f | m'] * P[g₂ | m'] :=
      condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp hf_ceg₂_int hf_int
    have hpull₃ : P[P[f | m'] * g₂ | m'] =ᵐ[P] P[f | m'] * P[g₂ | m'] :=
      condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hce_f_g₂_int hg₂_int
    have hrect : ∀ φ : Ω → ℝ, ∫ x in t₂ ∩ t', φ x ∂P = ∫ x in t', (φ * g₂) x ∂P := fun φ ↦ by
      have heq : φ * g₂ = t₂.indicator φ := by ext ω; by_cases hω : ω ∈ t₂ <;> simp [g₂, hω]
      rw [heq, setIntegral_indicator (hm₂ _ ht₂), Set.inter_comm]
    calc ∫ x in t₂ ∩ t', P[f | m'] x ∂P
        = ∫ x in t', (P[f | m'] * g₂) x ∂P := hrect _
      _ = ∫ x in t', P[P[f | m'] * g₂ | m'] x ∂P :=
          (setIntegral_condExp hm' hce_f_g₂_int ht').symm
      _ = ∫ x in t', P[f * P[g₂ | m'] | m'] x ∂P :=
          setIntegral_congr_ae (hm' _ ht')
            (by filter_upwards [hpull₃, hpull₂] with x h1 h2 _; rw [h1, h2])
      _ = ∫ x in t', (f * P[g₂ | m']) x ∂P := setIntegral_condExp hm' hf_ceg₂_int ht'
      _ = ∫ x in t', P[f * g₂ | m₁ ⊔ m'] x ∂P :=
          setIntegral_congr_ae (hm' _ ht') (by filter_upwards [hpull₁] with x h1 _; rw [h1])
      _ = ∫ x in t', (f * g₂) x ∂P :=
          setIntegral_condExp (sup_le hm₁ hm') hfg₂_int
            ((le_sup_right : m' ≤ m₁ ⊔ m') t' ht')
      _ = ∫ x in t₂ ∩ t', f x ∂P := (hrect f).symm
  · intro t htm _
    linarith [integral_add_compl₀ (hm_sup _ htm).nullMeasurableSet
        (integrable_condExp : Integrable (P[f | m']) P),
      integral_add_compl₀ (hm_sup _ htm).nullMeasurableSet hf_int,
      (integral_condExp hm' : ∫ x, P[f | m'] x ∂P = ∫ x, f x ∂P)]
  · intro ts hdisj htm hi
    exact (hasSum_integral_iUnion (fun i ↦ hm_sup _ (htm i)) hdisj
      (integrable_condExp : Integrable (P[f | m']) P).integrableOn).unique
      ((funext hi : (fun i ↦ ∫ x in ts i, P[f | m'] x ∂P) = fun i ↦ ∫ x in ts i, f x ∂P) ▸
        hasSum_integral_iUnion (fun i ↦ hm_sup _ (htm i)) hdisj hf_int.integrableOn)

/-- Any measurable set in `m ⊔ mE` has the same intersection with an `mE`-atom `E` as some
`m`-measurable set `U`. -/
theorem exists_measurableSet_inter_eq_of_atom {Ω : Type*} {m mE : MeasurableSpace Ω}
    {E : Set Ω} (hE_atom : ∀ ⦃t : Set Ω⦄, MeasurableSet[mE] t → E ∩ t = E ∨ E ∩ t = ∅)
    {s : Set Ω} (hs : MeasurableSet[m ⊔ mE] s) :
    ∃ U : Set Ω, MeasurableSet[m] U ∧ E ∩ s = E ∩ U := by
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ ↦ ∃ U : Set Ω, MeasurableSet[m] U ∧ E ∩ s = E ∩ U)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet m mE)
    (MeasurableSpace.isPiSystem_inter_measurableSet m mE)
    ⟨∅, @MeasurableSet.empty Ω m, by simp⟩ ?_ ?_ ?_ s hs
  · rintro _ ⟨U, t, hU, ht, rfl⟩
    rcases hE_atom ht with h1 | h0
    · exact ⟨U, hU, by rw [← Set.inter_assoc, Set.inter_right_comm E U t, h1]⟩
    · exact ⟨∅, @MeasurableSet.empty Ω m,
        by rw [← Set.inter_assoc, Set.inter_right_comm E U t, h0, Set.empty_inter,
          Set.inter_empty]⟩
  · rintro t _ ⟨U, hU, ih⟩
    refine ⟨Uᶜ, hU.compl, ?_⟩
    ext ω
    have hω := Set.ext_iff.mp ih ω
    simp only [Set.mem_inter_iff, Set.mem_compl_iff] at hω ⊢
    tauto
  · intro ts _ _ ih
    choose U hU hEU using ih
    refine ⟨⋃ i, U i, @MeasurableSet.iUnion Ω _ m _ _ hU, ?_⟩
    simp_rw [Set.inter_iUnion, hEU]

/-- On an atom `E` of `mE`, `condExpOnEvent P m E f` agrees almost everywhere with
`P[f | m ⊔ mE]`. -/
theorem indicator_condExpOnEvent_ae_eq_indicator_condExp {Ω : Type*}
    {m mE mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] (hm : m ≤ mΩ)
    (hmE : mE ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[mE] E)
    (hE_atom : ∀ ⦃t : Set Ω⦄, MeasurableSet[mE] t → E ∩ t = E ∨ E ∩ t = ∅) {f : Ω → ℝ}
    (hf : Integrable f P) :
    E.indicator (condExpOnEvent P m E f) =ᵐ[P] E.indicator (P[f | m ⊔ mE]) := by
  have hm_sup : m ⊔ mE ≤ mΩ := sup_le hm hmE
  have hE_sup : MeasurableSet[m ⊔ mE] E := (le_sup_right : mE ≤ m ⊔ mE) E hE
  have hE_Ω : MeasurableSet E := hmE E hE
  let L : Ω → ℝ := E.indicator (condExpOnEvent P m E f)
  let R : Ω → ℝ := E.indicator (P[f | m ⊔ mE])
  have hL_sm : StronglyMeasurable[m ⊔ mE] L :=
    ((stronglyMeasurable_condExpOnEvent P m E f).mono le_sup_left).indicator hE_sup
  have hR_sm : StronglyMeasurable[m ⊔ mE] R := stronglyMeasurable_condExp.indicator hE_sup
  have hL_int : Integrable L P := integrable_indicator_condExpOnEvent hm hE_Ω (hf.indicator hE_Ω)
  have hR_ae_ce : R =ᵐ[P] P[L | m ⊔ mE] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm_sup hL_int
      (fun _ _ _ ↦ (integrable_condExp.indicator hE_Ω).integrableOn) (fun s hs _ ↦ ?_)
      hR_sm.aestronglyMeasurable
    obtain ⟨U, hU, hEsU⟩ := exists_measurableSet_inter_eq_of_atom hE_atom hs
    have hsE : s ∩ E = U ∩ E := by rw [Set.inter_comm s E, hEsU, Set.inter_comm]
    calc ∫ ω in s, R ω ∂P
        = ∫ ω in s ∩ E, P[f | m ⊔ mE] ω ∂P := setIntegral_indicator hE_Ω
      _ = ∫ ω in s ∩ E, f ω ∂P := setIntegral_condExp hm_sup hf (hs.inter hE_sup)
      _ = ∫ ω in U ∩ E, f ω ∂P := by rw [hsE]
      _ = ∫ ω in U ∩ E, condExpOnEvent P m E f ω ∂P :=
          (setIntegral_inter_condExpOnEvent hm hE_Ω (hf.indicator hE_Ω) hU).symm
      _ = ∫ ω in s ∩ E, condExpOnEvent P m E f ω ∂P := by rw [hsE]
      _ = ∫ ω in s, L ω ∂P := (setIntegral_indicator hE_Ω).symm
  exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm_sup hL_sm hL_int).symm).trans
    hR_ae_ce.symm

/-- Multiplicative drop-information invariance for `condExpOnEvent`: when `f` (`mF`-measurable) is
conditionally independent of `m₂ ⊔ mE₂` given `m₁ ⊔ mE₁`, `E₁` is an `mE₁`-atom, and `E₂` is
`(m₂ ⊔ mE₂)`-measurable, `P[1_{E₁ ∩ E₂} f | m₁ ⊔ m₂]` factors as
`P[1_{E₁ ∩ E₂} | m₁ ⊔ m₂] * condExpOnEvent P m₁ E₁ f` without positivity assumptions. -/
theorem mul_condExpOnEvent_ae_eq_of_subsigmaCondIndep {Ω : Type*}
    {m₁ m₂ mE₁ mE₂ mF mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hmE₁ : mE₁ ≤ mΩ) (hmE₂ : mE₂ ≤ mΩ) (hmF : mF ≤ mΩ)
    {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet[mE₁] E₁)
    (hE₁_atom : ∀ ⦃t : Set Ω⦄, MeasurableSet[mE₁] t → E₁ ∩ t = E₁ ∨ E₁ ∩ t = ∅)
    (hE₂ : MeasurableSet[m₂ ⊔ mE₂] E₂) {f : Ω → ℝ} (hf_meas : StronglyMeasurable[mF] f)
    (hf_int : Integrable f P)
    (hCI : SubsigmaCondIndep (m₁ ⊔ mE₁) mF (m₂ ⊔ mE₂) P) :
    P[(E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m₂] * condExpOnEvent P m₁ E₁ f =ᵐ[P]
      P[(E₁ ∩ E₂).indicator f | m₁ ⊔ m₂] := by
  have hmAll : (m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁) ≤ mΩ := sup_le (sup_le hm₂ hmE₂) (sup_le hm₁ hmE₁)
  have hm₁₂_le : m₁ ⊔ m₂ ≤ (m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁) :=
    sup_le (le_sup_left.trans le_sup_right) (le_sup_left.trans le_sup_left)
  have hE₁₂_mAll : MeasurableSet[(m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁)] (E₁ ∩ E₂) :=
    ((le_sup_right.trans le_sup_right : mE₁ ≤ (m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁)) E₁ hE₁).inter
      ((le_sup_left : m₂ ⊔ mE₂ ≤ (m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁)) E₂ hE₂)
  have hE₁_Ω : MeasurableSet E₁ := hmE₁ E₁ hE₁
  have hE₂_Ω : MeasurableSet E₂ := (sup_le hm₂ hmE₂) E₂ hE₂
  have hprod_f : (E₁ ∩ E₂).indicator f = (E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) * f := by
    ext ω; by_cases hω : ω ∈ E₁ ∩ E₂ <;> simp [hω]
  have hstep1 : P[(E₁ ∩ E₂).indicator f | (m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁)] =ᵐ[P]
      (E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) * P[f | (m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁)] := by
    rw [hprod_f]
    exact condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_const.indicator hE₁₂_mAll)
      (hprod_f ▸ hf_int.indicator (hE₁_Ω.inter hE₂_Ω)) hf_int
  have hdrop : P[f | (m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁)] =ᵐ[P] P[f | m₁ ⊔ mE₁] :=
    condExp_ae_eq_of_subsigmaCondIndep (sup_le hm₁ hmE₁) hmF (sup_le hm₂ hmE₂) hCI hf_meas hf_int
  have hatom := indicator_condExpOnEvent_ae_eq_indicator_condExp hm₁ hmE₁ hE₁ hE₁_atom hf_int
  have hstep2 : (E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) * P[f | (m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁)] =ᵐ[P]
      (E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) * condExpOnEvent P m₁ E₁ f := by
    filter_upwards [hdrop, hatom] with ω h1 h2
    by_cases hω₁ : ω ∈ E₁ <;> by_cases hω₂ : ω ∈ E₂
    · have h2' : condExpOnEvent P m₁ E₁ f ω = P[f | m₁ ⊔ mE₁] ω := by
        simpa only [Set.indicator_of_mem hω₁] using h2
      simp only [Pi.mul_apply, Set.mem_inter_iff, hω₁, hω₂, and_self, Set.indicator_of_mem,
        one_mul]
      rw [h1, h2']
    · simp [hω₁, hω₂]
    · simp [hω₁, hω₂]
    · simp [hω₁, hω₂]
  have hprod_g_int : Integrable ((E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) *
      condExpOnEvent P m₁ E₁ f) P := by
    have heq : (E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) * condExpOnEvent P m₁ E₁ f =
        E₂.indicator (E₁.indicator (condExpOnEvent P m₁ E₁ f)) := by
      ext ω; by_cases hω₁ : ω ∈ E₁ <;> by_cases hω₂ : ω ∈ E₂ <;> simp [hω₁, hω₂]
    exact heq ▸ (integrable_indicator_condExpOnEvent hm₁ hE₁_Ω
      (hf_int.indicator hE₁_Ω)).indicator hE₂_Ω
  have htower : P[(E₁ ∩ E₂).indicator f | m₁ ⊔ m₂] =ᵐ[P]
      P[P[(E₁ ∩ E₂).indicator f | (m₂ ⊔ mE₂) ⊔ (m₁ ⊔ mE₁)] | m₁ ⊔ m₂] :=
    (condExp_condExp_of_le hm₁₂_le hmAll).symm
  have hpull_out : P[(E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) *
      condExpOnEvent P m₁ E₁ f | m₁ ⊔ m₂] =ᵐ[P]
      P[(E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m₂] * condExpOnEvent P m₁ E₁ f :=
    condExp_mul_of_stronglyMeasurable_right
      ((stronglyMeasurable_condExpOnEvent P m₁ E₁ f).mono le_sup_left)
      hprod_g_int ((integrable_const 1).indicator (hE₁_Ω.inter hE₂_Ω))
  exact (htower.trans ((condExp_congr_ae (hstep1.trans hstep2)).trans hpull_out)).symm

/-- Drop-information invariance for `condExpOnEvent`: under `SubsigmaCondIndep (m₁ ⊔ mE₁) mF
(m₂ ⊔ mE₂) P`, conditioning `f` on `(m₁ ⊔ m₂, E₁ ∩ E₂)` equals conditioning `f` on `(m₁, E₁)`
almost everywhere whenever `P[1_{E₁ ∩ E₂} | m₁ ⊔ m₂]` is almost everywhere nonzero. -/
theorem condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep {Ω : Type*}
    {m₁ m₂ mE₁ mE₂ mF mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hmE₁ : mE₁ ≤ mΩ) (hmE₂ : mE₂ ≤ mΩ) (hmF : mF ≤ mΩ)
    {E₁ E₂ : Set Ω} (hE₁ : MeasurableSet[mE₁] E₁)
    (hE₁_atom : ∀ ⦃t : Set Ω⦄, MeasurableSet[mE₁] t → E₁ ∩ t = E₁ ∨ E₁ ∩ t = ∅)
    (hE₂ : MeasurableSet[m₂ ⊔ mE₂] E₂) {f : Ω → ℝ} (hf_meas : StronglyMeasurable[mF] f)
    (hf_int : Integrable f P)
    (hCI : SubsigmaCondIndep (m₁ ⊔ mE₁) mF (m₂ ⊔ mE₂) P)
    (hpos : ∀ᵐ ω ∂P, P[(E₁ ∩ E₂).indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m₂] ω ≠ 0) :
    condExpOnEvent P (m₁ ⊔ m₂) (E₁ ∩ E₂) f =ᵐ[P] condExpOnEvent P m₁ E₁ f := by
  have hmul := mul_condExpOnEvent_ae_eq_of_subsigmaCondIndep hm₁ hm₂ hmE₁ hmE₂ hmF hE₁ hE₁_atom
    hE₂ hf_meas hf_int hCI
  filter_upwards [hmul, hpos] with ω hω hne
  rw [condExpOnEvent_apply, ← hω, Pi.mul_apply, mul_div_cancel_left₀ _ hne]

/-- Specialization of `condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep` when only extra
sub-$\sigma$-algebra information `m₂` is dropped while keeping the event `E₁` fixed. -/
theorem condExpOnEvent_ae_eq_of_subsigmaCondIndep {Ω : Type*}
    {m₁ m₂ mE₁ mF mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hmE₁ : mE₁ ≤ mΩ) (hmF : mF ≤ mΩ) {E₁ : Set Ω}
    (hE₁ : MeasurableSet[mE₁] E₁)
    (hE₁_atom : ∀ ⦃t : Set Ω⦄, MeasurableSet[mE₁] t → E₁ ∩ t = E₁ ∨ E₁ ∩ t = ∅)
    {f : Ω → ℝ} (hf_meas : StronglyMeasurable[mF] f) (hf_int : Integrable f P)
    (hCI : SubsigmaCondIndep (m₁ ⊔ mE₁) mF m₂ P)
    (hpos : ∀ᵐ ω ∂P, P[E₁.indicator (fun _ ↦ (1 : ℝ)) | m₁ ⊔ m₂] ω ≠ 0) :
    condExpOnEvent P (m₁ ⊔ m₂) E₁ f =ᵐ[P] condExpOnEvent P m₁ E₁ f := by
  have h := condExpOnEvent_inter_ae_eq_of_subsigmaCondIndep hm₁ hm₂ hmE₁ bot_le hmF hE₁ hE₁_atom
    (E₂ := Set.univ) (@MeasurableSet.univ Ω (m₂ ⊔ ⊥)) hf_meas hf_int (by simpa using hCI)
    (by simpa using hpos)
  simpa only [Set.inter_univ] using h

end Papers.arxiv_2410_01000

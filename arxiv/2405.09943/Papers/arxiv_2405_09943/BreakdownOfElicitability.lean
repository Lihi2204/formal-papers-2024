module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tino Werner, "Robust Statistics meets
   elicitability: When fair model validation breaks down", arXiv:2405.09943,
   https://arxiv.org/abs/2405.09943v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09943.MeasureElicitability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2405_09943.Errata
public import Papers.arxiv_2405_09943.Preliminaries

import PaperLib.Statistics.Robust.Contamination
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.Probability.Distributions.Dirac

/-!
# Breakdown of Strict Consistency, Mean Elicitability, and Strict-Consistency BDP

Formalization of Sections 1.5 and 3.4 (breakdown definitions, Cauchy breakdown of mean
elicitability, strict-consistency breakdown point, and `Errata` bridges) of Tino Werner, *Robust
Statistics meets elicitability: When fair model validation breaks down* (`arXiv:2405.09943`).

## Main declarations

- **Breakdown (Sec. 1.5, 3.4)**: `contBallUnion`, `contBallUnion_eq_contBall`, `statTVEDist`,
  `StrictConsistencyOrderBreaksDown`, `StrictConsistencyBreaksDown`, `ElicitabilityBreaksDown`,
  `one_mem_strictConsBreakdownSet_iff`, `one_mem_fullStrictConsBreakdownSet_iff`,
  `squaredLoss_strictConsistencyBreaksDown_of_pos`, `mean_elicitabilityBreaksDown_of_pos`,
  `mean_not_elicitabilityBreaksDown_zero`.
- **Strict-consistency BDP (Sec. 3.4)**: `bdpStrictConsistency`, `fullBdpStrictConsistency`,
  `fullBdpStrictConsistency_le_sInf_singleTupleNonIntegrableSet`,
  `bdpStrictConsistency_wassersteinEDist_absLoss_eq_one`,
  `fullStrictConsBreakdownSet_tvL2EDist_sqLoss_empty`.

## Source correspondence & errata

`RobElic.tex`: Sec. 1.5 & 3.4 (Def. 3.1(a)/(b)). Proposition `\ref{fsbdpLE}` counterexamples and
single-tuple repair are formalized in `Papers.arxiv_2405_09943.Errata` and bridged here.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real Topology

namespace Papers.arxiv_2405_09943

/-! ### 1. Breakdown of Strict Consistency and Elicitability -/

section BreakdownDefinitions

variable {O A : Type*} [MeasurableSpace O]

/-- Union-form contamination neighborhood `⋃ F ∈ ℱ, {Q | IsProbabilityMeasure Q ∧ d F Q ≤ r}`.
-/
def contBallUnion (d : Measure O → Measure O → ℝ≥0∞) (ℱ : Set (Measure O))
    (r : ℝ≥0∞) : Set (Measure O) :=
  ⋃ F ∈ ℱ, {Q | IsProbabilityMeasure Q ∧ d F Q ≤ r}

theorem contBallUnion_def (d : Measure O → Measure O → ℝ≥0∞) (ℱ : Set (Measure O)) (r : ℝ≥0∞) :
    contBallUnion d ℱ r = ⋃ F ∈ ℱ, {Q | IsProbabilityMeasure Q ∧ d F Q ≤ r} := rfl

@[simp, grind =] theorem mem_contBallUnion_iff {d : Measure O → Measure O → ℝ≥0∞}
    {ℱ : Set (Measure O)} {r : ℝ≥0∞} {Q : Measure O} :
    Q ∈ contBallUnion d ℱ r ↔ ∃ F ∈ ℱ, IsProbabilityMeasure Q ∧ d F Q ≤ r := by
  simp only [contBallUnion_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- `contBallUnion` coincides identically with `contBall`. -/
theorem contBallUnion_eq_contBall (d : Measure O → Measure O → ℝ≥0∞) (ℱ : Set (Measure O))
    (r : ℝ≥0∞) : contBallUnion d ℱ r = contBall d ℱ r := by
  ext Q; rw [mem_contBallUnion_iff, contBall_def]; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨F, hF, hQ, hd⟩ ↦ ⟨hQ, F, hF, hd⟩, fun ⟨hQ, F, hF, hd⟩ ↦ ⟨F, hF, hQ, hd⟩⟩

theorem contBall_mono (d : Measure O → Measure O → ℝ≥0∞) (ℱ : Set (Measure O))
    {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) : contBall d ℱ r₁ ⊆ contBall d ℱ r₂ := fun _ hQ ↦ by
  rw [contBall_def] at hQ ⊢; exact ⟨hQ.1, hQ.2.imp fun _ ⟨hF, hd⟩ ↦ ⟨hF, hd.trans hr⟩⟩

theorem contBallUnion_mono (d : Measure O → Measure O → ℝ≥0∞) (ℱ : Set (Measure O))
    {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) : contBallUnion d ℱ r₁ ⊆ contBallUnion d ℱ r₂ := by
  simpa only [contBallUnion_eq_contBall] using contBall_mono d ℱ hr

theorem mem_contBall_of_mem {d : Measure O → Measure O → ℝ≥0∞} {ℱ : Set (Measure O)}
    {F : Measure O} (hF : F ∈ ℱ) (hprob : IsProbabilityMeasure F) {r : ℝ≥0∞}
    (hd : d F F ≤ r) : F ∈ contBall d ℱ r := by rw [contBall_def]; exact ⟨hprob, F, hF, hd⟩

theorem contBall_zero_subset_of_eq_zero {d : Measure O → Measure O → ℝ≥0∞}
    {ℱ : Set (Measure O)} (hd : ∀ F ∈ ℱ, ∀ Q, IsProbabilityMeasure Q → d F Q = 0 → Q = F) :
    contBall d ℱ 0 ⊆ ℱ := fun _ hQ ↦ by
  rw [contBall_def] at hQ; rcases hQ with ⟨hQ_prob, F, hF, hd0⟩
  rwa [hd F hF _ hQ_prob (le_bot_iff.mp hd0)]

/-- Statistical total variation extended distance `etvDist P Q / 2` in `[0, 1]` on probability
measures. -/
noncomputable def statTVEDist (P Q : Measure O) : ℝ≥0∞ := etvDist P Q / 2

theorem statTVEDist_def (P Q : Measure O) : statTVEDist P Q = etvDist P Q / 2 := rfl

@[simp] theorem statTVEDist_self (P : Measure O) [IsFiniteMeasure P] : statTVEDist P P = 0 := by
  rw [statTVEDist_def, etvDist_self, ENNReal.zero_div]

theorem statTVEDist_comm (P Q : Measure O) : statTVEDist P Q = statTVEDist Q P := by
  rw [statTVEDist_def, statTVEDist_def, etvDist_comm]

theorem statTVEDist_eq_zero_iff (P Q : Measure O) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    statTVEDist P Q = 0 ↔ P = Q := by
  rw [statTVEDist_def, ENNReal.div_eq_zero_iff, or_iff_left (by norm_num), etvDist_eq_zero_iff]

theorem etvDist_le_two_mul_ofReal_of_mem_contaminationNeighborhood {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {P₀ Q : Measure O} [IsProbabilityMeasure P₀]
    (hQ : Q ∈ ProbabilityTheory.contaminationNeighborhood t P₀) :
    etvDist P₀ Q ≤ 2 * ENNReal.ofReal t := by
  have : IsProbabilityMeasure Q := (ProbabilityTheory.mem_contaminationNeighborhood_iff.mp hQ).1
  rw [etvDist_comm, ← ofReal_tvDist]
  calc ENNReal.ofReal (tvDist Q P₀) ≤ ENNReal.ofReal (2 * t) :=
        ENNReal.ofReal_le_ofReal
          (ProbabilityTheory.tvDist_le_of_mem_contaminationNeighborhood ht hQ)
    _ = 2 * ENNReal.ofReal t := by
        rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]

theorem statTVEDist_le_ofReal_of_mem_contaminationNeighborhood {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {P₀ Q : Measure O} [IsProbabilityMeasure P₀]
    (hQ : Q ∈ ProbabilityTheory.contaminationNeighborhood t P₀) :
    statTVEDist P₀ Q ≤ ENNReal.ofReal t := by
  rw [statTVEDist_def, ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_comm]
  exact etvDist_le_two_mul_ofReal_of_mem_contaminationNeighborhood ht hQ

section ExplicitBreakdownVars
variable (d : Measure O → Measure O → ℝ≥0∞) (ℱ : Set (Measure O)) (T : Measure O → Set A)

/-- Literal integrable inequality-reversal breakdown of strict consistency for `(d, ℱ, T, L, r)`.
-/
def StrictConsistencyOrderBreaksDown (L : A × O → ℝ) (r : ℝ≥0∞) : Prop :=
  ∃ Q ∈ contBall d ℱ r, ∃ t ∈ T Q, ∃ x ∉ T Q,
    Integrable (fun y ↦ L (t, y)) Q ∧ Integrable (fun y ↦ L (x, y)) Q ∧
      ∫ y, L (x, y) ∂Q ≤ ∫ y, L (t, y) ∂Q

theorem strictConsistencyOrderBreaksDown_def (L : A × O → ℝ) (r : ℝ≥0∞) :
    StrictConsistencyOrderBreaksDown d ℱ T L r ↔ ∃ Q ∈ contBall d ℱ r, ∃ t ∈ T Q, ∃ x ∉ T Q,
      Integrable (fun y ↦ L (t, y)) Q ∧ Integrable (fun y ↦ L (x, y)) Q ∧
        ∫ y, L (x, y) ∂Q ≤ ∫ y, L (t, y) ∂Q := Iff.rfl

/-- Full breakdown of strict consistency for `(d, ℱ, T, L, r)`, triggered either by loss of
integrability or by an order reversal `E_Q[L(x, Y)] ≤ E_Q[L(t, Y)]` for `t ∈ T Q`, `x ∉ T Q`. -/
def StrictConsistencyBreaksDown (L : A × O → ℝ) (r : ℝ≥0∞) : Prop :=
  ∃ Q ∈ contBall d ℱ r, (¬ (∀ x : A, Integrable (fun y ↦ L (x, y)) Q) ∨
    ∃ t ∈ T Q, ∃ x ∉ T Q, ∫ y, L (x, y) ∂Q ≤ ∫ y, L (t, y) ∂Q)

theorem strictConsistencyBreaksDown_def (L : A × O → ℝ) (r : ℝ≥0∞) :
    StrictConsistencyBreaksDown d ℱ T L r ↔
      ∃ Q ∈ contBall d ℱ r, (¬ (∀ x : A, Integrable (fun y ↦ L (x, y)) Q) ∨
        ∃ t ∈ T Q, ∃ x ∉ T Q, ∫ y, L (x, y) ∂Q ≤ ∫ y, L (t, y) ∂Q) := Iff.rfl

/-- Breakdown of elicitability of `T` relative to `ℱ` at contamination radius `r`: every strictly
`ℱ`-consistent loss function breaks down on `contBall d ℱ r`. -/
def ElicitabilityBreaksDown [MeasurableSpace A] (r : ℝ≥0∞) : Prop :=
  ∀ L : A × O → ℝ, Statistics.IsMeasureStrictlyConsistent ℱ T L →
    StrictConsistencyBreaksDown d ℱ T L r

theorem elicitabilityBreaksDown_def [MeasurableSpace A] (r : ℝ≥0∞) :
    ElicitabilityBreaksDown d ℱ T r ↔
      ∀ L : A × O → ℝ, Statistics.IsMeasureStrictlyConsistent ℱ T L →
        StrictConsistencyBreaksDown d ℱ T L r := Iff.rfl

end ExplicitBreakdownVars

section ImplicitBreakdownAPI
variable {d : Measure O → Measure O → ℝ≥0∞} {ℱ : Set (Measure O)} {T : Measure O → Set A}
  {L : A × O → ℝ} {r r₁ r₂ : ℝ≥0∞}

@[simp, grind =] theorem strictConsistencyOrderBreaksDown_iff :
    StrictConsistencyOrderBreaksDown d ℱ T L r ↔ ∃ Q ∈ contBall d ℱ r, ∃ t ∈ T Q, ∃ x ∉ T Q,
      Integrable (fun y ↦ L (t, y)) Q ∧ Integrable (fun y ↦ L (x, y)) Q ∧
        ∫ y, L (x, y) ∂Q ≤ ∫ y, L (t, y) ∂Q := Iff.rfl

@[simp, grind =] theorem strictConsistencyBreaksDown_iff :
    StrictConsistencyBreaksDown d ℱ T L r ↔
      ∃ Q ∈ contBall d ℱ r, (¬ (∀ x : A, Integrable (fun y ↦ L (x, y)) Q) ∨
        ∃ t ∈ T Q, ∃ x ∉ T Q, ∫ y, L (x, y) ∂Q ≤ ∫ y, L (t, y) ∂Q) := Iff.rfl

@[simp, grind =] theorem elicitabilityBreaksDown_iff [MeasurableSpace A] :
    ElicitabilityBreaksDown d ℱ T r ↔
      ∀ L : A × O → ℝ, Statistics.IsMeasureStrictlyConsistent ℱ T L →
        StrictConsistencyBreaksDown d ℱ T L r := Iff.rfl

theorem StrictConsistencyOrderBreaksDown.toStrictConsistencyBreaksDown
    (h : StrictConsistencyOrderBreaksDown d ℱ T L r) : StrictConsistencyBreaksDown d ℱ T L r :=
  let ⟨Q, hQ, t, ht, x, hx, _, _, hle⟩ := h; ⟨Q, hQ, Or.inr ⟨t, ht, x, hx, hle⟩⟩

theorem StrictConsistencyOrderBreaksDown.mono (hr : r₁ ≤ r₂)
    (h : StrictConsistencyOrderBreaksDown d ℱ T L r₁) :
    StrictConsistencyOrderBreaksDown d ℱ T L r₂ :=
  let ⟨Q, hQ, rest⟩ := h; ⟨Q, contBall_mono d ℱ hr hQ, rest⟩

theorem StrictConsistencyBreaksDown.mono (hr : r₁ ≤ r₂)
    (h : StrictConsistencyBreaksDown d ℱ T L r₁) : StrictConsistencyBreaksDown d ℱ T L r₂ :=
  let ⟨Q, hQ, rest⟩ := h; ⟨Q, contBall_mono d ℱ hr hQ, rest⟩

theorem StrictConsistencyBreaksDown.not_isMeasureStrictlyConsistent [MeasurableSpace A]
    (h : StrictConsistencyBreaksDown d ℱ T L r) :
    ¬ Statistics.IsMeasureStrictlyConsistent (contBall d ℱ r) T L := fun hsc ↦ by
  rcases h with ⟨Q, hQ, hnot | ⟨t, ht, x, hx, hle⟩⟩
  · exact hnot (hsc.integrable hQ)
  · exact absurd hle (hsc.expectedScore_lt hQ ht hx).not_ge

theorem not_strictConsistencyBreaksDown_of_subset [MeasurableSpace A]
    (hsub : contBall d ℱ r ⊆ ℱ) (hsc : Statistics.IsMeasureStrictlyConsistent ℱ T L) :
    ¬ StrictConsistencyBreaksDown d ℱ T L r :=
  fun h ↦ h.not_isMeasureStrictlyConsistent (hsc.mono hsub)

theorem ElicitabilityBreaksDown.mono [MeasurableSpace A] (hr : r₁ ≤ r₂)
    (h : ElicitabilityBreaksDown d ℱ T r₁) : ElicitabilityBreaksDown d ℱ T r₂ :=
  fun L hL ↦ (h L hL).mono hr

theorem ElicitabilityBreaksDown.not_isMeasureStrictlyConsistent_contBall [MeasurableSpace A]
    (h : ElicitabilityBreaksDown d ℱ T r) (hL : Statistics.IsMeasureStrictlyConsistent ℱ T L) :
    ¬ Statistics.IsMeasureStrictlyConsistent (contBall d ℱ r) T L :=
  (h L hL).not_isMeasureStrictlyConsistent

end ImplicitBreakdownAPI

private lemma pi_one_map_zero_general {𝒴 : Type*} [MeasurableSpace 𝒴]
    (marg : Fin 1 → Measure 𝒴) [IsProbabilityMeasure (marg 0)] :
    (Measure.pi marg).map (fun y : Fin 1 → 𝒴 ↦ y 0) = marg 0 := by
  have : ∀ i : Fin 1, SigmaFinite (marg i) := fun i ↦ by rw [Fin.eq_zero i]; infer_instance
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs,
    show (fun y : Fin 1 → 𝒴 ↦ y 0) ⁻¹' s = Set.univ.pi (fun _ : Fin 1 ↦ s) by
      ext y; simp [Fin.forall_fin_one], Measure.pi_pi]
  simp

private lemma measure_eq_pi_one {𝒴 : Type*} [MeasurableSpace 𝒴] (Q : Measure (Fin 1 → 𝒴))
    [IsProbabilityMeasure Q] :
    Q = Measure.pi (fun _ : Fin 1 ↦ Q.map (fun y : Fin 1 → 𝒴 ↦ y 0)) := by
  have : IsProbabilityMeasure (Q.map (fun y : Fin 1 → 𝒴 ↦ y 0)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Fin.prod_univ_one, show Set.univ.pi s = (fun y : Fin 1 → 𝒴 ↦ y 0) ⁻¹' (s 0) by
      ext y; simp [Fin.forall_fin_one], ← Measure.map_apply (measurable_pi_apply 0) (hs 0)]

private lemma mem_contBall_pi_one_iff {𝒴 : Type*} [MeasurableSpace 𝒴]
    {d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞} {ℱ : Set (Measure 𝒴)}
    (hℱ : ∀ F ∈ ℱ, IsProbabilityMeasure F) {r : ℝ≥0∞} {Q : Measure (Fin 1 → 𝒴)} :
    Q ∈ contBall (fun P R : Measure (Fin 1 → 𝒴) ↦
        d (P.map (fun y ↦ y 0)) (R.map (fun y ↦ y 0)))
      ((fun F : Measure 𝒴 ↦ Measure.pi (fun _ : Fin 1 ↦ F)) '' ℱ) r ↔
      ∃ marg : Fin 1 → Measure 𝒴, marg 0 ∈ contBall d ℱ r ∧ Q = Measure.pi marg := by
  rw [contBall_def]; constructor
  · rintro ⟨_, F₁, ⟨F₀, hF₀, rfl⟩, hd⟩
    have : IsProbabilityMeasure F₀ := hℱ F₀ hF₀
    rw [pi_one_map_zero_general (fun _ : Fin 1 ↦ F₀)] at hd
    let marg : Fin 1 → Measure 𝒴 := fun _ ↦ Q.map (fun y : Fin 1 → 𝒴 ↦ y 0)
    have hmp : IsProbabilityMeasure (marg 0) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply 0).aemeasurable).mpr inferInstance
    exact ⟨marg, by rw [contBall_def]; exact ⟨hmp, F₀, hF₀, hd⟩, measure_eq_pi_one Q⟩
  · rintro ⟨marg, hmarg, rfl⟩; rw [contBall_def] at hmarg; rcases hmarg with ⟨hmp, F₀, hF₀, hd⟩
    have : IsProbabilityMeasure F₀ := hℱ F₀ hF₀
    have : ∀ i : Fin 1, IsProbabilityMeasure (marg i) := fun i ↦ by rw [Fin.eq_zero i]; exact hmp
    refine ⟨inferInstance, Measure.pi (fun _ : Fin 1 ↦ F₀), ⟨F₀, hF₀, rfl⟩, ?_⟩
    rw [pi_one_map_zero_general (fun _ : Fin 1 ↦ F₀), pi_one_map_zero_general marg]; exact hd

private lemma isContaminatedTuple_one_one_iff {𝒴 : Type*} [MeasurableSpace 𝒴]
    {d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞} {ℱ : Set (Measure 𝒴)} {r : ℝ≥0∞}
    {marg : Fin 1 → Measure 𝒴} :
    IsContaminatedTuple d ℱ r 1 1 marg ↔ marg 0 ∈ contBall d ℱ r := by
  rw [isContaminatedTuple_def]; constructor
  · rintro ⟨S, hS1, hSball, _⟩; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS1
    exact hSball 0 (by rw [Fin.eq_zero a]; exact Finset.mem_singleton_self 0)
  · intro h0; refine ⟨{0}, Finset.card_singleton 0, fun i _ ↦ by rw [Fin.eq_zero i]; exact h0,
      fun i hi ↦ by rw [Fin.eq_zero i] at hi; exact absurd (Finset.mem_singleton_self 0) hi⟩

/-- Equivalence at `k = 1` between `strictConsBreakdownSet` and
`StrictConsistencyOrderBreaksDown` via coordinate projection on `Fin 1 → 𝒴`. -/
theorem one_mem_strictConsBreakdownSet_iff {𝒴 A : Type*} [MeasurableSpace 𝒴]
    {d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞} {ℱ : Set (Measure 𝒴)}
    (hℱ : ∀ F ∈ ℱ, IsProbabilityMeasure F) (T : Measure (Fin 1 → 𝒴) → Set A)
    (L : A × (Fin 1 → 𝒴) → ℝ) (r : ℝ≥0∞) :
    (1 : ℝ) ∈ strictConsBreakdownSet 1 d ℱ T L r ↔
      StrictConsistencyOrderBreaksDown
        (fun P Q : Measure (Fin 1 → 𝒴) ↦ d (P.map (fun y ↦ y 0)) (Q.map (fun y ↦ y 0)))
        ((fun F : Measure 𝒴 ↦ Measure.pi (fun _ : Fin 1 ↦ F)) '' ℱ) T L r := by
  rw [strictConsBreakdownSet_def, strictConsistencyOrderBreaksDown_def]
  simp only [Set.mem_ofPred_eq, Nat.cast_one, div_one]; constructor
  · rintro ⟨m, _, hm1, marg, hmarg, t, ht, x, hx, hit, hix, hle⟩
    obtain rfl : m = 1 := by exact_mod_cast hm1.symm
    exact ⟨Measure.pi marg,
      (mem_contBall_pi_one_iff hℱ).2 ⟨marg, isContaminatedTuple_one_one_iff.1 hmarg, rfl⟩,
      t, ht, x, hx, hit, hix, hle⟩
  · rintro ⟨Q, hQ, t, ht, x, hx, hit, hix, hle⟩
    obtain ⟨marg, hmarg0, rfl⟩ := (mem_contBall_pi_one_iff hℱ).1 hQ
    exact ⟨1, le_rfl, by norm_num, marg, isContaminatedTuple_one_one_iff.2 hmarg0,
      t, ht, x, hx, hit, hix, hle⟩

/-- Equivalence at `k = 1` between `fullStrictConsBreakdownSet` and
`StrictConsistencyBreaksDown` via coordinate projection on `Fin 1 → 𝒴`. -/
theorem one_mem_fullStrictConsBreakdownSet_iff {𝒴 A : Type*} [MeasurableSpace 𝒴]
    {d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞} {ℱ : Set (Measure 𝒴)}
    (hℱ : ∀ F ∈ ℱ, IsProbabilityMeasure F) (T : Measure (Fin 1 → 𝒴) → Set A)
    (L : A × (Fin 1 → 𝒴) → ℝ) (r : ℝ≥0∞) :
    (1 : ℝ) ∈ fullStrictConsBreakdownSet 1 d ℱ T L r ↔
      StrictConsistencyBreaksDown
        (fun P Q : Measure (Fin 1 → 𝒴) ↦ d (P.map (fun y ↦ y 0)) (Q.map (fun y ↦ y 0)))
        ((fun F : Measure 𝒴 ↦ Measure.pi (fun _ : Fin 1 ↦ F)) '' ℱ) T L r := by
  rw [fullStrictConsBreakdownSet_def, strictConsistencyBreaksDown_def]
  simp only [Set.mem_ofPred_eq, Nat.cast_one, div_one]; constructor
  · rintro ⟨m, _, hm1, marg, hmarg, hbad⟩
    obtain rfl : m = 1 := by exact_mod_cast hm1.symm
    exact ⟨Measure.pi marg,
      (mem_contBall_pi_one_iff hℱ).2 ⟨marg, isContaminatedTuple_one_one_iff.1 hmarg, rfl⟩, hbad⟩
  · rintro ⟨Q, hQ, hbad⟩
    obtain ⟨marg, hmarg0, rfl⟩ := (mem_contBall_pi_one_iff hℱ).1 hQ
    exact ⟨1, le_rfl, by norm_num, marg, isContaminatedTuple_one_one_iff.2 hmarg0, hbad⟩

/-! ### 1a. Concrete Cauchy Contamination Breakdown of `meanMeasureSet` -/

private noncomputable def radiusMixWeight (r : ℝ≥0∞) : ℝ :=
  if r = ⊤ then 1 / 2 else min (r.toReal / 2) (1 / 2)

private lemma two_mul_ofReal_radiusMixWeight_le (r : ℝ≥0∞) :
    2 * ENNReal.ofReal (radiusMixWeight r) ≤ r := by
  rw [radiusMixWeight]; split_ifs with htop
  · subst htop; exact le_top
  · calc 2 * ENNReal.ofReal (min (r.toReal / 2) (1 / 2))
        = ENNReal.ofReal (2 * min (r.toReal / 2) (1 / 2)) := by
          rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
      _ ≤ ENNReal.ofReal r.toReal :=
          ENNReal.ofReal_le_ofReal (by linarith [min_le_left (r.toReal / 2) (1 / 2)])
      _ = r := ENNReal.ofReal_toReal htop

/-- For any probability measure `P₀ ∈ ℱ` and any `r > 0`, a nontrivial Gaussian/Cauchy-type
convex mixture `ENNReal.ofReal (1 - t) • P₀ + ENNReal.ofReal t • cauchyMeasure 0 1` lies in both
`contBall etvDist ℱ r` and `contBall statTVEDist ℱ r`. -/
theorem cauchyMix_mem_contBall {ℱ : Set (Measure ℝ)} {P₀ : Measure ℝ}
    [IsProbabilityMeasure P₀] (hP₀ : P₀ ∈ ℱ) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧
      let Q := ENNReal.ofReal (1 - t) • P₀ + ENNReal.ofReal t • cauchyMeasure 0 1
      Q ∈ contBall etvDist ℱ r ∧ Q ∈ contBall statTVEDist ℱ r := by
  let t := radiusMixWeight r
  have ht0 : 0 < t := by
    rw [show t = radiusMixWeight r from rfl, radiusMixWeight]; split_ifs with htop
    · norm_num
    · exact lt_min (half_pos (ENNReal.toReal_pos hr.ne' htop)) (by norm_num)
  have ht_half : t ≤ 1 / 2 := by
    rw [show t = radiusMixWeight r from rfl, radiusMixWeight]; split_ifs <;>
      [exact le_rfl; exact min_le_right _ _]
  have ht1 : t ≤ 1 := ht_half.trans (by norm_num)
  let Q : Measure ℝ := ENNReal.ofReal (1 - t) • P₀ + ENNReal.ofReal t • cauchyMeasure 0 1
  have hQ_prob : IsProbabilityMeasure Q := TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
    (by rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0.le, sub_add_cancel, ENNReal.ofReal_one])
    P₀ (cauchyMeasure 0 1)
  have hQ_cont : Q ∈ ProbabilityTheory.contaminationNeighborhood t P₀ :=
    ProbabilityTheory.mem_contaminationNeighborhood_iff.2
      ⟨hQ_prob, cauchyMeasure 0 1, inferInstance, rfl⟩
  exact ⟨t, ht0, ht_half,
    by rw [contBall_def]; exact ⟨hQ_prob, P₀, hP₀,
      (etvDist_le_two_mul_ofReal_of_mem_contaminationNeighborhood ⟨ht0.le, ht1⟩ hQ_cont).trans
        (two_mul_ofReal_radiusMixWeight_le r)⟩,
    by rw [contBall_def]; exact ⟨hQ_prob, P₀, hP₀,
      (statTVEDist_le_ofReal_of_mem_contaminationNeighborhood ⟨ht0.le, ht1⟩ hQ_cont).trans
        ((le_mul_of_one_le_left bot_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
          (two_mul_ofReal_radiusMixWeight_le r))⟩⟩

/-- Concrete breakdown of strict consistency of `squaredLoss` for `Statistics.meanMeasureSet` at
every positive contamination radius `r > 0`, even around `{gaussianReal 0 1}`. -/
theorem squaredLoss_strictConsistencyBreaksDown_of_pos {ℱ : Set (Measure ℝ)}
    (hgauss : gaussianReal 0 1 ∈ ℱ) {r : ℝ≥0∞} (hr : 0 < r) :
    StrictConsistencyBreaksDown etvDist ℱ Statistics.meanMeasureSet
        (fun p : ℝ × ℝ ↦ squaredLoss p.2 p.1) r ∧
      StrictConsistencyBreaksDown statTVEDist ℱ Statistics.meanMeasureSet
        (fun p : ℝ × ℝ ↦ squaredLoss p.2 p.1) r := by
  obtain ⟨t, ht0, _, hQ_etv, hQ_stat⟩ := cauchyMix_mem_contBall hgauss hr
  have hnot : ¬ ∀ x : ℝ, Integrable (fun y : ℝ ↦ squaredLoss y x)
      (ENNReal.ofReal (1 - t) • gaussianReal 0 1 + ENNReal.ofReal t • cauchyMeasure 0 1) := by
    intro hall; have h0 := hall 0
    rw [show (fun y : ℝ ↦ squaredLoss y 0) = fun y : ℝ ↦ (y - 0) ^ 2 by
      ext y; rw [squaredLoss_apply]] at h0
    exact Statistics.not_integrable_sq_sub_convexMix_cauchyMeasure
      (gaussianReal 0 1) ht0 0 one_ne_zero 0 h0
  exact ⟨⟨_, hQ_etv, Or.inl hnot⟩, ⟨_, hQ_stat, Or.inl hnot⟩⟩

private lemma integral_twoDirac_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) (f : ℝ → ℝ) :
    ∫ z : ℝ, f z ∂(ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y) =
      a * f x + b * f y := by
  rw [integral_add_measure
      ((integrable_dirac (by simp) : Integrable f (Measure.dirac x)).smul_measure
        ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp) : Integrable f (Measure.dirac y)).smul_measure
        ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, integral_dirac, integral_dirac]

private lemma linear_gap_of_strictlyConsistent_mean {L : ℝ × ℝ → ℝ}
    (hL : Statistics.IsMeasureStrictlyConsistent secondMomentMeasures Statistics.meanMeasureSet L)
    {y : ℝ} (hy : 1 ≤ y) : (y - 1) * (L (1, 0) - L (0, 0)) ≤ L (0, y) - L (1, y) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy; let p : ℝ := 1 / y
  have hp0 : 0 ≤ p := div_nonneg zero_le_one hy_pos.le
  have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr ((div_le_one hy_pos).mpr hy)
  let Py := ENNReal.ofReal (1 - p) • Measure.dirac (0 : ℝ) + ENNReal.ofReal p • Measure.dirac y
  have hPy_prob : IsProbabilityMeasure Py :=
    TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul
      (by rw [← ENNReal.ofReal_add h1p0 hp0, sub_add_cancel, ENNReal.ofReal_one]) _ _
  have hPy_mem : Py ∈ secondMomentMeasures := by
    rw [mem_secondMomentMeasures_iff]
    exact ⟨hPy_prob, ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)⟩
  have hPy_mean : ∫ u : ℝ, u ∂Py = 1 := by
    rw [integral_twoDirac_real h1p0 hp0 0 y (fun u ↦ u)]
    simp only [p, mul_zero, zero_add, one_div, inv_mul_cancel₀ hy_pos.ne']
  have hlt_y := hL.expectedScore_lt hPy_mem
    (by rw [Statistics.mem_meanMeasureSet_iff, hPy_mean])
    (by rw [Statistics.mem_meanMeasureSet_iff, hPy_mean]; norm_num : (0 : ℝ) ∉ _)
  rw [integral_twoDirac_real h1p0 hp0 0 y (fun u ↦ L (1, u)),
    integral_twoDirac_real h1p0 hp0 0 y (fun u ↦ L (0, u))] at hlt_y
  have hmul := mul_lt_mul_of_pos_left hlt_y hy_pos
  have hyp : y * (1 - p) = y - 1 := by simp only [p]; field_simp [hy_pos.ne']
  have hypp : y * p = 1 := by simp only [p]; field_simp [hy_pos.ne']
  linarith [show y * ((1 - p) * L (1, 0) + p * L (1, y)) = (y - 1) * L (1, 0) + L (1, y) by
      rw [mul_add, ← mul_assoc, hyp, ← mul_assoc, hypp, one_mul],
    show y * ((1 - p) * L (0, 0) + p * L (0, y)) = (y - 1) * L (0, 0) + L (0, y) by
      rw [mul_add, ← mul_assoc, hyp, ← mul_assoc, hypp, one_mul]]

private lemma not_integrable_diff_cauchy_of_strictlyConsistent_mean {L : ℝ × ℝ → ℝ}
    (hL : Statistics.IsMeasureStrictlyConsistent secondMomentMeasures Statistics.meanMeasureSet L) :
    ¬ Integrable (fun y : ℝ ↦ L (0, y) - L (1, y)) (cauchyMeasure 0 1) := by
  intro hint
  have hint_vol : Integrable (fun y : ℝ ↦ cauchyPDFReal 0 1 y * (L (0, y) - L (1, y))) volume := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_cauchyMeasure_iff 0 one_ne_zero).1 hint
  have hd0_mem : Measure.dirac (0 : ℝ) ∈ secondMomentMeasures := by
    rw [mem_secondMomentMeasures_iff]; exact ⟨inferInstance, integrable_dirac (by simp)⟩
  have hlt0 := hL.expectedScore_lt hd0_mem
    (by rw [Statistics.mem_meanMeasureSet_iff, integral_dirac])
    (by rw [Statistics.mem_meanMeasureSet_iff, integral_dirac]; norm_num : (1 : ℝ) ∉ _)
  rw [integral_dirac, integral_dirac] at hlt0
  let Δ : ℝ := L (1, 0) - L (0, 0); have hΔ : 0 < Δ := sub_pos.mpr hlt0
  refine not_integrableOn_Ioi_inv (a := (2 : ℝ))
    (Integrable.mono' ((hint_vol.const_mul (4 * Real.pi / Δ)).integrableOn) (by fun_prop) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx2 : (2 : ℝ) ≤ x := hx.le; have hxpos : 0 < x := by linarith
  have hgap : (Δ / 2) * x ≤ L (0, x) - L (1, x) :=
    calc (Δ / 2) * x = (x / 2) * Δ := by ring
      _ ≤ (x - 1) * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ.le
      _ ≤ L (0, x) - L (1, x) :=
        linear_gap_of_strictlyConsistent_mean hL (by linarith : (1 : ℝ) ≤ x)
  have hpdf_ge : Real.pi⁻¹ / (2 * x ^ 2) ≤ cauchyPDFReal 0 1 x := by
    rw [cauchyPDFReal_def]; simp only [sub_zero, NNReal.coe_one, one_pow, mul_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (inv_nonneg.mpr Real.pi_pos.le) (by positivity) (by nlinarith)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
  calc x⁻¹ = (4 * Real.pi / Δ) * ((Real.pi⁻¹ / (2 * x ^ 2)) * ((Δ / 2) * x)) := by
        field_simp [Real.pi_ne_zero, hΔ.ne', hxpos.ne']; ring
    _ ≤ (4 * Real.pi / Δ) * (cauchyPDFReal 0 1 x * (L (0, x) - L (1, x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpdf_ge hgap
          (mul_nonneg (half_pos hΔ).le hxpos.le) (cauchyPDF_pos 0 one_ne_zero x).le) (by positivity)

/-- **Unconditional breakdown of elicitability of the mean**: at every positive contamination
radius `r > 0`, NO loss function strictly consistent for `Statistics.meanMeasureSet` on
`secondMomentMeasures` remains integrable on Cauchy-contaminated Gaussian neighborhoods. -/
theorem mean_elicitabilityBreaksDown_of_pos {r : ℝ≥0∞} (hr : 0 < r) :
    ElicitabilityBreaksDown etvDist secondMomentMeasures Statistics.meanMeasureSet r ∧
      ElicitabilityBreaksDown statTVEDist secondMomentMeasures Statistics.meanMeasureSet r := by
  obtain ⟨t, ht0, _, hQ_etv, hQ_stat⟩ :=
    cauchyMix_mem_contBall (gaussianReal_mem_secondMomentMeasures 0 1) hr
  have hQ_not : ∀ L : ℝ × ℝ → ℝ,
      Statistics.IsMeasureStrictlyConsistent secondMomentMeasures Statistics.meanMeasureSet L →
        ¬ ∀ x : ℝ, Integrable (fun y : ℝ ↦ L (x, y))
          (ENNReal.ofReal (1 - t) • gaussianReal 0 1 + ENNReal.ofReal t • cauchyMeasure 0 1) :=
    fun L hL hall ↦ not_integrable_diff_cauchy_of_strictlyConsistent_mean hL
      ((integrable_smul_measure (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top).mp
        (((hall 0).sub (hall 1)).mono_measure (Measure.le_add_left le_rfl)))
  exact ⟨fun L hL ↦ ⟨_, hQ_etv, Or.inl (hQ_not L hL)⟩,
    fun L hL ↦ ⟨_, hQ_stat, Or.inl (hQ_not L hL)⟩⟩

/-- Sharp threshold at `r = 0`: neither `squaredLoss` nor elicitability of `meanMeasureSet` on
`secondMomentMeasures` breaks down at contamination radius `0`. -/
theorem mean_not_elicitabilityBreaksDown_zero :
    ¬ StrictConsistencyBreaksDown etvDist secondMomentMeasures Statistics.meanMeasureSet
        (fun p : ℝ × ℝ ↦ squaredLoss p.2 p.1) 0 ∧
      ¬ StrictConsistencyBreaksDown statTVEDist secondMomentMeasures Statistics.meanMeasureSet
        (fun p : ℝ × ℝ ↦ squaredLoss p.2 p.1) 0 ∧
      ¬ ElicitabilityBreaksDown etvDist secondMomentMeasures Statistics.meanMeasureSet 0 ∧
      ¬ ElicitabilityBreaksDown statTVEDist secondMomentMeasures Statistics.meanMeasureSet 0 := by
  have hsub_etv : contBall etvDist secondMomentMeasures 0 ⊆ secondMomentMeasures :=
    contBall_zero_subset_of_eq_zero fun F hF Q hQ hd ↦ by
      have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure Q := hQ
      exact ((etvDist_eq_zero_iff (μ := F) (ν := Q)).mp hd).symm
  have hsub_stat : contBall statTVEDist secondMomentMeasures 0 ⊆ secondMomentMeasures :=
    contBall_zero_subset_of_eq_zero fun F hF Q hQ hd ↦ by
      have : IsProbabilityMeasure F := hF.1; have : IsProbabilityMeasure Q := hQ
      exact ((statTVEDist_eq_zero_iff F Q).mp hd).symm
  have hns_etv := not_strictConsistencyBreaksDown_of_subset hsub_etv
    squaredLoss_isMeasureStrictlyConsistent_mean
  have hns_stat := not_strictConsistencyBreaksDown_of_subset hsub_stat
    squaredLoss_isMeasureStrictlyConsistent_mean
  exact ⟨hns_etv, hns_stat, fun h ↦ hns_etv (h _ squaredLoss_isMeasureStrictlyConsistent_mean),
    fun h ↦ hns_stat (h _ squaredLoss_isMeasureStrictlyConsistent_mean)⟩

end BreakdownDefinitions

/-! ### 2. Breakdown Point for Strict Consistency and Bridges to `Errata` -/

section BreakdownPointStrictConsistency

variable {𝒴 A : Type*} [MeasurableSpace 𝒴]

section ExplicitBdpVars
variable (k : ℕ) (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
  (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ)

/-- Finite-sample breakdown point of strict consistency for a `k`-tuple loss `L` using the literal
integrable reversal set `strictConsBreakdownSet`, guarded at `1` when empty. -/
noncomputable def bdpStrictConsistency (r : ℝ≥0∞) : ℝ :=
  sInf (insert (1 : ℝ) (strictConsBreakdownSet k d ℱ T L r))

theorem bdpStrictConsistency_def (r : ℝ≥0∞) :
    bdpStrictConsistency k d ℱ T L r =
      sInf (insert (1 : ℝ) (strictConsBreakdownSet k d ℱ T L r)) := rfl

/-- Full breakdown point of strict consistency (accounting for non-integrability) using
`fullStrictConsBreakdownSet`, guarded at `1` when empty. -/
noncomputable def fullBdpStrictConsistency (r : ℝ≥0∞) : ℝ :=
  sInf (insert (1 : ℝ) (fullStrictConsBreakdownSet k d ℱ T L r))

theorem fullBdpStrictConsistency_def (r : ℝ≥0∞) :
    fullBdpStrictConsistency k d ℱ T L r =
      sInf (insert (1 : ℝ) (fullStrictConsBreakdownSet k d ℱ T L r)) := rfl

end ExplicitBdpVars

private lemma bddBelow_insert_one {S : Set ℝ} (h : ∀ q ∈ S, 0 ≤ q) :
    BddBelow (insert (1 : ℝ) S) := ⟨0, fun q hq ↦ hq.elim (fun h1 ↦ h1 ▸ by norm_num) (h q)⟩

private lemma sInf_insert_one_nonneg {S : Set ℝ} (h : ∀ q ∈ S, 0 ≤ q) :
    0 ≤ sInf (insert (1 : ℝ) S) :=
  Real.sInf_nonneg fun q hq ↦ hq.elim (fun h1 ↦ h1 ▸ by norm_num) (h q)

private lemma sInf_insert_one_eq {S : Set ℝ} (h : ∀ q ∈ S, 0 ≤ q ∧ q ≤ 1) (hne : S.Nonempty) :
    sInf (insert (1 : ℝ) S) = sInf S := by
  rcases hne with ⟨q₀, hq₀⟩; have hbdd : BddBelow S := ⟨0, fun q hq ↦ (h q hq).1⟩
  refine le_antisymm
    (le_csInf ⟨q₀, hq₀⟩ fun q hq ↦ csInf_le (bddBelow_insert_one fun _ h' ↦ (h _ h').1) (Or.inr hq))
    (le_csInf ⟨1, mem_insert 1 S⟩ fun q hq ↦ hq.elim
      (fun h1 ↦ h1 ▸ (csInf_le hbdd hq₀).trans (h q₀ hq₀).2) (csInf_le hbdd))

private lemma mem_div_bounds {k m : ℕ} (hm : m ≤ k) : 0 ≤ (m : ℝ) / k ∧ (m : ℝ) / k ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk <;> [simp;
    exact (div_le_one (Nat.cast_pos.mpr hk)).mpr (by exact_mod_cast hm)]

private lemma mem_strictConsBreakdownSet_bounds {k : ℕ} {d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞}
    {ℱ : Set (Measure 𝒴)} {T : Measure (Fin k → 𝒴) → Set A}
    {L : A × (Fin k → 𝒴) → ℝ} {r : ℝ≥0∞} {q : ℝ}
    (hq : q ∈ strictConsBreakdownSet k d ℱ T L r) : 0 ≤ q ∧ q ≤ 1 := by
  rw [strictConsBreakdownSet_def] at hq; rcases hq with ⟨m, hm, rfl, _⟩; exact mem_div_bounds hm

private lemma mem_fullStrictConsBreakdownSet_bounds {k : ℕ} {d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞}
    {ℱ : Set (Measure 𝒴)} {T : Measure (Fin k → 𝒴) → Set A}
    {L : A × (Fin k → 𝒴) → ℝ} {r : ℝ≥0∞} {q : ℝ}
    (hq : q ∈ fullStrictConsBreakdownSet k d ℱ T L r) : 0 ≤ q ∧ q ≤ 1 := by
  rw [fullStrictConsBreakdownSet_def] at hq; rcases hq with ⟨m, hm, rfl, _⟩; exact mem_div_bounds hm

private lemma isContaminatedTuple_mono {d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞}
    {ℱ : Set (Measure 𝒴)} {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) {k m : ℕ}
    {marg : Fin k → Measure 𝒴} (hmarg : IsContaminatedTuple d ℱ r₁ k m marg) :
    IsContaminatedTuple d ℱ r₂ k m marg := by
  rw [isContaminatedTuple_def] at hmarg ⊢; rcases hmarg with ⟨S, hS, hbad, hclean⟩
  exact ⟨S, hS, fun i hi ↦ contBall_mono d ℱ hr (hbad i hi), hclean⟩

section ExplicitBdpAPI
variable (k : ℕ) (d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞) (ℱ : Set (Measure 𝒴))
  (T : Measure (Fin k → 𝒴) → Set A) (L : A × (Fin k → 𝒴) → ℝ)

theorem bdpStrictConsistency_nonneg (r : ℝ≥0∞) : 0 ≤ bdpStrictConsistency k d ℱ T L r :=
  sInf_insert_one_nonneg fun _ h ↦ (mem_strictConsBreakdownSet_bounds h).1

theorem bdpStrictConsistency_le_one (r : ℝ≥0∞) : bdpStrictConsistency k d ℱ T L r ≤ 1 :=
  csInf_le (bddBelow_insert_one fun _ h ↦ (mem_strictConsBreakdownSet_bounds h).1) (mem_insert 1 _)

theorem fullBdpStrictConsistency_nonneg (r : ℝ≥0∞) : 0 ≤ fullBdpStrictConsistency k d ℱ T L r :=
  sInf_insert_one_nonneg fun _ h ↦ (mem_fullStrictConsBreakdownSet_bounds h).1

theorem fullBdpStrictConsistency_le_one (r : ℝ≥0∞) : fullBdpStrictConsistency k d ℱ T L r ≤ 1 :=
  csInf_le (bddBelow_insert_one fun _ h ↦ (mem_fullStrictConsBreakdownSet_bounds h).1)
    (mem_insert 1 _)

theorem strictConsBreakdownSet_subset_fullStrictConsBreakdownSet (r : ℝ≥0∞) :
    strictConsBreakdownSet k d ℱ T L r ⊆ fullStrictConsBreakdownSet k d ℱ T L r := fun _ hq ↦ by
  rw [strictConsBreakdownSet_def] at hq; rw [fullStrictConsBreakdownSet_def]
  rcases hq with ⟨m, hm, hqm, marg, hmarg, t, ht, x, hx, _, _, hle⟩
  exact ⟨m, hm, hqm, marg, hmarg, Or.inr ⟨t, ht, x, hx, hle⟩⟩

theorem fullBdpStrictConsistency_le_bdpStrictConsistency (r : ℝ≥0∞) :
    fullBdpStrictConsistency k d ℱ T L r ≤ bdpStrictConsistency k d ℱ T L r :=
  csInf_le_csInf (bddBelow_insert_one fun _ h ↦ (mem_fullStrictConsBreakdownSet_bounds h).1)
    ⟨1, mem_insert 1 _⟩ (Set.insert_subset_insert
      (strictConsBreakdownSet_subset_fullStrictConsBreakdownSet k d ℱ T L r))

theorem strictConsBreakdownSet_mono {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) :
    strictConsBreakdownSet k d ℱ T L r₁ ⊆ strictConsBreakdownSet k d ℱ T L r₂ := fun _ hq ↦ by
  rw [strictConsBreakdownSet_def] at hq ⊢; rcases hq with ⟨m, hm, hqm, marg, hmarg, rest⟩
  exact ⟨m, hm, hqm, marg, isContaminatedTuple_mono hr hmarg, rest⟩

theorem fullStrictConsBreakdownSet_mono {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) :
    fullStrictConsBreakdownSet k d ℱ T L r₁ ⊆ fullStrictConsBreakdownSet k d ℱ T L r₂ :=
  fun _ hq ↦ by
    rw [fullStrictConsBreakdownSet_def] at hq ⊢; rcases hq with ⟨m, hm, hqm, marg, hmarg, rest⟩
    exact ⟨m, hm, hqm, marg, isContaminatedTuple_mono hr hmarg, rest⟩

theorem bdpStrictConsistency_anti {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) :
    bdpStrictConsistency k d ℱ T L r₂ ≤ bdpStrictConsistency k d ℱ T L r₁ :=
  csInf_le_csInf (bddBelow_insert_one fun _ h ↦ (mem_strictConsBreakdownSet_bounds h).1)
    ⟨1, mem_insert 1 _⟩ (Set.insert_subset_insert (strictConsBreakdownSet_mono k d ℱ T L hr))

theorem fullBdpStrictConsistency_anti {r₁ r₂ : ℝ≥0∞} (hr : r₁ ≤ r₂) :
    fullBdpStrictConsistency k d ℱ T L r₂ ≤ fullBdpStrictConsistency k d ℱ T L r₁ :=
  csInf_le_csInf (bddBelow_insert_one fun _ h ↦ (mem_fullStrictConsBreakdownSet_bounds h).1)
    ⟨1, mem_insert 1 _⟩ (Set.insert_subset_insert (fullStrictConsBreakdownSet_mono k d ℱ T L hr))

/-- Repaired upper bound on `fullBdpStrictConsistency` via `singleTupleNonIntegrableSet`,
bridging directly to `Errata.sInf_fullStrictConsBreakdownSet_le_sInf_singleTupleNonIntegrableSet`.
-/
theorem fullBdpStrictConsistency_le_sInf_singleTupleNonIntegrableSet (r : ℝ≥0∞)
    (hne : (singleTupleNonIntegrableSet k d ℱ T L r).Nonempty) :
    fullBdpStrictConsistency k d ℱ T L r ≤ sInf (singleTupleNonIntegrableSet k d ℱ T L r) := by
  have hfull := hne.mono (singleTupleNonIntegrableSet_subset_fullStrictConsBreakdownSet k d ℱ T L r)
  rw [fullBdpStrictConsistency_def,
    sInf_insert_one_eq (fun _ ↦ mem_fullStrictConsBreakdownSet_bounds) hfull]
  exact sInf_fullStrictConsBreakdownSet_le_sInf_singleTupleNonIntegrableSet k d ℱ T L r hne

end ExplicitBdpAPI

section ImplicitBdpAPI
variable {k : ℕ} {d : Measure 𝒴 → Measure 𝒴 → ℝ≥0∞} {ℱ : Set (Measure 𝒴)}
  {T : Measure (Fin k → 𝒴) → Set A} {L : A × (Fin k → 𝒴) → ℝ} {r : ℝ≥0∞}

theorem bdpStrictConsistency_eq_one_of_empty
    (he : strictConsBreakdownSet k d ℱ T L r = ∅) :
    bdpStrictConsistency k d ℱ T L r = 1 := by rw [bdpStrictConsistency_def, he]; simp

theorem fullBdpStrictConsistency_eq_one_of_empty
    (he : fullStrictConsBreakdownSet k d ℱ T L r = ∅) :
    fullBdpStrictConsistency k d ℱ T L r = 1 := by rw [fullBdpStrictConsistency_def, he]; simp

theorem bdpStrictConsistency_eq_sInf (hne : (strictConsBreakdownSet k d ℱ T L r).Nonempty) :
    bdpStrictConsistency k d ℱ T L r = sInf (strictConsBreakdownSet k d ℱ T L r) :=
  sInf_insert_one_eq (fun _ ↦ mem_strictConsBreakdownSet_bounds) hne

theorem fullBdpStrictConsistency_eq_sInf
    (hne : (fullStrictConsBreakdownSet k d ℱ T L r).Nonempty) :
    fullBdpStrictConsistency k d ℱ T L r = sInf (fullStrictConsBreakdownSet k d ℱ T L r) :=
  sInf_insert_one_eq (fun _ ↦ mem_fullStrictConsBreakdownSet_bounds) hne

theorem bdpStrictConsistency_le_of_mem {q : ℝ} (hq : q ∈ strictConsBreakdownSet k d ℱ T L r) :
    bdpStrictConsistency k d ℱ T L r ≤ q :=
  csInf_le (bddBelow_insert_one fun _ h ↦ (mem_strictConsBreakdownSet_bounds h).1) (Or.inr hq)

theorem fullBdpStrictConsistency_le_of_mem {q : ℝ}
    (hq : q ∈ fullStrictConsBreakdownSet k d ℱ T L r) :
    fullBdpStrictConsistency k d ℱ T L r ≤ q :=
  csInf_le (bddBelow_insert_one fun _ h ↦ (mem_fullStrictConsBreakdownSet_bounds h).1) (Or.inr hq)

theorem le_bdpStrictConsistency_of_forall {c : ℝ} (hc1 : c ≤ 1)
    (hc : ∀ q ∈ strictConsBreakdownSet k d ℱ T L r, c ≤ q) :
    c ≤ bdpStrictConsistency k d ℱ T L r :=
  le_csInf ⟨1, mem_insert 1 _⟩ fun _ hq ↦ hq.elim (fun h1 ↦ h1 ▸ hc1) (hc _)

theorem le_fullBdpStrictConsistency_of_forall {c : ℝ} (hc1 : c ≤ 1)
    (hc : ∀ q ∈ fullStrictConsBreakdownSet k d ℱ T L r, c ≤ q) :
    c ≤ fullBdpStrictConsistency k d ℱ T L r :=
  le_csInf ⟨1, mem_insert 1 _⟩ fun _ hq ↦ hq.elim (fun h1 ↦ h1 ▸ hc1) (hc _)

end ImplicitBdpAPI

/-- Bridge to `Errata.prop_fsbdpLE_equality_counterexample`: on `{N(μ, 1)}`, `|x - y|` has
exact strict-consistency BDP `1` (`r = 2, k = 1`) under `TauCeti.wassersteinEDist 1` while
`infSupScoreSet = ∅`. -/
theorem bdpStrictConsistency_wassersteinEDist_absLoss_eq_one :
    let ℱ_gauss : Set (Measure ℝ) := {P | ∃ μ : ℝ, P = gaussianReal μ 1}
    let T₁ : Measure (Fin 1 → ℝ) → Set ℝ :=
      fun P ↦ Statistics.meanMeasureSet (P.map (fun y : Fin 1 → ℝ ↦ y 0))
    let L₁ : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ |p.1 - p.2 0|
    bdpStrictConsistency 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 = 1 ∧
      fullBdpStrictConsistency 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 = 1 ∧
      infSupScoreSet 1 (TauCeti.wassersteinEDist 1) ℱ_gauss T₁ L₁ 2 = ∅ := by
  intro ℱ_gauss T₁ L₁; obtain ⟨hset, h1_full, hinf⟩ := prop_fsbdpLE_equality_counterexample
  refine ⟨by rw [bdpStrictConsistency_eq_sInf ⟨1, by rw [hset]; exact rfl⟩, hset, csInf_singleton],
    le_antisymm (fullBdpStrictConsistency_le_of_mem h1_full)
      (le_fullBdpStrictConsistency_of_forall le_rfl fun q hq ↦ ?_), hinf⟩
  rw [fullStrictConsBreakdownSet_def] at hq
  rcases hq with ⟨m, _, rfl, marg, hmarg, hbad⟩; interval_cases m; swap; · simp
  exfalso; rw [isContaminatedTuple_def] at hmarg; rcases hmarg with ⟨S, hS0, _, hclean⟩
  have h0_mem : marg 0 ∈ ℱ_gauss := (hclean 0 (by simp [Finset.card_eq_zero.mp hS0])).1
  have : IsProbabilityMeasure (marg 0) := (hclean 0 (by simp [Finset.card_eq_zero.mp hS0])).2
  have hsc := absLoss_isMeasureStrictlyConsistent_gauss
  have hcont : ∀ z : ℝ, Continuous (fun y : ℝ ↦ |z - y|) := fun z ↦ by fun_prop
  have hm0 : (Measure.pi marg).map (fun y : Fin 1 → ℝ ↦ y 0) = marg 0 :=
    pi_one_map_zero_general marg
  rcases hbad with hnot | ⟨t, ht, x, hx, hle⟩
  · refine hnot fun z ↦ (integrable_map_measure (hcont z).aestronglyMeasurable
      (measurable_pi_apply (0 : Fin 1)).aemeasurable).mp (hm0 ▸ hsc.integrable h0_mem z)
  · dsimp only [T₁] at ht hx; rw [Statistics.mem_meanMeasureSet_iff, hm0] at ht hx
    have hlt := hsc.expectedScore_lt h0_mem (Statistics.mem_meanMeasureSet_iff.mpr ht)
      fun h ↦ hx (Statistics.mem_meanMeasureSet_iff.mp h)
    have hmap_int : ∀ z : ℝ,
        ∫ y : Fin 1 → ℝ, |z - y 0| ∂Measure.pi marg = ∫ y : ℝ, |z - y| ∂marg 0 := fun z ↦ by
      simpa [hm0] using (integral_map (measurable_pi_apply (0 : Fin 1)).aemeasurable
        (hcont z).aestronglyMeasurable (μ := Measure.pi marg)).symm
    rw [hmap_int x, hmap_int t] at hle; exact absurd hle hlt.not_ge

/-- Bridge to `Errata.prop_fsbdpLE_upper_bound_counterexample`: on `{N(μ, 1)}` with `(x - y 0)²`
and `tvL2EDist` (`r = 1, k = 1`), no breakdown occurs (`fullStrictConsBreakdownSet = ∅` and
`fullBdpStrictConsistency = 1`) while `1 ∈ infSupScoreSet`. -/
theorem fullStrictConsBreakdownSet_tvL2EDist_sqLoss_empty :
    let ℱ_gauss : Set (Measure ℝ) := {P | ∃ μ : ℝ, P = gaussianReal μ 1}
    let T₁ : Measure (Fin 1 → ℝ) → Set ℝ :=
      fun P ↦ Statistics.meanMeasureSet (P.map (fun y : Fin 1 → ℝ ↦ y 0))
    let L₂ : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ (p.1 - p.2 0) ^ 2
    fullStrictConsBreakdownSet 1 tvL2EDist ℱ_gauss T₁ L₂ 1 = ∅ ∧
      fullBdpStrictConsistency 1 tvL2EDist ℱ_gauss T₁ L₂ 1 = 1 ∧
      (1 : ℝ) ∈ infSupScoreSet 1 tvL2EDist ℱ_gauss T₁ L₂ 1 := by
  intro ℱ_gauss T₁ L₂; obtain ⟨hempty, h1⟩ := prop_fsbdpLE_upper_bound_counterexample
  exact ⟨hempty, fullBdpStrictConsistency_eq_one_of_empty hempty, h1⟩

end BreakdownPointStrictConsistency

end Papers.arxiv_2405_09943

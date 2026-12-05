module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Stopped Spatial Filtrations and Fiberwise Conditional-Expectation Bounds

Sub-σ-algebra comparison lemmas, countable-partition indicator conditional-probability bounds, and
stopped filtrations `stoppedFiltration` for pathwise monotone `ℕ∞`-valued sequences adapted at
finite levels to a discrete filtration `𝒢 : Filtration ℕ mΩ`:

1. **Sub-σ-algebra conditional expectation bounds**: `ae_le_condExp_of_forall_setIntegral_le` and
   `ae_condExp_le_of_forall_setIntegral_le` compare an `m`-strongly measurable integrable function
   with `P[g | m]` from set-integral inequalities over `m`-measurable sets.
2. **Countable-partition indicator conditional-probability bounds**:
   `condExp_indicator_ae_ge_of_countable_partition` and
   `condExp_indicator_ae_le_of_countable_partition` deduce almost-sure lower and upper bounds on
   `P[A.indicator 1 | m]` over a countable disjoint union `⋃ n, E n` of `m`-measurable fibers.
3. **Stopped σ-algebras and stopped filtrations**:
   `stoppedSigma` and `stoppedFiltration` construct the stopped filtration associated with a
   pathwise monotone sequence `M : ℕ → Ω → ℕ∞` adapted at finite levels to `𝒢`, together with
   `ae_le_condExp_indicator_stoppedFiltration` and `ae_condExp_indicator_stoppedFiltration_le`.

## Main declarations

* `ae_le_condExp_of_forall_setIntegral_le`, `ae_condExp_le_of_forall_setIntegral_le`
* `condExp_indicator_ae_ge_of_countable_partition`,
  `condExp_indicator_ae_le_of_countable_partition`
* `stoppedSigma`, `stoppedFiltration`,
  `measurableSet_eq_coe_stoppedFiltration`, `measurableSet_lt_top_stoppedFiltration`,
  `measurable_stoppedFiltration`
* `ae_le_condExp_indicator_stoppedFiltration`, `ae_condExp_indicator_stoppedFiltration_le`

## Source correspondence

`revision1__1_.tex`:
* Stopped σ-algebra and conditional probability bounds in `\label{t:infirexists}`
  (lines 186–212) and Section 4 (lines 593–612, 672–698, 713–777).
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal Topology

section StoppedFiltration

/-- **Sub-σ-algebra conditional expectation lower bound**: if `f` is `m`-strongly measurable and
integrable, `g` is integrable, and `∫ ω in s, f ω ∂P ≤ ∫ ω in s, g ω ∂P` on every `m`-measurable
set `s`, then `f ≤ᵐ[P] P[g | m]`. -/
theorem ae_le_condExp_of_forall_setIntegral_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hf_m : StronglyMeasurable[m] f)
    (hle : ∀ s, MeasurableSet[m] s → ∫ ω in s, f ω ∂P ≤ ∫ ω in s, g ω ∂P) :
    f ≤ᵐ[P] P[g | m] := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hf_trim : Integrable f (P.trim hm) := hf.trim hm hf_m
  have hce_trim : Integrable (P[g | m]) (P.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  refine ae_of_ae_trim hm (ae_le_of_forall_setIntegral_le hf_trim hce_trim fun s hs _ ↦ ?_)
  rw [← setIntegral_trim hm hf_m hs, ← setIntegral_trim hm stronglyMeasurable_condExp hs,
    setIntegral_condExp hm hg hs]
  exact hle s hs

/-- **Sub-σ-algebra conditional expectation upper bound**: if `f` is `m`-strongly measurable and
integrable, `g` is integrable, and `∫ ω in s, g ω ∂P ≤ ∫ ω in s, f ω ∂P` on every `m`-measurable
set `s`, then `P[g | m] ≤ᵐ[P] f`. -/
theorem ae_condExp_le_of_forall_setIntegral_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) (hf_m : StronglyMeasurable[m] f)
    (hle : ∀ s, MeasurableSet[m] s → ∫ ω in s, g ω ∂P ≤ ∫ ω in s, f ω ∂P) :
    P[g | m] ≤ᵐ[P] f := by
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  have hf_trim : Integrable f (P.trim hm) := hf.trim hm hf_m
  have hce_trim : Integrable (P[g | m]) (P.trim hm) :=
    integrable_condExp.trim hm stronglyMeasurable_condExp
  refine ae_of_ae_trim hm (ae_le_of_forall_setIntegral_le hce_trim hf_trim fun s hs _ ↦ ?_)
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs, ← setIntegral_trim hm hf_m hs,
    setIntegral_condExp hm hg hs]
  exact hle s hs

private lemma measureReal_iUnion_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {S : ℕ → Set Ω} (hmeas : ∀ n, MeasurableSet (S n))
    (hdisj : Pairwise (Disjoint on S)) :
    Summable (fun n ↦ P.real (S n)) ∧ P.real (⋃ n, S n) = ∑' n, P.real (S n) := by
  have htsum_ne : (∑' n, P (S n)) ≠ ∞ := by
    rw [← measure_iUnion hdisj hmeas]
    exact measure_ne_top P _
  have hsum : Summable (fun n ↦ P.real (S n)) := by
    simpa only [measureReal_def] using ENNReal.summable_toReal htsum_ne
  refine ⟨hsum, ?_⟩
  rw [measureReal_def, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top P (S n)]
  rfl

/-- **Countable-partition conditional probability lower bound**: if `G = ⋃ n : ℕ, E n` is a
pairwise disjoint union of `m`-measurable sets and `c * P.real S ≤ P.real (A ∩ S)` on every
`m`-measurable subset `S ⊆ E n`, then almost surely `ω ∈ G → c ≤ P[A.indicator 1 | m] ω`. -/
theorem condExp_indicator_ae_ge_of_countable_partition {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} {A : Set Ω} {c : ℝ}
    (hE_meas : ∀ n, MeasurableSet[m] (E n)) (hE_disj : Pairwise (Disjoint on E))
    (hA_meas : MeasurableSet A)
    (hbound : ∀ n (S : Set Ω), MeasurableSet[m] S → S ⊆ E n → c * P.real S ≤ P.real (A ∩ S)) :
    ∀ᵐ ω ∂P, ω ∈ (⋃ n, E n) → c ≤ P[A.indicator (1 : Ω → ℝ) | m] ω := by
  classical
  let G : Set Ω := ⋃ n, E n
  have hG_m : MeasurableSet[m] G := MeasurableSet.iUnion hE_meas
  have hG : MeasurableSet G := hm G hG_m
  let Y : Ω → ℝ := P[A.indicator (1 : Ω → ℝ) | m]
  let f : Ω → ℝ := G.piecewise (fun _ ↦ c) Y
  have hg_int : Integrable (A.indicator (1 : Ω → ℝ)) P := (integrable_const 1).indicator hA_meas
  have hf_int : Integrable f P :=
    Integrable.piecewise hG.nullMeasurableSet (integrable_const c).integrableOn
      integrable_condExp.integrableOn
  have hf_m : StronglyMeasurable[m] f :=
    StronglyMeasurable.piecewise hG_m stronglyMeasurable_const stronglyMeasurable_condExp
  have hle : f ≤ᵐ[P] Y := by
    refine ae_le_condExp_of_forall_setIntegral_le hm hf_int hg_int hf_m fun U hU_m ↦ ?_
    have hUG_m : MeasurableSet[m] (U ∩ G) := hU_m.inter hG_m
    have hUGc_m : MeasurableSet[m] (U ∩ Gᶜ) := hU_m.inter hG_m.compl
    have hUG : MeasurableSet (U ∩ G) := hm _ hUG_m
    have hUGc : MeasurableSet (U ∩ Gᶜ) := hm _ hUGc_m
    have hsplit_U : U = (U ∩ G) ∪ (U ∩ Gᶜ) := (Set.inter_union_compl U G).symm
    have hdisj_U : Disjoint (U ∩ G) (U ∩ Gᶜ) :=
      disjoint_compl_right.mono inter_subset_right inter_subset_right
    rw [hsplit_U, setIntegral_union hdisj_U hUGc hf_int.integrableOn hf_int.integrableOn,
      setIntegral_union hdisj_U hUGc hg_int.integrableOn hg_int.integrableOn]
    have h_on_Gc : ∫ ω in U ∩ Gᶜ, f ω ∂P = ∫ ω in U ∩ Gᶜ, A.indicator (1 : Ω → ℝ) ω ∂P := by
      have heq : EqOn f Y (U ∩ Gᶜ) := fun ω hω ↦ piecewise_eq_of_notMem _ _ _ hω.2
      rw [setIntegral_congr_fun hUGc heq, setIntegral_condExp hm hg_int hUGc_m]
    have h_on_G_lhs : ∫ ω in U ∩ G, f ω ∂P = c * P.real (U ∩ G) := by
      have heq : EqOn f (fun _ ↦ c) (U ∩ G) := fun ω hω ↦ piecewise_eq_of_mem _ _ _ hω.2
      rw [setIntegral_congr_fun hUG heq, setIntegral_const, smul_eq_mul, mul_comm]
    have h_on_G_rhs : ∫ ω in U ∩ G, A.indicator (1 : Ω → ℝ) ω ∂P = P.real (A ∩ (U ∩ G)) := by
      rw [setIntegral_indicator hA_meas]
      simp [Set.inter_comm]
    rw [h_on_Gc, h_on_G_lhs, h_on_G_rhs]
    have hpart_UG : U ∩ G = ⋃ n, U ∩ E n := by simp [G, inter_iUnion]
    have hpart_AUG : A ∩ (U ∩ G) = ⋃ n, A ∩ (U ∩ E n) := by simp [G, inter_iUnion]
    have hdisj_UE : Pairwise (Disjoint on fun n ↦ U ∩ E n) :=
      fun i j hij ↦ (hE_disj hij).mono inter_subset_right inter_subset_right
    have hdisj_AUE : Pairwise (Disjoint on fun n ↦ A ∩ (U ∩ E n)) :=
      fun i j hij ↦ (hdisj_UE hij).mono inter_subset_right inter_subset_right
    obtain ⟨hsum1, htsum1⟩ :=
      measureReal_iUnion_eq_tsum (P := P) (fun n ↦ hm _ (hU_m.inter (hE_meas n))) hdisj_UE
    obtain ⟨hsum2, htsum2⟩ :=
      measureReal_iUnion_eq_tsum (P := P)
        (fun n ↦ hA_meas.inter (hm _ (hU_m.inter (hE_meas n)))) hdisj_AUE
    have h_ineq : c * P.real (U ∩ G) ≤ P.real (A ∩ (U ∩ G)) := by
      rw [hpart_AUG, hpart_UG, htsum1, htsum2, ← tsum_mul_left]
      exact (hsum1.mul_left c).tsum_le_tsum
        (fun n ↦ hbound n (U ∩ E n) (hU_m.inter (hE_meas n)) inter_subset_right) hsum2
    linarith
  filter_upwards [hle] with ω hω hmem
  have hfω : f ω = c := piecewise_eq_of_mem _ _ _ hmem
  exact hfω ▸ hω

/-- **Countable-partition conditional probability upper bound**: if `G = ⋃ n : ℕ, E n` is a
pairwise disjoint union of `m`-measurable sets and `P.real (A ∩ S) ≤ b * P.real S` on every
`m`-measurable subset `S ⊆ E n`, then almost surely `ω ∈ G → P[A.indicator 1 | m] ω ≤ b`. -/
theorem condExp_indicator_ae_le_of_countable_partition {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω} {A : Set Ω} {b : ℝ}
    (hE_meas : ∀ n, MeasurableSet[m] (E n)) (hE_disj : Pairwise (Disjoint on E))
    (hA_meas : MeasurableSet A)
    (hbound : ∀ n (S : Set Ω), MeasurableSet[m] S → S ⊆ E n → P.real (A ∩ S) ≤ b * P.real S) :
    ∀ᵐ ω ∂P, ω ∈ (⋃ n, E n) → P[A.indicator (1 : Ω → ℝ) | m] ω ≤ b := by
  classical
  let G : Set Ω := ⋃ n, E n
  have hG_m : MeasurableSet[m] G := MeasurableSet.iUnion hE_meas
  have hG : MeasurableSet G := hm G hG_m
  let Y : Ω → ℝ := P[A.indicator (1 : Ω → ℝ) | m]
  let f : Ω → ℝ := G.piecewise (fun _ ↦ b) Y
  have hg_int : Integrable (A.indicator (1 : Ω → ℝ)) P := (integrable_const 1).indicator hA_meas
  have hf_int : Integrable f P :=
    Integrable.piecewise hG.nullMeasurableSet (integrable_const b).integrableOn
      integrable_condExp.integrableOn
  have hf_m : StronglyMeasurable[m] f :=
    StronglyMeasurable.piecewise hG_m stronglyMeasurable_const stronglyMeasurable_condExp
  have hle : Y ≤ᵐ[P] f := by
    refine ae_condExp_le_of_forall_setIntegral_le hm hf_int hg_int hf_m fun U hU_m ↦ ?_
    have hUG_m : MeasurableSet[m] (U ∩ G) := hU_m.inter hG_m
    have hUGc_m : MeasurableSet[m] (U ∩ Gᶜ) := hU_m.inter hG_m.compl
    have hUG : MeasurableSet (U ∩ G) := hm _ hUG_m
    have hUGc : MeasurableSet (U ∩ Gᶜ) := hm _ hUGc_m
    have hsplit_U : U = (U ∩ G) ∪ (U ∩ Gᶜ) := (Set.inter_union_compl U G).symm
    have hdisj_U : Disjoint (U ∩ G) (U ∩ Gᶜ) :=
      disjoint_compl_right.mono inter_subset_right inter_subset_right
    rw [hsplit_U, setIntegral_union hdisj_U hUGc hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hdisj_U hUGc hf_int.integrableOn hf_int.integrableOn]
    have h_on_Gc : ∫ ω in U ∩ Gᶜ, A.indicator (1 : Ω → ℝ) ω ∂P = ∫ ω in U ∩ Gᶜ, f ω ∂P := by
      have heq : EqOn f Y (U ∩ Gᶜ) := fun ω hω ↦ piecewise_eq_of_notMem _ _ _ hω.2
      rw [setIntegral_congr_fun hUGc heq, setIntegral_condExp hm hg_int hUGc_m]
    have h_on_G_rhs : ∫ ω in U ∩ G, f ω ∂P = b * P.real (U ∩ G) := by
      have heq : EqOn f (fun _ ↦ b) (U ∩ G) := fun ω hω ↦ piecewise_eq_of_mem _ _ _ hω.2
      rw [setIntegral_congr_fun hUG heq, setIntegral_const, smul_eq_mul, mul_comm]
    have h_on_G_lhs : ∫ ω in U ∩ G, A.indicator (1 : Ω → ℝ) ω ∂P = P.real (A ∩ (U ∩ G)) := by
      rw [setIntegral_indicator hA_meas]
      simp [Set.inter_comm]
    rw [h_on_Gc, h_on_G_lhs, h_on_G_rhs]
    have hpart_UG : U ∩ G = ⋃ n, U ∩ E n := by simp [G, inter_iUnion]
    have hpart_AUG : A ∩ (U ∩ G) = ⋃ n, A ∩ (U ∩ E n) := by simp [G, inter_iUnion]
    have hdisj_UE : Pairwise (Disjoint on fun n ↦ U ∩ E n) :=
      fun i j hij ↦ (hE_disj hij).mono inter_subset_right inter_subset_right
    have hdisj_AUE : Pairwise (Disjoint on fun n ↦ A ∩ (U ∩ E n)) :=
      fun i j hij ↦ (hdisj_UE hij).mono inter_subset_right inter_subset_right
    obtain ⟨hsum1, htsum1⟩ :=
      measureReal_iUnion_eq_tsum (P := P) (fun n ↦ hm _ (hU_m.inter (hE_meas n))) hdisj_UE
    obtain ⟨hsum2, htsum2⟩ :=
      measureReal_iUnion_eq_tsum (P := P)
        (fun n ↦ hA_meas.inter (hm _ (hU_m.inter (hE_meas n)))) hdisj_AUE
    have h_ineq : P.real (A ∩ (U ∩ G)) ≤ b * P.real (U ∩ G) := by
      rw [hpart_AUG, hpart_UG, htsum1, htsum2, ← tsum_mul_left]
      exact hsum2.tsum_le_tsum
        (fun n ↦ hbound n (U ∩ E n) (hU_m.inter (hE_meas n)) inter_subset_right) (hsum1.mul_left b)
    linarith
  filter_upwards [hle] with ω hω hmem
  have hfω : f ω = b := piecewise_eq_of_mem _ _ _ hmem
  exact hfω ▸ hω

/-- Stopped σ-algebra at an `ℕ∞`-valued random variable `τ : Ω → ℕ∞` with respect to a filtration
`𝒢 : Filtration ℕ mΩ`, consisting of `mΩ`-measurable sets `S` such that `S ∩ {τ = m}` is
`𝒢 m`-measurable for every finite `m : ℕ`. -/
@[instance_reducible]
def stoppedSigma {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ) (τ : Ω → ℕ∞)
    (hadapt : ∀ m : ℕ, MeasurableSet[𝒢 m] {ω | τ ω = (m : ℕ∞)}) : MeasurableSpace Ω where
  MeasurableSet' S := MeasurableSet[mΩ] S ∧ ∀ m : ℕ, MeasurableSet[𝒢 m] (S ∩ {ω | τ ω = (m : ℕ∞)})
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ ↦ by simp⟩
  measurableSet_compl := by
    rintro S ⟨hS, hSm⟩
    refine ⟨hS.compl, fun m ↦ ?_⟩
    have heq : Sᶜ ∩ {ω | τ ω = (m : ℕ∞)} = {ω | τ ω = (m : ℕ∞)} \ (S ∩ {ω | τ ω = (m : ℕ∞)}) := by
      ext ω; simp [and_comm]
    rw [heq]
    exact (hadapt m).diff (hSm m)
  measurableSet_iUnion := by
    intro f hf
    refine ⟨MeasurableSet.iUnion fun i ↦ (hf i).1, fun m ↦ ?_⟩
    have heq : (⋃ i, f i) ∩ {ω | τ ω = (m : ℕ∞)} = ⋃ i, f i ∩ {ω | τ ω = (m : ℕ∞)} :=
      iUnion_inter _ _
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦ (hf i).2 m

/-- Definitional expansion of `stoppedSigma`. -/
theorem stoppedSigma_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ) (τ : Ω → ℕ∞)
    (hadapt : ∀ m : ℕ, MeasurableSet[𝒢 m] {ω | τ ω = (m : ℕ∞)}) (S : Set Ω) :
    MeasurableSet[stoppedSigma 𝒢 τ hadapt] S ↔
      MeasurableSet[mΩ] S ∧ ∀ m : ℕ, MeasurableSet[𝒢 m] (S ∩ {ω | τ ω = (m : ℕ∞)}) := by
  unfold stoppedSigma; rfl

@[simp]
theorem measurableSet_stoppedSigma_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ)
    (τ : Ω → ℕ∞) (hadapt : ∀ m : ℕ, MeasurableSet[𝒢 m] {ω | τ ω = (m : ℕ∞)}) (S : Set Ω) :
    MeasurableSet[stoppedSigma 𝒢 τ hadapt] S ↔
      MeasurableSet[mΩ] S ∧ ∀ m : ℕ, MeasurableSet[𝒢 m] (S ∩ {ω | τ ω = (m : ℕ∞)}) := by
  unfold stoppedSigma; rfl

/-- Stopped filtration `k ↦ stoppedSigma 𝒢 (M k) (hadapt k)` associated with a pathwise monotone
sequence `M : ℕ → Ω → ℕ∞` adapted at finite levels to a filtration `𝒢 : Filtration ℕ mΩ`. -/
def stoppedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℕ∞) (hmono : ∀ k ω, M k ω ≤ M (k + 1) ω)
    (hadapt : ∀ k (m : ℕ), MeasurableSet[𝒢 m] {ω | M k ω = (m : ℕ∞)}) : Filtration ℕ mΩ where
  seq k := stoppedSigma 𝒢 (M k) (hadapt k)
  le' _ _ hS := hS.1
  mono' := by
    refine monotone_nat_of_le_succ fun k S ⟨hS, hSm⟩ ↦ ⟨hS, fun m' ↦ ?_⟩
    have heq : S ∩ {ω | M (k + 1) ω = (m' : ℕ∞)} =
        ⋃ m ∈ Finset.range (m' + 1),
          (S ∩ {ω | M k ω = (m : ℕ∞)}) ∩ {ω | M (k + 1) ω = (m' : ℕ∞)} := by
      ext ω
      simp only [mem_inter_iff, mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hSω, hm'⟩
        have hle : M k ω ≤ (m' : ℕ∞) := hm' ▸ hmono k ω
        have hne : M k ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m') hle
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
        have hmm' : m ≤ m' := Nat.cast_le.mp (hm ▸ hle)
        exact ⟨m, Nat.lt_succ_of_le hmm', ⟨hSω, hm.symm⟩, hm'⟩
      · rintro ⟨_, _, ⟨hSω, _⟩, hm'⟩
        exact ⟨hSω, hm'⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
    have hmm' : m ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact (𝒢.mono hmm' _ (hSm m)).inter (hadapt (k + 1) m')

/-- Definitional sequence of `stoppedFiltration`. -/
theorem stoppedFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℕ∞) (hmono : ∀ k ω, M k ω ≤ M (k + 1) ω)
    (hadapt : ∀ k (m : ℕ), MeasurableSet[𝒢 m] {ω | M k ω = (m : ℕ∞)}) :
    (stoppedFiltration 𝒢 M hmono hadapt : ℕ → MeasurableSpace Ω) =
      fun k ↦ stoppedSigma 𝒢 (M k) (hadapt k) := by
  unfold stoppedFiltration; rfl

@[simp, grind =]
theorem stoppedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (𝒢 : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℕ∞) (hmono : ∀ k ω, M k ω ≤ M (k + 1) ω)
    (hadapt : ∀ k (m : ℕ), MeasurableSet[𝒢 m] {ω | M k ω = (m : ℕ∞)}) (k : ℕ) :
    stoppedFiltration 𝒢 M hmono hadapt k = stoppedSigma 𝒢 (M k) (hadapt k) := by
  unfold stoppedFiltration; rfl

theorem measurableSet_stoppedFiltration_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (M : ℕ → Ω → ℕ∞) (hmono : ∀ k ω, M k ω ≤ M (k + 1) ω)
    (hadapt : ∀ k (m : ℕ), MeasurableSet[𝒢 m] {ω | M k ω = (m : ℕ∞)}) (k : ℕ) (S : Set Ω) :
    MeasurableSet[stoppedFiltration 𝒢 M hmono hadapt k] S ↔
      MeasurableSet[mΩ] S ∧ ∀ m : ℕ, MeasurableSet[𝒢 m] (S ∩ {ω | M k ω = (m : ℕ∞)}) := by
  rw [stoppedFiltration_apply, measurableSet_stoppedSigma_iff]

/-- Each finite level set `{ω | M k ω = (m : ℕ∞)}` is measurable in
`stoppedFiltration 𝒢 M ... k`. -/
theorem measurableSet_eq_coe_stoppedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (M : ℕ → Ω → ℕ∞) (hmono : ∀ k ω, M k ω ≤ M (k + 1) ω)
    (hadapt : ∀ k (m : ℕ), MeasurableSet[𝒢 m] {ω | M k ω = (m : ℕ∞)}) (k m : ℕ) :
    MeasurableSet[stoppedFiltration 𝒢 M hmono hadapt k] {ω | M k ω = (m : ℕ∞)} := by
  rw [measurableSet_stoppedFiltration_iff]
  refine ⟨𝒢.le m _ (hadapt k m), fun m' ↦ ?_⟩
  by_cases h : m = m'
  · subst h
    simpa only [inter_self] using hadapt k m
  · have hemp : {ω | M k ω = (m : ℕ∞)} ∩ {ω | M k ω = (m' : ℕ∞)} = ∅ := by
      ext ω
      simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hm hm'
      exact h (Nat.cast_injective (hm.symm.trans hm'))
    rw [hemp]
    exact @MeasurableSet.empty _ (𝒢 m')

/-- The finiteness event `{ω | M k ω < ⊤}` is measurable in `stoppedFiltration 𝒢 M ... k`. -/
theorem measurableSet_lt_top_stoppedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (M : ℕ → Ω → ℕ∞) (hmono : ∀ k ω, M k ω ≤ M (k + 1) ω)
    (hadapt : ∀ k (m : ℕ), MeasurableSet[𝒢 m] {ω | M k ω = (m : ℕ∞)}) (k : ℕ) :
    MeasurableSet[stoppedFiltration 𝒢 M hmono hadapt k] {ω | M k ω < ⊤} := by
  have heq : {ω | M k ω < ⊤} = ⋃ m : ℕ, {ω | M k ω = (m : ℕ∞)} := by
    ext ω
    simp [lt_top_iff_ne_top, ENat.ne_top_iff_exists, eq_comm]
  rw [heq]
  exact @MeasurableSet.iUnion _ _ (stoppedFiltration 𝒢 M hmono hadapt k) _ _ fun m ↦
    measurableSet_eq_coe_stoppedFiltration 𝒢 M hmono hadapt k m

/-- `M k` itself is measurable from `stoppedFiltration 𝒢 M ... k` into `ℕ∞`. -/
theorem measurable_stoppedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℕ mΩ) (M : ℕ → Ω → ℕ∞) (hmono : ∀ k ω, M k ω ≤ M (k + 1) ω)
    (hadapt : ∀ k (m : ℕ), MeasurableSet[𝒢 m] {ω | M k ω = (m : ℕ∞)}) (k : ℕ) :
    Measurable[stoppedFiltration 𝒢 M hmono hadapt k] (M k) := by
  classical
  let mS := stoppedFiltration 𝒢 M hmono hadapt k
  intro U _
  have hpre : M k ⁻¹' U =
      (if (⊤ : ℕ∞) ∈ U then {ω | M k ω < ⊤}ᶜ else ∅) ∪
        ⋃ m : ℕ, if (m : ℕ∞) ∈ U then {ω | M k ω = (m : ℕ∞)} else ∅ := by
    ext ω
    change M k ω ∈ U ↔ _
    rw [Set.mem_union, Set.mem_iUnion]
    rcases eq_or_ne (M k ω) ⊤ with htop | hne
    · simp [htop, ENat.top_ne_natCast]
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      have hm' : M k ω = (m : ℕ∞) := hm.symm
      constructor
      · intro hU
        refine Or.inr ⟨m, ?_⟩
        rw [hm'] at hU
        simp [hU, hm']
      · rintro (ht | ⟨m', hm'U⟩)
        · split_ifs at ht with htopU
          · simp [hm'] at ht
          · exact False.elim ht
        · split_ifs at hm'U with hm'in
          · have h_eq : M k ω = (m' : ℕ∞) := hm'U
            rwa [h_eq]
          · exact False.elim hm'U
  rw [hpre]
  have htop_m : MeasurableSet[mS] (if (⊤ : ℕ∞) ∈ U then {ω | M k ω < ⊤}ᶜ else ∅) := by
    split_ifs
    · exact (measurableSet_lt_top_stoppedFiltration 𝒢 M hmono hadapt k).compl
    · exact @MeasurableSet.empty _ mS
  refine htop_m.union (@MeasurableSet.iUnion _ _ mS _ _ fun m ↦ ?_)
  split_ifs
  · exact measurableSet_eq_coe_stoppedFiltration 𝒢 M hmono hadapt k m
  · exact @MeasurableSet.empty _ mS

/-- **Fiberwise conditional-expectation lower bound on `stoppedFiltration`**: if
`G ⊆ {ω | M k ω < ⊤}` is `(stoppedFiltration 𝒢 M ...) k`-measurable, `A` is `mΩ`-measurable, and
`c * P.real S ≤ P.real (A ∩ S)` on every `𝒢 m`-measurable subset
`S ⊆ G ∩ {ω | M k ω = (m : ℕ∞)}`, then almost surely
`ω ∈ G → c ≤ P[A.indicator 1 | stoppedFiltration 𝒢 M ... k] ω`. -/
theorem ae_le_condExp_indicator_stoppedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) (M : ℕ → Ω → ℕ∞)
    (hmono : ∀ k ω, M k ω ≤ M (k + 1) ω)
    (hadapt : ∀ k (m : ℕ), MeasurableSet[𝒢 m] {ω | M k ω = (m : ℕ∞)})
    {k : ℕ} {G A : Set Ω} {c : ℝ}
    (hG_sub : G ⊆ {ω | M k ω < ⊤})
    (hG_meas : MeasurableSet[stoppedFiltration 𝒢 M hmono hadapt k] G)
    (hA_meas : MeasurableSet[mΩ] A)
    (hbound : ∀ (m : ℕ) (S : Set Ω), MeasurableSet[𝒢 m] S →
      S ⊆ G ∩ {ω | M k ω = (m : ℕ∞)} → c * P.real S ≤ P.real (A ∩ S)) :
    ∀ᵐ ω ∂P, ω ∈ G → c ≤ P[A.indicator (1 : Ω → ℝ) | stoppedFiltration 𝒢 M hmono hadapt k] ω := by
  let ℱ := stoppedFiltration 𝒢 M hmono hadapt
  let E : ℕ → Set Ω := fun m ↦ G ∩ {ω | M k ω = (m : ℕ∞)}
  have hG_eq : G = ⋃ m : ℕ, E m := by
    ext ω
    simp only [E, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      have hne : M k ω ≠ ⊤ := lt_top_iff_ne_top.mp (hG_sub hω)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      exact ⟨m, hω, hm.symm⟩
    · rintro ⟨_, hω, _⟩
      exact hω
  have hE_meas : ∀ m, MeasurableSet[ℱ k] (E m) := fun m ↦
    hG_meas.inter (measurableSet_eq_coe_stoppedFiltration 𝒢 M hmono hadapt k m)
  have hE_disj : Pairwise (Disjoint on E) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
    exact hne (Nat.cast_injective (h₁.2.symm.trans h₂.2))
  have hae := condExp_indicator_ae_ge_of_countable_partition (ℱ.le k) hE_meas hE_disj hA_meas
    fun m S hS_ℱ hS_sub ↦ by
      have hS_eq : S ∩ {ω | M k ω = (m : ℕ∞)} = S :=
        inter_eq_left.mpr fun ω hω ↦ (hS_sub hω).2
      have hS_𝒢 : MeasurableSet[𝒢 m] S :=
        hS_eq ▸ ((measurableSet_stoppedFiltration_iff 𝒢 M hmono hadapt k S).mp hS_ℱ).2 m
      exact hbound m S hS_𝒢 hS_sub
  rwa [← hG_eq] at hae

/-- **Fiberwise conditional-expectation upper bound on `stoppedFiltration`**: if
`G ⊆ {ω | M k ω < ⊤}` is `(stoppedFiltration 𝒢 M ...) k`-measurable, `A` is `mΩ`-measurable, and
`P.real (A ∩ S) ≤ b * P.real S` on every `𝒢 m`-measurable subset
`S ⊆ G ∩ {ω | M k ω = (m : ℕ∞)}`, then almost surely
`ω ∈ G → P[A.indicator 1 | stoppedFiltration 𝒢 M ... k] ω ≤ b`. -/
theorem ae_condExp_indicator_stoppedFiltration_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (𝒢 : Filtration ℕ mΩ) (M : ℕ → Ω → ℕ∞)
    (hmono : ∀ k ω, M k ω ≤ M (k + 1) ω)
    (hadapt : ∀ k (m : ℕ), MeasurableSet[𝒢 m] {ω | M k ω = (m : ℕ∞)})
    {k : ℕ} {G A : Set Ω} {b : ℝ}
    (hG_sub : G ⊆ {ω | M k ω < ⊤})
    (hG_meas : MeasurableSet[stoppedFiltration 𝒢 M hmono hadapt k] G)
    (hA_meas : MeasurableSet[mΩ] A)
    (hbound : ∀ (m : ℕ) (S : Set Ω), MeasurableSet[𝒢 m] S →
      S ⊆ G ∩ {ω | M k ω = (m : ℕ∞)} → P.real (A ∩ S) ≤ b * P.real S) :
    ∀ᵐ ω ∂P, ω ∈ G → P[A.indicator (1 : Ω → ℝ) | stoppedFiltration 𝒢 M hmono hadapt k] ω ≤ b := by
  let ℱ := stoppedFiltration 𝒢 M hmono hadapt
  let E : ℕ → Set Ω := fun m ↦ G ∩ {ω | M k ω = (m : ℕ∞)}
  have hG_eq : G = ⋃ m : ℕ, E m := by
    ext ω
    simp only [E, mem_iUnion, mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hω
      have hne : M k ω ≠ ⊤ := lt_top_iff_ne_top.mp (hG_sub hω)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
      exact ⟨m, hω, hm.symm⟩
    · rintro ⟨_, hω, _⟩
      exact hω
  have hE_meas : ∀ m, MeasurableSet[ℱ k] (E m) := fun m ↦
    hG_meas.inter (measurableSet_eq_coe_stoppedFiltration 𝒢 M hmono hadapt k m)
  have hE_disj : Pairwise (Disjoint on E) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ ?_
    exact hne (Nat.cast_injective (h₁.2.symm.trans h₂.2))
  have hae := condExp_indicator_ae_le_of_countable_partition (ℱ.le k) hE_meas hE_disj hA_meas
    fun m S hS_ℱ hS_sub ↦ by
      have hS_eq : S ∩ {ω | M k ω = (m : ℕ∞)} = S :=
        inter_eq_left.mpr fun ω hω ↦ (hS_sub hω).2
      have hS_𝒢 : MeasurableSet[𝒢 m] S :=
        hS_eq ▸ ((measurableSet_stoppedFiltration_iff 𝒢 M hmono hadapt k S).mp hS_ℱ).2 m
      exact hbound m S hS_𝒢 hS_sub
  rwa [← hG_eq] at hae

end StoppedFiltration

end Papers.arxiv_2411_13419

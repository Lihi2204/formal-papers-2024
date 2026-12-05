module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Zhang, Ercai Chen, Xiaoyao Zhou,
   "Multifractal level sets and metric mean dimension with potential", arXiv:2407.15027,
   https://arxiv.org/abs/2407.15027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15027.PackingLevelSet
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.RomagnoliCoverEntropy
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ErgodicDisintegration
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.KatokCoverEntropy

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.ShapiraCoverEntropy
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.Floor

/-!
# Ergodic Scale-Entropy Bridges, Scaled Covering Sums, and Finite Ergodic Approximation

This module formalizes under standard Lean axioms the measure-theoretic entropy and ergodic
approximation lemmas for Bowen metric mean dimension with potential on Birkhoff level sets:
1. Scale–open-cover entropy sandwiches for `romagnoliOpenCoverEntropy` on standard Borel systems
   and `openCoverMeasureEntropy` for homeomorphisms of compact metric Borel spaces.
2. Scaled potential covering sums (`scaledSpanSum`, `scaledSepSum`, `katokScaledSpanSum`) and their
   spanning-vs-separated inequalities.
3. Ergodic lower and upper scale-entropy bounds for `katokScaledSpanSum` with potential oscillation
   `- potentialOsc ψ ε * Real.log (1 / ε)` and `ψ ≥ 0` specialization.
4. Finite ergodic convex-combination approximations preserving `h + β * ∫ ψ` from below while
   approximating `∫ φ` within `δ`.
5. Uniform Birkhoff tail sets via Egorov's theorem and simultaneous finite-family ergodic separated
   block sets (`exists_ergodic_sep_finset_pot_ge`) with zero potential-oscillation loss.

## Main declarations

- `Papers.arxiv_2407_15027.romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy`,
  `Papers.arxiv_2407_15027.katok_romagnoliOpenCoverEntropy_sandwich`,
  `Papers.arxiv_2407_15027.katok_romagnoliOpenCoverEntropy_sandwich_of_diam_lt`,
  `Papers.arxiv_2407_15027.openCoverMeasureEntropy_le_katokLowerScaleEntropy_homeomorph`,
  `Papers.arxiv_2407_15027.katok_openCoverMeasureEntropy_sandwich_homeomorph`,
  `Papers.arxiv_2407_15027.katok_openCoverMeasureEntropy_sandwich_homeomorph_of_diam_lt`.
- `Papers.arxiv_2407_15027.scaledSpanSum`, `Papers.arxiv_2407_15027.scaledSepSum`,
  `Papers.arxiv_2407_15027.katokScaledSpanSum`,
  `Papers.arxiv_2407_15027.katokScaledSpanSum_le_scaledSpanSum`,
  `Papers.arxiv_2407_15027.scaledSpanSum_le_scaledSepSum`.
- `Papers.arxiv_2407_15027.katokLowerScaleEntropy_add_le_liminf_katokScaledSpanSum`,
  `Papers.arxiv_2407_15027.katokUpperScaleEntropy_add_le_limsup_katokScaledSpanSum`,
  `Papers.arxiv_2407_15027.katokLowerScaleEntropy_add_four_mul_le_liminf_katokScaledSpanSum`,
  `Papers.arxiv_2407_15027.katokUpperScaleEntropy_add_four_mul_le_limsup_katokScaledSpanSum`.
- `Papers.arxiv_2407_15027.exists_ergodic_convex_comb_romagnoli_pot`,
  `Papers.arxiv_2407_15027.exists_ergodic_convex_comb_openCover_pot`.
- `Papers.arxiv_2407_15027.exists_ergodic_birkhoff_tail_set`,
  `Papers.arxiv_2407_15027.exists_ergodic_sep_finset_pot_ge`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15027v1`):
- §3, `\label{lem 3.3}` (`main.tex` lines 616–623): scale–open-cover entropy sandwiches.
- §3 (`main.tex` lines 624–631): `scaledSpanSum`, `scaledSepSum`, `katokScaledSpanSum`.
- §3, `\label{lem 3.4}` (`main.tex` lines 633–637): ergodic scale-entropy bounds for
  `katokScaledSpanSum`.
- §3, `\label{lem 3.6}` (`main.tex` lines 656–693): `exists_ergodic_convex_comb_romagnoli_pot`,
  `exists_ergodic_convex_comb_openCover_pot`.
- §3, `\label{lem 3.7}` (`main.tex` lines 694–726): `exists_ergodic_birkhoff_tail_set`,
  `exists_ergodic_sep_finset_pot_ge`.

## Formalization Notes

- In `\label{lem 3.3}`, the `openCoverMeasureEntropy` sandwich requires invertibility of the map
  (`Papers/arxiv_2407_15027/ScaleCounterexamples.lean`), whereas `romagnoliOpenCoverEntropy` holds
  for general measurable maps; with open Bowen balls, non-strict diameter `≤ ε₁` gives the lower
  bound at every `ε₁' > ε₁` (or at `ε₁` itself under strict `Metric.diam U < ε₁`).
- In `\label{lem 3.4}`, `(δ, ε)` in `h̲_μ, h̄_μ` are transposed relative to line 617, comparing
  `S_n ψ` across `(n, ε)`-balls subtracts `potentialOsc ψ ε * Real.log (1 / ε)`, and replacing
  `Real.log (1 / ε)` by `Real.log (1 / (4 * ε))` uses the Section 2.2 reduction `ψ ≥ 0`.
- In `\label{lem 3.6}`, the proof (line 689) and application (lines 752–753) bound
  `h_μ + β ∫ ψ dμ` directly by the convex sum `∑_i λ_i (h_{ν_i} + β ∫ ψ dν_i)`.
-/

public section

namespace Papers.arxiv_2407_15027

open Set Filter Function Topology Bornology ENNReal ExpGrowth MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory Topology

/-! ## Private Helpers -/

section PrivateHelpers

private noncomputable def addRealIsoMeasEnt (c : ℝ) : EReal ≃o EReal where
  toFun a := a + (c : EReal)
  invFun a := a - (c : EReal)
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [← EReal.coe_add]

private lemma limsup_add_real_measEnt {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    limsup (fun x ↦ u x + (c : EReal)) l = limsup u l + (c : EReal) :=
  ((addRealIsoMeasEnt c).limsup_apply).symm

private lemma liminf_add_real_measEnt {α : Type*} {l : Filter α} (u : α → EReal) (c : ℝ) :
    liminf (fun x ↦ u x + (c : EReal)) l = liminf u l + (c : EReal) :=
  ((addRealIsoMeasEnt c).liminf_apply).symm

private lemma ereal_add_div_pos_measEnt (a : EReal) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    (a + ((c * d : ℝ) : EReal)) / (d : EReal) = a / (d : EReal) + (c : EReal) := by
  have hd_er : (0 : EReal) < (d : EReal) := EReal.coe_pos.mpr hd
  have hd_top : (d : EReal) ≠ ⊤ := EReal.coe_ne_top d
  cases a with
  | bot => rw [EReal.bot_add, EReal.bot_div_of_pos_ne_top hd_er hd_top, EReal.bot_add]
  | top => rw [EReal.top_add_coe, EReal.top_div_of_pos_ne_top hd_er hd_top, EReal.top_add_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add]
    congr 1; rw [add_div, mul_div_cancel_right₀ c hd.ne']

private lemma log_one_div_pos_measEnt {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    0 < Real.log (1 / ε) := by
  rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg h0 h1)

private lemma exists_pos_bound_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {φ : X → ℝ} (hφ : Continuous φ) : ∃ M : ℝ, 0 < M ∧ ∀ x : X, |φ x| ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C 0 + 1, by positivity, fun x ↦ ?_⟩
  have hx := hC x (mem_univ x); rw [Real.norm_eq_abs] at hx; linarith [le_max_left C 0]

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {φ : X → ℝ} (hφ : Continuous φ)
    (τ : Measure X) [IsFiniteMeasure τ] : Integrable φ τ := by
  obtain ⟨M, -, hM⟩ := exists_pos_bound_of_continuous hφ
  exact Integrable.of_bound hφ.measurable.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)

private lemma exists_maximal_sep_and_span {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) (Z : Set X) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset X, Dynamics.IsMetricSeparated f Z n ε (E : Set X) ∧
      Dynamics.IsMetricSpanning f Z n ε (E : Set X) := by
  classical
  have hisOpen (z : X) : IsOpen (Dynamics.bowenBall f n z (ε / 2)) := by
    rw [show Dynamics.bowenBall f n z (ε / 2) =
      ⋂ k ∈ Finset.range n, f^[k] ⁻¹' Metric.ball (f^[k] z) (ε / 2) by
        ext y; simp [Dynamics.mem_bowenBall_iff, Metric.mem_ball]]
    exact isOpen_biInter_finset fun k _ ↦ (hf.iterate k).isOpen_preimage _ Metric.isOpen_ball
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : X ↦ Dynamics.bowenBall f n z (ε / 2)) hisOpen
    (fun z _ ↦ mem_iUnion.mpr ⟨z, by
      rw [Dynamics.mem_bowenBall_iff]; intro _ _; simpa using half_pos hε⟩)
  have hF_span : Dynamics.IsMetricSpanning f Set.univ n (ε / 2) (F : Set X) :=
    Dynamics.isMetricSpanning_iff.mpr fun y hy ↦ by
      obtain ⟨z, hzF, hyz⟩ := mem_iUnion₂.mp (hFcov hy); exact ⟨z, hzF, hyz⟩
  let S : Set ℕ := {k : ℕ | ∃ E : Finset X, Dynamics.IsMetricSeparated f Z n ε E ∧ E.card = k}
  have hS_ne : S.Nonempty := ⟨0, ∅, Dynamics.isMetricSeparated_iff.mpr ⟨by simp, by simp⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨F.card, by
    rintro _ ⟨E, hE, rfl⟩
    have hE_univ : Dynamics.IsMetricSeparated f Set.univ n ε (E : Set X) :=
      Dynamics.isMetricSeparated_iff.mpr ⟨subset_univ _, (Dynamics.isMetricSeparated_iff.mp hE).2⟩
    have hcard_enat : (E.card : ℕ∞) ≤ (F.card : ℕ∞) :=
      (le_iSup₂ (f := fun (A : Finset X) (_ : Dynamics.IsMetricSeparated f Set.univ n ε A) ↦
          (A.card : ℕ∞)) E hE_univ).trans
        ((Dynamics.metricSepMaxcard_le_metricSpanMincard_half f Set.univ n hε).trans
          (iInf₂_le F hF_span))
    exact_mod_cast hcard_enat⟩
  obtain ⟨E, hE_sep, hE_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨E, hE_sep, Dynamics.isMetricSpanning_iff.mpr fun y hy ↦ ?_⟩
  by_cases hyE : y ∈ E
  · exact ⟨y, hyE, (Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mpr
      (by rw [Dynamics.bowenDist_self]; exact hε)⟩
  · by_contra! hfar
    have hins_sep : Dynamics.IsMetricSeparated f Z n ε ((insert y E : Finset X) : Set X) := by
      rw [Dynamics.isMetricSeparated_iff_bowenDist hn]
      have hbase := (Dynamics.isMetricSeparated_iff_bowenDist hn).mp hE_sep
      refine ⟨by simpa [Finset.coe_insert, insert_subset_iff] using ⟨hy, hbase.1⟩, ?_⟩
      rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hbase.2, fun z hz _ ↦ ?_⟩
      have hge_zy : ε ≤ Dynamics.bowenDist f n z y := by
        by_contra! hlt
        rw [Dynamics.bowenDist_comm] at hlt
        exact hfar z hz ((Dynamics.mem_bowenBall_iff_bowenDist_lt hn).mpr hlt)
      exact ⟨by rwa [Dynamics.bowenDist_comm], hge_zy⟩
    have hle_sup := le_csSup hS_bdd ⟨insert y E, hins_sep, rfl⟩
    rw [Finset.card_insert_of_notMem hyE, hE_card] at hle_sup
    omega

private lemma one_le_katokBallMincard {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (f : X → X) (n : ℕ) (ε : ℝ) (δ : ℝ≥0∞) :
    (1 : ℕ∞) ≤ MeasureTheory.katokBallMincard μ f n ε δ := by
  rw [MeasureTheory.katokBallMincard_def]
  refine le_iInf₂ fun S hS ↦ ?_
  by_cases hne : S.Nonempty
  · exact_mod_cast Finset.one_le_card.mpr hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp at hS

private lemma coe_katokLowerScaleEntropy_eq_expGrowthInf {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) :
    ((MeasureTheory.katokLowerScaleEntropy μ f ε δ : ℝ≥0∞) : EReal) =
      expGrowthInf fun n ↦ (MeasureTheory.katokBallMincard μ f n ε δ : ℝ≥0∞) := by
  rw [MeasureTheory.katokLowerScaleEntropy_def]
  refine EReal.coe_toENNReal ?_
  rw [← liminf_const (f := (atTop : Filter ℕ)) (0 : EReal), expGrowthInf]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.div_nonneg ?_ (Nat.cast_nonneg' n))
  rw [ENNReal.zero_le_log_iff]
  exact_mod_cast one_le_katokBallMincard μ f n ε δ

private lemma coe_katokUpperScaleEntropy_eq_expGrowthSup {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (f : X → X) (ε : ℝ) (δ : ℝ≥0∞) :
    ((MeasureTheory.katokUpperScaleEntropy μ f ε δ : ℝ≥0∞) : EReal) =
      expGrowthSup fun n ↦ (MeasureTheory.katokBallMincard μ f n ε δ : ℝ≥0∞) := by
  have hlow := coe_katokLowerScaleEntropy_eq_expGrowthInf μ f ε δ
  rw [MeasureTheory.katokUpperScaleEntropy_def]
  refine EReal.coe_toENNReal
    ((EReal.coe_ennreal_nonneg (MeasureTheory.katokLowerScaleEntropy μ f ε δ)).trans ?_)
  rw [hlow]
  exact expGrowthInf_le_expGrowthSup

private lemma tendsto_ereal_add_sub_inv {A : EReal} (hA : 0 ≤ A) (c scale : ℝ) :
    Tendsto (fun m : ℕ ↦ A + ((c - scale / ((m : ℝ) + 1) : ℝ) : EReal))
      atTop (𝓝 (A + (c : EReal))) := by
  rcases eq_top_or_lt_top A with rfl | hA_top
  · simp only [EReal.top_add_coe, tendsto_const_nhds]
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ, A = r := by
      cases A with
      | top => exact (hA_top.ne rfl).elim
      | bot => exact (((EReal.bot_lt_coe 0).trans_le hA).ne' rfl).elim
      | coe r => exact ⟨r, rfl⟩
    have h0 : Tendsto (fun m : ℕ ↦ scale * ((1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 (scale * 0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at h0
    have hsub : Tendsto (fun m : ℕ ↦ c - scale * ((1 : ℝ) / ((m : ℝ) + 1))) atTop (𝓝 (c - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at hsub
    have hreal : Tendsto (fun m : ℕ ↦ r + (c - scale / ((m : ℝ) + 1))) atTop (𝓝 (r + c)) :=
      (tendsto_const_nhds.add hsub).congr fun m ↦ by ring
    exact ((continuous_coe_real_ereal.tendsto (r + c)).comp hreal).congr fun m ↦ by
      simp only [Function.comp_apply, EReal.coe_add]

private lemma exists_max_diam_lt {X : Type*} [PseudoMetricSpace X] {𝒰 : Set (Set X)}
    (h𝒰_fin : 𝒰.Finite) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hdiam : ∀ U ∈ 𝒰, Metric.diam U < ε₁) :
    ∃ ε₀ : ℝ, 0 ≤ ε₀ ∧ ε₀ < ε₁ ∧ ∀ U ∈ 𝒰, Metric.diam U ≤ ε₀ := by
  classical
  let S : Finset ℝ := insert 0 (h𝒰_fin.toFinset.image Metric.diam)
  refine ⟨S.max' (Finset.insert_nonempty 0 _), Finset.le_max' S 0 (Finset.mem_insert_self 0 _),
    (Finset.max'_lt_iff S _).mpr fun r hr ↦ ?_,
    fun U hU ↦ Finset.le_max' S (Metric.diam U)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (h𝒰_fin.mem_toFinset.mpr hU)))⟩
  rcases Finset.mem_insert.mp hr with rfl | hr_img
  · exact hε₁
  · obtain ⟨U, hU_mem, rfl⟩ := Finset.mem_image.mp hr_img
    exact hdiam U (h𝒰_fin.mem_toFinset.mp hU_mem)

end PrivateHelpers

/-! ## Section 1: Scale–Open-Cover Entropy Sandwiches -/

section ScaleOpenCoverSandwich

/-- Upper bound on Romagnoli open-cover entropy by Katok's lower scale entropy on a standard Borel
pseudometric space whenever every `ε₂`-ball is contained in a cover element. -/
theorem romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : Dynamics.IsSetCover Set.univ 𝒰) {ε₂ : ℝ}
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U) {δ : ℝ≥0∞} (hδ : δ ∈ Ioo (0 : ℝ≥0∞) 1) :
    ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰) ≤
      MeasureTheory.katokLowerScaleEntropy μ f ε₂ δ := by
  rw [← MeasureTheory.katokOpenCoverLowerEntropy_eq_romagnoliOpenCoverEntropy hErg h𝒰_fin h𝒰_meas
    h𝒰_cov hδ.1 hδ.2, MeasureTheory.katokOpenCoverLowerEntropy_def,
    MeasureTheory.katokLowerScaleEntropy_def]
  refine EReal.toENNReal_le_toENNReal (expGrowthInf_eventually_monotone ?_)
  filter_upwards [eventually_ge_atTop 1] with n _
  exact ENat.toENNReal_mono (MeasureTheory.katokOpenCoverMincard_le_katokBallMincard μ f n hleb δ)

/-- **Ergodic Scale–Cover Sandwich for Romagnoli Open-Cover Entropy**: on a standard Borel
pseudometric space, for any ergodic probability-preserving map `(f, μ)`, finite measurable cover `𝒰`
of `Set.univ` with pairwise point distances at most `ε₁` (`0 ≤ ε₁`) and Lebesgue number at least
`ε₂`, any `ε₁' > ε₁`, and `δ ∈ Ioo (0 : ℝ≥0∞) 1`, Romagnoli's open-cover entropy lies between
`katokUpperScaleEntropy μ f ε₁' δ` and `katokLowerScaleEntropy μ f ε₂ δ`, satisfying both the upper
and lower scale-entropy sandwiches simultaneously. -/
theorem katok_romagnoliOpenCoverEntropy_sandwich
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : Dynamics.IsSetCover Set.univ 𝒰) {ε₁ ε₁' ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε_lt : ε₁ < ε₁')
    (hdiam : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε₁)
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U) {δ : ℝ≥0∞} (hδ : δ ∈ Ioo (0 : ℝ≥0∞) 1) :
    (MeasureTheory.katokUpperScaleEntropy μ f ε₁' δ ≤
        ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰) ∧
      ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰) ≤
        MeasureTheory.katokLowerScaleEntropy μ f ε₂ δ) ∧
    (MeasureTheory.katokUpperScaleEntropy μ f ε₁' δ ≤
        ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰) ∧
      ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰) ≤
        MeasureTheory.katokUpperScaleEntropy μ f ε₂ δ) ∧
    (MeasureTheory.katokLowerScaleEntropy μ f ε₁' δ ≤
        ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰) ∧
      ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰) ≤
        MeasureTheory.katokLowerScaleEntropy μ f ε₂ δ) := by
  have hmain :=
    MeasureTheory.katokUpperScaleEntropy_le_romagnoliOpenCoverEntropy_le_katokLowerScaleEntropy
      hErg h𝒰_fin h𝒰_meas h𝒰_cov hε₁ hε_lt hdiam hleb hδ.1 hδ.2
  exact ⟨hmain,
    ⟨hmain.1, hmain.2.trans (MeasureTheory.katokLowerScaleEntropy_le_upper μ f ε₂ δ)⟩,
    ⟨(MeasureTheory.katokLowerScaleEntropy_le_upper μ f ε₁' δ).trans hmain.1, hmain.2⟩⟩

/-- Strict-diameter specialization of `katok_romagnoliOpenCoverEntropy_sandwich` at scale `ε₁`
when every member of the finite cover `𝒰` is bounded of diameter strictly less than `ε₁`. -/
theorem katok_romagnoliOpenCoverEntropy_sandwich_of_diam_lt
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U)
    (h𝒰_cov : Dynamics.IsSetCover Set.univ 𝒰) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (hdiam : ∀ U ∈ 𝒰, IsBounded U ∧ Metric.diam U < ε₁)
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U) {δ : ℝ≥0∞} (hδ : δ ∈ Ioo (0 : ℝ≥0∞) 1) :
    MeasureTheory.katokUpperScaleEntropy μ f ε₁ δ ≤
      ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰) ∧
    ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰) ≤
      MeasureTheory.katokLowerScaleEntropy μ f ε₂ δ := by
  obtain ⟨ε₀, hε₀_nn, hε₀_lt, hε₀_diam⟩ :=
    exists_max_diam_lt h𝒰_fin hε₁ (fun U hU ↦ (hdiam U hU).2)
  exact (katok_romagnoliOpenCoverEntropy_sandwich hErg h𝒰_fin h𝒰_meas h𝒰_cov hε₀_nn hε₀_lt
    (fun U hU x hx y hy ↦ (Metric.dist_le_diam_of_mem (hdiam U hU).1 hx hy).trans (hε₀_diam U hU))
    hleb hδ).1

/-- Upper bound on classical open-cover measure entropy by Katok's lower scale entropy for any
ergodic homeomorphism `e : X ≃ₜ X` of a compact metric Borel space whenever every `ε₂`-ball is
contained in a cover element. -/
theorem openCoverMeasureEntropy_le_katokLowerScaleEntropy_homeomorph
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic e μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_open : Dynamics.IsOpenCover Set.univ 𝒰)
    {ε₂ : ℝ} (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U) {δ : ℝ≥0∞} (hδ1 : δ < 1) :
    ENNReal.ofReal (MeasureTheory.openCoverMeasureEntropy e μ 𝒰) ≤
      MeasureTheory.katokLowerScaleEntropy μ e ε₂ δ := by
  have h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U := fun _ hU ↦ (h𝒰_open.isOpen hU).measurableSet
  let em : X ≃ᵐ X := e.toMeasurableEquiv
  have hcoe_em : (em : X → X) = (e : X → X) := rfl
  have hErg_m : Ergodic em μ := hcoe_em ▸ hErg
  have hcov_low : ENNReal.ofReal (MeasureTheory.openCoverMeasureEntropy em μ 𝒰) ≤
      MeasureTheory.katokOpenCoverLowerEntropy μ em 𝒰 δ :=
    MeasureTheory.openCoverMeasureEntropy_le_katokOpenCoverLowerEntropy hErg_m h𝒰_fin h𝒰_meas
      h𝒰_open.isSetCover hδ1
  have hmono : MeasureTheory.katokOpenCoverLowerEntropy μ em 𝒰 δ ≤
      MeasureTheory.katokLowerScaleEntropy μ em ε₂ δ := by
    rw [MeasureTheory.katokOpenCoverLowerEntropy_def, MeasureTheory.katokLowerScaleEntropy_def]
    refine EReal.toENNReal_le_toENNReal (expGrowthInf_eventually_monotone ?_)
    filter_upwards [eventually_ge_atTop 1] with n _
    exact ENat.toENNReal_mono
      (MeasureTheory.katokOpenCoverMincard_le_katokBallMincard μ em n hleb δ)
  exact hcoe_em ▸ hcov_low.trans hmono

/-- **Invertible Ergodic Scale–Cover Sandwich for Open-Cover Measure Entropy**: for any
homeomorphism `e : X ≃ₜ X` of a compact metric Borel space, `e`-ergodic Borel probability measure
`μ`, finite open cover `𝒰` of `Set.univ` with `Metric.diam U ≤ ε₁` (`0 ≤ ε₁`) and Lebesgue number
at least `ε₂`, `ε₁' > ε₁`, and `δ ∈ Ioo (0 : ℝ≥0∞) 1`,
`katokUpperScaleEntropy μ e ε₁' δ ≤ ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰)` and
`ENNReal.ofReal (openCoverMeasureEntropy e μ 𝒰) ≤ katokLowerScaleEntropy μ e ε₂ δ`. -/
theorem katok_openCoverMeasureEntropy_sandwich_homeomorph
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic e μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_open : Dynamics.IsOpenCover Set.univ 𝒰)
    {ε₁ ε₁' ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε_lt : ε₁ < ε₁') (hdiam : ∀ U ∈ 𝒰, Metric.diam U ≤ ε₁)
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U) {δ : ℝ≥0∞} (hδ : δ ∈ Ioo (0 : ℝ≥0∞) 1) :
    MeasureTheory.katokUpperScaleEntropy μ e ε₁' δ ≤
      ENNReal.ofReal (MeasureTheory.openCoverMeasureEntropy e μ 𝒰) ∧
    ENNReal.ofReal (MeasureTheory.openCoverMeasureEntropy e μ 𝒰) ≤
      MeasureTheory.katokLowerScaleEntropy μ e ε₂ δ := by
  have h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U := fun _ hU ↦ (h𝒰_open.isOpen hU).measurableSet
  have hdist : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ε₁ := fun U hU x hx y hy ↦
    (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ U)) hx hy).trans
      (hdiam U hU)
  have hrom :=
    (katok_romagnoliOpenCoverEntropy_sandwich hErg h𝒰_fin h𝒰_meas h𝒰_open.isSetCover hε₁ hε_lt
      hdist hleb hδ).1.1
  have hrom_le : ENNReal.ofReal (MeasureTheory.romagnoliOpenCoverEntropy e μ 𝒰) ≤
      ENNReal.ofReal (MeasureTheory.openCoverMeasureEntropy e μ 𝒰) :=
    ENNReal.ofReal_le_ofReal
      (hErg.toMeasurePreserving.romagnoliOpenCoverEntropy_le_openCoverMeasureEntropy
        h𝒰_fin h𝒰_meas h𝒰_open.isSetCover)
  exact ⟨hrom.trans hrom_le,
    openCoverMeasureEntropy_le_katokLowerScaleEntropy_homeomorph e hErg h𝒰_fin h𝒰_open hleb hδ.2⟩

/-- Strict-diameter specialization of `katok_openCoverMeasureEntropy_sandwich_homeomorph` at scale
`ε₁` when every member of the finite open cover `𝒰` has `Metric.diam U < ε₁`. -/
theorem katok_openCoverMeasureEntropy_sandwich_homeomorph_of_diam_lt
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (e : X ≃ₜ X) {μ : Measure X} [IsProbabilityMeasure μ] (hErg : Ergodic e μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_open : Dynamics.IsOpenCover Set.univ 𝒰)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hdiam : ∀ U ∈ 𝒰, Metric.diam U < ε₁)
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, Metric.ball x ε₂ ⊆ U) {δ : ℝ≥0∞} (hδ : δ ∈ Ioo (0 : ℝ≥0∞) 1) :
    MeasureTheory.katokUpperScaleEntropy μ e ε₁ δ ≤
      ENNReal.ofReal (MeasureTheory.openCoverMeasureEntropy e μ 𝒰) ∧
    ENNReal.ofReal (MeasureTheory.openCoverMeasureEntropy e μ 𝒰) ≤
      MeasureTheory.katokLowerScaleEntropy μ e ε₂ δ := by
  obtain ⟨r₀, hr₀_nn, hr₀_lt, hr₀_diam⟩ := exists_max_diam_lt h𝒰_fin hε₁ hdiam
  exact katok_openCoverMeasureEntropy_sandwich_homeomorph e hErg h𝒰_fin h𝒰_open hr₀_nn hr₀_lt
    hr₀_diam hleb hδ

end ScaleOpenCoverSandwich

/-! ## Section 2: Scaled Potential Covering Sums -/

section ScaledCoveringSums

variable {X : Type*} [PseudoMetricSpace X]

/-- Scaled potential-weighted `(n, ε)`-spanning sum $Q_n(Z, \psi, \varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def scaledSpanSum (f : X → X) (Z : Set X) (ψ : X → ℝ) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (E : Finset X) (_ : Dynamics.IsMetricSpanning f Z n ε (E : Set X)),
    ∑ x ∈ E, potWeight f ε 0 ψ x n

lemma scaledSpanSum_def (f : X → X) (Z : Set X) (ψ : X → ℝ) (n : ℕ) (ε : ℝ) :
    scaledSpanSum f Z ψ n ε =
      ⨅ (E : Finset X) (_ : Dynamics.IsMetricSpanning f Z n ε (E : Set X)),
        ∑ x ∈ E, potWeight f ε 0 ψ x n := by rfl

/-- Upper bound on `scaledSpanSum` from any finite `(n, ε)`-spanning set for `Z`. -/
theorem scaledSpanSum_le_sum {f : X → X} {Z : Set X} {ψ : X → ℝ} {n : ℕ} {ε : ℝ}
    {E : Finset X} (hE : Dynamics.IsMetricSpanning f Z n ε (E : Set X)) :
    scaledSpanSum f Z ψ n ε ≤ ∑ x ∈ E, potWeight f ε 0 ψ x n :=
  iInf₂_le E hE

/-- Scaled potential-weighted `(n, ε)`-separated sum $P_n(Z, \psi, \varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def scaledSepSum (f : X → X) (Z : Set X) (ψ : X → ℝ) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (E : Finset X) (_ : Dynamics.IsMetricSeparated f Z n ε (E : Set X)),
    ∑ x ∈ E, potWeight f ε 0 ψ x n

lemma scaledSepSum_def (f : X → X) (Z : Set X) (ψ : X → ℝ) (n : ℕ) (ε : ℝ) :
    scaledSepSum f Z ψ n ε =
      ⨆ (E : Finset X) (_ : Dynamics.IsMetricSeparated f Z n ε (E : Set X)),
        ∑ x ∈ E, potWeight f ε 0 ψ x n := by rfl

/-- Lower bound on `scaledSepSum` from any finite `(n, ε)`-separated set in `Z`. -/
theorem le_scaledSepSum {f : X → X} {Z : Set X} {ψ : X → ℝ} {n : ℕ} {ε : ℝ}
    {E : Finset X} (hE : Dynamics.IsMetricSeparated f Z n ε (E : Set X)) :
    (∑ x ∈ E, potWeight f ε 0 ψ x n) ≤ scaledSepSum f Z ψ n ε :=
  le_iSup₂ (f := fun (S : Finset X) (_ : Dynamics.IsMetricSeparated f Z n ε (S : Set X)) ↦
    ∑ x ∈ S, potWeight f ε 0 ψ x n) E hE

/-- Katok measure-theoretic scaled potential-weighted `(n, ε)`-spanning sum
$N_n^\mu(\psi, \delta, \varepsilon)$ over subsets `G ⊆ X` with `ENNReal.ofReal (1 - δ) ≤ μ G`. -/
noncomputable def katokScaledSpanSum [MeasurableSpace X] (μ : Measure X) (f : X → X)
    (ψ : X → ℝ) (n : ℕ) (δ ε : ℝ) : ℝ≥0∞ :=
  ⨅ (G : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ G)
    (E : Finset X) (_ : Dynamics.IsMetricSpanning f G n ε (E : Set X)),
    ∑ x ∈ E, potWeight f ε 0 ψ x n

lemma katokScaledSpanSum_def [MeasurableSpace X] (μ : Measure X) (f : X → X) (ψ : X → ℝ)
    (n : ℕ) (δ ε : ℝ) :
    katokScaledSpanSum μ f ψ n δ ε =
      ⨅ (G : Set X) (_ : ENNReal.ofReal (1 - δ) ≤ μ G)
        (E : Finset X) (_ : Dynamics.IsMetricSpanning f G n ε (E : Set X)),
        ∑ x ∈ E, potWeight f ε 0 ψ x n := by rfl

/-- When `ENNReal.ofReal (1 - δ) ≤ μ Z`, `katokScaledSpanSum μ f ψ n δ ε` is bounded above by
`scaledSpanSum f Z ψ n ε`. -/
theorem katokScaledSpanSum_le_scaledSpanSum [MeasurableSpace X] {μ : Measure X}
    (f : X → X) {Z : Set X} (ψ : X → ℝ) (n : ℕ) {δ : ℝ} (ε : ℝ)
    (hZ : ENNReal.ofReal (1 - δ) ≤ μ Z) :
    katokScaledSpanSum μ f ψ n δ ε ≤ scaledSpanSum f Z ψ n ε :=
  iInf₂_le Z hZ

/-- On a compact pseudometric space, for continuous `f : X → X` and `0 < ε`,
`scaledSpanSum f Z ψ n ε ≤ scaledSepSum f Z ψ n ε`. -/
theorem scaledSpanSum_le_scaledSepSum [CompactSpace X] {f : X → X} (hf : Continuous f)
    (Z : Set X) (ψ : X → ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    scaledSpanSum f Z ψ n ε ≤ scaledSepSum f Z ψ n ε := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · have hsp : Dynamics.IsMetricSpanning f ∅ 0 ε ((∅ : Finset X) : Set X) := by
        rw [Dynamics.isMetricSpanning_iff]; intro _ hy; exact hy.elim
      exact (scaledSpanSum_le_sum hsp).trans (by simp)
    · have hsp : Dynamics.IsMetricSpanning f Z 0 ε (({x₀} : Finset X) : Set X) := by
        rw [Dynamics.isMetricSpanning_iff]; intro _ _; exact ⟨x₀, by simp, by simp⟩
      have hsep : Dynamics.IsMetricSeparated f Z 0 ε (({x₀} : Finset X) : Set X) := by
        rw [Dynamics.isMetricSeparated_iff]; simp [hx₀]
      exact (scaledSpanSum_le_sum hsp).trans (le_scaledSepSum hsep)
  · obtain ⟨E, hE_sep, hE_span⟩ := exists_maximal_sep_and_span hf Z hn hε
    exact (scaledSpanSum_le_sum hE_span).trans (le_scaledSepSum hE_sep)

end ScaledCoveringSums

/-! ## Section 3: Ergodic Scale-Entropy Bounds for Scaled Potential Spanning Sums -/

section KatokScaledSpanBounds

private lemma measurable_birkhoffAverage_real {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : Measurable f) {φ : X → ℝ} (hφ : Measurable φ) (n : ℕ) :
    Measurable (fun x : X ↦ birkhoffAverage ℝ f φ n x) := by
  simp only [birkhoffAverage, birkhoffSum, smul_eq_mul]
  exact measurable_const.mul
    (Finset.measurable_sum (Finset.range n) fun k _ ↦ hφ.comp (hf.iterate k))

private lemma eventually_log_katokBallMincard_add_le
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {ψ : X → ℝ} (hψ : Continuous ψ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ((MeasureTheory.katokBallMincard μ f n ε (ENNReal.ofReal δ) : ℝ≥0∞).log / (n : EReal)) +
        (((Real.log (1 / ε) * ∫ x, ψ x ∂μ - potentialOsc ψ ε * Real.log (1 / ε) -
            Real.log (1 / ε) / ((m : ℝ) + 1)) : ℝ) : EReal) ≤
      (katokScaledSpanSum μ f ψ n (δ / 2) ε).log / (n : EReal) := by
  classical
  let η : ℝ := 1 / ((m : ℝ) + 1)
  have hη : 0 < η := by positivity
  have hf_meas : Measurable f := hErg.toMeasurePreserving.measurable
  have hae := hErg.ae_tendsto_birkhoffAverage_integral (integrable_of_continuous_compact hψ μ)
  have hmeas_avg : ∀ n : ℕ, AEStronglyMeasurable (fun x : X ↦ birkhoffAverage ℝ f ψ n x) μ :=
    fun n ↦ (measurable_birkhoffAverage_real hf_meas hψ.measurable n).aestronglyMeasurable
  obtain ⟨t, -, ht_le, ht_unif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto' hmeas_avg hae
      (ENNReal.ofReal_pos.mpr (by linarith [hδ.1] : 0 < δ / 4))
  obtain ⟨N₀, hN₀⟩ := (Metric.tendstoUniformlyOn_iff.mp ht_unif η hη).exists_forall_of_atTop
  have hlog_pos : 0 < Real.log (1 / ε) := log_one_div_pos_measEnt hε0 hε1
  let cη : ℝ :=
    Real.log (1 / ε) * ∫ x, ψ x ∂μ - potentialOsc ψ ε * Real.log (1 / ε) -
      Real.log (1 / ε) / ((m : ℝ) + 1)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn_ge_N₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
  let Bn : Set X := {y : X | ∫ x, ψ x ∂μ - η ≤ birkhoffAverage ℝ f ψ n y}
  have hBn_compl_le : μ Bnᶜ ≤ ENNReal.ofReal (δ / 4) := by
    refine (measure_mono fun y hy ↦ ?_).trans ht_le
    by_contra hyt
    have hlt := hN₀ n hn_ge_N₀ y hyt
    rw [Real.dist_eq] at hlt
    have habs := (abs_lt.mp hlt).2
    exact hy (show ∫ x, ψ x ∂μ - η ≤ birkhoffAverage ℝ f ψ n y by linarith)
  have hmul_le : (MeasureTheory.katokBallMincard μ f n ε (ENNReal.ofReal δ) : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp ((n : ℝ) * cη)) ≤ katokScaledSpanSum μ f ψ n (δ / 2) ε := by
    refine le_iInf₂ fun G hG ↦ le_iInf₂ fun E hE ↦ ?_
    let E' : Finset X := E.filter fun x ↦ (Dynamics.bowenBall f n x ε ∩ (G ∩ Bn)).Nonempty
    have hG_sub : G ⊆ (⋃ x ∈ E', Dynamics.bowenBall f n x ε) ∪ Bnᶜ := fun y hyG ↦ by
      by_cases hyB : y ∈ Bn
      · obtain ⟨x, hxE, hyx⟩ := Dynamics.isMetricSpanning_iff.mp hE y hyG
        exact Or.inl (mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hxE, ⟨y, hyx, hyG, hyB⟩⟩, hyx⟩)
      · exact Or.inr hyB
    have hmeas_sum : ENNReal.ofReal (1 - δ / 2) ≤
        μ (⋃ x ∈ E', Dynamics.bowenBall f n x ε) + ENNReal.ofReal (δ / 4) :=
      hG.trans ((measure_mono hG_sub).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl hBn_compl_le)))
    have hcov_strict : 1 - ENNReal.ofReal δ < μ (⋃ x ∈ E', Dynamics.bowenBall f n x ε) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ.1.le]
      by_contra! hle
      have hadd_le : ENNReal.ofReal (1 - δ / 2) ≤ ENNReal.ofReal (1 - 3 * δ / 4) :=
        (hmeas_sum.trans (add_le_add hle le_rfl)).trans_eq <| by
          rw [← ENNReal.ofReal_add (by linarith [hδ.2]) (by linarith [hδ.1])]; congr 1; ring
      linarith [hδ.1, (ENNReal.ofReal_le_ofReal_iff (by linarith [hδ.1, hδ.2])).mp hadd_le]
    have hcard_le : (MeasureTheory.katokBallMincard μ f n ε (ENNReal.ofReal δ) : ℝ≥0∞) ≤
        (E'.card : ℝ≥0∞) :=
      ENat.toENNReal_mono (MeasureTheory.katokBallMincard_le_card hcov_strict)
    have hpt : ∀ x ∈ E', ENNReal.ofReal (Real.exp ((n : ℝ) * cη)) ≤ potWeight f ε 0 ψ x n := by
      intro x hxE'
      obtain ⟨y, hy_ball, -, hyB⟩ := (Finset.mem_filter.mp hxE').2
      have hy_sum : (n : ℝ) * (∫ z, ψ z ∂μ - η) ≤ birkhoffSum f ψ n y := by
        have havg : ∫ z, ψ z ∂μ - η ≤ (n : ℝ)⁻¹ * birkhoffSum f ψ n y := by
          simpa [Bn, birkhoffAverage, smul_eq_mul] using hyB
        have hmul := mul_le_mul_of_nonneg_left havg hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
      have hx_sum : (n : ℝ) * (∫ z, ψ z ∂μ - η - potentialOsc ψ ε) ≤ birkhoffSum f ψ n x := by
        linarith [(abs_le.mp (abs_birkhoffSum_sub_le_potentialOsc hψ hy_ball)).2]
      simp only [potWeight_def, neg_zero, zero_mul, zero_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      calc (n : ℝ) * cη
          = (n : ℝ) * (∫ z, ψ z ∂μ - η - potentialOsc ψ ε) * Real.log (1 / ε) := by
            dsimp only [cη, η]; ring
        _ ≤ birkhoffSum f ψ n x * Real.log (1 / ε) :=
            mul_le_mul_of_nonneg_right hx_sum hlog_pos.le
    calc (MeasureTheory.katokBallMincard μ f n ε (ENNReal.ofReal δ) : ℝ≥0∞) *
            ENNReal.ofReal (Real.exp ((n : ℝ) * cη))
        ≤ (E'.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((n : ℝ) * cη)) := by gcongr
      _ = ∑ _x ∈ E', ENNReal.ofReal (Real.exp ((n : ℝ) * cη)) := by simp
      _ ≤ ∑ x ∈ E', potWeight f ε 0 ψ x n := Finset.sum_le_sum hpt
      _ ≤ ∑ x ∈ E, potWeight f ε 0 ψ x n :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ E)
  have hlog_le := ENNReal.log_monotone hmul_le
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    mul_comm (n : ℝ) cη] at hlog_le
  have hdiv := EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n) hlog_le
  rw [← EReal.coe_natCast] at hdiv ⊢
  rwa [ereal_add_div_pos_measEnt _ cη hn_pos] at hdiv

/-- **Ergodic Lower Scale-Entropy Bound for Scaled Potential Spanning Sums**: on a compact metric
Borel space, for any ergodic probability system `(f, μ)`, continuous potential `ψ : X → ℝ`, scale
`0 < ε < 1`, and `δ ∈ Ioo (0 : ℝ) 1`,
`katokLowerScaleEntropy μ f ε (ENNReal.ofReal δ) + (log (1 / ε) * ∫ ψ dμ - Var(ψ, ε) * log (1 / ε))`
is bounded above by `liminf_{n → ∞} (1 / n) log N_n^μ(ψ, δ / 2, ε)`. -/
theorem katokLowerScaleEntropy_add_le_liminf_katokScaledSpanSum
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {ψ : X → ℝ} (hψ : Continuous ψ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ((MeasureTheory.katokLowerScaleEntropy μ f ε (ENNReal.ofReal δ) : ℝ≥0∞) : EReal) +
      (((Real.log (1 / ε) * ∫ x, ψ x ∂μ - potentialOsc ψ ε * Real.log (1 / ε)) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (katokScaledSpanSum μ f ψ n (δ / 2) ε).log / (n : EReal)) atTop := by
  have hA_eq := coe_katokLowerScaleEntropy_eq_expGrowthInf μ f ε (ENNReal.ofReal δ)
  have hA_nn : (0 : EReal) ≤
      expGrowthInf fun n ↦ (MeasureTheory.katokBallMincard μ f n ε (ENNReal.ofReal δ) : ℝ≥0∞) :=
    hA_eq ▸ EReal.coe_ennreal_nonneg _
  rw [hA_eq]
  refine le_of_tendsto (tendsto_ereal_add_sub_inv hA_nn _ (Real.log (1 / ε)))
    (Eventually.of_forall fun m ↦ ?_)
  rw [expGrowthInf, ← liminf_add_real_measEnt]
  exact liminf_le_liminf (eventually_log_katokBallMincard_add_le hErg hψ hε0 hε1 hδ m)

/-- **Ergodic Upper Scale-Entropy Bound for Scaled Potential Spanning Sums**: on a compact metric
Borel space, for any ergodic probability system `(f, μ)`, continuous potential `ψ : X → ℝ`, scale
`0 < ε < 1`, and `δ ∈ Ioo (0 : ℝ) 1`,
`katokUpperScaleEntropy μ f ε (ENNReal.ofReal δ) + (log (1 / ε) * ∫ ψ dμ - Var(ψ, ε) * log (1 / ε))`
is bounded above by `limsup_{n → ∞} (1 / n) log N_n^μ(ψ, δ / 2, ε)`. -/
theorem katokUpperScaleEntropy_add_le_limsup_katokScaledSpanSum
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {ψ : X → ℝ} (hψ : Continuous ψ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ((MeasureTheory.katokUpperScaleEntropy μ f ε (ENNReal.ofReal δ) : ℝ≥0∞) : EReal) +
      (((Real.log (1 / ε) * ∫ x, ψ x ∂μ - potentialOsc ψ ε * Real.log (1 / ε)) : ℝ) : EReal) ≤
      limsup (fun n : ℕ ↦ (katokScaledSpanSum μ f ψ n (δ / 2) ε).log / (n : EReal)) atTop := by
  have hA_eq := coe_katokUpperScaleEntropy_eq_expGrowthSup μ f ε (ENNReal.ofReal δ)
  have hA_nn : (0 : EReal) ≤
      expGrowthSup fun n ↦ (MeasureTheory.katokBallMincard μ f n ε (ENNReal.ofReal δ) : ℝ≥0∞) :=
    hA_eq ▸ EReal.coe_ennreal_nonneg _
  rw [hA_eq]
  refine le_of_tendsto (tendsto_ereal_add_sub_inv hA_nn _ (Real.log (1 / ε)))
    (Eventually.of_forall fun m ↦ ?_)
  rw [expGrowthSup, ← limsup_add_real_measEnt]
  exact limsup_le_limsup (eventually_log_katokBallMincard_add_le hErg hψ hε0 hε1 hδ m)

/-- Non-negative potential specialization of
`katokLowerScaleEntropy_add_le_liminf_katokScaledSpanSum` with `Real.log (1 / (4 * ε)) * ∫ ψ dμ`. -/
theorem katokLowerScaleEntropy_add_four_mul_le_liminf_katokScaledSpanSum
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {ψ : X → ℝ} (hψ : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ((MeasureTheory.katokLowerScaleEntropy μ f ε (ENNReal.ofReal δ) : ℝ≥0∞) : EReal) +
      (((Real.log (1 / (4 * ε)) * ∫ x, ψ x ∂μ -
          potentialOsc ψ ε * Real.log (1 / ε)) : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (katokScaledSpanSum μ f ψ n (δ / 2) ε).log / (n : EReal)) atTop := by
  have hlog_le : Real.log (1 / (4 * ε)) ≤ Real.log (1 / ε) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hε0 (by linarith))
  have hsub_le : Real.log (1 / (4 * ε)) * ∫ x, ψ x ∂μ - potentialOsc ψ ε * Real.log (1 / ε) ≤
      Real.log (1 / ε) * ∫ x, ψ x ∂μ - potentialOsc ψ ε * Real.log (1 / ε) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right hlog_le (integral_nonneg hψ_nn)) _
  exact (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hsub_le)).trans
    (katokLowerScaleEntropy_add_le_liminf_katokScaledSpanSum hErg hψ hε0 hε1 hδ)

/-- Non-negative potential specialization of
`katokUpperScaleEntropy_add_le_limsup_katokScaledSpanSum` with `Real.log (1 / (4 * ε)) * ∫ ψ dμ`. -/
theorem katokUpperScaleEntropy_add_four_mul_le_limsup_katokScaledSpanSum
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {ψ : X → ℝ} (hψ : Continuous ψ) (hψ_nn : ∀ x, 0 ≤ ψ x)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ((MeasureTheory.katokUpperScaleEntropy μ f ε (ENNReal.ofReal δ) : ℝ≥0∞) : EReal) +
      (((Real.log (1 / (4 * ε)) * ∫ x, ψ x ∂μ -
          potentialOsc ψ ε * Real.log (1 / ε)) : ℝ) : EReal) ≤
      limsup (fun n : ℕ ↦ (katokScaledSpanSum μ f ψ n (δ / 2) ε).log / (n : EReal)) atTop := by
  have hlog_le : Real.log (1 / (4 * ε)) ≤ Real.log (1 / ε) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le hε0 (by linarith))
  have hsub_le : Real.log (1 / (4 * ε)) * ∫ x, ψ x ∂μ - potentialOsc ψ ε * Real.log (1 / ε) ≤
      Real.log (1 / ε) * ∫ x, ψ x ∂μ - potentialOsc ψ ε * Real.log (1 / ε) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right hlog_le (integral_nonneg hψ_nn)) _
  exact (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hsub_le)).trans
    (katokUpperScaleEntropy_add_le_limsup_katokScaledSpanSum hErg hψ hε0 hε1 hδ)

end KatokScaledSpanBounds

/-! ## Section 4: Finite Ergodic Convex Combination Approximation -/

section ErgodicConvexCombination

private noncomputable def unitBinMeasEnt (N : ℕ) (x : ℝ) : Fin (N + 1) :=
  ⟨min N ⌊(N : ℝ) * x⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

private lemma exists_ergodic_convex_comb_entropy_pot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    (ent : Measure X → ℝ)
    (hent_int : Integrable (fun ω : X ↦ ent (ergodicComponentKernel μ f ω)) μ)
    (hent_eq : ent μ = ∫ ω, ent (ergodicComponentKernel μ f ω) ∂μ)
    {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j : ℕ) (w : Fin j → ℝ) (ν : Fin j → ProbabilityMeasure X),
      ((∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Ergodic f (ν i : Measure X))) ∧
      ent μ + β * ∫ x, ψ x ∂μ ≤
        ∑ i : Fin j, w i * (ent (ν i : Measure X) + β * ∫ x, ψ x ∂(ν i : Measure X)) ∧
      |(∑ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure X)) - ∫ x, φ x ∂μ| < δ := by
  classical
  obtain ⟨M, hM_pos, hM⟩ := exists_pos_bound_of_continuous hφ
  have hφ_int_any (τ : Measure X) [IsProbabilityMeasure τ] : Integrable φ τ :=
    integrable_of_continuous_compact hφ τ
  have hψ_ae : μ[ψ | MeasurableSpace.invariants f] =ᵐ[μ]
      fun ω ↦ ∫ x, ψ x ∂(ergodicComponentKernel μ f ω) :=
    condExp_invariants_ae_eq_integral_ergodicComponentKernel f
      (integrable_of_continuous_compact hψ μ)
  have hψ_comp_int : Integrable (fun ω ↦ ∫ x, ψ x ∂(ergodicComponentKernel μ f ω)) μ :=
    integrable_condExp.congr hψ_ae
  let Hω : X → ℝ := fun ω ↦
    ent (ergodicComponentKernel μ f ω) + β * ∫ x, ψ x ∂(ergodicComponentKernel μ f ω)
  have hH_int : Integrable Hω μ := hent_int.add (hψ_comp_int.const_mul β)
  have hH_integral : ent μ + β * ∫ x, ψ x ∂μ = ∫ ω, Hω ω ∂μ := by
    rw [integral_add hent_int (hψ_comp_int.const_mul β), integral_const_mul, ← hent_eq,
      ← integral_congr_ae hψ_ae, integral_condExp (MeasurableSpace.invariants_le f)]
  let g : X → ℝ := fun ω ↦ ∫ x, φ x ∂(ergodicComponentKernel μ f ω)
  have hg_ae : μ[φ | MeasurableSpace.invariants f] =ᵐ[μ] g :=
    condExp_invariants_ae_eq_integral_ergodicComponentKernel f (hφ_int_any μ)
  have hg_bound (ω : X) : |g ω| ≤ M := abs_integral_le_integral_abs.trans
    ((integral_mono (hφ_int_any _).abs (integrable_const M) hM).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]))
  have hg_integral : ∫ ω, g ω ∂μ = ∫ x, φ x ∂μ := by
    rw [← integral_congr_ae hg_ae, integral_condExp (MeasurableSpace.invariants_le f)]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / δ)
  have hN_pos : 0 < N := by
    by_contra h0; have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0; simp at hN; linarith [div_pos (mul_pos two_pos hM_pos) hδ]
  have hwidth : 2 * M / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
    exact ((div_lt_iff₀ hδ).mp hN).trans_eq (mul_comm _ _)
  let g₀ : X → ℝ := fun ω ↦ max (-M) (min M (μ[φ | MeasurableSpace.invariants f] ω))
  have hg₀_meas : Measurable g₀ := measurable_const.max (measurable_const.min
    ((stronglyMeasurable_condExp.mono (MeasurableSpace.invariants_le f)).measurable))
  have hg₀_ae : g₀ =ᵐ[μ] g := hg_ae.mono fun ω hω ↦ by
    dsimp only [g₀]; rw [hω]; have hb := abs_le.mp (hg_bound ω)
    rw [min_eq_right hb.2, max_eq_right hb.1]
  have hg₀_int : Integrable g₀ μ := Integrable.of_bound hg₀_meas.aestronglyMeasurable M
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  let C : Fin (N + 1) → Set X := fun r ↦
    (fun ω ↦ unitBinMeasEnt N ((g₀ ω + M) / (2 * M))) ⁻¹' {r}
  have hC_meas (r : Fin (N + 1)) : MeasurableSet (C r) := by
    rw [show C r = (fun ω ↦ min N ⌊(N : ℝ) * ((g₀ ω + M) / (2 * M))⌋₊) ⁻¹' {r.1} by
      ext ω; simp only [C, unitBinMeasEnt, mem_preimage, mem_singleton_iff, Fin.ext_iff]]
    exact ((measurable_from_top (f := fun k : ℕ ↦ min N k)).comp (Nat.measurable_floor.comp
      (measurable_const.mul ((hg₀_meas.add measurable_const).div_const _))))
      (measurableSet_singleton r.1)
  have hC_disj : Pairwise (Disjoint on C) := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_singleton_iff.mp h₁).symm.trans (mem_singleton_iff.mp h₂))
  have hC_union : (⋃ r ∈ (Finset.univ : Finset (Fin (N + 1))), C r) = Set.univ := by ext ω; simp [C]
  let S : Finset (Fin (N + 1)) := Finset.univ.filter fun r ↦ 0 < μ.real (C r)
  have hint_pos_cells (u : X → ℝ) (hu : Integrable u μ) :
      ∫ ω, u ω ∂μ = ∑ r : S, ∫ ω in C r.1, u ω ∂μ := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hC_union]
    rw [integral_biUnion_finset Finset.univ (fun r _ ↦ hC_meas r) (fun _ _ _ _ hne ↦ hC_disj hne)
        (fun _ _ ↦ hu.integrableOn),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r ↦ 0 < μ.real (C r)),
      Finset.sum_eq_zero (s := Finset.univ.filter fun r ↦ ¬0 < μ.real (C r)) fun r hr ↦ by
        have hEr0 : μ.real (C r) = 0 :=
          le_antisymm (not_lt.mp (Finset.mem_filter.mp hr).2) measureReal_nonneg
        rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hEr0
        exact setIntegral_measure_zero _ (hEr0.resolve_right (measure_ne_top μ _)),
      add_zero, ← Finset.sum_coe_sort S]
  have hpick (r : Fin (N + 1)) (hr : r ∈ S) :
      ∃ ω ∈ C r, Ergodic f (ergodicComponentKernel μ f ω) ∧ g₀ ω = g ω ∧
        (∫ x in C r, Hω x ∂μ) / μ.real (C r) ≤ Hω ω := by
    have hr_pos : 0 < μ.real (C r) := (Finset.mem_filter.mp hr).2
    have hμCr_ne : μ (C r) ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hr_pos; exact lt_irrefl 0 hr_pos
    let avg : ℝ := (∫ x in C r, Hω x ∂μ) / μ.real (C r)
    by_contra hnone; push Not at hnone
    have hdiff_pos : ∀ᵐ ω ∂(μ.restrict (C r)), 0 < avg - Hω ω := by
      filter_upwards [ae_restrict_mem (hC_meas r),
        ae_restrict_of_ae (ae_ergodic_ergodicComponentKernel hf),
        ae_restrict_of_ae hg₀_ae] with ω hωC herg hg0 using sub_pos.mpr (hnone ω hωC herg hg0)
    have hint_pos : 0 < ∫ ω in C r, (avg - Hω ω) ∂μ := by
      have hNeZero : NeZero (μ.restrict (C r)) := ⟨fun h0 ↦
        hμCr_ne (by simpa using congrArg (fun τ : Measure X ↦ τ Set.univ) h0)⟩
      exact (integral_pos_iff_support_of_nonneg_ae (hdiff_pos.mono fun _ h ↦ h.le)
        ((integrable_const avg).sub hH_int.integrableOn)).mpr (by
          rw [measure_congr (hdiff_pos.mono fun ω hω ↦ by simp [Function.mem_support, hω.ne'] :
            Function.support (fun ω ↦ avg - Hω ω) =ᵐ[μ.restrict (C r)] Set.univ),
            Measure.restrict_apply_univ]
          exact pos_iff_ne_zero.mpr hμCr_ne)
    rw [integral_sub (integrable_const avg).integrableOn hH_int.integrableOn,
      setIntegral_const, smul_eq_mul, mul_div_cancel₀ _ hr_pos.ne', sub_self] at hint_pos
    exact lt_irrefl 0 hint_pos
  choose ωr hωr_mem hωr_erg hωr_g hωr_H using fun r : S ↦ hpick r.1 r.2
  let j := S.card
  let e : Fin j ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let w : Fin j → ℝ := fun i ↦ μ.real (C (e i).1)
  let ν : Fin j → ProbabilityMeasure X := fun i ↦ ergodicComponentProbMeasure μ f (ωr (e i))
  have hw_pos (i : Fin j) : 0 < w i := (Finset.mem_filter.mp (e i).2).2
  have hsum_S : ∑ r : S, μ.real (C r.1) = 1 := by
    simpa [setIntegral_const, integral_const, probReal_univ] using
      (hint_pos_cells (fun _ ↦ (1 : ℝ)) (integrable_const 1)).symm
  have hw_sum : ∑ i : Fin j, w i = 1 := by
    change ∑ i : Fin j, μ.real (C (e i).1) = 1
    rw [Equiv.sum_comp e (fun r : S ↦ μ.real (C r.1)), hsum_S]
  have hν_erg (i : Fin j) : Ergodic f (ν i : Measure X) := by
    dsimp only [ν]; rw [coe_ergodicComponentProbMeasure]; exact hωr_erg (e i)
  have hH_le : ent μ + β * ∫ x, ψ x ∂μ ≤
      ∑ i : Fin j, w i * (ent (ν i : Measure X) + β * ∫ x, ψ x ∂(ν i : Measure X)) := by
    have hrew : ∑ i : Fin j, w i * (ent (ν i : Measure X) + β * ∫ x, ψ x ∂(ν i : Measure X)) =
        ∑ r : S, μ.real (C r.1) * Hω (ωr r) := by
      simp_rw [show ∀ i : Fin j,
        w i * (ent (ν i : Measure X) + β * ∫ x, ψ x ∂(ν i : Measure X)) =
          μ.real (C (e i).1) * Hω (ωr (e i)) from fun i ↦ by
            dsimp only [w, ν, Hω]; rw [coe_ergodicComponentProbMeasure]]
      exact Equiv.sum_comp e (fun r : S ↦ μ.real (C r.1) * Hω (ωr r))
    rw [hH_integral, hint_pos_cells Hω hH_int, hrew]
    exact Finset.sum_le_sum fun r _ ↦
      ((div_le_iff₀ (Finset.mem_filter.mp r.2).2).mp (hωr_H r)).trans_eq (mul_comm _ _)
  have hbin_diff (r : S) : ∀ ω ∈ C r.1, |g₀ (ωr r) - g₀ ω| ≤ 2 * M / N := fun ω hω ↦ by
    have hbounds (x : X) (hx : x ∈ C r.1) : (r.1.1 : ℝ) / N ≤ (g₀ x + M) / (2 * M) ∧
        (g₀ x + M) / (2 * M) ≤ ((r.1.1 : ℝ) + 1) / N := by
      have hmin_eq : min N ⌊(N : ℝ) * ((g₀ x + M) / (2 * M))⌋₊ = r.1.1 := congrArg Fin.val hx
      have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hx0 : 0 ≤ (g₀ x + M) / (2 * M) := div_nonneg (by
        linarith [le_max_left (-M) (min M (μ[φ | MeasurableSpace.invariants f] x))]) (by positivity)
      have hx1 : (g₀ x + M) / (2 * M) ≤ 1 := (div_le_one (by positivity)).mpr (by
        linarith [max_le (by linarith : -M ≤ M)
          (min_le_left M (μ[φ | MeasurableSpace.invariants f] x))])
      rw [← hmin_eq]; rcases le_or_gt N ⌊(N : ℝ) * ((g₀ x + M) / (2 * M))⌋₊ with hge | hlt
      · rw [min_eq_left hge]
        have hfl : (N : ℝ) ≤ (N : ℝ) * ((g₀ x + M) / (2 * M)) :=
          (Nat.cast_le.mpr hge).trans (Nat.floor_le (by positivity))
        rw [show (g₀ x + M) / (2 * M) = 1 from le_antisymm hx1 (by nlinarith), div_self hNr.ne']
        exact ⟨le_rfl, (one_le_div hNr).mpr (by linarith)⟩
      · rw [min_eq_right hlt.le, div_le_iff₀ hNr, le_div_iff₀ hNr, mul_comm _ (N : ℝ)]
        exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
    have hb1 := hbounds (ωr r) (hωr_mem r); have hb2 := hbounds ω hω
    have hq_diff : |(g₀ (ωr r) - g₀ ω) / (2 * M)| ≤ 1 / (N : ℝ) := by
      rw [show (g₀ (ωr r) - g₀ ω) / (2 * M) =
        (g₀ (ωr r) + M) / (2 * M) - (g₀ ω + M) / (2 * M) by ring, abs_le]
      have hsub : ((r.1.1 : ℝ) + 1) / N - (r.1.1 : ℝ) / N = 1 / (N : ℝ) := by ring
      constructor <;> linarith
    rw [abs_div, abs_of_pos (mul_pos two_pos hM_pos), div_le_iff₀ (mul_pos two_pos hM_pos)]
      at hq_diff
    exact hq_diff.trans_eq (by ring)
  have hphi_lt : |(∑ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure X)) - ∫ x, φ x ∂μ| < δ := by
    have hsum_lhs : ∑ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure X) =
        ∑ r : S, ∫ _ω in C r.1, g₀ (ωr r) ∂μ := by
      simp_rw [show ∀ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure X) =
        μ.real (C (e i).1) * g (ωr (e i)) from fun i ↦ by
          dsimp only [w, ν, g]; rw [coe_ergodicComponentProbMeasure]]
      rw [Equiv.sum_comp e (fun r : S ↦ μ.real (C r.1) * g (ωr r))]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [setIntegral_const, smul_eq_mul, hωr_g r]
    rw [hsum_lhs, ← hg_integral, ← integral_congr_ae hg₀_ae, hint_pos_cells g₀ hg₀_int,
      ← Finset.sum_sub_distrib]
    calc |∑ r : S, ((∫ _ω in C r.1, g₀ (ωr r) ∂μ) - ∫ ω in C r.1, g₀ ω ∂μ)|
        ≤ ∑ r : S, |(∫ _ω in C r.1, g₀ (ωr r) ∂μ) - ∫ ω in C r.1, g₀ ω ∂μ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : S, μ.real (C r.1) * (2 * M / N) := Finset.sum_le_sum fun r _ ↦ by
          rw [← integral_sub (integrable_const _).integrableOn hg₀_int.integrableOn]
          exact abs_integral_le_integral_abs.trans
            ((setIntegral_mono_on ((integrable_const _).sub hg₀_int).abs.integrableOn
              (integrable_const _).integrableOn (hC_meas r.1) (hbin_diff r)).trans_eq
              (by rw [setIntegral_const, smul_eq_mul]))
      _ = 2 * M / N := by rw [← Finset.sum_mul, hsum_S, one_mul]
      _ < δ := hwidth
  exact ⟨j, w, ν, ⟨hw_pos, hw_sum, hν_erg⟩, hH_le, hphi_lt⟩

/-- **Finite Ergodic Convex Combination Approximating Romagnoli Open-Cover Pressure and Observable
Integral**: on a compact metric Borel space, given an `f`-invariant Borel probability measure `μ`,
finite open cover `𝒰` of `Set.univ`, continuous `φ ψ : X → ℝ`, scalar `β : ℝ`, and `δ > 0`, there
exist `j : ℕ`, positive weights `w : Fin j → ℝ` summing to `1`, and `f`-ergodic probability measures
`ν : Fin j → ProbabilityMeasure X` preserving `romagnoliOpenCoverEntropy f · 𝒰 + β * ∫ ψ` from
below while approximating `∫ φ` within `δ`. -/
theorem exists_ergodic_convex_comb_romagnoli_pot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_open : Dynamics.IsOpenCover Set.univ 𝒰)
    {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j : ℕ) (w : Fin j → ℝ) (ν : Fin j → ProbabilityMeasure X),
      ((∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Ergodic f (ν i : Measure X))) ∧
      MeasureTheory.romagnoliOpenCoverEntropy f μ 𝒰 + β * ∫ x, ψ x ∂μ ≤
        ∑ i : Fin j, w i * (MeasureTheory.romagnoliOpenCoverEntropy f (ν i : Measure X) 𝒰 +
          β * ∫ x, ψ x ∂(ν i : Measure X)) ∧
      |(∑ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure X)) - ∫ x, φ x ∂μ| < δ :=
  have h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U := fun _ hU ↦ (h𝒰_open.isOpen hU).measurableSet
  exists_ergodic_convex_comb_entropy_pot hf
    (fun τ ↦ MeasureTheory.romagnoliOpenCoverEntropy f τ 𝒰)
    (MeasureTheory.integrable_romagnoliOpenCoverEntropy_ergodicComponent hf h𝒰_fin h𝒰_meas
      h𝒰_open.isSetCover)
    (hf.romagnoliOpenCoverEntropy_eq_integral_ergodicComponent h𝒰_fin h𝒰_meas h𝒰_open.isSetCover)
    hφ hψ β hδ

/-- **Finite Ergodic Convex Combination Approximating Classical Open-Cover Pressure and Observable
Integral**: on a compact metric Borel space, given an `f`-invariant Borel probability measure `μ`,
finite open cover `𝒰` of `Set.univ`, continuous `φ ψ : X → ℝ`, scalar `β : ℝ`, and `δ > 0`, there
exist `j : ℕ`, positive weights `w : Fin j → ℝ` summing to `1`, and `f`-ergodic probability measures
`ν : Fin j → ProbabilityMeasure X` preserving `openCoverMeasureEntropy f · 𝒰 + β * ∫ ψ` from below
while approximating `∫ φ` within `δ`. -/
theorem exists_ergodic_convex_comb_openCover_pot
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {𝒰 : Set (Set X)} (h𝒰_fin : 𝒰.Finite) (h𝒰_open : Dynamics.IsOpenCover Set.univ 𝒰)
    {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j : ℕ) (w : Fin j → ℝ) (ν : Fin j → ProbabilityMeasure X),
      ((∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ (∀ i, Ergodic f (ν i : Measure X))) ∧
      MeasureTheory.openCoverMeasureEntropy f μ 𝒰 + β * ∫ x, ψ x ∂μ ≤
        ∑ i : Fin j, w i * (MeasureTheory.openCoverMeasureEntropy f (ν i : Measure X) 𝒰 +
          β * ∫ x, ψ x ∂(ν i : Measure X)) ∧
      |(∑ i : Fin j, w i * ∫ x, φ x ∂(ν i : Measure X)) - ∫ x, φ x ∂μ| < δ :=
  have h𝒰_meas : ∀ U ∈ 𝒰, MeasurableSet U := fun _ hU ↦ (h𝒰_open.isOpen hU).measurableSet
  exists_ergodic_convex_comb_entropy_pot hf
    (fun τ ↦ MeasureTheory.openCoverMeasureEntropy f τ 𝒰)
    (MeasureTheory.integrable_openCoverMeasureEntropy_ergodicComponent hf h𝒰_fin h𝒰_meas
      h𝒰_open.isSetCover)
    (hf.openCoverMeasureEntropy_eq_integral_ergodicComponent h𝒰_fin h𝒰_meas h𝒰_open.isSetCover)
    hφ hψ β hδ

end ErgodicConvexCombination

/-! ## Section 5: Birkhoff Uniform Tail Set and Ergodic Separated Block Sets -/

section ErgodicSeparatedBlocks

private lemma measure_compl_le_of_gt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A : Set X} (hA : MeasurableSet A) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hgt : ENNReal.ofReal (1 - α) < μ A) : μ Aᶜ ≤ ENNReal.ofReal α := by
  have hsum : μ A + μ Aᶜ = 1 := by
    rw [prob_compl_eq_one_sub hA, add_tsub_cancel_of_le (prob_le_one (μ := μ))]
  by_contra! hlt
  have h1 : ENNReal.ofReal (1 - α) + ENNReal.ofReal α < 1 :=
    (ENNReal.add_lt_add hgt hlt).trans_eq hsum
  rw [← ENNReal.ofReal_add (by linarith) hα0, sub_add_cancel, ENNReal.ofReal_one] at h1
  exact lt_irrefl _ h1

/-- **Birkhoff–Egorov Uniform Tail Set**: on a compact metric Borel space, for any ergodic
probability system `(f, μ)`, continuous observable `φ : X → ℝ`, `δ > 0`, and `γ ∈ Ioo (0 : ℝ) 1`,
there exists `l ≥ 1` such that the measurable uniform tail set
`Y = {x : X | ∀ n ≥ l, |birkhoffAverage ℝ f φ n x - ∫ y, φ y ∂μ| < δ}` has measure strictly greater
than `ENNReal.ofReal (1 - γ / 2)` (and hence strictly greater than `1 - ENNReal.ofReal γ`). -/
theorem exists_ergodic_birkhoff_tail_set
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hErg : Ergodic f μ)
    {φ : X → ℝ} (hφ : Continuous φ) {δ : ℝ} (hδ : 0 < δ) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    ∃ l : ℕ, 1 ≤ l ∧
      MeasurableSet {x : X | ∀ n ≥ l, |birkhoffAverage ℝ f φ n x - ∫ y, φ y ∂μ| < δ} ∧
      ENNReal.ofReal (1 - γ / 2) <
        μ {x : X | ∀ n ≥ l, |birkhoffAverage ℝ f φ n x - ∫ y, φ y ∂μ| < δ} ∧
      1 - ENNReal.ofReal γ <
        μ {x : X | ∀ n ≥ l, |birkhoffAverage ℝ f φ n x - ∫ y, φ y ∂μ| < δ} := by
  have hf_meas : Measurable f := hErg.toMeasurePreserving.measurable
  have hae := hErg.ae_tendsto_birkhoffAverage_integral (integrable_of_continuous_compact hφ μ)
  have hmeas_avg : ∀ n : ℕ, Measurable (fun x : X ↦ birkhoffAverage ℝ f φ n x) :=
    fun n ↦ measurable_birkhoffAverage_real hf_meas hφ.measurable n
  obtain ⟨t, ht_meas, ht_le, ht_unif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto'
      (fun n ↦ (hmeas_avg n).aestronglyMeasurable) hae
      (ENNReal.ofReal_pos.mpr (by linarith [hγ.1] : 0 < γ / 4))
  obtain ⟨N₀, hN₀⟩ := (Metric.tendstoUniformlyOn_iff.mp ht_unif δ hδ).exists_forall_of_atTop
  let l : ℕ := max N₀ 1
  let Y : Set X := {x : X | ∀ n ≥ l, |birkhoffAverage ℝ f φ n x - ∫ y, φ y ∂μ| < δ}
  have hY_meas : MeasurableSet Y := by
    rw [show Y = ⋂ (n : ℕ) (_ : l ≤ n),
      {x : X | |birkhoffAverage ℝ f φ n x - ∫ y, φ y ∂μ| < δ} by ext x; simp [Y]]
    exact MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
      (((hmeas_avg n).sub measurable_const).norm) measurableSet_Iio
  have hsub : tᶜ ⊆ Y := fun x hxt n hn ↦ by
    have hlt := hN₀ n ((le_max_left _ _).trans hn) x hxt
    rwa [Real.dist_eq, abs_sub_comm] at hlt
  have hcompl : μ tᶜ + μ t = 1 := by
    rw [prob_compl_eq_one_sub ht_meas, tsub_add_cancel_of_le (prob_le_one (μ := μ))]
  have hμY_gt : ENNReal.ofReal (1 - γ / 2) < μ Y := by
    by_contra! hle
    have hone : ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 - γ / 4) := by
      rw [ENNReal.ofReal_one, ← hcompl]
      refine (add_le_add ((measure_mono hsub).trans hle) ht_le).trans_eq ?_
      rw [← ENNReal.ofReal_add (by linarith [hγ.2]) (by linarith [hγ.1])]; congr 1; ring
    linarith [hγ.1, (ENNReal.ofReal_le_ofReal_iff (by linarith [hγ.1, hγ.2])).mp hone]
  have h1_sub_lt : 1 - ENNReal.ofReal γ < ENNReal.ofReal (1 - γ / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hγ.1.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hγ.2])).mpr (by linarith [hγ.1])
  exact ⟨l, le_max_right _ _, hY_meas, hμY_gt, h1_sub_lt.trans hμY_gt⟩

/-- **Simultaneous Ergodic Block Separated Sets with Potential Sum Lower Bound**: on a compact
metric Borel space, given continuous `f : X → X`, a finite family `(i : Fin j)` of `f`-ergodic
probability measures `ν i`, positive weights `w i > 0`, continuous `φ ψ : X → ℝ`, `ε₀ > 0`,
`δ > 0`, `γ ∈ Ioo (0 : ℝ) 1`, horizon threshold `N_min : ℕ`, and real lower bounds `h : Fin j → ℝ`
satisfying `ENNReal.ofReal (h i) ≤ katokLowerScaleEntropy (ν i) f (5 * ε₀ / 4) (ENNReal.ofReal γ)`,
there exist `nHat ≥ N_min` (with `1 ≤ ⌊w i * nHat⌋₊` for all `i`) and finite sets
`S : Fin j → Finset X` such that for every `i : Fin j` (`ni = ⌊w i * nHat⌋₊`), `S i` is nonempty,
`(ni, 5 * ε₀ / 4)`-separated, has `φ`-Birkhoff average within `δ` of `∫ φ d(ν i)`, and satisfies
`exp (ni * (h i + log (1 / (5 * ε₀)) * ∫ ψ d(ν i) - 2 * γ)) ≤
∑ x ∈ S i, exp (birkhoffSum f ψ ni x * log (1 / (5 * ε₀)))`. -/
theorem exists_ergodic_sep_finset_pot_ge
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) {j : ℕ} (ν : Fin j → ProbabilityMeasure X)
    (hErg : ∀ i : Fin j, Ergodic f (ν i : Measure X))
    (w : Fin j → ℝ) (hw : ∀ i : Fin j, 0 < w i)
    {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    {ε₀ δ γ : ℝ} (hε₀ : 0 < ε₀) (hδ : 0 < δ) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (N_min : ℕ) (h : Fin j → ℝ)
    (hh : ∀ i : Fin j, ENNReal.ofReal (h i) ≤
      MeasureTheory.katokLowerScaleEntropy (ν i : Measure X) f (5 * ε₀ / 4) (ENNReal.ofReal γ)) :
    ∃ (nHat : ℕ) (S : Fin j → Finset X),
      N_min ≤ nHat ∧ (∀ i : Fin j, 1 ≤ ⌊w i * (nHat : ℝ)⌋₊) ∧
      ∀ i : Fin j,
        let ni := ⌊w i * (nHat : ℝ)⌋₊
        (S i).Nonempty ∧
        Dynamics.IsMetricSeparated f Set.univ ni (5 * ε₀ / 4) (S i : Set X) ∧
        (∀ x ∈ S i, |birkhoffAverage ℝ f φ ni x - ∫ y, φ y ∂(ν i : Measure X)| < δ) ∧
        Real.exp ((ni : ℝ) *
            (h i + Real.log (1 / (5 * ε₀)) * ∫ y, ψ y ∂(ν i : Measure X) - 2 * γ)) ≤
          ∑ x ∈ S i, Real.exp (birkhoffSum f ψ ni x * Real.log (1 / (5 * ε₀))) := by
  classical
  let β : ℝ := Real.log (1 / (5 * ε₀))
  let ηψ : ℝ := γ / (|β| + 1)
  have hηψ : 0 < ηψ := div_pos hγ.1 (by positivity)
  have hγ_half : γ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hγ.1], by linarith [hγ.2]⟩
  have hcomp : ∀ i : Fin j, ∃ (K : ℕ) (G : Set X), 1 ≤ K ∧
      1 - ENNReal.ofReal γ < (ν i : Measure X) G ∧
      (∀ m ≥ K, ∀ x ∈ G,
        |birkhoffAverage ℝ f φ m x - ∫ y, φ y ∂(ν i : Measure X)| < δ ∧
        (m : ℝ) * (β * ∫ y, ψ y ∂(ν i : Measure X) - γ) ≤ birkhoffSum f ψ m x * β) ∧
      (∀ m ≥ K, ENNReal.ofReal (Real.exp ((m : ℝ) * (h i - γ))) ≤
        (MeasureTheory.katokBallMincard (ν i : Measure X) f m (5 * ε₀ / 4)
          (ENNReal.ofReal γ) : ℝ≥0∞)) := fun i ↦ by
    obtain ⟨l₁, _, hYφ_meas, hYφ_gt, -⟩ :=
      exists_ergodic_birkhoff_tail_set (hErg i) hφ hδ hγ_half
    obtain ⟨l₂, _, hYψ_meas, hYψ_gt, -⟩ :=
      exists_ergodic_birkhoff_tail_set (hErg i) hψ hηψ hγ_half
    let Yφ := {x : X | ∀ n ≥ l₁, |birkhoffAverage ℝ f φ n x - ∫ y, φ y ∂(ν i : Measure X)| < δ}
    let Yψ := {x : X | ∀ n ≥ l₂, |birkhoffAverage ℝ f ψ n x - ∫ y, ψ y ∂(ν i : Measure X)| < ηψ}
    let G : Set X := Yφ ∩ Yψ
    have hG_gt : 1 - ENNReal.ofReal γ < (ν i : Measure X) G := by
      have hcφ := measure_compl_le_of_gt hYφ_meas (by linarith [hγ.1]) (by linarith [hγ.2]) hYφ_gt
      have hcψ := measure_compl_le_of_gt hYψ_meas (by linarith [hγ.1]) (by linarith [hγ.2]) hYψ_gt
      have hcG : (ν i : Measure X) Gᶜ ≤ ENNReal.ofReal (γ / 2) := by
        rw [show Gᶜ = Yφᶜ ∪ Yψᶜ from compl_inter Yφ Yψ]
        refine (measure_union_le _ _).trans ((add_le_add hcφ hcψ).trans_eq ?_)
        rw [← ENNReal.ofReal_add (by linarith [hγ.1]) (by linarith [hγ.1])]; congr 1; ring
      have hsumG : (ν i : Measure X) G + (ν i : Measure X) Gᶜ = 1 := by
        rw [prob_compl_eq_one_sub (hYφ_meas.inter hYψ_meas),
          add_tsub_cancel_of_le (prob_le_one (μ := (ν i : Measure X)))]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hγ.1.le]
      by_contra! hle
      have h1 : ENNReal.ofReal 1 ≤ ENNReal.ofReal (1 - γ / 2) := by
        rw [ENNReal.ofReal_one, ← hsumG]
        refine (add_le_add hle hcG).trans_eq ?_
        rw [← ENNReal.ofReal_add (by linarith [hγ.2]) (by linarith [hγ.1])]; congr 1; ring
      linarith [hγ.1, (ENNReal.ofReal_le_ofReal_iff (by linarith [hγ.1, hγ.2])).mp h1]
    let ui : ℕ → ℝ≥0∞ := fun m ↦
      (MeasureTheory.katokBallMincard (ν i : Measure X) f m (5 * ε₀ / 4)
        (ENNReal.ofReal γ) : ℝ≥0∞)
    have hlt_exp : ((h i - γ : ℝ) : EReal) < expGrowthInf ui := by
      have heq :=
        coe_katokLowerScaleEntropy_eq_expGrowthInf (ν i : Measure X) f (5 * ε₀ / 4)
          (ENNReal.ofReal γ)
      rcases le_or_gt 0 (h i) with hhi_nn | hhi_neg
      · have hle_er : ((h i : ℝ) : EReal) ≤ expGrowthInf ui := by
          have h1 := EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hh i)
          rwa [EReal.coe_ennreal_ofReal, max_eq_left hhi_nn, heq] at h1
        exact (EReal.coe_lt_coe_iff.mpr (by linarith [hγ.1])).trans_le hle_er
      · exact (EReal.coe_lt_coe_iff.mpr (by linarith [hγ.1] : h i - γ < 0)).trans_le
          (heq ▸ EReal.coe_ennreal_nonneg _)
    obtain ⟨M_ent, hM_ent⟩ := (ExpGrowth.eventually_exp_le hlt_exp).exists_forall_of_atTop
    let K : ℕ := max (max l₁ l₂) (max M_ent 1)
    refine ⟨K, G, (le_max_right _ _).trans (le_max_right _ _), hG_gt, fun m hm x hxG ↦ ?_,
      fun m hm ↦ ?_⟩
    · have hm_pos : (0 : ℝ) < (m : ℝ) :=
        Nat.cast_pos.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hm)
      refine ⟨hxG.1 m (((le_max_left _ _).trans (le_max_left _ _)).trans hm), ?_⟩
      have hψ_lt := hxG.2 m (((le_max_right _ _).trans (le_max_left _ _)).trans hm)
      have hprod_le : |(birkhoffAverage ℝ f ψ m x - ∫ y, ψ y ∂(ν i : Measure X)) * β| ≤ γ := by
        rw [abs_mul]
        calc |birkhoffAverage ℝ f ψ m x - ∫ y, ψ y ∂(ν i : Measure X)| * |β|
            ≤ ηψ * (|β| + 1) := mul_le_mul hψ_lt.le (by linarith) (abs_nonneg β) hηψ.le
          _ = γ := div_mul_cancel₀ γ (by positivity)
      have havg_ge : β * ∫ y, ψ y ∂(ν i : Measure X) - γ ≤ birkhoffAverage ℝ f ψ m x * β := by
        linarith [(abs_le.mp hprod_le).1]
      simpa only [birkhoffAverage, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne',
        one_mul] using mul_le_mul_of_nonneg_left havg_ge hm_pos.le
    · have hexp := hM_ent m (((le_max_left _ _).trans (le_max_right _ _)).trans hm)
      have hcoe : ((h i - γ : ℝ) : EReal) * (m : EReal) =
          (((m : ℝ) * (h i - γ) : ℝ) : EReal) := by
        rw [show (m : EReal) = ((m : ℝ) : EReal) by norm_cast, ← EReal.coe_mul, mul_comm]
      rwa [hcoe, EReal.exp_coe] at hexp
  choose K G hK_pos hG_gt hG_birk hG_ent using hcomp
  choose Ni hNi using fun i : Fin j ↦ exists_nat_ge ((K i : ℝ) / w i)
  let nHat : ℕ := max N_min (Finset.univ.sup Ni)
  have hni_ge_K : ∀ i : Fin j, K i ≤ ⌊w i * (nHat : ℝ)⌋₊ := fun i ↦ by
    have hNi_le : (Ni i : ℝ) ≤ (nHat : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := Ni) (Finset.mem_univ i)).trans (le_max_right _ _)
    exact Nat.le_floor (by
      linarith [(div_le_iff₀ (hw i)).mp (hNi i), mul_le_mul_of_nonneg_left hNi_le (hw i).le])
  have hni_pos : ∀ i : Fin j, 1 ≤ ⌊w i * (nHat : ℝ)⌋₊ :=
    fun i ↦ (hK_pos i).trans (hni_ge_K i)
  choose S hS_sep hS_span using fun i : Fin j ↦
    exists_maximal_sep_and_span hf (G i) (hni_pos i) (by positivity : 0 < 5 * ε₀ / 4)
  refine ⟨nHat, S, le_max_left _ _, hni_pos, fun i ↦ ?_⟩
  let ni : ℕ := ⌊w i * (nHat : ℝ)⌋₊
  have hcov_Si : 1 - ENNReal.ofReal γ <
      (ν i : Measure X) (⋃ x ∈ S i, Dynamics.bowenBall f ni x (5 * ε₀ / 4)) :=
    (hG_gt i).trans_le (measure_mono fun y hyG ↦ by
      obtain ⟨x, hxS, hyx⟩ := Dynamics.isMetricSpanning_iff.mp (hS_span i) y hyG
      exact mem_iUnion₂.mpr ⟨x, hxS, hyx⟩)
  have hSi_ne : (S i).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hcov_Si
  have hSi_sub_G : ((S i : Finset X) : Set X) ⊆ G i :=
    (Dynamics.isMetricSeparated_iff.mp (hS_sep i)).1
  have hcard_ge : Real.exp ((ni : ℝ) * (h i - γ)) ≤ ((S i).card : ℝ) := by
    have h1 := (hG_ent i ni (hni_ge_K i)).trans
      (ENat.toENNReal_mono (MeasureTheory.katokBallMincard_le_card hcov_Si))
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp h1
  refine ⟨hSi_ne,
    Dynamics.isMetricSeparated_iff.mpr
      ⟨subset_univ _, (Dynamics.isMetricSeparated_iff.mp (hS_sep i)).2⟩,
    fun x hx ↦ (hG_birk i ni (hni_ge_K i) x (hSi_sub_G hx)).1, ?_⟩
  calc Real.exp ((ni : ℝ) * (h i + β * ∫ y, ψ y ∂(ν i : Measure X) - 2 * γ))
      = Real.exp ((ni : ℝ) * (h i - γ)) *
          Real.exp ((ni : ℝ) * (β * ∫ y, ψ y ∂(ν i : Measure X) - γ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ ((S i).card : ℝ) *
          Real.exp ((ni : ℝ) * (β * ∫ y, ψ y ∂(ν i : Measure X) - γ)) :=
        mul_le_mul_of_nonneg_right hcard_ge (Real.exp_nonneg _)
    _ = ∑ _x ∈ S i, Real.exp ((ni : ℝ) * (β * ∫ y, ψ y ∂(ν i : Measure X) - γ)) := by simp
    _ ≤ ∑ x ∈ S i, Real.exp (birkhoffSum f ψ ni x * β) :=
        Finset.sum_le_sum fun x hx ↦
          Real.exp_le_exp.mpr (hG_birk i ni (hni_ge_K i) x (hSi_sub_G hx)).2

end ErgodicSeparatedBlocks

end Papers.arxiv_2407_15027

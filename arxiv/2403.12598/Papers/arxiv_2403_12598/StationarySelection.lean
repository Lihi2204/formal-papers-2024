module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keller, Mert Ugurlu, "Fixation
   probability in Moran-like Processes on graphs", arXiv:2403.12598,
   https://arxiv.org/abs/2403.12598. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2403_12598.SpatialMoranModel

import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Kernel.ClosedClass.Basic
import TauCeti.Probability.MarkovChain.FiniteEntrance
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.Process.StoppedValue

/-!
# Stationary Selection, Martingale Optional Stopping, and the Isothermal Theorem

This module formalizes the martingale arguments and main stationary-selection results from
Sections 1.1, 2.3, 3, 3.1, and 5 of Peter Keller and Mert Ugurlu, *Fixation probability in
Moran-like Processes on graphs* (`arXiv:2403.12598v1`), under standard Lean axioms:

1. **Martingale optional stopping and finite-chain absorption**:
   optional stopping at almost surely finite stopping times for uniformly bounded martingales,
   pathwise identification of fixation events with absorption at the all-mutant state, and almost
   sure finiteness of `classicMoranAbsorptionTime` and `absorptionTime`.
2. **Classic one-dimensional Moran martingales and fixation theorem**:
   neutral coordinate martingale (`martingale_classicMoran_one`), non-neutral exponential
   martingale (`martingale_classicMoran_pow`), and identification of `classicMoranFixationProb`
   with `moranFixationProb` (`classicMoranFixationProb_eq_moranFixationProb`).
3. **Stationary Selection Theorem and Isothermal Theorem**:
   macroscopic step increment (`macSMPStep`) and its conditional expectation identities, neutral
   mutant-count martingale (`martingale_macSMPReal_one`), exponential mutant-count process
   (`expMutantProcess`) and its martingale property (`martingale_expMutantProcess`), positivity of
   `probIncrease` and `probDecrease` on transient configurations, the Stationary Selection Theorem
   (`fixationProb_stationaryPolicy`, `fixationProbFrom_stationaryPolicy`), equivalence with the
   classic Moran fixation probability (`fixationProb_stationaryPolicy_eq_classicMoranFixationProb`),
   and the Isothermal Theorem (`fixationProb_uniformPolicy_of_mem_doublyStochastic`,
   `fixationProb_uniformPolicy_of_isIsothermal`).
4. **Characterization of stationary selection by constant `p⁻ / p⁺` ratio**:
   general ratio decomposition (`probDecrease_div_probIncrease_eq`), difference-vector stationarity
   criterion (`sub_transpose_weightedMatrix_mulVec_one_eq_zero_iff`), and necessity and sufficiency
   of stationary selection for constancy of `probDecrease / probIncrease` across transient states
   (`exists_const_probDecrease_div_probIncrease_iff_eq_stationaryPolicy`,
   `exists_const_probDecrease_div_probIncrease_iff_of_pos`).
5. **Conditional non-idle step probabilities and non-isothermal witness**:
   non-idle step ratios `r / (r + 1)` and `1 / (r + 1)` under stationary selection, together with
   an explicit strongly connected non-isothermal 3-vertex population structure satisfying all
   hypotheses of `fixationProb_stationaryPolicy`.

## Main declarations

* Classic Moran martingales & fixation: `martingale_classicMoran_one`,
  `martingale_classicMoran_pow`, `ae_classicMoranAbsorptionTime_lt_top`,
  `classicMoranFixationProb_eq_moranFixationProb`.
* Spatial absorption & martingales: `ae_fixationTime_lt_top_iff`, `ae_absorptionTime_lt_top`,
  `macSMPStep`, `condExp_macSMPStep`, `condExp_macSMPStep_of_stationary`,
  `martingale_macSMPReal_one`, `expMutantProcess`, `martingale_expMutantProcess`.
* Stationary Selection & Isothermal Theorems: `probIncrease_pos_of_transient`,
  `probDecrease_pos_of_transient`, `probDecrease_div_probIncrease_stationaryPolicy`,
  `fixationProb_stationaryPolicy`, `fixationProbFrom_stationaryPolicy`,
  `fixationProb_stationaryPolicy_eq_classicMoranFixationProb`,
  `fixationProb_uniformPolicy_of_mem_doublyStochastic`,
  `fixationProb_uniformPolicy_of_isIsothermal`,
  `fixationProb_completeWeightMatrix_finTwo_ne_printedIsothermal`.
* Ratio constancy & non-idle probabilities: `probDecrease_div_probIncrease_eq`,
  `probDecrease_div_probIncrease_finTwo_ne_printedRatioConst`,
  `sub_transpose_weightedMatrix_mulVec_one_eq_zero_iff`,
  `exists_const_probDecrease_div_probIncrease_iff_eq_stationaryPolicy`,
  `exists_const_probDecrease_div_probIncrease_iff_of_pos`,
  `probIncrease_div_add_stationaryPolicy`, `probDecrease_div_add_stationaryPolicy`,
  `exists_nonIsothermal_fixationProb_stationaryPolicy`.

## Source correspondence

* `article.tex`, Section 1.1 (lines 163–220): classic Moran martingales and fixation probability.
* `article.tex`, Section 2.3 (lines 398–419) and Section 3 (lines 546–653): Stationary Selection
  Theorem and Isothermal Theorem.
* `article.tex`, Section 3.1 (lines 694–750): constancy of
  `p^- / p^+` characterizes stationary selection.
* `article.tex`, Section 5 (lines 1239–1242): conditional non-idle
  transition probabilities `r / (r + 1)` and `1 / (r + 1)` under stationary selection.

## Formalization Notes

* In `arXiv:2403.12598v1`, Section 2.3, `\label{theo:IsothermalTheorem}` (line 413), the displayed
  formula for $r \neq 1$ prints $(1 - 1 / r^i) / (1 - 1 / r)$, omitting the population-size
  exponent $n$ in the denominator $(1 - 1 / r^n)$ (which is written with $r^n$ in
  `\label{eq:MoranFixationProb}` and `\label{theo:stationarySelectionTheorem}`). The theorem
  `fixationProb_completeWeightMatrix_finTwo_ne_printedIsothermal` exhibits the discrepancy on
  $V = \mathrm{Fin}\,2$ with $W = \mathrm{completeWeightMatrix}\,(\mathrm{Fin}\,2)$, $r = 2$, and
  $i = 1$, where the fixation probability is $2 / 3$ while $(1 - 1 / 2^1) / (1 - 1 / 2) = 1$.
* In `arXiv:2403.12598v1`, Section 3.1, `\label{eq:ratioConst}` (line 732), the ratio display
  prints $+ X_k (W_\mu - W_\mu^\top)\mathbf{1}^\top$ in the numerator rather than
  $- X_k (W_\mu - W_\mu^\top)\mathbf{1}^\top$ (equivalently
  $+ X_k (W_\mu^\top - W_\mu)\mathbf{1}^\top$). This sign does not affect the stationarity
  characterization in `\label{theo:stationarySelectionNoAlternative}`; the repaired identity is
  proved in `probDecrease_div_probIncrease_eq`, and the discrepancy on $V = \mathrm{Fin}\,2$ is
  recorded in `probDecrease_div_probIncrease_finTwo_ne_printedRatioConst`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2403_12598

/-! ### Part 1: Martingale Optional Stopping and Finite-Chain Absorption Engine -/

section AbsorptionEngine

/-- Optional stopping at an almost surely finite stopping time for a uniformly bounded real-valued
martingale on a finite measure space. -/
private theorem integral_stoppedValue_eq_of_martingale {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {𝒢 : Filtration ℕ m0} {f : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} (hf : Martingale f 𝒢 P) (hτ : IsStoppingTime 𝒢 τ)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) (hbdd : ∃ C : ℝ, ∀ k ω, ‖f k ω‖ ≤ C) :
    ∫ ω, stoppedValue f τ ω ∂P = ∫ ω, f 0 ω ∂P := by
  obtain ⟨C, hC⟩ := hbdd
  let τN : ℕ → Ω → WithTop ℕ := fun N ω ↦ min (τ ω) (N : WithTop ℕ)
  have hτN : ∀ N, IsStoppingTime 𝒢 (τN N) := fun N ↦ hτ.min (isStoppingTime_const 𝒢 N)
  have hleN : ∀ N ω, τN N ω ≤ (N : WithTop ℕ) := fun N ω ↦ min_le_right _ _
  have h0_stop : IsStoppingTime 𝒢 (fun _ : Ω ↦ ((0 : ℕ) : WithTop ℕ)) := isStoppingTime_const 𝒢 0
  have h0_le : ∀ N, (fun _ : Ω ↦ ((0 : ℕ) : WithTop ℕ)) ≤ τN N := fun N ω ↦ by
    cases h : τN N ω with
    | top => exact le_top
    | coe k => exact WithTop.coe_le_coe.mpr (Nat.zero_le k)
  have heqN : ∀ N, ∫ ω, stoppedValue f (τN N) ω ∂P = ∫ ω, f 0 ω ∂P := fun N ↦ by
    have hle1 := hf.submartingale.expected_stoppedValue_mono h0_stop (hτN N) (h0_le N) (hleN N)
    have hle2 := hf.neg.submartingale.expected_stoppedValue_mono h0_stop (hτN N) (h0_le N) (hleN N)
    change ∫ x, f 0 x ∂P ≤ ∫ x, stoppedValue f (τN N) x ∂P at hle1
    change ∫ x, -f 0 x ∂P ≤ ∫ x, -stoppedValue f (τN N) x ∂P at hle2
    rw [integral_neg, integral_neg, neg_le_neg_iff] at hle2
    exact le_antisymm hle2 hle1
  have hlim : Tendsto (fun N ↦ ∫ ω, stoppedValue f (τN N) ω ∂P) atTop
      (nhds (∫ ω, stoppedValue f τ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun N ↦ (hf.submartingale.integrable_stoppedValue (hτN N) (hleN N)).aestronglyMeasurable)
      (integrable_const C)
      (fun N ↦ ae_of_all P fun ω ↦ hC _ ω) ?_
    filter_upwards [hfin] with ω hω
    obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hω.ne
    refine tendsto_atTop_of_eventually_const (i₀ := M) fun N hMN ↦ ?_
    have hmin : τN N ω = τ ω := by
      change min (τ ω) (N : WithTop ℕ) = τ ω
      rw [← hM]
      exact min_eq_left (WithTop.coe_le_coe.mpr hMN)
    simp [stoppedValue, hmin]
  exact tendsto_nhds_unique hlim (by simpa only [heqN] using tendsto_const_nhds)

/-- Any function $h : S \to \mathbb{R}$ on a finite discrete state space satisfying
$\int y, h(y)\,\mathrm{d}(\kappa x) = h(x)$ defines a bounded `Filtration.piLE`-martingale under
`markovChainLaw ν κ`. -/
private theorem martingale_comp_markovChainLaw {S : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S)
    [IsFiniteMeasure ν] (h : S → ℝ) (hharm : ∀ x : S, ∫ y, h y ∂(κ x) = h x) :
    Martingale (fun k (ω : ℕ → S) ↦ h (ω k)) Filtration.piLE (markovChainLaw ν κ) := by
  let _ := Fintype.ofFinite S
  have hb : ∃ C : ℝ, ∀ x : S, ‖h x‖ ≤ C :=
    ⟨∑ z : S, ‖h z‖, fun x ↦ Finset.single_le_sum (fun z _ ↦ norm_nonneg (h z)) (Finset.mem_univ x)⟩
  obtain ⟨C, hC⟩ := hb
  have hadp : StronglyAdapted Filtration.piLE (fun k (ω : ℕ → S) ↦ h (ω k)) := fun k ↦
    (Measurable.of_discrete (f := h)).stronglyMeasurable.comp_measurable (Filtration.adapted_piLE k)
  have hint : ∀ k, Integrable (fun ω : ℕ → S ↦ h (ω k)) (markovChainLaw ν κ) := fun k ↦
    ⟨(hadp k).mono (Filtration.piLE.le k) |>.aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ hC (ω k))⟩
  refine martingale_nat hadp hint fun k ↦ ?_
  filter_upwards [(isMarkovChain_markovChainLaw ν κ).condExp_eq k h Measurable.of_discrete
    ⟨C, hC⟩] with ω hω
  exact (hharm (ω k)).symm.trans hω.symm

/-- For a countable-state Markov chain with distinct states `a ≠ b` where `{a}` is closed under `κ`,
hitting `{b}` in finite time is a.e. equivalent to hitting `{a, b}` in finite time with stopped
state `b`. -/
private theorem ae_hittingAfter_singleton_lt_top_iff {S : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S)
    {a b : S} (hab : a ≠ b) (ha : κ.IsClosedSet {a}) :
    ∀ᵐ ω ∂markovChainLaw ν κ,
      hittingAfter (fun k w ↦ w k) {b} 0 ω < ⊤ ↔
        hittingAfter (fun k w ↦ w k) {a, b} 0 ω < ⊤ ∧
          stoppedValue (fun k w ↦ w k) (hittingAfter (fun k w ↦ w k) {a, b} 0) ω = b := by
  filter_upwards [κ.ae_forall_reaches ν] with ω hreach
  set Tb := hittingAfter (fun k (w : ℕ → S) ↦ w k) {b} 0
  set Tab := hittingAfter (fun k (w : ℕ → S) ↦ w k) {a, b} 0
  constructor
  · intro hTb
    have hex : ∃ n : ℕ, ω n = b := by
      have hne : Tb ω ≠ ⊤ := hTb.ne
      rw [Ne, hittingAfter_eq_top_iff] at hne
      push Not at hne
      obtain ⟨n, _, hn⟩ := hne
      exact ⟨n, Set.mem_singleton_iff.mp hn⟩
    obtain ⟨n, hn⟩ := hex
    have hle : Tab ω ≤ (n : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le n) (by simp [hn])
    have hTab_lt : Tab ω < ⊤ := hle.trans_lt (WithTop.coe_lt_top n)
    refine ⟨hTab_lt, ?_⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hTab_lt.ne
    have hmn : m ≤ n := WithTop.coe_le_coe.mp (hm.trans_le hle)
    have hstop_eq : stoppedValue (fun k (w : ℕ → S) ↦ w k) Tab ω = ω m :=
      stoppedValue_of_eq hm.symm
    have hmem : ω (Tab ω).untopA ∈ ({a, b} : Set S) := hittingAfter_mem_set_of_ne_top hTab_lt.ne
    have hmem' : ω m ∈ ({a, b} : Set S) := by
      have huntop : stoppedValue (fun k (w : ℕ → S) ↦ w k) Tab ω = ω (Tab ω).untopA := rfl
      rwa [← hstop_eq, huntop]
    rcases hmem' with rfl | hmb
    · exfalso
      have hab_reach : κ.Reaches (ω m) b := hn ▸ hreach m n hmn
      exact hab (Set.mem_singleton_iff.mp
        (ha.mem_of_reaches (measurableSet_singleton _) (Set.mem_singleton _) hab_reach)).symm
    · rw [hstop_eq, Set.mem_singleton_iff.mp hmb]
  · rintro ⟨hTab_lt, hstop⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hTab_lt.ne
    have hwm : ω m = b := (stoppedValue_of_eq hm.symm).symm.trans hstop
    exact (hittingAfter_le_of_mem (Nat.zero_le m) (Set.mem_singleton_iff.mpr hwm)).trans_lt
      (WithTop.coe_lt_top m)

/-- Two-point optional stopping formula for a bounded harmonic observable `h : S → ℝ` on a finite
Markov chain absorbed almost surely in `{a, b}` with `{a}` closed and initial probability law `ν`
on which `h = c₀` almost everywhere. -/
private theorem real_hittingAfter_eq_div_of_harmonic {S : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S)
    [IsProbabilityMeasure ν] {a b : S} (hab : a ≠ b) (ha : κ.IsClosedSet {a})
    (hfin : ∀ᵐ ω ∂markovChainLaw ν κ, hittingAfter (fun k w ↦ w k) {a, b} 0 ω < ⊤)
    (h : S → ℝ) (hharm : ∀ x : S, ∫ y, h y ∂(κ x) = h x) (hba : h b ≠ h a)
    {c₀ : ℝ} (hν : ∀ᵐ x ∂ν, h x = c₀) :
    (markovChainLaw ν κ).real {ω | hittingAfter (fun k w ↦ w k) {b} 0 ω < ⊤} =
      (c₀ - h a) / (h b - h a) := by
  let _ := Fintype.ofFinite S
  let P := markovChainLaw ν κ
  let Tb := hittingAfter (fun k (w : ℕ → S) ↦ w k) {b} 0
  let Tab := hittingAfter (fun k (w : ℕ → S) ↦ w k) {a, b} 0
  have hmart := martingale_comp_markovChainLaw κ ν h hharm
  have hTab_stop : IsStoppingTime Filtration.piLE Tab :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter MeasurableSet.of_discrete
  have hb : ∃ C : ℝ, ∀ k (ω : ℕ → S), ‖h (ω k)‖ ≤ C :=
    ⟨∑ z : S, ‖h z‖,
      fun k ω ↦ Finset.single_le_sum (fun z _ ↦ norm_nonneg (h z)) (Finset.mem_univ (ω k))⟩
  have host := integral_stoppedValue_eq_of_martingale hmart hTab_stop hfin hb
  have hinit : ∫ ω, h (ω 0) ∂(markovChainLaw ν κ) = c₀ := by
    rw [← integral_map (measurable_pi_apply 0).aemeasurable
      (Measurable.of_discrete (f := h)).aestronglyMeasurable,
      markovChainLaw_map_eval_zero ν κ, integral_congr_ae hν, integral_const]
    simp [Measure.real]
  have hTb_meas : MeasurableSet {ω : ℕ → S | Tb ω < ⊤} := by
    have hTb_stop : IsStoppingTime Filtration.piLE Tb :=
      Filtration.adapted_piLE.isStoppingTime_hittingAfter MeasurableSet.of_discrete
    convert hTb_stop.measurableSet_eq_top.compl using 1
    ext ω; simp [lt_top_iff_ne_top]
  have hae_decomp : stoppedValue (fun k (ω : ℕ → S) ↦ h (ω k)) Tab =ᵐ[P]
      fun ω ↦ h a + (h b - h a) * ({ω' : ℕ → S | Tb ω' < ⊤}.indicator 1 ω) := by
    filter_upwards [hfin, ae_hittingAfter_singleton_lt_top_iff κ ν hab ha] with ω hω_fin hω_iff
    have hmem : ω (Tab ω).untopA ∈ ({a, b} : Set S) := hittingAfter_mem_set_of_ne_top hω_fin.ne
    have hval : stoppedValue (fun k (w : ℕ → S) ↦ h (w k)) Tab ω = h (ω (Tab ω).untopA) := rfl
    have hvalS : stoppedValue (fun k (w : ℕ → S) ↦ w k) Tab ω = ω (Tab ω).untopA := rfl
    rw [hval]
    by_cases hTbω : Tb ω < ⊤
    · have hb_eq : ω (Tab ω).untopA = b := hvalS ▸ (hω_iff.mp hTbω).2
      have hmem_Tb : ω ∈ {ω' : ℕ → S | Tb ω' < ⊤} := hTbω
      rw [hb_eq, Set.indicator_of_mem hmem_Tb, Pi.one_apply]
      ring
    · have hnb : ω (Tab ω).untopA ≠ b := fun hb_eq ↦ hTbω (hω_iff.mpr ⟨hω_fin, hvalS.trans hb_eq⟩)
      have hnmem_Tb : ω ∉ {ω' : ℕ → S | Tb ω' < ⊤} := hTbω
      rcases hmem with ha_eq | hb_mem
      · rw [ha_eq, Set.indicator_of_notMem hnmem_Tb]
        ring
      · exact absurd (Set.mem_singleton_iff.mp hb_mem) hnb
  have hint_ind : Integrable ({ω' : ℕ → S | Tb ω' < ⊤}.indicator (1 : (ℕ → S) → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hTb_meas
  have hP_univ : P.real Set.univ = 1 := by simp [P, Measure.real]
  have hstop_int : ∫ ω, stoppedValue (fun k (ω : ℕ → S) ↦ h (ω k)) Tab ω ∂P =
      h a + (h b - h a) * P.real {ω | Tb ω < ⊤} := by
    rw [integral_congr_ae hae_decomp, integral_add (integrable_const (h a))
      (hint_ind.const_mul (h b - h a)), integral_const, hP_univ, one_smul,
      integral_const_mul, integral_indicator_one hTb_meas]
  have hlin : h a + (h b - h a) * P.real {ω | Tb ω < ⊤} = c₀ :=
    hstop_int.symm.trans (host.trans hinit)
  have hsub_ne : h b - h a ≠ 0 := sub_ne_zero.mpr hba
  exact eq_div_of_mul_eq hsub_ne (by linarith)

/-- Along any strongly connected nonnegative weight matrix `W`, if `x u = true` and `x w = false`,
some positive-weight directed edge crosses from `{v | x v = true}` to `{v' | x v' = false}`. -/
private lemma exists_edge_across {V : Type*} {W : Matrix V V ℝ} (hW_irr : W.IsIrreducible)
    (x : V → Bool) {u w : V} (hu : x u = true) (hw : x w = false) :
    ∃ v v', x v = true ∧ x v' = false ∧ 0 < W v v' := by
  let : Quiver V := W.toQuiver
  obtain ⟨p, hp⟩ := hW_irr.connected u w
  clear hp
  induction p with
  | nil => simp [hu] at hw
  | @cons b c _ e ih =>
    cases hxb : x b
    · exact ih hxb
    · exact ⟨b, c, hxb, hw, e.down⟩

/-- On any transient configuration $0 < \mathrm{mutantCount}(x) < |V|$ of an irreducible graph with
strictly positive selection policy $\mu$ and fitness $0 < r$, `probIncrease W μ r x > 0`. -/
theorem probIncrease_pos_of_transient {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW_irr : W.IsIrreducible) {μ : V → ℝ} (hμ : IsProbDist μ)
    (hμ_pos : ∀ v, 0 < μ v) {r : ℝ} (hr : 0 < r) {x : V → Bool}
    (hx0 : 0 < mutantCount x) (hxn : mutantCount x < Fintype.card V) :
    0 < probIncrease W μ r x := by
  have hxw : x ≠ allWildtype V := fun h ↦ hx0.ne' (mutantCount_eq_zero_iff.mpr h)
  have hxm : x ≠ allMutant V := fun h ↦ hxn.ne (mutantCount_eq_card_iff.mpr h)
  have hex_true : ∃ u : V, x u = true := by
    by_contra! h; exact hxw (funext fun u ↦ Bool.eq_false_iff.mpr (h u))
  have hex_false : ∃ w : V, x w = false := by
    by_contra! h
    exact hxm (funext fun w ↦ by cases hxw' : x w <;> simp_all)
  obtain ⟨u, hu⟩ := hex_true
  obtain ⟨w, hw⟩ := hex_false
  obtain ⟨v₀, v₁, hv₀, hv₁, hWv⟩ := exists_edge_across hW_irr x hu hw
  have hden := one_add_sub_mul_mutantMass_pos hμ hr x
  rw [probIncrease_eq_dotProduct_one_sub]
  refine mul_pos (div_pos hr hden) ?_
  simp only [dotProduct, Matrix.mulVec, weightedMatrix_apply, Finset.mul_sum]
  have hterm_nonneg : ∀ v v' : V,
      0 ≤ configVec x v * (μ v * W v v' * (1 - configVec x v')) := fun v v' ↦
    mul_nonneg (configVec_nonneg x v) (mul_nonneg (mul_nonneg (hμ.nonneg v) (hW_irr.nonneg v v'))
      (sub_nonneg.mpr (configVec_le_one x v')))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun v _ ↦ Finset.sum_nonneg fun v' _ ↦ hterm_nonneg v v') (Finset.mem_univ v₀))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun v' _ ↦ hterm_nonneg v₀ v')
    (Finset.mem_univ v₁))
  simpa [configVec_apply, hv₀, hv₁] using mul_pos (hμ_pos v₀) hWv

/-- On any transient configuration $0 < \mathrm{mutantCount}(x) < |V|$ of an irreducible graph with
strictly positive selection policy $\mu$ and fitness $0 < r$, `probDecrease W μ r x > 0`. -/
theorem probDecrease_pos_of_transient {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW_irr : W.IsIrreducible) {μ : V → ℝ} (hμ : IsProbDist μ)
    (hμ_pos : ∀ v, 0 < μ v) {r : ℝ} (hr : 0 < r) {x : V → Bool}
    (hx0 : 0 < mutantCount x) (hxn : mutantCount x < Fintype.card V) :
    0 < probDecrease W μ r x := by
  have hxw : x ≠ allWildtype V := fun h ↦ hx0.ne' (mutantCount_eq_zero_iff.mpr h)
  have hxm : x ≠ allMutant V := fun h ↦ hxn.ne (mutantCount_eq_card_iff.mpr h)
  have hex_true : ∃ u : V, x u = true := by
    by_contra! h; exact hxw (funext fun u ↦ Bool.eq_false_iff.mpr (h u))
  have hex_false : ∃ w : V, x w = false := by
    by_contra! h
    exact hxm (funext fun w ↦ by cases hxw' : x w <;> simp_all)
  obtain ⟨u, hu⟩ := hex_true
  obtain ⟨w, hw⟩ := hex_false
  obtain ⟨v₀, v₁, hv₀, hv₁, hWv⟩ := exists_edge_across hW_irr (fun z ↦ !x z) (u := w) (w := u)
    (by simp [hw]) (by simp [hu])
  have hv₀' : x v₀ = false := by simpa using hv₀
  have hv₁' : x v₁ = true := by simpa using hv₁
  have hden := one_add_sub_mul_mutantMass_pos hμ hr x
  rw [probDecrease_eq_one_sub_dotProduct]
  refine mul_pos (div_pos zero_lt_one hden) ?_
  simp only [dotProduct, Matrix.mulVec, weightedMatrix_apply, Finset.mul_sum]
  have hterm_nonneg : ∀ v v' : V,
      0 ≤ (1 - configVec x) v * (μ v * W v v' * configVec x v') := fun v v' ↦
    mul_nonneg (sub_nonneg.mpr (configVec_le_one x v))
      (mul_nonneg (mul_nonneg (hμ.nonneg v) (hW_irr.nonneg v v')) (configVec_nonneg x v'))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun v _ ↦ Finset.sum_nonneg fun v' _ ↦ hterm_nonneg v v') (Finset.mem_univ v₀))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun v' _ ↦ hterm_nonneg v₀ v')
    (Finset.mem_univ v₁))
  simpa [configVec_apply, hv₀', hv₁'] using mul_pos (hμ_pos v₀) hWv

private lemma isClosedSet_allWildtype {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) {μ : V → ℝ} (hμ : IsProbDist μ)
    {r : ℝ} (hr : 0 < r) :
    (micSMPKernel hW_stoch hμ hr).IsClosedSet {allWildtype V} := by
  rw [Kernel.isClosedSet_def]
  rintro x rfl
  refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun y hy ↦ ?_
  have hy_ne : y ≠ allWildtype V := by simpa using hy
  have hreal : (micSMPKernel hW_stoch hμ hr (allWildtype V)).real {y} = 0 := by
    rw [micSMPKernel_real_singleton, micSMPMatrix_allWildtype hW_stoch hμ r y,
      ite_eq_right_iff.mpr fun h ↦ absurd h hy_ne]
  exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hreal

/-- On a nonempty graph, finite-time fixation of `micSMPLaw` coincides almost surely with
finite-time absorption at `allMutant V`. -/
theorem ae_fixationTime_lt_top_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {W : Matrix V V ℝ} (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) {μ : V → ℝ} (hμ : IsProbDist μ)
    {r : ℝ} (hr : 0 < r) (α : Measure (V → Bool)) :
    ∀ᵐ ω ∂micSMPLaw hW_stoch hμ hr α,
      fixationTime (fun k w ↦ w k) ω < ⊤ ↔
        absorptionTime (fun k w ↦ w k) ω < ⊤ ∧
          stoppedValue (fun k w ↦ w k) (absorptionTime (fun k w ↦ w k)) ω = allMutant V := by
  have hab : allWildtype V ≠ allMutant V := fun h ↦ by
    have hv := congrFun h (Classical.arbitrary V)
    simp [allWildtype_apply, allMutant_apply] at hv
  rw [micSMPLaw_def, fixationTime_def, absorptionTime_def]
  exact ae_hittingAfter_singleton_lt_top_iff (micSMPKernel hW_stoch hμ hr) α hab
    (isClosedSet_allWildtype hW_stoch hμ hr)

/-- For any finite vertex set $V$, irreducible row-stochastic weight matrix $W$, strictly positive
selection distribution $\mu$, fitness $0 < r$, and initial measure $\alpha$, the absorption time of
the microscopic spatial Moran process is almost surely finite. -/
theorem ae_absorptionTime_lt_top {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible)
    {μ : V → ℝ} (hμ : IsProbDist μ) (hμ_pos : ∀ v, 0 < μ v) {r : ℝ} (hr : 0 < r)
    (α : Measure (V → Bool)) :
    ∀ᵐ ω ∂micSMPLaw hW_stoch hμ hr α, absorptionTime (fun k w ↦ w k) ω < ⊤ := by
  let κ := micSMPKernel hW_stoch hμ hr
  have hreach_mutant : ∀ k : ℕ, ∀ x : V → Bool, Fintype.card V - mutantCount x = k →
      0 < mutantCount x → κ.Reaches x (allMutant V) := by
    intro k
    induction k with
    | zero =>
      intro x hkx _
      have hle := mutantCount_le_card x
      have hcard : mutantCount x = Fintype.card V := by omega
      rw [mutantCount_eq_card_iff.mp hcard]
      exact Kernel.Reaches.refl _
    | succ k ih =>
      intro x hkx hx0
      have hxn : mutantCount x < Fintype.card V := by omega
      have hinc := probIncrease_pos_of_transient hW_irr hμ hμ_pos hr hx0 hxn
      rw [probIncrease_def] at hinc
      have hex : ∃ y : V → Bool, mutantCount y = mutantCount x + 1 ∧
          0 < micSMPMatrix W μ r x y := by
        by_contra! hle
        have hsum : (∑ y : V → Bool,
            if mutantCount y = mutantCount x + 1 then micSMPMatrix W μ r x y else 0) ≤ 0 :=
          Finset.sum_nonpos fun y _ ↦ by
            split_ifs with hy
            · exact hle y hy
            · exact le_rfl
        linarith
      obtain ⟨y, hy_cnt, hy_pos⟩ := hex
      have hκ_pos : 0 < κ x {y} := by
        have hreal : (κ x).real {y} = micSMPMatrix W μ r x y :=
          micSMPKernel_real_singleton hW_stoch hμ hr x y
        by_contra h0
        have h0' : κ x {y} = 0 := le_antisymm (le_of_not_gt h0) zero_le
        rw [Measure.real_def, h0', ENNReal.toReal_zero] at hreal
        linarith
      exact (Kernel.reaches_of_pos hκ_pos).trans (ih y (by omega) (by omega))
  have hreach_abs : ∀ x : V → Bool, ∃ m : ℕ, 0 < (κ ^ m) x {allWildtype V, allMutant V} := by
    intro x
    rcases Nat.eq_zero_or_pos (mutantCount x) with hx0 | hx_pos
    · refine ⟨0, ?_⟩
      rw [mutantCount_eq_zero_iff.mp hx0, pow_zero, Kernel.one_def, Kernel.id_apply]
      simp
    · obtain ⟨m, hm⟩ :=
        (Kernel.reaches_def x (allMutant V)).mp (hreach_mutant (Fintype.card V - mutantCount x) x
          rfl hx_pos)
      exact ⟨m, hm.trans_le (measure_mono (by simp))⟩
  rw [micSMPLaw_def, absorptionTime_def]
  filter_upwards [κ.ae_hittingAfter_ne_top_of_finite MeasurableSet.of_discrete hreach_abs α]
    with ω hω
  exact lt_top_iff_ne_top.mpr hω

end AbsorptionEngine

/-! ### Part 2: Classic Moran Martingales and Fixation Theorem (Section 1.1) -/

section ClassicMoranMartingale

private lemma sum_classicMoranMatrix_mul_of_lt (n : ℕ) (r : ℝ) {i : Fin (n + 1)}
    (hi0 : 0 < i.val) (hin : i.val < n) (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), classicMoranMatrix n r i k * g k =
      (1 - classicMoranUp n r i.val - classicMoranDown n r i.val) * g i +
        classicMoranUp n r i.val * g ⟨i.val + 1, by omega⟩ +
        classicMoranDown n r i.val * g ⟨i.val - 1, by omega⟩ := by
  let iUp : Fin (n + 1) := ⟨i.val + 1, by omega⟩
  let iDown : Fin (n + 1) := ⟨i.val - 1, by omega⟩
  have hne1 : i ≠ iUp := fun h ↦ by have := congrArg Fin.val h; dsimp [iUp] at this; omega
  have hne2 : i ≠ iDown := fun h ↦ by have := congrArg Fin.val h; dsimp [iDown] at this; omega
  have hne3 : iUp ≠ iDown := fun h ↦ by
    have := congrArg Fin.val h; dsimp [iUp, iDown] at this; omega
  rw [← Finset.sum_subset (Finset.subset_univ ({i, iUp, iDown} : Finset (Fin (n + 1))))]
  · rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
      Finset.sum_singleton]
    have hv1 : classicMoranMatrix n r i i =
        1 - classicMoranUp n r i.val - classicMoranDown n r i.val := by
      simp [classicMoranMatrix_apply]
    have hv2 : classicMoranMatrix n r i iUp = classicMoranUp n r i.val := by
      simp [classicMoranMatrix_apply, iUp, hne1.symm]
    have hv3 : classicMoranMatrix n r i iDown = classicMoranDown n r i.val := by
      have hd1 : iDown.val ≠ i.val + 1 := by dsimp [iDown]; omega
      have hd2 : iDown.val + 1 = i.val := Nat.sub_add_cancel hi0
      simp only [classicMoranMatrix_apply, hne2.symm, hd1, hd2, ↓reduceIte]
    rw [hv1, hv2, hv3]; ring
  · intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hk1 : k.val ≠ i.val + 1 := fun h ↦ hk.2.1 (Fin.ext h)
    have hk2 : k.val + 1 ≠ i.val := fun h ↦ hk.2.2 (Fin.ext (by dsimp [iDown]; omega))
    simp only [classicMoranMatrix_apply, hk.1, hk1, hk2, ↓reduceIte, zero_mul]

private lemma sum_classicMoranMatrix_mul_of_not_lt (n : ℕ) (r : ℝ) {i : Fin (n + 1)}
    (hi : ¬ (0 < i.val ∧ i.val < n)) (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), classicMoranMatrix n r i k * g k = g i := by
  have hup0 : classicMoranUp n r i.val = 0 := by simp only [classicMoranUp_def, hi, ↓reduceIte]
  have hdown0 : classicMoranDown n r i.val = 0 := by
    simp only [classicMoranDown_def, hi, ↓reduceIte]
  rw [Fintype.sum_eq_single i]
  · simp [classicMoranMatrix_apply, hup0, hdown0]
  · intro k hki
    simp only [classicMoranMatrix_apply, hki, hup0, hdown0, ite_self, ↓reduceIte, zero_mul]

private lemma integral_classicMoranKernel_val (n : ℕ) (i : Fin (n + 1)) :
    ∫ k, (k.val : ℝ) ∂(classicMoranKernel n zero_lt_one i) = (i.val : ℝ) := by
  rw [integral_classicMoranKernel]
  by_cases hi : 0 < i.val ∧ i.val < n
  · rw [sum_classicMoranMatrix_mul_of_lt n 1 hi.1 hi.2]
    simp only [classicMoranUp_one_eq_classicMoranDown_one, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hi.1]
    ring
  · exact sum_classicMoranMatrix_mul_of_not_lt n 1 hi _

private lemma integral_classicMoranKernel_pow (n : ℕ) {r : ℝ} (hr : 0 < r) (i : Fin (n + 1)) :
    ∫ k, (1 / r) ^ k.val ∂(classicMoranKernel n hr i) = (1 / r) ^ i.val := by
  rw [integral_classicMoranKernel]
  by_cases hi : 0 < i.val ∧ i.val < n
  · rw [sum_classicMoranMatrix_mul_of_lt n r hi.1 hi.2]
    change (1 - classicMoranUp n r i.val - classicMoranDown n r i.val) * (1 / r) ^ i.val +
        classicMoranUp n r i.val * (1 / r) ^ (i.val + 1) +
        classicMoranDown n r i.val * (1 / r) ^ (i.val - 1) = (1 / r) ^ i.val
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi.1.ne'
    have hm_sub : i.val - 1 = m := by omega
    rw [classicMoranUp_eq_mul_classicMoranDown, hm_sub, hm, pow_succ, pow_succ]
    linear_combination
      (classicMoranDown n r m.succ * (1 / r) ^ m * (1 / r - 1)) * mul_one_div_cancel hr.ne'
  · exact sum_classicMoranMatrix_mul_of_not_lt n r hi _

/-- Under neutral selection ($r = 1$), the mutant-count coordinate process
$(k, \omega) \mapsto (\omega_k : \mathbb{R})$ is a `Filtration.piLE`-martingale with respect to
`classicMoranLaw n zero_lt_one α`. -/
theorem martingale_classicMoran_one (n : ℕ) (α : Measure (Fin (n + 1))) [IsFiniteMeasure α] :
    Martingale (fun k (ω : ℕ → Fin (n + 1)) ↦ ((ω k).val : ℝ)) Filtration.piLE
      (classicMoranLaw n zero_lt_one α) := by
  rw [classicMoranLaw_def]
  exact martingale_comp_markovChainLaw (classicMoranKernel n zero_lt_one) α
    (fun i : Fin (n + 1) ↦ (i.val : ℝ)) (integral_classicMoranKernel_val n)

/-- For any positive fitness $0 < r$, the exponential process
$(k, \omega) \mapsto (1 / r)^{\omega_k}$ is a `Filtration.piLE`-martingale with respect to
`classicMoranLaw n hr α`. -/
theorem martingale_classicMoran_pow (n : ℕ) {r : ℝ} (hr : 0 < r)
    (α : Measure (Fin (n + 1))) [IsFiniteMeasure α] :
    Martingale (fun k (ω : ℕ → Fin (n + 1)) ↦ (1 / r) ^ (ω k).val) Filtration.piLE
      (classicMoranLaw n hr α) := by
  rw [classicMoranLaw_def]
  exact martingale_comp_markovChainLaw (classicMoranKernel n hr) α
    (fun i : Fin (n + 1) ↦ (1 / r) ^ i.val) (integral_classicMoranKernel_pow n hr)

/-- For any population size $n$, positive fitness $0 < r$, and initial measure $\alpha$, the
absorption time `classicMoranAbsorptionTime n` is almost surely finite under
`classicMoranLaw n hr α`. -/
theorem ae_classicMoranAbsorptionTime_lt_top (n : ℕ) {r : ℝ} (hr : 0 < r)
    (α : Measure (Fin (n + 1))) :
    ∀ᵐ ω ∂classicMoranLaw n hr α, classicMoranAbsorptionTime n ω < ⊤ := by
  let κ := classicMoranKernel n hr
  have hreach_last : ∀ k : ℕ, ∀ i : Fin (n + 1), n - i.val = k → 0 < i.val →
      κ.Reaches i (Fin.last n) := by
    intro k
    induction k with
    | zero =>
      intro i hik _
      have hi_lt := i.isLt
      have hi_eq : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hi_eq]
      exact Kernel.Reaches.refl _
    | succ k ih =>
      intro i hik hi0
      have hin : i.val < n := by omega
      let iUp : Fin (n + 1) := ⟨i.val + 1, by omega⟩
      have hne : iUp ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [iUp] at this; omega
      have hmat : classicMoranMatrix n r i iUp = classicMoranUp n r i.val := by
        simp [classicMoranMatrix_apply, iUp, hne]
      have hup_pos : 0 < classicMoranMatrix n r i iUp :=
        hmat ▸ classicMoranUp_pos hi0 hin hr
      have hκ_pos : 0 < κ i {iUp} := by
        have hreal : (κ i).real {iUp} = classicMoranMatrix n r i iUp :=
          classicMoranKernel_real_singleton n hr i iUp
        by_contra h0
        have h0' : κ i {iUp} = 0 := le_antisymm (le_of_not_gt h0) zero_le
        rw [Measure.real_def, h0', ENNReal.toReal_zero] at hreal
        linarith
      exact (Kernel.reaches_of_pos hκ_pos).trans (ih iUp (by dsimp [iUp]; omega)
        (by dsimp [iUp]; omega))
  have hreach_abs : ∀ i : Fin (n + 1), ∃ m : ℕ, 0 < (κ ^ m) i {0, Fin.last n} := by
    intro i
    rcases Nat.eq_zero_or_pos i.val with hi0 | hi_pos
    · refine ⟨0, ?_⟩
      have hi_zero : i = 0 := Fin.ext hi0
      rw [hi_zero, pow_zero, Kernel.one_def, Kernel.id_apply]
      simp
    · obtain ⟨m, hm⟩ :=
        (Kernel.reaches_def i (Fin.last n)).mp (hreach_last (n - i.val) i rfl hi_pos)
      exact ⟨m, hm.trans_le (measure_mono (by simp))⟩
  rw [classicMoranLaw_def, classicMoranAbsorptionTime_def]
  filter_upwards [κ.ae_hittingAfter_ne_top_of_finite MeasurableSet.of_discrete hreach_abs α]
    with ω hω
  exact lt_top_iff_ne_top.mpr hω

private lemma isClosedSet_classicMoran_zero (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (classicMoranKernel n hr).IsClosedSet {0} := by
  rw [Kernel.isClosedSet_def]
  rintro x rfl
  refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun y hy ↦ ?_
  have hy_ne : y ≠ 0 := by simpa using hy
  have hreal : (classicMoranKernel n hr 0).real {y} = 0 := by
    rw [classicMoranKernel_real_singleton, classicMoranMatrix_zero_row,
      ite_eq_right_iff.mpr fun h ↦ absurd h hy_ne]
  exact (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hreal

/-- For population size $0 < n$, positive fitness $0 < r$, and initial mutant count
$i \in \mathrm{Fin}\,(n + 1)$, the classic Moran fixation probability equals
`moranFixationProb n r i.val`. -/
theorem classicMoranFixationProb_eq_moranFixationProb {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (i : Fin (n + 1)) :
    classicMoranFixationProb n hr i = moranFixationProb n r i.val := by
  have hab : (0 : Fin (n + 1)) ≠ Fin.last n := fun h ↦ hn.ne (congrArg Fin.val h)
  have hclosed := isClosedSet_classicMoran_zero n hr
  have hfin : ∀ᵐ ω ∂markovChainLaw (Measure.dirac i) (classicMoranKernel n hr),
      hittingAfter (fun k w ↦ w k) {0, Fin.last n} 0 ω < ⊤ := by
    simpa only [classicMoranLaw_def, classicMoranAbsorptionTime_def] using
      ae_classicMoranAbsorptionTime_lt_top n hr (Measure.dirac i)
  rw [classicMoranFixationProb_def, classicMoranLaw_def, classicMoranFixationTime_def]
  by_cases hr1 : r = 1
  · subst hr1
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hres := real_hittingAfter_eq_div_of_harmonic (classicMoranKernel n zero_lt_one)
      (Measure.dirac i) hab (isClosedSet_classicMoran_zero n zero_lt_one) hfin
      (fun j : Fin (n + 1) ↦ (j.val : ℝ)) (integral_classicMoranKernel_val n)
      (by simp [hnR]) (c₀ := (i.val : ℝ)) (by simp)
    rw [hres, moranFixationProb_one]; simp
  · have hrn_ne_one : r ^ n ≠ 1 := by
      rcases lt_or_gt_of_ne hr1 with hlt | hgt
      · exact (pow_lt_one₀ hr.le hlt hn.ne').ne
      · exact (one_lt_pow₀ hgt hn.ne').ne'
    have hba : (1 / r) ^ (Fin.last n).val ≠ (1 / r) ^ (0 : Fin (n + 1)).val := by
      simp only [Fin.val_last, Fin.val_zero, pow_zero, one_div_pow, Ne]
      intro h
      exact hrn_ne_one ((div_eq_one_iff_eq (pow_ne_zero n hr.ne')).mp h).symm
    have hres := real_hittingAfter_eq_div_of_harmonic (classicMoranKernel n hr)
      (Measure.dirac i) hab hclosed hfin (fun j : Fin (n + 1) ↦ (1 / r) ^ j.val)
      (integral_classicMoranKernel_pow n hr) hba (c₀ := (1 / r) ^ i.val) (by simp)
    rw [hres, moranFixationProb_of_ne_one n hr1 i.val]
    simp only [Fin.val_last, Fin.val_zero, pow_zero, one_div_pow] at hba ⊢
    have hsub_ne : 1 - 1 / r ^ n ≠ 0 := sub_ne_zero.mpr hba.symm
    field_simp [hsub_ne]; ring

end ClassicMoranMartingale

/-! ### Part 3: Stationary Selection Theorem & Isothermal Theorem (Sections 2.3 & 3) -/

section StationarySelection

/-- Real-valued one-step mutant-count increment $\Delta_k(\omega) = M_{k+1}(\omega) - M_k(\omega)$.
-/
def macSMPStep {V Ω : Type*} [Fintype V] (X : ℕ → Ω → (V → Bool)) (k : ℕ) (ω : Ω) : ℝ :=
  macSMPReal X (k + 1) ω - macSMPReal X k ω

lemma macSMPStep_def {V Ω : Type*} [Fintype V] (X : ℕ → Ω → (V → Bool)) :
    macSMPStep X = fun k ω ↦ macSMPReal X (k + 1) ω - macSMPReal X k ω := rfl

@[simp, grind =] lemma macSMPStep_apply {V Ω : Type*} [Fintype V] (X : ℕ → Ω → (V → Bool))
    (k : ℕ) (ω : Ω) :
    macSMPStep X k ω = macSMPReal X (k + 1) ω - macSMPReal X k ω := rfl

/-- Exponential mutant-count process $N_k(\omega) = (1 / r)^{M_k(\omega)}$. -/
noncomputable def expMutantProcess {V Ω : Type*} [Fintype V] (r : ℝ)
    (X : ℕ → Ω → (V → Bool)) (k : ℕ) (ω : Ω) : ℝ :=
  (1 / r) ^ macSMP X k ω

lemma expMutantProcess_def {V Ω : Type*} [Fintype V] (r : ℝ) (X : ℕ → Ω → (V → Bool)) :
    expMutantProcess r X = fun k ω ↦ (1 / r) ^ macSMP X k ω := rfl

@[simp, grind =] lemma expMutantProcess_apply {V Ω : Type*} [Fintype V] (r : ℝ)
    (X : ℕ → Ω → (V → Bool)) (k : ℕ) (ω : Ω) :
    expMutantProcess r X k ω = (1 / r) ^ macSMP X k ω := rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Conditional one-step drift $\mathbb{E}[\Delta_k \mid \mathcal{F}_k] = p^+(X_k) - p^-(X_k)$ of
the macroscopic mutant count under `micSMPLaw`. -/
theorem condExp_macSMPStep {W : Matrix V V ℝ} (hW_stoch : W ∈ Matrix.rowStochastic ℝ V)
    {μ : V → ℝ} (hμ : IsProbDist μ) {r : ℝ} (hr : 0 < r) (α : Measure (V → Bool))
    [IsFiniteMeasure α] (k : ℕ) :
    (micSMPLaw hW_stoch hμ hr α)[macSMPStep (fun j ω ↦ ω j) k | Filtration.piLE k]
      =ᵐ[micSMPLaw hW_stoch hμ hr α]
        fun ω ↦ probIncrease W μ r (ω k) - probDecrease W μ r (ω k) := by
  let P := micSMPLaw hW_stoch hμ hr α
  have hadp : ∀ m, StronglyMeasurable[Filtration.piLE m]
      (macSMPReal (fun j (ω : ℕ → V → Bool) ↦ ω j) m) := fun m ↦
    (Measurable.of_discrete (f := fun x : V → Bool ↦ (mutantCount x : ℝ))).stronglyMeasurable
      |>.comp_measurable (Filtration.adapted_piLE m)
  have hint : ∀ m, Integrable (macSMPReal (fun j (ω : ℕ → V → Bool) ↦ ω j) m) P := fun m ↦
    ⟨(hadp m).mono (Filtration.piLE.le m) |>.aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ by
        rw [macSMPReal_apply, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (mutantCount_le_card (ω m)))⟩
  have hsub : macSMPStep (fun j (ω : ℕ → V → Bool) ↦ ω j) k =
      macSMPReal (fun j ω ↦ ω j) (k + 1) - macSMPReal (fun j ω ↦ ω j) k := rfl
  have hcur : P[macSMPReal (fun j ω ↦ ω j) k | Filtration.piLE k] =
      macSMPReal (fun j ω ↦ ω j) k :=
    condExp_of_stronglyMeasurable (Filtration.piLE.le k) (hadp k) (hint k)
  rw [hsub]
  filter_upwards [condExp_sub (hint (k + 1)) (hint k) (Filtration.piLE k),
    condExp_macSMPReal_succ hW_stoch hμ hr α k] with ω hω_sub hω_succ
  change P[macSMPReal (fun j ω ↦ ω j) (k + 1) -
      macSMPReal (fun j ω ↦ ω j) k | Filtration.piLE k] ω = _
  rw [hω_sub, Pi.sub_apply, hω_succ, hcur, integral_micSMPKernel,
    sum_micSMPMatrix_mul_mutantCount hW_stoch hμ hr (ω k), macSMPReal_apply]
  ring

/-- Matrix bilinear-form expression for the conditional one-step drift
$\mathbb{E}[\Delta_k \mid \mathcal{F}_k]$ under stationary selection $\mu W = \mu$. -/
theorem condExp_macSMPStep_of_stationary {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) {μ : V → ℝ} (hμ : IsProbDist μ)
    (hstat : μ ᵥ* W = μ) {r : ℝ} (hr : 0 < r) (α : Measure (V → Bool))
    [IsFiniteMeasure α] (k : ℕ) :
    (micSMPLaw hW_stoch hμ hr α)[macSMPStep (fun j ω ↦ ω j) k | Filtration.piLE k]
      =ᵐ[micSMPLaw hW_stoch hμ hr α] fun ω ↦
        ((r - 1) / (1 + (r - 1) * mutantMass μ (ω k))) *
          (mutantMass μ (ω k) -
            configVec (ω k) ⬝ᵥ (weightedMatrix W μ *ᵥ configVec (ω k))) := by
  filter_upwards [condExp_macSMPStep hW_stoch hμ hr α k] with ω hω
  rw [hω, probIncrease_eq_mutantMass_sub hW_stoch,
    probDecrease_eq_mutantMass_sub_of_stationary hstat]
  ring

/-- Under neutral fitness ($r = 1$) and stationary selection $\mu W = \mu$, the macroscopic
mutant-count process `macSMPReal` is a `Filtration.piLE`-martingale under `micSMPLaw`. -/
theorem martingale_macSMPReal_one {W : Matrix V V ℝ} (hW_stoch : W ∈ Matrix.rowStochastic ℝ V)
    {μ : V → ℝ} (hμ : IsProbDist μ) (hstat : μ ᵥ* W = μ)
    (α : Measure (V → Bool)) [IsFiniteMeasure α] :
    Martingale (macSMPReal (fun k ω ↦ ω k)) Filtration.piLE
      (micSMPLaw hW_stoch hμ zero_lt_one α) := by
  let P := micSMPLaw hW_stoch hμ zero_lt_one α
  have hadp : StronglyAdapted Filtration.piLE (macSMPReal (fun k (ω : ℕ → V → Bool) ↦ ω k)) :=
    fun k ↦ (Measurable.of_discrete
      (f := fun x : V → Bool ↦ (mutantCount x : ℝ))).stronglyMeasurable.comp_measurable
      (Filtration.adapted_piLE k)
  have hint : ∀ k, Integrable (macSMPReal (fun j (ω : ℕ → V → Bool) ↦ ω j) k) P := fun k ↦
    ⟨(hadp k).mono (Filtration.piLE.le k) |>.aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ by
        rw [macSMPReal_apply, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (mutantCount_le_card (ω k)))⟩
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
  have hstep : macSMPStep (fun j (ω : ℕ → V → Bool) ↦ ω j) k =
      macSMPReal (fun j ω ↦ ω j) (k + 1) - macSMPReal (fun j ω ↦ ω j) k := rfl
  rw [← hstep]
  filter_upwards [condExp_macSMPStep_of_stationary hW_stoch hμ hstat zero_lt_one α k] with ω hω
  rw [hω, Pi.zero_apply]
  ring

private lemma sum_micSMPMatrix_mul_comp_mutantCount {W : Matrix V V ℝ} {μ : V → ℝ} {r : ℝ}
    (x : V → Bool) (φ : ℕ → ℝ) :
    ∑ y : V → Bool, micSMPMatrix W μ r x y * φ (mutantCount y) =
      φ (mutantCount x + 1) * probIncrease W μ r x +
        φ (mutantCount x - 1) * probDecrease W μ r x +
        φ (mutantCount x) * probHold W μ r x := by
  rw [probIncrease_def, probDecrease_def, probHold_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcases : micSMPMatrix W μ r x y = 0 ∨ mutantCount y = mutantCount x + 1 ∨
      mutantCount y + 1 = mutantCount x ∨ mutantCount y = mutantCount x := by
    by_cases h0 : micSMPMatrix W μ r x y = 0
    · exact Or.inl h0
    · have habs := abs_mutantCount_sub_le_one_of_micSMPMatrix_ne_zero h0
      rw [abs_le] at habs
      right; omega
  set m := micSMPMatrix W μ r x y
  rcases hcases with h0 | hinc | hdec | hhold
  · simp only [h0, ite_self, zero_mul, mul_zero, add_zero]
  · simp only [hinc, ↓reduceIte, show ¬ (mutantCount x + 1 + 1 = mutantCount x) by omega,
      show ¬ (mutantCount x + 1 = mutantCount x) by omega, mul_zero, add_zero]
    ring
  · have hsub1 : mutantCount y + 1 - 1 = mutantCount y := Nat.add_sub_cancel _ _
    simp only [← hdec, ↓reduceIte, show ¬ (mutantCount y = mutantCount y + 1 + 1) by omega,
      show ¬ (mutantCount y = mutantCount y + 1) by omega, mul_zero, zero_add, add_zero, hsub1]
    ring
  · simp only [hhold, ↓reduceIte, show ¬ (mutantCount x = mutantCount x + 1) by omega,
      show ¬ (mutantCount x + 1 = mutantCount x) by omega, mul_zero, zero_add]
    ring

private lemma integral_micSMPKernel_pow_mutantCount {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) {μ : V → ℝ} (hμ : IsProbDist μ)
    (hstat : μ ᵥ* W = μ) {r : ℝ} (hr : 0 < r) (x : V → Bool) :
    ∫ y, (1 / r) ^ mutantCount y ∂(micSMPKernel hW_stoch hμ hr x) =
      (1 / r) ^ mutantCount x := by
  rw [integral_micSMPKernel]
  rcases Nat.eq_zero_or_pos (mutantCount x) with hx0 | hx_pos
  · rw [mutantCount_eq_zero_iff.mp hx0, Fintype.sum_eq_single (allWildtype V)]
    · rw [micSMPMatrix_allWildtype hW_stoch hμ r]
      simp
    · intro y hy
      rw [micSMPMatrix_allWildtype hW_stoch hμ r]
      simp [hy]
  · rw [sum_micSMPMatrix_mul_comp_mutantCount x (fun j ↦ (1 / r) ^ j)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hx_pos.ne'
    have hm_sub : mutantCount x - 1 = m := by omega
    have h1 := probIncrease_add_probDecrease_add_probHold_eq_one hW_stoch hμ hr x
    have hhold : probHold W μ r x = 1 - probIncrease W μ r x - probDecrease W μ r x := by linarith
    rw [hhold, probIncrease_eq_mul_probDecrease_of_stationary hW_stoch hstat r x, hm_sub, hm,
      pow_succ, pow_succ]
    field_simp [hr.ne']
    ring

/-- Under stationary selection $\mu W = \mu$ and positive fitness $0 < r$, the exponential process
`expMutantProcess r (fun k ω ↦ ω k)` is a `Filtration.piLE`-martingale under `micSMPLaw`. -/
theorem martingale_expMutantProcess {W : Matrix V V ℝ} (hW_stoch : W ∈ Matrix.rowStochastic ℝ V)
    {μ : V → ℝ} (hμ : IsProbDist μ) (hstat : μ ᵥ* W = μ) {r : ℝ} (hr : 0 < r)
    (α : Measure (V → Bool)) [IsFiniteMeasure α] :
    Martingale (expMutantProcess r (fun k ω ↦ ω k)) Filtration.piLE
      (micSMPLaw hW_stoch hμ hr α) := by
  rw [micSMPLaw_def, expMutantProcess_def, macSMP_def]
  exact martingale_comp_markovChainLaw (micSMPKernel hW_stoch hμ hr) α
    (fun x : V → Bool ↦ (1 / r) ^ mutantCount x)
    (integral_micSMPKernel_pow_mutantCount hW_stoch hμ hstat hr)

/-- Under `stationaryPolicy hW_stoch hW_irr` and $0 < r$, the ratio `probDecrease / probIncrease`
equals $1 / r$ on every transient configuration $0 < \mathrm{mutantCount}(x) < |V|$. -/
theorem probDecrease_div_probIncrease_stationaryPolicy [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) {r : ℝ} (hr : 0 < r)
    {x : V → Bool} (hx0 : 0 < mutantCount x) (hxn : mutantCount x < Fintype.card V) :
    probDecrease W (stationaryPolicy hW_stoch hW_irr) r x /
      probIncrease W (stationaryPolicy hW_stoch hW_irr) r x = 1 / r := by
  have hdec := probDecrease_pos_of_transient hW_irr (isProbDist_stationaryPolicy hW_stoch hW_irr)
    (stationaryPolicy_pos hW_stoch hW_irr) hr hx0 hxn
  rw [probIncrease_eq_mul_probDecrease_of_stationary hW_stoch
    (stationaryPolicy_vecMul hW_stoch hW_irr)]
  field_simp [hdec.ne', hr.ne']

/-- **Stationary Selection Theorem**: on any nonempty finite vertex set $V$ with irreducible
row-stochastic weight matrix $W$, fitness $0 < r$, and initial probability distribution $\alpha$
concentrated on `configSlice V i`, the fixation probability under
`stationaryPolicy hW_stoch hW_irr` equals `moranFixationProb (Fintype.card V) r i`. -/
theorem fixationProb_stationaryPolicy [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) {r : ℝ} (hr : 0 < r)
    (α : Measure (V → Bool)) [IsProbabilityMeasure α] (i : ℕ)
    (hα : α (configSlice V i)ᶜ = 0) :
    fixationProb hW_stoch (isProbDist_stationaryPolicy hW_stoch hW_irr) hr α =
      moranFixationProb (Fintype.card V) r i := by
  let π := stationaryPolicy hW_stoch hW_irr
  have hπ : IsProbDist π := isProbDist_stationaryPolicy hW_stoch hW_irr
  have hπ_pos : ∀ v, 0 < π v := stationaryPolicy_pos hW_stoch hW_irr
  have hstat : π ᵥ* W = π := stationaryPolicy_vecMul hW_stoch hW_irr
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hab : allWildtype V ≠ allMutant V := fun h ↦ by
    have hv := congrFun h (Classical.arbitrary V)
    simp [allWildtype_apply, allMutant_apply] at hv
  have hclosed := isClosedSet_allWildtype hW_stoch hπ hr
  have hfin : ∀ᵐ ω ∂markovChainLaw α (micSMPKernel hW_stoch hπ hr),
      hittingAfter (fun k w ↦ w k) {allWildtype V, allMutant V} 0 ω < ⊤ := by
    simpa only [micSMPLaw_def, absorptionTime_def] using
      ae_absorptionTime_lt_top hW_stoch hW_irr hπ hπ_pos hr α
  have hae_slice : ∀ᵐ x ∂α, mutantCount x = i := by
    rw [ae_iff]
    simpa only [configSlice_def, Set.compl_def, Set.mem_ofPred_eq] using hα
  rw [fixationProb_def, micSMPLaw_def, fixationTime_def]
  by_cases hr1 : r = 1
  · subst hr1
    have hharm : ∀ x : V → Bool,
        ∫ y, (mutantCount y : ℝ) ∂(micSMPKernel hW_stoch hπ zero_lt_one x) =
          (mutantCount x : ℝ) := by
      intro x
      rw [integral_micSMPKernel, sum_micSMPMatrix_mul_mutantCount hW_stoch hπ zero_lt_one x,
        probIncrease_eq_mutantMass_sub hW_stoch,
        probDecrease_eq_mutantMass_sub_of_stationary hstat]
      ring
    have hnR : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hres := real_hittingAfter_eq_div_of_harmonic (micSMPKernel hW_stoch hπ zero_lt_one) α
      hab (isClosedSet_allWildtype hW_stoch hπ zero_lt_one) hfin
      (fun x : V → Bool ↦ (mutantCount x : ℝ)) hharm
      (by simp [mutantCount_allMutant, mutantCount_allWildtype, hnR])
      (c₀ := (i : ℝ)) (hae_slice.mono fun x hx ↦ by rw [hx])
    rw [hres, moranFixationProb_one]
    simp [mutantCount_allMutant, mutantCount_allWildtype]
  · have hharm := integral_micSMPKernel_pow_mutantCount hW_stoch hπ hstat hr
    have hrn_ne_one : r ^ Fintype.card V ≠ 1 := by
      rcases lt_or_gt_of_ne hr1 with hlt | hgt
      · exact (pow_lt_one₀ hr.le hlt hn.ne').ne
      · exact (one_lt_pow₀ hgt hn.ne').ne'
    have hba : (1 / r) ^ mutantCount (allMutant V) ≠ (1 / r) ^ mutantCount (allWildtype V) := by
      simp only [mutantCount_allMutant, mutantCount_allWildtype, pow_zero, one_div_pow, Ne]
      intro h
      exact hrn_ne_one ((div_eq_one_iff_eq (pow_ne_zero _ hr.ne')).mp h).symm
    have hres := real_hittingAfter_eq_div_of_harmonic (micSMPKernel hW_stoch hπ hr) α
      hab hclosed hfin (fun x : V → Bool ↦ (1 / r) ^ mutantCount x) hharm hba
      (c₀ := (1 / r) ^ i) (hae_slice.mono fun x hx ↦ by rw [hx])
    rw [hres, moranFixationProb_of_ne_one (Fintype.card V) hr1 i]
    simp only [mutantCount_allMutant, mutantCount_allWildtype, pow_zero, one_div_pow] at hba ⊢
    have hsub_ne : 1 - 1 / r ^ Fintype.card V ≠ 0 := sub_ne_zero.mpr hba.symm
    field_simp [hsub_ne]; ring

/-- Point-initial specialization of `fixationProb_stationaryPolicy`: started from any configuration
$x : V \to \mathrm{Bool}$, the fixation probability under `stationaryPolicy hW_stoch hW_irr` equals
`moranFixationProb (Fintype.card V) r (mutantCount x)`. -/
theorem fixationProbFrom_stationaryPolicy [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) {r : ℝ} (hr : 0 < r)
    (x : V → Bool) :
    fixationProbFrom hW_stoch (isProbDist_stationaryPolicy hW_stoch hW_irr) hr x =
      moranFixationProb (Fintype.card V) r (mutantCount x) := by
  rw [fixationProbFrom_def]
  exact fixationProb_stationaryPolicy hW_stoch hW_irr hr (Measure.dirac x) (mutantCount x)
    (by simp [mem_configSlice_iff])

/-- On any nonempty finite graph with irreducible row-stochastic weight matrix $W$ and initial
probability measure $\alpha$ concentrated on `configSlice V i.val`, the spatial Moran process under
stationary selection has the same fixation probability as the classic Moran process of size $|V|$.
-/
theorem fixationProb_stationaryPolicy_eq_classicMoranFixationProb [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) {r : ℝ} (hr : 0 < r)
    (α : Measure (V → Bool)) [IsProbabilityMeasure α] (i : Fin (Fintype.card V + 1))
    (hα : α (configSlice V i.val)ᶜ = 0) :
    fixationProb hW_stoch (isProbDist_stationaryPolicy hW_stoch hW_irr) hr α =
      classicMoranFixationProb (Fintype.card V) hr i := by
  rw [fixationProb_stationaryPolicy hW_stoch hW_irr hr α i.val hα,
    classicMoranFixationProb_eq_moranFixationProb Fintype.card_pos hr i]

private lemma fixationProb_congr_policy {W : Matrix V V ℝ} (hW_stoch : W ∈ Matrix.rowStochastic ℝ V)
    {μ₁ μ₂ : V → ℝ} (hμ : μ₁ = μ₂) (h₁ : IsProbDist μ₁) (h₂ : IsProbDist μ₂)
    {r : ℝ} (hr : 0 < r) (α : Measure (V → Bool)) :
    fixationProb hW_stoch h₁ hr α = fixationProb hW_stoch h₂ hr α := by
  subst hμ; rfl

/-- **Isothermal Theorem** (isothermal form): for an isothermal irreducible row-stochastic weight
matrix $W$, uniform selection policy `uniformPolicy V`, fitness $0 < r$, and initial probability
distribution $\alpha$ concentrated on `configSlice V i`, the fixation probability equals
`moranFixationProb (Fintype.card V) r i`. -/
theorem fixationProb_uniformPolicy_of_isIsothermal [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) (hiso : IsIsothermal W)
    {r : ℝ} (hr : 0 < r) (α : Measure (V → Bool)) [IsProbabilityMeasure α] (i : ℕ)
    (hα : α (configSlice V i)ᶜ = 0) :
    fixationProb hW_stoch (isProbDist_uniformPolicy V) hr α =
      moranFixationProb (Fintype.card V) r i := by
  rw [← fixationProb_congr_policy hW_stoch
    (stationaryPolicy_eq_uniformPolicy_of_isIsothermal hW_stoch hW_irr hiso)
    (isProbDist_stationaryPolicy hW_stoch hW_irr) (isProbDist_uniformPolicy V) hr α]
  exact fixationProb_stationaryPolicy hW_stoch hW_irr hr α i hα

/-- **Isothermal Theorem** (doubly stochastic form): for a doubly stochastic irreducible weight
matrix $W$, uniform selection policy `uniformPolicy V`, fitness $0 < r$, and initial probability
distribution $\alpha$ concentrated on `configSlice V i`, the fixation probability equals
`moranFixationProb (Fintype.card V) r i`. -/
theorem fixationProb_uniformPolicy_of_mem_doublyStochastic [Nonempty V] {W : Matrix V V ℝ}
    (hW_doub : W ∈ doublyStochastic ℝ V) (hW_irr : W.IsIrreducible) {r : ℝ} (hr : 0 < r)
    (α : Measure (V → Bool)) [IsProbabilityMeasure α] (i : ℕ)
    (hα : α (configSlice V i)ᶜ = 0) :
    fixationProb
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hW_doub).1
      (isProbDist_uniformPolicy V) hr α = moranFixationProb (Fintype.card V) r i :=
  fixationProb_uniformPolicy_of_isIsothermal
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hW_doub).1 hW_irr
    (isIsothermal_of_mem_doublyStochastic hW_doub) hr α i hα

/-- On $V = \mathrm{Fin}\,2$ with doubly stochastic irreducible weight matrix
`completeWeightMatrix (Fin 2)`, uniform selection, fitness $r = 2 \neq 1$, and initial Dirac measure
concentrated on a configuration with $i = 1$ mutant, the fixation probability equals $2 / 3$,
whereas $(1 - 1 / 2^1) / (1 - 1 / 2)$ (without the population-size exponent $n = 2$ in the
denominator) evaluates to $1$. -/
theorem fixationProb_completeWeightMatrix_finTwo_ne_printedIsothermal :
    let x₀ : Fin 2 → Bool := fun k ↦ k == 0
    let α : Measure (Fin 2 → Bool) := Measure.dirac x₀
    let hr : (0 : ℝ) < 2 := by norm_num
    α (configSlice (Fin 2) 1)ᶜ = 0 ∧
      fixationProb
        (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
          (completeWeightMatrix_mem_doublyStochastic (Fin 2))).1
        (isProbDist_uniformPolicy (Fin 2)) hr α = 2 / 3 ∧
      (1 - 1 / (2 : ℝ) ^ 1) / (1 - 1 / (2 : ℝ)) = 1 ∧
      fixationProb
        (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
          (completeWeightMatrix_mem_doublyStochastic (Fin 2))).1
        (isProbDist_uniformPolicy (Fin 2)) hr α ≠
        (1 - 1 / (2 : ℝ) ^ 1) / (1 - 1 / (2 : ℝ)) := by
  intro x₀ α hr
  have hx₀ : mutantCount x₀ = 1 := by rw [mutantCount_def]; decide
  have hα : α (configSlice (Fin 2) 1)ᶜ = 0 := by simp [α, mem_configSlice_iff, hx₀]
  have hfix : fixationProb
      (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
        (completeWeightMatrix_mem_doublyStochastic (Fin 2))).1
      (isProbDist_uniformPolicy (Fin 2)) hr α = 2 / 3 := by
    rw [fixationProb_uniformPolicy_of_mem_doublyStochastic
      (completeWeightMatrix_mem_doublyStochastic (Fin 2))
      (isIrreducible_completeWeightMatrix (Fin 2)) hr α 1 hα]
    change moranFixationProb 2 2 1 = 2 / 3
    rw [moranFixationProb_two_one hr]
    norm_num
  have hprint : (1 - 1 / (2 : ℝ) ^ 1) / (1 - 1 / (2 : ℝ)) = 1 := by norm_num
  exact ⟨hα, hfix, hprint, by rw [hfix, hprint]; norm_num⟩

end StationarySelection

/-! ### Part 4: Constancy of `p⁻ / p⁺` Characterizes Stationary Selection (Section 3.1) -/

section RatioConstancy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- General ratio identity expressing `probDecrease W μ r x / probIncrease W μ r x` in terms of the
row-column imbalance vector `(weightedMatrix W μ - (weightedMatrix W μ)ᵀ) *ᵥ 1`. -/
theorem probDecrease_div_probIncrease_eq (W : Matrix V V ℝ) (μ : V → ℝ) {r : ℝ} {x : V → Bool}
    (hr : r ≠ 0) (hden : 1 + (r - 1) * mutantMass μ x ≠ 0)
    (hpos : configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ (1 - configVec x)) ≠ 0) :
    probDecrease W μ r x / probIncrease W μ r x =
      (1 / r) * (1 -
        (configVec x ⬝ᵥ ((weightedMatrix W μ - (weightedMatrix W μ)ᵀ) *ᵥ 1)) /
          (configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ (1 - configVec x)))) := by
  have hexp_pos : configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ (1 - configVec x)) =
      configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ 1) -
        configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x) := by
    rw [Matrix.mulVec_sub, dotProduct_sub]
  have hexp_diff : configVec x ⬝ᵥ ((weightedMatrix W μ - (weightedMatrix W μ)ᵀ) *ᵥ 1) =
      configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ 1) -
        configVec x ⬝ᵥ ((weightedMatrix W μ)ᵀ *ᵥ 1) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [probDecrease_eq_sub_dotProduct, probIncrease_eq_dotProduct_one_sub]
  have hpos' : configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ 1) -
      configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x) ≠ 0 := hexp_pos ▸ hpos
  rw [hexp_pos, hexp_diff]
  field_simp [hr, hden, hpos']
  ring

/-- Concrete witness on $V = \mathrm{Fin}\,2$ with `completeWeightMatrix (Fin 2)`, strictly positive
non-stationary policy $\mu = (2 / 3, 1 / 3)$, fitness $r = 1$, and transient state $x = (1, 0)$,
for which `probDecrease / probIncrease = 1 / 2` while replacing the minus sign in
`probDecrease_div_probIncrease_eq` by a plus sign yields $3 / 2$. -/
theorem probDecrease_div_probIncrease_finTwo_ne_printedRatioConst :
    let W := completeWeightMatrix (Fin 2)
    let μ : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let x : Fin 2 → Bool := fun k ↦ k == 0
    IsProbDist μ ∧ (∀ v, 0 < μ v) ∧ mutantCount x = 1 ∧
      probDecrease W μ 1 x / probIncrease W μ 1 x = 1 / 2 ∧
      (1 / (1 : ℝ)) * (1 +
        (configVec x ⬝ᵥ ((weightedMatrix W μ - (weightedMatrix W μ)ᵀ) *ᵥ 1)) /
          (configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ (1 - configVec x)))) = 3 / 2 ∧
      probDecrease W μ 1 x / probIncrease W μ 1 x ≠
        (1 / (1 : ℝ)) * (1 +
          (configVec x ⬝ᵥ ((weightedMatrix W μ - (weightedMatrix W μ)ᵀ) *ᵥ 1)) /
            (configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ (1 - configVec x)))) := by
  intro W μ x
  have hμ_pos : ∀ v : Fin 2, 0 < μ v := fun v ↦ by fin_cases v <;> simp [μ]
  have hμ : IsProbDist μ := isProbDist_iff.mpr
    ⟨fun v ↦ (hμ_pos v).le, by simp [Fin.sum_univ_two, μ]; norm_num⟩
  have hx : mutantCount x = 1 := by rw [mutantCount_def]; decide
  have hA : configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ (1 - configVec x)) = 1 / 3 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, weightedMatrix_apply,
      completeWeightMatrix_apply, configVec_apply, W, μ, x]
    norm_num
  have hB : (1 - configVec x) ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x) = 1 / 6 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, weightedMatrix_apply,
      completeWeightMatrix_apply, configVec_apply, W, μ, x]
    norm_num
  have hdiff : configVec x ⬝ᵥ ((weightedMatrix W μ - (weightedMatrix W μ)ᵀ) *ᵥ 1) = 1 / 6 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, weightedMatrix_apply,
      completeWeightMatrix_apply, configVec_apply, W, μ, x]
    norm_num
  have hrat : probDecrease W μ 1 x / probIncrease W μ 1 x = 1 / 2 := by
    rw [probDecrease_eq_one_sub_dotProduct, probIncrease_eq_dotProduct_one_sub, hA, hB]
    norm_num
  have hprint : (1 / (1 : ℝ)) * (1 +
      (configVec x ⬝ᵥ ((weightedMatrix W μ - (weightedMatrix W μ)ᵀ) *ᵥ 1)) /
        (configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ (1 - configVec x)))) = 3 / 2 := by
    rw [hA, hdiff]; norm_num
  exact ⟨hμ, hμ_pos, hx, hrat, hprint, by rw [hrat, hprint]; norm_num⟩

/-- For any row-stochastic matrix $W$, the row-column imbalance vector
`(weightedMatrix W μ - (weightedMatrix W μ)ᵀ) *ᵥ 1` vanishes if and only if $\mu W = \mu$. -/
theorem sub_transpose_weightedMatrix_mulVec_one_eq_zero_iff {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (μ : V → ℝ) :
    (weightedMatrix W μ - (weightedMatrix W μ)ᵀ) *ᵥ 1 = 0 ↔ μ ᵥ* W = μ := by
  rw [Matrix.sub_mulVec, weightedMatrix_mulVec_one hW_stoch, transpose_weightedMatrix_mulVec_one,
    sub_eq_zero, eq_comm]

omit [DecidableEq V] in
private lemma mutantCount_not (x : V → Bool) :
    mutantCount (fun v ↦ !x v) = Fintype.card V - mutantCount x := by
  have hcast : ((mutantCount (fun v ↦ !x v) : ℕ) : ℝ) =
      ((Fintype.card V - mutantCount x : ℕ) : ℝ) := by
    rw [← sum_configVec, configVec_not]
    simp only [Pi.sub_apply, Pi.one_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, sum_configVec,
      Nat.cast_sub (mutantCount_le_card x)]
  exact Nat.cast_injective hcast

private lemma mutantCount_decide_eq (v : V) :
    mutantCount (fun u : V ↦ decide (u = v)) = 1 := by
  rw [mutantCount_def]
  have hfilter : (Finset.univ.filter fun u : V ↦ decide (u = v) = true) = {v} := by
    ext u; simp
  rw [hfilter, Finset.card_singleton]

/-- On a strongly connected population structure with $1 < |V|$, row-stochastic irreducible $W$,
selection distribution $\mu$, and fitness $0 < r$, the ratio `probDecrease / probIncrease` is
well-defined (`probIncrease ≠ 0`) and constant across all transient configurations
$0 < \mathrm{mutantCount}(x) < |V|$ if and only if $\mu$ is `stationaryPolicy hW_stoch hW_irr`. -/
theorem exists_const_probDecrease_div_probIncrease_iff_eq_stationaryPolicy [Nonempty V]
    (hcard : 1 < Fintype.card V) {W : Matrix V V ℝ} (hW_stoch : W ∈ Matrix.rowStochastic ℝ V)
    (hW_irr : W.IsIrreducible) {μ : V → ℝ} (hμ : IsProbDist μ) {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ, ∀ x : V → Bool, 0 < mutantCount x → mutantCount x < Fintype.card V →
      probIncrease W μ r x ≠ 0 ∧ probDecrease W μ r x / probIncrease W μ r x = c) ↔
      μ = stationaryPolicy hW_stoch hW_irr := by
  constructor
  · rintro ⟨c, hc⟩
    let A : (V → Bool) → ℝ := fun x ↦ configVec x ⬝ᵥ (weightedMatrix W μ *ᵥ (1 - configVec x))
    let B : (V → Bool) → ℝ := fun x ↦ (1 - configVec x) ⬝ᵥ (weightedMatrix W μ *ᵥ configVec x)
    have hA_nonneg : ∀ x, 0 ≤ A x := fun x ↦ by
      simp only [A, dotProduct, Matrix.mulVec, weightedMatrix_apply, Finset.mul_sum]
      exact Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun v' _ ↦
        mul_nonneg (configVec_nonneg x v)
          (mul_nonneg (mul_nonneg (hμ.nonneg v) (hW_irr.nonneg v v'))
            (sub_nonneg.mpr (configVec_le_one x v')))
    have hB_nonneg : ∀ x, 0 ≤ B x := fun x ↦ by
      simp only [B, dotProduct, Matrix.mulVec, weightedMatrix_apply, Finset.mul_sum]
      exact Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun v' _ ↦
        mul_nonneg (sub_nonneg.mpr (configVec_le_one x v))
          (mul_nonneg (mul_nonneg (hμ.nonneg v) (hW_irr.nonneg v v')) (configVec_nonneg x v'))
    have hBA : ∀ x : V → Bool, 0 < mutantCount x → mutantCount x < Fintype.card V →
        A x ≠ 0 ∧ B x = (r * c) * A x := by
      intro x hx0 hxn
      obtain ⟨hinc_ne, hdiv⟩ := hc x hx0 hxn
      have hden := one_add_sub_mul_mutantMass_pos hμ hr x
      rw [probIncrease_eq_dotProduct_one_sub] at hinc_ne hdiv
      rw [probDecrease_eq_one_sub_dotProduct] at hdiv
      change (r / (1 + (r - 1) * mutantMass μ x)) * A x ≠ 0 at hinc_ne
      change ((1 / (1 + (r - 1) * mutantMass μ x)) * B x) /
        ((r / (1 + (r - 1) * mutantMass μ x)) * A x) = c at hdiv
      have hAx : A x ≠ 0 := right_ne_zero_of_mul hinc_ne
      refine ⟨hAx, ?_⟩
      have hdiv' : B x / (r * A x) = c := by
        have hden_ne : 1 + (r - 1) * mutantMass μ x ≠ 0 := hden.ne'
        rw [← hdiv]; field_simp [hden_ne, hr.ne', hAx]
      have hrAx : r * A x ≠ 0 := mul_ne_zero hr.ne' hAx
      have hmul := (div_eq_iff hrAx).mp hdiv'
      linear_combination hmul
    have hrc_nonneg : 0 ≤ r * c := by
      let x₀ : V → Bool := fun u ↦ decide (u = Classical.arbitrary V)
      have hx₀_cnt : mutantCount x₀ = 1 := mutantCount_decide_eq _
      obtain ⟨hAx₀, hBx₀⟩ := hBA x₀ (by omega) (by omega)
      have hAx₀_pos : 0 < A x₀ := lt_of_le_of_ne (hA_nonneg x₀) hAx₀.symm
      exact nonneg_of_mul_nonneg_left (hBx₀ ▸ hB_nonneg x₀) hAx₀_pos
    have hrc_eq_one : r * c = 1 := by
      let x₀ : V → Bool := fun u ↦ decide (u = Classical.arbitrary V)
      let x₀' : V → Bool := fun u ↦ !x₀ u
      have hx₀_cnt : mutantCount x₀ = 1 := mutantCount_decide_eq _
      have hx₀'_cnt : mutantCount x₀' = Fintype.card V - 1 := by
        simp [x₀', mutantCount_not, hx₀_cnt]
      obtain ⟨hAx₀, hBx₀⟩ := hBA x₀ (by omega) (by omega)
      obtain ⟨_, hBx₀'⟩ := hBA x₀' (by omega) (by omega)
      have hA_not : A x₀' = B x₀ := by
        simp only [A, B, x₀', configVec_not, sub_sub_cancel]
      have hB_not : B x₀' = A x₀ := by
        simp only [A, B, x₀', configVec_not, sub_sub_cancel]
      rw [hA_not, hB_not] at hBx₀'
      have hsq : (r * c) ^ 2 * A x₀ = 1 * A x₀ := by linear_combination -hBx₀' - (r * c) * hBx₀
      have hsq1 : (r * c) ^ 2 = 1 := mul_right_cancel₀ hAx₀ hsq
      nlinarith
    have hvec : μ ᵥ* W = μ := by
      ext v
      let ev : V → Bool := fun u ↦ decide (u = v)
      have hev_cnt : mutantCount ev = 1 := mutantCount_decide_eq v
      obtain ⟨_, hBev⟩ := hBA ev (by omega) (by omega)
      rw [hrc_eq_one, one_mul] at hBev
      have hA_eq : A ev = configVec ev ⬝ᵥ μ -
          configVec ev ⬝ᵥ (weightedMatrix W μ *ᵥ configVec ev) := by
        dsimp only [A]
        rw [Matrix.mulVec_sub, dotProduct_sub, weightedMatrix_mulVec_one hW_stoch]
      have hB_eq : B ev = configVec ev ⬝ᵥ (μ ᵥ* W) -
          configVec ev ⬝ᵥ (weightedMatrix W μ *ᵥ configVec ev) := by
        dsimp only [B]
        rw [sub_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          dotProduct_comm ((weightedMatrix W μ)ᵀ *ᵥ 1), transpose_weightedMatrix_mulVec_one]
      have hdot_eq : configVec ev ⬝ᵥ (μ ᵥ* W) = configVec ev ⬝ᵥ μ := by linarith
      have hdot_apply : ∀ w : V → ℝ, configVec ev ⬝ᵥ w = w v := fun w ↦ by
        rw [dotProduct, Fintype.sum_eq_single v]
        · simp [ev, configVec_apply]
        · intro u huv; simp [ev, configVec_apply, huv]
      rwa [hdot_apply, hdot_apply] at hdot_eq
    exact eq_stationaryPolicy_of_vecMul hW_stoch hW_irr hvec
      (by simpa [dotProduct] using hμ.sum_eq_one)
  · rintro rfl
    refine ⟨1 / r, fun x hx0 hxn ↦ ⟨?_, ?_⟩⟩
    · exact (probIncrease_pos_of_transient hW_irr (isProbDist_stationaryPolicy hW_stoch hW_irr)
        (stationaryPolicy_pos hW_stoch hW_irr) hr hx0 hxn).ne'
    · exact probDecrease_div_probIncrease_stationaryPolicy hW_stoch hW_irr hr hx0 hxn

/-- For a strictly positive selection distribution $\mu$ ($0 < \mu(v)$ for all $v \in V$) on an
irreducible row-stochastic graph with $1 < |V|$ and $0 < r$, `probDecrease / probIncrease` is
constant across all transient configurations if and only if $\mu$ is
`stationaryPolicy hW_stoch hW_irr`. -/
theorem exists_const_probDecrease_div_probIncrease_iff_of_pos [Nonempty V]
    (hcard : 1 < Fintype.card V) {W : Matrix V V ℝ} (hW_stoch : W ∈ Matrix.rowStochastic ℝ V)
    (hW_irr : W.IsIrreducible) {μ : V → ℝ} (hμ : IsProbDist μ) (hμ_pos : ∀ v, 0 < μ v)
    {r : ℝ} (hr : 0 < r) :
    (∃ c : ℝ, ∀ x : V → Bool, 0 < mutantCount x → mutantCount x < Fintype.card V →
      probDecrease W μ r x / probIncrease W μ r x = c) ↔
      μ = stationaryPolicy hW_stoch hW_irr := by
  rw [← exists_const_probDecrease_div_probIncrease_iff_eq_stationaryPolicy hcard hW_stoch hW_irr hμ
    hr]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x hx0 hxn ↦
    ⟨(probIncrease_pos_of_transient hW_irr hμ hμ_pos hr hx0 hxn).ne', hc x hx0 hxn⟩⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, fun x hx0 hxn ↦ (hc x hx0 hxn).2⟩⟩

end RatioConstancy

/-! ### Part 5: Conditional Non-Idle Step Probabilities & Non-Isothermal Witness (Section 5) -/

section ConditionalNonIdleAndWitness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Under stationary selection and fitness $0 < r$, on every transient configuration
$0 < \mathrm{mutantCount}(x) < |V|$ the conditional probability of increasing the mutant count
given a non-idle update equals $r / (r + 1)$. -/
theorem probIncrease_div_add_stationaryPolicy [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) {r : ℝ} (hr : 0 < r)
    {x : V → Bool} (hx0 : 0 < mutantCount x) (hxn : mutantCount x < Fintype.card V) :
    probIncrease W (stationaryPolicy hW_stoch hW_irr) r x /
      (probIncrease W (stationaryPolicy hW_stoch hW_irr) r x +
        probDecrease W (stationaryPolicy hW_stoch hW_irr) r x) = r / (r + 1) := by
  have hdec := probDecrease_pos_of_transient hW_irr (isProbDist_stationaryPolicy hW_stoch hW_irr)
    (stationaryPolicy_pos hW_stoch hW_irr) hr hx0 hxn
  have hr1 : r + 1 ≠ 0 := by linarith
  rw [probIncrease_eq_mul_probDecrease_of_stationary hW_stoch
    (stationaryPolicy_vecMul hW_stoch hW_irr)]
  field_simp [hdec.ne', hr1]

/-- Under stationary selection and fitness $0 < r$, on every transient configuration
$0 < \mathrm{mutantCount}(x) < |V|$ the conditional probability of decreasing the mutant count
given a non-idle update equals $1 / (r + 1)$. -/
theorem probDecrease_div_add_stationaryPolicy [Nonempty V] {W : Matrix V V ℝ}
    (hW_stoch : W ∈ Matrix.rowStochastic ℝ V) (hW_irr : W.IsIrreducible) {r : ℝ} (hr : 0 < r)
    {x : V → Bool} (hx0 : 0 < mutantCount x) (hxn : mutantCount x < Fintype.card V) :
    probDecrease W (stationaryPolicy hW_stoch hW_irr) r x /
      (probIncrease W (stationaryPolicy hW_stoch hW_irr) r x +
        probDecrease W (stationaryPolicy hW_stoch hW_irr) r x) = 1 / (r + 1) := by
  have hdec := probDecrease_pos_of_transient hW_irr (isProbDist_stationaryPolicy hW_stoch hW_irr)
    (stationaryPolicy_pos hW_stoch hW_irr) hr hx0 hxn
  have hr1 : r + 1 ≠ 0 := by linarith
  rw [probIncrease_eq_mul_probDecrease_of_stationary hW_stoch
    (stationaryPolicy_vecMul hW_stoch hW_irr)]
  field_simp [hdec.ne', hr1]

private noncomputable def nonIsothermalThreeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1 / 2, 1 / 2], ![1 / 3, 0, 2 / 3], ![1, 0, 0]]

private lemma nonIsothermalThreeMatrix_mem_rowStochastic :
    nonIsothermalThreeMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [nonIsothermalThreeMatrix]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, nonIsothermalThreeMatrix]

private lemma isIrreducible_nonIsothermalThreeMatrix :
    nonIsothermalThreeMatrix.IsIrreducible := by
  refine ⟨fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic nonIsothermalThreeMatrix_mem_rowStochastic,
    fun i j ↦ ?_⟩
  let : Quiver (Fin 3) := nonIsothermalThreeMatrix.toQuiver
  have e01 : ((0 : Fin 3) ⟶ 1) := PLift.up (by simp [nonIsothermalThreeMatrix])
  have e12 : ((1 : Fin 3) ⟶ 2) := PLift.up (by simp [nonIsothermalThreeMatrix])
  have e20 : ((2 : Fin 3) ⟶ 0) := PLift.up (by simp [nonIsothermalThreeMatrix])
  fin_cases i <;> fin_cases j
  · exact ⟨((Quiver.Path.nil.cons e01).cons e12).cons e20, Nat.zero_lt_succ _⟩
  · exact ⟨Quiver.Path.nil.cons e01, Nat.zero_lt_succ _⟩
  · exact ⟨(Quiver.Path.nil.cons e01).cons e12, Nat.zero_lt_succ _⟩
  · exact ⟨(Quiver.Path.nil.cons e12).cons e20, Nat.zero_lt_succ _⟩
  · exact ⟨((Quiver.Path.nil.cons e12).cons e20).cons e01, Nat.zero_lt_succ _⟩
  · exact ⟨Quiver.Path.nil.cons e12, Nat.zero_lt_succ _⟩
  · exact ⟨Quiver.Path.nil.cons e20, Nat.zero_lt_succ _⟩
  · exact ⟨(Quiver.Path.nil.cons e20).cons e01, Nat.zero_lt_succ _⟩
  · exact ⟨((Quiver.Path.nil.cons e20).cons e01).cons e12, Nat.zero_lt_succ _⟩

private lemma not_isIsothermal_nonIsothermalThreeMatrix :
    ¬ IsIsothermal nonIsothermalThreeMatrix := by
  rw [isIsothermal_iff]
  intro h
  have h0 := h 0
  simp [Fin.sum_univ_three, nonIsothermalThreeMatrix] at h0
  norm_num at h0

/-- Non-isothermal strongly connected 3-vertex population witness instantiating all hypotheses of
`fixationProb_stationaryPolicy` simultaneously with `¬ IsIsothermal W`, non-uniform stationary
selection policy `(3 / 7, 3 / 14, 5 / 14)`, fitness $r = 2$, and fixation probability $4 / 7$ from
any single-mutant configuration. -/
theorem exists_nonIsothermal_fixationProb_stationaryPolicy :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℝ) (hW_stoch : W ∈ Matrix.rowStochastic ℝ (Fin 3))
      (hW_irr : W.IsIrreducible),
      ¬ IsIsothermal W ∧
        stationaryPolicy hW_stoch hW_irr = ![3 / 7, 3 / 14, 5 / 14] ∧
        ∀ x : Fin 3 → Bool, mutantCount x = 1 →
          fixationProbFrom hW_stoch (isProbDist_stationaryPolicy hW_stoch hW_irr)
            (by norm_num : (0 : ℝ) < 2) x = 4 / 7 := by
  refine ⟨nonIsothermalThreeMatrix, nonIsothermalThreeMatrix_mem_rowStochastic,
    isIrreducible_nonIsothermalThreeMatrix, not_isIsothermal_nonIsothermalThreeMatrix, ?_, ?_⟩
  · symm
    refine eq_stationaryPolicy_of_vecMul nonIsothermalThreeMatrix_mem_rowStochastic
      isIrreducible_nonIsothermalThreeMatrix ?_ ?_
    · ext j
      fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, nonIsothermalThreeMatrix] <;> norm_num
    · simp [dotProduct, Fin.sum_univ_three]; norm_num
  · intro x hx
    rw [fixationProbFrom_stationaryPolicy nonIsothermalThreeMatrix_mem_rowStochastic
      isIrreducible_nonIsothermalThreeMatrix (by norm_num : (0 : ℝ) < 2) x, hx]
    change moranFixationProb 3 2 1 = 4 / 7
    rw [moranFixationProb_of_ne_one 3 (by norm_num) 1]
    norm_num

end ConditionalNonIdleAndWitness

end Papers.arxiv_2403_12598

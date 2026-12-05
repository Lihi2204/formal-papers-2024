module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski,
   "Quantitative convergence rates for stochastically monotone Markov chains", arXiv:2409.19874,
   https://arxiv.org/abs/2409.19874, DOI: https://doi.org/10.1017/jpr.2025.10055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19874.Setup
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.Probability.Kernel.ProbabilityMeasure

/-!
# Existence of `≤`-Maximal Markov Couplings and Coupled Trajectories (`arXiv:2409.19874`, Lemma 2.1)

Formalizes Lemma 2.1 everywhere on general Polish preordered spaces with closed
partial order (`OrderClosedTopology`), together with the canonical time-homogeneous Ionescu–Tulcea
Markov trajectory realization used in Sections 2.3 and 3 of Takashi Kamihigashi and John Stachurski,
*Quantitative convergence rates for stochastically monotone Markov chains* (`arXiv:2409.19874`).

## Main declarations

* `Papers.arxiv_2409_19874.exists_isMaximalOrderMarkovCoupling`: every Markov kernel `Q` on a
  Polish preordered space `X` with `OrderClosedTopology X` admits an everywhere `≤`-maximal Markov
  coupling kernel `hatQ : Kernel (X × X) (X × X)`, proved via Prokhorov closedness of the
  marginal projection `ProbabilityMeasure (X × X) → ProbabilityMeasure X × ProbabilityMeasure X`,
  portmanteau upper semicontinuity of `π ↦ π.real (orderGraph X)`, Borel measurability of
  `partialStochDom`, and the Kuratowski–Ryll-Nardzewski measurable selection theorem
  (`TauCeti.exists_measurable_forall_mem`).
* `Papers.arxiv_2409_19874.exists_markovProcess_trajMeasure`: canonical time-homogeneous
  Ionescu–Tulcea realization of a `Markov-(Q, μ)` process on `(ℕ → E, Filtration.piLE)` via
  `ProbabilityTheory.Kernel.trajMeasure`.
* `Papers.arxiv_2409_19874.exists_coupled_markov_trajectory`: canonical coupled
  `Markov-(hatQ, μ × μ')` trajectory `((X_t, X'_t))_{t ≥ 0}` with
  `IsMaximalOrderMarkovCoupling Q hatQ` and marginal laws `iterLeftMarkovOp μ Q t` and
  `iterLeftMarkovOp μ' Q t`.

## Source correspondence

* `ocb2.tex` Lemma 2.1 (`\label{l:pe}`, lines 421–458):
  `exists_isMaximalOrderMarkovCoupling`.
* `ocb2.tex` Section 2.3 & Section 3 (lines 490–491, 548–551):
  `exists_markovProcess_trajMeasure`, `exists_coupled_markov_trajectory`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2409_19874

/-! ### Lemma 2.1: Everywhere Existence of `≤`-Maximal Markov Couplings -/

section MaximalKernel

private lemma isCoupling_marginal_proj {E : Type*} [MeasurableSpace E]
    (π : ProbabilityMeasure (E × E)) :
    TauCeti.IsCoupling π.toMeasure (π.map Prod.fst).toMeasure (π.map Prod.snd).toMeasure :=
  ⟨by rw [ProbabilityMeasure.toMeasure_map, Measure.fst],
   by rw [ProbabilityMeasure.toMeasure_map, Measure.snd]⟩

private lemma isClosedMap_marginalProj {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Set (ProbabilityMeasure (X × X))} (hF : IsClosed F) :
    IsClosed ((fun π : ProbabilityMeasure (X × X) ↦
      (π.map Prod.fst, π.map Prod.snd)) '' F) := by
  let Φ : ProbabilityMeasure (X × X) → ProbabilityMeasure X × ProbabilityMeasure X :=
    fun π ↦ (π.map Prod.fst, π.map Prod.snd)
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  let _ : PseudoMetricSpace (ProbabilityMeasure X) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure X)
  refine IsSeqClosed.isClosed fun {u w} hu htend ↦ ?_
  choose πs hπs_mem hπs_eq using hu
  let μs : ℕ → ProbabilityMeasure X := fun n ↦ (πs n).map Prod.fst
  let νs : ℕ → ProbabilityMeasure X := fun n ↦ (πs n).map Prod.snd
  have hμs_tend : Tendsto μs atTop (𝓝 w.1) := by
    have h := (continuous_fst.tendsto w).comp htend
    exact h.congr fun n ↦ (congrArg Prod.fst (hπs_eq n)).symm
  have hνs_tend : Tendsto νs atTop (𝓝 w.2) := by
    have h := (continuous_snd.tendsto w).comp htend
    exact h.congr fun n ↦ (congrArg Prod.snd (hπs_eq n)).symm
  have hμ_tight : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun n ↦ (μs n).toMeasure) '' s) :=
    ⟨univ, univ_mem, by
      simpa only [image_univ] using TauCeti.isTightMeasureSet_range_of_tendsto hμs_tend⟩
  have hν_tight : ∃ s ∈ (atTop : Filter ℕ),
      IsTightMeasureSet ((fun n ↦ (νs n).toMeasure) '' s) :=
    ⟨univ, univ_mem, by
      simpa only [image_univ] using TauCeti.isTightMeasureSet_range_of_tendsto hνs_tend⟩
  have hcoup : ∀ᶠ n in (atTop : Filter ℕ),
      TauCeti.IsCoupling (πs n).toMeasure (μs n).toMeasure (νs n).toMeasure :=
    Eventually.of_forall fun n ↦ isCoupling_marginal_proj (πs n)
  obtain ⟨l'', π, hl''_ne, _, hπ_tend, hπ_coup⟩ :=
    TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet
      hμ_tight hν_tight hμs_tend hνs_tend hcoup
  have hπF : π ∈ F := hF.mem_of_tendsto hπ_tend (Eventually.of_forall hπs_mem)
  have hΦπ : Φ π = w := by
    refine Prod.ext (ProbabilityMeasure.toMeasure_injective ?_)
      (ProbabilityMeasure.toMeasure_injective ?_)
    · rw [ProbabilityMeasure.toMeasure_map, ← Measure.fst, hπ_coup.fst_eq]
    · rw [ProbabilityMeasure.toMeasure_map, ← Measure.snd, hπ_coup.snd_eq]
  exact ⟨π, hπF, hΦπ⟩

private lemma isClosed_orderGraph_measureReal_ge {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [Preorder X] [OrderClosedTopology X] (r : ℝ) :
    IsClosed {π : ProbabilityMeasure (X × X) | r ≤ π.toMeasure.real (orderGraph X)} := by
  let _ : PseudoMetricSpace (X × X) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (X × X)
  let _ : PseudoMetricSpace (ProbabilityMeasure (X × X)) :=
    TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (X × X))
  refine IsSeqClosed.isClosed fun {πs π} hπs htend ↦ ?_
  have hlim : (atTop : Filter ℕ).limsup (fun n ↦ (πs n : Measure (X × X)) (orderGraph X)) ≤
      (π : Measure (X × X)) (orderGraph X) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htend isClosed_orderGraph
  have hfreq : ∃ᶠ n in (atTop : Filter ℕ),
      ENNReal.ofReal r ≤ (πs n : Measure (X × X)) (orderGraph X) :=
    (Eventually.of_forall fun n ↦ by
      have hn := hπs n
      dsimp only [mem_ofPred_eq] at hn
      rw [measureReal_def] at hn
      exact (ENNReal.ofReal_le_ofReal hn).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top _ _))).frequently
  have hle_enn : ENNReal.ofReal r ≤ (π : Measure (X × X)) (orderGraph X) :=
    (le_limsup_of_frequently_le hfreq).trans hlim
  have hreal : (ENNReal.ofReal r).toReal ≤ π.toMeasure.real (orderGraph X) :=
    ENNReal.toReal_mono (measure_ne_top _ _) hle_enn
  exact (le_max_left r 0).trans (by simpa [ENNReal.toReal_ofReal'] using hreal)

/-- **Lemma 2.1, everywhere on Polish preordered spaces**: for any Markov kernel
`Q` on a Polish preordered space `X` with closed partial order (`OrderClosedTopology X`), there
exists an everywhere `≤`-maximal Markov coupling kernel `hatQ : Kernel (X × X) (X × X)`. -/
theorem exists_isMaximalOrderMarkovCoupling {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [Preorder X] [OrderClosedTopology X]
    (Q : Kernel X X) [IsMarkovKernel Q] :
    ∃ hatQ : Kernel (X × X) (X × X), IsMaximalOrderMarkovCoupling Q hatQ := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty (X × X) := inferInstance
    let hatQ : Kernel (X × X) (X × X) :=
      ⟨fun p ↦ isEmptyElim p, measurable_of_empty _⟩
    exact ⟨hatQ, ⟨⟨fun p ↦ isEmptyElim p⟩, fun p ↦ isEmptyElim p⟩, fun p ↦ isEmptyElim p⟩
  let Y := ProbabilityMeasure (X × X)
  let W := ProbabilityMeasure X × ProbabilityMeasure X
  let _ : PolishSpace Y := inferInstance
  let _ : PolishSpace (ProbabilityMeasure X) := inferInstance
  let _ : SecondCountableTopology Y := inferInstance
  let _ : SecondCountableTopology (ProbabilityMeasure X) := inferInstance
  let _ : BorelSpace Y := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let _ : BorelSpace (ProbabilityMeasure X) := TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let Φ : Y → W := fun π ↦ (π.map Prod.fst, π.map Prod.snd)
  have hΦ_eq_iff : ∀ (π : Y) (w : W),
      Φ π = w ↔ TauCeti.IsCoupling π.toMeasure w.1.toMeasure w.2.toMeasure := fun π w ↦ by
    have hpair := TauCeti.isCoupling_toMeasure_iff (π := π) (μ := w.1) (ν := w.2)
    dsimp only [Φ]
    rw [Prod.ext_iff]
    exact hpair.symm
  let v : Y → ℝ := fun π ↦ π.toMeasure.real (orderGraph X)
  let Ψ : W → ℝ := fun w ↦ partialStochDom w.1.toMeasure w.2.toMeasure
  have hΨ_pre : ∀ r : ℝ, {w : W | r ≤ Ψ w} = Φ '' {π : Y | r ≤ v π} := fun r ↦ by
    ext w
    simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · obtain ⟨π, hπ⟩ := exists_coupling_isMaximalOrderCoupling w.1 w.2
      refine ⟨π.1, ?_, (hΦ_eq_iff π.1 w).mpr π.2⟩
      have hv_eq : v π.1 = Ψ w := by
        dsimp only [v, Ψ]
        rw [partialStochDom_eq_orderCouplingSup, orderGraph_def]
        exact hπ.measureReal_le_eq
      rwa [hv_eq]
    · rintro ⟨π, hrv, hΦπ⟩
      have hcoup : TauCeti.IsCoupling π.toMeasure w.1.toMeasure w.2.toMeasure :=
        (hΦ_eq_iff π w).mp hΦπ
      exact hrv.trans (measureReal_orderGraph_le_partialStochDom hcoup)
  have hΨ_meas : Measurable Ψ := by
    refine measurable_of_Iio fun r ↦ ?_
    have hpre : Ψ ⁻¹' Iio r = ({w : W | r ≤ Ψ w})ᶜ := by
      ext w
      simp [not_le]
    rw [hpre, hΨ_pre r]
    exact (isClosedMap_marginalProj
      (isClosed_orderGraph_measureReal_ge r)).isOpen_compl.measurableSet
  let M : W → Set Y := fun w ↦
    {π : Y | ProbabilityTheory.IsMaximalOrderCoupling π.toMeasure w.1.toMeasure w.2.toMeasure}
  have hM_closed : ∀ w : W, IsClosed (M w) := fun w ↦
    (isCompact_setOfPred_isMaximalOrderCoupling w.1.toMeasure w.2.toMeasure).isClosed
  have hM_ne : ∀ w : W, (M w).Nonempty := fun w ↦ by
    obtain ⟨π, hπ⟩ := exists_coupling_isMaximalOrderCoupling w.1 w.2
    exact ⟨π.1, hπ⟩
  have hM_mem_iff : ∀ (w : W) (π : Y), π ∈ M w ↔ Φ π = w ∧ Ψ w ≤ v π := fun w π ↦ by
    simp only [M, mem_ofPred_eq, hΦ_eq_iff π w]
    refine ⟨fun hmax ↦ ⟨hmax.isCoupling, ?_⟩, fun ⟨hcoup, hle⟩ ↦ ?_⟩
    · dsimp only [v, Ψ]
      rw [partialStochDom_eq_orderCouplingSup, orderGraph_def, hmax.measureReal_le_eq]
    · have hreal_eq : v π = Ψ w :=
        le_antisymm (measureReal_orderGraph_le_partialStochDom hcoup) hle
      refine ProbabilityTheory.isMaximalOrderCoupling_iff.mpr ⟨hcoup, ?_⟩
      dsimp only [v, Ψ] at hreal_eq
      rw [partialStochDom_eq_orderCouplingSup, ProbabilityTheory.orderCouplingSup_def,
        measureReal_def, orderGraph_def] at hreal_eq
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ProbabilityTheory.ennrealOrderCouplingSup_ne_top _ _)).mp hreal_eq
  have hM_closed_hit : ∀ F : Set Y, IsClosed F →
      MeasurableSet {w : W | (M w ∩ F).Nonempty} := fun F hF ↦ by
    have heq : {w : W | (M w ∩ F).Nonempty} =
        ⋂ k : ℕ, ⋃ q : ℚ,
          ({w : W | Ψ w - 1 / ((k : ℝ) + 1) < (q : ℝ)} ∩
            Φ '' (F ∩ {π : Y | (q : ℝ) ≤ v π})) := by
      ext w
      simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_iInter, mem_iUnion, mem_image]
      refine ⟨fun ⟨π, hπM, hπF⟩ k ↦ ?_, fun hall ↦ ?_⟩
      · obtain ⟨hΦπ, hΨv⟩ := (hM_mem_iff w π).mp hπM
        have hlt : Ψ w - 1 / ((k : ℝ) + 1) < Ψ w := by
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
        exact ⟨q, hq₁, π, ⟨hπF, hq₂.le.trans hΨv⟩, hΦπ⟩
      · let K : ℕ → Set Y := fun n ↦
          (F ∩ {π : Y | Φ π = w}) ∩ {π : Y | Ψ w - 1 / ((n : ℝ) + 1) ≤ v π}
        have hC_comp : IsCompact {π : Y | Φ π = w} := by
          have heq_c : {π : Y | Φ π = w} =
              {π : Y | TauCeti.IsCoupling π.toMeasure w.1.toMeasure w.2.toMeasure} := by
            ext π; exact hΦ_eq_iff π w
          rw [heq_c]
          exact TauCeti.isCompact_setOfPred_isCoupling_of_polishSpace w.1 w.2
        have hK_comp : ∀ n : ℕ, IsCompact (K n) := fun n ↦
          ((hC_comp.inter_left hF).inter_right (isClosed_orderGraph_measureReal_ge _))
        have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun n ↦ (hK_comp n).isClosed
        have hK_anti : ∀ n : ℕ, K (n + 1) ⊆ K n := fun n π ⟨⟨hπF, hΦπ⟩, hm⟩ ↦ by
          refine ⟨⟨hπF, hΦπ⟩, ?_⟩
          dsimp only [mem_ofPred_eq] at hm ⊢
          have hm1 : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast Nat.add_le_add_right (Nat.le_succ n) 1
          have hdiv : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) hm1
          linarith
        have hK_ne : ∀ n : ℕ, (K n).Nonempty := fun n ↦ by
          obtain ⟨q, hq, π, ⟨hπF, hqv⟩, hΦπ⟩ := hall n
          exact ⟨π, ⟨⟨hπF, hΦπ⟩, hq.le.trans hqv⟩⟩
        obtain ⟨π, hπ_iInter⟩ :=
          IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
            K hK_anti hK_ne (hK_comp 0) hK_closed
        have hπ0 := mem_iInter.mp hπ_iInter 0
        have hΨ_le : Ψ w ≤ v π := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          have hπn := mem_iInter.mp hπ_iInter n
          have hle := hπn.2
          dsimp only [mem_ofPred_eq] at hle
          linarith
        exact ⟨π, (hM_mem_iff w π).mpr ⟨hπ0.1.2, hΨ_le⟩, hπ0.1.1⟩
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun q ↦ ?_
    refine (measurableSet_lt (hΨ_meas.sub measurable_const) measurable_const).inter ?_
    exact (isClosedMap_marginalProj
      (hF.inter (isClosed_orderGraph_measureReal_ge (q : ℝ)))).measurableSet
  have hM_weak : ∀ U : Set Y, IsOpen U → MeasurableSet {w : W | (M w ∩ U).Nonempty} := by
    intro U hU
    let _ : PseudoMetricSpace Y := TopologicalSpace.pseudoMetrizableSpacePseudoMetric Y
    obtain ⟨F, hF_closed, -, hFU, -⟩ := hU.exists_iUnion_isClosed
    have hunion : {w : W | (M w ∩ U).Nonempty} = ⋃ n : ℕ, {w : W | (M w ∩ F n).Nonempty} := by
      ext w
      simp only [Set.Nonempty, mem_ofPred_eq, mem_inter_iff, mem_iUnion, ← hFU]
      exact ⟨fun ⟨π, hπM, n, hπFn⟩ ↦ ⟨n, π, hπM, hπFn⟩,
        fun ⟨n, π, hπM, hπFn⟩ ↦ ⟨π, hπM, n, hπFn⟩⟩
    rw [hunion]
    exact MeasurableSet.iUnion fun n ↦ hM_closed_hit (F n) (hF_closed n)
  obtain ⟨sel, hsel_meas, hsel_mem⟩ :=
    TauCeti.exists_measurable_forall_mem hM_closed hM_ne hM_weak
  have hQ_pair_meas : Measurable (fun p : X × X ↦
      (Q.probabilityMeasure p.1, Q.probabilityMeasure p.2) : X × X → W) :=
    (Q.measurable_probabilityMeasure.comp measurable_fst).prodMk
      (Q.measurable_probabilityMeasure.comp measurable_snd)
  let hatQ : Kernel (X × X) (X × X) :=
    ⟨fun p ↦ (sel (Q.probabilityMeasure p.1, Q.probabilityMeasure p.2) : Measure (X × X)),
      measurable_subtype_coe.comp (hsel_meas.comp hQ_pair_meas)⟩
  have hmax : ∀ p : X × X,
      ProbabilityTheory.IsMaximalOrderCoupling (hatQ p) (Q p.1) (Q p.2) := fun p ↦ by
    have hsel := hsel_mem (Q.probabilityMeasure p.1, Q.probabilityMeasure p.2)
    dsimp only [M, mem_ofPred_eq] at hsel
    rw [Kernel.probabilityMeasure_toMeasure, Kernel.probabilityMeasure_toMeasure] at hsel
    exact hsel
  have hmarkov : IsMarkovKernel hatQ := ⟨fun p ↦ (hmax p).isCoupling.isProbabilityMeasure⟩
  refine ⟨hatQ, ⟨hmarkov, fun p ↦ (hmax p).isCoupling⟩, fun p ↦ ?_⟩
  rw [partialStochDom_eq_orderCouplingSup, ProbabilityTheory.orderCouplingSup_def,
    measureReal_def, orderGraph_def, (hmax p).measure_le_eq]

end MaximalKernel

/-! ### Canonical Time-Homogeneous Ionescu–Tulcea Trajectory Realization -/

section TrajectoryRealization

/-- Canonical Ionescu–Tulcea realization of a time-homogeneous `Markov-(Q, μ)` process on
`(ℕ → E, Filtration.piLE)` via `ProbabilityTheory.Kernel.trajMeasure`. -/
theorem exists_markovProcess_trajMeasure {E : Type*} [MeasurableSpace E]
    (Q : Kernel E E) [IsMarkovKernel Q]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ P : Measure (ℕ → E),
      IsMarkovProcess P Filtration.piLE (fun t ω ↦ ω t) Q μ := by
  let κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, E) E := fun n ↦
    Q.comap (fun x : Π _ : Finset.Iic n, E ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _)
  have hκ_markov : ∀ n, IsMarkovKernel (κ n) := fun n ↦ by
    dsimp only [κ]; infer_instance
  let P : Measure (ℕ → E) := Kernel.trajMeasure μ κ
  have hP_prob : IsProbabilityMeasure P := by
    dsimp only [P]; infer_instance
  refine ⟨P, hP_prob,
    fun t ↦ by
      rw [Filtration.piLE_eq_comap_frestrictLe]
      exact (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t)).comp
        (comap_measurable (Preorder.frestrictLe t)),
    ⟨(measurable_pi_apply 0).aemeasurable, ?_⟩,
    fun t f hf ⟨C, hf_bdd⟩ ↦ ?_⟩
  · dsimp only [P]
    let proj0 : (Π _ : Finset.Iic 0, E) → E := fun x ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩
    have hproj0_meas : Measurable proj0 := measurable_pi_apply _
    have hfrestrict0_meas : Measurable (Preorder.frestrictLe 0 : (ℕ → E) → _) :=
      (Finset.Iic 0).measurable_restrict
    have hω0 : (fun ω : ℕ → E ↦ ω 0) = proj0 ∘ Preorder.frestrictLe 0 := rfl
    have hcomp : proj0 ∘ (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ E)).symm = id := by
      ext x; simp [proj0]
    rw [hω0, ← Measure.map_map hproj0_meas hfrestrict0_meas, Kernel.trajMeasure,
      Measure.map_comp _ _ hfrestrict0_meas, Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self, Measure.id_comp,
      Measure.map_map hproj0_meas (MeasurableEquiv.piUnique _).symm.measurable, hcomp,
      Measure.map_id]
  · have hint : Integrable (fun ω : ℕ → E ↦ f (ω (t + 1))) P :=
      .of_bound (hf.comp (measurable_pi_apply (t + 1))).aestronglyMeasurable C
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hf_bdd (ω (t + 1)))
    have hfrestrict_meas : Measurable (Preorder.frestrictLe t : (ℕ → E) → _) :=
      (Finset.Iic t).measurable_restrict
    have hrhs_base : StronglyMeasurable
        (fun y : (Π _ : Finset.Iic t, E) ↦
          rightMarkovOp Q f (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) :=
      hf.stronglyMeasurable.integral_kernel.comp_measurable
        (measurable_pi_apply (⟨t, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic t))
    have hrhs_meas :
        StronglyMeasurable[Filtration.piLE t]
          (fun ω : ℕ → E ↦ rightMarkovOp Q f (ω t)) := by
      rw [Filtration.piLE_eq_comap_frestrictLe]
      exact hrhs_base.comp_measurable
        (comap_measurable (Preorder.frestrictLe (π := fun _ : ℕ ↦ E) t))
    have hrhs_bdd : ∀ y : E, |rightMarkovOp Q f y| ≤ max 0 C := fun y ↦ by
      have hy_int : Integrable f (Q y) :=
        .of_bound hf.aestronglyMeasurable C
          (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hf_bdd z)
      calc |rightMarkovOp Q f y|
          ≤ ∫ z, |f z| ∂(Q y) := by
            simpa [rightMarkovOp_def, Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := Q y) f
        _ ≤ ∫ _, max 0 C ∂(Q y) := integral_mono hy_int.norm (integrable_const _)
            fun z ↦ (hf_bdd z).trans (le_max_right 0 C)
        _ = max 0 C := by simp [probReal_univ]
    have hrhs_int : Integrable (fun ω : ℕ → E ↦ rightMarkovOp Q f (ω t)) P :=
      .of_bound (hrhs_meas.mono (Filtration.piLE.le t)).aestronglyMeasurable (max 0 C)
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hrhs_bdd (ω t))
    refine (ae_eq_condExp_of_forall_setIntegral_eq
      (Filtration.piLE.le t) hint
      (fun _ _ _ ↦ hrhs_int.integrableOn) ?_
      hrhs_meas.aestronglyMeasurable).symm
    intro A hA _
    rw [Filtration.piLE_eq_comap_frestrictLe] at hA
    rcases hA with ⟨S, hS, rfl⟩
    have hjoint := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ E) (μ₀ := μ) (κ := κ) (a := t)
    have h1 : ∫ ω in Preorder.frestrictLe t ⁻¹' S, f (ω (t + 1)) ∂P =
        ∫ p in S ×ˢ (univ : Set E), f p.2
          ∂(P.map (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1)))) := by
      have hpre : (fun ω : ℕ → E ↦ (Preorder.frestrictLe t ω, ω (t + 1))) ⁻¹'
          (S ×ˢ (univ : Set E)) = Preorder.frestrictLe t ⁻¹' S := by
        ext ω; simp
      rw [← hpre]
      exact (setIntegral_map (μ := P) (hS.prod MeasurableSet.univ)
        (hf.comp measurable_snd).aestronglyMeasurable
        (hfrestrict_meas.prodMk (measurable_pi_apply (t + 1))).aemeasurable).symm
    have h2 : ∫ p in S ×ˢ (univ : Set E), f p.2
          ∂(P.map (fun ω ↦ (Preorder.frestrictLe t ω, ω (t + 1)))) =
        ∫ y in S, ∫ z, f z ∂(κ t y) ∂(P.map (Preorder.frestrictLe t)) := by
      dsimp only [P]
      rw [← hjoint]
      simpa only [Measure.restrict_univ] using Measure.setIntegral_compProd hS MeasurableSet.univ
        (by
          rw [hjoint]
          exact ((integrable_map_measure (hf.comp measurable_snd).aestronglyMeasurable
            (hfrestrict_meas.prodMk (measurable_pi_apply (t + 1))).aemeasurable).mpr
            hint).integrableOn)
    have h3 : ∫ y in S, ∫ z, f z ∂(κ t y) ∂(P.map (Preorder.frestrictLe t)) =
        ∫ ω in Preorder.frestrictLe t ⁻¹' S, rightMarkovOp Q f (ω t) ∂P := by
      have hm : (fun y ↦ ∫ z, f z ∂(κ t y)) =
          fun y ↦ rightMarkovOp Q f (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) := by
        ext y; simp only [κ, Kernel.comap_apply, rightMarkovOp_def]
      rw [hm]
      exact setIntegral_map hS hrhs_base.aestronglyMeasurable hfrestrict_meas.aemeasurable
    exact (h1.trans (h2.trans h3)).symm

/-- **Canonical time-homogeneous coupled Markov trajectory**: on any Polish preordered space `X`
with closed order (`OrderClosedTopology X`), given a Markov kernel `Q : Kernel X X` and initial
probability measures `μ, μ'`, there exists an everywhere `≤`-maximal Markov coupling `hatQ` of `Q`
and a probability measure `P` on `ℕ → X × X` such that `(fun t ω ↦ ω t)` is
`Markov-(hatQ, μ × μ')` with marginal laws `μ Q^t` and `μ' Q^t`. -/
theorem exists_coupled_markov_trajectory {X : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [Preorder X] [OrderClosedTopology X]
    (Q : Kernel X X) [IsMarkovKernel Q]
    (μ μ' : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] :
    ∃ (hatQ : Kernel (X × X) (X × X)) (P : Measure (ℕ → X × X)),
      IsMaximalOrderMarkovCoupling Q hatQ ∧
      IsMarkovProcess P Filtration.piLE (fun t ω ↦ ω t) hatQ (μ.prod μ') ∧
      (∀ t : ℕ, HasLaw (fun ω : ℕ → X × X ↦ (ω t).1) (iterLeftMarkovOp μ Q t) P) ∧
      (∀ t : ℕ, HasLaw (fun ω : ℕ → X × X ↦ (ω t).2) (iterLeftMarkovOp μ' Q t) P) := by
  obtain ⟨hatQ, hmax⟩ := exists_isMaximalOrderMarkovCoupling Q
  have : IsMarkovKernel hatQ := hmax.isMarkovCoupling.isMarkovKernel
  obtain ⟨P, hproc⟩ := exists_markovProcess_trajMeasure hatQ (μ.prod μ')
  refine ⟨hatQ, P, hmax, hproc, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hpair := hproc.hasLaw t
    refine ⟨measurable_fst.comp (hproc.measurable t) |>.aemeasurable, ?_⟩
    have hmap : P.map (fun ω : ℕ → X × X ↦ (ω t).1) = (P.map (fun ω ↦ ω t)).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst (hproc.measurable t)]
      rfl
    rw [hmap, hpair.map_eq, hmax.isMarkovCoupling.fst_iterLeftMarkovOp (μ.prod μ') t,
      Measure.fst_prod]
  · have hpair := hproc.hasLaw t
    refine ⟨measurable_snd.comp (hproc.measurable t) |>.aemeasurable, ?_⟩
    have hmap : P.map (fun ω : ℕ → X × X ↦ (ω t).2) = (P.map (fun ω ↦ ω t)).snd := by
      rw [Measure.snd, Measure.map_map measurable_snd (hproc.measurable t)]
      rfl
    rw [hmap, hpair.map_eq, hmax.isMarkovCoupling.snd_iterLeftMarkovOp (μ.prod μ') t,
      Measure.snd_prod]

end TrajectoryRealization

end Papers.arxiv_2409_19874

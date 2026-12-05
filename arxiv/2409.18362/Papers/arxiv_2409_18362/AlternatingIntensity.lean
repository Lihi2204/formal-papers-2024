module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinlong Du, Harsha Honnappa, "Renewal
   Processes Represented as Doubly Stochastic Poisson Processes", arXiv:2409.18362,
   https://arxiv.org/abs/2409.18362v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.ArrivalTimeChange
public import PaperLib.Probability.RandomMeasure.CoxProcess
public import PaperLib.Probability.RandomMeasure.CoxRandomTest
public import Papers.arxiv_2409_18362.FailureCycleSum

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.ArrivalMeasure
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Alternating Two-State Semi-Markov Intensity and Cox Process Realization (Section 4.2)

This module constructs the alternating two-state semi-Markov intensity process (`altCycleStart`,
`altIntensityPath`, `altDirectingMeasure`) from Section 4.2 of Xinlong Du and Harsha Honnappa,
*Renewal Processes Represented as Doubly Stochastic Poisson Processes* (`arXiv:2409.18362v1`),
establishes almost-sure sample-path right-continuity of `altIntensityPath`, and proves its
constructive realization as a global directed Cox process `ProbabilityTheory.IsCoxProcess` on `ℝ≥0`
alongside the matching renewal arrival process `TauCeti.Probability.renewalArrivalMeasure`
(`exists_global_alternating_dspp`, `exists_alternating_dspp_and_renewal`).

## Main declarations

* `Papers.arxiv_2409_18362.altCycleStart`, `altCycleStart_zero`, `altCycleStart_succ`,
  `altCycleStart_eq_sum`, `monotone_altCycleStart`, `measurable_altCycleStart`
* `Papers.arxiv_2409_18362.altIntensityPath`, `altIntensityPath_def`,
  `altIntensityPath_mem_zero_or_lam`, `altIntensityPath_nonneg`, `altIntensityPath_le`,
  `measurable_altIntensityPath`, `continuousWithinAt_altIntensityPath`,
  `ae_continuousWithinAt_altIntensityPath`
* `Papers.arxiv_2409_18362.altDirectingMeasure`, `altDirectingMeasure_def`,
  `measurable_altDirectingMeasure`, `altDirectingMeasure_Iic_lt_top`
* `Papers.arxiv_2409_18362.exists_global_cox_of_locallyFinite`,
  `exists_global_alternating_dspp`, `exists_alternating_dspp_and_renewal`

## Source correspondence

* Section 3 (`Property \ref{binary}`) and Section 4.2 of
  `main.tex`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_18362

/-! ### Alternating two-state semi-Markov intensity -/

section AlternatingIntensity

/-- Start time of the `n`-th on/off cycle for alternating on-sojourns `u : ℕ → ℝ≥0` and
off-sojourns `v : ℕ → ℝ≥0`: `S₀ = 0`, `S_{n+1} = S_n + u_n + v_n`. -/
def altCycleStart (u v : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | n + 1 => altCycleStart u v n + u n + v n

/-- Defining equation for `altCycleStart` at `0`. -/
@[simp, grind =]
theorem altCycleStart_zero (u v : ℕ → ℝ≥0) : altCycleStart u v 0 = 0 := by
  unfold altCycleStart; rfl

/-- Defining recurrence for `altCycleStart` at `n + 1`. -/
@[simp, grind =]
theorem altCycleStart_succ (u v : ℕ → ℝ≥0) (n : ℕ) :
    altCycleStart u v (n + 1) = altCycleStart u v n + u n + v n := by
  unfold altCycleStart
  cases n <;> rfl

/-- Explicit partial-sum representation of `altCycleStart`. -/
theorem altCycleStart_eq_sum (u v : ℕ → ℝ≥0) (n : ℕ) :
    altCycleStart u v n = ∑ i ∈ Finset.range n, (u i + v i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih, add_assoc]

/-- `altCycleStart u v` is nondecreasing in the cycle index `n`. -/
theorem monotone_altCycleStart (u v : ℕ → ℝ≥0) : Monotone (altCycleStart u v) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [altCycleStart_succ]
    exact le_add_of_le_left le_self_add

/-- Measurability of `altCycleStart` when the sojourn sequences are measurable. -/
@[fun_prop]
theorem measurable_altCycleStart {Ω : Type*} [MeasurableSpace Ω] {U V : ℕ → Ω → ℝ≥0}
    (hU : ∀ n, Measurable (U n)) (hV : ∀ n, Measurable (V n)) (n : ℕ) :
    Measurable fun ω ↦ altCycleStart (fun m ↦ U m ω) (fun m ↦ V m ω) n := by
  induction n with
  | zero => simp
  | succ n ih => exact (ih.add (hU n)).add (hV n)

/-- Two-state alternating intensity path `Λ(t) ∈ {0, lam}` (Section 4.2 of `main.tex`): `Λ(t) = lam`
during the `n`-th on-interval `[S_n, S_n + u_n)` and `Λ(t) = 0` during `[S_n + u_n, S_{n+1})`. -/
def altIntensityPath (lam : ℝ) (u v : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ :=
  @ite _ (∃ n : ℕ, altCycleStart u v n ≤ t ∧ t < altCycleStart u v n + u n)
    (Classical.propDecidable _) lam 0

/-- Defining equation for `altIntensityPath`. -/
theorem altIntensityPath_def (lam : ℝ) (u v : ℕ → ℝ≥0) (t : ℝ≥0) :
    altIntensityPath lam u v t =
      @ite _ (∃ n : ℕ, altCycleStart u v n ≤ t ∧ t < altCycleStart u v n + u n)
        (Classical.propDecidable _) lam 0 := by
  unfold altIntensityPath; rfl

/-- Binary support (`Property \ref{binary}`): `altIntensityPath` takes values strictly in
`{0, lam}`. -/
theorem altIntensityPath_mem_zero_or_lam (lam : ℝ) (u v : ℕ → ℝ≥0) (t : ℝ≥0) :
    altIntensityPath lam u v t = 0 ∨ altIntensityPath lam u v t = lam := by
  unfold altIntensityPath
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Nonnegativity of `altIntensityPath` when `0 ≤ lam`. -/
theorem altIntensityPath_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (u v : ℕ → ℝ≥0) (t : ℝ≥0) :
    0 ≤ altIntensityPath lam u v t := by
  rcases altIntensityPath_mem_zero_or_lam lam u v t with h0 | h1
  · rw [h0]
  · rw [h1]; exact hlam

/-- Upper bound `altIntensityPath ≤ lam` when `0 ≤ lam`. -/
theorem altIntensityPath_le {lam : ℝ} (hlam : 0 ≤ lam) (u v : ℕ → ℝ≥0) (t : ℝ≥0) :
    altIntensityPath lam u v t ≤ lam := by
  rcases altIntensityPath_mem_zero_or_lam lam u v t with h0 | h1
  · rw [h0]; exact hlam
  · rw [h1]

/-- Joint measurability of `altIntensityPath` in `(t, ω)`. -/
theorem measurable_altIntensityPath {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ)
    {U V : ℕ → Ω → ℝ≥0} (hU : ∀ n, Measurable (U n)) (hV : ∀ n, Measurable (V n)) :
    Measurable fun p : ℝ≥0 × Ω ↦
      altIntensityPath lam (fun m ↦ U m p.2) (fun m ↦ V m p.2) p.1 := by
  have hset : MeasurableSet
      {p : ℝ≥0 × Ω | ∃ n : ℕ,
        altCycleStart (fun m ↦ U m p.2) (fun m ↦ V m p.2) n ≤ p.1 ∧
          p.1 < altCycleStart (fun m ↦ U m p.2) (fun m ↦ V m p.2) n + U n p.2} := by
    have heq :
        {p : ℝ≥0 × Ω | ∃ n : ℕ,
          altCycleStart (fun m ↦ U m p.2) (fun m ↦ V m p.2) n ≤ p.1 ∧
            p.1 < altCycleStart (fun m ↦ U m p.2) (fun m ↦ V m p.2) n + U n p.2} =
          ⋃ n : ℕ,
            ({p : ℝ≥0 × Ω |
              altCycleStart (fun m ↦ U m p.2) (fun m ↦ V m p.2) n ≤ p.1} ∩
             {p : ℝ≥0 × Ω |
              p.1 < altCycleStart (fun m ↦ U m p.2) (fun m ↦ V m p.2) n + U n p.2}) := by
      ext p; simp
    rw [heq]
    refine MeasurableSet.iUnion fun n ↦ ?_
    have hS : Measurable fun p : ℝ≥0 × Ω ↦
        altCycleStart (fun m ↦ U m p.2) (fun m ↦ V m p.2) n :=
      (measurable_altCycleStart hU hV n).comp measurable_snd
    exact (measurableSet_le hS measurable_fst).inter
      (measurableSet_lt measurable_fst (hS.add ((hU n).comp measurable_snd)))
  have hfun :
      (fun p : ℝ≥0 × Ω ↦ altIntensityPath lam (fun m ↦ U m p.2) (fun m ↦ V m p.2) p.1) =
        fun p : ℝ≥0 × Ω ↦
          @ite _ (∃ n : ℕ,
            altCycleStart (fun m ↦ U m p.2) (fun m ↦ V m p.2) n ≤ p.1 ∧
              p.1 < altCycleStart (fun m ↦ U m p.2) (fun m ↦ V m p.2) n + U n p.2)
            (Classical.propDecidable _) lam 0 := by
    ext p
    rw [altIntensityPath_def]
  rw [hfun]
  exact Measurable.ite hset measurable_const measurable_const

/-- Deterministic sample-path right-continuity of `altIntensityPath`: whenever every on-sojourn is
strictly positive (`0 < u n`) and the cycle start times diverge (`altCycleStart u v → ∞`), the path
`s ↦ altIntensityPath lam u v s` is right-continuous at every `t : ℝ≥0`. -/
theorem continuousWithinAt_altIntensityPath (lam : ℝ) {u v : ℕ → ℝ≥0}
    (_hu : ∀ n, 0 < u n) (htop : Tendsto (altCycleStart u v) atTop atTop) (t : ℝ≥0) :
    ContinuousWithinAt (altIntensityPath lam u v) (Set.Ici t) t := by
  classical
  let S := altCycleStart u v
  have hmono : Monotone S := monotone_altCycleStart u v
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp htop (t + 1)).exists
  have hEx : ∃ m : ℕ, t < S m :=
    ⟨M, lt_of_lt_of_le (lt_add_of_pos_right t zero_lt_one) hM⟩
  let m := Nat.find hEx
  have hm_lt : t < S m := Nat.find_spec hEx
  have hm_ne : m ≠ 0 := by
    intro hm0
    have h0 : t < S 0 := hm0 ▸ hm_lt
    simp [S] at h0
  obtain ⟨k, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk_le : S k ≤ t := not_lt.mp (Nat.find_min hEx (by omega))
  have hk_lt : t < S (k + 1) := by simpa [hm_eq] using hm_lt
  by_cases hon : t < S k + u k
  · have hnhd : Set.Ico t (S k + u k) ∈ 𝓝[Set.Ici t] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio (S k + u k), isOpen_Iio, hon, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    have hval : ∀ s ∈ Set.Ico t (S k + u k), altIntensityPath lam u v s = lam := fun s hs ↦ by
      rw [altIntensityPath_def, ite_eq_left ⟨k, hk_le.trans hs.1, hs.2⟩]
    exact (continuousWithinAt_const.congr
      (fun s hs ↦ hval s hs) (hval t ⟨le_rfl, hon⟩)).mono_of_mem_nhdsWithin hnhd
  · have hoff : S k + u k ≤ t := not_lt.mp hon
    have hnhd : Set.Ico t (S (k + 1)) ∈ 𝓝[Set.Ici t] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio (S (k + 1)), isOpen_Iio, hk_lt, fun x hx ↦ ⟨hx.2, hx.1⟩⟩
    have hval : ∀ s ∈ Set.Ico t (S (k + 1)), altIntensityPath lam u v s = 0 := fun s hs ↦ by
      rw [altIntensityPath_def, ite_eq_right]
      rintro ⟨n, hns1, hns2⟩
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · have h1 : S n + u n ≤ S (n + 1) := by
          dsimp only [S]; rw [altCycleStart_succ]; exact le_self_add
        have h2 : S (n + 1) ≤ S k := hmono (Nat.succ_le_of_lt hlt)
        exact not_lt_of_ge ((h1.trans h2).trans (hk_le.trans hs.1)) hns2
      · exact not_lt_of_ge (hoff.trans hs.1) hns2
      · have h1 : S (k + 1) ≤ S n := hmono (Nat.succ_le_of_lt hgt)
        exact not_lt_of_ge (h1.trans hns1) hs.2
    exact (continuousWithinAt_const.congr
      (fun s hs ↦ hval s hs) (hval t ⟨le_rfl, hk_lt⟩)).mono_of_mem_nhdsWithin hnhd

/-- Cumulative directing random measure `Λ(B) = ∫_B Λ(t) dt` on `ℝ≥0` associated with the
alternating two-state intensity `altIntensityPath lam u v`. -/
def altDirectingMeasure (lam : ℝ) (u v : ℕ → ℝ≥0) : Measure ℝ≥0 :=
  TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (altIntensityPath lam u v t)

/-- Defining equation for `altDirectingMeasure`. -/
theorem altDirectingMeasure_def (lam : ℝ) (u v : ℕ → ℝ≥0) :
    altDirectingMeasure lam u v =
      TauCeti.nnvolume.withDensity fun t : ℝ≥0 ↦ ENNReal.ofReal (altIntensityPath lam u v t) := by
  unfold altDirectingMeasure; rfl

/-- Giry measurability of `ω ↦ altDirectingMeasure lam (U · ω) (V · ω)`. -/
theorem measurable_altDirectingMeasure {Ω : Type*} [MeasurableSpace Ω] (lam : ℝ)
    {U V : ℕ → Ω → ℝ≥0} (hU : ∀ n, Measurable (U n)) (hV : ∀ n, Measurable (V n)) :
    Measurable fun ω ↦ altDirectingMeasure lam (fun m ↦ U m ω) (fun m ↦ V m ω) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hjoint : Measurable fun p : ℝ≥0 × Ω ↦
      ENNReal.ofReal (altIntensityPath lam (fun m ↦ U m p.2) (fun m ↦ V m p.2) p.1) :=
    ENNReal.measurable_ofReal.comp (measurable_altIntensityPath lam hU hV)
  have heq : (fun ω ↦ altDirectingMeasure lam (fun m ↦ U m ω) (fun m ↦ V m ω) s) =
      fun ω ↦ ∫⁻ t : ℝ≥0, s.indicator
        (fun t' ↦ ENNReal.ofReal (altIntensityPath lam (fun m ↦ U m ω) (fun m ↦ V m ω) t')) t
        ∂TauCeti.nnvolume := by
    ext ω
    rw [altDirectingMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs]
  rw [heq]
  have hind_meas : Measurable fun p : ℝ≥0 × Ω ↦
      (s ×ˢ (Set.univ : Set Ω)).indicator
        (fun q : ℝ≥0 × Ω ↦
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ U m q.2) (fun m ↦ V m q.2) q.1)) p :=
    hjoint.indicator (hs.prod MeasurableSet.univ)
  have hfun : (fun ω ↦ ∫⁻ t : ℝ≥0, s.indicator
      (fun t' ↦ ENNReal.ofReal (altIntensityPath lam (fun m ↦ U m ω) (fun m ↦ V m ω) t')) t
      ∂TauCeti.nnvolume) =
      fun ω ↦ ∫⁻ t : ℝ≥0, (s ×ˢ (Set.univ : Set Ω)).indicator
        (fun q : ℝ≥0 × Ω ↦
          ENNReal.ofReal (altIntensityPath lam (fun m ↦ U m q.2) (fun m ↦ V m q.2) q.1)) (t, ω)
        ∂TauCeti.nnvolume := by
    ext ω
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hfun]
  exact hind_meas.lintegral_prod_left'

/-- On every bounded interval `[0, T]`, `altDirectingMeasure lam u v (Set.Iic T) < ∞`. -/
theorem altDirectingMeasure_Iic_lt_top {lam : ℝ} (hlam : 0 ≤ lam) (u v : ℕ → ℝ≥0) (T : ℝ≥0) :
    altDirectingMeasure lam u v (Set.Iic T) < ∞ := by
  rw [altDirectingMeasure_def, withDensity_apply _ measurableSet_Iic]
  calc ∫⁻ t in Set.Iic T, ENNReal.ofReal (altIntensityPath lam u v t) ∂TauCeti.nnvolume
      ≤ ∫⁻ _ in Set.Iic T, ENNReal.ofReal lam ∂TauCeti.nnvolume := by
        refine setLIntegral_mono' measurableSet_Iic fun t _ ↦ ?_
        exact ENNReal.ofReal_le_ofReal (altIntensityPath_le hlam u v t)
    _ = ENNReal.ofReal lam * TauCeti.nnvolume (Set.Iic T) := by
        rw [setLIntegral_const, mul_comm]
    _ = ENNReal.ofReal lam * (T : ℝ≥0∞) := by simp
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top

private lemma map_nnrealExpMeasure_coe (r : ℝ) :
    (TauCeti.Probability.nnrealExpMeasure r).map NNReal.toReal = expMeasure r := by
  rw [TauCeti.Probability.nnrealExpMeasure_def, Measure.map_map (by fun_prop)
    measurable_real_toNNReal]
  have hae : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) =ᵐ[expMeasure r] id := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    exact Real.coe_toNNReal x hx.le
  have hcomp : NNReal.toReal ∘ Real.toNNReal = fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ) := rfl
  rw [hcomp, Measure.map_congr hae, Measure.map_id]

/-- Almost-sure sample-path right-continuity of `altIntensityPath`: when `U` is an i.i.d. `Exp(k)`
sequence (`0 < k`), almost surely `s ↦ altIntensityPath lam (U · ω) (V · ω) s` is right-continuous
at every `t : ℝ≥0`. -/
theorem ae_continuousWithinAt_altIntensityPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (lam : ℝ) {k : ℝ} (hk : 0 < k) {U V : ℕ → Ω → ℝ≥0}
    (_hU_meas : ∀ n, Measurable (U n)) (hU_indep : iIndepFun U P)
    (hU_law : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure k) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (altIntensityPath lam (fun n ↦ U n ω) (fun n ↦ V n ω)) (Set.Ici t) t := by
  have hpos_each : ∀ n : ℕ, ∀ᵐ ω ∂P, 0 < U n ω := fun n ↦
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hU_law n)).mono fun _ hω ↦
      NNReal.coe_pos.mp hω
  have hpos : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < U n ω := ae_all_iff.mpr hpos_each
  have htop_U : ∀ᵐ ω ∂P, Tendsto (fun n ↦ TauCeti.Probability.arrival U n ω) atTop atTop :=
    TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure (r := ⟨k, hk.le⟩) hU_indep hU_law
  filter_upwards [hpos, htop_U] with ω hω_pos hω_top
  intro t
  refine continuousWithinAt_altIntensityPath lam hω_pos ?_ t
  refine tendsto_atTop_mono (fun n ↦ ?_) hω_top
  rw [TauCeti.Probability.arrival_def, altCycleStart_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ le_self_add

/-- Global Cox realization on `ℝ≥0` for any measurable random measure `Λ₀` that is almost surely
finite on bounded intervals `[0, T]`. -/
theorem exists_global_cox_of_locallyFinite {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Λ₀ : Ω₀ → Measure ℝ≥0} (hΛ₀ : Measurable Λ₀)
    (hfin : ∀ᵐ ω₀ ∂P₀, ∀ T : ℝ≥0, Λ₀ ω₀ (Set.Iic T) < ∞) :
    ∃ (κ : Kernel Ω₀ (Measure ℝ≥0)),
      IsMarkovKernel κ ∧
      IsDirectedPoisson (P₀.compProd κ) Prod.snd Prod.fst Λ₀ ∧
      IsCoxProcess (P₀.compProd κ) Prod.snd (Λ₀ ∘ Prod.fst) := by
  let E : ℕ → Set ℝ≥0 := fun n ↦ Set.Ico (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0)
  have hE_meas : ∀ n, MeasurableSet (E n) := fun _ ↦ measurableSet_Ico
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : ((i + 1 : ℕ) : ℝ≥0) ≤ (j : ℝ≥0) := Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
      exact not_lt_of_ge (hle.trans hxj.1) hxi.2
    · have hle : ((j + 1 : ℕ) : ℝ≥0) ≤ (i : ℝ≥0) := Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)
      exact not_lt_of_ge (hle.trans hxi.1) hxj.2
  have hE_union : ⋃ n, E n = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E]
    exact ⟨⌊x⌋₊, Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ x), by exact_mod_cast Nat.lt_floor_add_one x⟩
  have hE_fin : ∀ᵐ ω₀ ∂P₀, ∀ n : ℕ, Λ₀ ω₀ (E n) < ∞ := by
    filter_upwards [hfin] with ω₀ hω₀ n
    have hsub : E n ⊆ Set.Iic ((n + 1 : ℕ) : ℝ≥0) := fun x hx ↦ Set.mem_Iic.mpr hx.2.le
    exact (measure_mono hsub).trans_lt (hω₀ ((n + 1 : ℕ) : ℝ≥0))
  obtain ⟨κ, hκ, hDP⟩ := isDirectedPoisson_compProd_partition hΛ₀ hE_meas hE_disj hE_union hE_fin
  exact ⟨κ, hκ, hDP, hDP.isCoxProcess⟩

/-- Global constructive realization of the alternating two-state doubly stochastic Poisson process
on a single probability space `(Ω, P)` over all of `ℝ≥0` (without horizon truncation), carrying
i.i.d. `Exp(k)` on-sojourns `U`, independent i.i.d. `G` off-sojourns `V`, a.s. right-continuous
paths `altIntensityPath lam (U · ω) (V · ω)`, and `IsCoxProcess P N (altDirectingMeasure lam U V)`.
-/
theorem exists_global_alternating_dspp {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure ℝ≥0) (U V : ℕ → Ω → ℝ≥0),
      (∀ n, Measurable (U n)) ∧
      iIndepFun U P ∧
      (∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure k) P) ∧
      (∀ n, Measurable (V n)) ∧
      iIndepFun V P ∧
      (∀ n, HasLaw (V n) G P) ∧
      IndepFun (fun ω n ↦ U n ω) (fun ω n ↦ V n ω) P ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        ContinuousWithinAt (altIntensityPath lam (fun n ↦ U n ω) (fun n ↦ V n ω)) (Set.Ici t) t) ∧
      IsCoxProcess P N (fun ω ↦ altDirectingMeasure lam (fun n ↦ U n ω) (fun n ↦ V n ω)) := by
  let μU := TauCeti.Probability.nnrealExpMeasure k
  let _ : IsProbabilityMeasure μU := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
  let P_U := Measure.infinitePi fun _ : ℕ ↦ μU
  let P_V := Measure.infinitePi fun _ : ℕ ↦ G
  let Ω₀ := (ℕ → ℝ≥0) × (ℕ → ℝ≥0)
  let P₀ : Measure Ω₀ := P_U.prod P_V
  let U₀ : ℕ → Ω₀ → ℝ≥0 := fun n ω₀ ↦ ω₀.1 n
  let V₀ : ℕ → Ω₀ → ℝ≥0 := fun n ω₀ ↦ ω₀.2 n
  have hU₀_meas : ∀ n, Measurable (U₀ n) := fun n ↦ (measurable_pi_apply n).comp measurable_fst
  have hV₀_meas : ∀ n, Measurable (V₀ n) := fun n ↦ (measurable_pi_apply n).comp measurable_snd
  let Λ₀ : Ω₀ → Measure ℝ≥0 := fun ω₀ ↦
    altDirectingMeasure lam (fun n ↦ U₀ n ω₀) (fun n ↦ V₀ n ω₀)
  have hΛ₀_meas : Measurable Λ₀ := measurable_altDirectingMeasure lam hU₀_meas hV₀_meas
  have hΛ₀_fin : ∀ᵐ ω₀ ∂P₀, ∀ T : ℝ≥0, Λ₀ ω₀ (Set.Iic T) < ∞ :=
    ae_of_all _ fun _ T ↦ altDirectingMeasure_Iic_lt_top hlam.le _ _ T
  obtain ⟨κ, hκ, _, hCox⟩ := exists_global_cox_of_locallyFinite hΛ₀_meas hΛ₀_fin
  let Ω := Ω₀ × Measure ℝ≥0
  let P : Measure Ω := P₀.compProd κ
  let _ : IsProbabilityMeasure P := hCox.isProbabilityMeasure
  let U : ℕ → Ω → ℝ≥0 := fun n p ↦ U₀ n p.1
  let V : ℕ → Ω → ℝ≥0 := fun n p ↦ V₀ n p.1
  have hmp_fst : MeasurePreserving Prod.fst P P₀ :=
    ⟨measurable_fst, Measure.fst_compProd P₀ κ⟩
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦ (hU₀_meas n).comp measurable_fst
  have hV_meas : ∀ n, Measurable (V n) := fun n ↦ (hV₀_meas n).comp measurable_fst
  have hU_nn : ∀ n, HasLaw (U n) μU P := fun n ↦
    (((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μU) n).comp measurePreserving_fst).comp
      hmp_fst).hasLaw
  have hU_law : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure k) P := fun n ↦ by
    have hmap := (hasLaw_map (P := μU) (X := NNReal.toReal) (by fun_prop)).fun_comp (hU_nn n)
    rwa [map_nnrealExpMeasure_coe k] at hmap
  have hV_law : ∀ n, HasLaw (V n) G P := fun n ↦
    (((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ G) n).comp measurePreserving_snd).comp
      hmp_fst).hasLaw
  have hU_indep : iIndepFun U P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hU_meas]
    have hcomp_U : (fun (p : Ω) (n : ℕ) ↦ U n p) = Prod.fst ∘ Prod.fst := rfl
    rw [hcomp_U, ← Measure.map_map measurable_fst measurable_fst, hmp_fst.map_eq,
      measurePreserving_fst.map_eq]
    exact congrArg Measure.infinitePi (funext fun n ↦ (hU_nn n).map_eq.symm)
  have hV_indep : iIndepFun V P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hV_meas]
    have hcomp_V : (fun (p : Ω) (n : ℕ) ↦ V n p) = Prod.snd ∘ Prod.fst := rfl
    rw [hcomp_V, ← Measure.map_map measurable_snd measurable_fst, hmp_fst.map_eq,
      measurePreserving_snd.map_eq]
    exact congrArg Measure.infinitePi (funext fun n ↦ (hV_law n).map_eq.symm)
  have hUV : IndepFun (fun ω n ↦ U n ω) (fun ω n ↦ V n ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_iff.mpr hU_meas).aemeasurable
      (measurable_pi_iff.mpr hV_meas).aemeasurable]
    have hpair : (fun p : Ω ↦ (fun n ↦ U n p, fun n ↦ V n p)) = Prod.fst := rfl
    have h1 : (fun p : Ω ↦ fun n ↦ U n p) = Prod.fst ∘ Prod.fst := rfl
    have h2 : (fun p : Ω ↦ fun n ↦ V n p) = Prod.snd ∘ Prod.fst := rfl
    rw [hpair, h1, h2, ← Measure.map_map measurable_fst measurable_fst,
      ← Measure.map_map measurable_snd measurable_fst, hmp_fst.map_eq,
      measurePreserving_fst.map_eq, measurePreserving_snd.map_eq]
  have hrc : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ContinuousWithinAt (altIntensityPath lam (fun n ↦ U n ω) (fun n ↦ V n ω)) (Set.Ici t) t :=
    ae_continuousWithinAt_altIntensityPath lam hk hU_meas hU_indep hU_law
  exact ⟨Ω, inferInstance, P, inferInstance, Prod.snd, U, V, hU_meas, hU_indep, hU_law,
    hV_meas, hV_indep, hV_law, hUV, hrc, hCox⟩

/-- Section 4.2 constructive realization: for any `lam > 0`, `k > 0`, and probability measure `G`
on `ℝ≥0`, there exist:
1. A probability space `(Ω₀, P₀)` carrying i.i.d. `Exp(k)` on-sojourns `U` and independent i.i.d.
   `G` off-sojourns `V` whose alternating intensity path `altIntensityPath lam (U · ω) (V · ω)`
   takes values strictly in `{0, lam}`, and for every bounded horizon `[0, T]` a probability space
   `(Ω_T, P_T)` realizing a genuine directed Cox process `ProbabilityTheory.IsCoxProcess P_T N_T
   (fun ω ↦ (Λ_full ω).restrict (Set.Iic T))` whose directing measure `Λ_full` has the exact law
   of `altDirectingMeasure lam (U · ω) (V · ω)`; and
2. A renewal point process `TauCeti.Probability.renewalArrivalMeasure W` on `ℝ≥0` whose i.i.d.
   inter-arrival times `W n = (renewalArrivalMeasure W ω).interarrivalTime n` have law
   `randomFailureLaw lam k G` with Laplace–Stieltjes transform `kingmanLST lam k G θ`. -/
theorem exists_alternating_dspp_and_renewal {lam k : ℝ} (hlam : 0 < lam) (hk : 0 < k)
    (G : Measure ℝ≥0) [IsProbabilityMeasure G] :
    (∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (U V : ℕ → Ω₀ → ℝ≥0),
      (∀ n, Measurable (U n)) ∧
      iIndepFun U P₀ ∧
      (∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure k) P₀) ∧
      (∀ n, Measurable (V n)) ∧
      iIndepFun V P₀ ∧
      (∀ n, HasLaw (V n) G P₀) ∧
      IndepFun (fun ω n ↦ U n ω) (fun ω n ↦ V n ω) P₀ ∧
      (∀ ω t, altIntensityPath lam (fun n ↦ U n ω) (fun n ↦ V n ω) t = 0 ∨
        altIntensityPath lam (fun n ↦ U n ω) (fun n ↦ V n ω) t = lam) ∧
      ∀ T : ℝ≥0, ∃ (Ω_T : Type) (_ : MeasurableSpace Ω_T) (P_T : Measure Ω_T)
        (_ : IsProbabilityMeasure P_T) (N_T Λ_full : Ω_T → Measure ℝ≥0),
        Measurable Λ_full ∧
        (∀ ω, Λ_full ω (Set.Iic T) < ∞) ∧
        P_T.map Λ_full =
          P₀.map (fun ω ↦ altDirectingMeasure lam (fun n ↦ U n ω) (fun n ↦ V n ω)) ∧
        IsCoxProcess P_T N_T (fun ω ↦ (Λ_full ω).restrict (Set.Iic T))) ∧
    (∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (_ : IsProbabilityMeasure P₁)
      (W : ℕ → Ω₁ → ℝ≥0),
      (∀ n, Measurable (W n)) ∧
      iIndepFun W P₁ ∧
      (∀ n, HasLaw (W n) (randomFailureLaw lam k G) P₁) ∧
      (∀ ω n, (TauCeti.Probability.renewalArrivalMeasure W ω).interarrivalTime n = W n ω) ∧
      ∀ θ : ℝ, 0 ≤ θ →
        ∫ ω, Real.exp (-θ * (W 0 ω : ℝ)) ∂P₁ = kingmanLST lam k G θ) := by
  refine ⟨?_, ?_⟩
  · let μU := TauCeti.Probability.nnrealExpMeasure k
    let _ : IsProbabilityMeasure μU := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hk
    let P_U := Measure.infinitePi fun _ : ℕ ↦ μU
    let P_V := Measure.infinitePi fun _ : ℕ ↦ G
    let Ω₀ := (ℕ → ℝ≥0) × (ℕ → ℝ≥0)
    let P₀ : Measure Ω₀ := P_U.prod P_V
    let U : ℕ → Ω₀ → ℝ≥0 := fun n (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ ω.1 n
    let V : ℕ → Ω₀ → ℝ≥0 := fun n (ω : (ℕ → ℝ≥0) × (ℕ → ℝ≥0)) ↦ ω.2 n
    have hU_meas : ∀ n, Measurable (U n) := fun n ↦ (measurable_pi_apply n).comp measurable_fst
    have hV_meas : ∀ n, Measurable (V n) := fun n ↦ (measurable_pi_apply n).comp measurable_snd
    have hU_nn : ∀ n, HasLaw (U n) μU P₀ := fun n ↦
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μU) n).comp measurePreserving_fst).hasLaw
    have hU_law : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure k) P₀ := fun n ↦ by
      have hmap := (hasLaw_map (P := μU) (X := NNReal.toReal) (by fun_prop)).fun_comp (hU_nn n)
      rwa [map_nnrealExpMeasure_coe k] at hmap
    have hV_law : ∀ n, HasLaw (V n) G P₀ := fun n ↦
      ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ G) n).comp measurePreserving_snd).hasLaw
    have hU_indep : iIndepFun U P₀ := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map hU_meas]
      change P₀.map Prod.fst = _
      rw [measurePreserving_fst.map_eq]
      exact congrArg Measure.infinitePi (funext fun n ↦ (hU_nn n).map_eq.symm)
    have hV_indep : iIndepFun V P₀ := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map hV_meas]
      change P₀.map Prod.snd = _
      rw [measurePreserving_snd.map_eq]
      exact congrArg Measure.infinitePi (funext fun n ↦ (hV_law n).map_eq.symm)
    have hUV : IndepFun (fun ω n ↦ U n ω) (fun ω n ↦ V n ω) P₀ :=
      indepFun_prod measurable_id measurable_id
    refine ⟨Ω₀, inferInstance, P₀, inferInstance, U, V, hU_meas, hU_indep, hU_law,
      hV_meas, hV_indep, hV_law, hUV,
      fun ω t ↦ altIntensityPath_mem_zero_or_lam lam _ _ t, fun T ↦ ?_⟩
    let Λ_full : Ω₀ → Measure ℝ≥0 := fun ω ↦
      altDirectingMeasure lam (fun n ↦ U n ω) (fun n ↦ V n ω)
    let Λ_base : Ω₀ → Measure ℝ≥0 := fun ω ↦ (Λ_full ω).restrict (Set.Iic T)
    have hΛ_full_meas : Measurable Λ_full :=
      measurable_altDirectingMeasure lam hU_meas hV_meas
    have hΛ_meas : Measurable Λ_base :=
      (Measure.measurable_restrict_const measurableSet_Iic).comp hΛ_full_meas
    have hfin : ∀ᵐ ω ∂P₀, Λ_base ω Set.univ < ∞ := by
      refine ae_of_all _ fun ω ↦ ?_
      dsimp only [Λ_base, Λ_full]
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact altDirectingMeasure_Iic_lt_top hlam.le _ _ T
    let P_T := P₀.compProd ((Kernel.finitePoisson ℝ≥0).comap Λ_base hΛ_meas)
    have hcox : IsCoxProcess P_T Prod.snd
        (fun p : Ω₀ × Measure ℝ≥0 ↦ ((Λ_full ∘ Prod.fst) p).restrict (Set.Iic T)) :=
      isCoxProcess_compProd_finitePoisson hΛ_meas hfin
    have hmap_Λ : P_T.map (Λ_full ∘ Prod.fst) = P₀.map Λ_full := by
      rw [← Measure.map_map hΛ_full_meas measurable_fst]
      congr 1
      exact Measure.fst_compProd P₀ ((Kernel.finitePoisson ℝ≥0).comap Λ_base hΛ_meas)
    exact ⟨Ω₀ × Measure ℝ≥0, inferInstance, P_T, hcox.isProbabilityMeasure,
      Prod.snd, Λ_full ∘ Prod.fst,
      hΛ_full_meas.comp measurable_fst,
      fun p ↦ altDirectingMeasure_Iic_lt_top hlam.le _ _ T,
      hmap_Λ, hcox⟩
  · let F := randomFailureLaw lam k G
    let _ : IsProbabilityMeasure F := isProbabilityMeasure_randomFailureLaw hlam hk G
    let Ω₁ := ℕ → ℝ≥0
    let P₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℕ ↦ F
    let W : ℕ → Ω₁ → ℝ≥0 := fun n ω ↦ ω n
    have hW_meas : ∀ n, Measurable (W n) := fun n ↦ measurable_pi_apply n
    have hW_law : ∀ n, HasLaw (W n) F P₁ := fun n ↦
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ F) n).hasLaw
    have hW_indep : iIndepFun W P₁ := by
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map hW_meas]
      change P₁.map id = _
      rw [Measure.map_id]
      exact congrArg Measure.infinitePi (funext fun n ↦ (hW_law n).map_eq.symm)
    refine ⟨Ω₁, inferInstance, P₁, inferInstance, W, hW_meas, hW_indep, hW_law,
      fun ω n ↦ TauCeti.Probability.interarrivalTime_renewalArrivalMeasure W ω n,
      fun θ hθ ↦ ?_⟩
    rw [← integral_map (f := fun z : ℝ≥0 ↦ Real.exp (-θ * (z : ℝ)))
      (hW_meas 0).aemeasurable (by fun_prop), (hW_law 0).map_eq]
    exact integral_exp_randomFailureLaw hlam hk hθ

end AlternatingIntensity

end Papers.arxiv_2409_18362

end

end

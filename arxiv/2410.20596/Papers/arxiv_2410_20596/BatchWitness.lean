module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu Xin Cheng, Raul Astudillo, Thomas
   Desautels, Yisong Yue, "Practical Bayesian Algorithm Execution via Posterior Sampling",
   arXiv:2410.20596 (v1), https://arxiv.org/abs/2410.20596v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_20596.Counterexamples
public import Papers.arxiv_2410_20596.Defs
public import Papers.arxiv_2410_20596.Witnesses

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Non-Degenerate Two-Point Batch PS-BAX Witness

This module constructs a non-degenerate two-point Gaussian process superlevel-set witness
instantiating `IsBatchPSBAXExecution` (`q = 2`) with genuine conditionally i.i.d. posterior sampling
from *Practical Bayesian Algorithm Execution via Posterior Sampling* (`arXiv:2410.20596v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20596.twoPointBatchSample`,
  `Papers.arxiv_2410_20596.twoPointBatchQuery`,
  `Papers.arxiv_2410_20596.twoPointBatchNoise`,
  `Papers.arxiv_2410_20596.twoPointBatchObs`: batch (`q = 2`) conditional posterior draws,
  greedy posterior-standard-deviation queries, noiseless innovations, and evaluations on
  `TwoPointSampleSpace`.
* `Papers.arxiv_2410_20596.twoPointBatchSample_zero`,
  `Papers.arxiv_2410_20596.twoPointBatchNoise_apply`,
  `Papers.arxiv_2410_20596.twoPointBatchObs_eq`: round-0 evaluation, noise, and observation
  identities.
* `Papers.arxiv_2410_20596.isBatchPSBAXExecution_twoPoint`,
  `Papers.arxiv_2410_20596.exists_nondegenerate_batch_psBax_witness`: non-degenerate batch
  PS-BAX satisfiability witness on `Fin 2` with a full-rank Gaussian process prior, conditionally
  i.i.d. posterior sampling, and positive probability of multi-element candidate sets `{0, 1}`.

## Source correspondence

* `appendix.tex` (`Appendix C`):
  `isBatchPSBAXExecution_twoPoint`, `exists_nondegenerate_batch_psBax_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_20596

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Conditional batch state and step helpers (`q = 2`) -/

private structure TwoPointBatchState where
  m : MeasurableSpace TwoPointSampleSpace
  hm : m ≤ MeasurableSpace.pi
  obs : TwoPointSampleSpace → Finset (Fin 2)
  obs_meas : Measurable[m] obs
  val : TwoPointSampleSpace → Fin 2 → ℝ
  val_meas : Measurable[m] val
  val_eq : ∀ ω pt, pt ∈ obs ω → val ω pt = twoPointFunc ω pt

private noncomputable def twoPointBatchStepSample (st : TwoPointBatchState) (n : ℕ)
    (i : Fin 2) (ω : TwoPointSampleSpace) (pt : Fin 2) : ℝ :=
  if pt ∈ st.obs ω then st.val ω pt else ω (Sum.inr (2 * n + i.1, pt))

private lemma measurable_twoPointBatchStepSample_of_le (st : TwoPointBatchState) (n : ℕ)
    (i : Fin 2) {mTarget : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi }}
    (hm : st.m ≤ mTarget.1)
    (hcoord : ∀ pt : Fin 2, Measurable[mTarget.1]
      (fun ω : TwoPointSampleSpace ↦ ω (Sum.inr (2 * n + i.1, pt)))) :
    Measurable[mTarget.1] (twoPointBatchStepSample st n i) := by
  rw [@measurable_pi_iff _ _ _ mTarget.1]
  intro pt
  have hobs_m : Measurable[mTarget.1] st.obs := st.obs_meas.mono hm le_rfl
  have hmem : MeasurableSet[mTarget.1] {ω | pt ∈ st.obs ω} :=
    hobs_m (MeasurableSet.of_discrete (s := {S : Finset (Fin 2) | pt ∈ S}))
  have hval : Measurable[mTarget.1] fun ω ↦ st.val ω pt :=
    (measurable_pi_apply pt).comp (st.val_meas.mono hm le_rfl)
  exact Measurable.ite hmem hval (hcoord pt)

private lemma measurable_twoPointBatchStepSample (st : TwoPointBatchState) (n : ℕ) (i : Fin 2) :
    Measurable (twoPointBatchStepSample st n i) :=
  measurable_twoPointBatchStepSample_of_le st n i (mTarget := ⟨MeasurableSpace.pi, le_rfl⟩)
    st.hm fun pt ↦ measurable_pi_apply (Sum.inr (2 * n + i.1, pt))

private noncomputable def twoPointBatchStepCand (st : TwoPointBatchState) (n : ℕ)
    (ω : TwoPointSampleSpace) : Set (Fin 2) :=
  ⋃ i : Fin 2, superlevelSet 0 (twoPointBatchStepSample st n i ω)

private lemma measurableSet_twoPointBatchStepCand_of_le (st : TwoPointBatchState) (n : ℕ)
    {mTarget : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi }}
    (hm0 : Measurable[mTarget.1] (twoPointBatchStepSample st n 0))
    (hm1 : Measurable[mTarget.1] (twoPointBatchStepSample st n 1)) (pt : Fin 2) :
    MeasurableSet[mTarget.1] {ω | pt ∈ twoPointBatchStepCand st n ω} := by
  have heq : {ω | pt ∈ twoPointBatchStepCand st n ω} =
      (fun ω ↦ twoPointBatchStepSample st n 0 ω pt) ⁻¹' Ioi 0 ∪
        (fun ω ↦ twoPointBatchStepSample st n 1 ω pt) ⁻¹' Ioi 0 := by
    ext ω
    simp only [twoPointBatchStepCand, mem_iUnion, mem_superlevelSet, mem_union, mem_preimage,
      mem_Ioi, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi⟩
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) i with rfl | rfl
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h0 | h1)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  rw [heq]
  exact (((measurable_pi_apply pt).comp hm0) measurableSet_Ioi).union
    (((measurable_pi_apply pt).comp hm1) measurableSet_Ioi)

private noncomputable def twoPointBatchStepQ0 (st : TwoPointBatchState) (n : ℕ) :
    TwoPointSampleSpace → Fin 2 :=
  selectMaxStdTwoPoint st.m (twoPointBatchStepCand st n)

private lemma measurable_twoPointBatchStepQ0 (st : TwoPointBatchState) (n : ℕ) :
    Measurable (twoPointBatchStepQ0 st n) :=
  measurable_selectMaxStdTwoPoint_of_le (m := ⟨st.m, st.hm⟩)
    (mTarget := ⟨MeasurableSpace.pi, le_rfl⟩) st.hm
    (measurableSet_twoPointBatchStepCand_of_le st n
      (measurable_twoPointBatchStepSample st n 0) (measurable_twoPointBatchStepSample st n 1) 0)
    (measurableSet_twoPointBatchStepCand_of_le st n
      (measurable_twoPointBatchStepSample st n 0) (measurable_twoPointBatchStepSample st n 1) 1)

private noncomputable def twoPointBatchStepY0 (st : TwoPointBatchState) (n : ℕ)
    (ω : TwoPointSampleSpace) : ℝ :=
  twoPointFunc ω (twoPointBatchStepQ0 st n ω) + 0

private lemma measurable_twoPointBatchStepY0 (st : TwoPointBatchState) (n : ℕ) :
    Measurable (twoPointBatchStepY0 st n) := by
  rw [show twoPointBatchStepY0 st n = fun ω ↦ twoPointFunc ω (twoPointBatchStepQ0 st n ω) from
    funext fun _ ↦ add_zero _]
  exact measurable_twoPointEvalAt (measurable_twoPointBatchStepQ0 st n)

private noncomputable def twoPointBatchStepM1 (st : TwoPointBatchState) (n : ℕ) :
    { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
  ⟨st.m ⊔ MeasurableSpace.comap
      (fun ω ↦ (twoPointBatchStepQ0 st n ω, twoPointBatchStepY0 st n ω)) inferInstance,
    sup_le st.hm ((measurable_twoPointBatchStepQ0 st n).prodMk
      (measurable_twoPointBatchStepY0 st n)).comap_le⟩

private noncomputable def twoPointBatchStepQ1 (st : TwoPointBatchState) (n : ℕ) :
    TwoPointSampleSpace → Fin 2 :=
  selectMaxStdTwoPoint (twoPointBatchStepM1 st n).1 (twoPointBatchStepCand st n)

private lemma measurable_twoPointBatchStepQ1 (st : TwoPointBatchState) (n : ℕ) :
    Measurable (twoPointBatchStepQ1 st n) :=
  measurable_selectMaxStdTwoPoint_of_le (m := twoPointBatchStepM1 st n)
    (mTarget := ⟨MeasurableSpace.pi, le_rfl⟩) (twoPointBatchStepM1 st n).2
    (measurableSet_twoPointBatchStepCand_of_le st n
      (measurable_twoPointBatchStepSample st n 0) (measurable_twoPointBatchStepSample st n 1) 0)
    (measurableSet_twoPointBatchStepCand_of_le st n
      (measurable_twoPointBatchStepSample st n 0) (measurable_twoPointBatchStepSample st n 1) 1)

private noncomputable def twoPointBatchStepY1 (st : TwoPointBatchState) (n : ℕ)
    (ω : TwoPointSampleSpace) : ℝ :=
  twoPointFunc ω (twoPointBatchStepQ1 st n ω) + 0

private lemma measurable_twoPointBatchStepY1 (st : TwoPointBatchState) (n : ℕ) :
    Measurable (twoPointBatchStepY1 st n) := by
  rw [show twoPointBatchStepY1 st n = fun ω ↦ twoPointFunc ω (twoPointBatchStepQ1 st n ω) from
    funext fun _ ↦ add_zero _]
  exact measurable_twoPointEvalAt (measurable_twoPointBatchStepQ1 st n)

private noncomputable def twoPointBatchState : ℕ → TwoPointBatchState
  | 0 =>
    { m := ⊥, hm := bot_le, obs := fun _ ↦ ∅, obs_meas := measurable_const,
      val := fun _ _ ↦ 0, val_meas := measurable_const,
      val_eq := fun _ _ h ↦ absurd h (Finset.notMem_empty _) }
  | n + 1 =>
    let st := twoPointBatchState n
    let q0 := twoPointBatchStepQ0 st n
    let y0 := twoPointBatchStepY0 st n
    let q1 := twoPointBatchStepQ1 st n
    let y1 := twoPointBatchStepY1 st n
    let qP : Fin 2 → TwoPointSampleSpace → Fin 2 := Fin.cons q0 (fun _ ↦ q1)
    let yP : Fin 2 → TwoPointSampleSpace → ℝ := Fin.cons y0 (fun _ ↦ y1)
    let mNext : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
      ⟨st.m ⊔ ⨆ r : Fin 2, MeasurableSpace.comap (fun ω ↦ (qP r ω, yP r ω)) inferInstance,
        sup_le st.hm (iSup_le fun r ↦ by
          rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) r with rfl | rfl
          exacts [((measurable_twoPointBatchStepQ0 st n).prodMk
              (measurable_twoPointBatchStepY0 st n)).comap_le,
            ((measurable_twoPointBatchStepQ1 st n).prodMk
              (measurable_twoPointBatchStepY1 st n)).comap_le])⟩
    have hm_pair (r : Fin 2) :
        Measurable[mNext.1] (fun ω ↦ (qP r ω, yP r ω)) :=
      measurable_iff_comap_le.mpr
        ((le_iSup (fun k : Fin 2 ↦
          MeasurableSpace.comap (fun ω ↦ (qP k ω, yP k ω)) inferInstance) r).trans le_sup_right)
    have hq0_m : Measurable[mNext.1] q0 := measurable_fst.comp (hm_pair 0)
    have hy0_m : Measurable[mNext.1] y0 := measurable_snd.comp (hm_pair 0)
    have hq1_m : Measurable[mNext.1] q1 := measurable_fst.comp (hm_pair 1)
    have hy1_m : Measurable[mNext.1] y1 := measurable_snd.comp (hm_pair 1)
    { m := mNext.1
      hm := mNext.2
      obs := fun ω ↦ insert (q1 ω) (insert (q0 ω) (st.obs ω))
      obs_meas := by
        have h1 : Measurable[mNext.1] fun ω ↦ insert (q0 ω) (st.obs ω) :=
          (measurable_of_countable (f := fun p : Fin 2 × Finset (Fin 2) ↦ insert p.1 p.2)).comp
            (hq0_m.prodMk (st.obs_meas.mono le_sup_left le_rfl))
        exact
          (measurable_of_countable (f := fun p : Fin 2 × Finset (Fin 2) ↦ insert p.1 p.2)).comp
            (hq1_m.prodMk h1)
      val := fun ω pt ↦ if pt = q1 ω then y1 ω else if pt = q0 ω then y0 ω else st.val ω pt
      val_meas := by
        rw [@measurable_pi_iff _ _ _ mNext.1]
        intro pt
        have heq1 : MeasurableSet[mNext.1] {ω | pt = q1 ω} := by
          rw [show {ω | pt = q1 ω} = q1 ⁻¹' {pt} by ext ω; simp [eq_comm]]
          exact hq1_m (measurableSet_singleton pt)
        have heq0 : MeasurableSet[mNext.1] {ω | pt = q0 ω} := by
          rw [show {ω | pt = q0 ω} = q0 ⁻¹' {pt} by ext ω; simp [eq_comm]]
          exact hq0_m (measurableSet_singleton pt)
        exact Measurable.ite heq1 hy1_m
          (Measurable.ite heq0 hy0_m
            ((measurable_pi_apply pt).comp (st.val_meas.mono le_sup_left le_rfl)))
      val_eq := fun ω pt hmem ↦ by
        rcases Finset.mem_insert.mp hmem with rfl | hmem0
        · simp [y1, twoPointBatchStepY1, q1]
        · rcases Finset.mem_insert.mp hmem0 with rfl | hprev
          · split_ifs with h1 h2
            · rw [h1]; simp [y1, twoPointBatchStepY1, q1]
            · simp [y0, twoPointBatchStepY0, q0]
            · exact absurd rfl h2
          · split_ifs with h1 h0
            · rw [h1]; simp [y1, twoPointBatchStepY1, q1]
            · rw [h0]; simp [y0, twoPointBatchStepY0, q0]
            · exact st.val_eq ω pt hprev }

/-! ### 2. Public batch (`q = 2`) process definitions and filtration identities -/

/-- Conditional batch posterior sample process (`q = 2`) on `TwoPointSampleSpace`: matches
observed values at previously queried inputs and draws independent standard normals elsewhere. -/
noncomputable def twoPointBatchSample (n : ℕ) (i : Fin 2) :
    TwoPointSampleSpace → Fin 2 → ℝ :=
  twoPointBatchStepSample (twoPointBatchState n) n i

/-- At round `0` (prior to any observations), `twoPointBatchSample` draws fresh independent
standard normal coordinates. -/
@[simp]
theorem twoPointBatchSample_zero (i : Fin 2) (ω : TwoPointSampleSpace) (pt : Fin 2) :
    twoPointBatchSample 0 i ω pt = ω (Sum.inr (i.1, pt)) := by
  simp [twoPointBatchSample, twoPointBatchStepSample, twoPointBatchState]

/-- Greedy batch query selection (`q = 2`) on `Fin 2`. -/
noncomputable def twoPointBatchQuery (n : ℕ) : Fin 2 → TwoPointSampleSpace → Fin 2 :=
  Fin.cons (twoPointBatchStepQ0 (twoPointBatchState n) n)
    (fun _ ↦ twoPointBatchStepQ1 (twoPointBatchState n) n)

/-- Noiseless batch innovation sequence (`v = 0`) on `TwoPointSampleSpace`. -/
def twoPointBatchNoise (_n : ℕ) (_j : Fin 2) (_ω : TwoPointSampleSpace) : ℝ := 0

/-- Pointwise evaluation identity for `twoPointBatchNoise`. -/
@[simp]
theorem twoPointBatchNoise_apply (n : ℕ) (j : Fin 2) (ω : TwoPointSampleSpace) :
    twoPointBatchNoise n j ω = 0 := by rfl

/-- Batch evaluation sequence (`q = 2`) on `Fin 2`. -/
noncomputable def twoPointBatchObs (n : ℕ) : Fin 2 → TwoPointSampleSpace → ℝ :=
  Fin.cons (twoPointBatchStepY0 (twoPointBatchState n) n)
    (fun _ ↦ twoPointBatchStepY1 (twoPointBatchState n) n)

private lemma twoPointBatchStep_y0_eq (n : ℕ) (ω : TwoPointSampleSpace) :
    twoPointBatchStepY0 (twoPointBatchState n) n ω =
      twoPointFunc ω (twoPointBatchStepQ0 (twoPointBatchState n) n ω) :=
  add_zero _

private lemma twoPointBatchStep_y1_eq (n : ℕ) (ω : TwoPointSampleSpace) :
    twoPointBatchStepY1 (twoPointBatchState n) n ω =
      twoPointFunc ω (twoPointBatchStepQ1 (twoPointBatchState n) n ω) :=
  add_zero _

/-- `twoPointBatchObs` evaluates `twoPointFunc` at `twoPointBatchQuery`. -/
theorem twoPointBatchObs_eq (n : ℕ) (j : Fin 2) (ω : TwoPointSampleSpace) :
    twoPointBatchObs n j ω = twoPointFunc ω (twoPointBatchQuery n j ω) := by
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) j with rfl | rfl
  · exact twoPointBatchStep_y0_eq n ω
  · exact twoPointBatchStep_y1_eq n ω

private lemma measurable_twoPointBatchSample (n : ℕ) (i : Fin 2) :
    Measurable (twoPointBatchSample n i) :=
  measurable_twoPointBatchStepSample (twoPointBatchState n) n i

private lemma measurable_twoPointBatchQuery (n : ℕ) (j : Fin 2) :
    Measurable (twoPointBatchQuery n j) := by
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl
  · exact measurable_twoPointBatchStepQ0 (twoPointBatchState n) n
  · exact measurable_twoPointBatchStepQ1 (twoPointBatchState n) n

private lemma measurable_twoPointBatchNoise (_n : ℕ) (_j : Fin 2) :
    Measurable (twoPointBatchNoise _n _j) :=
  measurable_const

private lemma measurable_twoPointBatchObs (n : ℕ) (j : Fin 2) :
    Measurable (twoPointBatchObs n j) := by
  rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl
  · exact measurable_twoPointBatchStepY0 (twoPointBatchState n) n
  · exact measurable_twoPointBatchStepY1 (twoPointBatchState n) n

private lemma twoPointBatchState_m_eq_dataFiltration (n : ℕ) :
    (twoPointBatchState n).m =
      batchDataFiltration ⟨⊥, bot_le⟩ twoPointBatchQuery measurable_twoPointBatchQuery
        twoPointBatchObs measurable_twoPointBatchObs n := by
  induction n with
  | zero => rw [batchDataFiltration_zero]; rfl
  | succ n ih =>
    rw [batchDataFiltration_succ]
    change (twoPointBatchState n).m ⊔ _ = _
    rw [ih]
    rfl

private lemma twoPointBatchStepM1_eq (n : ℕ) :
    (twoPointBatchStepM1 (twoPointBatchState n) n).1 =
      batchDataFiltration ⟨⊥, bot_le⟩ twoPointBatchQuery measurable_twoPointBatchQuery
          twoPointBatchObs measurable_twoPointBatchObs n ⊔
        ⨆ (r : Fin 2) (_ : r < (1 : Fin 2)),
          MeasurableSpace.comap
            (fun ω ↦ (twoPointBatchQuery n r ω, twoPointBatchObs n r ω)) inferInstance := by
  rw [← twoPointBatchState_m_eq_dataFiltration n]
  change (twoPointBatchState n).m ⊔ _ = (twoPointBatchState n).m ⊔ _
  congr 1
  refine le_antisymm ?_ (iSup₂_le fun r hr ↦ ?_)
  · exact le_iSup₂_of_le (0 : Fin 2) (by decide) le_rfl
  · have hr0 : r = 0 := Fin.ext (Nat.lt_one_iff.mp hr)
    subst hr0; exact le_rfl

private lemma measurable_twoPointEvalAt_of_le
    {mTarget : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi }}
    {q : TwoPointSampleSpace → Fin 2} (hq : Measurable[mTarget.1] q)
    (hf : Measurable[mTarget.1] twoPointFunc) :
    Measurable[mTarget.1] (fun ω ↦ twoPointFunc ω (q ω)) := by
  have heq : (fun ω ↦ twoPointFunc ω (q ω)) =
      fun ω ↦ if q ω = 0 then twoPointFunc ω 0 else twoPointFunc ω 1 := by
    ext ω
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (q ω) with h | h <;> simp [h]
  rw [heq]
  exact Measurable.ite (hq (measurableSet_singleton 0))
    ((measurable_pi_apply 0).comp hf) ((measurable_pi_apply 1).comp hf)

private lemma batchHistFiltration_twoPoint_le_univ (n : ℕ) :
    batchHistFiltration ⟨⊥, bot_le⟩ twoPointBatchSample measurable_twoPointBatchSample
        twoPointBatchQuery measurable_twoPointBatchQuery
        twoPointBatchObs measurable_twoPointBatchObs n ≤
      coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords Finset.univ {k | k < 2 * n}) := by
  induction n with
  | zero => rw [batchHistFiltration_zero]; exact bot_le
  | succ n ih =>
    rw [batchHistFiltration_succ]
    let K₁ : Set ℕ := {k | k < 2 * (n + 1)}
    let m₁ : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
      ⟨coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords Finset.univ K₁), coordSpace_le _⟩
    have hprev_le :
        batchHistFiltration ⟨⊥, bot_le⟩ twoPointBatchSample measurable_twoPointBatchSample
            twoPointBatchQuery measurable_twoPointBatchQuery
            twoPointBatchObs measurable_twoPointBatchObs n ≤ m₁.1 :=
      ih.trans (coordSpace_mono (twoPointCoords_mono Subset.rfl fun _ hk ↦
        Nat.lt_trans hk (by omega)))
    have hst_le : (twoPointBatchState n).m ≤ m₁.1 :=
      (twoPointBatchState_m_eq_dataFiltration n).trans_le
        ((batchDataFiltration_le_batchHistFiltration ⟨⊥, bot_le⟩ twoPointBatchSample
          measurable_twoPointBatchSample twoPointBatchQuery measurable_twoPointBatchQuery
          twoPointBatchObs measurable_twoPointBatchObs n).trans hprev_le)
    have hfS_m (i : Fin 2) : Measurable[m₁.1] (twoPointBatchSample n i) :=
      measurable_twoPointBatchStepSample_of_le (twoPointBatchState n) n i hst_le fun pt ↦
        measurable_coord_of_mem (mem_twoPointCoords_inr
          (show 2 * n + i.1 ∈ K₁ by have := i.2; dsimp only [K₁, mem_ofPred_eq]; omega) pt)
    have hc0 := measurableSet_twoPointBatchStepCand_of_le (twoPointBatchState n) n
      (hfS_m 0) (hfS_m 1) 0
    have hc1 := measurableSet_twoPointBatchStepCand_of_le (twoPointBatchState n) n
      (hfS_m 0) (hfS_m 1) 1
    have hq0_m : Measurable[m₁.1] (twoPointBatchStepQ0 (twoPointBatchState n) n) :=
      measurable_selectMaxStdTwoPoint_of_le
        (m := ⟨(twoPointBatchState n).m, (twoPointBatchState n).hm⟩) hst_le hc0 hc1
    have hf_m : Measurable[m₁.1] twoPointFunc := measurable_twoPointFunc_coordSpace K₁
    have hy0_m : Measurable[m₁.1] (twoPointBatchStepY0 (twoPointBatchState n) n) := by
      rw [show twoPointBatchStepY0 (twoPointBatchState n) n =
          fun ω ↦ twoPointFunc ω (twoPointBatchStepQ0 (twoPointBatchState n) n ω) from
        funext fun _ ↦ add_zero _]
      exact measurable_twoPointEvalAt_of_le hq0_m hf_m
    have hm1_le : (twoPointBatchStepM1 (twoPointBatchState n) n).1 ≤ m₁.1 :=
      sup_le hst_le (hq0_m.prodMk hy0_m).comap_le
    have hq1_m : Measurable[m₁.1] (twoPointBatchStepQ1 (twoPointBatchState n) n) :=
      measurable_selectMaxStdTwoPoint_of_le (m := twoPointBatchStepM1 (twoPointBatchState n) n)
        hm1_le hc0 hc1
    have hy1_m : Measurable[m₁.1] (twoPointBatchStepY1 (twoPointBatchState n) n) := by
      rw [show twoPointBatchStepY1 (twoPointBatchState n) n =
          fun ω ↦ twoPointFunc ω (twoPointBatchStepQ1 (twoPointBatchState n) n ω) from
        funext fun _ ↦ add_zero _]
      exact measurable_twoPointEvalAt_of_le hq1_m hf_m
    refine sup_le (sup_le hprev_le (iSup_le fun i ↦ (hfS_m i).comap_le)) (iSup_le fun r ↦ ?_)
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) r with rfl | rfl
    · exact (hq0_m.prodMk hy0_m).comap_le
    · exact (hq1_m.prodMk hy1_m).comap_le

/-! ### 3. Coordinate masking and conditional posterior law for `q = 2` -/

private def twoPointBatchMask (S : Finset (Fin 2)) (n : ℕ) (ω : TwoPointSampleSpace) :
    TwoPointSampleSpace
  | Sum.inl pt => if pt ∈ S then ω (Sum.inl pt) else 0
  | Sum.inr (k, pt) => if k < 2 * n then ω (Sum.inr (k, pt)) else 0

private lemma measurable_twoPointBatchMask (S : Finset (Fin 2)) (n : ℕ) :
    Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S {k | k < 2 * n})]
      (twoPointBatchMask S n) := by
  rw [@measurable_pi_iff _ _ _
    (coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S {k | k < 2 * n}))]
  intro idx
  rcases idx with pt | ⟨k, pt⟩
  · by_cases hpt : pt ∈ S
    · simpa [twoPointBatchMask, hpt] using measurable_coord_of_mem (mem_twoPointCoords_inl hpt)
    · simp [twoPointBatchMask, hpt]
  · by_cases hk : k < 2 * n
    · simpa [twoPointBatchMask, hk] using measurable_coord_of_mem (mem_twoPointCoords_inr hk pt)
    · simp [twoPointBatchMask, hk]

private lemma twoPointBatchMask_idem_le (S : Finset (Fin 2)) {k n : ℕ} (hkn : k ≤ n)
    (ω : TwoPointSampleSpace) :
    twoPointBatchMask S k (twoPointBatchMask S n ω) = twoPointBatchMask S k ω := by
  ext idx
  rcases idx with pt | ⟨j, pt⟩
  · by_cases hpt : pt ∈ S <;> simp [twoPointBatchMask, hpt]
  · by_cases hj : j < 2 * k
    · simp [twoPointBatchMask, hj, lt_of_lt_of_le hj (Nat.mul_le_mul_left 2 hkn)]
    · simp [twoPointBatchMask, hj]

private lemma twoPointBatchMask_hist_invariants (S : Finset (Fin 2)) (n : ℕ) :
    (∀ ω, (twoPointBatchState n).obs ω ⊆ S ↔
      (twoPointBatchState n).obs (twoPointBatchMask S n ω) ⊆ S) ∧
    (∀ A : Set TwoPointSampleSpace,
      MeasurableSet[batchHistFiltration ⟨⊥, bot_le⟩ twoPointBatchSample
        measurable_twoPointBatchSample twoPointBatchQuery measurable_twoPointBatchQuery
        twoPointBatchObs measurable_twoPointBatchObs n] A →
      ∀ ω, (twoPointBatchState n).obs ω ⊆ S → (ω ∈ A ↔ twoPointBatchMask S n ω ∈ A)) := by
  let FHist := batchHistFiltration ⟨⊥, bot_le⟩ twoPointBatchSample
    measurable_twoPointBatchSample twoPointBatchQuery measurable_twoPointBatchQuery
    twoPointBatchObs measurable_twoPointBatchObs
  induction n with
  | zero =>
    refine ⟨fun _ ↦ by simp [twoPointBatchState], fun A hA _ _ ↦ ?_⟩
    rw [batchHistFiltration_zero] at hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl <;> simp
  | succ n ih =>
    rcases ih with ⟨ih_obs, ih_meas⟩
    let st := twoPointBatchState n
    let q0 := twoPointBatchStepQ0 st n
    let y0 := twoPointBatchStepY0 st n
    let q1 := twoPointBatchStepQ1 st n
    let y1 := twoPointBatchStepY1 st n
    have hm_le_Hn : st.m ≤ FHist n := by
      change (twoPointBatchState n).m ≤ FHist n
      rw [twoPointBatchState_m_eq_dataFiltration]
      exact batchDataFiltration_le_batchHistFiltration ⟨⊥, bot_le⟩ twoPointBatchSample
        measurable_twoPointBatchSample twoPointBatchQuery measurable_twoPointBatchQuery
        twoPointBatchObs measurable_twoPointBatchObs n
    have hStep0 : ∀ ω, st.obs ω ⊆ S →
        let ω' := twoPointBatchMask S (n + 1) ω
        st.obs ω = st.obs ω' ∧
        (∀ i : Fin 2, twoPointBatchSample n i ω = twoPointBatchSample n i ω') ∧
        q0 ω = q0 ω' := by
      intro ω hSub ω'
      have hidem := twoPointBatchMask_idem_le S (Nat.le_succ n) ω
      have hSub' : st.obs ω' ⊆ S := by rw [ih_obs ω', hidem, ← ih_obs ω]; exact hSub
      have hA_iff : ∀ A : Set TwoPointSampleSpace, MeasurableSet[FHist n] A → (ω ∈ A ↔ ω' ∈ A) :=
        fun A hA ↦ by rw [ih_meas A hA ω hSub, ← hidem, ← ih_meas A hA ω' hSub']
      have hobs_eq := eq_of_measurable_of_mem_iff (st.obs_meas.mono hm_le_Hn le_rfl) hA_iff
      have hval_eq : st.val ω = st.val ω' := by
        ext pt
        exact eq_of_measurable_of_mem_iff
          (((measurable_pi_apply pt).comp st.val_meas).mono hm_le_Hn le_rfl) hA_iff
      have hfS_eq (i : Fin 2) : twoPointBatchSample n i ω = twoPointBatchSample n i ω' := by
        ext pt
        have hc : ω' (Sum.inr (2 * n + i.1, pt)) = ω (Sum.inr (2 * n + i.1, pt)) := by
          have hlt : 2 * n + i.1 < 2 * (n + 1) := by omega
          simp [ω', twoPointBatchMask, hlt]
        simp [twoPointBatchSample, twoPointBatchStepSample, st, hobs_eq, hval_eq, hc]
      have hcand_eq : twoPointBatchStepCand st n ω = twoPointBatchStepCand st n ω' := by
        simp only [twoPointBatchStepCand]
        exact iUnion_congr fun i ↦ by
          have hi := hfS_eq i
          change superlevelSet 0 (twoPointBatchSample n i ω) =
            superlevelSet 0 (twoPointBatchSample n i ω')
          rw [hi]
      have hstd_eq (pt : Fin 2) :
          postStd twoPointPriorMeasure st.m twoPointFunc pt ω =
          postStd twoPointPriorMeasure st.m twoPointFunc pt ω' :=
        eq_of_measurable_of_mem_iff
          ((measurable_postStd_twoPoint st.m pt).mono hm_le_Hn le_rfl) hA_iff
      have hq0_eq : q0 ω = q0 ω' :=
        selectMaxStdTwoPoint_congr hcand_eq (hstd_eq 0) (hstd_eq 1)
      exact ⟨hobs_eq, hfS_eq, hq0_eq⟩
    have hy0_eq_of_mem : ∀ ω, st.obs ω ⊆ S → q0 ω ∈ S →
        y0 ω = y0 (twoPointBatchMask S (n + 1) ω) := by
      intro ω hSub hq0S
      obtain ⟨_, _, hq0_eq⟩ := hStep0 ω hSub
      change twoPointFunc ω (q0 ω) + 0 =
        twoPointFunc (twoPointBatchMask S (n + 1) ω) (q0 (twoPointBatchMask S (n + 1) ω)) + 0
      rw [← hq0_eq]
      simp [twoPointFunc_apply, twoPointBatchMask, hq0S]
    have hm1_iff : ∀ A : Set TwoPointSampleSpace,
        MeasurableSet[(twoPointBatchStepM1 st n).1] A →
        ∀ ω, st.obs ω ⊆ S → q0 ω ∈ S →
        (ω ∈ A ↔ twoPointBatchMask S (n + 1) ω ∈ A) := by
      let mInv1 : { s : MeasurableSpace TwoPointSampleSpace // s = s } :=
        ⟨{ MeasurableSet' A := ∀ ω, st.obs ω ⊆ S → q0 ω ∈ S →
             (ω ∈ A ↔ twoPointBatchMask S (n + 1) ω ∈ A)
           measurableSet_empty := fun _ _ _ ↦ Iff.rfl
           measurableSet_compl := fun _ hA ω h1 h2 ↦ not_congr (hA ω h1 h2)
           measurableSet_iUnion := fun _ hf ω h1 h2 ↦ by
             simp only [mem_iUnion]; exact exists_congr fun i ↦ hf i ω h1 h2 }, rfl⟩
      have hle : (twoPointBatchStepM1 st n).1 ≤ mInv1.1 := by
        refine sup_le ?_ ?_
        · intro A hA ω hSub _
          have hA_H : MeasurableSet[FHist n] A := hm_le_Hn A hA
          have hidem := twoPointBatchMask_idem_le S (Nat.le_succ n) ω
          have hSub' : st.obs (twoPointBatchMask S (n + 1) ω) ⊆ S := by
            rw [ih_obs _, hidem, ← ih_obs ω]; exact hSub
          rw [ih_meas A hA_H ω hSub, ← hidem, ← ih_meas A hA_H _ hSub']
        · rintro _ ⟨T, _, rfl⟩ ω hSub hq0S
          obtain ⟨_, _, hq0_eq⟩ := hStep0 ω hSub
          have hy0_eq := hy0_eq_of_mem ω hSub hq0S
          change (q0 ω, y0 ω) ∈ T ↔
            (q0 (twoPointBatchMask S (n + 1) ω), y0 (twoPointBatchMask S (n + 1) ω)) ∈ T
          rw [hq0_eq, hy0_eq]
      exact fun A hA ↦ hle A hA
    have hq1_eq_of_mem : ∀ ω, st.obs ω ⊆ S → q0 ω ∈ S →
        q1 ω = q1 (twoPointBatchMask S (n + 1) ω) := by
      intro ω hSub hq0S
      obtain ⟨_, hfS_eq, _⟩ := hStep0 ω hSub
      have hcand_eq : twoPointBatchStepCand st n ω =
          twoPointBatchStepCand st n (twoPointBatchMask S (n + 1) ω) := by
        simp only [twoPointBatchStepCand]
        exact iUnion_congr fun i ↦ by
          have hi := hfS_eq i
          change superlevelSet 0 (twoPointBatchSample n i ω) =
            superlevelSet 0 (twoPointBatchSample n i (twoPointBatchMask S (n + 1) ω))
          rw [hi]
      have hstd1_eq (pt : Fin 2) :
          postStd twoPointPriorMeasure (twoPointBatchStepM1 st n).1 twoPointFunc pt ω =
          postStd twoPointPriorMeasure (twoPointBatchStepM1 st n).1 twoPointFunc pt
            (twoPointBatchMask S (n + 1) ω) :=
        eq_of_measurable_of_mem_iff (measurable_postStd_twoPoint (twoPointBatchStepM1 st n).1 pt)
          fun A hA ↦ hm1_iff A hA ω hSub hq0S
      exact selectMaxStdTwoPoint_congr hcand_eq (hstd1_eq 0) (hstd1_eq 1)
    have hObsIff : ∀ ω, (twoPointBatchState (n + 1)).obs ω ⊆ S ↔
        (twoPointBatchState (n + 1)).obs (twoPointBatchMask S (n + 1) ω) ⊆ S := by
      intro ω
      let ω' := twoPointBatchMask S (n + 1) ω
      have hidem := twoPointBatchMask_idem_le S (Nat.le_succ n) ω
      have hSub_iff : st.obs ω ⊆ S ↔ st.obs ω' ⊆ S := by
        rw [ih_obs ω, ← hidem, ← ih_obs ω']
      change insert (q1 ω) (insert (q0 ω) (st.obs ω)) ⊆ S ↔
        insert (q1 ω') (insert (q0 ω') (st.obs ω')) ⊆ S
      rw [Finset.insert_subset_iff, Finset.insert_subset_iff,
        Finset.insert_subset_iff, Finset.insert_subset_iff]
      refine ⟨fun ⟨hq1S, hq0S, hSub⟩ ↦ ?_, fun ⟨hq1S', hq0S', hSub'⟩ ↦ ?_⟩
      · obtain ⟨_, _, hq0_eq⟩ := hStep0 ω hSub
        have hq1_eq := hq1_eq_of_mem ω hSub hq0S
        exact ⟨hq1_eq ▸ hq1S, hq0_eq ▸ hq0S, hSub_iff.mp hSub⟩
      · have hSub := hSub_iff.mpr hSub'
        obtain ⟨_, _, hq0_eq⟩ := hStep0 ω hSub
        have hq0S : q0 ω ∈ S := hq0_eq.symm ▸ hq0S'
        have hq1_eq := hq1_eq_of_mem ω hSub hq0S
        exact ⟨hq1_eq.symm ▸ hq1S', hq0S, hSub⟩
    refine ⟨hObsIff, ?_⟩
    let mInv : { s : MeasurableSpace TwoPointSampleSpace // s = s } :=
      ⟨{ MeasurableSet' A := ∀ ω, (twoPointBatchState (n + 1)).obs ω ⊆ S →
           (ω ∈ A ↔ twoPointBatchMask S (n + 1) ω ∈ A)
         measurableSet_empty := fun _ _ ↦ Iff.rfl
         measurableSet_compl := fun _ hA ω hSub ↦ not_congr (hA ω hSub)
         measurableSet_iUnion := fun _ hf ω hSub ↦ by
           simp only [mem_iUnion]; exact exists_congr fun i ↦ hf i ω hSub }, rfl⟩
    suffices hle : FHist (n + 1) ≤ mInv.1 from fun A hA ↦ hle A hA
    rw [batchHistFiltration_succ]
    refine sup_le (sup_le ?_ (iSup_le fun i ↦ ?_)) (iSup_le fun r ↦ ?_)
    · intro A hA ω hSub1
      have hSub : st.obs ω ⊆ S :=
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans hSub1
      have hSub' : st.obs (twoPointBatchMask S (n + 1) ω) ⊆ S :=
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans
          ((hObsIff ω).mp hSub1)
      have hidem := twoPointBatchMask_idem_le S (Nat.le_succ n) ω
      rw [ih_meas A hA ω hSub, ← hidem, ← ih_meas A hA (twoPointBatchMask S (n + 1) ω) hSub']
    · rintro _ ⟨T, _, rfl⟩ ω hSub1
      have hSub : st.obs ω ⊆ S :=
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans hSub1
      obtain ⟨_, hfS_eq, _⟩ := hStep0 ω hSub
      simp only [mem_preimage, hfS_eq i]
    · rintro _ ⟨T, _, rfl⟩ ω hSub1
      have hSub : st.obs ω ⊆ S :=
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)).trans hSub1
      have hq1S : q1 ω ∈ S := hSub1 (Finset.mem_insert_self _ _)
      have hq0S : q0 ω ∈ S :=
        hSub1 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      obtain ⟨_, _, hq0_eq⟩ := hStep0 ω hSub
      have hy0_eq := hy0_eq_of_mem ω hSub hq0S
      have hq1_eq := hq1_eq_of_mem ω hSub hq0S
      have hy1_eq : y1 ω = y1 (twoPointBatchMask S (n + 1) ω) := by
        change twoPointFunc ω (q1 ω) + 0 =
          twoPointFunc (twoPointBatchMask S (n + 1) ω) (q1 (twoPointBatchMask S (n + 1) ω)) + 0
        rw [← hq1_eq]
        simp [twoPointFunc_apply, twoPointBatchMask, hq1S]
      rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) r with rfl | rfl
      · change (q0 ω, y0 ω) ∈ T ↔ (q0 _, y0 _) ∈ T
        rw [hq0_eq, hy0_eq]
      · change (q1 ω, y1 ω) ∈ T ↔ (q1 _, y1 _) ∈ T
        rw [hq1_eq, hy1_eq]

private noncomputable def twoPointBatchPostLawProb (n : ℕ) (B : Set (Fin 2 → ℝ))
    (ω : TwoPointSampleSpace) : ℝ :=
  ∫ z : Fin 2 → ℝ,
    B.indicator (1 : (Fin 2 → ℝ) → ℝ)
      (fun pt ↦ if pt ∈ (twoPointBatchState n).obs ω then (twoPointBatchState n).val ω pt else z pt)
    ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)

private lemma stronglyMeasurable_twoPointBatchPostLawProb (n : ℕ) {B : Set (Fin 2 → ℝ)}
    (hB : MeasurableSet B) :
    StronglyMeasurable[(twoPointBatchState n).m] (twoPointBatchPostLawProb n B) := by
  let K : (Finset (Fin 2) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → ℝ := fun p ↦
    B.indicator (1 : (Fin 2 → ℝ) → ℝ) (fun pt ↦ if pt ∈ p.1.1 then p.1.2 pt else p.2 pt)
  have hK_meas : Measurable K := by
    refine (measurable_const.indicator hB).comp (Measurable.of_eval fun pt ↦ ?_)
    have hmem : MeasurableSet
        {p : (Finset (Fin 2) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | pt ∈ p.1.1} :=
      (measurable_fst.comp measurable_fst)
        (MeasurableSet.of_discrete (s := {S : Finset (Fin 2) | pt ∈ S}))
    exact Measurable.ite hmem
      ((measurable_pi_apply pt).comp (measurable_snd.comp measurable_fst))
      ((measurable_pi_apply pt).comp measurable_snd)
  exact hK_meas.stronglyMeasurable.integral_prod_right'.comp_measurable
    ((twoPointBatchState n).obs_meas.prodMk (twoPointBatchState n).val_meas)

private lemma integrable_twoPointBatchPostLawProb (n : ℕ) {B : Set (Fin 2 → ℝ)}
    (hB : MeasurableSet B) :
    Integrable (twoPointBatchPostLawProb n B) twoPointPriorMeasure := by
  refine Integrable.of_bound
    ((stronglyMeasurable_twoPointBatchPostLawProb n hB).mono
      (twoPointBatchState n).hm).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hnorm (z : Fin 2 → ℝ) :
      ‖B.indicator (1 : (Fin 2 → ℝ) → ℝ)
        (fun pt ↦ if pt ∈ (twoPointBatchState n).obs ω then
          (twoPointBatchState n).val ω pt else z pt)‖ ≤ 1 := by
    by_cases hz : (fun pt ↦
        if pt ∈ (twoPointBatchState n).obs ω then
          (twoPointBatchState n).val ω pt else z pt) ∈ B <;>
      simp [hz]
  dsimp only [twoPointBatchPostLawProb]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ hnorm)).trans (by simp)

/-! ### 4. Batch PS-BAX (`q = 2`) execution and non-degeneracy witness -/

/-- Concrete batch PS-BAX (`q = 2`) execution theorem on `Fin 2`. -/
theorem isBatchPSBAXExecution_twoPoint :
    IsBatchPSBAXExecution twoPointPriorMeasure 2 twoPointFunc (superlevelSet 0) ⟨⊥, bot_le⟩
      twoPointBatchSample twoPointBatchQuery twoPointBatchNoise 0 twoPointBatchObs where
  prior_gp := isGaussianProcess_twoPointFunc
  f_meas := measurable_twoPointFunc
  O_meas := measurableSet_superlevelSet_eq 0
  fSampleBatch_meas := measurable_twoPointBatchSample
  x_meas := measurable_twoPointBatchQuery
  ε_meas := measurable_twoPointBatchNoise
  y_meas := measurable_twoPointBatchObs
  obs_eq := fun n j ω ↦ (twoPointBatchObs_eq n j ω).trans (add_zero _).symm
  noise_law _ _ := ⟨measurable_const.aemeasurable, by
    change Measure.map (fun _ ↦ (0 : ℝ)) twoPointPriorMeasure = gaussianReal 0 0
    rw [gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]⟩
  noise_indep_past n := by
    have hle : (⨆ j : Fin 2, MeasurableSpace.comap (twoPointBatchNoise n j) inferInstance) ≤ ⊥ :=
      iSup_le fun j ↦ (measurable_const : Measurable[⊥] (twoPointBatchNoise n j)).comap_le
    exact indep_of_indep_of_le_left (indep_bot_left _) hle
  noise_indep_coords n := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S s _
    by_cases h0 : ∀ i ∈ S, (0 : ℝ) ∈ s i
    · have hpre : ∀ i ∈ S, (fun ω ↦ twoPointBatchNoise n i ω) ⁻¹' s i = Set.univ :=
        fun i hi ↦ by ext ω; simp [h0 i hi]
      have hinter : (⋂ i ∈ S, (fun ω ↦ twoPointBatchNoise n i ω) ⁻¹' s i) = Set.univ := by
        ext ω
        simp only [mem_iInter, mem_preimage, twoPointBatchNoise_apply, mem_univ, iff_true]
        exact h0
      rw [hinter, measure_univ]
      exact (Finset.prod_eq_one fun i hi ↦ by rw [hpre i hi, measure_univ]).symm
    · push Not at h0
      rcases h0 with ⟨i₀, hi₀, hnot⟩
      have hpre0 : (fun ω ↦ twoPointBatchNoise n i₀ ω) ⁻¹' s i₀ = ∅ := by
        ext ω; simp [hnot]
      have hinter : (⋂ i ∈ S, (fun ω ↦ twoPointBatchNoise n i ω) ⁻¹' s i) = ∅ :=
        Set.eq_empty_of_subset_empty fun ω hω ↦ by
          have := (Set.mem_iInter₂.mp hω) i₀ hi₀
          simp [hnot] at this
      rw [hinter, measure_empty]
      exact (Finset.prod_eq_zero hi₀ (by rw [hpre0, measure_empty])).symm
  posterior_sample n i B hB := by
    rw [condProb_def, condProb_def]
    let FData := batchDataFiltration ⟨⊥, bot_le⟩ twoPointBatchQuery measurable_twoPointBatchQuery
      twoPointBatchObs measurable_twoPointBatchObs
    let FHist := batchHistFiltration ⟨⊥, bot_le⟩ twoPointBatchSample
      measurable_twoPointBatchSample twoPointBatchQuery measurable_twoPointBatchQuery
      twoPointBatchObs measurable_twoPointBatchObs
    let mSibling : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
      ⟨⨆ (i' : Fin 2) (_ : i' ≠ i),
          MeasurableSpace.comap (twoPointBatchSample n i') inferInstance,
        iSup₂_le fun i' _ ↦ (measurable_twoPointBatchSample n i').comap_le⟩
    let mCond : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
      ⟨FHist n ⊔ MeasurableSpace.comap twoPointFunc inferInstance ⊔ mSibling.1,
        sup_le (sup_le (FHist.le n) measurable_twoPointFunc.comap_le) mSibling.2⟩
    have hmData_eq : (twoPointBatchState n).m = FData n := twoPointBatchState_m_eq_dataFiltration n
    have hmData_le_Hist : FData n ≤ FHist n :=
      batchDataFiltration_le_batchHistFiltration ⟨⊥, bot_le⟩ twoPointBatchSample
        measurable_twoPointBatchSample twoPointBatchQuery measurable_twoPointBatchQuery
        twoPointBatchObs measurable_twoPointBatchObs n
    have hmData_le_Cond : FData n ≤ mCond.1 :=
      hmData_le_Hist.trans (le_sup_left.trans le_sup_left)
    have hPL_int := integrable_twoPointBatchPostLawProb n hB
    have hPL_sm_data : StronglyMeasurable[FData n] (twoPointBatchPostLawProb n B) :=
      hmData_eq ▸ stronglyMeasurable_twoPointBatchPostLawProb n hB
    have hPL_sm_cond : StronglyMeasurable[mCond.1] (twoPointBatchPostLawProb n B) :=
      hPL_sm_data.mono hmData_le_Cond
    let K_hist : Set ℕ := {k | k < 2 * n} ∪ {k | ∃ i' : Fin 2, i' ≠ i ∧ k = 2 * n + i'.1}
    have hfresh : 2 * n + i.1 ∉ K_hist := by
      rintro (hlt | ⟨i', hne, hEq⟩)
      · exact Nat.not_lt.mpr (Nat.le_add_right _ _) hlt
      · exact hne (Fin.ext (Nat.add_left_cancel hEq).symm)
    let C_univ : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
      ⟨coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords Finset.univ K_hist), coordSpace_le _⟩
    have hmCond_le_C : mCond.1 ≤ C_univ.1 := by
      refine sup_le (sup_le ?_ ?_) ?_
      · exact (batchHistFiltration_twoPoint_le_univ n).trans
          (coordSpace_mono (twoPointCoords_mono Subset.rfl fun _ hk ↦ Or.inl hk))
      · exact (measurable_twoPointFunc_coordSpace K_hist).comap_le
      · refine iSup₂_le fun i' hi' ↦ Measurable.comap_le ?_
        have hst_C : (twoPointBatchState n).m ≤ C_univ.1 :=
          (hmData_eq.trans_le hmData_le_Hist).trans
            ((batchHistFiltration_twoPoint_le_univ n).trans
              (coordSpace_mono (twoPointCoords_mono Subset.rfl fun _ hk ↦ Or.inl hk)))
        exact measurable_twoPointBatchStepSample_of_le (twoPointBatchState n) n i' hst_C fun pt ↦
          measurable_coord_of_mem (mem_twoPointCoords_inr (Or.inr ⟨i', hi', rfl⟩) pt)
    have hfS_cond : twoPointBatchPostLawProb n B =ᵐ[twoPointPriorMeasure]
        twoPointPriorMeasure[(twoPointBatchSample n i ⁻¹' B).indicator 1 | mCond.1] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq mCond.2
        ((integrable_const (1 : ℝ)).indicator (hB.preimage (measurable_twoPointBatchSample n i)))
        (fun _ _ _ ↦ hPL_int.integrableOn) (fun A hA _ ↦ ?_) hPL_sm_cond.aestronglyMeasurable
      have hA_c := hmCond_le_C A hA
      have hm_le_c := (hmData_eq.trans_le hmData_le_Cond).trans hmCond_le_C
      have ho_c := (twoPointBatchState n).obs_meas.mono hm_le_c le_rfl
      have hv_c := (twoPointBatchState n).val_meas.mono hm_le_c le_rfl
      refine (setIntegral_twoPointHybrid_eq Finset.univ hfresh hB hA_c ho_c hv_c).symm.trans ?_
      refine setIntegral_congr_ae (mCond.2 A hA) (Filter.Eventually.of_forall fun ω _ ↦ ?_)
      have hfS_eq : (fun pt ↦ if pt ∈ (twoPointBatchState n).obs ω then
          (twoPointBatchState n).val ω pt else
          ω (twoPointHybridIdx Finset.univ (2 * n + i.1) pt)) =
          twoPointBatchSample n i ω := by
        ext pt; simp [twoPointBatchSample, twoPointBatchStepSample]
      rw [hfS_eq]; rfl
    have hf_cond : twoPointBatchPostLawProb n B =ᵐ[twoPointPriorMeasure]
        twoPointPriorMeasure[(twoPointFunc ⁻¹' B).indicator 1 | FData n] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (FData.le n)
        ((integrable_const (1 : ℝ)).indicator (hB.preimage measurable_twoPointFunc))
        (fun _ _ _ ↦ hPL_int.integrableOn) (fun A hA _ ↦ ?_) hPL_sm_data.aestronglyMeasurable
      have hA_meas : MeasurableSet A := FData.le n A hA
      let E (S : Finset (Fin 2)) : Set TwoPointSampleSpace :=
        A ∩ {ω | (twoPointBatchState n).obs ω = S}
      have hE_meas (S : Finset (Fin 2)) : MeasurableSet (E S) :=
        hA_meas.inter (((twoPointBatchState n).obs_meas.mono (twoPointBatchState n).hm le_rfl)
          (measurableSet_singleton S))
      have hE_disj : Pairwise fun S T : Finset (Fin 2) ↦ Disjoint (E S) (E T) := fun _ _ hST ↦
        Set.disjoint_left.mpr fun _ hS hT ↦ hST (hS.2.symm.trans hT.2)
      have hE_union : (⋃ S : Finset (Fin 2), E S) = A := by ext ω; simp [E]
      simp only [Pi.one_def]
      rw [← hE_union,
        integral_iUnion_fintype hE_meas hE_disj (fun _ ↦ hPL_int.integrableOn),
        integral_iUnion_fintype hE_meas hE_disj (fun _ ↦
          ((integrable_const (1 : ℝ)).indicator
            (hB.preimage measurable_twoPointFunc)).integrableOn)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rcases twoPointBatchMask_hist_invariants S n with ⟨hObsIff, hMeasIff⟩
      have hES_hist : MeasurableSet[FHist n] (E S) :=
        (hmData_le_Hist A hA).inter
          (hmData_le_Hist _ (hmData_eq ▸
            (twoPointBatchState n).obs_meas (measurableSet_singleton S)))
      have hES_pre : E S = twoPointBatchMask S n ⁻¹' E S := by
        ext ω
        exact ⟨fun hω ↦ (hMeasIff (E S) hES_hist ω hω.2.le).mp hω, fun hω' ↦
          (hMeasIff (E S) hES_hist ω ((hObsIff ω).mpr hω'.2.le)).mpr hω'⟩
      have hES_c :
          MeasurableSet[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S {k | k < 2 * n})]
            (E S) :=
        hES_pre ▸ measurable_twoPointBatchMask S n (hE_meas S)
      let oMask (ω : TwoPointSampleSpace) := (twoPointBatchState n).obs (twoPointBatchMask S n ω)
      let vMask (ω : TwoPointSampleSpace) := (twoPointBatchState n).val (twoPointBatchMask S n ω)
      have ho_c :
          Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S {k | k < 2 * n})] oMask :=
        ((twoPointBatchState n).obs_meas.mono (twoPointBatchState n).hm le_rfl).comp
          (measurable_twoPointBatchMask S n)
      have hv_c :
          Measurable[coordSpace (Fin 2 ⊕ (ℕ × Fin 2)) (twoPointCoords S {k | k < 2 * n})] vMask :=
        ((twoPointBatchState n).val_meas.mono (twoPointBatchState n).hm le_rfl).comp
          (measurable_twoPointBatchMask S n)
      have hStep := (setIntegral_twoPointHybrid_eq S (show 2 * n + i.1 ∉ {k | k < 2 * n} by
        simp) hB hES_c ho_c hv_c).symm
      have hOV_eq (ω : TwoPointSampleSpace) (hω : ω ∈ E S) :
          (twoPointBatchState n).obs ω = oMask ω ∧ (twoPointBatchState n).val ω = vMask ω := by
        have hiff : ∀ C : Set TwoPointSampleSpace, MeasurableSet[FHist n] C →
            (ω ∈ C ↔ twoPointBatchMask S n ω ∈ C) := fun C hC ↦ hMeasIff C hC ω hω.2.le
        refine ⟨eq_of_measurable_of_mem_iff
          ((twoPointBatchState n).obs_meas.mono (hmData_eq.trans_le hmData_le_Hist) le_rfl)
          hiff, ?_⟩
        ext pt
        exact eq_of_measurable_of_mem_iff
          (((measurable_pi_apply pt).comp (twoPointBatchState n).val_meas).mono
            (hmData_eq.trans_le hmData_le_Hist) le_rfl) hiff
      have hLHS_c : ∫ ω in E S, twoPointBatchPostLawProb n B ω ∂twoPointPriorMeasure =
          ∫ ω in E S,
            (∫ z : Fin 2 → ℝ,
              B.indicator (1 : (Fin 2 → ℝ) → ℝ)
                (fun pt ↦ if pt ∈ oMask ω then vMask ω pt else z pt)
              ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1))
            ∂twoPointPriorMeasure := by
        refine setIntegral_congr_ae (hE_meas S) (Filter.Eventually.of_forall fun ω hω ↦ ?_)
        rcases hOV_eq ω hω with ⟨ho_eq, hv_eq⟩
        simp only [twoPointBatchPostLawProb, ho_eq, hv_eq]
      have hRHS_c : ∫ ω in E S,
            B.indicator (1 : (Fin 2 → ℝ) → ℝ)
              (fun pt ↦ if pt ∈ oMask ω then vMask ω pt else
                ω (twoPointHybridIdx S (2 * n + i.1) pt))
            ∂twoPointPriorMeasure =
          ∫ ω in E S, (twoPointFunc ⁻¹' B).indicator 1 ω ∂twoPointPriorMeasure := by
        refine setIntegral_congr_ae (hE_meas S) (Filter.Eventually.of_forall fun ω hω ↦ ?_)
        rcases hOV_eq ω hω with ⟨ho_eq, hv_eq⟩
        have hfn : (fun pt ↦ if pt ∈ oMask ω then vMask ω pt else
            ω (twoPointHybridIdx S (2 * n + i.1) pt)) = twoPointFunc ω := by
          ext pt
          rw [← ho_eq, ← hv_eq, hω.2]
          by_cases hpt : pt ∈ S
          · simp [hpt, (twoPointBatchState n).val_eq ω pt (hω.2.symm ▸ hpt)]
          · simp [hpt]
        rw [hfn]; rfl
      exact hLHS_c.trans (hStep.trans hRHS_c)
    exact hfS_cond.symm.trans hf_cond
  x_adapted n j := by
    let FData := batchDataFiltration ⟨⊥, bot_le⟩ twoPointBatchQuery measurable_twoPointBatchQuery
      twoPointBatchObs measurable_twoPointBatchObs
    let mCand : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
      ⟨⨆ i : Fin 2, MeasurableSpace.comap (twoPointBatchSample n i) inferInstance,
        iSup_le fun i ↦ (measurable_twoPointBatchSample n i).comap_le⟩
    let mPrev : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
      ⟨⨆ (r : Fin 2) (_ : r < j),
          MeasurableSpace.comap
            (fun ω ↦ (twoPointBatchQuery n r ω, twoPointBatchObs n r ω)) inferInstance,
        iSup₂_le fun r _ ↦ ((measurable_twoPointBatchQuery n r).prodMk
          (measurable_twoPointBatchObs n r)).comap_le⟩
    let mTarget : { s : MeasurableSpace TwoPointSampleSpace // s ≤ MeasurableSpace.pi } :=
      ⟨FData n ⊔ mCand.1 ⊔ mPrev.1, sup_le (sup_le (FData.le n) mCand.2) mPrev.2⟩
    have hfS_m (i : Fin 2) : Measurable[mTarget.1] (twoPointBatchSample n i) :=
      measurable_iff_comap_le.mpr
        (((le_iSup (fun k ↦ MeasurableSpace.comap (twoPointBatchSample n k) inferInstance)
          i).trans le_sup_right).trans le_sup_left)
    have hc0 := measurableSet_twoPointBatchStepCand_of_le (twoPointBatchState n) n
      (hfS_m 0) (hfS_m 1) 0
    have hc1 := measurableSet_twoPointBatchStepCand_of_le (twoPointBatchState n) n
      (hfS_m 0) (hfS_m 1) 1
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl
    · have hm0 : (twoPointBatchState n).m ≤ mTarget.1 :=
        (twoPointBatchState_m_eq_dataFiltration n).trans_le (le_sup_left.trans le_sup_left)
      exact measurable_selectMaxStdTwoPoint_of_le
        (m := ⟨(twoPointBatchState n).m, (twoPointBatchState n).hm⟩) (mTarget := mTarget)
        hm0 hc0 hc1
    · have hm1 : (twoPointBatchStepM1 (twoPointBatchState n) n).1 ≤ mTarget.1 := by
        rw [twoPointBatchStepM1_eq n]
        exact sup_le (le_sup_left.trans le_sup_left) le_sup_right
      exact measurable_selectMaxStdTwoPoint_of_le
        (m := twoPointBatchStepM1 (twoPointBatchState n) n) (mTarget := mTarget)
        hm1 hc0 hc1
  x_mem_of_nonempty n ω hne j := by
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl
    · change twoPointBatchStepQ0 (twoPointBatchState n) n ω ∈ _
      exact selectMaxStdTwoPoint_mem _
        (twoPointBatchStepCand (twoPointBatchState n) n) ω hne
    · change twoPointBatchStepQ1 (twoPointBatchState n) n ω ∈ _
      exact selectMaxStdTwoPoint_mem _
        (twoPointBatchStepCand (twoPointBatchState n) n) ω hne
  greedy_max_std n j ω := by
    dsimp only
    intro x' hx'
    rcases (by decide : ∀ k : Fin 2, k = 0 ∨ k = 1) j with rfl | rfl
    · have hm0 :
          batchDataFiltration ⟨⊥, bot_le⟩ twoPointBatchQuery measurable_twoPointBatchQuery
              twoPointBatchObs measurable_twoPointBatchObs n ⊔
            ⨆ (r : Fin 2) (_ : r < (0 : Fin 2)),
              MeasurableSpace.comap
                (fun ω' ↦ (twoPointBatchQuery n r ω', twoPointBatchObs n r ω')) inferInstance =
          (twoPointBatchState n).m := by
        rw [← twoPointBatchState_m_eq_dataFiltration n]
        simp
      change postStd twoPointPriorMeasure _ twoPointFunc x' ω ≤
        postStd twoPointPriorMeasure _ twoPointFunc
          (twoPointBatchStepQ0 (twoPointBatchState n) n ω) ω
      rw [hm0]
      exact selectMaxStdTwoPoint_max_std (twoPointBatchState n).m
        (twoPointBatchStepCand (twoPointBatchState n) n) ω hx'
    · change postStd twoPointPriorMeasure _ twoPointFunc x' ω ≤
        postStd twoPointPriorMeasure _ twoPointFunc
          (twoPointBatchStepQ1 (twoPointBatchState n) n ω) ω
      rw [← twoPointBatchStepM1_eq n]
      exact selectMaxStdTwoPoint_max_std (twoPointBatchStepM1 (twoPointBatchState n) n).1
        (twoPointBatchStepCand (twoPointBatchState n) n) ω hx'

/-- Non-degenerate batch PS-BAX (`q = 2`) satisfiability witness on `Fin 2` with a full-rank
Gaussian process prior, conditionally i.i.d. posterior sampling, and positive probability of
multi-element candidate sets `{0, 1}`. -/
theorem exists_nondegenerate_batch_psBax_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (f : Ω → Fin 2 → ℝ) (O : (Fin 2 → ℝ) → Set (Fin 2))
      (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
      (fSampleBatch : ℕ → Fin 2 → Ω → Fin 2 → ℝ)
      (xBatch : ℕ → Fin 2 → Ω → Fin 2) (εBatch : ℕ → Fin 2 → Ω → ℝ)
      (v : ℝ≥0) (yBatch : ℕ → Fin 2 → Ω → ℝ),
      IsComplementIndependent O ∧
      IsGaussianProcess (fun pt ω ↦ f ω pt) P ∧
      (∀ pt : Fin 2, HasLaw (fun ω ↦ f ω pt) (gaussianReal 0 1) P) ∧
      0 < P.real {ω | (⋃ i : Fin 2, O (fSampleBatch 0 i ω)) = univ} ∧
      IsBatchPSBAXExecution P 2 f O D0 fSampleBatch xBatch εBatch v yBatch := by
  refine ⟨TwoPointSampleSpace, inferInstance, twoPointPriorMeasure, inferInstance,
    twoPointFunc, superlevelSet 0, ⟨⊥, bot_le⟩,
    twoPointBatchSample, twoPointBatchQuery, twoPointBatchNoise, 0, twoPointBatchObs,
    isComplementIndependent_superlevelSet 0, isGaussianProcess_twoPointFunc,
    hasLaw_twoPointFunc, ?_, isBatchPSBAXExecution_twoPoint⟩
  let proj : Fin 2 → Fin 2 ⊕ (ℕ × Fin 2) := fun pt ↦ Sum.inr (0, pt)
  let subEv : Set TwoPointSampleSpace :=
    (fun ω pt ↦ ω (proj pt)) ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Ioi 0)
  have hsub : subEv ⊆ {ω | (⋃ i : Fin 2, superlevelSet 0 (twoPointBatchSample 0 i ω)) = univ} := by
    intro ω hω; ext pt
    simp only [mem_iUnion, mem_superlevelSet, mem_univ, iff_true]
    exact ⟨0, by simpa [twoPointBatchSample_zero, proj] using hω pt trivial⟩
  have hlaw : twoPointPriorMeasure.map (fun ω pt ↦ ω (proj pt)) =
      Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    rw [twoPointPriorMeasure_def, ← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ by cases h; rfl
  have hIoi : (gaussianReal 0 1) (Ioi (0 : ℝ)) = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_measureReal (measure_ne_top _ _), gaussianReal_zero_one_half.2.1]
  have hsub_prob : twoPointPriorMeasure subEv = ENNReal.ofReal (1 / 4) := by
    rw [← Measure.map_apply (Measurable.of_eval fun pt ↦ measurable_pi_apply (proj pt))
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi),
      hlaw, Measure.pi_pi, Fin.prod_univ_two, hIoi, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hsub_real : twoPointPriorMeasure.real subEv = 1 / 4 := by
    rw [measureReal_def, hsub_prob, ENNReal.toReal_ofReal (by norm_num)]
  have hle := measureReal_mono hsub (measure_ne_top twoPointPriorMeasure _)
  linarith

end Papers.arxiv_2410_20596

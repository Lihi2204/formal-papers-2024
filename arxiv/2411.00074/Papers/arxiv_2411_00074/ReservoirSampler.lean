module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamine Diop, Marc Plantevit, Arnaud Soulet,
   "RPS: A Generic Reservoir Patterns Sampler", arXiv:2411.00074 (v1),
   https://arxiv.org/abs/2411.00074. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00074.ReservoirTransition
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Repaired RPS Reservoir Sampler and Soundness Theorems

Formalizes the repaired multi-batch reservoir pattern sampler `rpsStepOpt`, `rpsPrefix`, and
`rpsRun` (`tex/myalgo.tex`, `tex/contribution.tex:76-130`), proves the exact telescoping product
identity (`telescoping_step1_prod`), exact single-slot marginals (`rpsPrefix_slot_marginal`),
Property 3 (`prop_step1_soundness`, `prop:Step1Soundness`), Property 5 (`prop_soundness` and
`prop_soundness_eq_targetPatternProb`, `prop:Soundness`), the single-step and stream-level
insertion expectation and pattern-selection complexity bounds (`tex/analysis.tex:56-61`),
intended-domain non-vacuity witnesses (`prop_soundness_damped_seq_example`,
`prop_soundness_weighted_example`), and Section 5 online-classification binarization and
average-accuracy definitions (`tex/experiments.tex:142, 153-154`). All declarations use standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2411_00074.rpsStepOpt`, `Papers.arxiv_2411_00074.rpsPrefix`,
  `Papers.arxiv_2411_00074.rpsRun` — repaired multi-batch RPS reservoir Markov chain.
* `Papers.arxiv_2411_00074.telescoping_step1_prod`,
  `Papers.arxiv_2411_00074.rpsPrefix_slot_marginal` — SWTP telescoping identity and exact
  prefix slot marginals.
* `Papers.arxiv_2411_00074.prop_step1_soundness` — Property 3 (`prop:Step1Soundness`).
* `Papers.arxiv_2411_00074.prop_soundness`,
  `Papers.arxiv_2411_00074.prop_soundness_eq_targetPatternProb` — Property 5 (`prop:Soundness`,
  using the corrected denominator from `tex/analysis.tex:49`).
* `Papers.arxiv_2411_00074.binomialCountPMF_expected_insertions`,
  `Papers.arxiv_2411_00074.binomialCountPMF_pos_prob_le`,
  `Papers.arxiv_2411_00074.expectedPostInitInsertions`,
  `Papers.arxiv_2411_00074.expectedPostInitAcceptedBatches`,
  `Papers.arxiv_2411_00074.expectedPostInitInsertions_landmark_const`,
  `Papers.arxiv_2411_00074.expectedAlg1SelectOps`,
  `Papers.arxiv_2411_00074.expectedMultiSelectOps` — single-step and stream-level insertion
  expectations, pattern-selection costs, and sharp equal-weight landmark harmonic bounds.
* `Papers.arxiv_2411_00074.binarizeFeature`, `Papers.arxiv_2411_00074.binarizeLabeledInstance`,
  `Papers.arxiv_2411_00074.avgAccuracy` — Section 5 feature binarization and average accuracy.

## Source correspondence

* `tex/myalgo.tex:17-45`, `tex/contribution.tex:76-130` — repaired multi-batch reservoir chain.
* `tex/analysis.tex:8-21, 39-61` — Property 3 (`prop:Step1Soundness`), Property 5
  (`prop:Soundness`), and insertion / pattern-selection complexity bounds.
* `tex/experiments.tex:142, 153-154` — sequence binarization and `AvgAcc`.

## Formalization Notes

* `tex/analysis.tex:41` (`prop:Soundness`) prints $\varphi_j$ instead of $\varphi$ in the
  denominator sum (repaired in `prop_soundness` matching `tex/analysis.tex:49`).
* `tex/myalgo.tex:17, 29-35, 45` (`alg:spasx`) initializes `S ← ∅` and uses `p > x` with
  `1 + arg[I_p(n_r, k - n_r) = x]`; `rpsStepOpt` / `rpsRun` repair this to Step 2
  (`tex/contribution.tex:76-130`). See `ErrataCounterexamples.lean` for counterexamples to the
  literal text.
-/

public section

namespace Papers.arxiv_2411_00074

section RepairedSampler

variable {ι : Type*}

/-- Single-batch transition of the repaired RPS reservoir on `Option (Fin k → ℕ × Pattern ι)`:
zero-weight batches leave the state unchanged, the first positive-weight batch fills all `k`
slots from `sampleMulti`, and subsequent positive-weight batches update via `rpsStepBinomial`
with acceptance probability `batchAcceptProbSWTP m ε zPrev tb` (`tex/myalgo.tex:23-38`,
`tex/contribution.tex:76-130`). -/
noncomputable def rpsStepOpt [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ) (zPrev : ℝ)
    (hz : 0 ≤ zPrev) (i : ℕ) (tb : TimedBatch ι)
    (st : Option (Fin k → ℕ × Pattern ι)) : PMF (Option (Fin k → ℕ × Pattern ι)) :=
  if hpos : 0 < batchWeight m tb.batch then
    let p := batchAcceptProbSWTP m ε zPrev tb
    have hp0 := batchAcceptProbSWTP_nonneg m ε hz tb
    have hp1 := batchAcceptProbSWTP_le_one m ε hz tb
    match st with
    | none => (sampleMulti m tb.batch hpos k).map fun w ↦ some (fun j ↦ (i, w j))
    | some S => (rpsStepBinomial m tb.batch hpos k p hp0 hp1 i S).map some
  else
    PMF.pure st

lemma rpsStepOpt_of_weight_eq_zero [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (zPrev : ℝ) (hz : 0 ≤ zPrev) (i : ℕ) (tb : TimedBatch ι)
    (hw : batchWeight m tb.batch = 0) (st : Option (Fin k → ℕ × Pattern ι)) :
    rpsStepOpt m ε k zPrev hz i tb st = PMF.pure st := by
  rw [rpsStepOpt, dite_eq_right (by rw [hw]; exact lt_irrefl 0)]

lemma rpsStepOpt_none_of_pos [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ) (zPrev : ℝ)
    (hz : 0 ≤ zPrev) (i : ℕ) (tb : TimedBatch ι) (hpos : 0 < batchWeight m tb.batch) :
    rpsStepOpt m ε k zPrev hz i tb none =
      (sampleMulti m tb.batch hpos k).map fun w ↦ some (fun j ↦ (i, w j)) := by
  rw [rpsStepOpt, dite_eq_left hpos]

lemma rpsStepOpt_some_of_pos [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ) (zPrev : ℝ)
    (hz : 0 ≤ zPrev) (i : ℕ) (tb : TimedBatch ι) (hpos : 0 < batchWeight m tb.batch)
    (S : Fin k → ℕ × Pattern ι) :
    rpsStepOpt m ε k zPrev hz i tb (some S) =
      (rpsStepBinomial m tb.batch hpos k (batchAcceptProbSWTP m ε zPrev tb)
        (batchAcceptProbSWTP_nonneg m ε hz tb)
        (batchAcceptProbSWTP_le_one m ε hz tb) i S).map some := by
  rw [rpsStepOpt, dite_eq_left hpos]

/-- Reservoir state distribution after observing the first `n` batches of `D` (clamped at
`D.batches.length`). -/
noncomputable def rpsPrefix [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) : ℕ → PMF (Option (Fin k → ℕ × Pattern ι))
  | 0 => PMF.pure none
  | n + 1 =>
    if hn : n < D.batches.length then
      (rpsPrefix m ε k D n).bind
        (rpsStepOpt m ε k (normConst m ε (D.batches.take n))
          (normConst_nonneg m ε _) n D.batches[n])
    else
      rpsPrefix m ε k D n

@[simp]
lemma rpsPrefix_zero [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) : rpsPrefix m ε k D 0 = PMF.pure none := by
  rw [rpsPrefix]

lemma rpsPrefix_succ_of_lt [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) {n : ℕ} (hn : n < D.batches.length) :
    rpsPrefix m ε k D (n + 1) =
      (rpsPrefix m ε k D n).bind
        (rpsStepOpt m ε k (normConst m ε (D.batches.take n))
          (normConst_nonneg m ε _) n D.batches[n]) := by
  rw [rpsPrefix, dite_eq_left hn]

lemma rpsPrefix_succ_of_le [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) {n : ℕ} (hn : D.batches.length ≤ n) :
    rpsPrefix m ε k D (n + 1) = rpsPrefix m ε k D n := by
  rw [rpsPrefix, dite_eq_right (not_lt.2 hn)]

/-- Final reservoir distribution of repaired Algorithm 2 (`alg:spasx`) after processing the
entire stream `D`. -/
noncomputable def rpsRun [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) : PMF (Option (Fin k → ℕ × Pattern ι)) :=
  rpsPrefix m ε k D D.batches.length

lemma rpsRun_def [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι) :
    rpsRun m ε k D = rpsPrefix m ε k D D.batches.length := by
  rw [rpsRun]

private lemma batchWeight_eq_zero_of_normConst_take_eq_zero [DecidableEq ι] (m : NormUtility)
    (ε : ℝ) {batches : List (TimedBatch ι)} {i n : ℕ} (hi : i < batches.length) (hin : i < n)
    (hz : normConst m ε (batches.take n) = 0) :
    batchWeight m batches[i].batch = 0 := by
  refine le_antisymm (not_lt.1 fun hpos ↦ ?_) (batchWeight_nonneg m _)
  exact hz.not_gt (normConst_take_pos_of_pos m ε hi hin hpos)

private lemma batchMeasure_eq_zero_of_batchWeight_eq_zero [DecidableEq ι] (m : NormUtility)
    (φ : Pattern ι) {B : Batch ι} (hw : batchWeight m B = 0) :
    batchMeasure m φ B = 0 := by
  by_cases hmem : φ ∈ B.patterns
  · rw [batchWeight_eq_sum_patterns] at hw
    exact (Finset.sum_eq_zero_iff_of_nonneg fun ψ _ ↦ batchMeasure_nonneg m ψ B).1 hw φ hmem
  · exact batchMeasure_eq_zero_of_notMem m hmem

private lemma rpsPrefix_succ_of_weight_eq_zero [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (k : ℕ) (D : DataStream ι) {n : ℕ} (hn : n < D.batches.length)
    (hw : batchWeight m D.batches[n].batch = 0) :
    rpsPrefix m ε k D (n + 1) = rpsPrefix m ε k D n := by
  rw [rpsPrefix_succ_of_lt m ε k D hn]
  have hstep :
      rpsStepOpt m ε k (normConst m ε (D.batches.take n))
          (normConst_nonneg m ε _) n D.batches[n] =
        PMF.pure := by
    funext st
    exact rpsStepOpt_of_weight_eq_zero m ε k _ (normConst_nonneg m ε _) n D.batches[n] hw st
  rw [hstep, PMF.bind_pure]

theorem rpsPrefix_eq_pure_none_of_normConst_eq_zero [DecidableEq ι] (m : NormUtility)
    (ε : ℝ) (k : ℕ) (D : DataStream ι) :
    ∀ n : ℕ, normConst m ε (D.batches.take n) = 0 →
      rpsPrefix m ε k D n = PMF.pure none
  | 0, _ => rpsPrefix_zero m ε k D
  | n + 1, hz => by
    by_cases hn : n < D.batches.length
    · have hz_prev : normConst m ε (D.batches.take n) = 0 := by
        refine le_antisymm ?_ (normConst_nonneg m ε _)
        calc
          normConst m ε (D.batches.take n)
            ≤ normConst m ε (D.batches.take (n + 1)) :=
              normConst_take_mono m ε D.batches (Nat.le_succ n)
          _ = 0 := hz
      have hw : batchWeight m D.batches[n].batch = 0 :=
        batchWeight_eq_zero_of_normConst_take_eq_zero m ε hn (Nat.lt_succ_self n) hz
      rw [rpsPrefix_succ_of_weight_eq_zero m ε k D hn hw,
        rpsPrefix_eq_pure_none_of_normConst_eq_zero m ε k D n hz_prev]
    · have hlen : D.batches.length ≤ n := Nat.le_of_not_lt hn
      have htake : D.batches.take (n + 1) = D.batches.take n := by
        rw [List.take_of_length_le hlen, List.take_of_length_le (Nat.le_succ_of_le hlen)]
      rw [htake] at hz
      rw [rpsPrefix_succ_of_le m ε k D hlen]
      exact rpsPrefix_eq_pure_none_of_normConst_eq_zero m ε k D n hz

theorem rpsPrefix_none_eq_zero_of_normConst_pos [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (k : ℕ) (D : DataStream ι) :
    ∀ n : ℕ, 0 < normConst m ε (D.batches.take n) →
      rpsPrefix m ε k D n none = 0
  | 0, hpos => by
    rw [normConst_take_zero] at hpos
    exact absurd hpos (lt_irrefl 0)
  | n + 1, hpos => by
    by_cases hn : n < D.batches.length
    · by_cases hw : batchWeight m D.batches[n].batch = 0
      · have hnorm_eq :
            normConst m ε (D.batches.take (n + 1)) = normConst m ε (D.batches.take n) := by
          rw [normConst_take_succ m ε D.batches hn, hw, zero_mul, add_zero]
        rw [hnorm_eq] at hpos
        rw [rpsPrefix_succ_of_weight_eq_zero m ε k D hn hw]
        exact rpsPrefix_none_eq_zero_of_normConst_pos m ε k D n hpos
      · have hw_pos : 0 < batchWeight m D.batches[n].batch :=
          lt_of_le_of_ne (batchWeight_nonneg m _) (Ne.symm hw)
        rw [rpsPrefix_succ_of_lt m ε k D hn, PMF.bind_apply, tsum_eq_zero_iff]
        intro st
        have hnone :
            rpsStepOpt m ε k (normConst m ε (D.batches.take n))
                (normConst_nonneg m ε _) n D.batches[n] st none = 0 := by
          cases st with
          | none =>
            rw [rpsStepOpt_none_of_pos _ _ _ _ _ _ _ hw_pos, PMF.map_apply, tsum_eq_zero_iff]
            intro w
            simp
          | some S =>
            rw [rpsStepOpt_some_of_pos _ _ _ _ _ _ _ hw_pos, PMF.map_apply, tsum_eq_zero_iff]
            intro S'
            simp
        rw [hnone, mul_zero]
    · have hlen : D.batches.length ≤ n := Nat.le_of_not_lt hn
      have htake : D.batches.take (n + 1) = D.batches.take n := by
        rw [List.take_of_length_le hlen, List.take_of_length_le (Nat.le_succ_of_le hlen)]
      rw [htake] at hpos
      rw [rpsPrefix_succ_of_le m ε k D hlen]
      exact rpsPrefix_none_eq_zero_of_normConst_pos m ε k D n hpos

theorem rpsRun_none_eq_zero [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) (hpos : 0 < normConst m ε D.batches) :
    rpsRun m ε k D none = 0 := by
  rw [rpsRun_def]
  refine rpsPrefix_none_eq_zero_of_normConst_pos m ε k D D.batches.length ?_
  simpa using hpos

end RepairedSampler

section TelescopingAndMarginals

variable {ι : Type*}

/-- Explicit telescoping product from the proof of `prop:Step1Soundness`
(`tex/analysis.tex:17-18`): accepting batch `i` and rejecting every subsequent batch
`r ∈ (i, n)` yields $(\omega_m(\mathbf{B}_i) e^{\varepsilon t_i}) / Z_n$. -/
theorem telescoping_step1_prod [DecidableEq ι] (m : NormUtility) (ε : ℝ) (D : DataStream ι)
    {i : Fin D.batches.length} {n : ℕ} (hi : i.1 < n) (hn : n ≤ D.batches.length)
    (hzi : 0 < normConst m ε (D.batches.take (i.1 + 1))) :
    batchAcceptProbSWTP m ε (normConst m ε (D.batches.take i.1)) D.batches[i] *
      ∏ r ∈ (Finset.univ : Finset (Fin D.batches.length)).filter
          (fun r ↦ i.1 < r.1 ∧ r.1 < n),
        (1 - batchAcceptProbSWTP m ε (normConst m ε (D.batches.take r.1)) D.batches[r]) =
      (batchWeight m D.batches[i].batch * Real.exp (ε * D.batches[i].time)) /
        normConst m ε (D.batches.take n) := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ m' ih =>
    have hm_le : m' ≤ D.batches.length := Nat.le_of_succ_le hn
    have hlt_m : m' < D.batches.length := hn
    by_cases him : i.1 = m'
    · have hempty :
          (Finset.univ : Finset (Fin D.batches.length)).filter
              (fun r ↦ i.1 < r.1 ∧ r.1 < m' + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _
        omega
      rw [hempty, Finset.prod_empty, mul_one, batchAcceptProbSWTP_def]
      simp only [Fin.getElem_fin]
      rw [← him, ← normConst_take_succ m ε D.batches i.isLt]
    · have him_lt : i.1 < m' := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) him
      let mfin : Fin D.batches.length := ⟨m', hlt_m⟩
      have hm_not :
          mfin ∉ (Finset.univ : Finset (Fin D.batches.length)).filter
            (fun r ↦ i.1 < r.1 ∧ r.1 < m') := by
        simp [mfin]
      have hsplit :
          (Finset.univ : Finset (Fin D.batches.length)).filter
              (fun r ↦ i.1 < r.1 ∧ r.1 < m' + 1) =
            insert mfin
              ((Finset.univ : Finset (Fin D.batches.length)).filter
                (fun r ↦ i.1 < r.1 ∧ r.1 < m')) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, mfin]
        omega
      have hz_prev : 0 < normConst m ε (D.batches.take m') :=
        lt_of_lt_of_le hzi (normConst_take_mono m ε D.batches him_lt)
      have hsub :
          1 - batchAcceptProbSWTP m ε (normConst m ε (D.batches.take m')) D.batches[mfin] =
            normConst m ε (D.batches.take m') / normConst m ε (D.batches.take (m' + 1)) := by
        rw [one_sub_batchAcceptProbSWTP_of_pos m ε hz_prev]
        simp only [Fin.getElem_fin, mfin]
        rw [← normConst_take_succ m ε D.batches hlt_m]
      rw [hsplit, Finset.prod_insert hm_not, ← mul_assoc,
        mul_right_comm _ (1 - batchAcceptProbSWTP _ _ _ _), ih him_lt hm_le, hsub,
        div_mul_div_cancel₀ hz_prev.ne']

private lemma tsum_option_ennreal {α : Type*} (f : Option α → ENNReal) :
    ∑' x : Option α, f x = f none + ∑' a : α, f (some a) := by
  classical
  rw [tsum_eq_add_tsum_ite (f := f) none]
  congr 1
  have hsup :
      Function.support (fun x : Option α ↦ if x = none then (0 : ENNReal) else f x) ⊆
        Set.range some := by
    intro x hx
    cases x with
    | none => simp at hx
    | some a => exact ⟨a, rfl⟩
  convert ((Option.some_injective α).tsum_eq hsup).symm.trans
    (tsum_congr fun a ↦ ite_eq_right (Option.some_ne_none a))

private lemma map_some_apply_some {α : Type*} (μ : PMF α) (x : α) :
    (μ.map some) (some x) = μ x := by
  classical
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro y hy
    exact ite_eq_right fun h ↦ absurd (Option.some.inj h).symm hy

private lemma tsum_option_pmf {α : Type*} (μ : PMF (Option α)) (hnone : μ none = 0) :
    (∑' x : α, μ (some x)) = 1 := by
  have htot := PMF.tsum_coe μ
  rw [tsum_option_ennreal, hnone, zero_add] at htot
  exact htot

private lemma pmf_le_map_apply {α β : Type*} (μ : PMF α) (f : α → β) {x : α} {y : β}
    (h : y = f x) : μ x ≤ (μ.map f) y := by
  classical
  subst h
  rw [PMF.map_apply]
  have hle : (if f x = f x then μ x else 0) ≤
      ∑' a : α, if f x = f a then μ a else 0 :=
    le_tsum (fun a ↦ if f x = f a then μ a else 0) x
  simpa using hle

private lemma rpsPrefix_slot_marginal_some_of_le [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (k : ℕ) (D : DataStream ι) (j : Fin k) :
    ∀ (n : ℕ) {i : ℕ} (_hni : n ≤ i) (φ : Pattern ι),
      ((rpsPrefix m ε k D n).map (Option.map (· j))) (some (i, φ)) = 0
  | 0, i, _, φ => by
    rw [rpsPrefix_zero, PMF.map_apply, tsum_eq_single none]
    · simp
    · intro x hx
      rw [PMF.pure_apply, ite_eq_right hx, ite_self]
  | n + 1, i, hni, φ => by
    by_cases hn : n < D.batches.length
    · have hni' : n ≤ i := Nat.le_of_succ_le hni
      have hne : i ≠ n := by omega
      rw [rpsPrefix_succ_of_lt m ε k D hn, PMF.map_bind, PMF.bind_apply, tsum_eq_zero_iff]
      intro st
      by_cases hw : batchWeight m D.batches[n].batch = 0
      · rw [rpsStepOpt_of_weight_eq_zero _ _ _ _ _ _ _ hw, PMF.map_apply, tsum_eq_single st]
        · by_cases hst : some (i, φ) = Option.map (· j) st
          · have hzero : rpsPrefix m ε k D n st = 0 := by
              have hle_sum := pmf_le_map_apply (rpsPrefix m ε k D n) (Option.map (· j)) hst
              rwa [rpsPrefix_slot_marginal_some_of_le m ε k D j n hni' φ,
                nonpos_iff_eq_zero] at hle_sum
            rw [hzero, zero_mul]
          · simp [hst]
        · intro x hx
          rw [PMF.pure_apply, ite_eq_right hx, ite_self]
      · have hw_pos : 0 < batchWeight m D.batches[n].batch :=
          lt_of_le_of_ne (batchWeight_nonneg m _) (Ne.symm hw)
        cases st with
        | none =>
          rw [rpsStepOpt_none_of_pos _ _ _ _ _ _ _ hw_pos, PMF.map_comp, PMF.map_apply]
          refine mul_eq_zero.2 (Or.inr ?_)
          rw [tsum_eq_zero_iff]
          intro w
          dsimp only [Function.comp_apply, Option.map_some]
          exact ite_eq_right fun heq ↦ hne (congrArg Prod.fst (Option.some.inj heq))
        | some S =>
          rw [rpsStepOpt_some_of_pos _ _ _ _ _ _ _ hw_pos, PMF.map_comp]
          have hcomp :
              (Option.map (· j) ∘ some :
                  (Fin k → ℕ × Pattern ι) → Option (ℕ × Pattern ι)) =
                some ∘ (· j) := by
            funext S'
            rfl
          rw [hcomp, ← PMF.map_comp, rpsStepBinomial_coord_marginal, map_some_apply_some,
            slotUpdate_apply]
          have hif : (if i = n then sampleOne m D.batches[n].batch hw_pos φ else 0) = 0 :=
            ite_eq_right hne
          rw [hif, mul_zero, zero_add]
          by_cases hs : (i, φ) = S j
          · have hst : some (i, φ) = Option.map (· j) (some S) := congrArg some hs
            have hle_sum := pmf_le_map_apply (rpsPrefix m ε k D n) (Option.map (· j)) hst
            rw [rpsPrefix_slot_marginal_some_of_le m ε k D j n hni' φ,
              nonpos_iff_eq_zero] at hle_sum
            rw [hle_sum, zero_mul]
          · rw [ite_eq_right hs, mul_zero, mul_zero]
    · have hlen : D.batches.length ≤ n := Nat.le_of_not_lt hn
      rw [rpsPrefix_succ_of_le m ε k D hlen]
      exact rpsPrefix_slot_marginal_some_of_le m ε k D j n (Nat.le_of_succ_le hni) φ

private lemma rpsPrefix_slot_marginal_aux [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) (j : Fin k) :
    ∀ (n : ℕ) (hn : n ≤ D.batches.length), 0 < normConst m ε (D.batches.take n) →
      ∀ (i : ℕ) (hi : i < n) (φ : Pattern ι),
        ((rpsPrefix m ε k D n).map (Option.map (· j))) (some (i, φ)) =
          ENNReal.ofReal
            ((batchMeasure m φ (D.batches[i]'(hi.trans_le hn)).batch *
                Real.exp (ε * (D.batches[i]'(hi.trans_le hn)).time)) /
              normConst m ε (D.batches.take n))
  | 0, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | n + 1, hn, hpos, i, hi, φ => by
    have hn_lt : n < D.batches.length := hn
    have hn_le : n ≤ D.batches.length := Nat.le_of_lt hn_lt
    by_cases hw : batchWeight m D.batches[n].batch = 0
    · have hnorm_eq :
          normConst m ε (D.batches.take (n + 1)) = normConst m ε (D.batches.take n) := by
        rw [normConst_take_succ m ε D.batches hn_lt, hw, zero_mul, add_zero]
      have hpos_n : 0 < normConst m ε (D.batches.take n) := by rwa [← hnorm_eq]
      rw [rpsPrefix_succ_of_weight_eq_zero m ε k D hn_lt hw, hnorm_eq]
      by_cases hin : i = n
      · subst hin
        have hm0 : batchMeasure m φ D.batches[i].batch = 0 :=
          batchMeasure_eq_zero_of_batchWeight_eq_zero m φ hw
        rw [hm0, zero_mul, zero_div, ENNReal.ofReal_zero]
        exact rpsPrefix_slot_marginal_some_of_le m ε k D j i le_rfl φ
      · have hi_n : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) hin
        exact rpsPrefix_slot_marginal_aux m ε k D j n hn_le hpos_n i hi_n φ
    · have hw_pos : 0 < batchWeight m D.batches[n].batch :=
        lt_of_le_of_ne (batchWeight_nonneg m _) (Ne.symm hw)
      by_cases hz_prev : normConst m ε (D.batches.take n) = 0
      · have hpref_prev : rpsPrefix m ε k D n = PMF.pure none :=
          rpsPrefix_eq_pure_none_of_normConst_eq_zero m ε k D n hz_prev
        have hpref_next :
            rpsPrefix m ε k D (n + 1) =
              (sampleMulti m D.batches[n].batch hw_pos k).map
                fun w ↦ some (fun j' ↦ (n, w j')) := by
          rw [rpsPrefix_succ_of_lt m ε k D hn_lt, hpref_prev, PMF.pure_bind,
            rpsStepOpt_none_of_pos _ _ _ _ _ _ _ hw_pos]
        have hmap :
            (rpsPrefix m ε k D (n + 1)).map (Option.map (· j)) =
              (sampleOne m D.batches[n].batch hw_pos).map fun ψ ↦ some (n, ψ) := by
          rw [hpref_next, PMF.map_comp]
          have hcomp :
              (Option.map (· j) ∘ fun w : Fin k → Pattern ι ↦ some (fun j' ↦ (n, w j'))) =
                (fun ψ ↦ some (n, ψ)) ∘ (· j) := by
            funext w
            rfl
          rw [hcomp, ← PMF.map_comp, sampleMulti_coord_map_eq_sampleOne]
        rw [hmap]
        have hnorm_next :
            normConst m ε (D.batches.take (n + 1)) =
              batchWeight m D.batches[n].batch * Real.exp (ε * D.batches[n].time) := by
          rw [normConst_take_succ m ε D.batches hn_lt, hz_prev, zero_add]
        by_cases hin : i = n
        · subst hin
          have happly :
              ((sampleOne m D.batches[i].batch hw_pos).map fun ψ ↦ some (i, ψ)) (some (i, φ)) =
                sampleOne m D.batches[i].batch hw_pos φ := by
            classical
            rw [PMF.map_apply, tsum_eq_single φ]
            · simp
            · intro ψ hψ
              exact ite_eq_right fun h ↦ absurd (congrArg Prod.snd (Option.some.inj h)).symm hψ
          rw [happly, sampleOne_apply, hnorm_next]
          congr 1
          have hexp : Real.exp (ε * D.batches[i].time) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp]
        · have hi_n : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) hin
          have happly :
              ((sampleOne m D.batches[n].batch hw_pos).map fun ψ ↦ some (n, ψ)) (some (i, φ)) =
                0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff]
            intro ψ
            exact ite_eq_right fun h ↦ absurd (congrArg Prod.fst (Option.some.inj h)) hin
          have hwi : batchWeight m D.batches[i].batch = 0 :=
            batchWeight_eq_zero_of_normConst_take_eq_zero m ε (hi_n.trans hn_lt) hi_n hz_prev
          have hmi : batchMeasure m φ D.batches[i].batch = 0 :=
            batchMeasure_eq_zero_of_batchWeight_eq_zero m φ hwi
          rw [happly, hmi, zero_mul, zero_div, ENNReal.ofReal_zero]
      · have hz_pos : 0 < normConst m ε (D.batches.take n) :=
          lt_of_le_of_ne (normConst_nonneg m ε _) (Ne.symm hz_prev)
        let zPrev := normConst m ε (D.batches.take n)
        let B := D.batches[n].batch
        let p := batchAcceptProbSWTP m ε zPrev D.batches[n]
        have hp0 : 0 ≤ p := batchAcceptProbSWTP_nonneg m ε hz_pos.le D.batches[n]
        have hp1 : p ≤ 1 := batchAcceptProbSWTP_le_one m ε hz_pos.le D.batches[n]
        let μ := rpsPrefix m ε k D n
        have hnone : μ none = 0 :=
          rpsPrefix_none_eq_zero_of_normConst_pos m ε k D n hz_pos
        have hbind :
            ((rpsPrefix m ε k D (n + 1)).map (Option.map (· j))) (some (i, φ)) =
              ∑' S : Fin k → ℕ × Pattern ι,
                μ (some S) * slotUpdate p hp0 hp1 (sampleOne m B hw_pos) n (S j) (i, φ) := by
          rw [rpsPrefix_succ_of_lt m ε k D hn_lt, PMF.map_bind, PMF.bind_apply,
            tsum_option_ennreal]
          have h0 :
              μ none *
                  ((rpsStepOpt m ε k zPrev (normConst_nonneg m ε _) n D.batches[n] none).map
                    (Option.map (· j))) (some (i, φ)) = 0 := by
            rw [hnone, zero_mul]
          rw [h0, zero_add]
          refine tsum_congr fun S ↦ ?_
          congr 1
          rw [rpsStepOpt_some_of_pos _ _ _ _ _ _ _ hw_pos, PMF.map_comp]
          have hcomp :
              (Option.map (· j) ∘ some :
                  (Fin k → ℕ × Pattern ι) → Option (ℕ × Pattern ι)) =
                some ∘ (· j) := by
            funext S'
            rfl
          rw [hcomp, ← PMF.map_comp, rpsStepBinomial_coord_marginal, map_some_apply_some]
        have hsplit :
            ((rpsPrefix m ε k D (n + 1)).map (Option.map (· j))) (some (i, φ)) =
              (∑' S : Fin k → ℕ × Pattern ι,
                  μ (some S) *
                    (ENNReal.ofReal p * (if i = n then sampleOne m B hw_pos φ else 0))) +
                ∑' S : Fin k → ℕ × Pattern ι,
                  μ (some S) *
                    (ENNReal.ofReal (1 - p) * (if (i, φ) = S j then 1 else 0)) := by
          rw [hbind, ← tsum_add]
          refine tsum_congr fun S ↦ ?_
          rw [slotUpdate_apply, mul_add]
        have hsum1 :
            (∑' S : Fin k → ℕ × Pattern ι,
                μ (some S) *
                  (ENNReal.ofReal p * (if i = n then sampleOne m B hw_pos φ else 0))) =
              ENNReal.ofReal p * (if i = n then sampleOne m B hw_pos φ else 0) := by
          rw [ENNReal.tsum_mul_right, tsum_option_pmf μ hnone, one_mul]
        have hsum2 :
            (∑' S : Fin k → ℕ × Pattern ι,
                μ (some S) * (ENNReal.ofReal (1 - p) * (if (i, φ) = S j then 1 else 0))) =
              ENNReal.ofReal (1 - p) * (μ.map (Option.map (· j))) (some (i, φ)) := by
          have hrew :
              (∑' S : Fin k → ℕ × Pattern ι,
                  μ (some S) * (ENNReal.ofReal (1 - p) * (if (i, φ) = S j then 1 else 0))) =
                ∑' S : Fin k → ℕ × Pattern ι,
                  ENNReal.ofReal (1 - p) * (if (i, φ) = S j then μ (some S) else 0) := by
            refine tsum_congr fun S ↦ ?_
            split_ifs <;> ring
          rw [hrew, ENNReal.tsum_mul_left]
          congr 1
          rw [PMF.map_apply, tsum_option_ennreal]
          simp only [Option.map_none, Option.some_ne_none, ↓reduceIte, zero_add, Option.map_some]
          refine tsum_congr fun S ↦ ?_
          by_cases hs : (i, φ) = S j
          · rw [ite_eq_left hs, ite_eq_left (congrArg some hs)]
          · rw [ite_eq_right hs, ite_eq_right fun h ↦ hs (Option.some.inj h)]
        rw [hsplit, hsum1, hsum2]
        have h1p :
            1 - p = zPrev / normConst m ε (D.batches.take (n + 1)) := by
          rw [show p = batchAcceptProbSWTP m ε zPrev D.batches[n] from rfl,
            one_sub_batchAcceptProbSWTP_of_pos m ε hz_pos D.batches[n],
            ← normConst_take_succ m ε D.batches hn_lt]
        by_cases hin : i = n
        · subst hin
          have hmarg0 : (μ.map (Option.map (· j))) (some (i, φ)) = 0 :=
            rpsPrefix_slot_marginal_some_of_le m ε k D j i le_rfl φ
          rw [hmarg0, mul_zero, add_zero, ite_eq_left rfl, sampleOne_apply]
          have hprob0 : 0 ≤ p := hp0
          rw [← ENNReal.ofReal_mul hprob0]
          congr 1
          rw [show p = batchAcceptProbSWTP m ε zPrev D.batches[i] from rfl,
            batchAcceptProbSWTP_def, ← normConst_take_succ m ε D.batches hn_lt]
          have hw_ne : batchWeight m B ≠ 0 := hw_pos.ne'
          change ((batchWeight m B * Real.exp (ε * D.batches[i].time)) /
              normConst m ε (D.batches.take (i + 1))) *
            (batchMeasure m φ B / batchWeight m B) =
            (batchMeasure m φ B * Real.exp (ε * D.batches[i].time)) /
              normConst m ε (D.batches.take (i + 1))
          field_simp [hw_ne]
        · have hi_n : i < n := lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) hin
          have ih := rpsPrefix_slot_marginal_aux m ε k D j n hn_le hz_pos i hi_n φ
          rw [ite_eq_right hin, mul_zero, zero_add, ih, h1p]
          have h1p0 : 0 ≤ zPrev / normConst m ε (D.batches.take (n + 1)) :=
            div_nonneg hz_pos.le hpos.le
          rw [← ENNReal.ofReal_mul h1p0]
          congr 1
          have hz_ne : zPrev ≠ 0 := hz_pos.ne'
          dsimp only [zPrev]
          field_simp [hz_ne]

/-- Exact single-slot marginal distribution of `rpsPrefix` (`tex/analysis.tex:8-50`):
at `none` it vanishes whenever `0 < normConst m ε (D.batches.take n)`; at `some (i, φ)` it
vanishes for `n ≤ i` and equals `ENNReal.ofReal ((batchMeasure m φ B_i * exp (ε * t_i)) / Z_n)`
for `i < n`. -/
theorem rpsPrefix_slot_marginal [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) (j : Fin k) {n : ℕ} (hn : n ≤ D.batches.length)
    (hpos : 0 < normConst m ε (D.batches.take n)) :
    ((rpsPrefix m ε k D n).map (Option.map (· j))) none = 0 ∧
      (∀ (i : ℕ) (hi : i < n) (φ : Pattern ι),
        ((rpsPrefix m ε k D n).map (Option.map (· j))) (some (i, φ)) =
          ENNReal.ofReal
            ((batchMeasure m φ (D.batches[i]'(hi.trans_le hn)).batch *
                Real.exp (ε * (D.batches[i]'(hi.trans_le hn)).time)) /
              normConst m ε (D.batches.take n))) ∧
      (∀ (i : ℕ) (_hi : n ≤ i) (φ : Pattern ι),
        ((rpsPrefix m ε k D n).map (Option.map (· j))) (some (i, φ)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [PMF.map_apply, tsum_eq_zero_iff]
    intro st
    cases st with
    | none => simp [rpsPrefix_none_eq_zero_of_normConst_pos m ε k D n hpos]
    | some S => simp
  · exact fun i hi φ ↦ rpsPrefix_slot_marginal_aux m ε k D j n hn hpos i hi φ
  · exact fun i hni φ ↦ rpsPrefix_slot_marginal_some_of_le m ε k D j n hni φ

end TelescopingAndMarginals

section SoundnessTheorems

variable {ι : Type*}

private lemma rpsRun_slot_marginal_some [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) (hpos : 0 < totalDampedWeight m ε D) (j : Fin k)
    (i : Fin D.batches.length) (φ : Pattern ι) :
    ((rpsRun m ε k D).map (Option.map (· j))) (some (i.1, φ)) =
      ENNReal.ofReal
        ((batchMeasure m φ D.batches[i].batch * Real.exp (ε * D.batches[i].time)) /
          normConst m ε D.batches) := by
  have hne : D.batches ≠ [] := by
    intro hnil
    rw [totalDampedWeight_nil m ε hnil] at hpos
    exact lt_irrefl 0 hpos
  have hnorm_pos : 0 < normConst m ε D.batches := by
    rw [normConst_eq_totalDampedWeight_mul_exp m ε D hne]
    exact mul_pos hpos (Real.exp_pos _)
  have htake_pos : 0 < normConst m ε (D.batches.take D.batches.length) := by simpa using hnorm_pos
  have hm := (rpsPrefix_slot_marginal m ε k D j le_rfl htake_pos).2.1 i.1 i.isLt φ
  simpa [rpsRun_def] using hm

/-- Property 3 (`prop:Step1Soundness`, `tex/analysis.tex:8-11`): after observing all batches of
a non-empty stream `D` with positive total damped weight, the probability that reservoir slot `j`
holds a pattern drawn from batch `i` equals
$\omega_m(\mathbf{B}_i) \nabla_\varepsilon(t_n, t_i) /
\sum_{i' \le n} \omega_m(\mathbf{B}_{i'}) \nabla_\varepsilon(t_n, t_{i'})$. -/
theorem prop_step1_soundness [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) (hne : D.batches ≠ []) (hpos : 0 < totalDampedWeight m ε D)
    (i : Fin D.batches.length) (j : Fin k) :
    ((rpsRun m ε k D).map (Option.map fun S ↦ (S j).1)) (some i.1) =
      ENNReal.ofReal
        ((batchWeight m D.batches[i].batch * damping ε (D.lastTime hne) D.batches[i].time) /
          totalDampedWeight m ε D) := by
  have hcomp :
      ((rpsRun m ε k D).map (Option.map fun S ↦ (S j).1)) =
        ((rpsRun m ε k D).map (Option.map (· j))).map (Option.map Prod.fst) := by
    rw [PMF.map_comp]
    congr 1
    funext st
    cases st <;> rfl
  have hnorm_pos : 0 < normConst m ε D.batches := by
    rw [normConst_eq_totalDampedWeight_mul_exp m ε D hne]
    exact mul_pos hpos (Real.exp_pos _)
  rw [hcomp, PMF.map_apply, tsum_option_ennreal]
  simp only [Option.map_none, Option.some_ne_none, ↓reduceIte, zero_add, Option.map_some]
  let T : Finset (ℕ × Pattern ι) := D.batches[i].batch.patterns.image (i.1, ·)
  refine Eq.trans (b := ∑ φ ∈ D.batches[i].batch.patterns,
      ((rpsRun m ε k D).map (Option.map (· j))) (some (i.1, φ))) ?_ ?_
  · rw [tsum_eq_sum (s := T)]
    · refine Eq.trans (b := ∑ p ∈ T, ((rpsRun m ε k D).map (Option.map (· j))) (some p)) ?_ ?_
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        simp only [T, Finset.mem_image] at hp
        obtain ⟨φ, _, rfl⟩ := hp
        exact ite_eq_left rfl
      · dsimp only [T]
        exact Finset.sum_image fun a _ b _ hab ↦ (Prod.ext_iff.1 hab).2
    · intro p hp
      simp only [T, Finset.mem_image, not_exists, not_and] at hp
      by_cases hp1 : p.1 = i.1
      · rw [ite_eq_left (congrArg some hp1.symm)]
        have hnot : p.2 ∉ D.batches[i].batch.patterns := fun hmem ↦
          hp p.2 hmem (Prod.ext hp1.symm rfl)
        have hslot := rpsRun_slot_marginal_some m ε k D hpos j i p.2
        have hp_eq : p = (i.1, p.2) := Prod.ext hp1 rfl
        rw [hp_eq, hslot, batchMeasure_eq_zero_of_notMem m hnot, zero_mul, zero_div,
          ENNReal.ofReal_zero]
      · exact ite_eq_right fun heq ↦ absurd (Option.some.inj heq).symm hp1
  have hterm :
      ∑ φ ∈ D.batches[i].batch.patterns,
          ((rpsRun m ε k D).map (Option.map (· j))) (some (i.1, φ)) =
        ∑ φ ∈ D.batches[i].batch.patterns,
          ENNReal.ofReal
            ((batchMeasure m φ D.batches[i].batch * Real.exp (ε * D.batches[i].time)) /
              normConst m ε D.batches) := by
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    exact rpsRun_slot_marginal_some m ε k D hpos j i φ
  rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun φ _ ↦
    div_nonneg (mul_nonneg (batchMeasure_nonneg m φ _) (Real.exp_pos _).le) hnorm_pos.le]
  congr 1
  rw [← Finset.sum_div, ← Finset.sum_mul, ← batchWeight_eq_sum_patterns,
    normConst_eq_totalDampedWeight_mul_exp m ε D hne, damping_mul_exp,
    mul_comm D.batches[i].time ε, mul_comm (D.lastTime hne) ε]
  have hexp : Real.exp (ε * D.lastTime hne) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp]

/-- Property 5 (`prop:Soundness`, `tex/analysis.tex:39-42, 49`): after observing all batches of a
stream `D` with positive total damped weight, every reservoir slot `j` yields each pattern `φ`
with probability
$G_m^\varepsilon(\varphi, \mathcal{D}) / \sum_{\psi \in \mathcal{L}(\mathcal{D})}
G_m^\varepsilon(\psi, \mathcal{D})$. (Uses the corrected denominator variable $\psi \in
\mathcal{L}(\mathcal{D})$ matching `tex/analysis.tex:49`.) -/
theorem prop_soundness [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) (hpos : 0 < totalDampedWeight m ε D) (j : Fin k) (φ : Pattern ι) :
    ((rpsRun m ε k D).map (Option.map fun S ↦ (S j).2)) (some φ) =
      ENNReal.ofReal
        (globalUtilityDamped m ε φ D / ∑ ψ ∈ D.language, globalUtilityDamped m ε ψ D) := by
  have hne : D.batches ≠ [] := by
    intro hnil
    rw [totalDampedWeight_nil m ε hnil] at hpos
    exact lt_irrefl 0 hpos
  have hnorm_pos : 0 < normConst m ε D.batches := by
    rw [normConst_eq_totalDampedWeight_mul_exp m ε D hne]
    exact mul_pos hpos (Real.exp_pos _)
  have htake_pos : 0 < normConst m ε (D.batches.take D.batches.length) := by simpa using hnorm_pos
  have hcomp :
      ((rpsRun m ε k D).map (Option.map fun S ↦ (S j).2)) =
        ((rpsRun m ε k D).map (Option.map (· j))).map (Option.map Prod.snd) := by
    rw [PMF.map_comp]
    congr 1
    funext st
    cases st <;> rfl
  rw [hcomp, PMF.map_apply, tsum_option_ennreal]
  simp only [Option.map_none, Option.some_ne_none, ↓reduceIte, zero_add, Option.map_some]
  let T : Finset (ℕ × Pattern ι) :=
    (Finset.univ : Finset (Fin D.batches.length)).map
      ⟨fun i : Fin D.batches.length ↦ (i.1, φ), fun _ _ h ↦ Fin.ext (Prod.ext_iff.1 h).1⟩
  refine Eq.trans (b := ∑ i : Fin D.batches.length,
      ((rpsRun m ε k D).map (Option.map (· j))) (some (i.1, φ))) ?_ ?_
  · rw [tsum_eq_sum (s := T)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact ite_eq_left rfl
    · intro p hp
      simp only [T, Finset.mem_map, Finset.mem_univ, true_and, not_exists] at hp
      by_cases hp2 : p.2 = φ
      · rw [ite_eq_left (congrArg some hp2.symm)]
        have hle_len : D.batches.length ≤ p.1 := by
          by_contra hlt
          have hi_lt : p.1 < D.batches.length := Nat.lt_of_not_le hlt
          exact hp ⟨p.1, hi_lt⟩ (Prod.ext rfl hp2.symm)
        have hzero := (rpsPrefix_slot_marginal m ε k D j le_rfl htake_pos).2.2 p.1 hle_len p.2
        rw [rpsRun_def]
        exact hzero
      · exact ite_eq_right fun heq ↦ absurd (Option.some.inj heq).symm hp2
  have hterm :
      ∑ i : Fin D.batches.length, ((rpsRun m ε k D).map (Option.map (· j))) (some (i.1, φ)) =
        ∑ i : Fin D.batches.length,
          ENNReal.ofReal
            ((batchMeasure m φ D.batches[i].batch * Real.exp (ε * D.batches[i].time)) /
              normConst m ε D.batches) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact rpsRun_slot_marginal_some m ε k D hpos j i φ
  rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    div_nonneg (mul_nonneg (batchMeasure_nonneg m φ _) (Real.exp_pos _).le) hnorm_pos.le]
  congr 1
  rw [← Finset.sum_div, sum_language_globalUtilityDamped,
    globalUtilityDamped_eq_of_ne_nil m ε φ D hne, globalUtilityDampedAt_def,
    normConst_eq_totalDampedWeight_mul_exp m ε D hne]
  calc
    (∑ i : Fin D.batches.length,
          batchMeasure m φ D.batches[i].batch * Real.exp (ε * D.batches[i].time)) /
        (totalDampedWeight m ε D * Real.exp (ε * D.lastTime hne))
      = ((∑ i : Fin D.batches.length,
            batchMeasure m φ D.batches[i].batch * Real.exp (ε * D.batches[i].time)) /
          Real.exp (ε * D.lastTime hne)) /
          totalDampedWeight m ε D := by
        rw [div_div, mul_comm]
    _ = (∑ i : Fin D.batches.length,
            batchMeasure m φ D.batches[i].batch * damping ε (D.lastTime hne) D.batches[i].time) /
          totalDampedWeight m ε D := by
        congr 1
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_div_assoc, damping_mul_exp, mul_comm D.batches[i].time ε,
          mul_comm (D.lastTime hne) ε]

/-- Equivalence of Property 5 (`prop:Soundness`) with `targetPatternProb`
(`Problem Definition`, `tex/problem.tex:156-160`). -/
theorem prop_soundness_eq_targetPatternProb [DecidableEq ι] (m : NormUtility) (ε : ℝ) (k : ℕ)
    (D : DataStream ι) (hpos : 0 < totalDampedWeight m ε D) (j : Fin k) (φ : Pattern ι) :
    ((rpsRun m ε k D).map (Option.map fun S ↦ (S j).2)) (some φ) =
      ENNReal.ofReal (targetPatternProb m ε D φ) := by
  rw [prop_soundness m ε k D hpos j φ, targetPatternProb_def]

end SoundnessTheorems

section InsertionBounds

private lemma sum_Iic_mul_binomial (k : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.Iic k, (r : ℝ) * ((k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r)) =
      (k : ℝ) * p := by
  cases k with
  | zero =>
    rw [show (Finset.Iic 0 : Finset ℕ) = {0} by decide, Finset.sum_singleton]
    simp
  | succ m =>
    have hIic : Finset.Iic (m + 1) = Finset.range (m + 2) := by
      ext r
      simp only [Finset.mem_Iic, Finset.mem_range]
      omega
    rw [hIic, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hrewrite :
        ∑ j ∈ Finset.range (m + 1),
            ((j + 1 : ℕ) : ℝ) *
              (((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1))) =
          ((m + 1 : ℕ) : ℝ) * p *
            ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hchoose :
          ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast (Nat.mul_comm (j + 1) _).trans (Nat.add_one_mul_choose_eq m j).symm
      have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
      calc
        ((j + 1 : ℕ) : ℝ) *
            (((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)))
          = (((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ)) *
              p ^ (j + 1) * (1 - p) ^ (m - j) := by
            rw [hsub]; ring
        _ = ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) * (p * p ^ j) * (1 - p) ^ (m - j) := by
            rw [hchoose, pow_succ']
        _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
            ring
    have hcbpd :
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) = 1 := by
      have hIcc : Finset.range (m + 1) = Finset.Icc 0 m := by
        ext j
        simp only [Finset.mem_range, Finset.mem_Icc]
        omega
      rw [hIcc, ← cbpd_def, cbpd_zero]
    rw [hrewrite, hcbpd, mul_one]

/-- Expected number of slot replacements drawn per positive-weight batch
(`tex/analysis.tex:56-57`): $\mathbb{E}[n_r] = k p$. -/
theorem binomialCountPMF_expected_insertions (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ r ∈ Finset.Iic k, (r : ℝ) * (binomialCountPMF k p hp0 hp1 r).toReal = (k : ℝ) * p := by
  have hcongr :
      ∑ r ∈ Finset.Iic k, (r : ℝ) * (binomialCountPMF k p hp0 hp1 r).toReal =
        ∑ r ∈ Finset.Iic k, (r : ℝ) * ((k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r)) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hnn : 0 ≤ (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 r))
        (pow_nonneg (sub_nonneg.2 hp1) (k - r))
    rw [binomialCountPMF_apply, ENNReal.toReal_ofReal hnn]
  rw [hcongr, sum_Iic_mul_binomial]

/-- Probability of at least one insertion at a step (`tex/analysis.tex:56-57`):
$\mathbb{P}(n_r \ge 1) = 1 - (1 - p)^k \le k p$. -/
theorem binomialCountPMF_pos_prob_le (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ r ∈ Finset.Icc 1 k, (binomialCountPMF k p hp0 hp1 r).toReal) = 1 - (1 - p) ^ k ∧
      1 - (1 - p) ^ k ≤ (k : ℝ) * p := by
  have hsum :
      ∑ r ∈ Finset.Icc 1 k, (binomialCountPMF k p hp0 hp1 r).toReal = 1 - (1 - p) ^ k := by
    have hcongr :
        ∑ r ∈ Finset.Icc 1 k, (binomialCountPMF k p hp0 hp1 r).toReal = cbpd 1 k p := by
      rw [cbpd_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hnn : 0 ≤ (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 r))
          (pow_nonneg (sub_nonneg.2 hp1) (k - r))
      rw [binomialCountPMF_apply, ENNReal.toReal_ofReal hnn]
    rw [hcongr, cbpd_one_eq]
  refine ⟨hsum, ?_⟩
  clear hsum
  induction k with
  | zero => simp
  | succ m ih =>
    have hpow : (1 - p) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.2 hp1) (by linarith)
    calc
      1 - (1 - p) ^ (m + 1)
        = (1 - (1 - p) ^ m) + (1 - p) ^ m * p := by ring
      _ ≤ (m : ℝ) * p + 1 * p := add_le_add ih (mul_le_mul_of_nonneg_right hpow hp0)
      _ = ((m + 1 : ℕ) : ℝ) * p := by push_cast; ring

/-- Batch acceptance probability $p_i$ at step `i : Fin D.batches.length` of stream `D`. -/
noncomputable def stepAcceptProb {ι : Type*} [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (i : Fin D.batches.length) : ℝ :=
  batchAcceptProbDirect m ε (D.take (i.1 + 1)) (DataStream.take_succ_batches_ne_nil D i.isLt)

lemma stepAcceptProb_def {ι : Type*} [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (i : Fin D.batches.length) :
    stepAcceptProb m ε D i =
      batchAcceptProbDirect m ε (D.take (i.1 + 1))
        (DataStream.take_succ_batches_ne_nil D i.isLt) := by
  rw [stepAcceptProb]

lemma stepAcceptProb_nonneg {ι : Type*} [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (i : Fin D.batches.length) :
    0 ≤ stepAcceptProb m ε D i :=
  batchAcceptProbDirect_nonneg m ε _ _

lemma stepAcceptProb_le_one {ι : Type*} [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (i : Fin D.batches.length) :
    stepAcceptProb m ε D i ≤ 1 :=
  batchAcceptProbDirect_le_one m ε _ _

lemma stepAcceptProb_eq_div_sum {ι : Type*} [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (i : Fin D.batches.length) :
    stepAcceptProb m ε D i =
      batchWeight m D.batches[i].batch /
        ∑ j : Fin (i.1 + 1),
          batchWeight m D.batches[j.1].batch * damping ε D.batches[i].time D.batches[j.1].time := by
  let D' : DataStream ι := D.take (i.1 + 1)
  have hne' : D'.batches ≠ [] := DataStream.take_succ_batches_ne_nil D i.isLt
  have hlen : D'.batches.length = i.1 + 1 := by
    rw [DataStream.take_batches, List.length_take_of_le (Nat.succ_le_of_lt i.isLt)]
  have hbatches : D'.batches = D.batches.take i.1 ++ [D.batches[i.1]] := by
    rw [DataStream.take_batches, List.take_add_one, List.getElem?_eq_getElem i.isLt,
      Option.toList_some]
  have hne'' : D.batches.take i.1 ++ [D.batches[i.1]] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : D'.batches.getLast hne' = D.batches[i] :=
    (List.getLast_congr hne' hne'' hbatches).trans (List.getLast_append_singleton _)
  have hlastTime : D'.lastTime hne' = D.batches[i].time := by
    rw [DataStream.lastTime_def D' hne', hlast]
  have htot :
      totalDampedWeight m ε D' =
        ∑ j : Fin (i.1 + 1),
          batchWeight m D.batches[j.1].batch *
            damping ε D.batches[i].time D.batches[j.1].time := by
    rw [totalDampedWeight_eq_of_ne_nil m ε D' hne', hlastTime]
    refine (Equiv.sum_comp (finCongr hlen).symm fun j : Fin D'.batches.length ↦
      batchWeight m D'.batches[j].batch *
        damping ε D.batches[i].time D'.batches[j].time).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hjlt : (j : ℕ) < i.1 + 1 := j.isLt
    have hjD : (j : ℕ) < D.batches.length := lt_of_lt_of_le hjlt (Nat.succ_le_of_lt i.isLt)
    have htake : D'.batches[((finCongr hlen).symm j : Fin D'.batches.length)] = D.batches[j.1] := by
      simp only [D', DataStream.take_batches, finCongr_symm_apply, Fin.getElem_fin,
        Fin.val_cast, List.getElem_take]
    rw [htake]
  rw [stepAcceptProb_def, batchAcceptProbDirect_def, hlast, htot]

/-- Expected number of post-initialization reservoir slot insertions
$\sum_{i=2}^{n} k p_i$ across stream `D` (`tex/analysis.tex:56-57`). -/
noncomputable def expectedPostInitInsertions {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι) : ℝ :=
  ∑ i : Fin D.batches.length, (if 0 < i.1 then (k : ℝ) * stepAcceptProb m ε D i else 0)

lemma expectedPostInitInsertions_def {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι) :
    expectedPostInitInsertions m ε k D =
      ∑ i : Fin D.batches.length, (if 0 < i.1 then (k : ℝ) * stepAcceptProb m ε D i else 0) := by
  rw [expectedPostInitInsertions]

lemma expectedPostInitInsertions_eq_sum_binomial {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι) :
    expectedPostInitInsertions m ε k D =
      ∑ i : Fin D.batches.length,
        (if 0 < i.1 then
          ∑ r ∈ Finset.Iic k,
            (r : ℝ) * (binomialCountPMF k (stepAcceptProb m ε D i)
              (stepAcceptProb_nonneg m ε D i) (stepAcceptProb_le_one m ε D i) r).toReal
        else 0) := by
  rw [expectedPostInitInsertions_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [binomialCountPMF_expected_insertions]
  · rfl

/-- Expected number of post-initialization accepted batches ($\mathbb{P}(n_{r,i} \ge 1)$)
across stream `D` (`tex/analysis.tex:56-60`). -/
noncomputable def expectedPostInitAcceptedBatches {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι) : ℝ :=
  ∑ i : Fin D.batches.length, (if 0 < i.1 then 1 - (1 - stepAcceptProb m ε D i) ^ k else 0)

lemma expectedPostInitAcceptedBatches_def {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι) :
    expectedPostInitAcceptedBatches m ε k D =
      ∑ i : Fin D.batches.length,
        (if 0 < i.1 then 1 - (1 - stepAcceptProb m ε D i) ^ k else 0) := by
  rw [expectedPostInitAcceptedBatches]

lemma expectedPostInitAcceptedBatches_eq_sum_binomial {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι) :
    expectedPostInitAcceptedBatches m ε k D =
      ∑ i : Fin D.batches.length,
        (if 0 < i.1 then
          ∑ r ∈ Finset.Icc 1 k,
            (binomialCountPMF k (stepAcceptProb m ε D i)
              (stepAcceptProb_nonneg m ε D i) (stepAcceptProb_le_one m ε D i) r).toReal
        else 0) := by
  rw [expectedPostInitAcceptedBatches_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · rw [(binomialCountPMF_pos_prob_le k (stepAcceptProb_nonneg m ε D i)
      (stepAcceptProb_le_one m ε D i)).1]
  · rfl

theorem expectedPostInitAcceptedBatches_le_insertions {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι) :
    expectedPostInitAcceptedBatches m ε k D ≤ expectedPostInitInsertions m ε k D := by
  rw [expectedPostInitAcceptedBatches_def, expectedPostInitInsertions_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · exact (binomialCountPMF_pos_prob_le k (stepAcceptProb_nonneg m ε D i)
      (stepAcceptProb_le_one m ε D i)).2
  · exact le_rfl

/-- Expected post-initialization pattern-selection operation count when each of the `n_r`
insertions draws an instance from `B_i` (cost `searchCost B_i.length`) and one pattern
(cost `sample1Cost`) (`tex/analysis.tex:59-60`). -/
noncomputable def expectedAlg1SelectOps {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι)
    (searchCost : ℕ → ℝ) (sample1Cost : ℝ) : ℝ :=
  ∑ i : Fin D.batches.length,
    (if 0 < i.1 then
      ((k : ℝ) * stepAcceptProb m ε D i) * (searchCost D.batches[i].batch.length + sample1Cost)
    else 0)

theorem expectedAlg1SelectOps_le {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι)
    (searchCost : ℕ → ℝ) (sample1Cost searchMax : ℝ)
    (hmax : ∀ i : Fin D.batches.length, searchCost D.batches[i].batch.length ≤ searchMax) :
    expectedAlg1SelectOps m ε k D searchCost sample1Cost ≤
      expectedPostInitInsertions m ε k D * (searchMax + sample1Cost) := by
  rw [expectedAlg1SelectOps, expectedPostInitInsertions_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · have hmul : 0 ≤ (k : ℝ) * stepAcceptProb m ε D i :=
      mul_nonneg (Nat.cast_nonneg k) (stepAcceptProb_nonneg m ε D i)
    gcongr
    exact hmax i
  · simp

/-- Expected post-initialization pattern-selection operation count when each accepted batch
(`n_r ≥ 1`) performs `k` instance selections and one `k`-pattern batch draw (`sampleKCost`)
(`tex/analysis.tex:60-61`). -/
noncomputable def expectedMultiSelectOps {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι)
    (searchCost : ℕ → ℝ) (sampleKCost : ℝ) : ℝ :=
  ∑ i : Fin D.batches.length,
    (if 0 < i.1 then
      (1 - (1 - stepAcceptProb m ε D i) ^ k) *
        ((k : ℝ) * searchCost D.batches[i].batch.length + sampleKCost)
    else 0)

theorem expectedMultiSelectOps_le {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (ε : ℝ) (k : ℕ) (D : DataStream ι)
    (searchCost : ℕ → ℝ) (sampleKCost searchMax : ℝ)
    (hmax : ∀ i : Fin D.batches.length, searchCost D.batches[i].batch.length ≤ searchMax)
    (hcost : 0 ≤ (k : ℝ) * searchMax + sampleKCost) :
    expectedMultiSelectOps m ε k D searchCost sampleKCost ≤
        expectedPostInitAcceptedBatches m ε k D * ((k : ℝ) * searchMax + sampleKCost) ∧
      expectedPostInitAcceptedBatches m ε k D * ((k : ℝ) * searchMax + sampleKCost) ≤
        expectedPostInitInsertions m ε k D * ((k : ℝ) * searchMax + sampleKCost) := by
  refine ⟨?_, mul_le_mul_of_nonneg_right
    (expectedPostInitAcceptedBatches_le_insertions m ε k D) hcost⟩
  rw [expectedMultiSelectOps, expectedPostInitAcceptedBatches_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with hi
  · have hpos : 0 ≤ 1 - (1 - stepAcceptProb m ε D i) ^ k := by
      have hp0 := stepAcceptProb_nonneg m ε D i
      have hp1 := stepAcceptProb_le_one m ε D i
      exact sub_nonneg.2 (pow_le_one₀ (sub_nonneg.2 hp1) (by linarith))
    gcongr
    exact hmax i
  · simp

theorem stepAcceptProb_landmark_eq_inv {ι : Type*} [DecidableEq ι]
    {m : NormUtility} {D : DataStream ι} {w : ℝ} (hw : 0 < w)
    (hconst : ∀ i : Fin D.batches.length, batchWeight m D.batches[i].batch = w)
    (i : Fin D.batches.length) :
    stepAcceptProb m 0 D i = 1 / ((i.1 + 1 : ℕ) : ℝ) := by
  rw [stepAcceptProb_eq_div_sum]
  have hsum :
      (∑ j : Fin (i.1 + 1),
          batchWeight m D.batches[j.1].batch * damping 0 D.batches[i].time D.batches[j.1].time) =
        ((i.1 + 1 : ℕ) : ℝ) * w := by
    calc
      (∑ j : Fin (i.1 + 1),
          batchWeight m D.batches[j.1].batch * damping 0 D.batches[i].time D.batches[j.1].time)
        = ∑ j : Fin (i.1 + 1), w := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : j.1 < D.batches.length := lt_of_lt_of_le j.isLt (Nat.succ_le_of_lt i.isLt)
          rw [damping_zero_factor, mul_one]
          exact hconst ⟨j.1, hj⟩
      _ = ((i.1 + 1 : ℕ) : ℝ) * w := by simp
  rw [hconst i, hsum]
  field_simp [hw.ne']

private lemma sum_ite_pos_inv_eq_harmonic_sub_one {n : ℕ} (hn : 0 < n) :
    (∑ i : Fin n, (if 0 < i.1 then (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) else 0)) =
      (harmonic n : ℝ) - 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [harmonic_succ, harmonic_zero]
  | succ m hm ih =>
    rw [Fin.sum_univ_castSucc]
    have hpos : 0 < m := hm
    have hlast : (if 0 < m then (1 : ℝ) / ((m + 1 : ℕ) : ℝ) else 0) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
      simp [hpos, one_div]
    have hhead :
        (∑ i : Fin m,
          (if 0 < (Fin.castSucc i).1 then (1 : ℝ) / (((Fin.castSucc i).1 + 1 : ℕ) : ℝ)
          else 0)) = (harmonic m : ℝ) - 1 := by
      simpa using ih
    rw [hhead]
    simp only [Fin.val_last]
    rw [hlast, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    ring

/-- Sharp expected post-initialization insertion count $k(H_n - 1) = \Theta(k \log n)$ for any
equal-weight landmark stream ($\varepsilon = 0$, $w > 0$), repairing the spurious $k^2 \log(|D|/k)$
formula at `tex/analysis.tex:56-57`. -/
theorem expectedPostInitInsertions_landmark_const {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (k : ℕ) (D : DataStream ι) (hne : D.batches ≠ [])
    {w : ℝ} (hw : 0 < w)
    (hconst : ∀ i : Fin D.batches.length, batchWeight m D.batches[i].batch = w) :
    expectedPostInitInsertions m 0 k D =
        (k : ℝ) * ((harmonic D.batches.length : ℝ) - 1) ∧
      (k : ℝ) * (Real.log ((D.batches.length : ℝ) + 1) - 1) ≤
        expectedPostInitInsertions m 0 k D ∧
      expectedPostInitInsertions m 0 k D ≤ (k : ℝ) * Real.log (D.batches.length : ℝ) := by
  have hn : 0 < D.batches.length := List.length_pos_of_ne_nil hne
  have hexact :
      expectedPostInitInsertions m 0 k D =
        (k : ℝ) * ((harmonic D.batches.length : ℝ) - 1) := by
    rw [expectedPostInitInsertions_def]
    calc
      (∑ i : Fin D.batches.length, (if 0 < i.1 then (k : ℝ) * stepAcceptProb m 0 D i else 0))
        = ∑ i : Fin D.batches.length,
            (k : ℝ) * (if 0 < i.1 then (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · rw [stepAcceptProb_landmark_eq_inv hw hconst i]
          · simp
      _ = (k : ℝ) * ∑ i : Fin D.batches.length,
            (if 0 < i.1 then (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) else 0) := by rw [← Finset.mul_sum]
      _ = (k : ℝ) * ((harmonic D.batches.length : ℝ) - 1) := by
          congr 1
          exact sum_ite_pos_inv_eq_harmonic_sub_one hn
  refine ⟨hexact, ?_, ?_⟩
  · rw [hexact]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    have hlog := log_add_one_le_harmonic D.batches.length
    push_cast at hlog
    linarith
  · rw [hexact]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    linarith [harmonic_le_one_add_log D.batches.length]

theorem expectedPostInitAcceptedBatches_landmark_const_le {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (k : ℕ) (D : DataStream ι) (hne : D.batches ≠ [])
    {w : ℝ} (hw : 0 < w)
    (hconst : ∀ i : Fin D.batches.length, batchWeight m D.batches[i].batch = w) :
    expectedPostInitAcceptedBatches m 0 k D ≤
        (k : ℝ) * ((harmonic D.batches.length : ℝ) - 1) ∧
      expectedPostInitAcceptedBatches m 0 k D ≤ (k : ℝ) * Real.log (D.batches.length : ℝ) := by
  have h := expectedPostInitInsertions_landmark_const m k D hne hw hconst
  have hle := expectedPostInitAcceptedBatches_le_insertions m 0 k D
  exact ⟨hle.trans h.1.le, hle.trans h.2.2⟩

theorem expectedAlg1SelectOps_landmark_const_le {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (k : ℕ) (D : DataStream ι) (hne : D.batches ≠ [])
    {w : ℝ} (hw : 0 < w)
    (hconst : ∀ i : Fin D.batches.length, batchWeight m D.batches[i].batch = w)
    (searchCost : ℕ → ℝ) (sample1Cost searchMax : ℝ)
    (hmax : ∀ i : Fin D.batches.length, searchCost D.batches[i].batch.length ≤ searchMax)
    (hcost : 0 ≤ searchMax + sample1Cost) :
    expectedAlg1SelectOps m 0 k D searchCost sample1Cost ≤
        (k : ℝ) * ((harmonic D.batches.length : ℝ) - 1) * (searchMax + sample1Cost) ∧
      expectedAlg1SelectOps m 0 k D searchCost sample1Cost ≤
        (k : ℝ) * Real.log (D.batches.length : ℝ) * (searchMax + sample1Cost) := by
  have h := expectedPostInitInsertions_landmark_const m k D hne hw hconst
  have hle := expectedAlg1SelectOps_le m 0 k D searchCost sample1Cost searchMax hmax
  refine ⟨?_, ?_⟩
  · simpa [h.1] using hle
  · exact hle.trans (mul_le_mul_of_nonneg_right h.2.2 hcost)

theorem expectedMultiSelectOps_landmark_const_le {ι : Type*} [DecidableEq ι]
    (m : NormUtility) (k : ℕ) (D : DataStream ι) (hne : D.batches ≠ [])
    {w : ℝ} (hw : 0 < w)
    (hconst : ∀ i : Fin D.batches.length, batchWeight m D.batches[i].batch = w)
    (searchCost : ℕ → ℝ) (sampleKCost searchMax : ℝ)
    (hmax : ∀ i : Fin D.batches.length, searchCost D.batches[i].batch.length ≤ searchMax)
    (hcost : 0 ≤ (k : ℝ) * searchMax + sampleKCost) :
    expectedMultiSelectOps m 0 k D searchCost sampleKCost ≤
        (k : ℝ) * ((harmonic D.batches.length : ℝ) - 1) * ((k : ℝ) * searchMax + sampleKCost) ∧
      expectedMultiSelectOps m 0 k D searchCost sampleKCost ≤
        (k : ℝ) * Real.log (D.batches.length : ℝ) * ((k : ℝ) * searchMax + sampleKCost) := by
  have h := expectedPostInitInsertions_landmark_const m k D hne hw hconst
  have hle := expectedMultiSelectOps_le m 0 k D searchCost sampleKCost searchMax hmax hcost
  have hchain := hle.1.trans hle.2
  refine ⟨?_, ?_⟩
  · simpa [h.1] using hchain
  · exact hchain.trans (mul_le_mul_of_nonneg_right h.2.2 hcost)

end InsertionBounds

section ClassificationAndNonVacuity

/-- Binary feature coordinate `d[j] = 1` if `S j ≤ γ` else `0` for `j : Fin k`
(`tex/experiments.tex:142`). -/
def binarizeFeature {ι : Type*} [DecidableEq ι] {k : ℕ}
    (S : Fin k → Pattern ι) (γ : Pattern ι) (j : Fin k) : ℕ :=
  if S j ≤ γ then 1 else 0

lemma binarizeFeature_def {ι : Type*} [DecidableEq ι] {k : ℕ}
    (S : Fin k → Pattern ι) (γ : Pattern ι) (j : Fin k) :
    binarizeFeature S γ j = if S j ≤ γ then 1 else 0 := by
  rw [binarizeFeature]

@[simp]
lemma binarizeFeature_le_one {ι : Type*} [DecidableEq ι] {k : ℕ}
    (S : Fin k → Pattern ι) (γ : Pattern ι) (j : Fin k) :
    binarizeFeature S γ j ≤ 1 := by
  rw [binarizeFeature_def]
  split_ifs <;> decide

/-- Binarized labeled representation `(d[1..k], c)` of an instance `γ` with class label `c`
under reservoir `S` (`tex/experiments.tex:142`). -/
def binarizeLabeledInstance {ι C : Type*} [DecidableEq ι] {k : ℕ}
    (S : Fin k → Pattern ι) (γ : Pattern ι) (c : C) : (Fin k → ℕ) × C :=
  (binarizeFeature S γ, c)

@[simp]
lemma binarizeLabeledInstance_fst {ι C : Type*} [DecidableEq ι] {k : ℕ}
    (S : Fin k → Pattern ι) (γ : Pattern ι) (c : C) :
    (binarizeLabeledInstance S γ c).1 = binarizeFeature S γ := by
  rw [binarizeLabeledInstance]

@[simp]
lemma binarizeLabeledInstance_snd {ι C : Type*} [DecidableEq ι] {k : ℕ}
    (S : Fin k → Pattern ι) (γ : Pattern ι) (c : C) :
    (binarizeLabeledInstance S γ c).2 = c := by
  rw [binarizeLabeledInstance]

/-- Average accuracy $\mathrm{AvgAcc} = \frac{1}{n} \sum_{i=0}^{n-1} \mathrm{Acc}(t_i)$ over
`n` timestamps (`tex/experiments.tex:153-154`). -/
noncomputable def avgAccuracy (n : ℕ) (acc : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, acc i) / (n : ℝ)

lemma avgAccuracy_def (n : ℕ) (acc : Fin n → ℝ) :
    avgAccuracy n acc = (∑ i : Fin n, acc i) / (n : ℝ) := by
  rw [avgAccuracy]

lemma avgAccuracy_nonneg {n : ℕ} (acc : Fin n → ℝ) (hacc : ∀ i, 0 ≤ acc i) :
    0 ≤ avgAccuracy n acc := by
  rw [avgAccuracy_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hacc i) (Nat.cast_nonneg n)

lemma avgAccuracy_le_one {n : ℕ} (hn : 0 < n) (acc : Fin n → ℝ) (hacc : ∀ i, acc i ≤ 1) :
    avgAccuracy n acc ≤ 1 := by
  rw [avgAccuracy_def]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  refine div_le_one_of_le₀ ?_ hnpos.le
  calc
    ∑ i : Fin n, acc i ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ hacc i
    _ = (n : ℝ) := by simp

private lemma sum_fin_two_rs {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, hn ▸ Nat.zero_lt_two⟩ + f ⟨1, hn ▸ Nat.one_lt_two⟩ := by
  subst hn
  exact Fin.sum_univ_two f

private lemma sum_fin_one_rs {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 1)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, hn ▸ Nat.zero_lt_one⟩ := by
  subst hn
  exact Fin.sum_univ_one f

/-- Joint non-vacuity witness on a damped (`ε = 1 / 10 ∈ [0, 1]`) sequential stream with
`NormUtility.area` and `k = 3`, showing both `prop_step1_soundness` and
`prop_soundness_eq_targetPatternProb` hold jointly on a non-degenerate stream. -/
theorem prop_soundness_damped_seq_example (j : Fin 3) :
    let A : Itemset (Fin 3) := ⟨{0}, by simp⟩
    let B : Itemset (Fin 3) := ⟨{1}, by simp⟩
    let C : Itemset (Fin 3) := ⟨{2}, by simp⟩
    let φ : Pattern (Fin 3) := ⟨[A, C], by simp⟩
    let γ₁ : Pattern (Fin 3) := ⟨[A, B, C], by simp⟩
    let γ₂ : Pattern (Fin 3) := ⟨[B, C], by simp⟩
    let D : DataStream (Fin 3) :=
      { batches := [⟨1, [.unweighted γ₁]⟩, ⟨2, [.unweighted γ₂]⟩]
        strictMono_time := by
          intro a b hab
          have ha : a.1 < 2 := a.isLt
          have hb : b.1 < 2 := b.isLt
          have h0 : a.1 = 0 := by change a.1 < b.1 at hab; omega
          have h1 : b.1 = 1 := by change a.1 < b.1 at hab; omega
          simp [h0, h1] }
    D.batches ≠ [] ∧
    (0 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 ∧
    0 < totalDampedWeight NormUtility.area (1 / 10 : ℝ) D ∧
    ((rpsRun NormUtility.area (1 / 10 : ℝ) 3 D).map
      (Option.map fun S ↦ (S j).1)) (some 0) =
      ENNReal.ofReal
        ((batchWeight NormUtility.area (D.batches[0]'(by simp [D])).batch *
            damping (1 / 10 : ℝ) (D.lastTime (by simp [D]))
              (D.batches[0]'(by simp [D])).time) /
          totalDampedWeight NormUtility.area (1 / 10 : ℝ) D) ∧
    ((rpsRun NormUtility.area (1 / 10 : ℝ) 3 D).map
      (Option.map fun S ↦ (S j).2)) (some φ) =
      ENNReal.ofReal (targetPatternProb NormUtility.area (1 / 10 : ℝ) D φ) := by
  intro A B C φ γ₁ γ₂ D
  have hne : D.batches ≠ [] := by simp [D]
  have hpos : 0 < totalDampedWeight NormUtility.area (1 / 10 : ℝ) D := by
    rw [totalDampedWeight_eq_of_ne_nil _ _ _ hne, sum_fin_two_rs (by simp [D])]
    have hw0 : (0 : ℝ) ≤ batchWeight NormUtility.area (D.batches[0]'(by simp [D])).batch *
        damping (1 / 10 : ℝ) (D.lastTime hne) (D.batches[0]'(by simp [D])).time :=
      mul_nonneg (batchWeight_nonneg _ _) (damping_nonneg _ _ _)
    have hw1 : (0 : ℝ) < batchWeight NormUtility.area (D.batches[1]'(by simp [D])).batch *
        damping (1 / 10 : ℝ) (D.lastTime hne) (D.batches[1]'(by simp [D])).time := by
      refine mul_pos ?_ (damping_pos _ _ _)
      rw [batchWeight_def, sum_fin_one_rs (by simp [D])]
      rw [instanceWeight_def]
      refine Finset.sum_pos' (fun ψ _ ↦ NormUtility.measure_nonneg _ _ _)
        ⟨γ₂, by simp [D], ?_⟩
      change 0 < NormUtility.area.measure γ₂ (.unweighted γ₂)
      rw [NormUtility.measure_area_unweighted le_rfl]
      exact Nat.cast_pos.2 γ₂.norm_pos
    exact add_pos_of_nonneg_of_pos hw0 hw1
  refine ⟨hne, by norm_num, by norm_num, hpos, ?_, ?_⟩
  · exact prop_step1_soundness NormUtility.area (1 / 10 : ℝ) 3 D hne hpos ⟨0, by simp [D]⟩ j
  · exact prop_soundness_eq_targetPatternProb NormUtility.area (1 / 10 : ℝ) 3 D hpos j φ

/-- Joint non-vacuity witness on a weighted itemset stream (`WeightedItemset`,
`NormUtility.invArea`, damping `ε = 1 / 10 ∈ [0, 1]`, `k = 3`). -/
theorem prop_soundness_weighted_example (j : Fin 3) :
    let X₁ : Itemset (Fin 3) := ⟨{0, 1}, by simp⟩
    let X₂ : Itemset (Fin 3) := ⟨{1, 2}, by simp⟩
    let φ : Pattern (Fin 3) := Pattern.singleton ⟨{1}, by simp⟩
    let tx₁ : WeightedItemset (Fin 3) := ⟨X₁, fun _ ↦ 2, fun _ _ ↦ by norm_num⟩
    let tx₂ : WeightedItemset (Fin 3) := ⟨X₂, fun _ ↦ 3, fun _ _ ↦ by norm_num⟩
    let D : DataStream (Fin 3) :=
      { batches := [⟨1, [.weighted tx₁]⟩, ⟨2, [.weighted tx₂]⟩]
        strictMono_time := by
          intro a b hab
          have ha : a.1 < 2 := a.isLt
          have hb : b.1 < 2 := b.isLt
          have h0 : a.1 = 0 := by change a.1 < b.1 at hab; omega
          have h1 : b.1 = 1 := by change a.1 < b.1 at hab; omega
          simp [h0, h1] }
    D.batches ≠ [] ∧
    0 < totalDampedWeight NormUtility.invArea (1 / 10 : ℝ) D ∧
    ((rpsRun NormUtility.invArea (1 / 10 : ℝ) 3 D).map
      (Option.map fun S ↦ (S j).2)) (some φ) =
      ENNReal.ofReal (targetPatternProb NormUtility.invArea (1 / 10 : ℝ) D φ) := by
  intro X₁ X₂ φ tx₁ tx₂ D
  have hne : D.batches ≠ [] := by simp [D]
  have hpos : 0 < totalDampedWeight NormUtility.invArea (1 / 10 : ℝ) D := by
    rw [totalDampedWeight_eq_of_ne_nil _ _ _ hne, sum_fin_two_rs (by simp [D])]
    have hw0 : (0 : ℝ) ≤ batchWeight NormUtility.invArea (D.batches[0]'(by simp [D])).batch *
        damping (1 / 10 : ℝ) (D.lastTime hne) (D.batches[0]'(by simp [D])).time :=
      mul_nonneg (batchWeight_nonneg _ _) (damping_nonneg _ _ _)
    have hw1 : (0 : ℝ) < batchWeight NormUtility.invArea (D.batches[1]'(by simp [D])).batch *
        damping (1 / 10 : ℝ) (D.lastTime hne) (D.batches[1]'(by simp [D])).time := by
      refine mul_pos ?_ (damping_pos _ _ _)
      rw [batchWeight_def, sum_fin_one_rs (by simp [D]), instanceWeight_def]
      refine Finset.sum_pos' (fun ψ _ ↦ NormUtility.measure_nonneg _ _ _)
        ⟨Pattern.singleton X₂, by simp [D, tx₂], ?_⟩
      change 0 < NormUtility.invArea.measure (Pattern.singleton X₂) (.weighted tx₂)
      rw [NormUtility.measure_haui_weighted]
      refine div_pos ?_ (Nat.cast_pos.2 (Pattern.singleton X₂).norm_pos)
      exact StreamInstance.unitUtility_pos_of_le (by simp [tx₂])
    exact add_pos_of_nonneg_of_pos hw0 hw1
  refine ⟨hne, hpos, ?_⟩
  exact prop_soundness_eq_targetPatternProb NormUtility.invArea (1 / 10 : ℝ) 3 D hpos j φ

end ClassificationAndNonVacuity

end Papers.arxiv_2411_00074

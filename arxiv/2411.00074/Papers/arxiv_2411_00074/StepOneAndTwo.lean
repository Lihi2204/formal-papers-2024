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

public import Papers.arxiv_2411_00074.Utilities
public import TauCeti.Probability.Distributions.Binomial.Tail
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Steps 1 and 2: Batch Acceptance, CBPD-IBF Equivalence, and Inverse IBF Sampler

Formalizes Step 1 (normalization constant $Z_i$, Syncing With The Past batch acceptance
probability, and `prop:dampedWindow`) and Step 2 (the Cumulative Binomial Probability
Distribution `cbpd`, equivalence `prop:CBPD-IBF` with `TauCeti.regularizedIncompleteBeta`, the
inverse IBF quantile count `invIBFCount` from `def:inverse_ibf`, its exact pushforward
equivalence to `ProbabilityTheory.binomial` under `MeasureTheory.volume` restricted to `[0, 1)`,
and the `PMF` wrapper `binomialCountPMF`). All declarations use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_00074.normConst`, `Papers.arxiv_2411_00074.batchAcceptProbSWTP`,
  `Papers.arxiv_2411_00074.batchAcceptProbDirect`,
  `Papers.arxiv_2411_00074.prop_dampedWindow` — Step 1 normalization and batch acceptance.
* `Papers.arxiv_2411_00074.cbpd`, `Papers.arxiv_2411_00074.prop_cbpd_eq_ibf`,
  `Papers.arxiv_2411_00074.cbpd_eq_binomial_tail` — Step 2 CBPD and IBF equivalence.
* `Papers.arxiv_2411_00074.invIBFCount`, `Papers.arxiv_2411_00074.volume_invIBFCount_eq`,
  `Papers.arxiv_2411_00074.map_invIBFCount_volume_eq_binomial`,
  `Papers.arxiv_2411_00074.binomialCountPMF` — inverse IBF quantile sampler and pushforward
  equality to the binomial law.

## Source correspondence

* `tex/contribution.tex:23-60` — Step 1, SWTP update, and Property `prop:dampedWindow`.
* `tex/contribution.tex:76-130` — Step 2, Equation `eq:binom` (`cbpd`), IBF definition,
  Property `prop:CBPD-IBF`, and Definition `def:inverse_ibf`.

## Formalization Notes

None in this module (the algorithmic discrepancy in `alg:spasx` line 7 is treated in the main
sampler module).
-/

public section

namespace Papers.arxiv_2411_00074

section StepOne

variable {ι : Type*}

/-- Exponentially damped normalization constant
$Z = \sum_{j} \omega_m(\mathbf{B}_j) e^{\varepsilon t_j}$ (`tex/contribution.tex:53`). -/
noncomputable def normConst [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (batches : List (TimedBatch ι)) : ℝ :=
  ∑ j : Fin batches.length, batchWeight m batches[j].batch * Real.exp (ε * batches[j].time)

lemma normConst_def [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (batches : List (TimedBatch ι)) :
    normConst m ε batches =
      ∑ j : Fin batches.length,
        batchWeight m batches[j].batch * Real.exp (ε * batches[j].time) := by
  rw [normConst]

@[simp]
lemma normConst_nil [DecidableEq ι] (m : NormUtility) (ε : ℝ) :
    normConst m ε ([] : List (TimedBatch ι)) = 0 := by
  simp [normConst_def]

lemma normConst_take_zero [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (batches : List (TimedBatch ι)) :
    normConst m ε (batches.take 0) = 0 := by
  simp

lemma normConst_nonneg [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (batches : List (TimedBatch ι)) :
    0 ≤ normConst m ε batches := by
  rw [normConst_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (batchWeight_nonneg m _) (Real.exp_pos _).le

lemma normConst_zero_damping [DecidableEq ι] (m : NormUtility)
    (batches : List (TimedBatch ι)) :
    normConst m 0 batches = ∑ j : Fin batches.length, batchWeight m batches[j].batch := by
  simp [normConst_def]

lemma normConst_append_singleton [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (batches : List (TimedBatch ι)) (tb : TimedBatch ι) :
    normConst m ε (batches ++ [tb]) =
      normConst m ε batches + batchWeight m tb.batch * Real.exp (ε * tb.time) := by
  rw [normConst_def, normConst_def]
  have hlen : (batches ++ [tb]).length = batches.length + 1 := by simp
  have hsum :
      (∑ j : Fin (batches ++ [tb]).length,
          batchWeight m (batches ++ [tb])[j].batch *
            Real.exp (ε * (batches ++ [tb])[j].time)) =
        ∑ j : Fin (batches.length + 1),
          batchWeight m (batches ++ [tb])[((finCongr hlen).symm j)].batch *
            Real.exp (ε * (batches ++ [tb])[((finCongr hlen).symm j)].time) :=
    (Equiv.sum_comp (finCongr hlen).symm fun j : Fin (batches ++ [tb]).length ↦
      batchWeight m (batches ++ [tb])[j].batch *
        Real.exp (ε * (batches ++ [tb])[j].time)).symm
  rw [hsum, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) < batches.length := j.isLt
    simp [Fin.getElem_fin, List.getElem_append_left hj]
  · simp [Fin.getElem_fin]

lemma normConst_take_succ [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (batches : List (TimedBatch ι)) {i : ℕ} (hi : i < batches.length) :
    normConst m ε (batches.take (i + 1)) =
      normConst m ε (batches.take i) +
        batchWeight m batches[i].batch * Real.exp (ε * batches[i].time) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    normConst_append_singleton]

lemma normConst_take_mono [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (batches : List (TimedBatch ι)) {a b : ℕ} (hab : a ≤ b) :
    normConst m ε (batches.take a) ≤ normConst m ε (batches.take b) := by
  induction hab with
  | refl => exact le_rfl
  | @step n _ ih =>
    by_cases hn : n < batches.length
    · rw [normConst_take_succ m ε batches hn]
      exact le_add_of_le_of_nonneg ih (mul_nonneg (batchWeight_nonneg m _) (Real.exp_pos _).le)
    · have htake : batches.take (n + 1) = batches.take n := by
        have hlen : batches.length ≤ n := Nat.le_of_not_lt hn
        rw [List.take_of_length_le hlen, List.take_of_length_le (Nat.le_succ_of_le hlen)]
      rwa [htake]

lemma normConst_take_pos_of_pos [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    {batches : List (TimedBatch ι)} {j n : ℕ} (hj : j < batches.length) (hjn : j < n)
    (hw : 0 < batchWeight m batches[j].batch) :
    0 < normConst m ε (batches.take n) := by
  rw [normConst_def]
  have hjlen : j < (batches.take n).length := by
    rw [List.length_take]
    exact lt_min hjn hj
  let jfin : Fin (batches.take n).length := ⟨j, hjlen⟩
  refine Finset.sum_pos' (fun i _ ↦
      mul_nonneg (batchWeight_nonneg m _) (Real.exp_pos _).le) ⟨jfin, Finset.mem_univ _, ?_⟩
  have htake : (batches.take n)[jfin] = batches[j] := List.getElem_take
  rw [htake]
  exact mul_pos hw (Real.exp_pos _)

theorem normConst_eq_totalDampedWeight_mul_exp [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (hne : D.batches ≠ []) :
    normConst m ε D.batches = totalDampedWeight m ε D * Real.exp (ε * D.lastTime hne) := by
  rw [normConst_def, totalDampedWeight_eq_of_ne_nil m ε D hne, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, damping_mul_exp, mul_comm D.batches[j].time ε,
    mul_comm (D.lastTime hne) ε, div_mul_cancel₀ _ (Real.exp_pos _).ne']

/-- SWTP batch acceptance probability
$\omega_m(\mathbf{B}_i) e^{\varepsilon t_i} /
(Z_{i-1} + \omega_m(\mathbf{B}_i) e^{\varepsilon t_i})$ (`tex/contribution.tex:53`). -/
noncomputable def batchAcceptProbSWTP [DecidableEq ι] (m : NormUtility) (ε zPrev : ℝ)
    (tb : TimedBatch ι) : ℝ :=
  (batchWeight m tb.batch * Real.exp (ε * tb.time)) /
    (zPrev + batchWeight m tb.batch * Real.exp (ε * tb.time))

lemma batchAcceptProbSWTP_def [DecidableEq ι] (m : NormUtility) (ε zPrev : ℝ)
    (tb : TimedBatch ι) :
    batchAcceptProbSWTP m ε zPrev tb =
      (batchWeight m tb.batch * Real.exp (ε * tb.time)) /
        (zPrev + batchWeight m tb.batch * Real.exp (ε * tb.time)) := by
  rw [batchAcceptProbSWTP]

lemma batchAcceptProbSWTP_nonneg [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    {zPrev : ℝ} (hz : 0 ≤ zPrev) (tb : TimedBatch ι) :
    0 ≤ batchAcceptProbSWTP m ε zPrev tb := by
  rw [batchAcceptProbSWTP_def]
  have hw : 0 ≤ batchWeight m tb.batch * Real.exp (ε * tb.time) :=
    mul_nonneg (batchWeight_nonneg m _) (Real.exp_pos _).le
  exact div_nonneg hw (add_nonneg hz hw)

lemma batchAcceptProbSWTP_le_one [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    {zPrev : ℝ} (hz : 0 ≤ zPrev) (tb : TimedBatch ι) :
    batchAcceptProbSWTP m ε zPrev tb ≤ 1 := by
  rw [batchAcceptProbSWTP_def]
  have hw : 0 ≤ batchWeight m tb.batch * Real.exp (ε * tb.time) :=
    mul_nonneg (batchWeight_nonneg m _) (Real.exp_pos _).le
  exact div_le_one_of_le₀ (le_add_of_nonneg_left hz) (add_nonneg hz hw)

lemma one_sub_batchAcceptProbSWTP [DecidableEq ι] (m : NormUtility) (ε zPrev : ℝ)
    (tb : TimedBatch ι)
    (hden : zPrev + batchWeight m tb.batch * Real.exp (ε * tb.time) ≠ 0) :
    1 - batchAcceptProbSWTP m ε zPrev tb =
      zPrev / (zPrev + batchWeight m tb.batch * Real.exp (ε * tb.time)) := by
  rw [batchAcceptProbSWTP_def]
  field_simp [hden]
  ring

lemma one_sub_batchAcceptProbSWTP_of_pos [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    {zPrev : ℝ} (hz : 0 < zPrev) (tb : TimedBatch ι) :
    1 - batchAcceptProbSWTP m ε zPrev tb =
      zPrev / (zPrev + batchWeight m tb.batch * Real.exp (ε * tb.time)) := by
  refine one_sub_batchAcceptProbSWTP m ε zPrev tb ?_
  have hw : 0 ≤ batchWeight m tb.batch * Real.exp (ε * tb.time) :=
    mul_nonneg (batchWeight_nonneg m _) (Real.exp_pos _).le
  linarith

/-- Direct batch acceptance probability
$\omega_m(\mathbf{B}_j) / \sum_{i=1}^j \omega_m(\mathbf{B}_i)
\nabla_\varepsilon(t_j, t_i)$ (`tex/contribution.tex:23`). -/
noncomputable def batchAcceptProbDirect [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (hne : D.batches ≠ []) : ℝ :=
  batchWeight m (D.batches.getLast hne).batch / totalDampedWeight m ε D

lemma batchAcceptProbDirect_def [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (hne : D.batches ≠ []) :
    batchAcceptProbDirect m ε D hne =
      batchWeight m (D.batches.getLast hne).batch / totalDampedWeight m ε D := by
  rw [batchAcceptProbDirect]

lemma batchAcceptProbDirect_nonneg [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (hne : D.batches ≠ []) :
    0 ≤ batchAcceptProbDirect m ε D hne := by
  rw [batchAcceptProbDirect_def]
  exact div_nonneg (batchWeight_nonneg m _) (totalDampedWeight_nonneg m ε D)

lemma batchAcceptProbDirect_le_one [DecidableEq ι] (m : NormUtility) (ε : ℝ)
    (D : DataStream ι) (hne : D.batches ≠ []) :
    batchAcceptProbDirect m ε D hne ≤ 1 := by
  rw [batchAcceptProbDirect_def]
  refine div_le_one_of_le₀ ?_ (totalDampedWeight_nonneg m ε D)
  rw [totalDampedWeight_eq_of_ne_nil m ε D hne, DataStream.lastTime_def D hne]
  have hlen : 0 < D.batches.length := List.length_pos_of_ne_nil hne
  let lastIdx : Fin D.batches.length := ⟨D.batches.length - 1, Nat.sub_lt hlen Nat.zero_lt_one⟩
  have hlast : D.batches[lastIdx] = D.batches.getLast hne := by
    simp [lastIdx, List.getLast_eq_getElem]
  have hterm :
      batchWeight m (D.batches.getLast hne).batch =
        batchWeight m D.batches[lastIdx].batch *
          damping ε (D.batches.getLast hne).time D.batches[lastIdx].time := by
    rw [hlast, damping_self, mul_one]
  rw [hterm]
  exact Finset.single_le_sum (fun (j : Fin D.batches.length) _ ↦
    mul_nonneg (batchWeight_nonneg m D.batches[j].batch)
      (damping_nonneg ε (D.batches.getLast hne).time D.batches[j].time))
    (Finset.mem_univ lastIdx)

lemma DataStream.take_succ_batches_ne_nil (D : DataStream ι) {i : ℕ}
    (hi : i < D.batches.length) :
    (D.take (i + 1)).batches ≠ [] := by
  rw [DataStream.take_batches, ← List.length_pos_iff_ne_nil, List.length_take]
  exact lt_min (Nat.succ_pos i) (Nat.zero_lt_of_lt hi)

/-- Property 1 (`prop:dampedWindow`, `tex/contribution.tex:49-54`): the SWTP normalization
constant updates additively by $\omega_m(\mathbf{B}_i) e^{\varepsilon t_i}$ starting from
$Z_0 = 0$, and matches the direct damped acceptance probability on `D.take (i + 1)`. -/
theorem prop_dampedWindow [DecidableEq ι] (m : NormUtility) (ε : ℝ) (D : DataStream ι)
    {i : ℕ} (hi : i < D.batches.length) :
    let D' : DataStream ι := D.take (i + 1)
    let hne' : D'.batches ≠ [] := DataStream.take_succ_batches_ne_nil D hi
    normConst m ε (D.batches.take 0) = 0 ∧
    normConst m ε D'.batches =
      normConst m ε (D.batches.take i) +
        batchWeight m D.batches[i].batch * Real.exp (ε * D.batches[i].time) ∧
    batchAcceptProbDirect m ε D' hne' =
      batchAcceptProbSWTP m ε (normConst m ε (D.batches.take i)) D.batches[i] := by
  intro D' hne'
  have htake0 : normConst m ε (D.batches.take 0) = 0 := normConst_take_zero m ε D.batches
  have hbatches : D'.batches = D.batches.take i ++ [D.batches[i]] := by
    rw [DataStream.take_batches, List.take_add_one, List.getElem?_eq_getElem hi,
      Option.toList_some]
  have hnorm :
      normConst m ε D'.batches =
        normConst m ε (D.batches.take i) +
          batchWeight m D.batches[i].batch * Real.exp (ε * D.batches[i].time) := by
    rw [DataStream.take_batches]
    exact normConst_take_succ m ε D.batches hi
  have hne'' : D.batches.take i ++ [D.batches[i]] ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : D'.batches.getLast hne' = D.batches[i] :=
    (List.getLast_congr hne' hne'' hbatches).trans (List.getLast_append_singleton _)
  have hlastTime : D'.lastTime hne' = D.batches[i].time := by
    rw [DataStream.lastTime_def D' hne', hlast]
  have htot :
      totalDampedWeight m ε D' =
        normConst m ε D'.batches / Real.exp (ε * D.batches[i].time) := by
    rw [normConst_eq_totalDampedWeight_mul_exp m ε D' hne', hlastTime,
      mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  have hprob :
      batchAcceptProbDirect m ε D' hne' =
        batchAcceptProbSWTP m ε (normConst m ε (D.batches.take i)) D.batches[i] := by
    rw [batchAcceptProbDirect_def, batchAcceptProbSWTP_def, hlast, htot, div_div_eq_mul_div,
      hnorm]
  exact ⟨htake0, hnorm, hprob⟩

end StepOne

section StepTwo

/-- Cumulative Binomial Probability Distribution (`eq:binom`, `tex/contribution.tex:88-92`):
$P(n_r, k) = \sum_{i = n_r}^{k} \binom{k}{i} p^i (1 - p)^{k - i}$. -/
noncomputable def cbpd (nᵣ k : ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc nᵣ k, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i)

lemma cbpd_def (nᵣ k : ℕ) (p : ℝ) :
    cbpd nᵣ k p = ∑ i ∈ Finset.Icc nᵣ k, (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i) := by
  rw [cbpd]

lemma cbpd_nonneg (nᵣ k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ cbpd nᵣ k p := by
  rw [cbpd_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 i))
      (pow_nonneg (sub_nonneg.2 hp1) (k - i))

@[simp]
lemma cbpd_zero (k : ℕ) (p : ℝ) : cbpd 0 k p = 1 := by
  rw [cbpd_def]
  have hIcc : Finset.Icc 0 k = Finset.range (k + 1) := by
    ext i
    simp
  rw [hIcc]
  have hpow := (add_pow p (1 - p) k).symm
  have hsum1 : p + (1 - p) = 1 := by ring
  rw [hsum1, one_pow] at hpow
  calc
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * p ^ i * (1 - p) ^ (k - i)
      = ∑ i ∈ Finset.range (k + 1), p ^ i * (1 - p) ^ (k - i) * (k.choose i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = 1 := hpow

lemma cbpd_le_one (nᵣ k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    cbpd nᵣ k p ≤ 1 := by
  calc
    cbpd nᵣ k p ≤ cbpd 0 k p := by
      rw [cbpd_def, cbpd_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (Nat.zero_le nᵣ))
        fun i _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 i))
          (pow_nonneg (sub_nonneg.2 hp1) (k - i))
    _ = 1 := cbpd_zero k p

lemma cbpd_of_gt {nᵣ k : ℕ} (h : k < nᵣ) (p : ℝ) : cbpd nᵣ k p = 0 := by
  rw [cbpd_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

lemma cbpd_sub_succ (nᵣ k : ℕ) (p : ℝ) :
    cbpd nᵣ k p - cbpd (nᵣ + 1) k p =
      if nᵣ ≤ k then (k.choose nᵣ : ℝ) * p ^ nᵣ * (1 - p) ^ (k - nᵣ) else 0 := by
  split_ifs with h
  · have hsplit : Finset.Icc nᵣ k = insert nᵣ (Finset.Icc (nᵣ + 1) k) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : nᵣ ∉ Finset.Icc (nᵣ + 1) k := by simp
    rw [cbpd_def, cbpd_def, hsplit, Finset.sum_insert hnot]
    ring
  · have hlt1 : k < nᵣ := Nat.lt_of_not_le h
    have hlt2 : k < nᵣ + 1 := Nat.lt_succ_of_lt hlt1
    rw [cbpd_of_gt hlt1, cbpd_of_gt hlt2, sub_self]

lemma cbpd_antitone (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Antitone (fun nᵣ : ℕ ↦ cbpd nᵣ k p) := by
  intro a b hab
  dsimp only
  rw [cbpd_def, cbpd_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hab) fun i _ _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 i))
      (pow_nonneg (sub_nonneg.2 hp1) (k - i))

lemma cbpd_one_eq (k : ℕ) (p : ℝ) : cbpd 1 k p = 1 - (1 - p) ^ k := by
  have h := cbpd_sub_succ 0 k p
  simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
    one_mul, Nat.sub_zero, cbpd_zero] at h
  linarith

/-- Property 2 (`prop:CBPD-IBF`, `tex/contribution.tex:113-120`): the CBPD tail sum equals the
regularized incomplete beta function $I_p(n_r, k - n_r + 1)$. -/
theorem prop_cbpd_eq_ibf (nᵣ k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    cbpd nᵣ k p = TauCeti.regularizedIncompleteBeta (nᵣ : ℝ) ((k : ℝ) - nᵣ + 1) p := by
  rw [cbpd_def]
  exact TauCeti.Probability.sum_Icc_choose_mul_pow_eq_regularizedIncompleteBeta ⟨p, hp0, hp1⟩

theorem cbpd_eq_binomial_tail (nᵣ k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩).real {i | nᵣ ≤ i} = cbpd nᵣ k p := by
  rw [TauCeti.Probability.binomial_tail_eq_regularizedIncompleteBeta ⟨p, hp0, hp1⟩,
    prop_cbpd_eq_ibf nᵣ k hp0 hp1]

private lemma ibf_eval_zero {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TauCeti.regularizedIncompleteBeta a b 0 = 0 :=
  TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' b le_rfl

private lemma ibf_eval_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    TauCeti.regularizedIncompleteBeta a b 1 = 1 :=
  TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha hb le_rfl

end StepTwo

section InverseIBF

/-- Discrete inverse IBF quantile count (`def:inverse_ibf`, `tex/contribution.tex:126-130`):
the number of thresholds $m \in \{1, \dots, k\}$ at which $x < I_p(m, k - m + 1)$. -/
noncomputable def invIBFCount (k : ℕ) (p x : ℝ) : ℕ :=
  ((Finset.Icc (1 : ℕ) k).filter fun m : ℕ ↦
    x < TauCeti.regularizedIncompleteBeta (m : ℝ) ((k : ℝ) - m + 1) p).card

lemma invIBFCount_def (k : ℕ) (p x : ℝ) :
    invIBFCount k p x =
      ((Finset.Icc (1 : ℕ) k).filter fun m : ℕ ↦
        x < TauCeti.regularizedIncompleteBeta (m : ℝ) ((k : ℝ) - m + 1) p).card := by
  rw [invIBFCount]

lemma invIBFCount_le (k : ℕ) (p x : ℝ) : invIBFCount k p x ≤ k := by
  rw [invIBFCount_def]
  calc
    ((Finset.Icc (1 : ℕ) k).filter fun m : ℕ ↦
        x < TauCeti.regularizedIncompleteBeta (m : ℝ) ((k : ℝ) - m + 1) p).card
      ≤ (Finset.Icc (1 : ℕ) k).card := Finset.card_filter_le _ _
    _ = k := by simp

@[simp]
lemma invIBFCount_zero_reservoir (p x : ℝ) : invIBFCount 0 p x = 0 := by
  simp [invIBFCount_def]

private lemma invIBFCount_eq_card_cbpd (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    invIBFCount k p x = ((Finset.Icc (1 : ℕ) k).filter fun m : ℕ ↦ x < cbpd m k p).card := by
  rw [invIBFCount_def]
  congr 1
  refine Finset.filter_congr fun m _ ↦ ?_
  rw [prop_cbpd_eq_ibf m k hp0 hp1]

lemma one_le_invIBFCount_iff {k : ℕ} (hk : 0 < k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : ℝ) :
    1 ≤ invIBFCount k p x ↔ x < 1 - (1 - p) ^ k := by
  rw [invIBFCount_eq_card_cbpd k hp0 hp1 x, Nat.one_le_iff_ne_zero, Finset.card_ne_zero,
    ← cbpd_one_eq k p]
  constructor
  · rintro ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    exact lt_of_lt_of_le hm.2 (cbpd_antitone k hp0 hp1 hm.1.1)
  · intro hx
    exact ⟨1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hk⟩, hx⟩⟩

lemma invIBFCount_eq_zero_of_p_eq_zero (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    invIBFCount k 0 x = 0 := by
  rw [invIBFCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m hm
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (Finset.mem_Icc.1 hm).1
  rw [ibf_eval_zero hm0]
  exact not_lt.2 hx

lemma invIBFCount_eq_k_of_p_eq_one (k : ℕ) {x : ℝ} (hx : x < 1) :
    invIBFCount k 1 x = k := by
  rw [invIBFCount_def]
  have hfilt :
      (Finset.Icc (1 : ℕ) k).filter (fun m : ℕ ↦
          x < TauCeti.regularizedIncompleteBeta (m : ℝ) ((k : ℝ) - m + 1) 1) =
        Finset.Icc (1 : ℕ) k := by
    rw [Finset.filter_eq_self]
    intro m hm
    have hmk : m ≤ k := (Finset.mem_Icc.1 hm).2
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hb : (0 : ℝ) < (k : ℝ) - m + 1 := by
      have hmk' : (m : ℝ) ≤ k := Nat.cast_le.2 hmk
      linarith
    rw [ibf_eval_one hm0 hb]
    exact hx
  rw [hfilt]
  simp

theorem invIBFCount_eq_iff {k r : ℕ} (hr : r ≤ k) {p x : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    invIBFCount k p x = r ↔ cbpd (r + 1) k p ≤ x ∧ x < cbpd r k p := by
  rw [invIBFCount_eq_card_cbpd k hp0 hp1 x]
  let S : Finset ℕ := (Finset.Icc 1 k).filter fun m ↦ x < cbpd m k p
  change S.card = r ↔ cbpd (r + 1) k p ≤ x ∧ x < cbpd r k p
  have hanti := cbpd_antitone k hp0 hp1
  constructor
  · intro hcard
    have hsub : S ⊆ Finset.Icc 1 r := by
      intro m hm
      rw [Finset.mem_Icc]
      have hmS := Finset.mem_filter.1 hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hmS.1).1
      have hmk : m ≤ k := (Finset.mem_Icc.1 hmS.1).2
      refine ⟨hm1, ?_⟩
      by_contra hnot
      have hrm : r < m := Nat.lt_of_not_le hnot
      have hIcc_sub : Finset.Icc 1 m ⊆ S := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
        have hjm : j ≤ m := (Finset.mem_Icc.1 hj).2
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, hjm.trans hmk⟩, ?_⟩
        exact lt_of_lt_of_le hmS.2 (hanti hjm)
      have hmcard : m ≤ S.card := by
        calc
          m = (Finset.Icc 1 m).card := by simp
          _ ≤ S.card := Finset.card_le_card hIcc_sub
      omega
    have hSeq : S = Finset.Icc 1 r :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    constructor
    · by_cases hrk : r < k
      · have hnot : r + 1 ∉ S := by
          rw [hSeq, Finset.mem_Icc]
          omega
        rw [Finset.mem_filter] at hnot
        have hmem : r + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨Nat.succ_pos r, hrk⟩
        exact not_lt.1 fun hxlt ↦ hnot ⟨hmem, hxlt⟩
      · have hrkeq : r = k := le_antisymm hr (Nat.le_of_not_lt hrk)
        rw [hrkeq, cbpd_of_gt (Nat.lt_succ_self k)]
        exact hx0
    · by_cases hr0 : r = 0
      · rw [hr0, cbpd_zero]
        exact hx1
      · have hmem : r ∈ S := by
          rw [hSeq, Finset.mem_Icc]
          exact ⟨Nat.pos_of_ne_zero hr0, le_rfl⟩
        exact (Finset.mem_filter.1 hmem).2
  · rintro ⟨hlo, hhi⟩
    have hSeq : S = Finset.Icc 1 r := by
      ext m
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, _⟩, hmx⟩
        refine ⟨hm1, ?_⟩
        by_contra hnot
        have hrm : r + 1 ≤ m := Nat.lt_of_not_le hnot
        exact absurd hmx (not_lt.2 ((hanti hrm).trans hlo))
      · rintro ⟨hm1, hmr⟩
        exact ⟨⟨hm1, hmr.trans hr⟩, lt_of_lt_of_le hhi (hanti hmr)⟩
    rw [hSeq]
    simp

theorem invIBFCount_preimage_eq_Ico (k r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    {x ∈ Set.Ico (0 : ℝ) 1 | invIBFCount k p x = r} =
      Set.Ico (cbpd (r + 1) k p) (cbpd r k p) := by
  by_cases hr : r ≤ k
  · ext x
    simp only [Set.mem_Ico, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hcnt⟩
      exact (invIBFCount_eq_iff hr hp0 hp1 hx0 hx1).1 hcnt
    · rintro ⟨hlo, hhi⟩
      have hx0 : 0 ≤ x := (cbpd_nonneg (r + 1) k hp0 hp1).trans hlo
      have hx1 : x < 1 := lt_of_lt_of_le hhi (cbpd_le_one r k hp0 hp1)
      exact ⟨⟨hx0, hx1⟩, (invIBFCount_eq_iff hr hp0 hp1 hx0 hx1).2 ⟨hlo, hhi⟩⟩
  · have hlt1 : k < r := Nat.lt_of_not_le hr
    have hlt2 : k < r + 1 := Nat.lt_succ_of_lt hlt1
    rw [cbpd_of_gt hlt1, cbpd_of_gt hlt2, Set.Ico_self]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hcnt⟩
    have hle := invIBFCount_le k p x
    omega

theorem volume_invIBFCount_eq (k r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | invIBFCount k p x = r} =
      if r ≤ k then ENNReal.ofReal ((k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r)) else 0 := by
  rw [invIBFCount_preimage_eq_Ico k r hp0 hp1, Real.volume_Ico, cbpd_sub_succ]
  split_ifs <;> simp

theorem measurable_invIBFCount (k : ℕ) (p : ℝ) : Measurable (invIBFCount k p) := by
  have hfun :
      invIBFCount k p =
        fun x ↦ ∑ m ∈ Finset.Icc (1 : ℕ) k,
          if x < TauCeti.regularizedIncompleteBeta (m : ℝ) ((k : ℝ) - m + 1) p then
            (1 : ℕ)
          else 0 := by
    ext x
    rw [invIBFCount_def, Finset.card_filter]
  rw [hfun]
  refine Finset.measurable_sum (Finset.Icc (1 : ℕ) k) fun m _ ↦ ?_
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const measurable_const

theorem map_invIBFCount_volume_eq_binomial (k : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)).map (invIBFCount k p) =
      ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩ := by
  refine MeasureTheory.Measure.ext_of_singleton fun r ↦ ?_
  rw [MeasureTheory.Measure.map_apply (measurable_invIBFCount k p) (MeasurableSet.singleton r),
    MeasureTheory.Measure.restrict_apply
      ((MeasurableSet.singleton r).preimage (measurable_invIBFCount k p))]
  have hset :
      invIBFCount k p ⁻¹' {r} ∩ Set.Ico (0 : ℝ) 1 =
        {x ∈ Set.Ico (0 : ℝ) 1 | invIBFCount k p x = r} := by
    ext x
    simp [Set.mem_preimage, Set.mem_singleton_iff, and_comm]
  rw [hset, volume_invIBFCount_eq k r hp0 hp1, ProbabilityTheory.binomial_singleton]
  split_ifs with hr
  · rfl
  · have hlt : k < r := Nat.lt_of_not_le hr
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Discrete `PMF ℕ` for the binomial count distribution $B(k, p)$
(`tex/contribution.tex:78-80`). -/
noncomputable def binomialCountPMF (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF ℕ :=
  PMF.ofFinset
    (fun r ↦ ENNReal.ofReal ((k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r)))
    (Finset.Iic k)
    (by
      have hnonneg :
          ∀ r ∈ Finset.Iic k, 0 ≤ (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) :=
        fun r _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 r))
            (pow_nonneg (sub_nonneg.2 hp1) (k - r))
      have hIic : Finset.Iic k = Finset.Icc 0 k := by
        ext r
        simp
      have hsum : ∑ r ∈ Finset.Iic k, (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) = 1 := by
        rw [hIic, ← cbpd_def, cbpd_zero]
      rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, hsum, ENNReal.ofReal_one])
    (fun r hr ↦ by
      have hgt : k < r := by simpa using hr
      simp [Nat.choose_eq_zero_of_lt hgt])

@[simp]
lemma binomialCountPMF_apply (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    binomialCountPMF k p hp0 hp1 r =
      ENNReal.ofReal ((k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r)) := by
  rw [binomialCountPMF, PMF.ofFinset_apply]

lemma binomialCountPMF_apply_of_gt {k r : ℕ} (h : k < r) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialCountPMF k p hp0 hp1 r = 0 := by
  simp [Nat.choose_eq_zero_of_lt h]

theorem binomialCountPMF_toMeasure_eq_binomial (k : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binomialCountPMF k p hp0 hp1).toMeasure = ProbabilityTheory.binomial k ⟨p, hp0, hp1⟩ := by
  refine MeasureTheory.Measure.ext_of_singleton fun r ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ r (MeasurableSet.singleton r), binomialCountPMF_apply,
    ProbabilityTheory.binomial_singleton]

theorem volume_invIBFCount_eq_binomialCountPMF (k r : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasureTheory.volume {x ∈ Set.Ico (0 : ℝ) 1 | invIBFCount k p x = r} =
      binomialCountPMF k p hp0 hp1 r := by
  rw [volume_invIBFCount_eq k r hp0 hp1]
  split_ifs with hr
  · rw [binomialCountPMF_apply]
  · rw [binomialCountPMF_apply_of_gt (Nat.lt_of_not_le hr)]

end InverseIBF

end Papers.arxiv_2411_00074

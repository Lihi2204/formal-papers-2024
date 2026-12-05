module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Tracking the Mean of
   a Piecewise Stationary Sequence", arXiv:2404.02266, https://arxiv.org/abs/2404.02266.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02266.KnownTransitions

/-!
# Main Tracking Theorem for the Recursive Weighted Average Estimator

This module proves Theorem 1 of the paper via the three-step analysis in
Section 3:

- **Step 1** (`Papers.arxiv_2404_02266.step1_good_sampling_prob`): high-probability upper bound
  on the total sample count `\#\mathcal{E}(t)` and lower bounds on epoch warmup sample counts.
- **Step 2** (`Papers.arxiv_2404_02266.step2_cond_expectation_bound`): exponential decay of the
  conditional expectation bias `|\mathbb{E}_\omega Y_l - m(k)|` (`\ref{mean_conc}`).
- **Step 3** (`Papers.arxiv_2404_02266.step3_cond_concentration_bound`): conditional Hoeffding
  concentration of `Y_l` around `m(k)` (`\ref{y_conc}`).
- **Main Theorem** (`Papers.arxiv_2404_02266.thm_seq`): for sufficiently large `t \ge t_0`,
  `\mathbb{P}(E_{good}) \ge 1 - \exp(-t^\theta)` (`\ref{e_good_est_ax}`).

## Main declarations

- `Papers.arxiv_2404_02266.preEpochCount`, `Papers.arxiv_2404_02266.warmupCount`,
  `Papers.arxiv_2404_02266.recursiveNicePred`: sample-count predicates for Step 1.
- `Papers.arxiv_2404_02266.step1_good_sampling_prob`: Step 1 sampling event bound.
- `Papers.arxiv_2404_02266.step2_cond_expectation_bound`: Step 2 conditional bias bound.
- `Papers.arxiv_2404_02266.step3_cond_concentration_bound`: Step 3 conditional concentration.
- `Papers.arxiv_2404_02266.thm_seq`: Theorem 1.

## Source correspondence

- `mean_track_sub.tex` (`arXiv:2404.02266v1`):
  - Section 2: Theorem 1 (`\label{thm_seq}`, eq. `\label{e_good_est_ax}`).
  - Section 3: Steps 1–3 (`\label{a_bounds}` through `\label{y_conc}`).

## Formalization Notes

- Theorem 1 requires a threshold `t \ge t_0` (implicit in Section 3's
  repeated "for all `t` large" steps); see `README.md#formalization-notes` and
  `Papers/arxiv_2404_02266/Counterexample.lean`.
- In Step 1, using direct multiplicative Chernoff bounds on `\#\mathcal{E}(t)` and the warmup
  intervals avoids the sub-stretched-exponential `\exp(-(\log t)^{3/2})` error in
  `(\ref{e_tot_est})`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2404_02266

/-! ### Step 1: Sampling Count Bounds -/

section Step1

/-- Number of samples in `S` occurring strictly before epoch `k` (`< s k`). -/
noncomputable def preEpochCount (S : Finset ℕ) (s : ℕ → ℕ) (k : ℕ) : ℕ :=
  (S.filter (· ≤ s k - 1)).card

/-- Number of warmup samples in `S` lying in `[s k, s k + t ^ γ)`. -/
noncomputable def warmupCount (S : Finset ℕ) (t : ℕ) (s : ℕ → ℕ) (γ : ℝ) (k : ℕ) : ℕ :=
  (S.filter (fun j ↦ s k ≤ j ∧ (j : ℝ) < (s k : ℝ) + (t : ℝ) ^ γ)).card

/-- Nice sampling predicate `E_tot` for Step 1 of the recursive estimator proof. -/
def recursiveNicePred (t M : ℕ) (s : ℕ → ℕ) (β γ : ℝ) (S : Finset ℕ) : Prop :=
  (S.card : ℝ) ≤ 4 * (t : ℝ) ^ (1 - β) / (1 - β) ∧
    (∀ k ∈ Finset.Icc 1 (M - 1),
      (1 / 4) * (t : ℝ) ^ (γ - β) ≤ (warmupCount S t s γ k : ℝ)) ∧
    (1 ∈ Finset.Icc 1 (M - 1) →
      (1 / 4) * (t : ℝ) ^ (γ * (1 - β)) ≤ (warmupCount S t s γ 1 : ℝ))

lemma preEpochCount_add_warmupCount_lt {S : Finset ℕ} {t : ℕ} {s : ℕ → ℕ} {γ : ℝ} {k l : ℕ}
    (hS_pos : ∀ j ∈ S, 1 ≤ j) (hl1 : 1 ≤ l) (hl2 : l ≤ S.card)
    (hge : (s k : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ)) :
    preEpochCount S s k + warmupCount S t s γ k < l := by
  let A₁ := S.filter (· ≤ s k - 1)
  let A₂ := S.filter (fun j ↦ s k ≤ j ∧ (j : ℝ) < (s k : ℝ) + (t : ℝ) ^ γ)
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_filter]
    intro j hjS h1 h2
    have hj1 := hS_pos j hjS
    omega
  have hγ_nn : 0 ≤ (t : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg t) γ
  have hnot_mem : nthElem S l ∉ A₁ ∪ A₂ := by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rintro (⟨hmem, h1⟩ | ⟨_, _, h2⟩)
    · have hpos := hS_pos (nthElem S l) hmem
      have hlt : nthElem S l < s k := by omega
      have hlt_real : (nthElem S l : ℝ) < (s k : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    · linarith
  have hsub : insert (nthElem S l) (A₁ ∪ A₂) ⊆ S.filter (· ≤ nthElem S l) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Finset.mem_filter.mpr ⟨nthElem_mem hl1 hl2, le_rfl⟩
    · rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj
      rcases hj with ⟨hjS, h1⟩ | ⟨hjS, _, h2⟩
      · have hj1 := hS_pos j hjS
        have hlt : j < s k := by omega
        have hlt_real : (j : ℝ) < (nthElem S l : ℝ) := by
          have : (j : ℝ) < (s k : ℝ) := Nat.cast_lt.mpr hlt
          linarith
        exact Finset.mem_filter.mpr ⟨hjS, (Nat.cast_lt.mp hlt_real).le⟩
      · have hlt_real : (j : ℝ) < (nthElem S l : ℝ) := by linarith
        exact Finset.mem_filter.mpr ⟨hjS, (Nat.cast_lt.mp hlt_real).le⟩
  have hcard : A₁.card + A₂.card + 1 ≤ l := by
    calc
      A₁.card + A₂.card + 1
        = (A₁ ∪ A₂).card + 1 := by rw [Finset.card_union_of_disjoint hdisj]
      _ = (insert (nthElem S l) (A₁ ∪ A₂)).card :=
          (Finset.card_insert_of_notMem hnot_mem).symm
      _ ≤ (S.filter (· ≤ nthElem S l)).card := Finset.card_le_card hsub
      _ = l := card_filter_le_nthElem hl1 hl2
  rw [preEpochCount, warmupCount]
  dsimp only [A₁, A₂] at hcard
  omega

lemma nthElem_mem_epoch_of_gt_preEpochCount {S : Finset ℕ} {s : ℕ → ℕ} {k j l : ℕ}
    (hj1 : 1 ≤ j) (hjl : j ≤ l) (hl2 : l ≤ S.card)
    (hgt : preEpochCount S s k < j) (hlt : nthElem S l < s (k + 1)) :
    s k ≤ nthElem S j ∧ nthElem S j < s (k + 1) := by
  have hjS : j ≤ S.card := hjl.trans hl2
  have hmono : nthElem S j ≤ nthElem S l := nthElem_mono hj1 hjl hl2
  have hlt_pred : s k - 1 < nthElem S j := (lt_nthElem_iff hj1 hjS).mpr hgt
  omega

lemma warmupCount_lt_of_epoch_mem {S : Finset ℕ} {t M : ℕ} {s : ℕ → ℕ} {γ : ℝ} {k l : ℕ}
    (hS_pos : ∀ j ∈ S, 1 ≤ j)
    (hs_mono : ∀ k' ∈ Finset.Icc 1 (M - 1), s k' < s (k' + 1))
    (hk : k ∈ Finset.Icc 1 (M - 1)) (hl : l ∈ Finset.Icc 1 S.card)
    (hge : (s k : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ)) :
    warmupCount S t s γ 1 < l := by
  have hk_mem := Finset.mem_Icc.mp hk
  have hl_mem := Finset.mem_Icc.mp hl
  have hs_le : s 1 ≤ s k := seq_mono_of_strictMono hs_mono le_rfl hk_mem.1 (by omega)
  have hs_le_real : (s 1 : ℝ) ≤ (s k : ℝ) := Nat.cast_le.mpr hs_le
  have hge1 : (s 1 : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ) := by linarith
  have hlt := preEpochCount_add_warmupCount_lt hS_pos hl_mem.1 hl_mem.2 hge1
  omega

private lemma prob_warmupCount_k_lt {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t M k : ℕ} {s : ℕ → ℕ} {β γ γ₀ : ℝ}
    (ht : 1 ≤ t) (htγ2 : (2 : ℝ) ≤ (t : ℝ) ^ γ) (hβ : 0 < β) (hγγ₀ : γ ≤ γ₀)
    (hs_one : s 1 = 1) (hs_mono : ∀ k' ∈ Finset.Icc 1 (M - 1), s k' < s (k' + 1))
    (hs_top : s M = t)
    (hs_gap : ∀ k' ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ γ₀ ≤ ((s (k' + 1) - s k' : ℕ) : ℝ))
    (hk : k ∈ Finset.Icc 1 (M - 1))
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hZ_indep : iIndepFun (fun j : Fin t ↦ Z (j.1 + 1)) ℙ)
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1)
    (hZ_prob : ∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) :
    (ℙ : Measure Ω).real {ω | (warmupCount (samplingSet t Z ω) t s γ k : ℝ) <
        (1 / 4) * (t : ℝ) ^ (γ - β)} ≤
      2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hk_mem := Finset.mem_Icc.mp hk
  have hsk : 1 ≤ s k := by
    rw [← hs_one]
    exact seq_mono_of_strictMono hs_mono le_rfl hk_mem.1 (by omega)
  have h_upper : (s k : ℝ) + (t : ℝ) ^ γ ≤ (t : ℝ) :=
    epoch_window_sub_t ht hγγ₀ hs_mono hs_top hs_gap hk
  set K : ℕ := Nat.floor ((t : ℝ) ^ γ)
  have hK2 : 2 ≤ K := Nat.le_floor htγ2
  have hK_le : (K : ℝ) ≤ (t : ℝ) ^ γ := Nat.floor_le (by linarith)
  have hK_ge : (1 / 2) * (t : ℝ) ^ γ ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((t : ℝ) ^ γ)
    linarith
  set I : Finset ℕ := Finset.Icc (s k) (s k + K - 1)
  have hI_sub : I ⊆ Finset.Icc 1 t := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_real : (j : ℝ) ≤ (s k : ℝ) + (K : ℝ) - 1 := by
      have : j + 1 ≤ s k + K := by omega
      have : ((j + 1 : ℕ) : ℝ) ≤ ((s k + K : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at this
      linarith
    have hj_t : j ≤ t := by
      have : (j : ℝ) ≤ (t : ℝ) := by linarith
      exact Nat.cast_le.mp this
    exact Finset.mem_Icc.mpr ⟨by omega, hj_t⟩
  have hsum_le : ∀ ω, ∑ j ∈ I, Z j ω ≤ (warmupCount (samplingSet t Z ω) t s γ k : ℝ) := by
    intro ω
    have hsub_fin : I.filter (fun j ↦ Z j ω = 1) ⊆
        (samplingSet t Z ω).filter (fun j ↦ s k ≤ j ∧ (j : ℝ) < (s k : ℝ) + (t : ℝ) ^ γ) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hjI := Finset.mem_Icc.mp hj.1
      have hjt := (Finset.mem_Icc.mp (hI_sub hj.1)).2
      have hj_real : (j : ℝ) < (s k : ℝ) + (t : ℝ) ^ γ := by
        have : j + 1 ≤ s k + K := by omega
        have : ((j + 1 : ℕ) : ℝ) ≤ ((s k + K : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at this
        linarith
      exact Finset.mem_filter.mpr ⟨mem_samplingSet.mpr ⟨by omega, hjt, hj.2⟩, hjI.1, hj_real⟩
    have hcard_eq : ∑ j ∈ I, Z j ω = ((I.filter (fun j ↦ Z j ω = 1)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases hZ_bern j (hI_sub hj) ω with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcard_eq]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub_fin)
  let f : I → Fin t := fun j ↦ ⟨j.1 - 1, by have hj := Finset.mem_Icc.mp (hI_sub j.2); omega⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 := Finset.mem_Icc.mp (hI_sub j₁.2)
    have h2 := Finset.mem_Icc.mp (hI_sub j₂.2)
    have hval : j₁.1 - 1 = j₂.1 - 1 := Fin.mk.inj_iff.mp heq
    exact Subtype.ext (by omega)
  have hcomp : (fun j : Fin t ↦ Z (j.1 + 1)) ∘ f = fun j : I ↦ Z j.1 := by
    ext j
    have hj := Finset.mem_Icc.mp (hI_sub j.2)
    simp only [Function.comp_apply, f]
    congr 1
    omega
  have hindep_I : iIndepFun (fun j : I ↦ Z j.1) ℙ := by
    rw [← hcomp]
    exact iIndepFun.precomp (g := f) hf_inj hZ_indep
  have hchern := lemma1a_finset (fun j hj ↦ hZ_meas j (hI_sub hj)) hindep_I
    (fun j hj ↦ hZ_bern j (hI_sub hj)) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  set μW : ℝ := ∫ ω', ∑ j ∈ I, Z j ω' ∂ℙ
  have hμW_ge : (1 / 2) * (t : ℝ) ^ (γ - β) ≤ μW := by
    dsimp [μW]
    rw [integral_sum_eq_of_zero_or_one (fun j hj ↦ hZ_meas j (hI_sub hj))
      (fun j hj ↦ hZ_bern j (hI_sub hj))]
    have hsum_eq : ∑ j ∈ I, (ℙ : Measure Ω).real {ω | Z j ω = 1} = ∑ j ∈ I, (j : ℝ) ^ (-β) :=
      Finset.sum_congr rfl fun j hj ↦ hZ_prob j (hI_sub hj)
    rw [hsum_eq]
    have hterm : ∀ j ∈ I, (t : ℝ) ^ (-β) ≤ (j : ℝ) ^ (-β) := by
      intro j hj
      have hj_mem := Finset.mem_Icc.mp (hI_sub hj)
      exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hj_mem.1)
        (Nat.cast_le.mpr hj_mem.2) (neg_nonpos.mpr hβ.le)
    have hcard_I : (I.card : ℝ) = (K : ℝ) := by
      have h1 : I.card = K := by
        dsimp [I]
        rw [Nat.card_Icc]
        omega
      rw [h1]
    calc
      (1 / 2) * (t : ℝ) ^ (γ - β)
        = ((1 / 2) * (t : ℝ) ^ γ) * (t : ℝ) ^ (-β) := by
          rw [show γ - β = γ + -β by ring, Real.rpow_add ht_pos]
          ring
      _ ≤ (K : ℝ) * (t : ℝ) ^ (-β) := by gcongr
      _ = (I.card : ℝ) * (t : ℝ) ^ (-β) := by rw [hcard_I]
      _ = ∑ _j ∈ I, (t : ℝ) ^ (-β) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ I, (j : ℝ) ^ (-β) := Finset.sum_le_sum hterm
  have hsub : {ω | (warmupCount (samplingSet t Z ω) t s γ k : ℝ) < (1 / 4) * (t : ℝ) ^ (γ - β)} ⊆
      {ω | (1 / 2) * μW ≤ |(∑ j ∈ I, Z j ω) - μW|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hlt : ∑ j ∈ I, Z j ω < (1 / 2) * μW := by linarith [hsum_le ω]
    exact le_trans (by linarith) (neg_le_abs _)
  have hexp : 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * μW) ≤
      2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β)) := by
    have hrate : -((1 / 2 : ℝ) ^ 2 / 4) * μW ≤ -(1 / 32) * (t : ℝ) ^ (γ - β) := by linarith
    gcongr
  exact (measureReal_mono hsub).trans (hchern.trans hexp)

private lemma prob_warmupCount_one_lt {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t M : ℕ} {s : ℕ → ℕ} {β γ γ₀ : ℝ}
    (ht : 1 ≤ t) (htγ2 : (2 : ℝ) ≤ (t : ℝ) ^ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγγ₀ : γ ≤ γ₀)
    (hs_one : s 1 = 1) (hs_mono : ∀ k' ∈ Finset.Icc 1 (M - 1), s k' < s (k' + 1))
    (hs_top : s M = t)
    (hs_gap : ∀ k' ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ γ₀ ≤ ((s (k' + 1) - s k' : ℕ) : ℝ))
    (hM1 : 1 ∈ Finset.Icc 1 (M - 1))
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hZ_indep : iIndepFun (fun j : Fin t ↦ Z (j.1 + 1)) ℙ)
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1)
    (hZ_prob : ∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) :
    (ℙ : Measure Ω).real {ω | (warmupCount (samplingSet t Z ω) t s γ 1 : ℝ) <
        (1 / 4) * (t : ℝ) ^ (γ * (1 - β))} ≤
      2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h_upper : (s 1 : ℝ) + (t : ℝ) ^ γ ≤ (t : ℝ) :=
    epoch_window_sub_t ht hγγ₀ hs_mono hs_top hs_gap hM1
  set K : ℕ := Nat.floor ((t : ℝ) ^ γ)
  have hK2 : 2 ≤ K := Nat.le_floor htγ2
  have hK_ge : (1 / 2) * (t : ℝ) ^ γ ≤ (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((t : ℝ) ^ γ)
    linarith
  have hK_le_t : K ≤ t := by
    have hK_le : (K : ℝ) ≤ (t : ℝ) ^ γ := Nat.floor_le (by linarith)
    have : (K : ℝ) ≤ (t : ℝ) := by
      have : (1 : ℝ) ≤ (s 1 : ℝ) := by simp [hs_one]
      linarith
    exact Nat.cast_le.mp this
  have hI_sub : Finset.Icc 1 K ⊆ Finset.Icc 1 t := Finset.Icc_subset_Icc_right hK_le_t
  have hsum_le : ∀ ω, ∑ j ∈ Finset.Icc 1 K, Z j ω ≤
      (warmupCount (samplingSet t Z ω) t s γ 1 : ℝ) := by
    intro ω
    have hsub_fin : (Finset.Icc 1 K).filter (fun j ↦ Z j ω = 1) ⊆
        (samplingSet t Z ω).filter (fun j ↦ s 1 ≤ j ∧ (j : ℝ) < (s 1 : ℝ) + (t : ℝ) ^ γ) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      have hj_real : (j : ℝ) < (s 1 : ℝ) + (t : ℝ) ^ γ := by
        have hK_le : (K : ℝ) ≤ (t : ℝ) ^ γ := Nat.floor_le (by linarith)
        have hjK : (j : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hj.1.2
        rw [hs_one]
        push_cast
        linarith
      exact Finset.mem_filter.mpr
        ⟨mem_samplingSet.mpr ⟨hj.1.1, hj.1.2.trans hK_le_t, hj.2⟩,
          by omega, hj_real⟩
    have hcard_eq : ∑ j ∈ Finset.Icc 1 K, Z j ω =
        (((Finset.Icc 1 K).filter (fun j ↦ Z j ω = 1)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases hZ_bern j (hI_sub hj) ω with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hcard_eq]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub_fin)
  have hZ_pos : ∀ j ∈ Finset.Icc 1 K, 0 < (ℙ : Measure Ω).real {ω | Z j ω = 1} := by
    intro j hj
    rw [hZ_prob j (hI_sub hj)]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) _
  let f : Fin K → Fin t := fun j ↦ ⟨j.1, by omega⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    exact Fin.ext (Fin.mk.inj_iff.mp heq)
  have hZ_indep_K : iIndepFun (fun j : Fin K ↦ Z (j.1 + 1)) ℙ :=
    iIndepFun.precomp (g := f) hf_inj hZ_indep
  have hchern := lemma1a K (fun j hj ↦ hZ_meas j (hI_sub hj)) hZ_indep_K
    (fun j hj ↦ hZ_bern j (hI_sub hj)) hZ_pos (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  set μW : ℝ := ∫ ω', ∑ j ∈ Finset.Icc 1 K, Z j ω' ∂ℙ
  have hμW_ge : (1 / 2) * (t : ℝ) ^ (γ * (1 - β)) ≤ μW := by
    dsimp [μW]
    rw [integral_sum_eq_of_zero_or_one (fun j hj ↦ hZ_meas j (hI_sub hj))
      (fun j hj ↦ hZ_bern j (hI_sub hj))]
    have hsum_eq : ∑ j ∈ Finset.Icc 1 K, (ℙ : Measure Ω).real {ω | Z j ω = 1} =
        ∑ j ∈ Finset.Icc 1 K, (j : ℝ) ^ (-β) :=
      Finset.sum_congr rfl fun j hj ↦ hZ_prob j (hI_sub hj)
    rw [hsum_eq]
    have h1mb_pos : 0 < 1 - β := sub_pos.mpr hβ1
    have h1mb_le1 : 1 - β ≤ 1 := by linarith
    have hhalf_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - β) := by
      calc
        (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 2 : ℝ) ^ (1 - β) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1mb_le1
    have hrpow_mul : ((t : ℝ) ^ γ) ^ (1 - β) = (t : ℝ) ^ (γ * (1 - β)) :=
      (Real.rpow_mul ht_pos.le γ (1 - β)).symm
    calc
      (1 / 2) * (t : ℝ) ^ (γ * (1 - β))
        ≤ (1 / 2 : ℝ) ^ (1 - β) * ((t : ℝ) ^ γ) ^ (1 - β) := by
          rw [hrpow_mul]
          gcongr
      _ = ((1 / 2) * (t : ℝ) ^ γ) ^ (1 - β) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht_pos.le γ)]
      _ ≤ (K : ℝ) ^ (1 - β) := Real.rpow_le_rpow (by positivity) hK_ge h1mb_pos.le
      _ ≤ ∑ j ∈ Finset.Icc 1 K, (j : ℝ) ^ (-β) := sum_Icc_one_rpow_neg_ge (by omega) hβ0
  have hsub : {ω | (warmupCount (samplingSet t Z ω) t s γ 1 : ℝ) <
        (1 / 4) * (t : ℝ) ^ (γ * (1 - β))} ⊆
      {ω | (1 / 2) * μW ≤ |(∑ j ∈ Finset.Icc 1 K, Z j ω) - μW|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hlt : ∑ j ∈ Finset.Icc 1 K, Z j ω < (1 / 2) * μW := by linarith [hsum_le ω]
    exact le_trans (by linarith) (neg_le_abs _)
  have hexp : 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * μW) ≤
      2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) := by
    have hrate : -((1 / 2 : ℝ) ^ 2 / 4) * μW ≤ -(1 / 32) * (t : ℝ) ^ (γ * (1 - β)) := by linarith
    gcongr
  exact (measureReal_mono hsub).trans (hchern.trans hexp)

/-- Step 1 of Section 3: high-probability bound on the failure of `recursiveNicePred` (`E_tot`). -/
theorem step1_good_sampling_prob {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t M : ℕ} {s : ℕ → ℕ} {β γ γ₀ : ℝ}
    (ht : 1 ≤ t) (htγ2 : (2 : ℝ) ≤ (t : ℝ) ^ γ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγγ₀ : γ ≤ γ₀)
    (hs_one : s 1 = 1) (hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1))
    (hs_top : s M = t) (hM : 1 ≤ M)
    (hs_gap : ∀ k ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ γ₀ ≤ ((s (k + 1) - s k : ℕ) : ℝ))
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hZ_indep : iIndepFun (fun j : Fin t ↦ Z (j.1 + 1)) ℙ)
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1)
    (hZ_prob : ∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) :
    (ℙ : Measure Ω).real {ω | ¬ recursiveNicePred t M s β γ (samplingSet t Z ω)} ≤
      2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
        2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) +
        2 * (t : ℝ) * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β)) := by
  let B0 : Set Ω := {ω | 4 * (t : ℝ) ^ (1 - β) / (1 - β) < ((samplingSet t Z ω).card : ℝ)}
  let B1 : Set Ω := {ω | 1 ∈ Finset.Icc 1 (M - 1) ∧
    (warmupCount (samplingSet t Z ω) t s γ 1 : ℝ) < (1 / 4) * (t : ℝ) ^ (γ * (1 - β))}
  let Bk : ℕ → Set Ω := fun k ↦
    {ω | (warmupCount (samplingSet t Z ω) t s γ k : ℝ) < (1 / 4) * (t : ℝ) ^ (γ - β)}
  have hsub : {ω | ¬ recursiveNicePred t M s β γ (samplingSet t Z ω)} ⊆
      B0 ∪ (B1 ∪ ⋃ k ∈ Finset.Icc 1 (M - 1), Bk k) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, recursiveNicePred, not_and, not_forall, not_le] at hω
    by_cases hcard : 4 * (t : ℝ) ^ (1 - β) / (1 - β) < ((samplingSet t Z ω).card : ℝ)
    · exact Or.inl hcard
    · right
      have hrest := hω (not_lt.mp hcard)
      by_cases hk : ∃ x ∈ Finset.Icc 1 (M - 1),
          (warmupCount (samplingSet t Z ω) t s γ x : ℝ) < (1 / 4) * (t : ℝ) ^ (γ - β)
      · rcases hk with ⟨k, hk_mem, hlt⟩
        exact Or.inr (Set.mem_biUnion hk_mem hlt)
      · push Not at hk
        obtain ⟨hM1, hlt1⟩ := hrest hk
        exact Or.inl ⟨hM1, hlt1⟩
  have hB0 : (ℙ : Measure Ω).real B0 ≤ 2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) :=
    prob_samplingSet_card_gt ht hβ0 hβ1 hZ_meas hZ_indep hZ_bern hZ_prob
  have hB1 : (ℙ : Measure Ω).real B1 ≤
      2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) := by
    by_cases hM1 : 1 ∈ Finset.Icc 1 (M - 1)
    · have hB1_eq : B1 = {ω | (warmupCount (samplingSet t Z ω) t s γ 1 : ℝ) <
          (1 / 4) * (t : ℝ) ^ (γ * (1 - β))} := by
        ext ω
        simp [B1, hM1]
      rw [hB1_eq]
      exact prob_warmupCount_one_lt ht htγ2 hβ0 hβ1 hγγ₀ hs_one hs_mono hs_top hs_gap hM1
        hZ_meas hZ_indep hZ_bern hZ_prob
    · have hB1_empty : B1 = ∅ := by
        ext ω
        simp [B1, hM1]
      rw [hB1_empty, measureReal_empty]
      positivity
  have hBk : ∀ k ∈ Finset.Icc 1 (M - 1),
      (ℙ : Measure Ω).real (Bk k) ≤ 2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β)) :=
    fun k hk ↦ prob_warmupCount_k_lt ht htγ2 hβ0 hγγ₀ hs_one hs_mono hs_top hs_gap hk
      hZ_meas hZ_indep hZ_bern hZ_prob
  have hunion : (ℙ : Measure Ω).real (⋃ k ∈ Finset.Icc 1 (M - 1), Bk k) ≤
      2 * (t : ℝ) * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β)) := by
    have hbi : (ℙ : Measure Ω).real (⋃ k ∈ Finset.Icc 1 (M - 1), Bk k) ≤
        ∑ k ∈ Finset.Icc 1 (M - 1), (ℙ : Measure Ω).real (Bk k) := by
      induction (Finset.Icc 1 (M - 1)) using Finset.induction_on with
      | empty => simp
      | insert k I hk ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hk]
        exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
    have hM_le : M ≤ t := by
      rw [← hs_top]
      exact le_seq_of_strictMono hs_one hs_mono hM le_rfl
    have hcard_le : ((Finset.Icc 1 (M - 1)).card : ℝ) ≤ (t : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : M - 1 + 1 - 1 ≤ t)
    calc
      (ℙ : Measure Ω).real (⋃ k ∈ Finset.Icc 1 (M - 1), Bk k)
        ≤ ∑ k ∈ Finset.Icc 1 (M - 1), (ℙ : Measure Ω).real (Bk k) := hbi
      _ ≤ ∑ _k ∈ Finset.Icc 1 (M - 1), (2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β))) :=
          Finset.sum_le_sum hBk
      _ = ((Finset.Icc 1 (M - 1)).card : ℝ) *
            (2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (t : ℝ) * (2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β))) := by
          gcongr
      _ = 2 * (t : ℝ) * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β)) := by ring
  calc
    (ℙ : Measure Ω).real {ω | ¬ recursiveNicePred t M s β γ (samplingSet t Z ω)}
      ≤ (ℙ : Measure Ω).real (B0 ∪ (B1 ∪ ⋃ k ∈ Finset.Icc 1 (M - 1), Bk k)) :=
        measureReal_mono hsub
    _ ≤ (ℙ : Measure Ω).real B0 +
          ((ℙ : Measure Ω).real B1 +
            (ℙ : Measure Ω).real (⋃ k ∈ Finset.Icc 1 (M - 1), Bk k)) :=
        (measureReal_union_le B0 _).trans (add_le_add le_rfl (measureReal_union_le B1 _))
    _ ≤ 2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
          2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) +
          2 * (t : ℝ) * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β)) := by
        linarith

end Step1

/-! ### Step 2 & Step 3: Conditional Expectation Bias & Concentration -/

section Step2And3

private lemma integral_mem_Icc_of_bounds {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) :
    0 ≤ ∫ ω, f ω ∂ℙ ∧ ∫ ω, f ω ∂ℙ ≤ 1 := by
  refine ⟨integral_nonneg fun ω ↦ (hf ω).1, ?_⟩
  by_cases hint : Integrable f ℙ
  · calc
      ∫ ω, f ω ∂ℙ ≤ ∫ _ω, (1 : ℝ) ∂ℙ :=
        integral_mono hint (integrable_const 1) fun ω ↦ (hf ω).2
      _ = 1 := by simp
  · rw [integral_undef hint]
    norm_num

/-- Step 2 of Section 3 (`\ref{mean_conc}`): conditional expectation bias bound
`|\nu_l - m(k)| \le \exp(-c_{\mathrm{mean}} t^{\gamma - \beta - \delta(1 - \beta)})`. -/
theorem step2_cond_expectation_bound {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t M : ℕ} {s : ℕ → ℕ} {m : ℕ → ℝ} {β γ δ : ℝ}
    (ht : 1 ≤ t) (hβ1 : β < 1) (hδ0 : 0 ≤ δ)
    (hs_one : s 1 = 1) (hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1))
    (hs_top : s M = t)
    {X : ℕ → Ω → ℝ}
    (hX_bounds : ∀ j ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ X j ω ∧ X j ω ≤ 1)
    (hpiece : ∀ k ∈ Finset.Icc 1 (M - 1), ∀ j, s k ≤ j → j < s (k + 1) →
      ∫ ω, X j ω ∂ℙ = m k)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 t)
    (hS_nice : recursiveNicePred t M s β γ S)
    {k l : ℕ} (hk : k ∈ Finset.Icc 1 (M - 1)) (hl : l ∈ Finset.Icc 1 S.card)
    (hge : (s k : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ))
    (hlt : nthElem S l < s (k + 1)) :
    |∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * (∫ ω, X (nthElem S j) ω ∂ℙ) - m k| ≤
      Real.exp (-((1 - β) / 4) ^ δ * (1 / 4) * (t : ℝ) ^ (γ - β - δ * (1 - β))) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hl_mem := Finset.mem_Icc.mp hl
  have hS_pos : ∀ j ∈ S, 1 ≤ j := fun j hj ↦ (Finset.mem_Icc.mp (hS_sub hj)).1
  set N : ℕ := preEpochCount S s k
  set W : ℕ := warmupCount S t s γ k
  have hNW_lt : N + W < l := preEpochCount_add_warmupCount_lt hS_pos hl_mem.1 hl_mem.2 hge
  have hNl : N ≤ l := by omega
  have h_sum1 : ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l = 1 :=
    sum_weightTheta_eq_one δ hl_mem.1
  have hdiff_eq : ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * (∫ ω, X (nthElem S j) ω ∂ℙ) - m k =
      ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * ((∫ ω, X (nthElem S j) ω ∂ℙ) - m k) := by
    calc
      ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * (∫ ω, X (nthElem S j) ω ∂ℙ) - m k
        = ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * (∫ ω, X (nthElem S j) ω ∂ℙ) -
            (∑ j ∈ Finset.Icc 1 l, weightTheta δ j l) * m k := by rw [h_sum1, one_mul]
      _ = ∑ j ∈ Finset.Icc 1 l,
            (weightTheta δ j l * (∫ ω, X (nthElem S j) ω ∂ℙ) - weightTheta δ j l * m k) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      _ = ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * ((∫ ω, X (nthElem S j) ω ∂ℙ) - m k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  have hsplit : Finset.Icc 1 l = Finset.Icc 1 N ∪ Finset.Icc (N + 1) l := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) l) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    rw [Finset.mem_Icc] at h1 h2
    omega
  have htail_zero : ∑ j ∈ Finset.Icc (N + 1) l,
      weightTheta δ j l * ((∫ ω, X (nthElem S j) ω ∂ℙ) - m k) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    have hmem := nthElem_mem_epoch_of_gt_preEpochCount (by omega) hj.2 hl_mem.2 hj.1 hlt
    rw [hpiece k hk (nthElem S j) hmem.1 hmem.2, sub_self, mul_zero]
  rw [hdiff_eq, hsplit, Finset.sum_union hdisj, htail_zero, add_zero]
  have hmk_bounds : 0 ≤ m k ∧ m k ≤ 1 := by
    have hlt_s := hs_mono k hk
    have hsk_mem : s k ∈ Finset.Icc 1 t := by
      rw [← hs_one, ← hs_top]
      have hk_mem := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨seq_mono_of_strictMono hs_mono le_rfl hk_mem.1 (by omega),
        seq_mono_of_strictMono hs_mono hk_mem.1 (by omega) (by omega)⟩
    rw [← hpiece k hk (s k) le_rfl hlt_s]
    exact integral_mem_Icc_of_bounds (hX_bounds (s k) hsk_mem)
  have hterm_le : ∀ j ∈ Finset.Icc 1 N,
      |weightTheta δ j l * ((∫ ω, X (nthElem S j) ω ∂ℙ) - m k)| ≤ weightTheta δ j l := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj_mem : nthElem S j ∈ Finset.Icc 1 t :=
      hS_sub (nthElem_mem hj.1 ((hj.2.trans hNl).trans hl_mem.2))
    obtain ⟨hj_nn, hj_le1⟩ := integral_mem_Icc_of_bounds (hX_bounds (nthElem S j) hj_mem)
    have habs_le1 : |(∫ ω, X (nthElem S j) ω ∂ℙ) - m k| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have htheta_nn : 0 ≤ weightTheta δ j l := weightTheta_nonneg hδ0 hj.1
    rw [abs_mul, abs_of_nonneg htheta_nn]
    exact mul_le_of_le_one_right htheta_nn habs_le1
  set B : ℝ := 4 * (t : ℝ) ^ (1 - β) / (1 - β)
  have hB_pos : 0 < B := by positivity
  have hlB : (l : ℝ) ≤ B := (Nat.cast_le.mpr hl_mem.2).trans hS_nice.1
  have hA : (W : ℝ) ≤ ((l - N : ℕ) : ℝ) := by exact_mod_cast (by omega : W ≤ l - N)
  have hpref := sum_weightTheta_prefix_le_exp hδ0 hB_pos hl_mem.1 hNl hA hlB
  have hW_ge : (1 / 4) * (t : ℝ) ^ (γ - β) ≤ (W : ℝ) := hS_nice.2.1 k hk
  have hexp_le : -(W : ℝ) / B ^ δ ≤
      -((1 - β) / 4) ^ δ * (1 / 4) * (t : ℝ) ^ (γ - β - δ * (1 - β)) := by
    have hB_eq : B = (4 / (1 - β)) * (t : ℝ) ^ (1 - β) := by dsimp [B]; ring
    have hB_rpow : B ^ δ = (4 / (1 - β)) ^ δ * (t : ℝ) ^ (δ * (1 - β)) := by
      rw [hB_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le]
      ring_nf
    have h_inv_rpow : ((4 / (1 - β)) ^ δ)⁻¹ = ((1 - β) / 4) ^ δ := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have ht_exp_eq : (t : ℝ) ^ (γ - β) / (t : ℝ) ^ (δ * (1 - β)) =
        (t : ℝ) ^ (γ - β - δ * (1 - β)) := by
      rw [← Real.rpow_sub ht_pos]
    calc
      -(W : ℝ) / B ^ δ
        ≤ -((1 / 4) * (t : ℝ) ^ (γ - β)) / B ^ δ := by
          have : 0 ≤ B ^ δ := Real.rpow_nonneg hB_pos.le δ
          gcongr
      _ = -((4 / (1 - β)) ^ δ)⁻¹ * (1 / 4) * ((t : ℝ) ^ (γ - β) / (t : ℝ) ^ (δ * (1 - β))) := by
          rw [hB_rpow]
          ring
      _ = -((1 - β) / 4) ^ δ * (1 / 4) * (t : ℝ) ^ (γ - β - δ * (1 - β)) := by
          rw [h_inv_rpow, ht_exp_eq]
  calc
    |∑ j ∈ Finset.Icc 1 N, weightTheta δ j l * ((∫ ω, X (nthElem S j) ω ∂ℙ) - m k)|
      ≤ ∑ j ∈ Finset.Icc 1 N, |weightTheta δ j l * ((∫ ω, X (nthElem S j) ω ∂ℙ) - m k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 N, weightTheta δ j l := Finset.sum_le_sum hterm_le
    _ ≤ Real.exp (-(W : ℝ) / B ^ δ) := hpref
    _ ≤ Real.exp (-((1 - β) / 4) ^ δ * (1 / 4) * (t : ℝ) ^ (γ - β - δ * (1 - β))) :=
        Real.exp_le_exp.mpr hexp_le

/-- Step 3 of Section 3 (`\ref{y_conc}`): conditional concentration of `Y_l` around `m(k)` given
a nice sampling set `S`, for sufficiently large `t`. -/
theorem step3_cond_concentration_bound {γ₀ μ₀ β γ δ b : ℝ}
    (_hγ₀_le : γ₀ ≤ 1) (hμ₀ : 0 < μ₀)
    (hβ0 : 0 < β) (hβγ : β < γ) (_hγγ₀ : γ < γ₀)
    (hδ0 : 0 < δ) (hδ_lt : δ < (γ - β) / (1 - β)) (hb : 0 < b) :
    ∃ t₀ : ℕ, 2 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
        {M : ℕ} {s : ℕ → ℕ} {m : ℕ → ℝ} {X Z : ℕ → Ω → ℝ},
        s 1 = 1 → (∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1)) → s M = t →
        (∀ j ∈ Finset.Icc 1 t, Measurable (X j)) →
        (∀ j ∈ Finset.Icc 1 t, Measurable (Z j)) →
        iIndepFun (Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))) ℙ →
        (∀ j ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ X j ω ∧ X j ω ≤ 1) →
        (∀ k ∈ Finset.Icc 1 (M - 1), ∀ j, s k ≤ j → j < s (k + 1) → ∫ ω, X j ω ∂ℙ = m k) →
        (∀ k ∈ Finset.Icc 1 (M - 1), μ₀ ≤ m k) →
        ∀ S ∈ (Finset.Icc 1 t).powerset, recursiveNicePred t M s β γ S →
          (ℙ : Measure Ω) {ω | samplingSet t Z ω = S} ≠ 0 →
          ∀ k ∈ Finset.Icc 1 (M - 1), ∀ l ∈ Finset.Icc 1 S.card,
            (s k : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ) →
            nthElem S l < s (k + 1) →
            ((ℙ : Measure Ω)[|{ω | samplingSet t Z ω = S}]).real
                {ω | m k / (t : ℝ) ^ b <
                  |weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l - m k|} ≤
              2 * Real.exp (-(μ₀ ^ 2 / (180 * (4 : ℝ) ^ δ)) *
                (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) / (Real.log t) ^ 2) := by
  have hβ1 : β < 1 := by linarith
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hδ1 : δ < 1 := by
    have : (γ - β) / (1 - β) ≤ 1 := (div_le_one h1mb).mpr (by linarith)
    linarith
  obtain ⟨L₀, hL₀2, htheta_sq⟩ := sum_weightTheta_sq_le hδ0 hδ1
  set p_mean : ℝ := γ - β - δ * (1 - β)
  have hp_mean : 0 < p_mean := by
    dsimp [p_mean]
    have : δ * (1 - β) < γ - β := (lt_div_iff₀ h1mb).mp hδ_lt
    linarith
  set c_mean : ℝ := ((1 - β) / 4) ^ δ * (1 / 4)
  have hc_mean : 0 < c_mean := by positivity
  have hγ1mb : 0 < γ * (1 - β) := mul_pos (by linarith) h1mb
  obtain ⟨N_L, hN_L⟩ := exists_nat_gt ((4 * (L₀ : ℝ)) ^ (1 / (γ * (1 - β))))
  set K_b : ℕ := Nat.ceil ((p_mean + b) / p_mean) + 1
  have hKb_pos : 0 < K_b := by omega
  have hpb_le_Kb : p_mean + b ≤ (K_b : ℝ) * p_mean := by
    have h1 : (p_mean + b) / p_mean ≤ (K_b : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((p_mean + b) / p_mean) ≤ K_b))
    exact (div_le_iff₀ hp_mean).mp h1
  have h_bias_const : 0 < ((K_b : ℝ) / c_mean) ^ K_b * (2 / μ₀) := by positivity
  obtain ⟨N_bias, hN_bias⟩ :=
    exists_nat_gt ((((K_b : ℝ) / c_mean) ^ K_b * (2 / μ₀)) ^ (1 / p_mean))
  refine ⟨max 2 (max N_L N_bias), le_max_left _ _, fun t ht Ω _ _ M s m X Z
    hs_one hs_mono hs_top hX_meas hZ_meas hXZ_indep hX_bounds hpiece hm_ge
    S hS_pow hS_nice hA_pos k hk l hl hge hlt ↦ ?_⟩
  rw [Finset.mem_powerset] at hS_pow
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htNL : N_L ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htNbias : N_bias ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_gt1 : (1 : ℝ) < (t : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hS_pos : ∀ j ∈ S, 1 ≤ j := fun j hj ↦ (Finset.mem_Icc.mp (hS_pow hj)).1
  have hl_mem := Finset.mem_Icc.mp hl
  have hW1_lt : warmupCount S t s γ 1 < l :=
    warmupCount_lt_of_epoch_mem hS_pos hs_mono hk hl hge
  have hk_mem := Finset.mem_Icc.mp hk
  have h1_mem : 1 ∈ Finset.Icc 1 (M - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hl_ge_rpow : (1 / 4) * (t : ℝ) ^ (γ * (1 - β)) ≤ (l : ℝ) := by
    have h1 := hS_nice.2.2 h1_mem
    have h2 : (warmupCount S t s γ 1 : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr hW1_lt.le
    linarith
  have hl_ge_L0 : L₀ ≤ l := by
    have hlt_N : (4 * (L₀ : ℝ)) ^ (1 / (γ * (1 - β))) < (t : ℝ) :=
      hN_L.trans_le (Nat.cast_le.mpr htNL)
    have hL_le : 4 * (L₀ : ℝ) ≤ (t : ℝ) ^ (γ * (1 - β)) := by
      calc
        4 * (L₀ : ℝ) = ((4 * (L₀ : ℝ)) ^ (1 / (γ * (1 - β)))) ^ (γ * (1 - β)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ1mb.ne', Real.rpow_one]
        _ ≤ (t : ℝ) ^ (γ * (1 - β)) :=
          Real.rpow_le_rpow (by positivity) hlt_N.le hγ1mb.le
    have : (L₀ : ℝ) ≤ (l : ℝ) := by linarith
    exact Nat.cast_le.mp this
  have hbias_bound : Real.exp (-c_mean * (t : ℝ) ^ p_mean) ≤ (μ₀ / 2) * (t : ℝ) ^ (-b) := by
    have hlt_N : (((K_b : ℝ) / c_mean) ^ K_b * (2 / μ₀)) ^ (1 / p_mean) < (t : ℝ) :=
      hN_bias.trans_le (Nat.cast_le.mpr htNbias)
    have hpow_ge : ((K_b : ℝ) / c_mean) ^ K_b * (2 / μ₀) ≤ (t : ℝ) ^ p_mean := by
      calc
        ((K_b : ℝ) / c_mean) ^ K_b * (2 / μ₀)
          = ((((K_b : ℝ) / c_mean) ^ K_b * (2 / μ₀)) ^ (1 / p_mean)) ^ p_mean := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_mean.ne', Real.rpow_one]
        _ ≤ (t : ℝ) ^ p_mean := Real.rpow_le_rpow (by positivity) hlt_N.le hp_mean.le
    set x : ℝ := c_mean * (t : ℝ) ^ p_mean
    have hx_pos : 0 < x := by positivity
    have hexp_x : Real.exp (-x) ≤ ((K_b : ℝ) / x) ^ K_b := by
      have h1 : x / (K_b : ℝ) ≤ Real.exp (x / (K_b : ℝ)) := by
        linarith [Real.add_one_le_exp (x / (K_b : ℝ))]
      have h2 : (x / (K_b : ℝ)) ^ K_b ≤ Real.exp x := by
        calc
          (x / (K_b : ℝ)) ^ K_b ≤ (Real.exp (x / (K_b : ℝ))) ^ K_b :=
            pow_le_pow_left₀ (by positivity) h1 K_b
          _ = Real.exp (K_b * (x / (K_b : ℝ))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp x := by congr 1; field_simp
      have h3 : ((x / (K_b : ℝ)) ^ K_b)⁻¹ = ((K_b : ℝ) / x) ^ K_b := by
        rw [← inv_pow, inv_div]
      rw [Real.exp_neg, ← h3]
      exact inv_anti₀ (by positivity) h2
    have hKb_eq : ((K_b : ℝ) / x) ^ K_b =
        ((K_b : ℝ) / c_mean) ^ K_b / ((t : ℝ) ^ p_mean) ^ K_b := by
      dsimp [x]
      simp only [div_pow, mul_pow]
      field_simp
    have htp_pow : (t : ℝ) ^ (p_mean + b) ≤ ((t : ℝ) ^ p_mean) ^ K_b := by
      calc
        (t : ℝ) ^ (p_mean + b)
          ≤ (t : ℝ) ^ ((K_b : ℝ) * p_mean) :=
            Real.rpow_le_rpow_of_exponent_le ht_gt1.le hpb_le_Kb
        _ = (t : ℝ) ^ (p_mean * (K_b : ℝ)) := by ring_nf
        _ = ((t : ℝ) ^ p_mean) ^ (K_b : ℝ) := Real.rpow_mul ht_pos.le p_mean K_b
        _ = ((t : ℝ) ^ p_mean) ^ K_b := Real.rpow_natCast _ K_b
    have htp_split : (t : ℝ) ^ (p_mean + b) = (t : ℝ) ^ p_mean * (t : ℝ) ^ b :=
      Real.rpow_add ht_pos p_mean b
    have htb_inv : ((t : ℝ) ^ b)⁻¹ = (t : ℝ) ^ (-b) := (Real.rpow_neg ht_pos.le b).symm
    have h_ratio : ((K_b : ℝ) / c_mean) ^ K_b / ((t : ℝ) ^ p_mean) ^ K_b ≤
        (μ₀ / 2) * (t : ℝ) ^ (-b) := by
      calc
        ((K_b : ℝ) / c_mean) ^ K_b / ((t : ℝ) ^ p_mean) ^ K_b
          ≤ ((K_b : ℝ) / c_mean) ^ K_b / (t : ℝ) ^ (p_mean + b) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) htp_pow
        _ = (((K_b : ℝ) / c_mean) ^ K_b / (t : ℝ) ^ p_mean) * ((t : ℝ) ^ b)⁻¹ := by
            rw [htp_split]
            ring
        _ ≤ (μ₀ / 2) * (t : ℝ) ^ (-b) := by
            rw [htb_inv]
            have hdiv : ((K_b : ℝ) / c_mean) ^ K_b / (t : ℝ) ^ p_mean ≤ μ₀ / 2 := by
              rw [div_le_iff₀ (Real.rpow_pos_of_pos ht_pos p_mean)]
              calc
                ((K_b : ℝ) / c_mean) ^ K_b
                  = (((K_b : ℝ) / c_mean) ^ K_b * (2 / μ₀)) * (μ₀ / 2) := by field_simp
                _ ≤ (t : ℝ) ^ p_mean * (μ₀ / 2) := by gcongr
                _ = (μ₀ / 2) * (t : ℝ) ^ p_mean := mul_comm _ _
            gcongr
    have hcx : -c_mean * (t : ℝ) ^ p_mean = -x := by dsimp [x]; ring
    rw [hcx]
    exact hexp_x.trans (hKb_eq ▸ h_ratio)
  let A : Set Ω := {ω | samplingSet t Z ω = S}
  let μS : Measure Ω := (ℙ : Measure Ω)[|A]
  obtain ⟨hprob, hX_indep_S, hX_int_S, hS_ae⟩ :=
    cond_samplingSet_spec t hX_meas hZ_meas hXZ_indep S hA_pos
  let f : Finset.Icc 1 l → Fin t := fun j ↦
    ⟨nthElem S j.1 - 1, by
      have hj := Finset.mem_Icc.mp j.2
      have hmem := Finset.mem_Icc.mp (hS_pow (nthElem_mem hj.1 (hj.2.trans hl_mem.2)))
      omega⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 := Finset.mem_Icc.mp j₁.2
    have h2 := Finset.mem_Icc.mp j₂.2
    have hm1 := Finset.mem_Icc.mp (hS_pow (nthElem_mem h1.1 (h1.2.trans hl_mem.2)))
    have hm2 := Finset.mem_Icc.mp (hS_pow (nthElem_mem h2.1 (h2.2.trans hl_mem.2)))
    have hval : nthElem S j₁.1 - 1 = nthElem S j₂.1 - 1 := Fin.mk.inj_iff.mp heq
    have hnth : nthElem S j₁.1 = nthElem S j₂.1 := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_j | hgt_j
    · exact absurd hnth (nthElem_strictMono h1.1 hlt_j (h2.2.trans hl_mem.2)).ne
    · exact absurd hnth.symm (nthElem_strictMono h2.1 hgt_j (h1.2.trans hl_mem.2)).ne
  have hcomp : (fun j : Fin t ↦ X (j.1 + 1)) ∘ f =
      fun j : Finset.Icc 1 l ↦ X (nthElem S j.1) := by
    ext j
    have hj := Finset.mem_Icc.mp j.2
    have hm := Finset.mem_Icc.mp (hS_pow (nthElem_mem hj.1 (hj.2.trans hl_mem.2)))
    simp only [Function.comp_apply, f]
    congr 1
    omega
  have hindep_l : iIndepFun (fun j : Finset.Icc 1 l ↦ X (nthElem S j.1)) μS := by
    rw [← hcomp]
    exact iIndepFun.precomp (g := f) hf_inj hX_indep_S
  let lam : ℕ → ℝ := fun j ↦ weightTheta δ j l
  have hlam : ∀ j ∈ Finset.Icc 1 l, 0 < lam j :=
    fun j hj ↦ weightTheta_pos hδ0 (Finset.mem_Icc.mp hj).1
  have hε_pos : 0 < (1 / 3 : ℝ) * (t : ℝ) ^ (-b) := by positivity
  have hhoeff := @lemma1b_finset Ω ⟨μS⟩ hprob (Finset.Icc 1 l) (fun j ω ↦ X (nthElem S j) ω) lam
    (fun j hj ↦ hX_meas (nthElem S j)
      (hS_pow (nthElem_mem (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hl_mem.2))))
    hindep_l
    (fun j hj ↦ hX_bounds (nthElem S j)
      (hS_pow (nthElem_mem (Finset.mem_Icc.mp hj).1 ((Finset.mem_Icc.mp hj).2.trans hl_mem.2))))
    hlam ((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) hε_pos
  dsimp only at hhoeff
  set ν : ℝ := ∫ ω', ∑ j ∈ Finset.Icc 1 l, lam j * X (nthElem S j) ω' ∂μS
  have hν_eq : ν = ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * (∫ ω, X (nthElem S j) ω ∂ℙ) := by
    dsimp [ν, lam]
    have hint : ∀ j ∈ Finset.Icc 1 l,
        Integrable (fun ω' ↦ weightTheta δ j l * X (nthElem S j) ω') μS := by
      intro j hj
      have hj_mem := Finset.mem_Icc.mp hj
      have hS_mem := hS_pow (nthElem_mem hj_mem.1 (hj_mem.2.trans hl_mem.2))
      have hθ_nn : 0 ≤ weightTheta δ j l := (hlam j hj).le
      refine Integrable.of_mem_Icc 0 (weightTheta δ j l)
        ((hX_meas (nthElem S j) hS_mem).const_mul (weightTheta δ j l)).aemeasurable
        (ae_of_all _ fun ω ↦ ?_)
      obtain ⟨h0, h1⟩ := hX_bounds (nthElem S j) hS_mem ω
      exact ⟨mul_nonneg hθ_nn h0, mul_le_of_le_one_right hθ_nn h1⟩
    rw [integral_finsetSum (Finset.Icc 1 l) hint]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    have hS_mem := hS_pow (nthElem_mem hj_mem.1 (hj_mem.2.trans hl_mem.2))
    rw [integral_const_mul, hX_int_S (nthElem S j) hS_mem]
  have hbias_step2 := step2_cond_expectation_bound (by omega : 1 ≤ t) hβ1 hδ0.le
    hs_one hs_mono hs_top hX_bounds hpiece S hS_pow hS_nice hk hl hge hlt
  have hbias : |ν - m k| ≤ (μ₀ / 2) * (t : ℝ) ^ (-b) := by
    dsimp only [c_mean, p_mean] at hbias_bound
    have hneg_eq : -(((1 - β) / 4) ^ δ * (1 / 4)) * (t : ℝ) ^ (γ - β - δ * (1 - β)) =
        -((1 - β) / 4) ^ δ * (1 / 4) * (t : ℝ) ^ (γ - β - δ * (1 - β)) := by ring
    rw [hneg_eq] at hbias_bound
    exact (hν_eq ▸ hbias_step2).trans hbias_bound
  have hmk_ge : μ₀ ≤ m k := hm_ge k hk
  have htb_le1 : (t : ℝ) ^ (-b) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ht_gt1.le (by linarith)
  have htb_pos : 0 < (t : ℝ) ^ (-b) := Real.rpow_pos_of_pos ht_pos _
  have hbias_mk : |ν - m k| ≤ (1 / 2) * (t : ℝ) ^ (-b) * m k := by
    calc
      |ν - m k| ≤ (μ₀ / 2) * (t : ℝ) ^ (-b) := hbias
      _ ≤ (m k / 2) * (t : ℝ) ^ (-b) := by gcongr
      _ = (1 / 2) * (t : ℝ) ^ (-b) * m k := by ring
  have hν_ge : μ₀ / 2 ≤ ν := by
    have h1 : m k - ν ≤ |ν - m k| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    have h2 : (μ₀ / 2) * (t : ℝ) ^ (-b) ≤ μ₀ / 2 := by
      calc
        (μ₀ / 2) * (t : ℝ) ^ (-b) ≤ (μ₀ / 2) * 1 := by gcongr
        _ = μ₀ / 2 := mul_one _
    linarith
  have hν_le : ν ≤ (3 / 2) * m k := by
    have h1 : ν - m k ≤ |ν - m k| := le_abs_self _
    have h2 : (1 / 2) * (t : ℝ) ^ (-b) * m k ≤ (1 / 2) * m k := by
      have hm_pos : 0 < m k := by linarith
      calc
        (1 / 2) * (t : ℝ) ^ (-b) * m k ≤ (1 / 2) * 1 * m k := by gcongr
        _ = (1 / 2) * m k := by ring
    linarith
  have hsub :
      {ω | m k / (t : ℝ) ^ b <
        |weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l - m k|} ⊆
      {ω | ¬ samplingSet t Z ω = S} ∪
        {ω | ((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) * ν ≤
          |(∑ j ∈ Finset.Icc 1 l, lam j * X (nthElem S j) ω) - ν|} := by
    intro ω hω
    by_cases hSω : samplingSet t Z ω = S
    · right
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hY_eq : weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l =
          ∑ j ∈ Finset.Icc 1 l, lam j * X (nthElem S j) ω := by
        rw [weightedAvg_eq_sum_weightTheta]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [lam, samplingTime_def, hSω]
      rw [hY_eq] at hω
      set Y : ℝ := ∑ j ∈ Finset.Icc 1 l, lam j * X (nthElem S j) ω
      have hdiv : m k / (t : ℝ) ^ b = (t : ℝ) ^ (-b) * m k := by
        rw [div_eq_mul_inv, Real.rpow_neg ht_pos.le]
        ring
      have htri : |Y - m k| ≤ |Y - ν| + |ν - m k| := abs_sub_le Y ν (m k)
      have h_half : (1 / 2) * (t : ℝ) ^ (-b) * m k < |Y - ν| := by linarith
      have h_third : ((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) * ν ≤ (1 / 2) * (t : ℝ) ^ (-b) * m k := by
        calc
          ((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) * ν
            ≤ ((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) * ((3 / 2) * m k) := by gcongr
          _ = (1 / 2) * (t : ℝ) ^ (-b) * m k := by ring
      linarith
    · exact Or.inl hSω
  have hnull : μS.real {ω | ¬ samplingSet t Z ω = S} = 0 := by
    have h0 : μS {ω | ¬ samplingSet t Z ω = S} = 0 := ae_iff.mp hS_ae
    simp [Measure.real, h0]
  have hl_le_t : l ≤ t := by
    have h1 : S.card ≤ t := by
      calc
        S.card ≤ (Finset.Icc 1 t).card := Finset.card_le_card hS_pow
        _ = t := by simp
    exact hl_mem.2.trans h1
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log l ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < l)) (by exact_mod_cast hl_le_t)
  have hlog2_le : Real.log 2 ≤ Real.log l :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ l))
  have hlog_sq_le : (Real.log l) ^ 2 ≤ (Real.log t) ^ 2 :=
    sq_le_sq' (by linarith) hlog_le
  have hlδ_ge : (1 / 4 : ℝ) ^ δ * (t : ℝ) ^ (δ * γ * (1 - β)) ≤ (l : ℝ) ^ δ := by
    calc
      (1 / 4 : ℝ) ^ δ * (t : ℝ) ^ (δ * γ * (1 - β))
        = (1 / 4 : ℝ) ^ δ * ((t : ℝ) ^ (γ * (1 - β))) ^ δ := by
          rw [← Real.rpow_mul ht_pos.le]
          ring_nf
      _ = ((1 / 4 : ℝ) * (t : ℝ) ^ (γ * (1 - β))) ^ δ := by
          rw [← Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht_pos.le _)]
      _ ≤ (l : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hl_ge_rpow hδ0.le
  have hsum_lam_sq : ∑ j ∈ Finset.Icc 1 l, lam j ^ 2 ≤
      5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2 / (t : ℝ) ^ (δ * γ * (1 - β)) := by
    have hsq0 := htheta_sq l hl_ge_L0
    have hlδ_pos : 0 < (l : ℝ) ^ δ := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < l)) δ
    have hden_pos : 0 < (1 / 4 : ℝ) ^ δ * (t : ℝ) ^ (δ * γ * (1 - β)) := by positivity
    calc
      ∑ j ∈ Finset.Icc 1 l, lam j ^ 2
        ≤ 5 * (Real.log l) ^ 2 / (l : ℝ) ^ δ := hsq0
      _ ≤ 5 * (Real.log t) ^ 2 / (l : ℝ) ^ δ := by gcongr
      _ ≤ 5 * (Real.log t) ^ 2 / ((1 / 4 : ℝ) ^ δ * (t : ℝ) ^ (δ * γ * (1 - β))) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hlδ_ge
      _ = 5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2 / (t : ℝ) ^ (δ * γ * (1 - β)) := by
          have h4inv : ((1 / 4 : ℝ) ^ δ)⁻¹ = (4 : ℝ) ^ δ := by
            rw [← Real.inv_rpow (by norm_num), show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
          rw [div_eq_mul_inv, mul_inv, h4inv]
          ring
  have hsum_lam_pos : 0 < ∑ j ∈ Finset.Icc 1 l, lam j ^ 2 :=
    Finset.sum_pos (fun j hj ↦ sq_pos_of_pos (hlam j hj))
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hl_mem.1⟩⟩
  have hrate :
      -(((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2) / (∑ j ∈ Finset.Icc 1 l, lam j ^ 2) ≤
        -(μ₀ ^ 2 / (180 * (4 : ℝ) ^ δ)) * (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) /
          (Real.log t) ^ 2 := by
    have hnum_ge : (μ₀ ^ 2 / 36) * (t : ℝ) ^ (-2 * b) ≤
        ((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2 := by
      have hsq_tb : ((t : ℝ) ^ (-b)) ^ 2 = (t : ℝ) ^ (-2 * b) := by
        have h1 : ((t : ℝ) ^ (-b)) ^ 2 = ((t : ℝ) ^ (-b)) ^ ((2 : ℕ) : ℝ) :=
          (Real.rpow_natCast _ 2).symm
        rw [h1, ← Real.rpow_mul ht_pos.le]
        ring_nf
      have hν_sq : (μ₀ / 2) ^ 2 ≤ ν ^ 2 := sq_le_sq' (by linarith) hν_ge
      calc
        (μ₀ ^ 2 / 36) * (t : ℝ) ^ (-2 * b)
          = (1 / 9 : ℝ) * (t : ℝ) ^ (-2 * b) * (μ₀ / 2) ^ 2 := by ring
        _ ≤ (1 / 9 : ℝ) * (t : ℝ) ^ (-2 * b) * ν ^ 2 := by gcongr
        _ = ((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2 := by
            rw [mul_pow, hsq_tb]
            ring
    have hlogt_pos : 0 < Real.log t := by linarith
    have hden_ub_pos : 0 < 5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2 / (t : ℝ) ^ (δ * γ * (1 - β)) := by
      positivity
    have hdiv_ge :
        ((μ₀ ^ 2 / 36) * (t : ℝ) ^ (-2 * b)) /
            (5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2 / (t : ℝ) ^ (δ * γ * (1 - β))) ≤
          (((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2) / (∑ j ∈ Finset.Icc 1 l, lam j ^ 2) := by
      calc
        ((μ₀ ^ 2 / 36) * (t : ℝ) ^ (-2 * b)) /
            (5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2 / (t : ℝ) ^ (δ * γ * (1 - β)))
          ≤ (((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2) /
              (5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2 / (t : ℝ) ^ (δ * γ * (1 - β))) := by
            gcongr
        _ ≤ (((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2) / (∑ j ∈ Finset.Icc 1 l, lam j ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) hsum_lam_pos hsum_lam_sq
    have hrhs_eq :
        ((μ₀ ^ 2 / 36) * (t : ℝ) ^ (-2 * b)) /
            (5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2 / (t : ℝ) ^ (δ * γ * (1 - β))) =
          (μ₀ ^ 2 / (180 * (4 : ℝ) ^ δ)) * (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) /
            (Real.log t) ^ 2 := by
      have hrpow : (t : ℝ) ^ (-2 * b) * (t : ℝ) ^ (δ * γ * (1 - β)) =
          (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) := by
        rw [← Real.rpow_add ht_pos]
        ring_nf
      rw [div_div_eq_mul_div]
      calc
        (μ₀ ^ 2 / 36) * (t : ℝ) ^ (-2 * b) * (t : ℝ) ^ (δ * γ * (1 - β)) /
            (5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2)
          = (μ₀ ^ 2 / 36) * ((t : ℝ) ^ (-2 * b) * (t : ℝ) ^ (δ * γ * (1 - β))) /
              (5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2) := by ring
        _ = (μ₀ ^ 2 / 36) * (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) /
              (5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2) := by rw [hrpow]
        _ = (μ₀ ^ 2 / (180 * (4 : ℝ) ^ δ)) * (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) /
              (Real.log t) ^ 2 := by ring
    calc
      -(((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2) / (∑ j ∈ Finset.Icc 1 l, lam j ^ 2)
        = -((((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2) /
            (∑ j ∈ Finset.Icc 1 l, lam j ^ 2)) := neg_div _ _
      _ ≤ -(((μ₀ ^ 2 / 36) * (t : ℝ) ^ (-2 * b)) /
              (5 * (4 : ℝ) ^ δ * (Real.log t) ^ 2 / (t : ℝ) ^ (δ * γ * (1 - β)))) :=
            neg_le_neg hdiv_ge
      _ = -((μ₀ ^ 2 / (180 * (4 : ℝ) ^ δ)) * (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) /
              (Real.log t) ^ 2) := by rw [hrhs_eq]
      _ = -(μ₀ ^ 2 / (180 * (4 : ℝ) ^ δ)) * (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) /
              (Real.log t) ^ 2 := by ring
  have hexp :
      2 * Real.exp (-(((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2) /
          (∑ j ∈ Finset.Icc 1 l, lam j ^ 2)) ≤
        2 * Real.exp (-(μ₀ ^ 2 / (180 * (4 : ℝ) ^ δ)) *
          (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) / (Real.log t) ^ 2) := by
    gcongr
  calc
    μS.real {ω | m k / (t : ℝ) ^ b <
        |weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l - m k|}
      ≤ μS.real ({ω | ¬ samplingSet t Z ω = S} ∪
          {ω | ((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) * ν ≤
            |(∑ j ∈ Finset.Icc 1 l, lam j * X (nthElem S j) ω) - ν|}) :=
        measureReal_mono hsub
    _ ≤ μS.real {ω | ¬ samplingSet t Z ω = S} +
          μS.real {ω | ((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) * ν ≤
            |(∑ j ∈ Finset.Icc 1 l, lam j * X (nthElem S j) ω) - ν|} :=
        measureReal_union_le _ _
    _ ≤ 0 + 2 * Real.exp (-(((1 / 3 : ℝ) * (t : ℝ) ^ (-b)) ^ 2 * ν ^ 2) /
          (∑ j ∈ Finset.Icc 1 l, lam j ^ 2)) := by
        rw [hnull]
        exact add_le_add le_rfl hhoeff
    _ ≤ 2 * Real.exp (-(μ₀ ^ 2 / (180 * (4 : ℝ) ^ δ)) *
          (t : ℝ) ^ (δ * γ * (1 - β) - 2 * b) / (Real.log t) ^ 2) := by
        rw [zero_add]
        exact hexp

private lemma measurableSet_trackingGoodEvent_weightedAvg {Ω : Type*} [MeasurableSpace Ω]
    {t M : ℕ} {s : ℕ → ℕ} {m : ℕ → ℝ} {b β γ δ : ℝ} {X Z : ℕ → Ω → ℝ}
    (hX_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (X j))
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1) :
    MeasurableSet
      (trackingGoodEvent t M s m b β γ Z
        (fun l ω ↦ weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l)) := by
  rw [trackingGoodEvent_def, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · have hcard_meas : Measurable (fun ω ↦ ((samplingSet t Z ω).card : ℝ)) := by
      simp_rw [card_samplingSet_eq_sum hZ_bern]
      exact Finset.measurable_sum _ fun j hj ↦ hZ_meas j hj
    exact hcard_meas measurableSet_Iic
  · simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun l ↦ ?_
    let P : Finset ℕ → Ω → Prop := fun S ω ↦
      l ∈ Finset.Icc 1 S.card →
        (s k : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ) →
        nthElem S l < s (k + 1) →
        |∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * X (nthElem S j) ω - m k| ≤
          m k / (t : ℝ) ^ b
    have heq :
        {ω | l ∈ Finset.Icc 1 (samplingSet t Z ω).card →
          (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ) →
          samplingTime t Z l ω < s (k + 1) →
          |weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l - m k| ≤
            m k / (t : ℝ) ^ b} =
        ⋃ S ∈ (Finset.Icc 1 t).powerset, ({ω | samplingSet t Z ω = S} ∩ {ω | P S ω}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_powerset]
      constructor
      · intro hω
        refine ⟨samplingSet t Z ω, samplingSet_subset, rfl, fun hl hge hlt ↦ ?_⟩
        have hY : weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l =
            ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * X (nthElem (samplingSet t Z ω) j) ω := by
          rw [weightedAvg_eq_sum_weightTheta]
          rfl
        rw [← hY]
        exact hω hl hge hlt
      · rintro ⟨S, _, hSω, hP⟩ hl hge hlt
        rw [hSω] at hl
        have hT : samplingTime t Z l ω = nthElem S l := by simp [samplingTime_def, hSω]
        rw [hT] at hge hlt
        have hY : weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l =
            ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * X (nthElem S j) ω := by
          rw [weightedAvg_eq_sum_weightTheta]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [samplingTime_def, hSω]
        rw [hY]
        exact hP hl hge hlt
    rw [heq]
    refine MeasurableSet.biUnion (Finset.Icc 1 t).powerset.countable_toSet fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    refine MeasurableSet.inter (measurableSet_samplingSet_eq t hZ_meas S) ?_
    by_cases hcond : l ∈ Finset.Icc 1 S.card ∧
        (s k : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ) ∧ nthElem S l < s (k + 1)
    · have hl_mem := Finset.mem_Icc.mp hcond.1
      have hg_meas : Measurable
          (fun ω ↦ ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * X (nthElem S j) ω) := by
        refine Finset.measurable_sum _ fun j hj ↦ ?_
        have hj_mem := Finset.mem_Icc.mp hj
        exact Measurable.const_mul
          (hX_meas (nthElem S j) (hS (nthElem_mem hj_mem.1 (hj_mem.2.trans hl_mem.2)))) _
      have hP_eq : {ω | P S ω} =
          {ω | |∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * X (nthElem S j) ω - m k| ≤
            m k / (t : ℝ) ^ b} := by
        ext ω
        simp only [P, Set.mem_ofPred_eq]
        exact ⟨fun hP ↦ hP hcond.1 hcond.2.1 hcond.2.2, fun h _ _ _ ↦ h⟩
      rw [hP_eq]
      exact (hg_meas.sub_const _).norm measurableSet_Iic
    · have hP_univ : {ω | P S ω} = Set.univ := by
        ext ω
        simp only [P, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro h1 h2 h3
        exact False.elim (hcond ⟨h1, h2, h3⟩)
      rw [hP_univ]
      exact MeasurableSet.univ

/-- Theorem 1 (`\label{thm_seq}`, eq. `\ref{e_good_est_ax}`): for `0 < β < γ < γ₀ ≤ 1` and
`0 < δ < (γ - β) / (1 - β)`, there exist `b, θ > 0` and a threshold `t₀ ≥ 2` such that for all
`t ≥ t₀`, the recursive weighted running average `Y_l` satisfies `ℙ(E_good) ≥ 1 - exp(-t^θ)`. -/
theorem thm_seq {γ₀ μ₀ β γ δ : ℝ}
    (hγ₀_le : γ₀ ≤ 1) (hμ₀ : 0 < μ₀)
    (hβ_pos : 0 < β) (hβγ : β < γ) (hγγ₀ : γ < γ₀)
    (hδ_pos : 0 < δ) (hδ_lt : δ < (γ - β) / (1 - β)) :
    ∃ b : ℝ, 0 < b ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ t₀ : ℕ, 2 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
        {M : ℕ} {s : ℕ → ℕ} {m : ℕ → ℝ} {X Z : ℕ → Ω → ℝ},
        s 1 = 1 →
        (∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1)) →
        s M = t → 1 ≤ M →
        (∀ j ∈ Finset.Icc 1 t, Measurable (X j)) →
        (∀ j ∈ Finset.Icc 1 t, Measurable (Z j)) →
        iIndepFun (Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))) ℙ →
        (∀ j ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ X j ω ∧ X j ω ≤ 1) →
        (∀ k ∈ Finset.Icc 1 (M - 1), ∀ j, s k ≤ j → j < s (k + 1) → ∫ ω, X j ω ∂ℙ = m k) →
        (∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1) →
        (∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) →
        (∀ k ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ γ₀ ≤ ((s (k + 1) - s k : ℕ) : ℝ)) →
        (∀ k ∈ Finset.Icc 1 (M - 1), μ₀ ≤ m k) →
        1 - Real.exp (-(t : ℝ) ^ θ) ≤
          (ℙ : Measure Ω).real
            (trackingGoodEvent t M s m b β γ Z
              (fun l ω ↦ weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l)) := by
  have hβ1 : β < 1 := by linarith
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hgmb : 0 < γ - β := sub_pos.mpr hβγ
  set b : ℝ := δ * γ * (1 - β) / 4
  have hb : 0 < b := by
    dsimp [b]
    exact div_pos (mul_pos (mul_pos hδ_pos (by linarith)) h1mb) (by norm_num)
  obtain ⟨t_step3, ht_step3, hstep3⟩ :=
    step3_cond_concentration_bound hγ₀_le hμ₀ hβ_pos hβγ hγγ₀ hδ_pos hδ_lt hb
  obtain ⟨t_rpow2, ht_rpow2⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / γ))
  set c_samp : ℝ := min (1 / 16) (1 / 32)
  have hc_samp : 0 < c_samp := by positivity
  set p_samp : ℝ := min (1 - β) (min (γ * (1 - β)) (γ - β))
  have hp_samp : 0 < p_samp := by
    dsimp [p_samp]
    exact lt_min h1mb (lt_min (mul_pos (by linarith) h1mb) hgmb)
  obtain ⟨t_s, ht_s, hdom_s⟩ := four_mul_nat_mul_exp_neg_rpow_le hc_samp hp_samp
  set c_conc : ℝ := μ₀ ^ 2 / (180 * (4 : ℝ) ^ δ)
  have hc_conc : 0 < c_conc := by positivity
  set p_conc : ℝ := δ * γ * (1 - β) / 2
  have hp_conc : 0 < p_conc := by
    dsimp [p_conc]
    exact div_pos (mul_pos (mul_pos hδ_pos (by linarith)) h1mb) (by norm_num)
  obtain ⟨t_c, ht_c, hdom_c⟩ := two_mul_nat_mul_exp_neg_rpow_div_log_sq_le hc_conc hp_conc
  set p_top : ℝ := min (p_samp / 2) (p_conc / 4)
  have hp_top : 0 < p_top := by positivity
  obtain ⟨t_f, ht_f, hdom_f⟩ :=
    four_mul_nat_mul_exp_neg_rpow_le (by norm_num : (0 : ℝ) < 1) hp_top
  refine ⟨b, hb, p_top / 2, by positivity,
    max t_step3 (max t_rpow2 (max t_s (max t_c t_f))),
    ht_step3.trans (le_max_left _ _),
    fun t ht Ω _ _ M s m X Z hs_one hs_mono hs_top hM hX_meas hZ_meas hXZ_indep
      hX_bounds hpiece hZ_bern hZ_prob hs_gap hm_ge ↦ ?_⟩
  have htt_step3 : t_step3 ≤ t := (le_max_left _ _).trans ht
  have htt_rpow2 : t_rpow2 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htt_s : t_s ≤ t :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht
  have htt_c : t_c ≤ t :=
    ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans ht
  have htt_f : t_f ≤ t :=
    ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans ht
  have ht2 : 2 ≤ t := ht_step3.trans htt_step3
  have ht1_nat : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1_nat
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1_nat
  have htγ2 : (2 : ℝ) ≤ (t : ℝ) ^ γ := by
    have hlt : (2 : ℝ) ^ (1 / γ) < (t : ℝ) := ht_rpow2.trans_le (Nat.cast_le.mpr htt_rpow2)
    calc
      (2 : ℝ) = ((2 : ℝ) ^ (1 / γ)) ^ γ := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
      _ ≤ (t : ℝ) ^ γ := Real.rpow_le_rpow (by positivity) hlt.le (by linarith)
  let G : Set Ω := trackingGoodEvent t M s m b β γ Z
    (fun l ω ↦ weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l)
  have hZ_indep' : iIndepFun (fun j : Fin t ↦ Z (j.1 + 1)) ℙ :=
    iIndepFun.precomp (g := Sum.inr) Sum.inr_injective hXZ_indep
  have h_samp := step1_good_sampling_prob ht1_nat htγ2 hβ_pos hβ1 hγγ₀.le hs_one hs_mono hs_top
    hM hs_gap hZ_meas hZ_indep' hZ_bern hZ_prob
  have h_cond : ∀ S ∈ (Finset.Icc 1 t).powerset, recursiveNicePred t M s β γ S →
      (ℙ : Measure Ω) {ω | samplingSet t Z ω = S} ≠ 0 →
      ((ℙ : Measure Ω)[|{ω | samplingSet t Z ω = S}]).real Gᶜ ≤
        2 * (t : ℝ) * Real.exp (-c_conc * (t : ℝ) ^ p_conc / (Real.log t) ^ 2) := by
    intro S hS_pow hS_nice hA_pos
    have hS_pow' := hS_pow
    rw [Finset.mem_powerset] at hS_pow'
    let A : Set Ω := {ω | samplingSet t Z ω = S}
    let μS : Measure Ω := (ℙ : Measure Ω)[|A]
    obtain ⟨hprob, _, _, hS_ae⟩ := cond_samplingSet_spec t hX_meas hZ_meas hXZ_indep S hA_pos
    let Bad : ℕ → ℕ → Set Ω := fun k l ↦
      {ω | m k / (t : ℝ) ^ b <
        |weightedAvg δ (fun j ↦ samplingTime t Z j ω) (fun j ↦ X j ω) l - m k|}
    let GoodPairs : Finset (ℕ × ℕ) :=
      ((Finset.Icc 1 (M - 1)).product (Finset.Icc 1 S.card)).filter
        (fun kl ↦ (s kl.1 : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S kl.2 : ℝ) ∧
          nthElem S kl.2 < s (kl.1 + 1))
    have hsub : Gᶜ ⊆ {ω | ¬ samplingSet t Z ω = S} ∪
        ⋃ kl ∈ GoodPairs, Bad kl.1 kl.2 := by
      intro ω hω
      by_cases hSω : samplingSet t Z ω = S
      · right
        simp only [G, mem_trackingGoodEvent, Set.mem_compl_iff, not_and,
          not_forall, not_le] at hω
        obtain ⟨k, hk, l, hl, hge, hlt, herr⟩ := hω (hSω ▸ hS_nice.1)
        rw [hSω] at hl
        have hT : samplingTime t Z l ω = nthElem S l := by simp [samplingTime_def, hSω]
        rw [hT] at hge hlt
        exact Set.mem_biUnion (x := (k, l))
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hk, hl⟩, hge, hlt⟩) herr
      · exact Or.inl hSω
    have hcard_GoodPairs : (GoodPairs.card : ℝ) ≤ (t : ℝ) := by
      have hinj : Set.InjOn Prod.snd (GoodPairs : Set (ℕ × ℕ)) := by
        rintro ⟨k₁, l₁⟩ h1 ⟨k₂, l₂⟩ h2 heq
        dsimp only at heq
        subst heq
        rw [Finset.mem_coe, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at h1 h2
        dsimp only at h1 h2
        have hk_eq : k₁ = k₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
          · have hs_le : s (k₁ + 1) ≤ s k₂ :=
              seq_mono_of_strictMono hs_mono (by omega) hlt_k
                ((Finset.mem_Icc.mp h2.1.1).2.trans (Nat.sub_le M 1))
            have h1_lt : (nthElem S l₁ : ℝ) < (s (k₁ + 1) : ℝ) := Nat.cast_lt.mpr h1.2.2
            have h2_ge : (s k₂ : ℝ) ≤ (nthElem S l₁ : ℝ) := by
              have hγ_nn : 0 ≤ (t : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg t) γ
              linarith [h2.2.1]
            have h12 : (s (k₁ + 1) : ℝ) ≤ (s k₂ : ℝ) := Nat.cast_le.mpr hs_le
            linarith
          · have hs_le : s (k₂ + 1) ≤ s k₁ :=
              seq_mono_of_strictMono hs_mono (by omega) hgt_k
                ((Finset.mem_Icc.mp h1.1.1).2.trans (Nat.sub_le M 1))
            have h2_lt : (nthElem S l₁ : ℝ) < (s (k₂ + 1) : ℝ) := Nat.cast_lt.mpr h2.2.2
            have h1_ge : (s k₁ : ℝ) ≤ (nthElem S l₁ : ℝ) := by
              have hγ_nn : 0 ≤ (t : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg t) γ
              linarith [h1.2.1]
            have h21 : (s (k₂ + 1) : ℝ) ≤ (s k₁ : ℝ) := Nat.cast_le.mpr hs_le
            linarith
        subst hk_eq
        rfl
      have himg : GoodPairs.image Prod.snd ⊆ Finset.Icc 1 t := by
        intro l hl
        rw [Finset.mem_image] at hl
        rcases hl with ⟨⟨k, l'⟩, hkl, rfl⟩
        rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hkl
        dsimp only at hkl
        have hl' := Finset.mem_Icc.mp hkl.1.2
        have hS_le_t : S.card ≤ t := by
          calc
            S.card ≤ (Finset.Icc 1 t).card := Finset.card_le_card hS_pow'
            _ = t := by simp
        exact Finset.mem_Icc.mpr ⟨hl'.1, hl'.2.trans hS_le_t⟩
      calc
        (GoodPairs.card : ℝ)
          = ((GoodPairs.image Prod.snd).card : ℝ) := by
            rw [Finset.card_image_of_injOn hinj]
        _ ≤ ((Finset.Icc 1 t).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card himg)
        _ = (t : ℝ) := by simp
    have hbi : μS.real (⋃ kl ∈ GoodPairs, Bad kl.1 kl.2) ≤
        ∑ kl ∈ GoodPairs, μS.real (Bad kl.1 kl.2) := by
      induction GoodPairs using Finset.induction_on with
      | empty => simp
      | insert kl I hkl ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hkl]
        exact (measureReal_union_le _ _).trans (add_le_add_right ih _)
    have hpair : ∀ kl ∈ GoodPairs,
        μS.real (Bad kl.1 kl.2) ≤
          2 * Real.exp (-c_conc * (t : ℝ) ^ p_conc / (Real.log t) ^ 2) := by
      rintro ⟨k, l⟩ hkl
      rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hkl
      dsimp only at hkl
      have hexp_eq : δ * γ * (1 - β) - 2 * b = p_conc := by dsimp [b, p_conc]; ring
      have h3 := hstep3 t htt_step3 hs_one hs_mono hs_top hX_meas hZ_meas hXZ_indep
        hX_bounds hpiece hm_ge S hS_pow hS_nice hA_pos k hkl.1.1 l hkl.1.2 hkl.2.1 hkl.2.2
      simpa only [c_conc, hexp_eq] using h3
    have hnull : μS.real {ω | ¬ samplingSet t Z ω = S} = 0 := by
      have h0 : μS {ω | ¬ samplingSet t Z ω = S} = 0 := ae_iff.mp hS_ae
      simp [Measure.real, h0]
    calc
      μS.real Gᶜ
        ≤ μS.real ({ω | ¬ samplingSet t Z ω = S} ∪ ⋃ kl ∈ GoodPairs, Bad kl.1 kl.2) :=
          measureReal_mono hsub
      _ ≤ μS.real {ω | ¬ samplingSet t Z ω = S} +
            μS.real (⋃ kl ∈ GoodPairs, Bad kl.1 kl.2) := measureReal_union_le _ _
      _ ≤ 0 + ∑ kl ∈ GoodPairs, μS.real (Bad kl.1 kl.2) := by
          rw [hnull]
          exact add_le_add le_rfl hbi
      _ ≤ ∑ _kl ∈ GoodPairs,
            2 * Real.exp (-c_conc * (t : ℝ) ^ p_conc / (Real.log t) ^ 2) := by
          rw [zero_add]
          exact Finset.sum_le_sum hpair
      _ = (GoodPairs.card : ℝ) *
            (2 * Real.exp (-c_conc * (t : ℝ) ^ p_conc / (Real.log t) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (t : ℝ) * (2 * Real.exp (-c_conc * (t : ℝ) ^ p_conc / (Real.log t) ^ 2)) := by
          gcongr
      _ = 2 * (t : ℝ) * Real.exp (-c_conc * (t : ℝ) ^ p_conc / (Real.log t) ^ 2) := by ring
  have hpart := measureReal_compl_le_of_partition t Z hZ_meas G (recursiveNicePred t M s β γ)
    (by positivity) h_samp h_cond
  have hG_meas : MeasurableSet G :=
    measurableSet_trackingGoodEvent_weightedAvg hX_meas hZ_meas hZ_bern
  rw [measureReal_compl hG_meas, measureReal_def, measure_univ, ENNReal.toReal_one] at hpart
  have hpow_nn : 0 ≤ (t : ℝ) ^ p_samp := Real.rpow_nonneg ht_pos.le _
  have hp1 : p_samp ≤ 1 - β := min_le_left _ _
  have hp2 : p_samp ≤ γ * (1 - β) := (min_le_right _ _).trans (min_le_left _ _)
  have hp3 : p_samp ≤ γ - β := (min_le_right _ _).trans (min_le_right _ _)
  have hpow1 : (t : ℝ) ^ p_samp ≤ (t : ℝ) ^ (1 - β) := Real.rpow_le_rpow_of_exponent_le ht1 hp1
  have hpow2 : (t : ℝ) ^ p_samp ≤ (t : ℝ) ^ (γ * (1 - β)) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hp2
  have hpow3 : (t : ℝ) ^ p_samp ≤ (t : ℝ) ^ (γ - β) := Real.rpow_le_rpow_of_exponent_le ht1 hp3
  have hc1 : c_samp ≤ 1 / 16 := min_le_left _ _
  have hc2 : c_samp ≤ 1 / 32 := min_le_right _ _
  have hexp1 : Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) ≤
      Real.exp (-c_samp * (t : ℝ) ^ p_samp) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hexp2 : Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) ≤
      Real.exp (-c_samp * (t : ℝ) ^ p_samp) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hexp3 : Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β)) ≤
      Real.exp (-c_samp * (t : ℝ) ^ p_samp) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hsamp_dom :
      2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
          2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) +
          2 * (t : ℝ) * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β)) ≤
        Real.exp (-(t : ℝ) ^ (p_samp / 2)) := by
    have h12 : 2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
        2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) ≤
        4 * Real.exp (-c_samp * (t : ℝ) ^ p_samp) := by linarith
    calc
      2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
          2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) +
          2 * (t : ℝ) * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β))
        ≤ 4 * Real.exp (-c_samp * (t : ℝ) ^ p_samp) +
            2 * (t : ℝ) * Real.exp (-c_samp * (t : ℝ) ^ p_samp) := by gcongr
      _ ≤ 2 * (t : ℝ) * Real.exp (-c_samp * (t : ℝ) ^ p_samp) +
            2 * (t : ℝ) * Real.exp (-c_samp * (t : ℝ) ^ p_samp) := by
          have h2t : (4 : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast (by omega : 4 ≤ 2 * t)
          gcongr
      _ = 4 * (t : ℝ) * Real.exp (-c_samp * (t : ℝ) ^ p_samp) := by ring
      _ ≤ Real.exp (-(t : ℝ) ^ (p_samp / 2)) := hdom_s t htt_s
  have hconc_dom := hdom_c t htt_c
  have hptop1 : (t : ℝ) ^ p_top ≤ (t : ℝ) ^ (p_samp / 2) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (min_le_left _ _)
  have hptop2 : (t : ℝ) ^ p_top ≤ (t : ℝ) ^ (p_conc / 4) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (min_le_right _ _)
  have hexp_top1 : Real.exp (-(t : ℝ) ^ (p_samp / 2)) ≤ Real.exp (-(t : ℝ) ^ p_top) := by
    rw [Real.exp_le_exp]
    linarith
  have hexp_top2 : Real.exp (-(t : ℝ) ^ (p_conc / 4)) ≤ Real.exp (-(t : ℝ) ^ p_top) := by
    rw [Real.exp_le_exp]
    linarith
  have h2_le_4t : (2 : ℝ) * Real.exp (-1 * (t : ℝ) ^ p_top) ≤
      4 * (t : ℝ) * Real.exp (-1 * (t : ℝ) ^ p_top) := by
    have h24 : (2 : ℝ) ≤ 4 * (t : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right h24 (Real.exp_pos _).le
  have herr_total : 1 - (ℙ : Measure Ω).real G ≤ Real.exp (-(t : ℝ) ^ (p_top / 2)) := by
    calc
      1 - (ℙ : Measure Ω).real G
        ≤ (2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
              2 * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ * (1 - β))) +
              2 * (t : ℝ) * Real.exp (-(1 / 32) * (t : ℝ) ^ (γ - β))) +
            2 * (t : ℝ) * Real.exp (-c_conc * (t : ℝ) ^ p_conc / (Real.log t) ^ 2) := hpart
      _ ≤ Real.exp (-(t : ℝ) ^ (p_samp / 2)) + Real.exp (-(t : ℝ) ^ (p_conc / 4)) :=
          add_le_add hsamp_dom hconc_dom
      _ ≤ Real.exp (-(t : ℝ) ^ p_top) + Real.exp (-(t : ℝ) ^ p_top) :=
          add_le_add hexp_top1 hexp_top2
      _ = 2 * Real.exp (-1 * (t : ℝ) ^ p_top) := by
          rw [neg_one_mul]
          ring
      _ ≤ 4 * (t : ℝ) * Real.exp (-1 * (t : ℝ) ^ p_top) := h2_le_4t
      _ ≤ Real.exp (-(t : ℝ) ^ (p_top / 2)) := hdom_f t htt_f
  linarith

end Step2And3

end Papers.arxiv_2404_02266

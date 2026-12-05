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

public import Papers.arxiv_2404_02266.Concentration
public import Papers.arxiv_2404_02266.Estimates

/-!
# Known-Transition-Time Epoch Estimator Tracking Analysis

This module analyzes the known-transition-time running average estimator `R_l` (`knownEpochAvg`)
from Section 2 of the paper.

## Main declarations

- `Papers.arxiv_2404_02266.integral_epochSamplingSet_card_ge`: expected sample count lower bound
  `\mathbb{E}(\#\mathcal{E}_{k,\gamma}(t)) \ge t^{\gamma - \beta}` (`\ref{ek_size}`).
- `Papers.arxiv_2404_02266.prob_epochSamplingSet_card_lt`: Chernoff lower-tail bound for
  `\#\mathcal{E}_{k,\gamma}(t)` (`\ref{ek_dev2}`).
- `Papers.arxiv_2404_02266.prob_samplingSet_card_gt`: Chernoff upper-tail bound for
  `\#\mathcal{E}(t)` (`\ref{ek_dev_two}`).
- `Papers.arxiv_2404_02266.cond_knownEpochAvg_dev_le`: conditional Hoeffding deviation bound for
  `R_l` around `m(k)` (`\ref{rl_est}`).
- `Papers.arxiv_2404_02266.known_transitions_tracking_bound` and
  `Papers.arxiv_2404_02266.known_transitions_tracking`: high-probability tracking guarantee
  for `R_l` on `F_good` (`\ref{f_good_est}`).

## Source correspondence

- `mean_track_sub.tex` (`arXiv:2404.02266v1`):
  - Section 2: equations `\label{ek_size}`, and `\label{f_good_est}`.

## Formalization Notes

- In `(\ref{f_good_est})` (lines 418–421), substituting `\epsilon = t^{-b}` into `(\ref{rl_est})`
  produces the exponent `\gamma - \beta - 2b` (rather than `\gamma(1 - \beta) - 2b`), requiring
  `0 < b < (\gamma - \beta) / 2` and `t` sufficiently large for `1 - \exp(-t^\theta)` tracking;
  see `README.md#formalization-notes` and `Papers/arxiv_2404_02266/Counterexample.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2404_02266

section Helpers

lemma le_seq_of_strictMono {M : ℕ} {s : ℕ → ℕ}
    (hs_one : s 1 = 1) (hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hkM : k ≤ M) :
    k ≤ s k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk1 with h1 | hgt
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [hs_one]
    · have hk_mem : k ∈ Finset.Icc 1 (M - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hlt := hs_mono k hk_mem
      have ihk := ih (by omega) (by omega)
      omega

lemma seq_mono_of_strictMono {M : ℕ} {s : ℕ → ℕ}
    (hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ M) :
    s a ≤ s b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hb_mem : b ∈ Finset.Icc 1 (M - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (ih (by omega) (by omega)).trans (hs_mono b hb_mem).le

lemma epoch_window_sub_t {t M : ℕ} {s : ℕ → ℕ} {γ γ₀ : ℝ}
    (ht : 1 ≤ t) (hγγ₀ : γ ≤ γ₀)
    (hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1))
    (hs_top : s M = t)
    (hs_gap : ∀ k ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ γ₀ ≤ ((s (k + 1) - s k : ℕ) : ℝ))
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (M - 1)) :
    (s k : ℝ) + (t : ℝ) ^ γ ≤ (t : ℝ) := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
  have hpow : (t : ℝ) ^ γ ≤ (t : ℝ) ^ γ₀ := Real.rpow_le_rpow_of_exponent_le ht1 hγγ₀
  have hgap := hs_gap k hk
  have hlt := hs_mono k hk
  have hsub_cast : ((s (k + 1) - s k : ℕ) : ℝ) = (s (k + 1) : ℝ) - (s k : ℝ) :=
    Nat.cast_sub hlt.le
  rw [Finset.mem_Icc] at hk
  have hs_le_t : s (k + 1) ≤ t := by
    rw [← hs_top]
    exact seq_mono_of_strictMono hs_mono (by omega) (by omega) (by omega)
  have hs_le_t_real : (s (k + 1) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hs_le_t
  linarith

lemma epochSamplingSet_eq_filter_Icc {Ω : Type*} {t s_k : ℕ} {γ : ℝ} (Z : ℕ → Ω → ℝ) (ω : Ω)
    (hsk : 1 ≤ s_k) (h_upper : (s_k : ℝ) + (t : ℝ) ^ γ ≤ (t : ℝ))
    (hγ_nn : 0 ≤ (t : ℝ) ^ γ) :
    epochSamplingSet t s_k γ Z ω =
      (Finset.Icc s_k (s_k + Nat.floor ((t : ℝ) ^ γ))).filter (fun j ↦ Z j ω = 1) := by
  set K : ℕ := Nat.floor ((t : ℝ) ^ γ)
  ext j
  simp only [epochSamplingSet_def, Finset.mem_filter, mem_samplingSet, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, _, hZ⟩, h1, h2⟩
    refine ⟨⟨h1, ?_⟩, hZ⟩
    have hsub : ((j - s_k : ℕ) : ℝ) ≤ (t : ℝ) ^ γ := by
      rw [Nat.cast_sub h1]
      linarith
    have hjK : j - s_k ≤ K := (Nat.le_floor_iff hγ_nn).mpr hsub
    omega
  · rintro ⟨⟨h1, h2⟩, hZ⟩
    have hjK : j - s_k ≤ K := by omega
    have hsub : ((j - s_k : ℕ) : ℝ) ≤ (t : ℝ) ^ γ := (Nat.le_floor_iff hγ_nn).mp hjK
    rw [Nat.cast_sub h1] at hsub
    have hj_real : (j : ℝ) ≤ (s_k : ℝ) + (t : ℝ) ^ γ := by linarith
    have hj_t : j ≤ t := by
      have : (j : ℝ) ≤ (t : ℝ) := hj_real.trans h_upper
      exact Nat.cast_le.mp this
    exact ⟨⟨by omega, hj_t, hZ⟩, h1, hj_real⟩

end Helpers

section SampleCounts

/-- Expected sample count lower bound (`\ref{ek_size}`):
`t ^ (γ - β) ≤ 𝔼(#\mathcal{E}_{k,\gamma}(t))`. -/
theorem integral_epochSamplingSet_card_ge {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t s_k : ℕ} {β γ : ℝ} (ht : 1 ≤ t) (hβ : 0 < β)
    (hsk : 1 ≤ s_k) (h_upper : (s_k : ℝ) + (t : ℝ) ^ γ ≤ (t : ℝ))
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1)
    (hZ_prob : ∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) :
    (t : ℝ) ^ (γ - β) ≤ ∫ ω, ((epochSamplingSet t s_k γ Z ω).card : ℝ) ∂ℙ := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hγ_nn : 0 ≤ (t : ℝ) ^ γ := Real.rpow_nonneg ht_pos.le γ
  set K : ℕ := Nat.floor ((t : ℝ) ^ γ)
  have hK_le : (K : ℝ) ≤ (t : ℝ) ^ γ := Nat.floor_le hγ_nn
  have hK_upper : s_k + K ≤ t := by
    have : ((s_k + K : ℕ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp this
  set I : Finset ℕ := Finset.Icc s_k (s_k + K)
  have hI_sub : I ⊆ Finset.Icc 1 t := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  have hcard_eq : ∀ ω, ((epochSamplingSet t s_k γ Z ω).card : ℝ) = ∑ j ∈ I, Z j ω := by
    intro ω
    rw [epochSamplingSet_eq_filter_Icc Z ω hsk h_upper hγ_nn, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases hZ_bern j (hI_sub hj) ω with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hcard_eq]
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
  have hcard_I : (I.card : ℝ) = (K : ℝ) + 1 := by
    have h1 : I.card = K + 1 := by
      dsimp [I]
      rw [Nat.card_Icc]
      omega
    rw [h1]
    push_cast
    ring
  have htγ_le : (t : ℝ) ^ γ ≤ (K : ℝ) + 1 := (Nat.lt_floor_add_one ((t : ℝ) ^ γ)).le
  calc
    (t : ℝ) ^ (γ - β) = (t : ℝ) ^ γ * (t : ℝ) ^ (-β) := by
      rw [show γ - β = γ + -β by ring, Real.rpow_add ht_pos]
    _ ≤ ((K : ℝ) + 1) * (t : ℝ) ^ (-β) := by gcongr
    _ = (I.card : ℝ) * (t : ℝ) ^ (-β) := by rw [hcard_I]
    _ = ∑ _j ∈ I, (t : ℝ) ^ (-β) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ I, (j : ℝ) ^ (-β) := Finset.sum_le_sum hterm

/-- Chernoff lower-tail bound for `#\mathcal{E}_{k,\gamma}(t)` (`\ref{ek_dev2}`). -/
theorem prob_epochSamplingSet_card_lt {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t s_k : ℕ} {β γ : ℝ} (ht : 1 ≤ t) (hβ : 0 < β)
    (hsk : 1 ≤ s_k) (h_upper : (s_k : ℝ) + (t : ℝ) ^ γ ≤ (t : ℝ))
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hZ_indep : iIndepFun (fun j : Fin t ↦ Z (j.1 + 1)) ℙ)
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1)
    (hZ_prob : ∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) :
    (ℙ : Measure Ω).real {ω | ((epochSamplingSet t s_k γ Z ω).card : ℝ) <
        (1 / 2) * (t : ℝ) ^ (γ - β)} ≤
      2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hγ_nn : 0 ≤ (t : ℝ) ^ γ := Real.rpow_nonneg ht_pos.le γ
  set K : ℕ := Nat.floor ((t : ℝ) ^ γ)
  have hK_le : (K : ℝ) ≤ (t : ℝ) ^ γ := Nat.floor_le hγ_nn
  have hK_upper : s_k + K ≤ t := by
    have : ((s_k + K : ℕ) : ℝ) ≤ (t : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp this
  set I : Finset ℕ := Finset.Icc s_k (s_k + K)
  have hI_sub : I ⊆ Finset.Icc 1 t := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    omega
  have hcard_eq : ∀ ω, ((epochSamplingSet t s_k γ Z ω).card : ℝ) = ∑ j ∈ I, Z j ω := by
    intro ω
    rw [epochSamplingSet_eq_filter_Icc Z ω hsk h_upper hγ_nn, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases hZ_bern j (hI_sub hj) ω with h0 | h1
    · simp [h0]
    · simp [h1]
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
  set μE : ℝ := ∫ ω', ∑ j ∈ I, Z j ω' ∂ℙ
  have hμE_ge : (t : ℝ) ^ (γ - β) ≤ μE := by
    have h1 := integral_epochSamplingSet_card_ge ht hβ hsk h_upper hZ_meas hZ_bern hZ_prob
    simpa only [hcard_eq] using h1
  have hsub : {ω | ((epochSamplingSet t s_k γ Z ω).card : ℝ) < (1 / 2) * (t : ℝ) ^ (γ - β)} ⊆
      {ω | (1 / 2) * μE ≤ |(∑ j ∈ I, Z j ω) - μE|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hcard_eq ω] at hω
    have hlt : ∑ j ∈ I, Z j ω < (1 / 2) * μE := by linarith
    exact le_trans (by linarith) (neg_le_abs _)
  have hexp : 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * μE) ≤
      2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) := by
    have hrate : -((1 / 2 : ℝ) ^ 2 / 4) * μE ≤ -(1 / 16) * (t : ℝ) ^ (γ - β) := by linarith
    gcongr
  exact (measureReal_mono hsub).trans (hchern.trans hexp)

/-- Chernoff upper-tail bound for `#\mathcal{E}(t)` (`\ref{ek_dev_two}`). -/
theorem prob_samplingSet_card_gt {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t : ℕ} {β : ℝ} (ht : 1 ≤ t) (hβ0 : 0 < β) (hβ1 : β < 1)
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hZ_indep : iIndepFun (fun j : Fin t ↦ Z (j.1 + 1)) ℙ)
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1)
    (hZ_prob : ∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) :
    (ℙ : Measure Ω).real {ω | 4 * (t : ℝ) ^ (1 - β) / (1 - β) <
        ((samplingSet t Z ω).card : ℝ)} ≤
      2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h1mb : 0 < 1 - β := sub_pos.mpr hβ1
  have hZ_pos : ∀ j ∈ Finset.Icc 1 t, 0 < (ℙ : Measure Ω).real {ω | Z j ω = 1} := by
    intro j hj
    rw [hZ_prob j hj]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) _
  have hchern := lemma1a t hZ_meas hZ_indep hZ_bern hZ_pos (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  set μtot : ℝ := ∫ ω', ∑ j ∈ Finset.Icc 1 t, Z j ω' ∂ℙ
  have hμtot_eq : μtot = ∑ j ∈ Finset.Icc 1 t, (j : ℝ) ^ (-β) := by
    dsimp [μtot]
    rw [integral_sum_eq_of_zero_or_one hZ_meas hZ_bern]
    exact Finset.sum_congr rfl fun j hj ↦ hZ_prob j hj
  have hμtot_ge : (t : ℝ) ^ (1 - β) ≤ μtot := by
    rw [hμtot_eq]
    exact sum_Icc_one_rpow_neg_ge ht hβ0
  have hμtot_le : μtot ≤ 2 * (t : ℝ) ^ (1 - β) / (1 - β) := by
    rw [hμtot_eq]
    have hle := sum_rpow_neg_le le_rfl ht hβ0 hβ1
    simp only [Nat.cast_one, Real.one_rpow] at hle
    have h_alg : 1 + ((t : ℝ) ^ (1 - β) - 1) / (1 - β) ≤ 2 * (t : ℝ) ^ (1 - β) / (1 - β) := by
      have hnonneg : 0 ≤ (t : ℝ) ^ (1 - β) := Real.rpow_nonneg ht_pos.le _
      have h1 : 1 + ((t : ℝ) ^ (1 - β) - 1) / (1 - β) =
          ((t : ℝ) ^ (1 - β) - β) / (1 - β) := by
        field_simp [h1mb.ne']
        ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) h1mb.le
    exact hle.trans h_alg
  have hsub : {ω | 4 * (t : ℝ) ^ (1 - β) / (1 - β) < ((samplingSet t Z ω).card : ℝ)} ⊆
      {ω | (1 / 2) * μtot ≤ |(∑ j ∈ Finset.Icc 1 t, Z j ω) - μtot|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [card_samplingSet_eq_sum hZ_bern ω] at hω
    have hμ_nn : 0 ≤ μtot := (Real.rpow_nonneg ht_pos.le _).trans hμtot_ge
    have h4 : 2 * (2 * (t : ℝ) ^ (1 - β) / (1 - β)) = 4 * (t : ℝ) ^ (1 - β) / (1 - β) := by ring
    have hgt : (3 / 2) * μtot < ∑ j ∈ Finset.Icc 1 t, Z j ω := by linarith
    exact le_trans (by linarith) (le_abs_self _)
  have hexp : 2 * Real.exp (-((1 / 2 : ℝ) ^ 2 / 4) * μtot) ≤
      2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) := by
    have hrate : -((1 / 2 : ℝ) ^ 2 / 4) * μtot ≤ -(1 / 16) * (t : ℝ) ^ (1 - β) := by linarith
    gcongr
  exact (measureReal_mono hsub).trans (hchern.trans hexp)

end SampleCounts

section KnownEstimator

/-- Nice sampling predicate `E_nice` for the known-transition estimator (`\ref{f_nice_est}`). -/
def niceSamplingPred (t M : ℕ) (s : ℕ → ℕ) (β γ : ℝ) (S : Finset ℕ) : Prop :=
  (S.card : ℝ) ≤ 4 * (t : ℝ) ^ (1 - β) / (1 - β) ∧
    ∀ k ∈ Finset.Icc 1 (M - 1),
      (1 / 2) * (t : ℝ) ^ (γ - β) ≤
        ((S.filter (fun j ↦ s k ≤ j ∧ (j : ℝ) ≤ (s k : ℝ) + (t : ℝ) ^ γ)).card : ℝ)

/-- Bound on `ℙ(E_niceᶜ)` (`\ref{f_nice_est}`). -/
theorem prob_niceSamplingEvent_compl_le {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t M : ℕ} {s : ℕ → ℕ} {β γ γ₀ : ℝ}
    (ht : 1 ≤ t) (hβ0 : 0 < β) (hβ1 : β < 1) (hγγ₀ : γ ≤ γ₀)
    (hs_one : s 1 = 1) (hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1))
    (hs_top : s M = t) (hM : 1 ≤ M)
    (hs_gap : ∀ k ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ γ₀ ≤ ((s (k + 1) - s k : ℕ) : ℝ))
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hZ_indep : iIndepFun (fun j : Fin t ↦ Z (j.1 + 1)) ℙ)
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1)
    (hZ_prob : ∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β)) :
    (ℙ : Measure Ω).real {ω | ¬ niceSamplingPred t M s β γ (samplingSet t Z ω)} ≤
      2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
        2 * (t : ℝ) * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) := by
  let B0 : Set Ω := {ω | 4 * (t : ℝ) ^ (1 - β) / (1 - β) < ((samplingSet t Z ω).card : ℝ)}
  let Bk : ℕ → Set Ω := fun k ↦
    {ω | ((epochSamplingSet t (s k) γ Z ω).card : ℝ) < (1 / 2) * (t : ℝ) ^ (γ - β)}
  have hsub : {ω | ¬ niceSamplingPred t M s β γ (samplingSet t Z ω)} ⊆
      B0 ∪ ⋃ k ∈ Finset.Icc 1 (M - 1), Bk k := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, niceSamplingPred, not_and, not_forall, not_le] at hω
    by_cases hcard : 4 * (t : ℝ) ^ (1 - β) / (1 - β) < ((samplingSet t Z ω).card : ℝ)
    · exact Or.inl hcard
    · right
      obtain ⟨k, hk, hlt⟩ := hω (not_lt.mp hcard)
      exact Set.mem_biUnion hk hlt
  have hB0 : (ℙ : Measure Ω).real B0 ≤ 2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) :=
    prob_samplingSet_card_gt ht hβ0 hβ1 hZ_meas hZ_indep hZ_bern hZ_prob
  have hBk : ∀ k ∈ Finset.Icc 1 (M - 1),
      (ℙ : Measure Ω).real (Bk k) ≤ 2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) := by
    intro k hk
    have hk_mem := Finset.mem_Icc.mp hk
    have hsk : 1 ≤ s k := by
      rw [← hs_one]
      exact seq_mono_of_strictMono hs_mono le_rfl hk_mem.1 (by omega)
    have h_upper : (s k : ℝ) + (t : ℝ) ^ γ ≤ (t : ℝ) :=
      epoch_window_sub_t ht hγγ₀ hs_mono hs_top hs_gap hk
    exact prob_epochSamplingSet_card_lt ht hβ0 hsk h_upper hZ_meas hZ_indep hZ_bern hZ_prob
  have hunion : (ℙ : Measure Ω).real (⋃ k ∈ Finset.Icc 1 (M - 1), Bk k) ≤
      2 * (t : ℝ) * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) := by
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
      _ ≤ ∑ _k ∈ Finset.Icc 1 (M - 1), (2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β))) :=
          Finset.sum_le_sum hBk
      _ = ((Finset.Icc 1 (M - 1)).card : ℝ) *
            (2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (t : ℝ) * (2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β))) := by
          gcongr
      _ = 2 * (t : ℝ) * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) := by ring
  calc
    (ℙ : Measure Ω).real {ω | ¬ niceSamplingPred t M s β γ (samplingSet t Z ω)}
      ≤ (ℙ : Measure Ω).real (B0 ∪ ⋃ k ∈ Finset.Icc 1 (M - 1), Bk k) :=
        measureReal_mono hsub
    _ ≤ (ℙ : Measure Ω).real B0 +
          (ℙ : Measure Ω).real (⋃ k ∈ Finset.Icc 1 (M - 1), Bk k) :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
          2 * (t : ℝ) * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) :=
        add_le_add hB0 hunion

/-- Conditional deviation bound for `R_l` (`\ref{rl_est}`) given a nice sampling set `S`. -/
theorem cond_knownEpochAvg_dev_le {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t M : ℕ} {s : ℕ → ℕ} {m : ℕ → ℝ} {b β γ μ₀ : ℝ}
    (ht : 1 ≤ t) (hμ₀ : 0 < μ₀)
    (hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1))
    {X Z : ℕ → Ω → ℝ}
    (hX_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (X j))
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hXZ_indep : iIndepFun
      (Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))) ℙ)
    (hX_bounds : ∀ j ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ X j ω ∧ X j ω ≤ 1)
    (hpiece : ∀ k ∈ Finset.Icc 1 (M - 1), ∀ j, s k ≤ j → j < s (k + 1) →
      ∫ ω, X j ω ∂ℙ = m k)
    (hm_ge : ∀ k ∈ Finset.Icc 1 (M - 1), μ₀ ≤ m k)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Icc 1 t)
    (hS_nice : niceSamplingPred t M s β γ S)
    (hA_pos : (ℙ : Measure Ω) {ω | samplingSet t Z ω = S} ≠ 0)
    {k l : ℕ} (hk : k ∈ Finset.Icc 1 (M - 1)) (_hl : l ∈ Finset.Icc 1 S.card)
    (hge : (s k : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ))
    (hlt : nthElem S l < s (k + 1)) :
    ((ℙ : Measure Ω)[|{ω | samplingSet t Z ω = S}]).real
        {ω | m k / (t : ℝ) ^ b < |knownEpochAvg t M s γ Z X l ω - m k|} ≤
      2 * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) := by
  let A : Set Ω := {ω | samplingSet t Z ω = S}
  let μS : Measure Ω := (ℙ : Measure Ω)[|A]
  obtain ⟨hprob, hX_indep_S, hX_int_S, hS_ae⟩ :=
    cond_samplingSet_spec t hX_meas hZ_meas hXZ_indep S hA_pos
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hγ_nn : 0 ≤ (t : ℝ) ^ γ := Real.rpow_nonneg ht_pos.le γ
  let Ek : Finset ℕ := S.filter (fun j ↦ s k ≤ j ∧ (j : ℝ) ≤ (s k : ℝ) + (t : ℝ) ^ γ)
  have hEk_ge : (1 / 2) * (t : ℝ) ^ (γ - β) ≤ (Ek.card : ℝ) := hS_nice.2 k hk
  have hEk_pos_real : (0 : ℝ) < (Ek.card : ℝ) := by
    have h1 : (0 : ℝ) < (1 / 2) * (t : ℝ) ^ (γ - β) := by positivity
    linarith
  have hEk_pos : 0 < Ek.card := Nat.cast_pos.mp hEk_pos_real
  have hEk_sub_S : Ek ⊆ S := Finset.filter_subset _ _
  have hEk_sub_t : Ek ⊆ Finset.Icc 1 t := hEk_sub_S.trans hS_sub
  let f : Ek → Fin t := fun j ↦ ⟨j.1 - 1, by have hj := Finset.mem_Icc.mp (hEk_sub_t j.2); omega⟩
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    have h1 := Finset.mem_Icc.mp (hEk_sub_t j₁.2)
    have h2 := Finset.mem_Icc.mp (hEk_sub_t j₂.2)
    have hval : j₁.1 - 1 = j₂.1 - 1 := Fin.mk.inj_iff.mp heq
    exact Subtype.ext (by omega)
  have hcomp : (fun j : Fin t ↦ X (j.1 + 1)) ∘ f = fun j : Ek ↦ X j.1 := by
    ext j
    have hj := Finset.mem_Icc.mp (hEk_sub_t j.2)
    simp only [Function.comp_apply, f]
    congr 1
    omega
  have hindep_Ek : iIndepFun (fun j : Ek ↦ X j.1) μS := by
    rw [← hcomp]
    exact iIndepFun.precomp (g := f) hf_inj hX_indep_S
  let lam : ℕ → ℝ := fun _ ↦ 1 / (Ek.card : ℝ)
  have hlam : ∀ j ∈ Ek, 0 < lam j := fun _ _ ↦ one_div_pos.mpr hEk_pos_real
  have hε_pos : 0 < (t : ℝ) ^ (-b) := Real.rpow_pos_of_pos ht_pos _
  have hhoeff := @lemma1b_finset Ω ⟨μS⟩ hprob Ek X lam
    (fun j hj ↦ hX_meas j (hEk_sub_t hj)) hindep_Ek
    (fun j hj ↦ hX_bounds j (hEk_sub_t hj)) hlam ((t : ℝ) ^ (-b)) hε_pos
  dsimp only at hhoeff
  have h_mean_eq : (∫ ω', ∑ j ∈ Ek, lam j * X j ω' ∂μS) = m k := by
    have hint : ∀ j ∈ Ek, Integrable (fun ω' ↦ lam j * X j ω') μS := by
      intro j hj
      refine Integrable.of_mem_Icc 0 (lam j)
        ((hX_meas j (hEk_sub_t hj)).const_mul (lam j)).aemeasurable
        (ae_of_all _ fun ω ↦ ?_)
      obtain ⟨h0, h1⟩ := hX_bounds j (hEk_sub_t hj) ω
      exact ⟨mul_nonneg (hlam j hj).le h0, mul_le_of_le_one_right (hlam j hj).le h1⟩
    rw [integral_finsetSum Ek hint]
    have hterm_eq : ∀ j ∈ Ek, (∫ ω', lam j * X j ω' ∂μS) = (1 / (Ek.card : ℝ)) * m k := by
      intro j hj
      rw [integral_const_mul, hX_int_S j (hEk_sub_t hj)]
      have hj_mem := Finset.mem_filter.mp hj
      have hj_lt : j < s (k + 1) := by
        have : (j : ℝ) < (s (k + 1) : ℝ) := by
          have hlt_real : (nthElem S l : ℝ) < (s (k + 1) : ℝ) := Nat.cast_lt.mpr hlt
          linarith [hj_mem.2.2]
        exact Nat.cast_lt.mp this
      rw [hpiece k hk j hj_mem.2.1 hj_lt]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    field_simp [hEk_pos_real.ne']
  have h_lam_sq : ∑ j ∈ Ek, lam j ^ 2 = 1 / (Ek.card : ℝ) := by
    simp only [lam, Finset.sum_const, nsmul_eq_mul]
    field_simp [hEk_pos_real.ne']
  rw [h_mean_eq, h_lam_sq] at hhoeff
  have hsub : {ω | m k / (t : ℝ) ^ b < |knownEpochAvg t M s γ Z X l ω - m k|} ⊆
      {ω | ¬ samplingSet t Z ω = S} ∪
        {ω | (t : ℝ) ^ (-b) * m k ≤ |(∑ j ∈ Ek, lam j * X j ω) - m k|} := by
    intro ω hω
    by_cases hSω : samplingSet t Z ω = S
    · right
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h_avg : knownEpochAvg t M s γ Z X l ω = ∑ j ∈ Ek, lam j * X j ω := by
        have hT : samplingTime t Z l ω = nthElem S l := by simp [samplingTime_def, hSω]
        have hE : epochSamplingSet t (s k) γ Z ω = Ek := by simp [epochSamplingSet_def, Ek, hSω]
        rw [knownEpochAvg_eq_of_mem hs_mono hk (hT ▸ hge) hγ_nn (hT ▸ hlt), hE]
        simp only [lam, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [h_avg] at hω
      have hdiv : m k / (t : ℝ) ^ b = (t : ℝ) ^ (-b) * m k := by
        rw [div_eq_mul_inv, Real.rpow_neg ht_pos.le]
        ring
      linarith
    · exact Or.inl hSω
  have hnull : μS.real {ω | ¬ samplingSet t Z ω = S} = 0 := by
    have h0 : μS {ω | ¬ samplingSet t Z ω = S} = 0 := ae_iff.mp hS_ae
    simp [Measure.real, h0]
  have hrate : -(((t : ℝ) ^ (-b)) ^ 2 * m k ^ 2) / (1 / (Ek.card : ℝ)) ≤
      -(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b) := by
    have hm_pos : 0 < m k := hμ₀.trans_le (hm_ge k hk)
    have hmk_sq : μ₀ ^ 2 ≤ m k ^ 2 := sq_le_sq' (by linarith) (hm_ge k hk)
    have hrpow_eq : ((t : ℝ) ^ (-b)) ^ 2 * (t : ℝ) ^ (γ - β) = (t : ℝ) ^ (γ - β - 2 * b) := by
      have hsq : ((t : ℝ) ^ (-b)) ^ 2 = ((t : ℝ) ^ (-b)) ^ ((2 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ 2).symm
      rw [hsq, ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos]
      ring_nf
    calc
      -(((t : ℝ) ^ (-b)) ^ 2 * m k ^ 2) / (1 / (Ek.card : ℝ))
        = -(((t : ℝ) ^ (-b)) ^ 2 * m k ^ 2 * (Ek.card : ℝ)) := by
          field_simp [hEk_pos_real.ne']
      _ ≤ -(((t : ℝ) ^ (-b)) ^ 2 * μ₀ ^ 2 * ((1 / 2) * (t : ℝ) ^ (γ - β))) := by
          have hmul : ((t : ℝ) ^ (-b)) ^ 2 * μ₀ ^ 2 * ((1 / 2) * (t : ℝ) ^ (γ - β)) ≤
              ((t : ℝ) ^ (-b)) ^ 2 * m k ^ 2 * (Ek.card : ℝ) := by
            have h1 : 0 ≤ ((t : ℝ) ^ (-b)) ^ 2 := sq_nonneg _
            have h2 : 0 ≤ μ₀ ^ 2 := sq_nonneg _
            gcongr
          linarith
      _ = -(μ₀ ^ 2 / 2) * (((t : ℝ) ^ (-b)) ^ 2 * (t : ℝ) ^ (γ - β)) := by ring
      _ = -(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b) := by rw [hrpow_eq]
  have hexp : 2 * Real.exp (-(((t : ℝ) ^ (-b)) ^ 2 * m k ^ 2) / (1 / (Ek.card : ℝ))) ≤
      2 * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) := by
    gcongr
  calc
    μS.real {ω | m k / (t : ℝ) ^ b < |knownEpochAvg t M s γ Z X l ω - m k|}
      ≤ μS.real ({ω | ¬ samplingSet t Z ω = S} ∪
          {ω | (t : ℝ) ^ (-b) * m k ≤ |(∑ j ∈ Ek, lam j * X j ω) - m k|}) :=
        measureReal_mono hsub
    _ ≤ μS.real {ω | ¬ samplingSet t Z ω = S} +
          μS.real {ω | (t : ℝ) ^ (-b) * m k ≤ |(∑ j ∈ Ek, lam j * X j ω) - m k|} :=
        measureReal_union_le _ _
    _ ≤ 0 + 2 * Real.exp (-(((t : ℝ) ^ (-b)) ^ 2 * m k ^ 2) / (1 / (Ek.card : ℝ))) := by
        rw [hnull]
        exact add_le_add le_rfl hhoeff
    _ ≤ 2 * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) := by
        rw [zero_add]
        exact hexp

/-- Measurability of `trackingGoodEvent` instantiated with `knownEpochAvg`. -/
lemma measurableSet_trackingGoodEvent_knownEpochAvg {Ω : Type*} [MeasurableSpace Ω]
    {t M : ℕ} {s : ℕ → ℕ} {m : ℕ → ℝ} {b β γ : ℝ} {X Z : ℕ → Ω → ℝ}
    (hX_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (X j))
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1) :
    MeasurableSet
      (trackingGoodEvent t M s m b β γ Z (knownEpochAvg t M s γ Z X)) := by
  rw [trackingGoodEvent_def, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · have hcard_meas : Measurable (fun ω ↦ ((samplingSet t Z ω).card : ℝ)) := by
      simp_rw [card_samplingSet_eq_sum hZ_bern]
      exact Finset.measurable_sum _ fun j hj ↦ hZ_meas j hj
    exact hcard_meas measurableSet_Iic
  · simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun l ↦ ?_
    have h1 : MeasurableSet {ω | l ∈ Finset.Icc 1 (samplingSet t Z ω).card} := by
      have heq : {ω | l ∈ Finset.Icc 1 (samplingSet t Z ω).card} =
          ⋃ S ∈ (Finset.Icc 1 t).powerset.filter (fun S ↦ l ∈ Finset.Icc 1 S.card),
            {ω | samplingSet t Z ω = S} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro hl
          exact ⟨samplingSet t Z ω, ⟨samplingSet_subset, hl⟩, rfl⟩
        · rintro ⟨S, ⟨_, hl⟩, rfl⟩
          exact hl
      rw [heq]
      exact MeasurableSet.biUnion
        ((Finset.Icc 1 t).powerset.filter (fun S ↦ l ∈ Finset.Icc 1 S.card)).countable_toSet
        fun S _ ↦ measurableSet_samplingSet_eq t hZ_meas S
    have h2 : MeasurableSet {ω | (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ)} := by
      have heq : {ω | (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ)} =
          ⋃ S ∈ (Finset.Icc 1 t).powerset.filter
              (fun S ↦ (s k : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ)),
            {ω | samplingSet t Z ω = S} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
          samplingTime_def]
        constructor
        · intro hge
          exact ⟨samplingSet t Z ω, ⟨samplingSet_subset, hge⟩, rfl⟩
        · rintro ⟨S, ⟨_, hge⟩, rfl⟩
          exact hge
      rw [heq]
      exact MeasurableSet.biUnion
        ((Finset.Icc 1 t).powerset.filter
          (fun S ↦ (s k : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ))).countable_toSet
        fun S _ ↦ measurableSet_samplingSet_eq t hZ_meas S
    have h3 : MeasurableSet {ω | samplingTime t Z l ω < s (k + 1)} := by
      have heq : {ω | samplingTime t Z l ω < s (k + 1)} =
          ⋃ S ∈ (Finset.Icc 1 t).powerset.filter (fun S ↦ nthElem S l < s (k + 1)),
            {ω | samplingSet t Z ω = S} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
          samplingTime_def]
        constructor
        · intro hlt
          exact ⟨samplingSet t Z ω, ⟨samplingSet_subset, hlt⟩, rfl⟩
        · rintro ⟨S, ⟨_, hlt⟩, rfl⟩
          exact hlt
      rw [heq]
      exact MeasurableSet.biUnion
        ((Finset.Icc 1 t).powerset.filter (fun S ↦ nthElem S l < s (k + 1))).countable_toSet
        fun S _ ↦ measurableSet_samplingSet_eq t hZ_meas S
    have h4 : MeasurableSet {ω | |knownEpochAvg t M s γ Z X l ω - m k| ≤ m k / (t : ℝ) ^ b} := by
      let fS : Finset ℕ → Ω → ℝ := fun S ω ↦
        ∑ k' ∈ Finset.Icc 1 (M - 1),
          if s k' ≤ nthElem S l ∧ nthElem S l < s (k' + 1) ∧
              (s k' : ℝ) + (t : ℝ) ^ γ ≤ (nthElem S l : ℝ) then
            (∑ j ∈ S.filter (fun j ↦ s k' ≤ j ∧
                (j : ℝ) ≤ (s k' : ℝ) + (t : ℝ) ^ γ), X j ω) /
              ((S.filter (fun j ↦ s k' ≤ j ∧
                (j : ℝ) ≤ (s k' : ℝ) + (t : ℝ) ^ γ)).card : ℝ)
          else 0
      have heq : {ω | |knownEpochAvg t M s γ Z X l ω - m k| ≤ m k / (t : ℝ) ^ b} =
          ⋃ S ∈ (Finset.Icc 1 t).powerset,
            ({ω | samplingSet t Z ω = S} ∩ {ω | |fS S ω - m k| ≤ m k / (t : ℝ) ^ b}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_powerset]
        constructor
        · intro herr
          exact ⟨samplingSet t Z ω, samplingSet_subset, rfl, herr⟩
        · rintro ⟨S, _, hSω, herr⟩
          change |fS (samplingSet t Z ω) ω - m k| ≤ m k / (t : ℝ) ^ b
          rwa [hSω]
      rw [heq]
      refine MeasurableSet.biUnion (Finset.Icc 1 t).powerset.countable_toSet fun S hS ↦ ?_
      rw [Finset.mem_powerset] at hS
      refine MeasurableSet.inter (measurableSet_samplingSet_eq t hZ_meas S) ?_
      have hsum_meas : Measurable (fS S) := by
        refine Finset.measurable_sum _ fun k' _ ↦ ?_
        split_ifs
        · refine (Finset.measurable_sum _ fun j hj ↦ ?_).div_const _
          exact hX_meas j (hS (Finset.mem_filter.mp hj).1)
        · exact measurable_const
      exact (hsum_meas.sub_const _).norm measurableSet_Iic
    have himp_eq :
        {ω | l ∈ Finset.Icc 1 (samplingSet t Z ω).card →
          (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ) →
          samplingTime t Z l ω < s (k + 1) →
          |knownEpochAvg t M s γ Z X l ω - m k| ≤ m k / (t : ℝ) ^ b} =
        {ω | l ∈ Finset.Icc 1 (samplingSet t Z ω).card}ᶜ ∪
          ({ω | (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ)}ᶜ ∪
            ({ω | samplingTime t Z l ω < s (k + 1)}ᶜ ∪
              {ω | |knownEpochAvg t M s γ Z X l ω - m k| ≤ m k / (t : ℝ) ^ b})) := by
      ext ω
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
      tauto
    rw [himp_eq]
    exact h1.compl.union (h2.compl.union (h3.compl.union h4))

/-- Explicit finite-`t` tracking probability bound for the known-transition-time estimator `R_l`
(`knownEpochAvg`), repairing the exponent `\gamma(1-\beta) - 2b` in `(\ref{f_good_est})` to
`\gamma - \beta - 2b`. -/
theorem known_transitions_tracking_bound {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    {t M : ℕ} {s : ℕ → ℕ} {m : ℕ → ℝ} {b β γ γ₀ μ₀ : ℝ}
    (ht : 1 ≤ t) (hβ0 : 0 < β) (hβ1 : β < 1) (hγγ₀ : γ ≤ γ₀) (hμ₀ : 0 < μ₀)
    (hs_one : s 1 = 1) (hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1))
    (hs_top : s M = t) (hM : 1 ≤ M)
    {X Z : ℕ → Ω → ℝ}
    (hX_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (X j))
    (hZ_meas : ∀ j ∈ Finset.Icc 1 t, Measurable (Z j))
    (hXZ_indep : iIndepFun
      (Sum.elim (fun j : Fin t ↦ X (j.1 + 1)) (fun j : Fin t ↦ Z (j.1 + 1))) ℙ)
    (hX_bounds : ∀ j ∈ Finset.Icc 1 t, ∀ ω, 0 ≤ X j ω ∧ X j ω ≤ 1)
    (hpiece : ∀ k ∈ Finset.Icc 1 (M - 1), ∀ j, s k ≤ j → j < s (k + 1) →
      ∫ ω, X j ω ∂ℙ = m k)
    (hZ_bern : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1)
    (hZ_prob : ∀ j ∈ Finset.Icc 1 t, (ℙ : Measure Ω).real {ω | Z j ω = 1} = (j : ℝ) ^ (-β))
    (hs_gap : ∀ k ∈ Finset.Icc 1 (M - 1), (t : ℝ) ^ γ₀ ≤ ((s (k + 1) - s k : ℕ) : ℝ))
    (hm_ge : ∀ k ∈ Finset.Icc 1 (M - 1), μ₀ ≤ m k) :
    1 - 2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) -
        2 * (t : ℝ) * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) -
        2 * (t : ℝ) * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) ≤
      (ℙ : Measure Ω).real
        (trackingGoodEvent t M s m b β γ Z (knownEpochAvg t M s γ Z X)) := by
  let G := trackingGoodEvent t M s m b β γ Z (knownEpochAvg t M s γ Z X)
  have hZ_indep' : iIndepFun (fun j : Fin t ↦ Z (j.1 + 1)) ℙ :=
    iIndepFun.precomp (g := Sum.inr) Sum.inr_injective hXZ_indep
  have h_samp := prob_niceSamplingEvent_compl_le ht hβ0 hβ1 hγγ₀ hs_one hs_mono hs_top hM hs_gap
    hZ_meas hZ_indep' hZ_bern hZ_prob
  have h_cond : ∀ S ∈ (Finset.Icc 1 t).powerset, niceSamplingPred t M s β γ S →
      (ℙ : Measure Ω) {ω | samplingSet t Z ω = S} ≠ 0 →
      ((ℙ : Measure Ω)[|{ω | samplingSet t Z ω = S}]).real Gᶜ ≤
        2 * (t : ℝ) * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) := by
    intro S hS_pow hS_nice hA_pos
    rw [Finset.mem_powerset] at hS_pow
    let A : Set Ω := {ω | samplingSet t Z ω = S}
    let μS : Measure Ω := (ℙ : Measure Ω)[|A]
    obtain ⟨hprob, _, _, hS_ae⟩ := cond_samplingSet_spec t hX_meas hZ_meas hXZ_indep S hA_pos
    let Bad : ℕ → ℕ → Set Ω := fun k l ↦
      {ω | m k / (t : ℝ) ^ b < |knownEpochAvg t M s γ Z X l ω - m k|}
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
            S.card ≤ (Finset.Icc 1 t).card := Finset.card_le_card hS_pow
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
        μS.real (Bad kl.1 kl.2) ≤ 2 * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) := by
      rintro ⟨k, l⟩ hkl
      rw [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hkl
      dsimp only at hkl
      exact cond_knownEpochAvg_dev_le ht hμ₀ hs_mono hX_meas hZ_meas hXZ_indep hX_bounds
        hpiece hm_ge S hS_pow hS_nice hA_pos hkl.1.1 hkl.1.2 hkl.2.1 hkl.2.2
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
      _ ≤ ∑ _kl ∈ GoodPairs, 2 * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) := by
          rw [zero_add]
          exact Finset.sum_le_sum hpair
      _ = (GoodPairs.card : ℝ) *
            (2 * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (t : ℝ) * (2 * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b))) := by
          gcongr
      _ = 2 * (t : ℝ) * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) := by ring
  have hpart := measureReal_compl_le_of_partition t Z hZ_meas G (niceSamplingPred t M s β γ)
    (by positivity) h_samp h_cond
  have hG_meas : MeasurableSet G :=
    measurableSet_trackingGoodEvent_knownEpochAvg hX_meas hZ_meas hZ_bern
  rw [measureReal_compl hG_meas, measureReal_def, measure_univ, ENNReal.toReal_one] at hpart
  linarith

/-- Asymptotic tracking guarantee (`1 - \exp(-t^\theta)`) for the known-transition-time
estimator `R_l` (`knownEpochAvg`) for sufficiently large `t`. -/
theorem known_transitions_tracking {γ₀ μ₀ β γ : ℝ}
    (_hγ₀_le : γ₀ ≤ 1) (hμ₀ : 0 < μ₀)
    (hβ_pos : 0 < β) (hβγ : β < γ) (hγγ₀ : γ < γ₀) :
    ∃ b : ℝ, 0 < b ∧ ∃ θ : ℝ, 0 < θ ∧ ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      ∀ {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]
        {M : ℕ} {s : ℕ → ℕ} {m : ℕ → ℝ} {X Z : ℕ → Ω → ℝ},
        (hs_one : s 1 = 1) →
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
            (trackingGoodEvent t M s m b β γ Z (knownEpochAvg t M s γ Z X)) := by
  have hβ1 : β < 1 := by linarith
  set b : ℝ := (γ - β) / 4
  have hb : 0 < b := by dsimp [b]; linarith
  set c_min : ℝ := min (1 / 16) (μ₀ ^ 2 / 2)
  have hc_min : 0 < c_min := lt_min (by norm_num) (by positivity)
  set p_min : ℝ := min (1 - β) ((γ - β) / 2)
  have hp_min : 0 < p_min := lt_min (by linarith) (by linarith)
  obtain ⟨t₁, ht₁, hdom₁⟩ := four_mul_nat_mul_exp_neg_rpow_le hc_min hp_min
  obtain ⟨t₂, ht₂, hdom₂⟩ :=
    four_mul_nat_mul_exp_neg_rpow_le (by norm_num : (0 : ℝ) < 1) (show 0 < p_min / 2 by positivity)
  refine ⟨b, hb, (p_min / 2) / 2, by positivity, max t₁ t₂, le_trans ht₁ (le_max_left _ _),
    fun t ht Ω _ _ M s m X Z hs_one hs_mono hs_top hM hX_meas hZ_meas hXZ_indep
      hX_bounds hpiece hZ_bern hZ_prob hs_gap hm_ge ↦ ?_⟩
  have htt₁ : t₁ ≤ t := (le_max_left _ _).trans ht
  have htt₂ : t₂ ≤ t := (le_max_right _ _).trans ht
  have ht_ge1 : 1 ≤ t := ht₁.trans htt₁
  have hbound := known_transitions_tracking_bound (b := b) ht_ge1 hβ_pos hβ1 hγγ₀.le hμ₀
    hs_one hs_mono hs_top hM hX_meas hZ_meas hXZ_indep hX_bounds hpiece hZ_bern hZ_prob
    hs_gap hm_ge
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht_ge1
  have hp1 : p_min ≤ 1 - β := min_le_left _ _
  have hp2 : p_min ≤ γ - β := (min_le_right _ _).trans (by linarith)
  have hp3 : p_min ≤ γ - β - 2 * b := by
    have : γ - β - 2 * b = (γ - β) / 2 := by dsimp [b]; ring
    rw [this]
    exact min_le_right _ _
  have hpow1 : (t : ℝ) ^ p_min ≤ (t : ℝ) ^ (1 - β) := Real.rpow_le_rpow_of_exponent_le ht1 hp1
  have hpow2 : (t : ℝ) ^ p_min ≤ (t : ℝ) ^ (γ - β) := Real.rpow_le_rpow_of_exponent_le ht1 hp2
  have hpow3 : (t : ℝ) ^ p_min ≤ (t : ℝ) ^ (γ - β - 2 * b) :=
    Real.rpow_le_rpow_of_exponent_le ht1 hp3
  have hc1 : c_min ≤ 1 / 16 := min_le_left _ _
  have hc2 : c_min ≤ μ₀ ^ 2 / 2 := min_le_right _ _
  have hpow_nn : 0 ≤ (t : ℝ) ^ p_min := Real.rpow_nonneg (Nat.cast_nonneg t) _
  have hexp1 : Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) ≤
      Real.exp (-c_min * (t : ℝ) ^ p_min) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hexp2 : Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) ≤
      Real.exp (-c_min * (t : ℝ) ^ p_min) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hexp3 : Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) ≤
      Real.exp (-c_min * (t : ℝ) ^ p_min) := by
    rw [Real.exp_le_exp]
    nlinarith
  have herr_le : 2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
      2 * (t : ℝ) * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) +
      2 * (t : ℝ) * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) ≤
      Real.exp (-(t : ℝ) ^ ((p_min / 2) / 2)) := by
    have hexp_nn : 0 ≤ Real.exp (-c_min * (t : ℝ) ^ p_min) := (Real.exp_pos _).le
    have h12 : 2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
        2 * (t : ℝ) * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β)) ≤
        Real.exp (-(t : ℝ) ^ (p_min / 2)) := by
      calc
        2 * Real.exp (-(1 / 16) * (t : ℝ) ^ (1 - β)) +
            2 * (t : ℝ) * Real.exp (-(1 / 16) * (t : ℝ) ^ (γ - β))
          ≤ 2 * Real.exp (-c_min * (t : ℝ) ^ p_min) +
              2 * (t : ℝ) * Real.exp (-c_min * (t : ℝ) ^ p_min) := by gcongr
        _ = (2 + 2 * (t : ℝ)) * Real.exp (-c_min * (t : ℝ) ^ p_min) := by ring
        _ ≤ (4 * (t : ℝ)) * Real.exp (-c_min * (t : ℝ) ^ p_min) := by
            have : 2 + 2 * (t : ℝ) ≤ 4 * (t : ℝ) := by linarith
            gcongr
        _ ≤ Real.exp (-(t : ℝ) ^ (p_min / 2)) := hdom₁ t htt₁
    have h3 : 2 * (t : ℝ) * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b)) ≤
        Real.exp (-(t : ℝ) ^ (p_min / 2)) := by
      calc
        2 * (t : ℝ) * Real.exp (-(μ₀ ^ 2 / 2) * (t : ℝ) ^ (γ - β - 2 * b))
          ≤ 2 * (t : ℝ) * Real.exp (-c_min * (t : ℝ) ^ p_min) := by gcongr
        _ ≤ 4 * (t : ℝ) * Real.exp (-c_min * (t : ℝ) ^ p_min) := by
            have : 2 * (t : ℝ) ≤ 4 * (t : ℝ) := by linarith
            gcongr
        _ ≤ Real.exp (-(t : ℝ) ^ (p_min / 2)) := hdom₁ t htt₁
    have h2exp : 2 * Real.exp (-(t : ℝ) ^ (p_min / 2)) ≤
        Real.exp (-(t : ℝ) ^ ((p_min / 2) / 2)) := by
      calc
        2 * Real.exp (-(t : ℝ) ^ (p_min / 2))
          ≤ 4 * (t : ℝ) * Real.exp (-1 * (t : ℝ) ^ (p_min / 2)) := by
            rw [neg_one_mul]
            have h24 : (2 : ℝ) ≤ 4 * (t : ℝ) := by linarith
            exact mul_le_mul_of_nonneg_right h24 (Real.exp_pos _).le
        _ ≤ Real.exp (-(t : ℝ) ^ ((p_min / 2) / 2)) := hdom₂ t htt₂
    linarith
  linarith

end KnownEstimator

end Papers.arxiv_2404_02266

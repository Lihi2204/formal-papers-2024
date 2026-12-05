module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad El-Taha, "On BASTA for
   Discrete-Time Queues", arXiv:2410.05032v1, https://arxiv.org/abs/2410.05032v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2410_05032.Defs

/-!
# Discrete-Time Covariance Formula and ASTA Characterization

Formalization of the discrete-time sample-path covariance identity (`Y = λ X` composition)
and necessary and sufficient conditions for Arrivals See Time Averages (`ASTA`) in
discrete-time queueing systems observed at potential arrival epochs.

## Main declarations

- `Papers.«arxiv-2410.05032».tendsto_arrTimeHits_div`: discrete-time `Y = λ X` sample-path
  limit `(1 / τ) ∑_{k=1}^{A(τ^A)} 1{Z(τ^A_k -) ∈ B} → λ * π^A(B)`.
- `Papers.«arxiv-2410.05032».thm_cov_identity`: Theorem 3.1 (`thm:cov`), establishing
  `λ(B) * π^{PA}(B) = λ * π^A(B)` whenever the relevant sample-path limits exist.
- `Papers.«arxiv-2410.05032».thm_cov_exists_arrDist_iff_exists_preArrDist`: bidirectional
  existence equivalence between `π^A(B)` and `π^{PA}(B)` when `λ > 0` and `λ(B) > 0`.
- `Papers.«arxiv-2410.05032».cor_astadisc_iff`: Corollary 3.2 (`cor:astadisc`), proving
  `π^A(B) = π^{PA}(B) ↔ λ(B) = λ` for `0 < λ(B)` and `0 < π^{PA}(B)`.
- `Papers.«arxiv-2410.05032».cor_astadisc_tfae`: equivalence of state-independence of `λ(B)`,
  `λ(B) = λ` for all `B`, and coincidence of the distributions `π^A` and `π^{PA}`.

## Source correspondence

- `main.tex` (`arXiv:2410.05032`), Section 3.1,
  Theorem 3.1 (`thm:cov`, equations `eq:cov`, `eq:1`, `eq:2`) and Corollary 3.2 (`cor:astadisc`,
  equation `eq:asta`).
-/

public section

namespace Papers.arxiv_2410_05032

open Filter Finset Topology

section Covariance

variable {S : Type*} (tr : QueueTrace S) (B : Set S)

/-- Discrete-time sample-path `Y = λ X` relation (`eq:1`): if `A(τ^A) / τ → λ`,
`(1 / n) ∑_{k=1}^n 1{Z(τ^A_k -) ∈ B} → π^A(B)`, and `A(τ^A) → ∞`, then
`(1 / τ) ∑_{k=1}^{A(τ^A)} 1{Z(τ^A_k -) ∈ B} → λ * π^A(B)`. -/
theorem tendsto_arrTimeHits_div {lam pArr : ℝ}
    (hlam : HasArrivalRate tr lam) (hpArr : HasArrDist tr B pArr)
    (hunb : Tendsto tr.arrCount atTop atTop) :
    Tendsto (fun τ : ℕ ↦ arrTimeHits tr B τ / (τ : ℝ)) atTop (𝓝 (lam * pArr)) := by
  have hcomp : Tendsto (fun τ : ℕ ↦ arrEventHits tr B (tr.arrCount τ) / (tr.arrCount τ : ℝ))
      atTop (𝓝 pArr) :=
    (hasArrDist_iff.mp hpArr).comp hunb
  have hmul : Tendsto
      (fun τ : ℕ ↦ ((tr.arrCount τ : ℝ) / (τ : ℝ)) *
        (arrEventHits tr B (tr.arrCount τ) / (tr.arrCount τ : ℝ)))
      atTop (𝓝 (lam * pArr)) :=
    (hasArrivalRate_iff.mp hlam).mul hcomp
  refine Tendsto.congr' ?_ hmul
  have hev_cnt : ∀ᶠ τ : ℕ in atTop, 1 ≤ tr.arrCount τ :=
    (tendsto_atTop.mp hunb) 1
  filter_upwards [hev_cnt] with τ hcnt
  have hne : (tr.arrCount τ : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hcnt))
  rw [arrTimeHits_apply]
  field_simp [hne]

/-- Specialization of `tendsto_arrTimeHits_div` when `0 < lam` (which automatically forces
`A(τ^A) → ∞`). -/
theorem tendsto_arrTimeHits_div_of_pos {lam pArr : ℝ}
    (hlam : HasArrivalRate tr lam) (hlam_pos : 0 < lam) (hpArr : HasArrDist tr B pArr) :
    Tendsto (fun τ : ℕ ↦ arrTimeHits tr B τ / (τ : ℝ)) atTop (𝓝 (lam * pArr)) :=
  tendsto_arrTimeHits_div tr B hlam hpArr (hlam.tendsto_arrCount_atTop hlam_pos)

/-- Decomposition via state-`B` arrival frequency (`eq:2`): if `λ(B)` and `π^{PA}(B)` exist and
`∑_{u=1}^τ 1{Z(u^A -) ∈ B} > 0` eventually, then
`(1 / τ) ∑_{k=1}^{A(τ^A)} 1{Z(τ^A_k -) ∈ B} → λ(B) * π^{PA}(B)`. -/
theorem tendsto_arrTimeHits_div_of_stateRate {lamB pPreArr : ℝ}
    (hlamB : HasStateArrivalRate tr B lamB) (hpPre : HasPreArrDist tr B pPreArr)
    (hpos_ev : ∀ᶠ τ : ℕ in atTop, 0 < preArrTimeCount tr B τ) :
    Tendsto (fun τ : ℕ ↦ arrTimeHits tr B τ / (τ : ℝ)) atTop (𝓝 (lamB * pPreArr)) := by
  have hmul : Tendsto
      (fun τ : ℕ ↦ (arrTimeHits tr B τ / preArrTimeCount tr B τ) *
        (preArrTimeCount tr B τ / (τ : ℝ)))
      atTop (𝓝 (lamB * pPreArr)) :=
    (hasStateArrivalRate_iff.mp hlamB).mul (hasPreArrDist_iff.mp hpPre)
  refine Tendsto.congr' ?_ hmul
  filter_upwards [hpos_ev] with τ hpos
  have hne : preArrTimeCount tr B τ ≠ 0 := ne_of_gt hpos
  field_simp [hne]

/-- **Theorem 3.1 (`thm:cov`, equation `eq:cov`)**: Discrete-time sample-path covariance
identity. For any discrete-time queueing trace and any state set `B`, whenever the arrival
rate `λ`, state-`B` arrival rate `λ(B)`, pre-arrival frequency `π^A(B)`, and potential-arrival
frequency `π^{PA}(B)` exist (with `A(τ^A) → ∞` and `∑_{u=1}^τ 1{Z(u^A -) ∈ B} > 0`
eventually),
`λ(B) * π^{PA}(B) = λ * π^A(B)`. -/
theorem thm_cov_identity {lam lamB pArr pPreArr : ℝ}
    (hlam : HasArrivalRate tr lam)
    (hlamB : HasStateArrivalRate tr B lamB)
    (hpArr : HasArrDist tr B pArr)
    (hpPre : HasPreArrDist tr B pPreArr)
    (hunb : Tendsto tr.arrCount atTop atTop)
    (hpos_ev : ∀ᶠ τ : ℕ in atTop, 0 < preArrTimeCount tr B τ) :
    lamB * pPreArr = lam * pArr := by
  have h1 := tendsto_arrTimeHits_div_of_stateRate tr B hlamB hpPre hpos_ev
  have h2 := tendsto_arrTimeHits_div tr B hlam hpArr hunb
  exact tendsto_nhds_unique h1 h2

/-- Existence transfer in Theorem 3.1 (`thm:cov`): if `λ > 0`, `λ(B) > 0`, and `π^A(B)` exists
(with `∑_{u=1}^τ 1{Z(u^A -) ∈ B} > 0` eventually), then `π^{PA}(B)` exists and equals
`(λ * π^A(B)) / λ(B)`. -/
theorem thm_cov_preArrDist_of_arrDist {lam lamB pArr : ℝ}
    (hlam : HasArrivalRate tr lam) (hlam_pos : 0 < lam)
    (hlamB : HasStateArrivalRate tr B lamB) (hlamB_pos : 0 < lamB)
    (hpArr : HasArrDist tr B pArr)
    (hpos_ev : ∀ᶠ τ : ℕ in atTop, 0 < preArrTimeCount tr B τ) :
    HasPreArrDist tr B ((lam * pArr) / lamB) := by
  rw [hasPreArrDist_iff]
  have hlamB_t := hasStateArrivalRate_iff.mp hlamB
  have hnum : Tendsto (fun τ : ℕ ↦ arrTimeHits tr B τ / (τ : ℝ)) atTop (𝓝 (lam * pArr)) :=
    tendsto_arrTimeHits_div_of_pos tr B hlam hlam_pos hpArr
  have hdiv : Tendsto
      (fun τ : ℕ ↦ (arrTimeHits tr B τ / (τ : ℝ)) /
        (arrTimeHits tr B τ / preArrTimeCount tr B τ))
      atTop (𝓝 ((lam * pArr) / lamB)) :=
    hnum.div hlamB_t (ne_of_gt hlamB_pos)
  refine Tendsto.congr' ?_ hdiv
  have hev_lamB : ∀ᶠ τ : ℕ in atTop, 0 < arrTimeHits tr B τ / preArrTimeCount tr B τ :=
    (tendsto_order.mp hlamB_t).1 0 hlamB_pos
  filter_upwards [hpos_ev, hev_lamB, eventually_gt_atTop 0] with τ hpre_pos hratio_pos hτ0
  have hpre_ne : preArrTimeCount tr B τ ≠ 0 := ne_of_gt hpre_pos
  have hτ_ne : (τ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hτ0)
  have hhits_ne : arrTimeHits tr B τ ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hratio_pos
    exact lt_irrefl 0 hratio_pos
  field_simp [hpre_ne, hτ_ne, hhits_ne]

private lemma arrEventHits_sub_le {n m : ℕ} (hnm : n ≤ m) :
    0 ≤ arrEventHits tr B m - arrEventHits tr B n ∧
      arrEventHits tr B m - arrEventHits tr B n ≤ (m : ℝ) - (n : ℝ) := by
  rw [arrEventHits_def, arrEventHits_def]
  have hsub : Icc 1 n ⊆ Icc 1 m := Icc_subset_Icc_right hnm
  rw [← Finset.sum_sdiff hsub]
  have hcard : ((Icc 1 m \ Icc 1 n).card : ℝ) = (m : ℝ) - (n : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
    simp only [add_tsub_cancel_right]
    rw [Nat.cast_sub hnm]
  constructor
  · linarith [Finset.sum_nonneg (s := Icc 1 m \ Icc 1 n)
      (f := fun k ↦ Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.arrEventState k))
      (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
  · have hle : ∑ k ∈ Icc 1 m \ Icc 1 n,
        Set.indicator B (fun _ ↦ (1 : ℝ)) (tr.arrEventState k) ≤
        ∑ _k ∈ Icc 1 m \ Icc 1 n, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ ↦
        Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hle
    linarith

/-- Converse existence transfer in Theorem 3.1 (`thm:cov`): if `λ > 0`, `π^{PA}(B)` exists,
`∑_{u=1}^τ 1{Z(u^A -) ∈ B} > 0` eventually, and batch jumps at single slots satisfy
`A(τ^A_n) / n → 1` (automatic for all simple arrival processes), then `π^A(B)` exists and
equals `(λ(B) * π^{PA}(B)) / λ`. -/
theorem thm_cov_arrDist_of_preArrDist {lam lamB pPreArr : ℝ}
    (hlam : HasArrivalRate tr lam) (hlam_pos : 0 < lam)
    (hlamB : HasStateArrivalRate tr B lamB)
    (hpPre : HasPreArrDist tr B pPreArr)
    (hpos_ev : ∀ᶠ τ : ℕ in atTop, 0 < preArrTimeCount tr B τ)
    (hbatch : Tendsto (fun n : ℕ ↦ (tr.arrCount (tr.arrEpoch n) : ℝ) / (n : ℝ))
      atTop (𝓝 1)) :
    HasArrDist tr B ((lamB * pPreArr) / lam) := by
  rw [hasArrDist_iff]
  have hunb : Tendsto tr.arrCount atTop atTop := hlam.tendsto_arrCount_atTop hlam_pos
  have hnum : Tendsto (fun τ : ℕ ↦ arrTimeHits tr B τ / (τ : ℝ)) atTop (𝓝 (lamB * pPreArr)) :=
    tendsto_arrTimeHits_div_of_stateRate tr B hlamB hpPre hpos_ev
  have hdiv : Tendsto
      (fun τ : ℕ ↦ (arrTimeHits tr B τ / (τ : ℝ)) / ((tr.arrCount τ : ℝ) / (τ : ℝ)))
      atTop (𝓝 ((lamB * pPreArr) / lam)) :=
    hnum.div (hasArrivalRate_iff.mp hlam) (ne_of_gt hlam_pos)
  have hratio : Tendsto
      (fun τ : ℕ ↦ arrEventHits tr B (tr.arrCount τ) / (tr.arrCount τ : ℝ))
      atTop (𝓝 ((lamB * pPreArr) / lam)) := by
    refine Tendsto.congr' ?_ hdiv
    have hev_cnt : ∀ᶠ τ : ℕ in atTop, 1 ≤ tr.arrCount τ := (tendsto_atTop.mp hunb) 1
    filter_upwards [hev_cnt, eventually_gt_atTop 0] with τ hcnt hτ0
    have hcnt_ne : (tr.arrCount τ : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hcnt))
    have hτ_ne : (τ : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hτ0)
    rw [arrTimeHits_apply]
    field_simp [hcnt_ne, hτ_ne]
  have hepoch_unb : Tendsto tr.arrEpoch atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨tr.arrCount N + 1, fun n hn ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hle_cnt : tr.arrCount (tr.arrEpoch n) ≤ tr.arrCount N :=
      tr.arrCount_mono (le_of_lt hlt)
    have hn_le : n ≤ tr.arrCount (tr.arrEpoch n) :=
      (tr.le_arrCount_iff (by omega)).mpr le_rfl
    omega
  have hcomp : Tendsto
      (fun n : ℕ ↦ (arrEventHits tr B (tr.arrCount (tr.arrEpoch n)) /
        (tr.arrCount (tr.arrEpoch n) : ℝ)) *
        ((tr.arrCount (tr.arrEpoch n) : ℝ) / (n : ℝ)))
      atTop (𝓝 (((lamB * pPreArr) / lam) * 1)) :=
    (hratio.comp hepoch_unb).mul hbatch
  rw [mul_one] at hcomp
  have hmain : Tendsto
      (fun n : ℕ ↦ arrEventHits tr B (tr.arrCount (tr.arrEpoch n)) / (n : ℝ))
      atTop (𝓝 ((lamB * pPreArr) / lam)) := by
    refine Tendsto.congr' ?_ hcomp
    filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn_le : n ≤ tr.arrCount (tr.arrEpoch n) := (tr.le_arrCount_iff hn0).mpr le_rfl
    have hm_ne : (tr.arrCount (tr.arrEpoch n) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hn0 hn_le))
    field_simp [hm_ne]
  have hdiff : Tendsto
      (fun n : ℕ ↦ (arrEventHits tr B (tr.arrCount (tr.arrEpoch n)) - arrEventHits tr B n) /
        (n : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hbatch.sub_const 1)
    · filter_upwards [eventually_gt_atTop 0] with n hn0
      have hn_le : n ≤ tr.arrCount (tr.arrEpoch n) := (tr.le_arrCount_iff hn0).mpr le_rfl
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
      exact div_nonneg (arrEventHits_sub_le tr B hn_le).1 (le_of_lt hn_pos)
    · filter_upwards [eventually_gt_atTop 0] with n hn0
      have hn_le : n ≤ tr.arrCount (tr.arrEpoch n) := (tr.le_arrCount_iff hn0).mpr le_rfl
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
      calc
        (arrEventHits tr B (tr.arrCount (tr.arrEpoch n)) - arrEventHits tr B n) / (n : ℝ)
            ≤ ((tr.arrCount (tr.arrEpoch n) : ℝ) - (n : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right (arrEventHits_sub_le tr B hn_le).2 (le_of_lt hn_pos)
        _ = (tr.arrCount (tr.arrEpoch n) : ℝ) / (n : ℝ) - 1 := by
              field_simp [ne_of_gt hn_pos]
  have hsub := hmain.sub hdiff
  rw [sub_zero] at hsub
  refine Tendsto.congr' ?_ hsub
  filter_upwards [eventually_gt_atTop 0] with n _
  ring

/-- Bidirectional existence equivalence in Theorem 3.1 (`thm:cov`): when `λ > 0`, `λ(B) > 0`,
`∑_{u=1}^τ 1{Z(u^A -) ∈ B} > 0` eventually, and `A(τ^A_n) / n → 1`, `π^A(B)` exists if and
only if `π^{PA}(B)` exists. -/
theorem thm_cov_exists_arrDist_iff_exists_preArrDist {lam lamB : ℝ}
    (hlam : HasArrivalRate tr lam) (hlam_pos : 0 < lam)
    (hlamB : HasStateArrivalRate tr B lamB) (hlamB_pos : 0 < lamB)
    (hpos_ev : ∀ᶠ τ : ℕ in atTop, 0 < preArrTimeCount tr B τ)
    (hbatch : Tendsto (fun n : ℕ ↦ (tr.arrCount (tr.arrEpoch n) : ℝ) / (n : ℝ))
      atTop (𝓝 1)) :
    (∃ pArr : ℝ, HasArrDist tr B pArr) ↔ (∃ pPreArr : ℝ, HasPreArrDist tr B pPreArr) := by
  constructor
  · rintro ⟨pArr, hpArr⟩
    exact ⟨(lam * pArr) / lamB,
      thm_cov_preArrDist_of_arrDist tr B hlam hlam_pos hlamB hlamB_pos hpArr hpos_ev⟩
  · rintro ⟨pPreArr, hpPre⟩
    exact ⟨(lamB * pPreArr) / lam,
      thm_cov_arrDist_of_preArrDist tr B hlam hlam_pos hlamB hpPre hpos_ev hbatch⟩

/-- **Corollary 3.2 (`cor:astadisc`, equation `eq:asta`)**: Pointwise ASTA condition.
Suppose `λ > 0` and `π^{PA}(B) > 0`. Then `π^A(B) = π^{PA}(B)` if and only if
`λ(B) = λ`. -/
theorem cor_astadisc_iff {lam lamB pArr pPreArr : ℝ}
    (hlam : HasArrivalRate tr lam) (hlam_pos : 0 < lam)
    (hlamB : HasStateArrivalRate tr B lamB)
    (hpArr : HasArrDist tr B pArr)
    (hpPre : HasPreArrDist tr B pPreArr) (hpPre_pos : 0 < pPreArr) :
    pArr = pPreArr ↔ lamB = lam := by
  have hcov : lamB * pPreArr = lam * pArr :=
    thm_cov_identity tr B hlam hlamB hpArr hpPre
      (hlam.tendsto_arrCount_atTop hlam_pos) (hpPre.eventually_pos hpPre_pos)
  constructor
  · intro heq
    rw [heq] at hcov
    exact mul_right_cancel₀ (ne_of_gt hpPre_pos) hcov
  · intro hrate
    rw [hrate] at hcov
    exact (mul_left_cancel₀ (ne_of_gt hlam_pos) hcov).symm

/-- **Corollary 3.2 (`cor:astadisc`, equivalences (i)–(iii))**: For proper asymptotic
distributions `π^A` and `π^{PA}` (`π^{PA}(S) = π^A(S) = 1`), the following are equivalent:
(i) `λ(B)` is constant across all sets `B` visited with positive frequency `π^{PA}(B) > 0`;
(ii) `λ(B) = λ` for all sets `B` with `π^{PA}(B) > 0`;
(iii) `π^A(B) = π^{PA}(B)` for all sets `B` with `π^{PA}(B) > 0`. -/
theorem cor_astadisc_tfae {lam : ℝ} {lamB pArr pPreArr : Set S → ℝ}
    (hlam : HasArrivalRate tr lam) (hlam_pos : 0 < lam)
    (hlamB : ∀ B : Set S, 0 < pPreArr B → HasStateArrivalRate tr B (lamB B))
    (hpArr : ∀ B : Set S, 0 < pPreArr B → HasArrDist tr B (pArr B))
    (hpPre : ∀ B : Set S, 0 < pPreArr B → HasPreArrDist tr B (pPreArr B))
    (huniv_pre : pPreArr Set.univ = 1) (huniv_arr : pArr Set.univ = 1) :
    List.TFAE [
      ∃ c : ℝ, ∀ B : Set S, 0 < pPreArr B → lamB B = c,
      ∀ B : Set S, 0 < pPreArr B → lamB B = lam,
      ∀ B : Set S, 0 < pPreArr B → pArr B = pPreArr B
    ] := by
  have huniv_pos : 0 < pPreArr Set.univ := by rw [huniv_pre]; exact zero_lt_one
  tfae_have 1 → 2 := by
    rintro ⟨c, hc⟩
    have hc_univ : lamB Set.univ = c := hc Set.univ huniv_pos
    have hcov_univ : lamB Set.univ * pPreArr Set.univ = lam * pArr Set.univ :=
      thm_cov_identity tr Set.univ hlam (hlamB Set.univ huniv_pos)
        (hpArr Set.univ huniv_pos) (hpPre Set.univ huniv_pos)
        (hlam.tendsto_arrCount_atTop hlam_pos)
        ((hpPre Set.univ huniv_pos).eventually_pos huniv_pos)
    rw [huniv_pre, huniv_arr, mul_one, mul_one, hc_univ] at hcov_univ
    intro B hB
    rw [hc B hB, hcov_univ]
  tfae_have 2 → 3 := by
    intro h2 B hB
    exact (cor_astadisc_iff tr B hlam hlam_pos (hlamB B hB)
      (hpArr B hB) (hpPre B hB) hB).mpr (h2 B hB)
  tfae_have 3 → 1 := by
    intro h3
    refine ⟨lam, fun B hB ↦ ?_⟩
    exact (cor_astadisc_iff tr B hlam hlam_pos (hlamB B hB)
      (hpArr B hB) (hpPre B hB) hB).mp (h3 B hB)
  tfae_finish

end Covariance

end Papers.arxiv_2410_05032

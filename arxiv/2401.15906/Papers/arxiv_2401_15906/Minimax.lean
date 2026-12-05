module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   Prajjwal Gupta, Aditya Vikram Singh, Novoneel Chakraborty, Abhay Sharma, "Mean Estimation
   with User-Level Privacy for Spatio-Temporal IoT Datasets", arXiv:2401.15906 (v1),
   https://arxiv.org/abs/2401.15906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15906.Preliminaries
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FinCases

/-!
# Minimax Error Analysis for Pseudo-User Mean Estimation

Formalization of Section V (`minimax.tex`) of *Mean Estimation with
User-Level Privacy for Spatio-Temporal IoT Datasets* (`arXiv:2401.15906v1`). Under the full-array
idealization `\overline{K} = (\sum_{\ell=1}^L \min\{m_\ell, m\}) / m`, this module characterizes
the worst-case clipping bias `E_1`, Laplace noise error `E_2^{(\varepsilon)}`, minimax error
`E^{(\varepsilon)}`, piecewise concavity on sorted count intervals, support of `m^{(\varepsilon)}`
in `\{m_1, \dots, m_L\}`, monotonicity in `\varepsilon`, and small/large `\varepsilon` regimes.

## Main declarations

- `Papers.arxiv_2401_15906.gamma`, `gammaSum`, `kbarIdeal`, `fArrIdeal`: clipped counts,
  idealized array count `\overline{K}`, and idealized array mean `f_{\mathrm{arr}}`.
- `Papers.arxiv_2401_15906.E1`, `E2Eps`, `EEps`, `E1Worst`, `EEpsWorst`, `E1Worst_eq`: error
  components and worst-case clipping bias (Lemma V.1).
- `Papers.arxiv_2401_15906.EEpsMin`, `EEpsMin_eq`, `mEps`, `EEpsBestFor`, `minimax_inequality`:
  minimax objective, smallest minimizer, and minimax inequality.
- `Papers.arxiv_2401_15906.EEpsWorstReal_concaveOn_sortedInterval`, `exists_minimizer_mem_range`,
  `mEps_mem_range`: concavity on sorted intervals and range support (Lemma V.2).
- `Papers.arxiv_2401_15906.mEps_mono`: monotonicity of `m^{(\varepsilon)}` (Lemma V.3).
- `Papers.arxiv_2401_15906.epsMin`, `epsMax`, `mEps_eq_minUserSamples_at_epsMin`,
  `mEps_eq_maxUserSamples_at_epsMax`, `mEps_eq_minUserSamples_of_le`,
  `mEps_eq_maxUserSamples_of_ge`, `eq_minUserSamples_of_isMin_of_le_epsMin`,
  `eq_maxUserSamples_of_isMin_of_ge_epsMax`: boundary regimes and minimizer uniqueness
  (Lemma V.4, and Corollary V.1).

## Source correspondence

From `minimax.tex`:
- Idealization & errors (`minimax.tex:4-23`): `kbarIdeal`, `fArrIdeal`, `E1`,
  `E2Eps`, `integral_abs_laplaceMeasure_eq_E2Eps`, `EEps`, `EEpsWorst`.
- Lemma V.1:
  `extremalClampedDB`, `extremalTailDB`, `E1Worst_eq_max_interminimax`, `E1Worst_eq`,
  `EEpsWorst_eq`, `EEpsMin_eq`.
- Minimax problem (`\label{eq:minimax1}`, `minimax.tex:69-74`):
  `EEpsMin`, `mEps`, `EEpsBestFor`, `minimax_inequality`, `EEpsBestFor_le_EEpsMin`.
- Concavity & support (`minimax.tex:84-110`): `EEpsWorstReal_concaveOn_sortedInterval`,
  `EEpsWorstReal_strictConcaveOn_sortedInterval`, `exists_minimizer_mem_range`, `mEps_mem_range`.
- Lemma V.3: `mEps_mono`.
- Lemma V.4 & Corollary V.1: `mEps_eq_minUserSamples_at_epsMin`,
  `mEps_eq_maxUserSamples_at_epsMax`, `mEps_eq_minUserSamples_of_le`,
  `mEps_eq_maxUserSamples_of_ge`, `eq_minUserSamples_of_isMin_of_le_epsMin`,
  `eq_maxUserSamples_of_isMin_of_ge_epsMax`.

## Source notes

- Standing positivity hypotheses `0 < L`, `∀ ℓ, 0 < m ℓ`, `0 < U`, and `0 < ε` are explicit
  (at `U = 0` with `m_⋆ < m^★`, `E^{(ε)}` vanishes identically so the smallest minimizer
  `m^{(ε)}` equals `m_⋆` rather than `m^★` at `ε_max`).
- At `minimax.tex:88`, the proof writes `[m_t, m_{t+1}]` and `∑_{ℓ=1}^t m_ℓ + (L - t) m` as for
  non-decreasing counts, whereas `minimax.tex:42` orders `m_1 ≥ ... ≥ m_L`; under non-increasing
  order the interval is `[m_{t+1}, m_t]` and `∑_ℓ Γ_ℓ = (∑_{ℓ > t} m_ℓ) + t m`.
- At `minimax.tex:149-151`, the factor `U` is omitted in `E^{(ε)}(m+1) - E^{(ε)}(m) > 0 ↔
  α^{(ε)}(m) > β(m)`; for `0 < U` these agree via
  `E^{(ε)}(m+1) - E^{(ε)}(m) = U(α^{(ε)}(m) - β(m))`.
-/

@[expose] public section

namespace Papers.arxiv_2401_15906

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

section IdealizedArrayError

/-- Clipped sample count `Γ_ℓ = min m_ℓ mUB` for a single user. -/
def gamma (mUser mUB : ℕ) : ℕ := min mUser mUB

/-- Unfolding formula for `gamma`. -/
lemma gamma_def (mUser mUB : ℕ) : gamma mUser mUB = min mUser mUB := rfl

/-- Single-user clipped count does not exceed user sample count. -/
lemma gamma_le_left (mUser mUB : ℕ) : gamma mUser mUB ≤ mUser := min_le_left mUser mUB

/-- Sum of clipped sample counts `∑ ℓ, min (m ℓ) mUB`. -/
def gammaSum {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) : ℕ := ∑ ℓ : Fin L, gamma (m ℓ) mUB

/-- Unfolding formula for `gammaSum`. -/
lemma gammaSum_def {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    gammaSum m mUB = ∑ ℓ : Fin L, min (m ℓ) mUB := rfl

/-- Clipped sample sum is bounded above by `totalSamples m`. -/
lemma gammaSum_le_totalSamples {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    gammaSum m mUB ≤ totalSamples m := by
  rw [gammaSum_def, totalSamples_def]
  exact Finset.sum_le_sum fun ℓ _ ↦ min_le_left (m ℓ) mUB

/-- Lower bound `L * m_⋆ ≤ ∑ Γ_ℓ` whenever `m_⋆ ≤ mUB`. -/
lemma mul_minUserSamples_le_gammaSum {L : ℕ} (m : Fin L → ℕ) {mUB : ℕ}
    (hle : minUserSamples m ≤ mUB) : L * minUserSamples m ≤ gammaSum m mUB := by
  rw [gammaSum_def]
  exact (Finset.sum_le_sum fun ℓ _ ↦ le_min (minUserSamples_le m ℓ) hle).trans_eq' (by simp)

/-- Positivity of `gammaSum m mUB` when `0 < L`, all `0 < m ℓ`, and `0 < mUB`. -/
lemma gammaSum_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {mUB : ℕ} (hmUB : 0 < mUB) : 0 < gammaSum m mUB :=
  Finset.sum_pos (fun ℓ _ ↦ lt_min (hm ℓ) hmUB) ⟨⟨0, hL⟩, Finset.mem_univ _⟩

/-- Incremental change `γ_{k+1} = γ_k + |{ℓ | k < m ℓ}|`. -/
lemma gammaSum_succ {L : ℕ} (m : Fin L → ℕ) (k : ℕ) :
    gammaSum m (k + 1) = gammaSum m k + (Finset.univ.filter fun ℓ : Fin L ↦ k < m ℓ).card := by
  classical
  rw [gammaSum_def, gammaSum_def, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hk : k < m ℓ <;> simp [hk] <;> omega

/-- Dropped-sample count identity `∑ ℓ, (m_ℓ - Γ_ℓ) = ∑ m_ℓ - ∑ Γ_ℓ`. -/
lemma sum_sub_gamma_eq_totalSamples_sub_gammaSum {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    ∑ ℓ : Fin L, (m ℓ - gamma (m ℓ) mUB) = totalSamples m - gammaSum m mUB := by
  have hsum : ∑ ℓ : Fin L, (m ℓ - gamma (m ℓ) mUB) + gammaSum m mUB = totalSamples m := by
    rw [gammaSum_def, totalSamples_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Nat.sub_add_cancel (min_le_left (m ℓ) mUB)
  omega

/-- Positive-part tail sum identity `∑ ℓ, max 0 (m_ℓ - mUB) = ∑ m_ℓ - ∑ Γ_ℓ`. -/
lemma sum_posPart_sub_eq_totalSamples_sub_gammaSum {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    ∑ ℓ : Fin L, max (0 : ℝ) ((m ℓ : ℝ) - (mUB : ℝ)) =
      (totalSamples m : ℝ) - (gammaSum m mUB : ℝ) := by
  have hcast : ∀ ℓ : Fin L,
      max (0 : ℝ) ((m ℓ : ℝ) - (mUB : ℝ)) = ((m ℓ - gamma (m ℓ) mUB : ℕ) : ℝ) := fun ℓ ↦ by
    rw [gamma_def]; by_cases h : mUB ≤ m ℓ
    · rw [min_eq_right h, Nat.cast_sub h, max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · push Not at h
      rw [min_eq_left h.le, Nat.sub_self, Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr h.le))]
  simp_rw [hcast, ← Nat.cast_sum, sum_sub_gamma_eq_totalSamples_sub_gammaSum,
    Nat.cast_sub (gammaSum_le_totalSamples m mUB)]

/-- Idealized full-array count `\overline{K} = (∑ ℓ, min (m ℓ) mUB) / mUB`. -/
noncomputable def kbarIdeal {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) : ℝ :=
  (gammaSum m mUB : ℝ) / (mUB : ℝ)

/-- Multiplication identity `\overline{K} * mUB = ∑ Γ_ℓ` for `0 < mUB`. -/
lemma kbarIdeal_mul {L : ℕ} (m : Fin L → ℕ) {mUB : ℕ} (hmUB : 0 < mUB) :
    kbarIdeal m mUB * (mUB : ℝ) = (gammaSum m mUB : ℝ) := by
  rw [kbarIdeal, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hmUB.ne')]

/-- Idealized sensitivity proxy `\tilde{Δ}_{f_arr} = U mUB / ∑ ℓ, min (m ℓ) mUB`. -/
noncomputable def tildeDeltaFArr {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (mUB : ℕ) : ℝ :=
  U * (mUB : ℝ) / (gammaSum m mUB : ℝ)

/-- Idealized sensitivity expressed as `U / \overline{K}`. -/
lemma tildeDeltaFArr_eq_div_kbarIdeal {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (mUB : ℕ) :
    tildeDeltaFArr U m mUB = U / kbarIdeal m mUB := by
  rw [tildeDeltaFArr, kbarIdeal, div_div_eq_mul_div]

/-- Idealized full-array mean `f_arr(D, mUB)` over the first `min (m ℓ) mUB` samples of each
user `ℓ`, divided by `∑ ℓ, min (m ℓ) mUB = \overline{K} * mUB`. -/
noncomputable def fArrIdeal {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) : ℝ :=
  (∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
    D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) / (gammaSum m mUB : ℝ)

/-- Unfolding formula for `fArrIdeal`. -/
lemma fArrIdeal_def {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    fArrIdeal D mUB =
      (∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
        D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) / (gammaSum m mUB : ℝ) := rfl

/-- Expression of `fArrIdeal D mUB` with denominator `\overline{K} * mUB`. -/
lemma fArrIdeal_eq_kbarIdeal {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) {mUB : ℕ}
    (hmUB : 0 < mUB) :
    fArrIdeal D mUB =
      (∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
        D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) /
        (kbarIdeal m mUB * (mUB : ℝ)) := by
  rw [fArrIdeal_def, kbarIdeal_mul m hmUB]

private lemma sum_fin_congr_eq {a b : ℕ} (h : a = b) (f : Fin b → ℝ) :
    (∑ j : Fin a, f ⟨j.1, lt_of_lt_of_eq j.2 h⟩) = ∑ j : Fin b, f j := by
  subst h; rfl

/-- Idealized array mean lies in `[0, U]` whenever all records of `D` lie in `[0, U]`. -/
lemma fArrIdeal_mem_Icc {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    {D : UserDatabase m} (hD : InBoundedRange U D) {mUB : ℕ} (hmUB : 0 < mUB) :
    fArrIdeal D mUB ∈ Set.Icc 0 U := by
  have hg_pos : (0 : ℝ) < gammaSum m mUB := Nat.cast_pos.mpr (gammaSum_pos hL hm hmUB)
  have hsum0 : 0 ≤ ∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
      D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩ :=
    Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦
      ((inBoundedRange_iff U D).mp hD ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩).1
  have hsumU : (∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
      D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) ≤ (gammaSum m mUB : ℝ) * U := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) fun ℓ _ ↦
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (gamma (m ℓ) mUB)))) fun j _ ↦
        ((inBoundedRange_iff U D).mp hD ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩).2
    simpa [← Finset.sum_mul, ← Nat.cast_sum, show (∑ ℓ, gamma (m ℓ) mUB) = gammaSum m mUB from rfl]
      using h1
  rw [Set.mem_Icc, fArrIdeal_def]
  exact ⟨div_nonneg hsum0 hg_pos.le, (div_le_iff₀ hg_pos).mpr (by linarith)⟩

/-- Without clipping (`m^★ ≤ mUB`), `fArrIdeal D mUB` coincides with `sampleAverage D`. -/
lemma fArrIdeal_eq_sampleAverage_of_maxUserSamples_le {L : ℕ} {m : Fin L → ℕ}
    (D : UserDatabase m) {mUB : ℕ} (hle : maxUserSamples m ≤ mUB) :
    fArrIdeal D mUB = sampleAverage D := by
  have hgam : ∀ ℓ : Fin L, gamma (m ℓ) mUB = m ℓ := fun ℓ ↦
    min_eq_left ((le_maxUserSamples m ℓ).trans hle)
  have hsum : gammaSum m mUB = totalSamples m := by
    rw [gammaSum_def, totalSamples_def]
    exact Finset.sum_congr rfl fun ℓ _ ↦ min_eq_left ((le_maxUserSamples m ℓ).trans hle)
  rw [fArrIdeal_def, sampleAverage_def, hsum]
  congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ sum_fin_congr_eq (hgam ℓ) (D ℓ)

/-- Sorting permutation placing users in non-increasing sample-count order. -/
noncomputable def orderPermDesc {L : ℕ} (m : Fin L → ℕ) : Equiv.Perm (Fin L) :=
  Tuple.sort (fun ℓ : Fin L ↦ -(m ℓ : ℤ))

/-- User sample counts are non-increasing along `orderPermDesc m`. -/
lemma orderPermDesc_antitone {L : ℕ} (m : Fin L → ℕ) :
    Antitone (fun i : Fin L ↦ m (orderPermDesc m i)) := fun _ _ hij ↦
  Int.ofNat_le.mp (Int.neg_le_neg_iff.mp
    (Tuple.monotone_sort (fun ℓ : Fin L ↦ -(m ℓ : ℤ)) hij))

private lemma card_filter_lt_fin {L : ℕ} (k : ℕ) :
    (Finset.univ.filter fun q : Fin L ↦ (q : ℕ) < k).card ≤ k :=
  (Finset.card_le_card_of_injOn Fin.val
    (fun _ hq ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp hq).2))
    (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range k)

private lemma card_filter_le_fin {L : ℕ} (i : Fin L) :
    (i : ℕ) + 1 ≤ (Finset.univ.filter fun q : Fin L ↦ (q : ℕ) ≤ (i : ℕ)).card :=
  (Finset.card_range ((i : ℕ) + 1)).symm.trans_le
    (Finset.card_le_card_of_injOn (fun k ↦ if hk : k < L then (⟨k, hk⟩ : Fin L) else i)
      (fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        have hkL := lt_of_lt_of_le hk' i.isLt
        have hle : (⟨k, hkL⟩ : Fin L) ≤ i := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hk')
        simp [hkL, hle])
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 := lt_of_lt_of_le (Finset.mem_range.mp hk₁) i.isLt
        have h2 := lt_of_lt_of_le (Finset.mem_range.mp hk₂) i.isLt
        simp only [h1, ↓reduceDIte, h2, Fin.mk.injEq] at h; exact h))

/-- Sorted users before the cutoff index satisfy `mUB ≤ m (orderPermDesc m i)`. -/
lemma sorted_ge_of_lt_cutoff {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) {i : Fin L}
    (hi : (i : ℕ) < (Finset.univ.filter fun q : Fin L ↦ mUB ≤ m (orderPermDesc m q)).card) :
    mUB ≤ m (orderPermDesc m i) := by
  by_contra hlt; push Not at hlt
  have hsub : (Finset.univ.filter fun q : Fin L ↦ mUB ≤ m (orderPermDesc m q)) ⊆
      Finset.univ.filter fun q : Fin L ↦ (q : ℕ) < (i : ℕ) := fun q hq ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
    by_contra hqi
    have hanti : m (orderPermDesc m q) ≤ m (orderPermDesc m i) :=
      orderPermDesc_antitone m (Fin.le_def.mpr (Nat.le_of_not_lt hqi))
    have hq_ge : mUB ≤ m (orderPermDesc m q) := (Finset.mem_filter.mp hq).2
    omega
  have := (Finset.card_le_card hsub).trans (card_filter_lt_fin (i : ℕ))
  omega

private lemma sorted_lt_of_ge_cutoff {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) {i : Fin L}
    (hi : (Finset.univ.filter fun q : Fin L ↦ mUB ≤ m (orderPermDesc m q)).card ≤ (i : ℕ)) :
    m (orderPermDesc m i) < mUB := by
  by_contra hge; push Not at hge
  have hsub : (Finset.univ.filter fun q : Fin L ↦ (q : ℕ) ≤ (i : ℕ)) ⊆
      Finset.univ.filter fun q : Fin L ↦ mUB ≤ m (orderPermDesc m q) := fun q hq ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ q,
      hge.trans (orderPermDesc_antitone m (show q ≤ i from (Finset.mem_filter.mp hq).2))⟩
  have := (card_filter_le_fin i).trans (Finset.card_le_card hsub)
  omega

/-- Sorted split form of `fArrIdeal` separating users with `m_ℓ ≥ mUB` (`i < ℓ^★`) from
users with `m_ℓ < mUB` (`i ≥ ℓ^★`). -/
theorem fArrIdeal_eq_sorted_split {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) {mUB : ℕ}
    (hmUB : 0 < mUB) :
    let σ := orderPermDesc m
    let t := (Finset.univ.filter fun i : Fin L ↦ mUB ≤ m (σ i)).card
    fArrIdeal D mUB =
      ((∑ i : Fin L, if h : (i : ℕ) < t then
          ∑ j : Fin mUB, D (σ i) ⟨j.1, lt_of_lt_of_le j.2 (sorted_ge_of_lt_cutoff m mUB h)⟩
        else 0) +
        (∑ i : Fin L, if t ≤ (i : ℕ) then ∑ j : Fin (m (σ i)), D (σ i) j else 0)) /
        (kbarIdeal m mUB * (mUB : ℝ)) := by
  intro σ t; rw [fArrIdeal_eq_kbarIdeal D hmUB]; congr 1
  rw [← Equiv.sum_comp σ fun ℓ ↦ ∑ j : Fin (gamma (m ℓ) mUB),
      D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < t
  · have hgam : gamma (m (σ i)) mUB = mUB := min_eq_right (sorted_ge_of_lt_cutoff m mUB hi)
    simp only [hi, ↓reduceDIte, not_le_of_gt hi, ↓reduceIte, add_zero]
    exact sum_fin_congr_eq hgam fun j ↦
      D (σ i) ⟨j.1, lt_of_lt_of_le j.2 (sorted_ge_of_lt_cutoff m mUB hi)⟩
  · have hle : t ≤ (i : ℕ) := le_of_not_gt hi
    have hgam : gamma (m (σ i)) mUB = m (σ i) := min_eq_left (sorted_lt_of_ge_cutoff m mUB hle).le
    simp only [hi, ↓reduceDIte, hle, ↓reduceIte, zero_add]
    exact sum_fin_congr_eq hgam (D (σ i))

private lemma user_sum_split {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) (ℓ : Fin L) :
    (∑ j : Fin (m ℓ), D ℓ j) =
      (∑ j : Fin (gamma (m ℓ) mUB), D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) +
      (∑ j : Fin (m ℓ - gamma (m ℓ) mUB),
        D ℓ ⟨gamma (m ℓ) mUB + j.1, by have hj := j.2; omega⟩) := by
  let e : Fin (gamma (m ℓ) mUB) ⊕ Fin (m ℓ - gamma (m ℓ) mUB) ≃ Fin (m ℓ) :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (gamma_le_left (m ℓ) mUB)))
  rw [← Equiv.sum_comp e (D ℓ), Fintype.sum_sum_type]; congr 1

/-- Exact decomposition of `fArrIdeal D mUB - sampleAverage D` into the clipped-sum discrepancy
and the dropped-tail sum. -/
theorem fArrIdeal_sub_sampleAverage_eq {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) {mUB : ℕ}
    (hmUB : 0 < mUB) :
    fArrIdeal D mUB - sampleAverage D =
      (1 / (kbarIdeal m mUB * (mUB : ℝ)) - 1 / (totalSamples m : ℝ)) *
        (∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
          D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) -
      (1 / (totalSamples m : ℝ)) *
        (∑ ℓ : Fin L, ∑ j : Fin (m ℓ - gamma (m ℓ) mUB),
          D ℓ ⟨gamma (m ℓ) mUB + j.1, by have hj := j.2; omega⟩) := by
  have hsplit : (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D ℓ j) =
      (∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
        D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) +
      (∑ ℓ : Fin L, ∑ j : Fin (m ℓ - gamma (m ℓ) mUB),
        D ℓ ⟨gamma (m ℓ) mUB + j.1, by have hj := j.2; omega⟩) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ℓ _ ↦ user_sum_split D mUB ℓ
  rw [fArrIdeal_eq_kbarIdeal D hmUB, sampleAverage_def, hsplit]; ring

/-- Clipping bias error `E_1(D, mUB) = |f_arr(D, mUB) - f(D)|`. -/
noncomputable def E1 {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) : ℝ :=
  |fArrIdeal D mUB - sampleAverage D|

/-- Unfolding formula for `E1`. -/
lemma E1_def {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ) :
    E1 D mUB = |fArrIdeal D mUB - sampleAverage D| := rfl

/-- Clipping bias error is at most `U` for any `[0, U]`-bounded database. -/
lemma E1_le_U {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    {D : UserDatabase m} (hD : InBoundedRange U D) {mUB : ℕ} (hmUB : 0 < mUB) :
    E1 D mUB ≤ U := by
  have h1 := fArrIdeal_mem_Icc hL hm hD hmUB
  have h2a := sampleAverage_nonneg hD
  have h2b := sampleAverage_le hL hm hD
  rw [E1_def, abs_le]; constructor <;> linarith [h1.1, h1.2]

/-- Privacy-noise expected absolute error `E_2^{(ε)}(mUB) = U mUB / (ε ∑ ℓ, min (m ℓ) mUB)`. -/
noncomputable def E2Eps {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) (mUB : ℕ) : ℝ :=
  U * (mUB : ℝ) / (ε * (gammaSum m mUB : ℝ))

/-- Unfolding formula for `E2Eps`. -/
lemma E2Eps_def {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) (mUB : ℕ) :
    E2Eps U m ε mUB = U * (mUB : ℝ) / (ε * (gammaSum m mUB : ℝ)) := rfl

/-- Relation `E_2^{(ε)}(mUB) = \tilde{Δ}_{f_arr}(mUB) / ε`. -/
lemma E2Eps_eq_tildeDeltaFArr_div {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) (mUB : ℕ) :
    E2Eps U m ε mUB = tildeDeltaFArr U m mUB / ε := by
  rw [E2Eps_def, tildeDeltaFArr, div_div, mul_comm (gammaSum m mUB : ℝ) ε]

/-- Positivity of `E_2^{(ε)}(mUB)` under standing positivity assumptions. -/
lemma E2Eps_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ}
    (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB) : 0 < E2Eps U m ε mUB :=
  div_pos (mul_pos hU (Nat.cast_pos.mpr hmUB))
    (mul_pos hε (Nat.cast_pos.mpr (gammaSum_pos hL hm hmUB)))

/-- Expected absolute value of `Lap(E_2^{(ε)})` noise equals `E_2^{(ε)}`. -/
lemma integral_abs_laplaceMeasure_eq_E2Eps {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB) :
    ∫ y, |y| ∂TauCeti.Probability.laplaceMeasure 0 (E2Eps U m ε mUB) = E2Eps U m ε mUB :=
  integral_abs_laplaceMeasure (E2Eps_pos hL hm hU hε hmUB)

/-- Total per-dataset estimation error `E^{(ε)}(D, mUB) = E_1(D, mUB) + E_2^{(ε)}(mUB)`. -/
noncomputable def EEps {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (D : UserDatabase m) (ε : ℝ)
    (mUB : ℕ) : ℝ :=
  E1 D mUB + E2Eps U m ε mUB

/-- Worst-case clipping error over all `[0, U]`-bounded databases. -/
noncomputable def E1Worst {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (mUB : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ D : UserDatabase m, InBoundedRange U D ∧ r = E1 D mUB }

/-- Unfolding formula for `E1Worst`. -/
lemma E1Worst_def {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (mUB : ℕ) :
    E1Worst U m mUB = sSup { r : ℝ | ∃ D : UserDatabase m, InBoundedRange U D ∧ r = E1 D mUB } :=
  rfl

private lemma inBoundedRange_zero {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) :
    InBoundedRange U (fun _ _ ↦ (0 : ℝ) : UserDatabase m) :=
  (inBoundedRange_iff U _).mpr fun _ _ ↦ ⟨le_rfl, hU⟩

/-- Clipping error of any `[0, U]`-bounded database is bounded by `E1Worst`. -/
lemma E1_le_E1Worst {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    {D : UserDatabase m} (hD : InBoundedRange U D) {mUB : ℕ} (hmUB : 0 < mUB) :
    E1 D mUB ≤ E1Worst U m mUB := by
  rw [E1Worst_def]
  exact le_csSup ⟨U, fun r ⟨D', hD', hr⟩ ↦ hr ▸ E1_le_U hL hm hD' hmUB⟩ ⟨D, hD, rfl⟩

/-- Upper-bound characterization of `E1Worst`. -/
lemma E1Worst_le {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (mUB : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ ⦃D : UserDatabase m⦄, InBoundedRange U D → E1 D mUB ≤ B) :
    E1Worst U m mUB ≤ B :=
  Real.sSup_le (fun _ ⟨_, hD, hr⟩ ↦ hr ▸ hle hD) hB

/-- Worst-case total error `E^{(ε)}(mUB) = E_1^{\mathrm{worst}}(mUB) + E_2^{(ε)}(mUB)`. -/
noncomputable def EEpsWorst {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) (mUB : ℕ) : ℝ :=
  E1Worst U m mUB + E2Eps U m ε mUB

/-- Unfolding formula for `EEpsWorst`. -/
lemma EEpsWorst_def {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) (mUB : ℕ) :
    EEpsWorst U m ε mUB = E1Worst U m mUB + E2Eps U m ε mUB := rfl

/-- Total error of any `[0, U]`-bounded database is bounded by `EEpsWorst`. -/
lemma EEps_le_EEpsWorst {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (ε : ℝ) {D : UserDatabase m} (hD : InBoundedRange U D) {mUB : ℕ} (hmUB : 0 < mUB) :
    EEps U D ε mUB ≤ EEpsWorst U m ε mUB :=
  add_le_add (E1_le_E1Worst hL hm hD hmUB) le_rfl

/-- Characterization `E^{(ε)}(mUB) = sup_{D'} E^{(ε)}(D', mUB)` over `[0, U]`-bounded
databases. -/
theorem EEpsWorst_eq_sSup_EEps {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) (ε : ℝ) {mUB : ℕ} (hmUB : 0 < mUB) :
    EEpsWorst U m ε mUB =
      sSup { r : ℝ | ∃ D : UserDatabase m, InBoundedRange U D ∧ r = EEps U D ε mUB } := by
  have hne : { r : ℝ | ∃ D : UserDatabase m, InBoundedRange U D ∧ r = E1 D mUB }.Nonempty :=
    ⟨E1 (fun _ _ ↦ 0) mUB, ⟨fun _ _ ↦ 0, inBoundedRange_zero m hU, rfl⟩⟩
  have hne2 : { r : ℝ | ∃ D : UserDatabase m, InBoundedRange U D ∧ r = EEps U D ε mUB }.Nonempty :=
    ⟨EEps U (fun _ _ ↦ 0) ε mUB, ⟨fun _ _ ↦ 0, inBoundedRange_zero m hU, rfl⟩⟩
  have hbdd2 : BddAbove { r : ℝ | ∃ D : UserDatabase m, InBoundedRange U D ∧ r = EEps U D ε mUB } :=
    ⟨EEpsWorst U m ε mUB, fun r ⟨D, hD, hr⟩ ↦ hr ▸ EEps_le_EEpsWorst hL hm ε hD hmUB⟩
  apply le_antisymm
  · rw [EEpsWorst_def, E1Worst_def, ← le_sub_iff_add_le]
    exact csSup_le hne fun r ⟨D, hD, hr⟩ ↦ hr ▸ le_sub_iff_add_le.mpr (le_csSup hbdd2 ⟨D, hD, rfl⟩)
  · exact csSup_le hne2 fun r ⟨D, hD, hr⟩ ↦ hr ▸ EEps_le_EEpsWorst hL hm ε hD hmUB

end IdealizedArrayError

section WorstCaseClippingError

/-- Extremal database setting clipped slots (`j < Γ_ℓ`) to `U` and tail slots (`j ≥ Γ_ℓ`) to `0`. -/
def extremalClampedDB {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (mUB : ℕ) : UserDatabase m :=
  fun ℓ j ↦ if (j : ℕ) < gamma (m ℓ) mUB then U else 0

/-- Extremal database setting clipped slots (`j < Γ_ℓ`) to `0` and tail slots (`j ≥ Γ_ℓ`) to `U`. -/
def extremalTailDB {L : ℕ} (m : Fin L → ℕ) (U : ℝ) (mUB : ℕ) : UserDatabase m :=
  fun ℓ j ↦ if (j : ℕ) < gamma (m ℓ) mUB then 0 else U

/-- `extremalClampedDB` lies in `[0, U]` whenever `0 ≤ U`. -/
lemma inBoundedRange_extremalClampedDB {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) (mUB : ℕ) :
    InBoundedRange U (extremalClampedDB m U mUB) := (inBoundedRange_iff U _).mpr fun ℓ j ↦ by
  by_cases h : (j : ℕ) < gamma (m ℓ) mUB <;> simp [extremalClampedDB, h, hU]

/-- `extremalTailDB` lies in `[0, U]` whenever `0 ≤ U`. -/
lemma inBoundedRange_extremalTailDB {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) (mUB : ℕ) :
    InBoundedRange U (extremalTailDB m U mUB) := (inBoundedRange_iff U _).mpr fun ℓ j ↦ by
  by_cases h : (j : ℕ) < gamma (m ℓ) mUB <;> simp [extremalTailDB, h, hU]

/-- Attainment of the worst-case clipping bias by `extremalClampedDB`. -/
lemma E1_extremalClampedDB_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) {mUB : ℕ} (hmUB : 0 < mUB) :
    E1 (extremalClampedDB m U mUB) mUB =
      U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) := by
  have hgam_pos : (0 : ℝ) < gammaSum m mUB := Nat.cast_pos.mpr (gammaSum_pos hL hm hmUB)
  have htot_pos : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hgam_le : (gammaSum m mUB : ℝ) ≤ totalSamples m :=
    Nat.cast_le.mpr (gammaSum_le_totalSamples m mUB)
  have hclip : ∀ ℓ : Fin L, (∑ j : Fin (gamma (m ℓ) mUB),
      extremalClampedDB m U mUB ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) =
      (gamma (m ℓ) mUB : ℝ) * U := fun ℓ ↦ by simp [extremalClampedDB]
  have hf : fArrIdeal (extremalClampedDB m U mUB) mUB = U := by
    rw [fArrIdeal_def]; simp_rw [hclip, ← Finset.sum_mul, ← Nat.cast_sum]
    change (gammaSum m mUB : ℝ) * U / (gammaSum m mUB : ℝ) = U
    exact mul_div_cancel_left₀ _ hgam_pos.ne'
  have hsa : sampleAverage (extremalClampedDB m U mUB) =
      U * ((gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) := by
    rw [sampleAverage_def]
    have huser : ∀ ℓ : Fin L,
        (∑ j : Fin (m ℓ), extremalClampedDB m U mUB ℓ j) = (gamma (m ℓ) mUB : ℝ) * U := fun ℓ ↦ by
      have hneg : ∀ j : Fin (m ℓ - gamma (m ℓ) mUB),
          ¬ (gamma (m ℓ) mUB + j.1 < gamma (m ℓ) mUB) := fun _ ↦ by omega
      rw [user_sum_split _ mUB ℓ, hclip ℓ]; simp [extremalClampedDB, hneg]
    simp_rw [huser, ← Finset.sum_mul, ← Nat.cast_sum]
    change (gammaSum m mUB : ℝ) * U / (totalSamples m : ℝ) = _; ring
  rw [E1_def, hf, hsa, abs_of_nonneg]
  · ring
  · linarith [mul_le_mul_of_nonneg_left ((div_le_one htot_pos).mpr hgam_le) hU]

/-- Attainment of the worst-case clipping bias by `extremalTailDB`. -/
lemma E1_extremalTailDB_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) (mUB : ℕ) :
    E1 (extremalTailDB m U mUB) mUB =
      U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) := by
  have htot_pos : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hgam_le : (gammaSum m mUB : ℝ) ≤ totalSamples m :=
    Nat.cast_le.mpr (gammaSum_le_totalSamples m mUB)
  have hclip0 : ∀ ℓ : Fin L, (∑ j : Fin (gamma (m ℓ) mUB),
      extremalTailDB m U mUB ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) = 0 :=
    fun ℓ ↦ by simp [extremalTailDB]
  have hf : fArrIdeal (extremalTailDB m U mUB) mUB = 0 := by
    rw [fArrIdeal_def, Finset.sum_eq_zero (fun ℓ _ ↦ hclip0 ℓ), zero_div]
  have hsa : sampleAverage (extremalTailDB m U mUB) =
      U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) := by
    rw [sampleAverage_def]
    have huser : ∀ ℓ : Fin L, (∑ j : Fin (m ℓ), extremalTailDB m U mUB ℓ j) =
        ((m ℓ - gamma (m ℓ) mUB : ℕ) : ℝ) * U := fun ℓ ↦ by
      have hneg : ∀ j : Fin (m ℓ - gamma (m ℓ) mUB),
          ¬ (gamma (m ℓ) mUB + j.1 < gamma (m ℓ) mUB) := fun _ ↦ by omega
      rw [user_sum_split _ mUB ℓ, hclip0 ℓ, zero_add]; simp [extremalTailDB, hneg]
    simp_rw [huser, ← Finset.sum_mul, ← Nat.cast_sum,
      sum_sub_gamma_eq_totalSamples_sub_gammaSum, Nat.cast_sub (gammaSum_le_totalSamples m mUB)]
    field_simp [htot_pos.ne']
  rw [E1_def, hf, hsa, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg hU (sub_nonneg.mpr ((div_le_one htot_pos).mpr hgam_le)))]

/-- Exact worst-case clipping error over `[0, U]`-bounded databases for any `mUB > 0`. -/
theorem E1Worst_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) {mUB : ℕ} (hmUB : 0 < mUB) :
    E1Worst U m mUB = U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) := by
  have hgam_pos : (0 : ℝ) < gammaSum m mUB := Nat.cast_pos.mpr (gammaSum_pos hL hm hmUB)
  have htot_pos : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hgam_le : (gammaSum m mUB : ℝ) ≤ totalSamples m :=
    Nat.cast_le.mpr (gammaSum_le_totalSamples m mUB)
  have hr_nonneg : 0 ≤ U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) :=
    mul_nonneg hU (sub_nonneg.mpr ((div_le_one htot_pos).mpr hgam_le))
  apply le_antisymm
  · refine E1Worst_le U mUB hr_nonneg fun D hD ↦ ?_
    rw [E1_def, fArrIdeal_sub_sampleAverage_eq D hmUB]
    set A : ℝ := ∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
      D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩
    set B : ℝ := ∑ ℓ : Fin L, ∑ j : Fin (m ℓ - gamma (m ℓ) mUB),
      D ℓ ⟨gamma (m ℓ) mUB + j.1, by have hj := j.2; omega⟩
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦
      ((inBoundedRange_iff U D).mp hD ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩).1
    have hAU : A ≤ (gammaSum m mUB : ℝ) * U := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) fun ℓ _ ↦
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (gamma (m ℓ) mUB)))) fun j _ ↦
          ((inBoundedRange_iff U D).mp hD ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩).2
      simpa [← Finset.sum_mul, ← Nat.cast_sum,
        show (∑ ℓ, gamma (m ℓ) mUB) = gammaSum m mUB from rfl] using h1
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun ℓ _ ↦ Finset.sum_nonneg fun j _ ↦
      ((inBoundedRange_iff U D).mp hD ℓ ⟨gamma (m ℓ) mUB + j.1, by have hj := j.2; omega⟩).1
    have hBU : B ≤ ((totalSamples m : ℝ) - (gammaSum m mUB : ℝ)) * U := by
      have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) fun ℓ _ ↦
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m ℓ - gamma (m ℓ) mUB)))) fun j _ ↦
          ((inBoundedRange_iff U D).mp hD ℓ
            ⟨gamma (m ℓ) mUB + j.1, by have hj := j.2; omega⟩).2
      simpa [← Finset.sum_mul, ← Nat.cast_sum, sum_sub_gamma_eq_totalSamples_sub_gammaSum,
        Nat.cast_sub (gammaSum_le_totalSamples m mUB)] using h1
    have hcoeff : 0 ≤ 1 / (kbarIdeal m mUB * (mUB : ℝ)) - 1 / (totalSamples m : ℝ) := by
      rw [kbarIdeal_mul m hmUB, sub_nonneg]; exact one_div_le_one_div_of_le hgam_pos hgam_le
    have hterm1 : (1 / (kbarIdeal m mUB * (mUB : ℝ)) - 1 / (totalSamples m : ℝ)) * A ≤
        U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) :=
      (mul_le_mul_of_nonneg_left hAU hcoeff).trans_eq
        (by rw [kbarIdeal_mul m hmUB]; field_simp [hgam_pos.ne', htot_pos.ne'])
    have hterm2 : (1 / (totalSamples m : ℝ)) * B ≤
        U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) :=
      (mul_le_mul_of_nonneg_left hBU (one_div_nonneg.mpr htot_pos.le)).trans_eq
        (by field_simp [htot_pos.ne'])
    have ht1 := mul_nonneg hcoeff hA0
    have ht2 := mul_nonneg (one_div_nonneg.mpr htot_pos.le) hB0
    rw [abs_le]; constructor <;> linarith
  · rw [← E1_extremalClampedDB_eq hL hm hU hmUB]
    exact E1_le_E1Worst hL hm (inBoundedRange_extremalClampedDB m hU mUB) hmUB

/-- Intermediate two-branch maximum formula for the worst-case clipping error. -/
theorem E1Worst_eq_max_interminimax {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (hU : 0 ≤ U) {mUB : ℕ} (hmUB : 0 < mUB) :
    E1Worst U m mUB =
      max ((U / (kbarIdeal m mUB * (mUB : ℝ)) - U / (totalSamples m : ℝ)) * (gammaSum m mUB : ℝ))
        ((U / (totalSamples m : ℝ)) * ∑ ℓ : Fin L, max (0 : ℝ) ((m ℓ : ℝ) - (mUB : ℝ))) := by
  have hgam_pos : (0 : ℝ) < gammaSum m mUB := Nat.cast_pos.mpr (gammaSum_pos hL hm hmUB)
  have htot_pos : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have h1 : (U / (kbarIdeal m mUB * (mUB : ℝ)) - U / (totalSamples m : ℝ)) *
      (gammaSum m mUB : ℝ) = U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) := by
    rw [kbarIdeal_mul m hmUB]; field_simp [hgam_pos.ne', htot_pos.ne']
  have h2 : (U / (totalSamples m : ℝ)) * ∑ ℓ : Fin L, max (0 : ℝ) ((m ℓ : ℝ) - (mUB : ℝ)) =
      U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) := by
    rw [sum_posPart_sub_eq_totalSamples_sub_gammaSum]; field_simp [htot_pos.ne']
  rw [h1, h2, max_self, E1Worst_eq hL hm hU hmUB]

/-- Closed-form expression for the worst-case total error `E^{(ε)}(mUB)`. -/
theorem EEpsWorst_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) (ε : ℝ) {mUB : ℕ} (hmUB : 0 < mUB) :
    EEpsWorst U m ε mUB =
      U * (1 - (gammaSum m mUB : ℝ) / (totalSamples m : ℝ)) +
        U * (mUB : ℝ) / (ε * (gammaSum m mUB : ℝ)) := by
  rw [EEpsWorst_def, E1Worst_eq hL hm hU hmUB, E2Eps_def]

end WorstCaseClippingError

section MinimaxCharacterization

/-- Nonemptiness of the integer threshold interval `[m_⋆, m^★]`. -/
lemma nonempty_Icc_min_max {L : ℕ} (m : Fin L → ℕ) :
    (Finset.Icc (minUserSamples m) (maxUserSamples m)).Nonempty :=
  Finset.nonempty_Icc.mpr (minUserSamples_le_maxUserSamples m)

private lemma finset_min'_Icc_eq_sInf {L : ℕ} (m : Fin L → ℕ) (f : ℕ → ℝ) :
    ((Finset.Icc (minUserSamples m) (maxUserSamples m)).image f).min'
        ((nonempty_Icc_min_max m).image f) =
      sInf (f '' Set.Icc (minUserSamples m) (maxUserSamples m)) := by
  rcases Finset.mem_image.mp (Finset.min'_mem _ ((nonempty_Icc_min_max m).image f)) with
    ⟨k, hk, hkeq⟩
  rw [Finset.mem_Icc] at hk
  have hle : ∀ j ∈ Set.Icc (minUserSamples m) (maxUserSamples m),
      ((Finset.Icc (minUserSamples m) (maxUserSamples m)).image f).min'
        ((nonempty_Icc_min_max m).image f) ≤ f j := fun j hj ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hj))
  refine le_antisymm (le_csInf ⟨f k, k, hk, rfl⟩ fun _ ⟨j, hj, hy⟩ ↦ hy ▸ hle j hj) ?_
  rw [← hkeq]; exact csInf_le ⟨_, fun _ ⟨j, hj, hy⟩ ↦ hy ▸ hle j hj⟩ ⟨k, hk, rfl⟩

/-- Minimax optimal worst-case total error `E^{(ε)} = min_{m_⋆ ≤ m ≤ m^★} E^{(ε)}(m)`. -/
noncomputable def EEpsMin {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) : ℝ :=
  ((Finset.Icc (minUserSamples m) (maxUserSamples m)).image (EEpsWorst U m ε)).min'
    ((nonempty_Icc_min_max m).image _)

/-- Any threshold `k ∈ [m_⋆, m^★]` has worst-case error at least `EEpsMin`. -/
lemma EEpsMin_le {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) {k : ℕ}
    (hk1 : minUserSamples m ≤ k) (hk2 : k ≤ maxUserSamples m) :
    EEpsMin U m ε ≤ EEpsWorst U m ε k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))

/-- Lower bound characterization of `EEpsMin`. -/
lemma le_EEpsMin {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) {r : ℝ}
    (hr : ∀ k : ℕ, minUserSamples m ≤ k → k ≤ maxUserSamples m → r ≤ EEpsWorst U m ε k) :
    r ≤ EEpsMin U m ε := by
  rw [EEpsMin]; refine Finset.le_min' _ _ _ fun _ hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
  exact hr k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2

/-- Attainment of `EEpsMin` at some threshold `k ∈ [m_⋆, m^★]`. -/
lemma exists_eq_EEpsMin {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) :
    ∃ k : ℕ, minUserSamples m ≤ k ∧ k ≤ maxUserSamples m ∧ EEpsWorst U m ε k = EEpsMin U m ε := by
  rcases Finset.mem_image.mp (Finset.min'_mem
    ((Finset.Icc (minUserSamples m) (maxUserSamples m)).image (EEpsWorst U m ε))
    ((nonempty_Icc_min_max m).image _)) with ⟨k, hk, hkeq⟩
  exact ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, hkeq⟩

/-- Infimum formulation of `EEpsMin` on `Set.Icc`. -/
lemma EEpsMin_eq_sInf {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) :
    EEpsMin U m ε =
      sInf ((EEpsWorst U m ε) '' Set.Icc (minUserSamples m) (maxUserSamples m)) :=
  finset_min'_Icc_eq_sInf m (EEpsWorst U m ε)

/-- Closed-form expression for the minimax worst-case total error `E^{(ε)}`. -/
theorem EEpsMin_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) (ε : ℝ) :
    EEpsMin U m ε =
      sInf ((fun k : ℕ ↦ U * (1 - (gammaSum m k : ℝ) / (totalSamples m : ℝ)) +
          U * (k : ℝ) / (ε * (gammaSum m k : ℝ))) ''
        Set.Icc (minUserSamples m) (maxUserSamples m)) := by
  rw [EEpsMin_eq_sInf]
  congr 1; ext r; constructor <;> rintro ⟨k, hk, rfl⟩
  · exact ⟨k, hk, (EEpsWorst_eq hL hm hU ε (lt_of_lt_of_le (minUserSamples_pos hL hm) hk.1)).symm⟩
  · exact ⟨k, hk, EEpsWorst_eq hL hm hU ε (lt_of_lt_of_le (minUserSamples_pos hL hm) hk.1)⟩

/-- The set of minimizers of `EEpsWorst` on `[m_⋆, m^★]` is nonempty. -/
lemma minimizers_nonempty {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) :
    ((Finset.Icc (minUserSamples m) (maxUserSamples m)).filter
      fun k ↦ EEpsWorst U m ε k = EEpsMin U m ε).Nonempty := by
  obtain ⟨k, hk1, hk2, hkeq⟩ := exists_eq_EEpsMin U m ε
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hkeq⟩⟩

/-- Smallest minimax-optimal clipping threshold `m^{(ε)} ∈ [m_⋆, m^★]` minimizing
`E^{(ε)}(m)`. -/
noncomputable def mEps {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) : ℕ :=
  ((Finset.Icc (minUserSamples m) (maxUserSamples m)).filter
    fun k ↦ EEpsWorst U m ε k = EEpsMin U m ε).min' (minimizers_nonempty U m ε)

/-- Lower bound `m_⋆ ≤ m^{(ε)}`. -/
lemma minUserSamples_le_mEps {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) :
    minUserSamples m ≤ mEps U m ε :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ (minimizers_nonempty U m ε))).1).1

/-- Upper bound `m^{(ε)} ≤ m^★`. -/
lemma mEps_le_maxUserSamples {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) :
    mEps U m ε ≤ maxUserSamples m :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ (minimizers_nonempty U m ε))).1).2

/-- Positivity `0 < m^{(ε)}` when `0 < L` and all `0 < m ℓ`. -/
lemma mEps_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) (U ε : ℝ) :
    0 < mEps U m ε :=
  lt_of_lt_of_le (minUserSamples_pos hL hm) (minUserSamples_le_mEps U m ε)

/-- Optimality identity `E^{(ε)}(m^{(ε)}) = E^{(ε)}`. -/
lemma EEpsWorst_mEps_eq {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) :
    EEpsWorst U m ε (mEps U m ε) = EEpsMin U m ε :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (minimizers_nonempty U m ε))).2

/-- Strict suboptimality of thresholds below the smallest minimizer `m^{(ε)}`. -/
lemma EEpsMin_lt_of_lt_mEps {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) {k : ℕ}
    (hk1 : minUserSamples m ≤ k) (hklt : k < mEps U m ε) :
    EEpsMin U m ε < EEpsWorst U m ε k := by
  have hk2 : k ≤ maxUserSamples m := hklt.le.trans (mEps_le_maxUserSamples U m ε)
  refine lt_of_le_of_ne (EEpsMin_le U m ε hk1 hk2) fun heq ↦ ?_
  have hmem : k ∈ (Finset.Icc (minUserSamples m) (maxUserSamples m)).filter
      fun j ↦ EEpsWorst U m ε j = EEpsMin U m ε :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, heq.symm⟩
  exact not_lt_of_ge (Finset.min'_le _ _ hmem) hklt

private lemma mEps_zero {L : ℕ} (m : Fin L → ℕ) (ε : ℝ) :
    mEps (0 : ℝ) m ε = minUserSamples m := by
  have hconst : ∀ k, EEpsWorst (0 : ℝ) m ε k = 0 := fun k ↦ by
    rw [EEpsWorst_def, E2Eps_def, zero_mul, zero_div, add_zero]
    refine le_antisymm (E1Worst_le 0 k le_rfl fun D hD ↦ ?_) (Real.sSup_nonneg ?_)
    · have hz : ∀ ℓ j, D ℓ j = 0 := fun ℓ j ↦
        le_antisymm ((inBoundedRange_iff 0 D).mp hD ℓ j).2 ((inBoundedRange_iff 0 D).mp hD ℓ j).1
      simp [E1_def, fArrIdeal_def, sampleAverage_def, hz]
    · rintro r ⟨D, _, rfl⟩; exact abs_nonneg _
  refine le_antisymm (Finset.min'_le _ _ ?_) (minUserSamples_le_mEps 0 m ε)
  obtain ⟨k, _, _, hk⟩ := exists_eq_EEpsMin (0 : ℝ) m ε
  rw [hconst] at hk
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, minUserSamples_le_maxUserSamples m⟩, by rw [hconst, ← hk]⟩

/-- Uniqueness criterion for the smallest minimizer `m^{(ε)}`. -/
lemma mEps_eq_of_bounds {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ) {k : ℕ}
    (hk1 : minUserSamples m ≤ k) (hk2 : k ≤ maxUserSamples m)
    (hlt : ∀ j : ℕ, minUserSamples m ≤ j → j < k → EEpsWorst U m ε k < EEpsWorst U m ε j)
    (hle : ∀ j : ℕ, k ≤ j → j ≤ maxUserSamples m → EEpsWorst U m ε k ≤ EEpsWorst U m ε j) :
    mEps U m ε = k := by
  have hmin_eq : EEpsMin U m ε = EEpsWorst U m ε k := le_antisymm (EEpsMin_le U m ε hk1 hk2)
    (le_EEpsMin U m ε fun j hj1 hj2 ↦
      if hjk : j < k then (hlt j hj1 hjk).le else hle j (Nat.le_of_not_lt hjk) hj2)
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hk1, hk2⟩, hmin_eq.symm⟩)) ?_
  rw [mEps]; refine Finset.le_min' _ _ _ fun j hj ↦ ?_
  rcases Finset.mem_filter.mp hj with ⟨hIcc, hjeq⟩
  by_contra hnot; push Not at hnot
  exact (hlt j (Finset.mem_Icc.mp hIcc).1 hnot).ne' (hjeq.trans hmin_eq)

/-- Strictly increasing `EEpsWorst` on `[m_⋆, m^★]` forces `m^{(ε)} = m_⋆`. -/
lemma mEps_eq_minUserSamples_of_strictMono {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ)
    (hmono : ∀ k : ℕ, minUserSamples m ≤ k → k < maxUserSamples m →
      EEpsWorst U m ε k < EEpsWorst U m ε (k + 1)) :
    mEps U m ε = minUserSamples m := by
  refine mEps_eq_of_bounds U m ε le_rfl (minUserSamples_le_maxUserSamples m)
    (fun j hj1 hj2 ↦ by omega) (fun j hj1 hj2 ↦ ?_)
  induction j, hj1 using Nat.le_induction with
  | base => exact le_rfl
  | succ j hle ih => exact (ih (Nat.le_of_succ_le hj2)).trans (hmono j hle hj2).le

/-- Strictly decreasing `EEpsWorst` on `[m_⋆, m^★]` forces `m^{(ε)} = m^★`. -/
lemma mEps_eq_maxUserSamples_of_strictAnti {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε : ℝ)
    (hanti : ∀ k : ℕ, minUserSamples m ≤ k → k < maxUserSamples m →
      EEpsWorst U m ε (k + 1) < EEpsWorst U m ε k) :
    mEps U m ε = maxUserSamples m := by
  refine mEps_eq_of_bounds U m ε (minUserSamples_le_maxUserSamples m) le_rfl
    (fun j hj1 hj2 ↦ ?_) (fun j hj1 hj2 ↦ by rw [le_antisymm hj1 hj2])
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hj2
  have hstep : ∀ n : ℕ, j + n ≤ maxUserSamples m →
      EEpsWorst U m ε (j + n) ≤ EEpsWorst U m ε j := fun n hn ↦ by
    induction n with
    | zero => simp
    | succ n ih => exact (hanti (j + n) (by omega) (by omega)).le.trans (ih (by omega))
  rw [hd]; exact (hanti (j + d) (by omega) (by omega)).trans_le (hstep d (by omega))

/-- Best achievable error `min_{m_⋆ ≤ m ≤ m^★} E^{(ε)}(D, m)` for a fixed database `D`. -/
noncomputable def EEpsBestFor {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (D : UserDatabase m)
    (ε : ℝ) : ℝ :=
  ((Finset.Icc (minUserSamples m) (maxUserSamples m)).image (EEps U D ε)).min'
    ((nonempty_Icc_min_max m).image _)

/-- Any threshold `k ∈ [m_⋆, m^★]` bounds `EEpsBestFor` from above. -/
lemma EEpsBestFor_le {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (D : UserDatabase m) (ε : ℝ) {k : ℕ}
    (hk1 : minUserSamples m ≤ k) (hk2 : k ≤ maxUserSamples m) :
    EEpsBestFor U D ε ≤ EEps U D ε k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hk2⟩))

/-- Infimum formulation of `EEpsBestFor` on `Set.Icc`. -/
lemma EEpsBestFor_eq_sInf {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (D : UserDatabase m) (ε : ℝ) :
    EEpsBestFor U D ε =
      sInf ((EEps U D ε) '' Set.Icc (minUserSamples m) (maxUserSamples m)) :=
  finset_min'_Icc_eq_sInf m (EEps U D ε)

/-- Minimax inequality: for any bounded database `D`,
`min_m E^{(ε)}(D, m) ≤ sup_{D'} min_m E^{(ε)}(D', m) ≤ E^{(ε)}`. -/
theorem minimax_inequality {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) (ε : ℝ) {D : UserDatabase m} (hD : InBoundedRange U D) :
    EEpsBestFor U D ε ≤
        sSup { r : ℝ | ∃ D' : UserDatabase m, InBoundedRange U D' ∧ r = EEpsBestFor U D' ε } ∧
      sSup { r : ℝ | ∃ D' : UserDatabase m, InBoundedRange U D' ∧ r = EEpsBestFor U D' ε } ≤
        EEpsMin U m ε := by
  have hbound : ∀ ⦃D' : UserDatabase m⦄, InBoundedRange U D' →
      EEpsBestFor U D' ε ≤ EEpsMin U m ε := fun D' hD' ↦ calc
    EEpsBestFor U D' ε ≤ EEps U D' ε (mEps U m ε) :=
      EEpsBestFor_le U D' ε (minUserSamples_le_mEps U m ε) (mEps_le_maxUserSamples U m ε)
    _ ≤ EEpsWorst U m ε (mEps U m ε) :=
      EEps_le_EEpsWorst hL hm ε hD' (mEps_pos hL hm U ε)
    _ = EEpsMin U m ε := EEpsWorst_mEps_eq U m ε
  have hbdd : BddAbove { r : ℝ | ∃ D' : UserDatabase m, InBoundedRange U D' ∧
      r = EEpsBestFor U D' ε } := ⟨EEpsMin U m ε, fun r ⟨D', hD', hr⟩ ↦ hr ▸ hbound hD'⟩
  have hne : { r : ℝ | ∃ D' : UserDatabase m, InBoundedRange U D' ∧
      r = EEpsBestFor U D' ε }.Nonempty :=
    ⟨EEpsBestFor U (fun _ _ ↦ 0) ε, ⟨fun _ _ ↦ 0, inBoundedRange_zero m hU, rfl⟩⟩
  exact ⟨le_csSup hbdd ⟨D, hD, rfl⟩, csSup_le hne fun r ⟨D', hD', hr⟩ ↦ hr ▸ hbound hD'⟩

/-- Worst-case minimax upper bound on the best database-specific error `min_m E^{(ε)}(D, m)`. -/
theorem EEpsBestFor_le_EEpsMin {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) (ε : ℝ) {D : UserDatabase m} (hD : InBoundedRange U D) :
    EEpsBestFor U D ε ≤ EEpsMin U m ε :=
  (minimax_inequality hL hm hU ε hD).1.trans (minimax_inequality hL hm hU ε hD).2

end MinimaxCharacterization

section ConcavityAndSupport

/-- Real-valued extension of `∑ ℓ, min (m ℓ) x`. -/
noncomputable def gammaSumReal {L : ℕ} (m : Fin L → ℕ) (x : ℝ) : ℝ :=
  ∑ ℓ : Fin L, min (m ℓ : ℝ) x

/-- Unfolding formula for `gammaSumReal`. -/
lemma gammaSumReal_def {L : ℕ} (m : Fin L → ℕ) (x : ℝ) :
    gammaSumReal m x = ∑ ℓ : Fin L, min (m ℓ : ℝ) x := rfl

/-- Real-valued extension of `E_1^{\mathrm{worst}}`. -/
noncomputable def E1WorstReal {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (x : ℝ) : ℝ :=
  U * (1 - gammaSumReal m x / (totalSamples m : ℝ))

/-- Real-valued extension of `E_2^{(ε)}`. -/
noncomputable def E2EpsReal {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε x : ℝ) : ℝ :=
  U * x / (ε * gammaSumReal m x)

/-- Real-valued extension of `E^{(ε)}` on `ℝ`. -/
noncomputable def EEpsWorstReal {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε x : ℝ) : ℝ :=
  E1WorstReal U m x + E2EpsReal U m ε x

/-- Consistency of `EEpsWorstReal` with `EEpsWorst` on positive integers. -/
lemma EEpsWorstReal_natCast_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) (ε : ℝ) {k : ℕ} (hk : 0 < k) :
    EEpsWorstReal U m ε (k : ℝ) = EEpsWorst U m ε k := by
  have hgam : gammaSumReal m (k : ℝ) = (gammaSum m k : ℝ) := by
    rw [gammaSumReal, gammaSum_def, Nat.cast_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [Nat.cast_min]
  rw [EEpsWorstReal, E1WorstReal, E2EpsReal, hgam, EEpsWorst_eq hL hm hU ε hk]

/-- Affine representation of `gammaSumReal` on each sorted interval `[m_{t+1}, m_t]`. -/
lemma gammaSumReal_eq_on_sortedInterval {L : ℕ} (m : Fin L → ℕ) {t : ℕ} (ht : t + 1 < L) :
    let σ := orderPermDesc m
    let a : ℝ := (m (σ ⟨t + 1, ht⟩) : ℝ)
    let b : ℝ := (m (σ ⟨t, by omega⟩) : ℝ)
    let s₁ : ℝ := ∑ i : Fin L, if t + 1 ≤ (i : ℕ) then (m (σ i) : ℝ) else 0
    let s₂ : ℝ := ((t + 1 : ℕ) : ℝ)
    Set.EqOn (gammaSumReal m) (fun x ↦ s₁ + s₂ * x) (Set.Icc a b) := by
  intro σ a b s₁ s₂ x hx; rw [Set.mem_Icc] at hx; dsimp only
  rw [gammaSumReal, ← Equiv.sum_comp σ fun ℓ ↦ min (m ℓ : ℝ) x]
  have hcard : (Finset.univ.filter fun i : Fin L ↦ ¬ (t + 1 ≤ (i : ℕ))).card = t + 1 := by
    have heq : (Finset.univ.filter fun i : Fin L ↦ ¬ (t + 1 ≤ (i : ℕ))) =
        (Finset.range (t + 1)).attach.image
          (fun k ↦ ⟨k.1, (Finset.mem_range.mp k.2).trans ht⟩) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hi ↦ ⟨i.1, hi, Fin.ext rfl⟩, fun ⟨_, hk, h⟩ ↦ h ▸ hk⟩
    rw [heq, Finset.card_image_of_injective _ (fun u v h ↦ Subtype.ext (Fin.mk.inj h))]; simp
  have hsum_s2 : s₂ * x = ∑ i : Fin L, if t + 1 ≤ (i : ℕ) then (0 : ℝ) else x := by
    calc s₂ * x = ((Finset.univ.filter fun i : Fin L ↦ ¬ (t + 1 ≤ (i : ℕ))).card : ℝ) * x := by
          rw [hcard]
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin L ↦ ¬ (t + 1 ≤ (i : ℕ))), x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : t + 1 ≤ (i : ℕ) <;> simp [hi]
  rw [hsum_s2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : t + 1 ≤ (i : ℕ)
  · simp only [hi, ↓reduceIte, add_zero]
    exact min_eq_left ((Nat.cast_le.mpr
      (orderPermDesc_antitone m (Fin.mk_le_mk.mpr hi))).trans hx.1)
  · simp only [hi, ↓reduceIte, zero_add]
    exact min_eq_right (hx.2.trans (Nat.cast_le.mpr
      (orderPermDesc_antitone m (Fin.mk_le_mk.mpr (by omega)))))

private lemma concaveOn_linear_Icc (α β a b : ℝ) :
    ConcaveOn ℝ (Set.Icc a b) (fun x ↦ α + β * x) :=
  concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b)
    (Continuous.continuousOn (by fun_prop))
    (fun x _ ↦ by simpa using (((hasDerivAt_id' x).const_mul β).const_add α).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_const x β).hasDerivWithinAt) (fun _ _ ↦ le_rfl)

private lemma concaveOn_rational_Icc (c₀ c₁ c₂ a b : ℝ) (hc0 : 0 ≤ c₀) (hc1 : 0 < c₁)
    (hc2 : 0 < c₂) (ha : 0 < a) :
    ConcaveOn ℝ (Set.Icc a b) (fun x ↦ c₀ * x / (c₁ + c₂ * x)) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ c₀ * x / (c₁ + c₂ * x)) (Set.Icc a b) :=
    ContinuousOn.div (continuousOn_const.mul continuousOn_id)
      (Continuous.continuousOn (by fun_prop)) fun x hx ↦ ne_of_gt (by nlinarith [hx.1])
  refine concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun x ↦ c₀ * c₁ / (c₁ + c₂ * x) ^ 2)
    (f'' := fun x ↦ -2 * c₀ * c₁ * c₂ * (c₁ + c₂ * x) / (c₁ + c₂ * x) ^ 4)
    (convex_Icc a b) hcont ?_ ?_ ?_
  · intro x hx; rw [interior_Icc] at hx
    have hpos : 0 < c₁ + c₂ * x := by nlinarith [hx.1]
    convert (((hasDerivAt_id' x).const_mul c₀).fun_div
      (((hasDerivAt_id' x).const_mul c₂).const_add c₁) hpos.ne').hasDerivWithinAt using 1; ring
  · intro x hx; rw [interior_Icc] at hx
    have hpos : 0 < c₁ + c₂ * x := by nlinarith [hx.1]
    have hd : HasDerivAt (fun t : ℝ ↦ c₁ + c₂ * t) c₂ x := by
      simpa using ((hasDerivAt_id' x).const_mul c₂).const_add c₁
    have hdiv := (hasDerivAt_const x (c₀ * c₁)).fun_div (hd.fun_mul hd) (mul_pos hpos hpos).ne'
    have hfn : (fun t : ℝ ↦ c₀ * c₁ / ((c₁ + c₂ * t) * (c₁ + c₂ * t))) =
        (fun t : ℝ ↦ c₀ * c₁ / (c₁ + c₂ * t) ^ 2) := by ext t; rw [sq]
    rw [hfn] at hdiv; convert hdiv.hasDerivWithinAt using 1; ring
  · intro x hx; rw [interior_Icc] at hx
    have hpos : 0 < c₁ + c₂ * x := by nlinarith [hx.1]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hc0 (mul_pos hc1 hc2).le, hpos])
      (pow_nonneg hpos.le 4)

private lemma strictConcaveOn_rational_Icc (c₀ c₁ c₂ a b : ℝ) (hc0 : 0 < c₀) (hc1 : 0 < c₁)
    (hc2 : 0 < c₂) (ha : 0 < a) :
    StrictConcaveOn ℝ (Set.Icc a b) (fun x ↦ c₀ * x / (c₁ + c₂ * x)) := by
  let f : ℝ → ℝ := fun x ↦ c₀ * x / (c₁ + c₂ * x)
  let f' : ℝ → ℝ := fun x ↦ c₀ * c₁ / (c₁ + c₂ * x) ^ 2
  have hcont : ContinuousOn f (Set.Icc a b) :=
    ContinuousOn.div (continuousOn_const.mul continuousOn_id)
      (Continuous.continuousOn (by fun_prop)) fun x hx ↦ ne_of_gt (by nlinarith [hx.1])
  refine strictConcaveOn_of_deriv2_neg (convex_Icc a b) hcont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hpos : ∀ y ∈ Set.Ioo a b, 0 < c₁ + c₂ * y := fun y hy ↦ by nlinarith [hy.1]
  have hderiv1 : ∀ y ∈ Set.Ioo a b, HasDerivAt f (f' y) y := fun y hy ↦ by
    have hd := ((hasDerivAt_id' y).const_mul c₀).fun_div
      (((hasDerivAt_id' y).const_mul c₂).const_add c₁) (hpos y hy).ne'
    convert hd using 1; dsimp [f']; ring
  have heq : deriv f =ᶠ[nhds x] f' :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hderiv1 y hy).deriv
  have hd : HasDerivAt (fun t : ℝ ↦ c₁ + c₂ * t) c₂ x := by
    simpa using ((hasDerivAt_id' x).const_mul c₂).const_add c₁
  have hdiv := (hasDerivAt_const x (c₀ * c₁)).fun_div (hd.fun_mul hd)
    (mul_pos (hpos x hx) (hpos x hx)).ne'
  have hdiv' : HasDerivAt f' (-2 * c₀ * c₁ * c₂ * (c₁ + c₂ * x) / (c₁ + c₂ * x) ^ 4) x := by
    convert hdiv using 1; · ext t; dsimp [f']; rw [sq]
    · ring
  change deriv (deriv f) x < 0
  rw [heq.deriv_eq, hdiv'.deriv]
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hc0 (mul_pos hc1 hc2), hpos x hx])
    (pow_pos (hpos x hx) 4)

private lemma sorted_s1_pos {L : ℕ} (m : Fin L → ℕ) (hm : ∀ ℓ, 0 < m ℓ) {t : ℕ} (ht : t + 1 < L) :
    0 < ∑ i : Fin L, if t + 1 ≤ (i : ℕ) then (m (orderPermDesc m i) : ℝ) else 0 := by
  have hterm : (m (orderPermDesc m ⟨t + 1, ht⟩) : ℝ) ≤
      ∑ i : Fin L, if t + 1 ≤ (i : ℕ) then (m (orderPermDesc m i) : ℝ) else 0 :=
    (Finset.single_le_sum (f := fun i : Fin L ↦
      if t + 1 ≤ (i : ℕ) then (m (orderPermDesc m i) : ℝ) else 0)
      (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ ⟨t + 1, ht⟩)).trans_eq' (by simp)
  exact lt_of_lt_of_le (Nat.cast_pos.mpr (hm _)) hterm

private lemma EEpsWorstReal_eqOn_sorted {L : ℕ} (m : Fin L → ℕ) (U : ℝ) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht : t + 1 < L) (ht0 : 0 < ∑ i : Fin L,
      if t + 1 ≤ (i : ℕ) then (m (orderPermDesc m i) : ℝ) else 0) :
    let σ := orderPermDesc m
    let a : ℝ := (m (σ ⟨t + 1, ht⟩) : ℝ)
    let b : ℝ := (m (σ ⟨t, by omega⟩) : ℝ)
    let s₁ : ℝ := ∑ i : Fin L, if t + 1 ≤ (i : ℕ) then (m (σ i) : ℝ) else 0
    let s₂ : ℝ := ((t + 1 : ℕ) : ℝ)
    Set.EqOn ((fun x ↦ U * (1 - (s₁ + s₂ * x) / (totalSamples m : ℝ))) +
        (fun x ↦ (U / ε) * x / (s₁ + s₂ * x)))
      (EEpsWorstReal U m ε) (Set.Icc a b) := by
  intro σ a b s₁ s₂ x hx
  have hs2 : 0 < s₂ := by positivity
  have hden : s₁ + s₂ * x ≠ 0 := by
    have : 0 ≤ x := (Nat.cast_nonneg (m (σ ⟨t + 1, ht⟩))).trans hx.1
    nlinarith
  have hgam := gammaSumReal_eq_on_sortedInterval m ht hx
  dsimp only at hgam
  simp only [Pi.add_apply, EEpsWorstReal, E1WorstReal, E2EpsReal, hgam]
  dsimp only [σ, s₁, s₂] at hden ⊢
  field_simp [hε.ne', hden]

/-- Concavity of `E^{(ε)}` on each sorted interval `[m_{t+1}, m_t]`. -/
theorem EEpsWorstReal_concaveOn_sortedInterval {L : ℕ} {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) {t : ℕ} (ht : t + 1 < L) :
    let σ := orderPermDesc m
    let a : ℝ := (m (σ ⟨t + 1, ht⟩) : ℝ)
    let b : ℝ := (m (σ ⟨t, by omega⟩) : ℝ)
    ConcaveOn ℝ (Set.Icc a b) (EEpsWorstReal U m ε) := by
  intro σ a b
  let s₁ : ℝ := ∑ i : Fin L, if t + 1 ≤ (i : ℕ) then (m (σ i) : ℝ) else 0
  let s₂ : ℝ := ((t + 1 : ℕ) : ℝ)
  have hs1 := sorted_s1_pos m hm ht
  have hs2 : 0 < s₂ := by positivity
  have hc1 : ConcaveOn ℝ (Set.Icc a b) (fun x ↦ U * (1 - (s₁ + s₂ * x) / (totalSamples m : ℝ))) :=
    (concaveOn_linear_Icc (U * (1 - s₁ / (totalSamples m : ℝ)))
      (-U * s₂ / (totalSamples m : ℝ)) a b).congr fun x _ ↦ by ring
  have hc2 := concaveOn_rational_Icc (U / ε) s₁ s₂ a b
    (div_nonneg hU hε.le) hs1 hs2 (Nat.cast_pos.mpr (hm _))
  exact (hc1.add hc2).congr (EEpsWorstReal_eqOn_sorted m U hε ht hs1)

/-- Strict concavity of `E^{(ε)}` on each sorted interval `[m_{t+1}, m_t]` for `U > 0`. -/
theorem EEpsWorstReal_strictConcaveOn_sortedInterval {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {t : ℕ} (ht : t + 1 < L) :
    let σ := orderPermDesc m
    let a : ℝ := (m (σ ⟨t + 1, ht⟩) : ℝ)
    let b : ℝ := (m (σ ⟨t, by omega⟩) : ℝ)
    StrictConcaveOn ℝ (Set.Icc a b) (EEpsWorstReal U m ε) := by
  intro σ a b
  let s₁ : ℝ := ∑ i : Fin L, if t + 1 ≤ (i : ℕ) then (m (σ i) : ℝ) else 0
  let s₂ : ℝ := ((t + 1 : ℕ) : ℝ)
  have hs1 := sorted_s1_pos m hm ht
  have hs2 : 0 < s₂ := by positivity
  have hc1 : ConcaveOn ℝ (Set.Icc a b) (fun x ↦ U * (1 - (s₁ + s₂ * x) / (totalSamples m : ℝ))) :=
    (concaveOn_linear_Icc (U * (1 - s₁ / (totalSamples m : ℝ)))
      (-U * s₂ / (totalSamples m : ℝ)) a b).congr fun x _ ↦ by ring
  have hc2 := strictConcaveOn_rational_Icc (U / ε) s₁ s₂ a b
    (div_pos hU hε) hs1 hs2 (Nat.cast_pos.mpr (hm _))
  exact (hc1.add_strictConcaveOn hc2).congr (EEpsWorstReal_eqOn_sorted m U hε ht hs1)

private lemma exists_sorted_interval_of_not_mem_range {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ)
    {k : ℕ} (hk1 : minUserSamples m ≤ k) (hk2 : k ≤ maxUserSamples m) (hk_not : k ∉ Set.range m) :
    ∃ (t : ℕ) (ht : t + 1 < L),
      m (orderPermDesc m ⟨t + 1, ht⟩) < k ∧ k < m (orderPermDesc m ⟨t, by omega⟩) := by
  let σ := orderPermDesc m
  let S := Finset.univ.filter fun i : Fin L ↦ k < m (σ i)
  have hS_ne : S.Nonempty := by
    obtain ⟨ℓmax, hℓmax⟩ := exists_eq_maxUserSamples hL m
    refine ⟨σ.symm ℓmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp only [Equiv.apply_symm_apply, hℓmax]
    exact lt_of_le_of_ne hk2 fun h ↦ hk_not ⟨ℓmax, hℓmax.trans h.symm⟩
  have hnot_all : ¬ (∀ i : Fin L, k < m (σ i)) := by
    obtain ⟨ℓmin, hℓmin⟩ := exists_eq_minUserSamples hL m
    intro hall; have := hall (σ.symm ℓmin); simp only [Equiv.apply_symm_apply, hℓmin] at this; omega
  let imax : Fin L := S.max' hS_ne
  have himax_mem : k < m (σ imax) := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have himax_lt : (imax : ℕ) + 1 < L := by
    by_contra hge; apply hnot_all; intro i
    exact lt_of_lt_of_le himax_mem (orderPermDesc_antitone m
      (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ (lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hge)))))
  have hnext_le : m (σ ⟨(imax : ℕ) + 1, himax_lt⟩) ≤ k := by
    by_contra hgt; push Not at hgt
    have hle := Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
    change (imax : ℕ) + 1 ≤ (imax : ℕ) at hle; omega
  exact ⟨(imax : ℕ), himax_lt,
    lt_of_le_of_ne hnext_le fun h ↦ hk_not ⟨σ ⟨(imax : ℕ) + 1, himax_lt⟩, h⟩, himax_mem⟩

/-- The smallest minimax-optimal threshold satisfies `m^{(ε)} ∈ {m_1, …, m_L}`. -/
theorem mEps_mem_range {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) {ε : ℝ} (hε : 0 < ε) : mEps U m ε ∈ Set.range m := by
  rcases eq_or_lt_of_le hU with rfl | hU_pos
  · obtain ⟨ℓ, hℓ⟩ := exists_eq_minUserSamples hL m
    exact ⟨ℓ, hℓ.trans (mEps_zero m ε).symm⟩
  · by_contra hnot
    obtain ⟨t, ht, hlt1, hlt2⟩ := exists_sorted_interval_of_not_mem_range hL m
      (minUserSamples_le_mEps U m ε) (mEps_le_maxUserSamples U m ε) hnot
    let σ := orderPermDesc m
    let aNat := m (σ ⟨t + 1, ht⟩); let bNat := m (σ ⟨t, by omega⟩)
    let a : ℝ := (aNat : ℝ); let b : ℝ := (bNat : ℝ); let x : ℝ := (mEps U m ε : ℝ)
    have hba_pos : 0 < b - a := by linarith [Nat.cast_lt (α := ℝ).mpr (hlt1.trans hlt2)]
    have hw1 : 0 < (b - x) / (b - a) :=
      div_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt2)) hba_pos
    have hw2 : 0 < (x - a) / (b - a) :=
      div_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt1)) hba_pos
    have hw_sum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by field_simp [hba_pos.ne']; ring
    have hstrict := (EEpsWorstReal_strictConcaveOn_sortedInterval hm hU_pos hε ht).2
      (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
      (by linarith) hw1 hw2 hw_sum
    have hcomb : ((b - x) / (b - a)) • a + ((x - a) / (b - a)) • b = x := by
      simp only [smul_eq_mul]; field_simp [hba_pos.ne']; ring
    rw [hcomb, EEpsWorstReal_natCast_eq hL hm hU ε (hm _),
      EEpsWorstReal_natCast_eq hL hm hU ε (hm _),
      EEpsWorstReal_natCast_eq hL hm hU ε (mEps_pos hL hm U ε), EEpsWorst_mEps_eq] at hstrict
    have hle_a := EEpsMin_le U m ε (minUserSamples_le m (σ ⟨t + 1, ht⟩)) (le_maxUserSamples m _)
    have hle_b := EEpsMin_le U m ε (minUserSamples_le m (σ ⟨t, by omega⟩)) (le_maxUserSamples m _)
    have hmin_le : EEpsMin U m ε ≤ ((b - x) / (b - a)) • EEpsWorst U m ε aNat +
        ((x - a) / (b - a)) • EEpsWorst U m ε bNat := by
      simp only [smul_eq_mul]
      calc EEpsMin U m ε = ((b - x) / (b - a)) * EEpsMin U m ε +
            ((x - a) / (b - a)) * EEpsMin U m ε := by rw [← add_mul, hw_sum, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hle_a hw1.le)
            (mul_le_mul_of_nonneg_left hle_b hw2.le)
    linarith

/-- Existence of a minimax minimizer inside `{m ℓ | ℓ : Fin L}`. -/
theorem exists_minimizer_mem_range {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (hU : 0 ≤ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ k ∈ Set.range m, minUserSamples m ≤ k ∧ k ≤ maxUserSamples m ∧
      EEpsWorst U m ε k = EEpsMin U m ε :=
  ⟨mEps U m ε, mEps_mem_range hL hm hU hε, minUserSamples_le_mEps U m ε,
    mEps_le_maxUserSamples U m ε, EEpsWorst_mEps_eq U m ε⟩

end ConcavityAndSupport

section MonotonicityAndBoundaryRegimes

/-- Auxiliary gap `g(k) = U k (ε₂ - ε₁) / (ε₁ ε₂ ∑ ℓ, min (m ℓ) k)`. -/
noncomputable def minimaxScaleGap {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (ε₁ ε₂ : ℝ) (k : ℕ) : ℝ :=
  U * (k : ℝ) * (ε₂ - ε₁) / (ε₁ * ε₂ * (gammaSum m k : ℝ))

/-- Difference identity `E^{(ε₂)}(k) = E^{(ε₁)}(k) - g(k)` for `k > 0`. -/
lemma EEpsWorst_sub_minimaxScaleGap {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (hU : 0 ≤ U) {ε₁ ε₂ : ℝ} (hε1 : 0 < ε₁) (hε2 : 0 < ε₂) {k : ℕ} (hk : 0 < k) :
    EEpsWorst U m ε₂ k = EEpsWorst U m ε₁ k - minimaxScaleGap U m ε₁ ε₂ k := by
  have hgam_ne : (gammaSum m k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (gammaSum_pos hL hm hk)).ne'
  rw [EEpsWorst_eq hL hm hU ε₂ hk, EEpsWorst_eq hL hm hU ε₁ hk, minimaxScaleGap]
  field_simp [hε1.ne', hε2.ne', hgam_ne]; ring

private lemma gammaSum_div_strictAnti_Icc {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {k₁ k₂ : ℕ} (hk1 : minUserSamples m ≤ k₁) (hlt : k₁ < k₂) :
    (gammaSum m k₂ : ℝ) / (k₂ : ℝ) < (gammaSum m k₁ : ℝ) / (k₁ : ℝ) := by
  have hk1_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (lt_of_lt_of_le (minUserSamples_pos hL hm) hk1)
  have hk2_pos : (0 : ℝ) < k₂ :=
    Nat.cast_pos.mpr (lt_trans (lt_of_lt_of_le (minUserSamples_pos hL hm) hk1) hlt)
  have hterm : ∀ ℓ : Fin L,
      (gamma (m ℓ) k₂ : ℝ) / (k₂ : ℝ) ≤ (gamma (m ℓ) k₁ : ℝ) / (k₁ : ℝ) := fun ℓ ↦ by
    rw [gamma_def, gamma_def]
    by_cases h1 : m ℓ ≤ k₁
    · rw [min_eq_left (h1.trans hlt.le), min_eq_left h1]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk1_pos (Nat.cast_le.mpr hlt.le)
    · push Not at h1; rw [min_eq_right h1.le, div_self hk1_pos.ne']
      by_cases h2 : m ℓ ≤ k₂
      · rw [min_eq_left h2]; exact (div_le_one hk2_pos).mpr (Nat.cast_le.mpr h2)
      · push Not at h2; rw [min_eq_right h2.le, div_self hk2_pos.ne']
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_minUserSamples hL m
  have hstrict0 : (gamma (m ℓ₀) k₂ : ℝ) / (k₂ : ℝ) < (gamma (m ℓ₀) k₁ : ℝ) / (k₁ : ℝ) := by
    have hm0_le1 : m ℓ₀ ≤ k₁ := hℓ₀ ▸ hk1
    rw [gamma_def, min_eq_left (hm0_le1.trans hlt.le), gamma_def, min_eq_left hm0_le1]
    exact div_lt_div_of_pos_left (Nat.cast_pos.mpr (hm ℓ₀)) hk1_pos (Nat.cast_lt.mpr hlt)
  rw [gammaSum_def, gammaSum_def, Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_lt_sum (fun ℓ _ ↦ hterm ℓ) ⟨ℓ₀, Finset.mem_univ _, hstrict0⟩

/-- Strict monotonicity of `minimaxScaleGap` on `[m_⋆, ∞)` when `0 < U` and `ε₁ < ε₂`. -/
lemma minimaxScaleGap_strictMono_Icc {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U ε₁ ε₂ : ℝ} (hU : 0 < U) (hε1 : 0 < ε₁) (hε12 : ε₁ < ε₂) {k₁ k₂ : ℕ}
    (hk1 : minUserSamples m ≤ k₁) (hlt : k₁ < k₂) :
    minimaxScaleGap U m ε₁ ε₂ k₁ < minimaxScaleGap U m ε₁ ε₂ k₂ := by
  have hk1_nat := lt_of_lt_of_le (minUserSamples_pos hL hm) hk1
  have hk1_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk1_nat
  have hk2_pos : (0 : ℝ) < k₂ := Nat.cast_pos.mpr (lt_trans hk1_nat hlt)
  have hg1_pos : (0 : ℝ) < gammaSum m k₁ := Nat.cast_pos.mpr (gammaSum_pos hL hm hk1_nat)
  have hg2_pos : (0 : ℝ) < gammaSum m k₂ :=
    Nat.cast_pos.mpr (gammaSum_pos hL hm (lt_trans hk1_nat hlt))
  have hconst : 0 < U * (ε₂ - ε₁) / (ε₁ * ε₂) :=
    div_pos (mul_pos hU (sub_pos.mpr hε12)) (mul_pos hε1 (lt_trans hε1 hε12))
  have hrw : ∀ {k : ℕ}, (0 : ℝ) < k → (0 : ℝ) < gammaSum m k →
      minimaxScaleGap U m ε₁ ε₂ k =
        (U * (ε₂ - ε₁) / (ε₁ * ε₂)) / ((gammaSum m k : ℝ) / (k : ℝ)) := fun hk hg ↦ by
    rw [minimaxScaleGap]; field_simp [hε1.ne', (lt_trans hε1 hε12).ne', hg.ne', hk.ne']
  rw [hrw hk1_pos hg1_pos, hrw hk2_pos hg2_pos]
  exact div_lt_div_of_pos_left hconst (div_pos hg2_pos hk2_pos)
    (gammaSum_div_strictAnti_Icc hL hm hk1 hlt)

/-- The minimax-optimal threshold `m^{(ε)}` is non-decreasing in `ε`. -/
theorem mEps_mono {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) {ε₁ ε₂ : ℝ} (hε1 : 0 < ε₁) (hε12 : ε₁ ≤ ε₂) :
    mEps U m ε₁ ≤ mEps U m ε₂ := by
  rcases eq_or_lt_of_le hε12 with rfl | hε_lt
  · exact le_rfl
  · rcases eq_or_lt_of_le hU with rfl | hU_pos
    · rw [mEps_zero, mEps_zero]
    · by_contra hnot; push Not at hnot
      have hε2 : 0 < ε₂ := lt_trans hε1 hε_lt
      have hk1 : minUserSamples m ≤ mEps U m ε₂ := minUserSamples_le_mEps U m ε₂
      have hE1 : EEpsWorst U m ε₁ (mEps U m ε₁) < EEpsWorst U m ε₁ (mEps U m ε₂) := by
        rw [EEpsWorst_mEps_eq]; exact EEpsMin_lt_of_lt_mEps U m ε₁ hk1 hnot
      have hg := minimaxScaleGap_strictMono_Icc hL hm hU_pos hε1 hε_lt hk1 hnot
      have hdiff1 := EEpsWorst_sub_minimaxScaleGap hL hm hU hε1 hε2 (mEps_pos hL hm U ε₁)
      have hdiff2 := EEpsWorst_sub_minimaxScaleGap hL hm hU hε1 hε2 (mEps_pos hL hm U ε₂)
      have hE2_le : EEpsWorst U m ε₂ (mEps U m ε₂) ≤ EEpsWorst U m ε₂ (mEps U m ε₁) := by
        rw [EEpsWorst_mEps_eq]
        exact EEpsMin_le U m ε₂ (minUserSamples_le_mEps U m ε₁) (mEps_le_maxUserSamples U m ε₁)
      linarith

/-- Lower threshold `ε_min = m_⋆ / (L ∑ ℓ, m_ℓ)` below which `m^{(ε)} = m_⋆`. -/
noncomputable def epsMin {L : ℕ} (m : Fin L → ℕ) : ℝ :=
  (minUserSamples m : ℝ) / ((L : ℝ) * (totalSamples m : ℝ))

/-- Unfolding formula for `epsMin`. -/
lemma epsMin_def {L : ℕ} (m : Fin L → ℕ) :
    epsMin m = (minUserSamples m : ℝ) / ((L : ℝ) * (totalSamples m : ℝ)) := rfl

/-- Upper threshold `ε_max = (∑ ℓ, m_ℓ / (L m_⋆)) ^ 2` above which `m^{(ε)} = m^★`. -/
noncomputable def epsMax {L : ℕ} (m : Fin L → ℕ) : ℝ :=
  ((totalSamples m : ℝ) / ((L : ℝ) * (minUserSamples m : ℝ))) ^ 2

/-- Unfolding formula for `epsMax`. -/
lemma epsMax_def {L : ℕ} (m : Fin L → ℕ) :
    epsMax m = ((totalSamples m : ℝ) / ((L : ℝ) * (minUserSamples m : ℝ))) ^ 2 := rfl

/-- Positivity of `ε_min`. -/
lemma epsMin_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) : 0 < epsMin m :=
  div_pos (Nat.cast_pos.mpr (minUserSamples_pos hL hm))
    (mul_pos (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr (totalSamples_pos hL hm)))

/-- Positivity of `ε_max`. -/
lemma epsMax_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) : 0 < epsMax m :=
  sq_pos_of_pos (div_pos (Nat.cast_pos.mpr (totalSamples_pos hL hm))
    (mul_pos (Nat.cast_pos.mpr hL) (Nat.cast_pos.mpr (minUserSamples_pos hL hm))))

/-- Ordering `ε_min ≤ ε_max`. -/
lemma epsMin_le_epsMax {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    epsMin m ≤ epsMax m := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hm_pos : (0 : ℝ) < minUserSamples m := Nat.cast_pos.mpr (minUserSamples_pos hL hm)
  have htot_pos : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hLm_le : (L : ℝ) * (minUserSamples m : ℝ) ≤ totalSamples m := by
    have h1 : L * minUserSamples m ≤ totalSamples m := by
      rw [totalSamples_def]
      exact (Finset.sum_le_sum fun ℓ _ ↦ minUserSamples_le m ℓ).trans_eq' (by simp)
    exact_mod_cast h1
  have hmin_le1 : epsMin m ≤ 1 := by
    rw [epsMin, div_le_one (mul_pos hL_pos htot_pos)]
    nlinarith [show (1 : ℝ) ≤ L from Nat.one_le_cast.mpr hL]
  have hmax_ge1 : 1 ≤ epsMax m := by
    rw [epsMax, one_le_sq_iff_one_le_abs, abs_of_pos (div_pos htot_pos (mul_pos hL_pos hm_pos)),
      one_le_div (mul_pos hL_pos hm_pos)]
    exact hLm_le
  exact hmin_le1.trans hmax_ge1

/-- Incremental noise difference `α^{(ε)}(k) = (k+1)/(ε γ_{k+1}) - k/(ε γ_k)`. -/
noncomputable def alphaEps {L : ℕ} (m : Fin L → ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) / (ε * (gammaSum m (k + 1) : ℝ)) - (k : ℝ) / (ε * (gammaSum m k : ℝ))

/-- Incremental clipping reduction `β(k) = (γ_{k+1} - γ_k) / ∑ ℓ, m_ℓ`. -/
noncomputable def betaClip {L : ℕ} (m : Fin L → ℕ) (k : ℕ) : ℝ :=
  ((gammaSum m (k + 1) : ℝ) - (gammaSum m k : ℝ)) / (totalSamples m : ℝ)

/-- Unit step difference `E^{(ε)}(k+1) - E^{(ε)}(k) = U · (α^{(ε)}(k) - β(k))`. -/
lemma EEpsWorst_succ_sub {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (hU : 0 ≤ U) (ε : ℝ) {k : ℕ} (hk : 0 < k) :
    EEpsWorst U m ε (k + 1) - EEpsWorst U m ε k = U * (alphaEps m ε k - betaClip m k) := by
  rw [EEpsWorst_eq hL hm hU ε (Nat.succ_pos k), EEpsWorst_eq hL hm hU ε hk, alphaEps, betaClip]
  ring

/-- Expression `β(k) = |{ℓ | k < m_ℓ}| / ∑ m_ℓ`. -/
lemma betaClip_eq_card_div {L : ℕ} (m : Fin L → ℕ) (k : ℕ) :
    betaClip m k =
      ((Finset.univ.filter fun ℓ : Fin L ↦ k < m ℓ).card : ℝ) / (totalSamples m : ℝ) := by
  rw [betaClip, gammaSum_succ m k, Nat.cast_add, add_sub_cancel_left]

/-- Expression `α^{(ε)}(k) = (∑_{m_ℓ ≤ k} m_ℓ) / (ε γ_{k+1} γ_k)`. -/
lemma alphaEps_eq_compl_sum {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) :
    alphaEps m ε k =
      (∑ ℓ ∈ Finset.univ.filter fun ℓ : Fin L ↦ m ℓ ≤ k, (m ℓ : ℝ)) /
        (ε * (gammaSum m (k + 1) : ℝ) * (gammaSum m k : ℝ)) := by
  have hg1_pos : (0 : ℝ) < gammaSum m k := Nat.cast_pos.mpr (gammaSum_pos hL hm hk)
  have hg2_pos : (0 : ℝ) < gammaSum m (k + 1) :=
    Nat.cast_pos.mpr (gammaSum_pos hL hm (Nat.succ_pos k))
  have hpart : (gammaSum m k : ℝ) =
      (Finset.univ.filter fun ℓ : Fin L ↦ k < m ℓ).card * (k : ℝ) +
        ∑ ℓ ∈ Finset.univ.filter fun ℓ : Fin L ↦ m ℓ ≤ k, (m ℓ : ℝ) := by
    rw [gammaSum_def, Nat.cast_sum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L)))
      (p := fun ℓ ↦ k < m ℓ) (f := fun ℓ ↦ ((min (m ℓ) k : ℕ) : ℝ))).symm
    have hfilt : (Finset.univ.filter fun ℓ : Fin L ↦ ¬ (k < m ℓ)) =
        Finset.univ.filter fun ℓ : Fin L ↦ m ℓ ≤ k := by ext ℓ; simp [not_lt]
    rw [hsplit, hfilt]; congr 1
    · rw [Finset.sum_congr rfl (fun ℓ hℓ ↦ by rw [min_eq_right (Finset.mem_filter.mp hℓ).2.le]),
        Finset.sum_const, nsmul_eq_mul]
    · exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [min_eq_left (Finset.mem_filter.mp hℓ).2]
  have hsum_compl : (gammaSum m k : ℝ) -
      (k : ℝ) * ((Finset.univ.filter fun ℓ : Fin L ↦ k < m ℓ).card : ℝ) =
      ∑ ℓ ∈ Finset.univ.filter fun ℓ : Fin L ↦ m ℓ ≤ k, (m ℓ : ℝ) := by rw [hpart]; ring
  rw [alphaEps, gammaSum_succ m k, Nat.cast_add]
  have hden1 : ε * ((gammaSum m k : ℝ) +
      ((Finset.univ.filter fun ℓ : Fin L ↦ k < m ℓ).card : ℝ)) ≠ 0 := by
    rw [← Nat.cast_add, ← gammaSum_succ m k]; exact (mul_pos hε hg2_pos).ne'
  have hden2 : ε * (gammaSum m k : ℝ) ≠ 0 := (mul_pos hε hg1_pos).ne'
  push_cast; field_simp [hden1, hden2]; rw [← hsum_compl]; ring

private lemma EEpsWorst_succ_gt_of_le_epsMin {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ epsMin m)
    {k : ℕ} (hk1 : minUserSamples m ≤ k) :
    EEpsWorst U m ε k < EEpsWorst U m ε (k + 1) := by
  have hk_pos : 0 < k := lt_of_lt_of_le (minUserSamples_pos hL hm) hk1
  have htot_pos : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hm_pos : (0 : ℝ) < minUserSamples m := Nat.cast_pos.mpr (minUserSamples_pos hL hm)
  have hg1_pos : (0 : ℝ) < gammaSum m k := Nat.cast_pos.mpr (gammaSum_pos hL hm hk_pos)
  have hg2_pos : (0 : ℝ) < gammaSum m (k + 1) :=
    Nat.cast_pos.mpr (gammaSum_pos hL hm (Nat.succ_pos k))
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_minUserSamples hL m
  have hcompl_ge : (minUserSamples m : ℝ) ≤
      ∑ ℓ ∈ Finset.univ.filter fun ℓ : Fin L ↦ m ℓ ≤ k, (m ℓ : ℝ) :=
    (by rw [hℓ₀] : (minUserSamples m : ℝ) = (m ℓ₀ : ℝ)).trans_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ₀ ▸ hk1⟩))
  have hcard_lt : (Finset.univ.filter fun ℓ : Fin L ↦ k < m ℓ).card < L := by
    have hss : (Finset.univ.filter fun ℓ : Fin L ↦ k < m ℓ) ⊂ Finset.univ :=
      (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨ℓ₀, Finset.mem_univ _, by simp [Finset.mem_filter, hℓ₀, hk1]⟩
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
  have hbeta : betaClip m k < (L : ℝ) / (totalSamples m : ℝ) := by
    rw [betaClip_eq_card_div]; exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hcard_lt) htot_pos
  have hden_le : ε * (gammaSum m (k + 1) : ℝ) * (gammaSum m k : ℝ) ≤
      epsMin m * (totalSamples m : ℝ) ^ 2 := by
    have hg1_le := Nat.cast_le (α := ℝ).mpr (gammaSum_le_totalSamples m k)
    have hg2_le := Nat.cast_le (α := ℝ).mpr (gammaSum_le_totalSamples m (k + 1))
    have hprod : (gammaSum m (k + 1) : ℝ) * (gammaSum m k : ℝ) ≤ (totalSamples m : ℝ) ^ 2 := by
      nlinarith [hg1_pos.le, hg2_pos.le]
    nlinarith [mul_pos hg2_pos hg1_pos, epsMin_pos hL hm]
  have heq_epsMin : (minUserSamples m : ℝ) / (epsMin m * (totalSamples m : ℝ) ^ 2) =
      (L : ℝ) / (totalSamples m : ℝ) := by
    rw [epsMin]; field_simp [hL_pos.ne', hm_pos.ne', htot_pos.ne']
  have halpha : (L : ℝ) / (totalSamples m : ℝ) ≤ alphaEps m ε k := by
    rw [alphaEps_eq_compl_sum hL hm hε hk_pos, ← heq_epsMin]
    exact (div_le_div_of_nonneg_left hm_pos.le (mul_pos (mul_pos hε hg2_pos) hg1_pos) hden_le).trans
      (div_le_div_of_nonneg_right hcompl_ge (mul_pos (mul_pos hε hg2_pos) hg1_pos).le)
  have hsub := EEpsWorst_succ_sub hL hm hU.le ε hk_pos
  linarith [mul_pos hU (sub_pos.mpr (lt_of_lt_of_le hbeta halpha))]

private lemma EEpsWorst_succ_lt_of_ge_epsMax {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {ε : ℝ} (hge : epsMax m ≤ ε)
    {k : ℕ} (hk1 : minUserSamples m ≤ k) (hk2 : k < maxUserSamples m) :
    EEpsWorst U m ε (k + 1) < EEpsWorst U m ε k := by
  have hk_pos : 0 < k := lt_of_lt_of_le (minUserSamples_pos hL hm) hk1
  have hε : 0 < ε := lt_of_lt_of_le (epsMax_pos hL hm) hge
  have htot_pos : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hm_pos : (0 : ℝ) < minUserSamples m := Nat.cast_pos.mpr (minUserSamples_pos hL hm)
  obtain ⟨ℓmax, hℓmax⟩ := exists_eq_maxUserSamples hL m
  have hS_ne : (Finset.univ.filter fun ℓ : Fin L ↦ k < m ℓ).Nonempty :=
    ⟨ℓmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓmax ▸ hk2⟩⟩
  have hbeta : (1 : ℝ) / (totalSamples m : ℝ) ≤ betaClip m k := by
    rw [betaClip_eq_card_div]
    exact div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (Finset.card_pos.mpr hS_ne)) htot_pos.le
  have hcompl_lt :
      (∑ ℓ ∈ Finset.univ.filter fun ℓ : Fin L ↦ m ℓ ≤ k, (m ℓ : ℝ)) < (totalSamples m : ℝ) := by
    rw [totalSamples_def, Nat.cast_sum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin L)))
      (p := fun ℓ ↦ k < m ℓ) (f := fun ℓ ↦ (m ℓ : ℝ))).symm
    have hfilt : (Finset.univ.filter fun ℓ : Fin L ↦ ¬ (k < m ℓ)) =
        Finset.univ.filter fun ℓ : Fin L ↦ m ℓ ≤ k := by ext ℓ; simp [not_lt]
    rw [hsplit, hfilt]
    linarith [Finset.sum_pos (fun ℓ _ ↦ Nat.cast_pos (α := ℝ).mpr (hm ℓ)) hS_ne]
  have hLm_pos : 0 < (L : ℝ) * (minUserSamples m : ℝ) := mul_pos hL_pos hm_pos
  have hden_ge : epsMax m * ((L : ℝ) * (minUserSamples m : ℝ)) ^ 2 ≤
      ε * (gammaSum m (k + 1) : ℝ) * (gammaSum m k : ℝ) := by
    have h1 : (L : ℝ) * (minUserSamples m : ℝ) ≤ (gammaSum m k : ℝ) := by
      simpa [Nat.cast_mul] using Nat.cast_le (α := ℝ).mpr (mul_minUserSamples_le_gammaSum m hk1)
    have h2 : (L : ℝ) * (minUserSamples m : ℝ) ≤ (gammaSum m (k + 1) : ℝ) := by
      simpa [Nat.cast_mul] using Nat.cast_le (α := ℝ).mpr
        (mul_minUserSamples_le_gammaSum m (hk1.trans (Nat.le_succ k)))
    have hprod : ((L : ℝ) * (minUserSamples m : ℝ)) ^ 2 ≤
        (gammaSum m (k + 1) : ℝ) * (gammaSum m k : ℝ) := by nlinarith [hLm_pos.le]
    nlinarith [hLm_pos.le, hε.le, sq_nonneg ((L : ℝ) * (minUserSamples m : ℝ))]
  have heq_epsMax : (totalSamples m : ℝ) / (epsMax m * ((L : ℝ) * (minUserSamples m : ℝ)) ^ 2) =
      (1 : ℝ) / (totalSamples m : ℝ) := by
    rw [epsMax]; field_simp [hL_pos.ne', hm_pos.ne', htot_pos.ne']
  have halpha : alphaEps m ε k < (1 : ℝ) / (totalSamples m : ℝ) := by
    rw [alphaEps_eq_compl_sum hL hm hε hk_pos, ← heq_epsMax]
    have hden_pos : 0 < epsMax m * ((L : ℝ) * (minUserSamples m : ℝ)) ^ 2 :=
      mul_pos (epsMax_pos hL hm) (sq_pos_of_pos hLm_pos)
    exact (div_lt_div_of_pos_right hcompl_lt (lt_of_lt_of_le hden_pos hden_ge)).trans_le
      (div_le_div_of_nonneg_left htot_pos.le hden_pos hden_ge)
  have hsub := EEpsWorst_succ_sub hL hm hU.le ε hk_pos
  linarith [mul_neg_of_pos_of_neg hU (sub_neg.mpr (lt_of_lt_of_le halpha hbeta))]

/-- At `ε = ε_min`, the minimax-optimal clipping threshold is `m_⋆`. -/
theorem mEps_eq_minUserSamples_at_epsMin {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) :
    mEps U m (epsMin m) = minUserSamples m :=
  mEps_eq_minUserSamples_of_strictMono U m (epsMin m) fun _ hk1 _ ↦
    EEpsWorst_succ_gt_of_le_epsMin hL hm hU (epsMin_pos hL hm) le_rfl hk1

/-- At `ε = ε_max`, the minimax-optimal clipping threshold is `m^★`. -/
theorem mEps_eq_maxUserSamples_at_epsMax {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) :
    mEps U m (epsMax m) = maxUserSamples m :=
  mEps_eq_maxUserSamples_of_strictAnti U m (epsMax m) fun _ hk1 hk2 ↦
    EEpsWorst_succ_lt_of_ge_epsMax hL hm hU le_rfl hk1 hk2

/-- Small-`ε` regime: whenever `0 < ε ≤ ε_min`, `m^{(ε)} = m_⋆`. -/
theorem mEps_eq_minUserSamples_of_le {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (hU : 0 < U) {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ epsMin m) :
    mEps U m ε = minUserSamples m :=
  le_antisymm
    ((mEps_mono hL hm hU.le hε hle).trans_eq (mEps_eq_minUserSamples_at_epsMin hL hm hU))
    (minUserSamples_le_mEps U m ε)

/-- Large-`ε` regime: whenever `ε ≥ ε_max`, `m^{(ε)} = m^★`. -/
theorem mEps_eq_maxUserSamples_of_ge {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (hU : 0 < U) {ε : ℝ} (hge : epsMax m ≤ ε) :
    mEps U m ε = maxUserSamples m :=
  le_antisymm (mEps_le_maxUserSamples U m ε)
    ((mEps_eq_maxUserSamples_at_epsMax hL hm hU).symm.trans_le
      (mEps_mono hL hm hU.le (epsMax_pos hL hm) hge))

/-- Uniqueness of the minimizer `m_⋆` in the small-`ε` regime (`0 < ε ≤ ε_min`, `0 < U`). -/
theorem eq_minUserSamples_of_isMin_of_le_epsMin {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {ε : ℝ} (hε : 0 < ε) (hle : ε ≤ epsMin m) {k : ℕ}
    (hk1 : minUserSamples m ≤ k) (hk2 : k ≤ maxUserSamples m)
    (hmin : EEpsWorst U m ε k = EEpsMin U m ε) : k = minUserSamples m := by
  rcases eq_or_lt_of_le hk1 with h | hlt
  · exact h.symm
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hj1 : minUserSamples m ≤ j := Nat.le_of_lt_succ hlt
    have hj2 : j ≤ maxUserSamples m := le_trans (Nat.le_succ j) hk2
    have hlt_step := EEpsWorst_succ_gt_of_le_epsMin hL hm hU hε hle hj1
    have hle_min := EEpsMin_le U m ε hj1 hj2
    linarith

/-- Uniqueness of the minimizer `m^★` in the large-`ε` regime (`ε ≥ ε_max`, `0 < U`). -/
theorem eq_maxUserSamples_of_isMin_of_ge_epsMax {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {ε : ℝ} (hge : epsMax m ≤ ε) {k : ℕ}
    (hk1 : minUserSamples m ≤ k) (hk2 : k ≤ maxUserSamples m)
    (hmin : EEpsWorst U m ε k = EEpsMin U m ε) : k = maxUserSamples m := by
  rcases eq_or_lt_of_le hk2 with rfl | hlt
  · rfl
  · have hlt_step := EEpsWorst_succ_lt_of_ge_epsMax hL hm hU hge hk1 hlt
    have hle_min := EEpsMin_le U m ε (hk1.trans (Nat.le_succ k)) hlt
    linarith

end MonotonicityAndBoundaryRegimes

section ConcreteBenchmark

/-- Non-degenerate 3-user heterogeneous record count vector `(4, 2, 1)` for non-vacuity checks. -/
def exampleCounts : Fin 3 → ℕ := ![4, 2, 1]

private lemma exampleCounts_pos : ∀ ℓ : Fin 3, 0 < exampleCounts ℓ := fun ℓ ↦ by
  fin_cases ℓ <;> decide

private lemma minUserSamples_exampleCounts : minUserSamples exampleCounts = 1 := by
  rw [minUserSamples_pos_def (by decide)]; decide

private lemma maxUserSamples_exampleCounts : maxUserSamples exampleCounts = 4 := by
  rw [maxUserSamples_pos_def (by decide)]; decide

private lemma totalSamples_exampleCounts : totalSamples exampleCounts = 7 := by
  rw [totalSamples_def]; decide

private lemma EEpsWorst_exampleCounts {k g : ℕ} (hk : 0 < k)
    (hg : gammaSum exampleCounts k = g) :
    EEpsWorst (65 : ℝ) exampleCounts (1 / 2) k =
      65 * (1 - (g : ℝ) / 7) + 65 * (k : ℝ) / ((1 / 2 : ℝ) * (g : ℝ)) := by
  rw [EEpsWorst_eq (by decide) exampleCounts_pos (by norm_num) _ hk, hg, totalSamples_exampleCounts]
  norm_num

/-- Non-vacuity witness: small `ε = 1 / 21 ≤ ε_min` selects `m_⋆ = 1`. -/
lemma mEps_exampleCounts_small : mEps (65 : ℝ) exampleCounts (1 / 21 : ℝ) = 1 := by
  have heps : (1 / 21 : ℝ) ≤ epsMin exampleCounts := by
    rw [epsMin, minUserSamples_exampleCounts, totalSamples_exampleCounts]; norm_num
  simpa [minUserSamples_exampleCounts] using
    mEps_eq_minUserSamples_of_le (by decide) exampleCounts_pos (by norm_num) (by norm_num) heps

/-- Non-vacuity witness: intermediate `ε = 1 / 2` selects strictly interior threshold `2`. -/
lemma mEps_exampleCounts_mid : mEps (65 : ℝ) exampleCounts (1 / 2 : ℝ) = 2 := by
  have h1 : EEpsWorst (65 : ℝ) exampleCounts (1 / 2) 1 = 65 * (26 / 21) := by
    rw [EEpsWorst_exampleCounts (by decide) (show gammaSum exampleCounts 1 = 3 by
      rw [gammaSum_def]; decide)]; norm_num
  have h2 : EEpsWorst (65 : ℝ) exampleCounts (1 / 2) 2 = 65 * (38 / 35) := by
    rw [EEpsWorst_exampleCounts (by decide) (show gammaSum exampleCounts 2 = 5 by
      rw [gammaSum_def]; decide)]; norm_num
  have h3 : EEpsWorst (65 : ℝ) exampleCounts (1 / 2) 3 = 65 * (8 / 7) := by
    rw [EEpsWorst_exampleCounts (by decide) (show gammaSum exampleCounts 3 = 6 by
      rw [gammaSum_def]; decide)]; norm_num
  have h4 : EEpsWorst (65 : ℝ) exampleCounts (1 / 2) 4 = 65 * (8 / 7) := by
    rw [EEpsWorst_exampleCounts (by decide) (show gammaSum exampleCounts 4 = 7 by
      rw [gammaSum_def]; decide)]; norm_num
  refine mEps_eq_of_bounds (65 : ℝ) exampleCounts (1 / 2)
    (by rw [minUserSamples_exampleCounts]; decide)
    (by rw [maxUserSamples_exampleCounts]; decide) ?_ ?_
  · intro j hj1 hj2; rw [minUserSamples_exampleCounts] at hj1
    have : j = 1 := by omega
    subst this; rw [h1, h2]; norm_num
  · intro j hj1 hj2; rw [maxUserSamples_exampleCounts] at hj2
    interval_cases j <;> [rw [h2]; (rw [h2, h3]; norm_num); (rw [h2, h4]; norm_num)]

/-- Non-vacuity witness: large `ε = 49 / 9 ≥ ε_max` selects `m^★ = 4`. -/
lemma mEps_exampleCounts_large : mEps (65 : ℝ) exampleCounts (49 / 9 : ℝ) = 4 := by
  have heps : epsMax exampleCounts ≤ (49 / 9 : ℝ) := by
    rw [epsMax, minUserSamples_exampleCounts, totalSamples_exampleCounts]; norm_num
  simpa [maxUserSamples_exampleCounts] using
    mEps_eq_maxUserSamples_of_ge (by decide) exampleCounts_pos (by norm_num) heps

end ConcreteBenchmark

end Papers.arxiv_2401_15906

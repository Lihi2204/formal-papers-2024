module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyi Wang, Zifan Wang, Karl Henrik
   Johansson, Sandra Hirche, "Risk-averse learning with delayed feedback", arXiv:2409.16866
   (v3), https://arxiv.org/abs/2409.16866. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.16866/README.md.
-/

public import Papers.arxiv_2409_16866.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Virtual Timeline Bijection and Cumulative Delay Bounds

This module establishes the delayed-feedback virtual timeline order and arrival counts, together
with the auxiliary virtual delay shift bounds, cumulative virtual delay inequalities, and Lemma 4(2)
upper bounds for S. Wang, Z. Wang, S. Hirche, and K. H. Johansson,
*Risk-Averse Learning with Delayed Feedback* (`arXiv:2409.16866v3`).

## Main declarations

- `Papers.«arxiv-2409.16866».nodup_sortedArrivals`,
  `Papers.«arxiv-2409.16866».pairwise_lt_sortedArrivals`,
  `Papers.«arxiv-2409.16866».nodup_virtualTimeline`,
  `Papers.«arxiv-2409.16866».mem_virtualTimeline_iff`,
  `Papers.«arxiv-2409.16866».virtualToReal_injective`,
  `Papers.«arxiv-2409.16866».range_virtualToReal_eq`,
  `Papers.«arxiv-2409.16866».totalArrivals_eq_card_filter`,
  `Papers.«arxiv-2409.16866».cumArrivals_eq_card_filter`,
  `Papers.«arxiv-2409.16866».cumArrivals_mono`,
  `Papers.«arxiv-2409.16866».totalArrivals_le_horizon`,
  `Papers.«arxiv-2409.16866».sub_le_cumArrivals`,
  `Papers.«arxiv-2409.16866».horizon_sub_totalArrivals_le`,
  `Papers.«arxiv-2409.16866».two_mul_le_totalArrivals_of_three_mul_le`,
  `Papers.«arxiv-2409.16866».virtualToReal_lt_iff`: order, injectivity, and arrival-count
  properties of the virtual timeline map $\mu$.
- `Papers.«arxiv-2409.16866».cumArrivals_virtualToReal_le`,
  `Papers.«arxiv-2409.16866».virtualDelayShift_nonneg`,
  `Papers.«arxiv-2409.16866».virtualDelayShift_le_two_mul`,
  `Papers.«arxiv-2409.16866».cumulativeDelayUpper_nonneg`,
  `Papers.«arxiv-2409.16866».cumulativeDelay_nonneg`,
  `Papers.«arxiv-2409.16866».cumulativeDelay_le_cumulativeDelayUpper`,
  `Papers.«arxiv-2409.16866».lemma4_delay_le`,
  `Papers.«arxiv-2409.16866».sum_virtualDelayShift_le_two_mul_totalArrivals`,
  `Papers.«arxiv-2409.16866».cumulativeDelay_le_two_mul_totalArrivals`,
  `Papers.«arxiv-2409.16866».cumulativeDelay_le_sum_delays`,
  `Papers.«arxiv-2409.16866».dBar_sq_le_horizon_add_cumulativeDelayUpper`,
  `Papers.«arxiv-2409.16866».dBar_le_rpow_half_horizon_add_cumulativeDelayUpper`,
  `Papers.«arxiv-2409.16866».horizon_add_cumulativeDelayUpper_ge_one`,
  `Papers.«arxiv-2409.16866».horizon_add_cumulativeDelay_ge_one`,
  `Papers.«arxiv-2409.16866».sum_virtualDelayShift_eq_sum_delays`,
  `Papers.«arxiv-2409.16866».cumulativeDelay_eq_sum_delays`,
  `Papers.«arxiv-2409.16866».cumulativeDelay_eq_zero_of_delays_eq_zero`: bounds and identities on
  auxiliary shifts $\tilde{s}_\tau$, cumulative virtual delay $D_T$, and the Lemma 4(2) bound
  $\bar{D}_T$.

## Source correspondence

Corresponds to `3one-point.tex` and `6appendix.tex` in `arXiv:2409.16866v3`:
- `3one-point.tex` (`\label{lemma:delay}`, lines 160–165, 236–254): auxiliary virtual delay
  shifts $\tilde{s}_\tau$, cumulative virtual delay $D_T$, Lemma 4 ($\tilde{s}_\tau \in [0,
  2\bar{d}]$ and $D_T \le \bar{D}_T$ for $T \ge 3\bar{d} + 1$), and bounds $D_T \le \sum_{t=1}^T
  d_t$, $D_T \le 2\bar{d} L_T$, and the all-arrivals equality $D_T = \sum_{t=1}^T d_t$.
- `6appendix.tex` (lines 3–45, `\label{eq:sum s tau}`, `\label{eq: sum s tau 1}`,
  `\label{eq:sum s tau 2}`): proof of Lemma 4.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16866

private lemma card_fin_filter_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun x : Fin N ↦ x.val < m).card = m := by
  trans (Finset.range m).card
  · exact Finset.card_bij (fun x _ ↦ x.val)
      (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
  · exact Finset.card_range m

private lemma card_fin_filter_le {N m : ℕ} (hm : m < N) :
    (Finset.univ.filter fun x : Fin N ↦ x.val ≤ m).card = m + 1 := by
  have h : (Finset.univ.filter fun x : Fin N ↦ x.val ≤ m) =
      Finset.univ.filter fun x : Fin N ↦ x.val < m + 1 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [h, card_fin_filter_lt (Nat.succ_le_of_lt hm)]

/-! ### 1. Virtual Timeline Bijection, Order & Arrival Counts -/

section VirtualOrder

/-- Slots arriving at real slot `t` have no duplicates. -/
theorem nodup_sortedArrivals {T : ℕ} (delays : Fin T → ℕ) (t : Fin T) :
    (sortedArrivals delays t).Nodup := by
  rw [sortedArrivals_def]; exact (List.nodup_finRange T).filter _

/-- Slots arriving at real slot `t` are listed in strictly increasing order. -/
theorem pairwise_lt_sortedArrivals {T : ℕ} (delays : Fin T → ℕ) (t : Fin T) :
    (sortedArrivals delays t).Pairwise (· < ·) := by
  rw [sortedArrivals_def]; exact (List.pairwise_lt_finRange T).filter _

/-- The concatenated virtual timeline contains no duplicate real slots. -/
theorem nodup_virtualTimeline {T : ℕ} (delays : Fin T → ℕ) :
    (virtualTimeline delays).Nodup := by
  rw [virtualTimeline_def, List.nodup_flatMap]
  refine ⟨fun t _ ↦ nodup_sortedArrivals delays t, ?_⟩
  refine (List.pairwise_lt_finRange T).imp fun {t₁ t₂} hlt s hs₁ hs₂ ↦ ?_
  have h1 := mem_sortedArrivals_iff.mp hs₁
  have h2 := mem_sortedArrivals_iff.mp hs₂
  exact absurd (Fin.ext (by omega)) (ne_of_lt hlt)

/-- A real slot `s : Fin T` belongs to `virtualTimeline delays` iff `s.val + delays s < T`. -/
@[simp]
theorem mem_virtualTimeline_iff {T : ℕ} {delays : Fin T → ℕ} {s : Fin T} :
    s ∈ virtualTimeline delays ↔ s.val + delays s < T := by
  rw [virtualTimeline_def, List.mem_flatMap]
  constructor
  · rintro ⟨t, _, hs⟩; have := mem_sortedArrivals_iff.mp hs; omega
  · intro hlt; exact ⟨⟨s.val + delays s, hlt⟩, List.mem_finRange _, mem_sortedArrivals_iff.mpr rfl⟩

/-- The virtual-to-real timeline map $\mu$ is injective. -/
theorem virtualToReal_injective {T : ℕ} (delays : Fin T → ℕ) :
    Function.Injective (virtualToReal delays) := by
  intro τ₁ τ₂ h
  have h1 : τ₁.val < (virtualTimeline delays).length := by
    rw [← totalArrivals_def]; exact τ₁.isLt
  have h2 : τ₂.val < (virtualTimeline delays).length := by
    rw [← totalArrivals_def]; exact τ₂.isLt
  have h' : (virtualTimeline delays)[τ₁.val]'h1 = (virtualTimeline delays)[τ₂.val]'h2 := by
    simpa [virtualToReal_def] using h
  exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_virtualTimeline delays)).mp h')

/-- The image of $\mu$ is the set of real slots arriving strictly before horizon `T`. -/
theorem range_virtualToReal_eq {T : ℕ} (delays : Fin T → ℕ) :
    Set.range (virtualToReal delays) = {s : Fin T | s.val + delays s < T} := by
  ext s
  rw [Set.mem_range, Set.mem_ofPred_eq, ← mem_virtualTimeline_iff, List.mem_iff_getElem]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨τ.val, by rw [← totalArrivals_def]; exact τ.isLt, by simp [virtualToReal_def]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, by rw [totalArrivals_def]; exact hi⟩, by simp [virtualToReal_def]⟩

/-- Total utilized batches $L_T$ equals the count of slots `s : Fin T` with
`s.val + delays s < T`. -/
theorem totalArrivals_eq_card_filter {T : ℕ} (delays : Fin T → ℕ) :
    totalArrivals delays = (Finset.univ.filter fun s : Fin T ↦ s.val + delays s < T).card := by
  classical
  rw [totalArrivals_def, ← List.toFinset_card_of_nodup (nodup_virtualTimeline delays)]
  congr 1; ext s; simp [mem_virtualTimeline_iff]

/-- For `k ≤ T`, cumulative arrivals $L_k$ equals the count of slots arriving strictly
before `k`. -/
theorem cumArrivals_eq_card_filter {T : ℕ} (delays : Fin T → ℕ) {k : ℕ} (hk : k ≤ T) :
    cumArrivals delays k = (Finset.univ.filter fun s : Fin T ↦ s.val + delays s < k).card := by
  classical
  let pref := ((List.finRange T).take k).flatMap (sortedArrivals delays)
  have hsub : pref.Sublist (virtualTimeline delays) := by
    rw [virtualTimeline_def]
    exact (List.take_sublist k (List.finRange T)).flatMap _
  have hnodup : pref.Nodup := hsub.nodup (nodup_virtualTimeline delays)
  rw [cumArrivals_def]
  change pref.length = _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext s
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and, pref,
    List.mem_flatMap, mem_sortedArrivals_iff]
  constructor
  · rintro ⟨t, ht, hst⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.length_take] at hi; simp only [List.length_finRange] at hi
    simp at hst; omega
  · intro hlt
    refine ⟨⟨s.val + delays s, lt_of_lt_of_le hlt hk⟩, ?_, rfl⟩
    rw [List.mem_iff_getElem]
    have hidx : s.val + delays s < ((List.finRange T).take k).length := by
      rw [List.length_take]; simp only [List.length_finRange]; omega
    exact ⟨s.val + delays s, hidx, by ext; simp [List.getElem_take]⟩

/-- Cumulative arrivals $L_k$ is monotone in `k`. -/
theorem cumArrivals_mono {T : ℕ} (delays : Fin T → ℕ) : Monotone (cumArrivals delays) := by
  intro k₁ k₂ hle
  rw [cumArrivals_def, cumArrivals_def]
  exact ((List.take_sublist_take_left hle).flatMap _).length_le

/-- Total arrivals $L_T$ never exceeds the horizon `T`. -/
theorem totalArrivals_le_horizon {T : ℕ} (delays : Fin T → ℕ) : totalArrivals delays ≤ T := by
  rw [totalArrivals_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin T)

/-- Under bounded delay `delays t ≤ dBar`, cumulative arrivals satisfy `k - dBar ≤ L_k`
for `k ≤ T`. -/
theorem sub_le_cumArrivals {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) {k : ℕ} (hk : k ≤ T) :
    (k : ℤ) - (dBar : ℤ) ≤ (cumArrivals delays k : ℤ) := by
  have hcard : k - dBar ≤ cumArrivals delays k := by
    rw [cumArrivals_eq_card_filter delays hk, ← Finset.card_range (k - dBar),
      ← Finset.card_attach]
    refine Finset.card_le_card_of_injOn
      (fun i ↦ ⟨i.1, by have := Finset.mem_range.mp i.2; omega⟩)
      (fun i _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (Fin.mk.inj_iff.mp h))
    have hi' : i.1 < k - dBar := Finset.mem_range.mp i.2
    have hdi : delays ⟨i.1, by omega⟩ ≤ dBar := hd_le ⟨i.1, by omega⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  omega

/-- At most `dBar` batches remain unreceived at the end of horizon `T`. -/
theorem horizon_sub_totalArrivals_le {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) :
    (T : ℤ) - (totalArrivals delays : ℤ) ≤ (dBar : ℤ) := by
  have h := sub_le_cumArrivals hd_le (le_refl T); rw [cumArrivals_horizon] at h; omega

/-- When `3 * dBar ≤ T` and `delays t ≤ dBar`, at least `2 * dBar` batches arrive by
horizon `T`. -/
theorem two_mul_le_totalArrivals_of_three_mul_le {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hT : 3 * dBar ≤ T) :
    2 * dBar ≤ totalArrivals delays := by
  have h := horizon_sub_totalArrivals_le hd_le; omega

private def virtualLess {T : ℕ} (delays : Fin T → ℕ) (s₁ s₂ : Fin T) : Prop :=
  s₁.val + delays s₁ < s₂.val + delays s₂ ∨
    (s₁.val + delays s₁ = s₂.val + delays s₂ ∧ s₁ < s₂)

private lemma pairwise_virtualLess_virtualTimeline {T : ℕ} (delays : Fin T → ℕ) :
    (virtualTimeline delays).Pairwise (virtualLess delays) := by
  rw [virtualTimeline_def, List.pairwise_flatMap]
  refine ⟨fun t _ ↦ ?_, ?_⟩
  · refine (pairwise_lt_sortedArrivals delays t).imp_of_mem fun {s₁ s₂} hs₁ hs₂ hlt ↦
      Or.inr ⟨?_, hlt⟩
    have h1 := mem_sortedArrivals_iff.mp hs₁; have h2 := mem_sortedArrivals_iff.mp hs₂; omega
  · refine (List.pairwise_lt_finRange T).imp fun {t₁ t₂} hlt s₁ hs₁ s₂ hs₂ ↦ Or.inl ?_
    have h1 := mem_sortedArrivals_iff.mp hs₁; have h2 := mem_sortedArrivals_iff.mp hs₂; omega

/-- Lexicographic characterization of virtual order: $\tau_1 < \tau_2$ iff $\mu(\tau_1)$ arrives
strictly earlier than $\mu(\tau_2)$, or arrives at the same slot with
$\mu(\tau_1) < \mu(\tau_2)$. -/
theorem virtualToReal_lt_iff {T : ℕ} (delays : Fin T → ℕ)
    (τ₁ τ₂ : Fin (totalArrivals delays)) :
    τ₁ < τ₂ ↔
      (virtualToReal delays τ₁).val + delays (virtualToReal delays τ₁) <
        (virtualToReal delays τ₂).val + delays (virtualToReal delays τ₂) ∨
      ((virtualToReal delays τ₁).val + delays (virtualToReal delays τ₁) =
        (virtualToReal delays τ₂).val + delays (virtualToReal delays τ₂) ∧
        virtualToReal delays τ₁ < virtualToReal delays τ₂) := by
  have hlen1 : τ₁.val < (virtualTimeline delays).length := by
    rw [← totalArrivals_def]; exact τ₁.isLt
  have hlen2 : τ₂.val < (virtualTimeline delays).length := by
    rw [← totalArrivals_def]; exact τ₂.isLt
  have hp := List.pairwise_iff_getElem.mp (pairwise_virtualLess_virtualTimeline delays)
  constructor
  · intro hlt
    simp only [virtualToReal_def]
    exact hp τ₁.val τ₂.val hlen1 hlen2 hlt
  · intro hrel
    rcases lt_trichotomy τ₁ τ₂ with hlt | rfl | hgt
    · exact hlt
    · rcases hrel with h | ⟨_, h⟩ <;> exact absurd h (lt_irrefl _)
    · simp only [virtualToReal_def] at hrel
      have hrev := hp τ₂.val τ₁.val hlen2 hlen1 hgt
      rcases hrel with h1 | ⟨e1, h1⟩ <;> rcases hrev with h2 | ⟨e2, h2⟩
      · omega
      · omega
      · omega
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)

end VirtualOrder

/-! ### 2. Lemma 4: Auxiliary Virtual Delay Shifts and Cumulative Delay Bound -/

section CumulativeDelayLemma

/-- Every batch arriving strictly before $\mu(\tau)$ is utilized strictly before virtual slot
$\tau$. -/
theorem cumArrivals_virtualToReal_le {T : ℕ} (delays : Fin T → ℕ)
    (τ : Fin (totalArrivals delays)) :
    cumArrivals delays (virtualToReal delays τ).val ≤ τ.val := by
  set s₀ := virtualToReal delays τ
  rw [cumArrivals_eq_card_filter delays (le_of_lt s₀.isLt)]
  have hsub : (Finset.univ.filter fun s : Fin T ↦ s.val + delays s < s₀.val) ⊆
      (Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val < τ.val).image
        (virtualToReal delays) := by
    intro s hs
    have hlt := (Finset.mem_filter.mp hs).2
    obtain ⟨τ', hτ'⟩ := (range_virtualToReal_eq delays).ge
      (show s ∈ {s : Fin T | s.val + delays s < T} from lt_trans hlt s₀.isLt)
    refine Finset.mem_image.mpr ⟨τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hτ'⟩
    have hvir : τ' < τ := by
      rw [virtualToReal_lt_iff]; left; rw [hτ']; exact lt_of_lt_of_le hlt (Nat.le_add_right _ _)
    exact hvir
  calc (Finset.univ.filter fun s : Fin T ↦ s.val + delays s < s₀.val).card
      ≤ ((Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val < τ.val).image
          (virtualToReal delays)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val < τ.val).card :=
        Finset.card_image_le
    _ = τ.val := card_fin_filter_lt (le_of_lt τ.isLt)

/-- Auxiliary virtual delay shift satisfies $\tilde{s}_\tau \ge 0$. -/
theorem virtualDelayShift_nonneg {T : ℕ} (delays : Fin T → ℕ)
    (τ : Fin (totalArrivals delays)) :
    0 ≤ virtualDelayShift delays τ := by
  rw [virtualDelayShift_apply]; have := cumArrivals_virtualToReal_le delays τ; omega

/-- Each auxiliary virtual delay shift satisfies $\tilde{s}_\tau \le 2\bar{d}$. -/
theorem virtualDelayShift_le_two_mul {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (τ : Fin (totalArrivals delays)) :
    virtualDelayShift delays τ ≤ 2 * (dBar : ℤ) := by
  set s₀ := virtualToReal delays τ
  have hsub : (Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val ≤ τ.val).image
      (fun τ' ↦ (virtualToReal delays τ').val) ⊆ Finset.range (s₀.val + dBar + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨τ', hτ', rfl⟩
    rw [Finset.mem_range]
    rcases eq_or_lt_of_le (Finset.mem_filter.mp hτ').2 with heq | hlt
    · have hτeq : τ' = τ := Fin.ext heq; subst hτeq; change s₀.val < s₀.val + dBar + 1; omega
    · have hvir := (virtualToReal_lt_iff delays τ' τ).mp hlt
      have hd2 : delays s₀ ≤ dBar := hd_le s₀
      change (virtualToReal delays τ').val + delays (virtualToReal delays τ') <
          s₀.val + delays s₀ ∨
        ((virtualToReal delays τ').val + delays (virtualToReal delays τ') =
          s₀.val + delays s₀ ∧ (virtualToReal delays τ').val < s₀.val) at hvir
      change (virtualToReal delays τ').val < s₀.val + dBar + 1; omega
  have hinj : Set.InjOn (fun τ' : Fin (totalArrivals delays) ↦ (virtualToReal delays τ').val)
      (Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val ≤ τ.val) :=
    fun _ _ _ _ h ↦ virtualToReal_injective delays (Fin.ext h)
  have hτ_le : τ.val + 1 ≤ s₀.val + dBar + 1 := by
    calc τ.val + 1
        = ((Finset.univ.filter fun τ' : Fin (totalArrivals delays) ↦ τ'.val ≤ τ.val).image
            (fun τ' ↦ (virtualToReal delays τ').val)).card := by
            rw [Finset.card_image_of_injOn hinj, card_fin_filter_le τ.isLt]
      _ ≤ (Finset.range (s₀.val + dBar + 1)).card := Finset.card_le_card hsub
      _ = s₀.val + dBar + 1 := Finset.card_range _
  have hcum := sub_le_cumArrivals hd_le (le_of_lt s₀.isLt)
  rw [virtualDelayShift_apply]
  change (τ.val : ℤ) - (cumArrivals delays s₀.val : ℤ) ≤ 2 * (dBar : ℤ); omega

/-- Nonnegativity of the Lemma 4(2) cumulative-delay upper bound $\bar{D}_T$ whenever
$2\bar{d} \le L_T$. -/
theorem cumulativeDelayUpper_nonneg {T dBar : ℕ} {delays : Fin T → ℕ}
    (hL : 2 * dBar ≤ totalArrivals delays) :
    0 ≤ cumulativeDelayUpper delays dBar := by
  rw [cumulativeDelayUpper_def]
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.univ.filter
      (fun s : Fin T ↦ s.val + 2 * dBar + 1 < totalArrivals delays), (delays s : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hd_le_L : (2 * dBar : ℝ) ≤ (totalArrivals delays : ℝ) := by exact_mod_cast hL
  have hd_nn : (0 : ℝ) ≤ (dBar : ℝ) := Nat.cast_nonneg _
  have hd_le_sq : (dBar : ℝ) ≤ (dBar : ℝ) ^ 2 := by
    have hnat : dBar ≤ dBar * dBar := by cases dBar with | zero => simp | succ n => nlinarith
    simpa [sq] using (Nat.cast_le.mpr hnat : (dBar : ℝ) ≤ ((dBar * dBar : ℕ) : ℝ))
  nlinarith

/-- Unconditional nonnegativity of cumulative virtual delay $D_T \ge 0$. -/
theorem cumulativeDelay_nonneg {T : ℕ} (delays : Fin T → ℕ) :
    0 ≤ cumulativeDelay delays := by
  rw [cumulativeDelay_def]
  exact Finset.sum_nonneg fun τ _ ↦ by exact_mod_cast virtualDelayShift_nonneg delays τ

private lemma two_mul_sum_range_add (a k : ℕ) :
    2 * ∑ j ∈ Finset.range k, (a + j) = k * (2 * a + k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ n =>
      have h1 : 2 * a + (n + 1) - 1 = 2 * a + n := by omega
      have h2 : 2 * a + (n + 1 + 1) - 1 = 2 * a + n + 1 := by omega
      rw [h1, h2]; ring

private lemma sum_nat_card_ge_lower {F : Finset ℕ} {a m : ℕ}
    (ha : ∀ x ∈ F, a ≤ x) (hm : m ≤ F.card) :
    m * (2 * a + m - 1) ≤ 2 * ∑ x ∈ F, x := by
  induction m generalizing F a with
  | zero => simp
  | succ k ih =>
    have hne : F.Nonempty := Finset.card_pos.mp (by omega)
    let x₀ := F.min' hne
    have hx₀_mem : x₀ ∈ F := Finset.min'_mem F hne
    have hx₀_ge : a ≤ x₀ := ha x₀ hx₀_mem
    have hsub_ge : ∀ x ∈ F.erase x₀, a + 1 ≤ x := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨_, hxF⟩
      have hle : x₀ ≤ x := Finset.min'_le F x hxF
      omega
    have ih' := ih hsub_ge (by rw [Finset.card_erase_of_mem hx₀_mem]; omega)
    rw [← Finset.add_sum_erase F (fun x ↦ x) hx₀_mem, mul_add]
    cases k with
    | zero => simp at ih' ⊢; omega
    | succ n =>
      have e1 : 2 * (a + 1) + (n + 1) - 1 = 2 * a + n + 2 := by omega
      have e2 : 2 * a + (n + 1 + 1) - 1 = 2 * a + n + 1 := by omega
      rw [e1] at ih'
      rw [e2]
      have hid : (n + 1 + 1) * (2 * a + n + 1) = 2 * a + (n + 1) * (2 * a + n + 2) := by ring
      omega

private lemma sum_range_id_sub_cumArrivals_le {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hL : 2 * dBar ≤ totalArrivals delays) :
    (∑ k ∈ Finset.range (totalArrivals delays - 2 * dBar), (k : ℤ)) -
      (∑ k ∈ Finset.range (totalArrivals delays - dBar), (cumArrivals delays k : ℤ)) ≤
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val + 2 * dBar + 1 < totalArrivals delays),
          (delays s : ℤ) := by
  set L := totalArrivals delays
  have hLT : L ≤ T := totalArrivals_le_horizon delays
  set N := L - 2 * dBar
  set M := L - dBar
  have hsum1 : ∑ k ∈ Finset.range N, k =
      ∑ s : Fin T, ∑ k ∈ Finset.range N, if s.val < k then 1 else 0 := by
    calc ∑ k ∈ Finset.range N, k
        = ∑ k ∈ Finset.range N, ∑ s : Fin T, if s.val < k then 1 else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkT : k ≤ T := by have := Finset.mem_range.mp hk; omega
          conv_lhs => rw [← card_fin_filter_lt hkT, Finset.card_filter]
      _ = ∑ s : Fin T, ∑ k ∈ Finset.range N, if s.val < k then 1 else 0 := Finset.sum_comm
  have hsum2 : ∑ k ∈ Finset.range M, cumArrivals delays k =
      ∑ s : Fin T, ∑ k ∈ Finset.range M, if s.val + delays s < k then 1 else 0 := by
    calc ∑ k ∈ Finset.range M, cumArrivals delays k
        = ∑ k ∈ Finset.range M, ∑ s : Fin T, if s.val + delays s < k then 1 else 0 := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkT : k ≤ T := by have := Finset.mem_range.mp hk; omega
          rw [cumArrivals_eq_card_filter delays hkT, Finset.card_filter]
      _ = ∑ s : Fin T, ∑ k ∈ Finset.range M, if s.val + delays s < k then 1 else 0 :=
          Finset.sum_comm
  rw [← Nat.cast_sum, ← Nat.cast_sum, hsum1, hsum2, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hcount : ∀ B a : ℕ, (∑ k ∈ Finset.range B, if a < k then 1 else 0) = B - (a + 1) := by
    intro B a
    rw [← Finset.card_filter, ← Finset.card_range (B - (a + 1))]
    refine Finset.card_bij (fun k _ ↦ k - (a + 1))
      (fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hkB, hak⟩
        rw [Finset.mem_range] at *; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega)
      (fun i hi ↦ by
        rw [Finset.mem_range] at hi
        exact ⟨a + 1 + i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩,
          by omega⟩)
  rw [hcount N s.val, hcount M (s.val + delays s)]
  have hds := hd_le s
  split_ifs with hs_lt <;> omega

/-- When `delays t ≤ dBar` and `2 * dBar ≤ totalArrivals delays`, the cumulative virtual delay
$D_T$ is bounded above by the Lemma 4(2) upper bound $\bar{D}_T$. -/
theorem cumulativeDelay_le_cumulativeDelayUpper {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hL : 2 * dBar ≤ totalArrivals delays) :
    cumulativeDelay delays ≤ cumulativeDelayUpper delays dBar := by
  set L := totalArrivals delays
  have hLT : L ≤ T := totalArrivals_le_horizon delays
  let A := Finset.univ.filter fun τ : Fin L ↦ (virtualToReal delays τ).val < L - dBar
  let S := Finset.univ.filter fun τ : Fin L ↦ L - dBar ≤ (virtualToReal delays τ).val
  have hbij_A : ∀ s ∈ Finset.range (L - dBar),
      ∃! τ ∈ A, (virtualToReal delays τ).val = s := by
    intro s hs
    have hs' := Finset.mem_range.mp hs
    have hds : delays ⟨s, by omega⟩ ≤ dBar := hd_le ⟨s, by omega⟩
    have hsf_lt : (⟨s, by omega⟩ : Fin T).val + delays ⟨s, by omega⟩ < T := by
      dsimp only; omega
    obtain ⟨τ, hτ⟩ := (range_virtualToReal_eq delays).ge
      (show (⟨s, by omega⟩ : Fin T) ∈ {x : Fin T | x.val + delays x < T} from hsf_lt)
    have hτ_val : (virtualToReal delays τ).val = s := congrArg Fin.val hτ
    refine ⟨τ, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hτ_val]; exact hs'⟩, hτ_val⟩, ?_⟩
    rintro τ' ⟨_, hτ'⟩; exact virtualToReal_injective delays (Fin.ext (hτ'.trans hτ_val.symm))
  have hsum_A : ∑ τ ∈ A, (cumArrivals delays (virtualToReal delays τ).val : ℤ) =
      ∑ k ∈ Finset.range (L - dBar), (cumArrivals delays k : ℤ) := by
    symm
    exact Finset.sum_bij (fun k hk ↦ (hbij_A k hk).choose)
      (fun k hk ↦ (hbij_A k hk).choose_spec.1.1)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by
        have h1 := (hbij_A k₁ hk₁).choose_spec.1.2
        have h2 := (hbij_A k₂ hk₂).choose_spec.1.2
        rw [← h1, ← h2, h])
      (fun τ hτ ↦ ⟨(virtualToReal delays τ).val,
        Finset.mem_range.mpr (Finset.mem_filter.mp hτ).2,
        ((hbij_A _ (Finset.mem_range.mpr (Finset.mem_filter.mp hτ).2)).choose_spec.2
          τ ⟨hτ, rfl⟩).symm⟩)
      (fun k hk ↦ by rw [(hbij_A k hk).choose_spec.1.2])
  have hcard_S : S.card = dBar := by
    have hcard_A : A.card = L - dBar := by
      rw [← Finset.card_range (L - dBar)]
      exact Finset.card_bij (fun τ _ ↦ (virtualToReal delays τ).val)
        (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2)
        (fun _ _ _ _ h ↦ virtualToReal_injective delays (Fin.ext h))
        (fun s hs ↦ by obtain ⟨τ, ⟨h1, h2⟩, _⟩ := hbij_A s hs; exact ⟨τ, h1, h2⟩)
    have hcompl : S = Aᶜ := by ext τ; simp [A, S]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hcard_A]; omega
  have hsum_S : (dBar : ℤ) * (2 * (L : ℤ) - 3 * (dBar : ℤ) - 1) ≤
      2 * ∑ τ ∈ S, (cumArrivals delays (virtualToReal delays τ).val : ℤ) := by
    have hinj : Set.InjOn (fun τ ↦ (virtualToReal delays τ).val) S :=
      fun _ _ _ _ h ↦ virtualToReal_injective delays (Fin.ext h)
    have hlow := sum_nat_card_ge_lower (F := S.image fun τ ↦ (virtualToReal delays τ).val)
      (a := L - dBar) (m := dBar)
      (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨τ, hτ, rfl⟩
        exact (Finset.mem_filter.mp hτ).2)
      (by rw [Finset.card_image_of_injOn hinj, hcard_S])
    have hsum_F : ∑ τ ∈ S, (virtualToReal delays τ).val =
        ∑ x ∈ S.image (fun τ ↦ (virtualToReal delays τ).val), x := by rw [Finset.sum_image hinj]
    have h1 : ∑ τ ∈ S, (((virtualToReal delays τ).val : ℤ) - (dBar : ℤ)) ≤
        ∑ τ ∈ S, (cumArrivals delays (virtualToReal delays τ).val : ℤ) :=
      Finset.sum_le_sum fun τ _ ↦ sub_le_cumArrivals hd_le (le_of_lt (virtualToReal delays τ).isLt)
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_S, nsmul_eq_mul, ← Nat.cast_sum,
      hsum_F] at h1
    have hlow_z : ((dBar * (2 * (L - dBar) + dBar - 1) : ℕ) : ℤ) ≤
        2 * ((∑ x ∈ S.image (fun τ ↦ (virtualToReal delays τ).val), x : ℕ) : ℤ) :=
      Nat.cast_le.mpr hlow
    have hcast : ((dBar * (2 * (L - dBar) + dBar - 1) : ℕ) : ℤ) =
        (dBar : ℤ) * (2 * (L : ℤ) - (dBar : ℤ) - 1) := by
      cases dBar with
      | zero => simp
      | succ n =>
        have hsub : (2 * (L - (n + 1)) + (n + 1) - 1 : ℕ) = 2 * L - (n + 1) - 1 := by omega
        rw [Nat.cast_mul, hsub, Nat.cast_sub (by omega : 1 ≤ 2 * L - (n + 1)),
          Nat.cast_sub (by omega : n + 1 ≤ 2 * L)]
        push_cast; ring
    rw [hcast] at hlow_z
    linarith
  have hsplit_sum : ∑ τ : Fin L, (cumArrivals delays (virtualToReal delays τ).val : ℤ) =
      (∑ τ ∈ A, (cumArrivals delays (virtualToReal delays τ).val : ℤ)) +
        ∑ τ ∈ S, (cumArrivals delays (virtualToReal delays τ).val : ℤ) := by
    have hdisj : Disjoint A S := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : A ∪ S = Finset.univ := by
      ext τ
      simp only [A, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← hunion, Finset.sum_union hdisj]
  have hsum_idx : ∑ τ : Fin L, (τ.val : ℤ) =
      (∑ k ∈ Finset.range (L - 2 * dBar), (k : ℤ)) +
        ∑ j ∈ Finset.range (2 * dBar), ((L - 2 * dBar + j : ℕ) : ℤ) := by
    have h1 : ∑ τ : Fin L, τ.val = ∑ k ∈ Finset.range L, k :=
      Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) L
    have h2 : ∑ k ∈ Finset.range L, k =
        (∑ k ∈ Finset.range (L - 2 * dBar), k) +
          ∑ j ∈ Finset.range (2 * dBar), (L - 2 * dBar + j) := by
      conv_lhs => rw [show L = (L - 2 * dBar) + 2 * dBar by omega, Finset.sum_range_add]
    rw [← Nat.cast_sum, h1, h2, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
  have hsum_tail : 2 * ∑ j ∈ Finset.range (2 * dBar), ((L - 2 * dBar + j : ℕ) : ℤ) =
      2 * (dBar : ℤ) * (2 * (L : ℤ) - 2 * (dBar : ℤ) - 1) := by
    have hz : 2 * ∑ j ∈ Finset.range (2 * dBar), ((L - 2 * dBar + j : ℕ) : ℤ) =
        ((2 * dBar * (2 * (L - 2 * dBar) + 2 * dBar - 1) : ℕ) : ℤ) := by
      exact_mod_cast two_mul_sum_range_add (L - 2 * dBar) (2 * dBar)
    cases dBar with
    | zero => simp
    | succ n =>
      have hsub : (2 * (L - 2 * (n + 1)) + 2 * (n + 1) - 1 : ℕ) =
          2 * L - 2 * (n + 1) - 1 := by omega
      rw [hz, hsub, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * L - 2 * (n + 1)),
        Nat.cast_sub (by omega : 2 * (n + 1) ≤ 2 * L)]
      push_cast; ring
  have hmain_int : 2 * ∑ τ : Fin L, virtualDelayShift delays τ ≤
      2 * (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val + 2 * dBar + 1 < L), (delays s : ℤ)) +
        2 * (dBar : ℤ) * (L : ℤ) - ((dBar : ℤ) ^ 2 + (dBar : ℤ)) := by
    simp only [virtualDelayShift_apply, Finset.sum_sub_distrib, hsum_idx, hsplit_sum, hsum_A]
    change 2 * ((∑ k ∈ Finset.range (L - 2 * dBar), (k : ℤ)) +
        (∑ j ∈ Finset.range (2 * dBar), ((L - 2 * dBar + j : ℕ) : ℤ)) -
        ((∑ k ∈ Finset.range (L - dBar), (cumArrivals delays k : ℤ)) +
          ∑ τ ∈ S, (cumArrivals delays (virtualToReal delays τ).val : ℤ))) ≤ _
    have hdiff := sum_range_id_sub_cumArrivals_le hd_le hL
    linarith
  rw [cumulativeDelay_def, cumulativeDelayUpper_def]
  have hreal : ((2 * ∑ τ : Fin L, virtualDelayShift delays τ : ℤ) : ℝ) ≤
      ((2 * (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ s.val + 2 * dBar + 1 < L), (delays s : ℤ)) +
        2 * (dBar : ℤ) * (L : ℤ) - ((dBar : ℤ) ^ 2 + (dBar : ℤ)) : ℤ) : ℝ) :=
    Int.cast_le.mpr hmain_int
  push_cast at hreal; linarith

/-- Lemma 4(2) (`\label{lemma:delay}`, `3one-point.tex:239-240`): under `delays t ≤ dBar` and
`3 * dBar + 1 ≤ T`, cumulative virtual delay satisfies $D_T \le \bar{D}_T$. -/
theorem lemma4_delay_le {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hT : 3 * dBar + 1 ≤ T) :
    cumulativeDelay delays ≤ cumulativeDelayUpper delays dBar :=
  cumulativeDelay_le_cumulativeDelayUpper hd_le
    (two_mul_le_totalArrivals_of_three_mul_le hd_le (by omega))

/-- Unconditional upper bound $\sum_{\tau=1}^{L_T} \tilde{s}_\tau \le 2\bar{d} L_T$. -/
theorem sum_virtualDelayShift_le_two_mul_totalArrivals {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) :
    (∑ τ : Fin (totalArrivals delays), (virtualDelayShift delays τ : ℝ)) ≤
      2 * (dBar : ℝ) * (totalArrivals delays : ℝ) := by
  calc ∑ τ : Fin (totalArrivals delays), (virtualDelayShift delays τ : ℝ)
      ≤ ∑ _τ : Fin (totalArrivals delays), 2 * (dBar : ℝ) :=
        Finset.sum_le_sum fun τ _ ↦ by exact_mod_cast virtualDelayShift_le_two_mul hd_le τ
    _ = 2 * (dBar : ℝ) * (totalArrivals delays : ℝ) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Uniform cumulative delay bound $D_T \le 2\bar{d} L_T$ (`3one-point.tex:254`). -/
theorem cumulativeDelay_le_two_mul_totalArrivals {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) :
    cumulativeDelay delays ≤ 2 * (dBar : ℝ) * (totalArrivals delays : ℝ) := by
  rw [cumulativeDelay_def]
  exact sum_virtualDelayShift_le_two_mul_totalArrivals hd_le

/-- General cumulative delay bound $D_T \le \sum_{t=1}^T d_t$ (`3one-point.tex:251`). -/
theorem cumulativeDelay_le_sum_delays {T : ℕ} (delays : Fin T → ℕ) :
    cumulativeDelay delays ≤ ∑ t : Fin T, (delays t : ℝ) := by
  classical
  set L := totalArrivals delays
  let μ := virtualToReal delays
  have hterm : ∀ τ : Fin L, virtualDelayShift delays τ =
      ((Finset.univ.filter fun τ' : Fin L ↦
        τ'.val < τ.val ∧ (μ τ).val ≤ (μ τ').val + delays (μ τ')).card : ℤ) := by
    intro τ
    let A := Finset.univ.filter fun τ' : Fin L ↦
      τ'.val < τ.val ∧ (μ τ').val + delays (μ τ') < (μ τ).val
    let B := Finset.univ.filter fun τ' : Fin L ↦
      τ'.val < τ.val ∧ (μ τ).val ≤ (μ τ').val + delays (μ τ')
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : A ∪ B = Finset.univ.filter fun τ' : Fin L ↦ τ'.val < τ.val := by
      ext τ'
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hτ_card : τ.val = A.card + B.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_fin_filter_lt (le_of_lt τ.isLt)]
    have hA_card : A.card = cumArrivals delays (μ τ).val := by
      rw [cumArrivals_eq_card_filter delays (le_of_lt (μ τ).isLt)]
      refine Finset.card_bij (fun τ' _ ↦ μ τ')
        (fun τ' hτ' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ').2.2⟩)
        (fun _ _ _ _ h ↦ virtualToReal_injective delays h)
        (fun s hs ↦ ?_)
      have hlt := (Finset.mem_filter.mp hs).2
      obtain ⟨τ', hτ'⟩ := (range_virtualToReal_eq delays).ge
        (show s ∈ {x : Fin T | x.val + delays x < T} from lt_trans hlt (μ τ).isLt)
      refine ⟨τ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hτ'⟩
      · change τ' < τ
        rw [virtualToReal_lt_iff]
        left
        change (μ τ').val + delays (μ τ') < (μ τ).val + delays (μ τ)
        rw [show μ τ' = s from hτ']
        exact lt_of_lt_of_le hlt (Nat.le_add_right _ _)
      · rw [show μ τ' = s from hτ']; exact hlt
    rw [virtualDelayShift_apply]
    change (τ.val : ℤ) - (cumArrivals delays (μ τ).val : ℤ) = (B.card : ℤ)
    omega
  let P : Finset (Fin L × Fin L) :=
    Finset.univ.filter fun p ↦ p.1.val < p.2.val ∧ (μ p.2).val ≤ (μ p.1).val + delays (μ p.1)
  let Q : Finset (Fin T × Fin T) :=
    Finset.univ.filter fun q ↦ q.1.val < q.2.val ∧ q.2.val ≤ q.1.val + delays q.1
  have hsum_P : (∑ τ : Fin L, virtualDelayShift delays τ) = (P.card : ℤ) := by
    have hnat : (∑ τ : Fin L, (Finset.univ.filter fun τ' : Fin L ↦
        τ'.val < τ.val ∧ (μ τ).val ≤ (μ τ').val + delays (μ τ')).card) = P.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      symm
      rw [Finset.card_filter]
      exact Fintype.sum_prod_type _
    simp_rw [hterm]
    rw [← Nat.cast_sum, hnat]
  have hPQ : P.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn
      (fun p ↦ if μ p.1 < μ p.2 then (μ p.1, μ p.2) else (μ p.2, μ p.1))
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    · rcases Finset.mem_filter.mp hp with ⟨_, hlt, hdel⟩
      simp only [Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hμ
      · exact ⟨hμ, hdel⟩
      · have hne : μ p.1 ≠ μ p.2 := fun h ↦
          ne_of_lt (show p.1 < p.2 from hlt) (virtualToReal_injective delays h)
        have hμ_rev : (μ p.2).val < (μ p.1).val := by
          change ¬ ((μ p.1).val < (μ p.2).val) at hμ
          have hne_val : (μ p.1).val ≠ (μ p.2).val := fun h ↦ hne (Fin.ext h)
          omega
        have hvir := (virtualToReal_lt_iff delays p.1 p.2).mp hlt
        change (μ p.1).val + delays (μ p.1) < (μ p.2).val + delays (μ p.2) ∨
          ((μ p.1).val + delays (μ p.1) = (μ p.2).val + delays (μ p.2) ∧ μ p.1 < μ p.2) at hvir
        rcases hvir with hstrict | ⟨_, hbad⟩
        · dsimp only; exact ⟨hμ_rev, by omega⟩
        · exact absurd hbad hμ
    · have h1 : p₁.1.val < p₁.2.val := (Finset.mem_filter.mp hp₁).2.1
      have h2 : p₂.1.val < p₂.2.val := (Finset.mem_filter.mp hp₂).2.1
      dsimp only at heq
      split_ifs at heq with hμ₁ hμ₂
      · exact Prod.ext (virtualToReal_injective delays (congrArg Prod.fst heq))
          (virtualToReal_injective delays (congrArg Prod.snd heq))
      · have e1 : p₁.1 = p₂.2 := virtualToReal_injective delays (congrArg Prod.fst heq)
        have e2 : p₁.2 = p₂.1 := virtualToReal_injective delays (congrArg Prod.snd heq)
        exfalso; have := congrArg Fin.val e1; have := congrArg Fin.val e2; omega
      · have e1 : p₁.2 = p₂.1 := virtualToReal_injective delays (congrArg Prod.fst heq)
        have e2 : p₁.1 = p₂.2 := virtualToReal_injective delays (congrArg Prod.snd heq)
        exfalso; have := congrArg Fin.val e1; have := congrArg Fin.val e2; omega
      · exact Prod.ext (virtualToReal_injective delays (congrArg Prod.snd heq))
          (virtualToReal_injective delays (congrArg Prod.fst heq))
  have hQ_le : Q.card ≤ ∑ s : Fin T, delays s := by
    have hQ_sum : Q.card = ∑ s : Fin T,
        (Finset.univ.filter fun t : Fin T ↦ s.val < t.val ∧ t.val ≤ s.val + delays s).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [Finset.card_filter]
    rw [hQ_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    conv_rhs => rw [← Finset.card_range (delays s)]
    refine Finset.card_le_card_of_injOn (fun t ↦ t.val - (s.val + 1))
      (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
    · have hst := (Finset.mem_filter.mp ht).2
      rw [Finset.mem_coe, Finset.mem_range]; dsimp only at hst ⊢; omega
    · have h1 := (Finset.mem_filter.mp ht₁).2
      have h2 := (Finset.mem_filter.mp ht₂).2
      dsimp only at h1 h2 h
      exact Fin.ext (by omega)
  rw [cumulativeDelay_def]
  have hle_int : (∑ τ : Fin L, virtualDelayShift delays τ) ≤ ∑ t : Fin T, (delays t : ℤ) := by
    rw [hsum_P, ← Nat.cast_sum]
    exact Int.ofNat_le.mpr (hPQ.trans hQ_le)
  have hle_real : ((∑ τ : Fin L, virtualDelayShift delays τ : ℤ) : ℝ) ≤
      ((∑ t : Fin T, (delays t : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr hle_int
  push_cast at hle_real
  exact hle_real

/-- Under bounded delay `delays t ≤ dBar` and `3 * dBar ≤ T`, the square of the maximum delay
satisfies `(dBar : ℝ) ^ 2 ≤ (T : ℝ) + cumulativeDelayUpper delays dBar`. -/
theorem dBar_sq_le_horizon_add_cumulativeDelayUpper {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hT : 3 * dBar ≤ T) :
    (dBar : ℝ) ^ 2 ≤ (T : ℝ) + cumulativeDelayUpper delays dBar := by
  have hL : 2 * dBar ≤ totalArrivals delays :=
    two_mul_le_totalArrivals_of_three_mul_le hd_le hT
  rw [cumulativeDelayUpper_def]
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.univ.filter
      (fun s : Fin T ↦ s.val + 2 * dBar + 1 < totalArrivals delays), (delays s : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hL_r : (2 * dBar : ℝ) ≤ (totalArrivals delays : ℝ) := by exact_mod_cast hL
  have hT_r : (3 * dBar : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  nlinarith

/-- Under bounded delay `delays t ≤ dBar` and `3 * dBar ≤ T`, the maximum delay satisfies
`(dBar : ℝ) ≤ ((T : ℝ) + cumulativeDelayUpper delays dBar) ^ (1 / 2 : ℝ)`. -/
theorem dBar_le_rpow_half_horizon_add_cumulativeDelayUpper {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hT : 3 * dBar ≤ T) :
    (dBar : ℝ) ≤ ((T : ℝ) + cumulativeDelayUpper delays dBar) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (dBar_sq_le_horizon_add_cumulativeDelayUpper hd_le hT)

/-- When `1 ≤ T`, `3 * dBar ≤ T`, and `delays t ≤ dBar`, the horizon-plus-upper-bound quantity
satisfies `1 ≤ (T : ℝ) + cumulativeDelayUpper delays dBar`. -/
theorem horizon_add_cumulativeDelayUpper_ge_one {T dBar : ℕ} {delays : Fin T → ℕ}
    (hd_le : ∀ t : Fin T, delays t ≤ dBar) (hT : 3 * dBar ≤ T) (hT1 : 1 ≤ T) :
    1 ≤ (T : ℝ) + cumulativeDelayUpper delays dBar := by
  have hD : 0 ≤ cumulativeDelayUpper delays dBar :=
    cumulativeDelayUpper_nonneg (two_mul_le_totalArrivals_of_three_mul_le hd_le hT)
  have hT1_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  linarith

/-- When `1 ≤ T`, the horizon-plus-delay quantity satisfies
`1 ≤ (T : ℝ) + cumulativeDelay delays`. -/
theorem horizon_add_cumulativeDelay_ge_one {T : ℕ} (delays : Fin T → ℕ) (hT1 : 1 ≤ T) :
    1 ≤ (T : ℝ) + cumulativeDelay delays := by
  have hD : 0 ≤ cumulativeDelay delays := cumulativeDelay_nonneg delays
  have hT1_r : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
  linarith

/-- All-arrivals delay identity (`3one-point.tex:244-249`): when every feedback batch arrives
strictly before the horizon `T` (`∀ t : Fin T, t.val + delays t < T`), all `T` batches are
utilized (`totalArrivals delays = T`) and the auxiliary virtual delay shifts sum to the total
feedback delay $\sum_{\tau=1}^{L_T} \tilde{s}_\tau = \sum_{t=1}^T d_t$. -/
theorem sum_virtualDelayShift_eq_sum_delays {T : ℕ} {delays : Fin T → ℕ}
    (hall : ∀ t : Fin T, t.val + delays t < T) :
    totalArrivals delays = T ∧
      (∑ τ : Fin (totalArrivals delays), virtualDelayShift delays τ) =
        ∑ t : Fin T, (delays t : ℤ) := by
  have hL : totalArrivals delays = T := by
    rw [totalArrivals_eq_card_filter]
    have huniv : (Finset.univ.filter fun s : Fin T ↦ s.val + delays s < T) = Finset.univ := by
      ext s; simp [hall s]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  refine ⟨hL, ?_⟩
  have hsum_tau : (∑ τ : Fin (totalArrivals delays), (τ.val : ℤ)) =
      ∑ t : Fin T, (t.val : ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k),
      Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), hL]
  have hsum_cum :
      (∑ τ : Fin (totalArrivals delays), (cumArrivals delays (virtualToReal delays τ).val : ℤ)) =
        ∑ t : Fin T, (cumArrivals delays t.val : ℤ) := by
    refine Finset.sum_bij (fun τ _ ↦ virtualToReal delays τ)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ virtualToReal_injective delays h)
      (fun t _ ↦ ?_)
      (fun _ _ ↦ rfl)
    obtain ⟨τ, hτ⟩ := (range_virtualToReal_eq delays).ge
      (show t ∈ {s : Fin T | s.val + delays s < T} from hall t)
    exact ⟨τ, Finset.mem_univ τ, hτ⟩
  have hterm : ∀ t : Fin T, ((t.val : ℤ) - (cumArrivals delays t.val : ℤ)) =
      ((Finset.univ.filter fun s : Fin T ↦ s.val < t.val ∧ t.val ≤ s.val + delays s).card : ℤ) := by
    intro t
    let A := Finset.univ.filter fun s : Fin T ↦ s.val + delays s < t.val
    let B := Finset.univ.filter fun s : Fin T ↦ s.val < t.val ∧ t.val ≤ s.val + delays s
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : A ∪ B = Finset.univ.filter fun s : Fin T ↦ s.val < t.val := by
      ext s
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have ht_card : t.val = A.card + B.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, card_fin_filter_lt (le_of_lt t.isLt)]
    have hcum_card : cumArrivals delays t.val = A.card :=
      cumArrivals_eq_card_filter delays (le_of_lt t.isLt)
    change ((t.val : ℤ) - (cumArrivals delays t.val : ℤ)) = (B.card : ℤ)
    omega
  have hswap :
      (∑ t : Fin T, (Finset.univ.filter fun s : Fin T ↦
        s.val < t.val ∧ t.val ≤ s.val + delays s).card) =
      ∑ s : Fin T, delays s := by
    calc (∑ t : Fin T, (Finset.univ.filter fun s : Fin T ↦
            s.val < t.val ∧ t.val ≤ s.val + delays s).card)
        = ∑ t : Fin T, ∑ s : Fin T,
            if s.val < t.val ∧ t.val ≤ s.val + delays s then 1 else 0 := by
          simp_rw [Finset.card_filter]
      _ = ∑ s : Fin T, ∑ t : Fin T,
            if s.val < t.val ∧ t.val ≤ s.val + delays s then 1 else 0 := Finset.sum_comm
      _ = ∑ s : Fin T, (Finset.univ.filter fun t : Fin T ↦
            s.val < t.val ∧ t.val ≤ s.val + delays s).card := by
          simp_rw [Finset.card_filter]
      _ = ∑ s : Fin T, delays s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.card_range (delays s)]
          refine Finset.card_bij (fun t _ ↦ t.val - (s.val + 1))
            (fun t ht ↦ ?_)
            (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
            (fun j hj ↦ ?_)
          · have hst := (Finset.mem_filter.mp ht).2
            rw [Finset.card_range] at hst
            rw [Finset.mem_range]; omega
          · have h1 := (Finset.mem_filter.mp ht₁).2
            have h2 := (Finset.mem_filter.mp ht₂).2
            exact Fin.ext (by omega)
          · have hj' := Finset.mem_range.mp hj
            refine ⟨⟨s.val + 1 + j, by have := hall s; omega⟩, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_range]; omega
  calc (∑ τ : Fin (totalArrivals delays), virtualDelayShift delays τ)
      = (∑ τ : Fin (totalArrivals delays), (τ.val : ℤ)) -
          ∑ τ : Fin (totalArrivals delays),
            (cumArrivals delays (virtualToReal delays τ).val : ℤ) := by
        simp only [virtualDelayShift_apply, Finset.sum_sub_distrib]
    _ = (∑ t : Fin T, (t.val : ℤ)) - ∑ t : Fin T, (cumArrivals delays t.val : ℤ) := by
        rw [hsum_tau, hsum_cum]
    _ = ∑ t : Fin T, ((t.val : ℤ) - (cumArrivals delays t.val : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
    _ = ∑ t : Fin T,
          ((Finset.univ.filter fun s : Fin T ↦
            s.val < t.val ∧ t.val ≤ s.val + delays s).card : ℤ) := by
        simp_rw [hterm]
    _ = ∑ t : Fin T, (delays t : ℤ) := by
        rw [← Nat.cast_sum, hswap, Nat.cast_sum]

/-- Exact cumulative delay identity $D_T = \sum_{t=1}^T d_t$ when all feedback arrives before
the horizon `T` (`3one-point.tex:244-249`). -/
theorem cumulativeDelay_eq_sum_delays {T : ℕ} {delays : Fin T → ℕ}
    (hall : ∀ t : Fin T, t.val + delays t < T) :
    cumulativeDelay delays = ∑ t : Fin T, (delays t : ℝ) := by
  rw [cumulativeDelay_def]
  have h := congrArg (Int.cast (R := ℝ)) (sum_virtualDelayShift_eq_sum_delays hall).2
  simpa using h

/-- In the delay-free case `delays = 0`, cumulative virtual delay vanishes: $D_T = 0$. -/
theorem cumulativeDelay_eq_zero_of_delays_eq_zero (T : ℕ) :
    cumulativeDelay (fun _ : Fin T ↦ 0) = 0 := by
  rw [cumulativeDelay_eq_sum_delays (fun t ↦ by simp [t.isLt])]
  simp

end CumulativeDelayLemma

end Papers.arxiv_2409_16866

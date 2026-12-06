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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Core Definitions for Tracking the Mean of a Piecewise Stationary Sequence

This module defines the random sampling set, ordered sampling times, known-transition-time
running average, recursive weighted running average, expanded linear weights, and good tracking
events for a piecewise stationary sequence of random variables.

## Main declarations

- `Papers.arxiv_2404_02266.samplingSet`: the set of random sampling indices
  `{1 ≤ j ≤ t | Z j ω = 1}`.
- `Papers.arxiv_2404_02266.nthElem`, `Papers.arxiv_2404_02266.samplingTime`: the strictly
  increasing enumeration `T(1) < ... < T(w)` of `samplingSet`.
- `Papers.arxiv_2404_02266.epochSamplingSet`, `Papers.arxiv_2404_02266.knownEpochAvg`:
  the known-transition-times epoch sampling window and unweighted average `R_l`.
- `Papers.arxiv_2404_02266.weightAlpha`, `Papers.arxiv_2404_02266.weightedAvg`,
  `Papers.arxiv_2404_02266.weightTheta`: the recursive weights `α_l = 1 - l ^ (-δ)`, weighted
  running average `Y_l`, and linear expansion coefficients `θ_{j,l}`.
- `Papers.arxiv_2404_02266.trackingGoodEvent`: the tracking accuracy and sample-count event
  `E_good` (and `F_good`).

## Source correspondence

- `mean_track_sub.tex` (`arXiv:2404.02266v1`):
  - Section 2: random sampling set `\mathcal{E}(t)`, order statistics
    `T(1) < ... < T(w)`, known-transition estimator `R_l` (Eq. (2.6)), recursive estimator
    `Y_l` (Eq. (2.15)), and good tracking event (Eqs. (2.12)–(2.13)).
  - Section 3: linear expansion weights `\theta_{j,l}` (Eq. (3.8)).
-/

public section

namespace Papers.arxiv_2404_02266

/-! ### Sampling Set and Order Statistics -/

section Sampling

variable {Ω : Type*}

/-- Random sampling index set `\mathcal{E}(t) = {1 ≤ j ≤ t : Z_j = 1}`. -/
@[expose] noncomputable def samplingSet (t : ℕ) (Z : ℕ → Ω → ℝ) (ω : Ω) : Finset ℕ :=
  (Finset.Icc 1 t).filter (fun j ↦ Z j ω = 1)

@[simp]
theorem mem_samplingSet {t : ℕ} {Z : ℕ → Ω → ℝ} {ω : Ω} {j : ℕ} :
    j ∈ samplingSet t Z ω ↔ 1 ≤ j ∧ j ≤ t ∧ Z j ω = 1 := by
  simp [samplingSet, and_assoc]

theorem samplingSet_subset {t : ℕ} {Z : ℕ → Ω → ℝ} {ω : Ω} :
    samplingSet t Z ω ⊆ Finset.Icc 1 t :=
  Finset.filter_subset _ _

theorem samplingSet_card_le {t : ℕ} {Z : ℕ → Ω → ℝ} {ω : Ω} :
    (samplingSet t Z ω).card ≤ t := by
  calc
    (samplingSet t Z ω).card ≤ (Finset.Icc 1 t).card :=
      Finset.card_le_card samplingSet_subset
    _ = t := by simp

theorem card_samplingSet_eq_sum {t : ℕ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ j ∈ Finset.Icc 1 t, ∀ ω, Z j ω = 0 ∨ Z j ω = 1) (ω : Ω) :
    ((samplingSet t Z ω).card : ℝ) = ∑ j ∈ Finset.Icc 1 t, Z j ω := by
  rw [samplingSet, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases hZ j hj ω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The `1`-indexed `l`-th smallest element of a finite set `S : Finset ℕ` (`0` out of range). -/
@[expose] def nthElem (S : Finset ℕ) (l : ℕ) : ℕ :=
  if h : 1 ≤ l ∧ l ≤ S.card then S.orderEmbOfFin rfl ⟨l - 1, by omega⟩ else 0

theorem nthElem_mem {S : Finset ℕ} {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ S.card) :
    nthElem S l ∈ S := by
  rw [nthElem, dite_eq_left ⟨hl1, hl2⟩]
  exact Finset.orderEmbOfFin_mem S rfl ⟨l - 1, by omega⟩

theorem nthElem_strictMono {S : Finset ℕ} {l₁ l₂ : ℕ}
    (hl1 : 1 ≤ l₁) (h12 : l₁ < l₂) (hl2 : l₂ ≤ S.card) :
    nthElem S l₁ < nthElem S l₂ := by
  rw [nthElem, dite_eq_left ⟨hl1, by omega⟩, nthElem, dite_eq_left ⟨by omega, hl2⟩]
  exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))

theorem nthElem_mono {S : Finset ℕ} {l₁ l₂ : ℕ}
    (hl1 : 1 ≤ l₁) (h12 : l₁ ≤ l₂) (hl2 : l₂ ≤ S.card) :
    nthElem S l₁ ≤ nthElem S l₂ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · exact (nthElem_strictMono hl1 hlt hl2).le

theorem nthElem_le_iff {S : Finset ℕ} {l N : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ S.card) :
    nthElem S l ≤ N ↔ l ≤ (S.filter (· ≤ N)).card := by
  set e := S.orderEmbOfFin rfl
  have he_eq : nthElem S l = e ⟨l - 1, by omega⟩ := by
    rw [nthElem, dite_eq_left ⟨hl1, hl2⟩]
  rw [he_eq]
  constructor
  · intro hle
    have hsub : (Finset.range l).image
        (fun i ↦ if hi : i < S.card then e ⟨i, hi⟩ else 0) ⊆ S.filter (· ≤ N) := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      have hi_card : i < S.card := by omega
      rw [dite_eq_left hi_card, Finset.mem_filter]
      refine ⟨Finset.orderEmbOfFin_mem S rfl ⟨i, hi_card⟩, ?_⟩
      have hmono : e ⟨i, hi_card⟩ ≤ e ⟨l - 1, by omega⟩ :=
        e.monotone (Fin.mk_le_mk.mpr (by omega))
      exact hmono.trans hle
    have hinj : Set.InjOn (fun i ↦ if hi : i < S.card then e ⟨i, hi⟩ else 0)
        (Finset.range l) := by
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
      have h1 : i₁ < S.card := by omega
      have h2 : i₂ < S.card := by omega
      change (if hi : i₁ < S.card then e ⟨i₁, hi⟩ else 0) =
          (if hi : i₂ < S.card then e ⟨i₂, hi⟩ else 0) at heq
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      exact Fin.mk.inj_iff.mp (e.injective heq)
    calc
      l = (Finset.range l).card := (Finset.card_range l).symm
      _ = ((Finset.range l).image
            (fun i ↦ if hi : i < S.card then e ⟨i, hi⟩ else 0)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S.filter (· ≤ N)).card := Finset.card_le_card hsub
  · intro hcard
    by_contra! hgt
    have hsub : S.filter (· ≤ N) ⊆
        (Finset.range (l - 1)).image
          (fun i ↦ if hi : i < S.card then e ⟨i, hi⟩ else 0) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hx_range : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact hx.1
      rcases hx_range with ⟨⟨i, hi_card⟩, rfl⟩
      have hilt : i < l - 1 := by
        by_contra! hige
        have hle' : e ⟨l - 1, by omega⟩ ≤ e ⟨i, hi_card⟩ :=
          e.monotone (Fin.mk_le_mk.mpr hige)
        omega
      rw [Finset.mem_image]
      exact ⟨i, Finset.mem_range.mpr hilt, dite_eq_left hi_card⟩
    have hle_card : (S.filter (· ≤ N)).card ≤ l - 1 := by
      calc
        (S.filter (· ≤ N)).card ≤ ((Finset.range (l - 1)).image
            (fun i ↦ if hi : i < S.card then e ⟨i, hi⟩ else 0)).card :=
          Finset.card_le_card hsub
        _ ≤ (Finset.range (l - 1)).card := Finset.card_image_le
        _ = l - 1 := Finset.card_range (l - 1)
    omega

theorem lt_nthElem_iff {S : Finset ℕ} {l N : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ S.card) :
    N < nthElem S l ↔ (S.filter (· ≤ N)).card < l := by
  rw [← not_le, nthElem_le_iff hl1 hl2, not_le]

theorem card_filter_le_nthElem {S : Finset ℕ} {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ S.card) :
    (S.filter (· ≤ nthElem S l)).card = l := by
  have hge : l ≤ (S.filter (· ≤ nthElem S l)).card :=
    (nthElem_le_iff hl1 hl2).mp le_rfl
  have hle : (S.filter (· ≤ nthElem S l)).card ≤ l := by
    rcases eq_or_lt_of_le hl2 with rfl | hlt
    · exact Finset.card_filter_le _ _
    · have hlt_elem : nthElem S l < nthElem S (l + 1) :=
        nthElem_strictMono hl1 (Nat.lt_succ_self l) hlt
      have hnot : ¬ l + 1 ≤ (S.filter (· ≤ nthElem S l)).card := by
        rw [← nthElem_le_iff (by omega) hlt]
        exact not_le.mpr hlt_elem
      omega
  omega

theorem card_Icc_filter_le_sub {S : Finset ℕ} {a b l : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hl1 : 1 ≤ l) (hl2 : l ≤ S.card) (hbl : b ≤ nthElem S l) :
    (S.filter (fun j ↦ a ≤ j ∧ j ≤ b)).card ≤ l - (S.filter (· ≤ a - 1)).card := by
  have hdisj : Disjoint (S.filter (· ≤ a - 1)) (S.filter (fun j ↦ a ≤ j ∧ j ≤ b)) := by
    rw [Finset.disjoint_filter]
    intro j _ hj1 hj2
    omega
  have hunion : S.filter (· ≤ a - 1) ∪ S.filter (fun j ↦ a ≤ j ∧ j ≤ b) ⊆
      S.filter (· ≤ nthElem S l) := by
    intro j hj
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hj
    rw [Finset.mem_filter]
    rcases hj with ⟨hjS, hjle⟩ | ⟨hjS, _, hjle⟩
    · exact ⟨hjS, by omega⟩
    · exact ⟨hjS, hjle.trans hbl⟩
  have hsum : (S.filter (· ≤ a - 1)).card + (S.filter (fun j ↦ a ≤ j ∧ j ≤ b)).card ≤ l := by
    calc
      (S.filter (· ≤ a - 1)).card + (S.filter (fun j ↦ a ≤ j ∧ j ≤ b)).card
        = (S.filter (· ≤ a - 1) ∪ S.filter (fun j ↦ a ≤ j ∧ j ≤ b)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (S.filter (· ≤ nthElem S l)).card := Finset.card_le_card hunion
      _ = l := card_filter_le_nthElem hl1 hl2
  omega

/-- The `l`-th random sampling time `T(l)` in `\mathcal{E}(t)`. -/
@[expose] noncomputable def samplingTime (t : ℕ) (Z : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) : ℕ :=
  nthElem (samplingSet t Z ω) l

theorem samplingTime_def (t : ℕ) (Z : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) :
    samplingTime t Z l ω = nthElem (samplingSet t Z ω) l := rfl

theorem samplingTime_mem {t : ℕ} {Z : ℕ → Ω → ℝ} {l : ℕ} {ω : Ω}
    (hl1 : 1 ≤ l) (hl2 : l ≤ (samplingSet t Z ω).card) :
    samplingTime t Z l ω ∈ samplingSet t Z ω :=
  nthElem_mem hl1 hl2

theorem samplingTime_pos {t : ℕ} {Z : ℕ → Ω → ℝ} {l : ℕ} {ω : Ω}
    (hl1 : 1 ≤ l) (hl2 : l ≤ (samplingSet t Z ω).card) :
    1 ≤ samplingTime t Z l ω :=
  (mem_samplingSet.mp (samplingTime_mem hl1 hl2)).1

theorem samplingTime_le {t : ℕ} {Z : ℕ → Ω → ℝ} {l : ℕ} {ω : Ω}
    (hl1 : 1 ≤ l) (hl2 : l ≤ (samplingSet t Z ω).card) :
    samplingTime t Z l ω ≤ t :=
  (mem_samplingSet.mp (samplingTime_mem hl1 hl2)).2.1

theorem samplingTime_strictMono {t : ℕ} {Z : ℕ → Ω → ℝ} {l₁ l₂ : ℕ} {ω : Ω}
    (hl1 : 1 ≤ l₁) (h12 : l₁ < l₂) (hl2 : l₂ ≤ (samplingSet t Z ω).card) :
    samplingTime t Z l₁ ω < samplingTime t Z l₂ ω :=
  nthElem_strictMono hl1 h12 hl2

end Sampling

/-! ### Estimators and Linear Expansion Weights -/

section Estimators

variable {Ω : Type*}

/-- Epoch sampling window `\mathcal{E}_{k,\gamma}(t)` of indices in `\mathcal{E}(t)` lying
between `s_k` and `s_k + t ^ \gamma`. -/
@[expose]
noncomputable def epochSamplingSet (t s_k : ℕ) (γ : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) : Finset ℕ :=
  (samplingSet t Z ω).filter (fun j ↦ s_k ≤ j ∧ (j : ℝ) ≤ (s_k : ℝ) + (t : ℝ) ^ γ)

theorem epochSamplingSet_def (t s_k : ℕ) (γ : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    epochSamplingSet t s_k γ Z ω =
      (samplingSet t Z ω).filter (fun j ↦ s_k ≤ j ∧ (j : ℝ) ≤ (s_k : ℝ) + (t : ℝ) ^ γ) := rfl

theorem mem_epochSamplingSet {t s_k : ℕ} {γ : ℝ} {Z : ℕ → Ω → ℝ} {ω : Ω} {j : ℕ} :
    j ∈ epochSamplingSet t s_k γ Z ω ↔
      j ∈ samplingSet t Z ω ∧ s_k ≤ j ∧ (j : ℝ) ≤ (s_k : ℝ) + (t : ℝ) ^ γ := by
  simp [epochSamplingSet]

/-- Known-transition-times running average estimator `R_l`. -/
@[expose] noncomputable def knownEpochAvg (t M : ℕ) (s : ℕ → ℕ) (γ : ℝ)
    (Z X : ℕ → Ω → ℝ) (l : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (M - 1),
    if s k ≤ samplingTime t Z l ω ∧ samplingTime t Z l ω < s (k + 1) ∧
        (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ) then
      (∑ j ∈ epochSamplingSet t (s k) γ Z ω, X j ω) /
        ((epochSamplingSet t (s k) γ Z ω).card : ℝ)
    else 0

theorem knownEpochAvg_eq_of_mem {t M : ℕ} {s : ℕ → ℕ}
    (hs_mono : ∀ k ∈ Finset.Icc 1 (M - 1), s k < s (k + 1))
    {γ : ℝ} {Z X : ℕ → Ω → ℝ} {l : ℕ} {ω : Ω} {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (M - 1))
    (hge : (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ))
    (hγ : 0 ≤ (t : ℝ) ^ γ)
    (hlt : samplingTime t Z l ω < s (k + 1)) :
    knownEpochAvg t M s γ Z X l ω =
      (∑ j ∈ epochSamplingSet t (s k) γ Z ω, X j ω) /
        ((epochSamplingSet t (s k) γ Z ω).card : ℝ) := by
  have hsk : s k ≤ samplingTime t Z l ω := by
    have : (s k : ℝ) ≤ (samplingTime t Z l ω : ℝ) := by linarith
    exact Nat.cast_le.mp this
  rw [knownEpochAvg, Finset.sum_eq_single k]
  · rw [ite_eq_left ⟨hsk, hlt, hge⟩]
  · intro k' hk' hne
    have hdisj : ¬ (s k' ≤ samplingTime t Z l ω ∧ samplingTime t Z l ω < s (k' + 1)) := by
      rintro ⟨h1, h2⟩
      have hs_le : ∀ a b, 1 ≤ a → a ≤ b → b ≤ M → s a ≤ s b := by
        intro a b ha hab hb
        induction b with
        | zero => omega
        | succ b ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt_ab
          · exact le_rfl
          · have hb_mem : b ∈ Finset.Icc 1 (M - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            exact (ih (by omega) (by omega)).trans (hs_mono b hb_mem).le
      rw [Finset.mem_Icc] at hk hk'
      rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
      · have hle : s (k' + 1) ≤ s k := hs_le (k' + 1) k (by omega) hlt_k (by omega)
        omega
      · have hle : s (k + 1) ≤ s k' := hs_le (k + 1) k' (by omega) hgt_k (by omega)
        omega
    exact ite_eq_right (by tauto)
  · intro hnot
    exact absurd hk hnot

/-- Recursive forgetting weight `\alpha_l = 1 - l ^ (-\delta)`. -/
@[expose] noncomputable def weightAlpha (δ : ℝ) (l : ℕ) : ℝ :=
  1 - (l : ℝ) ^ (-δ)

theorem weightAlpha_def (δ : ℝ) (l : ℕ) :
    weightAlpha δ l = 1 - (l : ℝ) ^ (-δ) := rfl

@[simp]
theorem weightAlpha_one (δ : ℝ) : weightAlpha δ 1 = 0 := by
  simp [weightAlpha]

theorem weightAlpha_nonneg {δ : ℝ} (hδ : 0 ≤ δ) {l : ℕ} (hl : 1 ≤ l) :
    0 ≤ weightAlpha δ l := by
  rw [weightAlpha, sub_nonneg]
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl
  exact Real.rpow_le_one_of_one_le_of_nonpos hl1 (neg_nonpos.mpr hδ)

theorem weightAlpha_pos {δ : ℝ} (hδ : 0 < δ) {l : ℕ} (hl : 2 ≤ l) :
    0 < weightAlpha δ l := by
  rw [weightAlpha, sub_pos]
  have hl1 : (1 : ℝ) < (l : ℝ) := Nat.one_lt_cast.mpr hl
  exact Real.rpow_lt_one_of_one_lt_of_neg hl1 (neg_neg_iff_pos.mpr hδ)

theorem weightAlpha_le_one {δ : ℝ} {l : ℕ} :
    weightAlpha δ l ≤ 1 := by
  rw [weightAlpha, sub_le_self_iff]
  exact Real.rpow_nonneg (Nat.cast_nonneg l) _

/-- Recursive weighted running average `Y_l`. -/
@[expose] noncomputable def weightedAvg (δ : ℝ) (T : ℕ → ℕ) (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 =>
    weightAlpha δ (l + 1) * weightedAvg δ T X l +
      (1 - weightAlpha δ (l + 1)) * X (T (l + 1))

@[simp]
theorem weightedAvg_zero (δ : ℝ) (T : ℕ → ℕ) (X : ℕ → ℝ) :
    weightedAvg δ T X 0 = 0 := rfl

@[simp]
theorem weightedAvg_one (δ : ℝ) (T : ℕ → ℕ) (X : ℕ → ℝ) :
    weightedAvg δ T X 1 = X (T 1) := by
  simp [weightedAvg]

/-- Linear expansion weight `\theta_{j,l} = (1 - \alpha_j) \prod_{i=j+1}^l \alpha_i`. -/
@[expose] noncomputable def weightTheta (δ : ℝ) (j l : ℕ) : ℝ :=
  (1 - weightAlpha δ j) * ∏ i ∈ Finset.Icc (j + 1) l, weightAlpha δ i

@[simp]
theorem weightTheta_self (δ : ℝ) (l : ℕ) :
    weightTheta δ l l = 1 - weightAlpha δ l := by
  simp [weightTheta]

theorem weightTheta_eq_rpow_mul {δ : ℝ} (j l : ℕ) :
    weightTheta δ j l =
      (j : ℝ) ^ (-δ) * ∏ i ∈ Finset.Icc (j + 1) l, (1 - (i : ℝ) ^ (-δ)) := by
  simp [weightTheta, weightAlpha]

theorem weightTheta_succ {δ : ℝ} {j l : ℕ} (hjl : j ≤ l) :
    weightTheta δ j (l + 1) = weightAlpha δ (l + 1) * weightTheta δ j l := by
  rw [weightTheta, weightTheta]
  have hmem : l + 1 ∉ Finset.Icc (j + 1) l := by simp
  have hIcc : Finset.Icc (j + 1) (l + 1) = insert (l + 1) (Finset.Icc (j + 1) l) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert hmem]
  ring

theorem weightTheta_pos {δ : ℝ} (hδ : 0 < δ) {j l : ℕ} (hj : 1 ≤ j) :
    0 < weightTheta δ j l := by
  rw [weightTheta]
  have h1 : 0 < 1 - weightAlpha δ j := by
    rw [weightAlpha, sub_sub_cancel]
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _
  have h2 : 0 < ∏ i ∈ Finset.Icc (j + 1) l, weightAlpha δ i := by
    refine Finset.prod_pos fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact weightAlpha_pos hδ (by omega)
  exact mul_pos h1 h2

theorem weightTheta_nonneg {δ : ℝ} (hδ : 0 ≤ δ) {j l : ℕ} (hj : 1 ≤ j) :
    0 ≤ weightTheta δ j l := by
  rw [weightTheta]
  refine mul_nonneg ?_ (Finset.prod_nonneg fun i hi ↦ ?_)
  · rw [weightAlpha, sub_sub_cancel]
    exact Real.rpow_nonneg (Nat.cast_nonneg j) _
  · rw [Finset.mem_Icc] at hi
    exact weightAlpha_nonneg hδ (by omega)

theorem weightedAvg_eq_sum_weightTheta (δ : ℝ) (T : ℕ → ℕ) (X : ℕ → ℝ) (l : ℕ) :
    weightedAvg δ T X l = ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l * X (T j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hIcc : Finset.Icc 1 (l + 1) = insert (l + 1) (Finset.Icc 1 l) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [weightedAvg, ih, hIcc, Finset.sum_insert (by simp), Finset.mul_sum]
    have hcongr : ∑ j ∈ Finset.Icc 1 l, weightAlpha δ (l + 1) * (weightTheta δ j l * X (T j)) =
        ∑ j ∈ Finset.Icc 1 l, weightTheta δ j (l + 1) * X (T j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [weightTheta_succ hj.2]
      ring
    rw [hcongr, weightTheta_self]
    ring

theorem sum_weightTheta_eq_one (δ : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    ∑ j ∈ Finset.Icc 1 l, weightTheta δ j l = 1 := by
  have h := weightedAvg_eq_sum_weightTheta δ id (fun _ ↦ 1) l
  simp only [mul_one] at h
  rw [← h]
  clear h
  induction l with
  | zero => omega
  | succ l ih =>
    rcases eq_or_lt_of_le hl with h1 | hgt
    · have hl0 : l = 0 := by omega
      subst hl0
      simp
    · rw [weightedAvg, ih (by omega)]
      ring

theorem sum_weightTheta_prefix_eq_prod (δ : ℝ) {N l : ℕ} (hl : 1 ≤ l) (hNl : N ≤ l) :
    ∑ j ∈ Finset.Icc 1 N, weightTheta δ j l =
      ∏ i ∈ Finset.Icc (N + 1) l, weightAlpha δ i := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [zero_add]
    have h0 : Finset.Icc 1 0 = ∅ := by simp
    rw [h0, Finset.sum_empty]
    have h1_mem : 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨le_rfl, hl⟩
    exact (Finset.prod_eq_zero h1_mem (weightAlpha_one δ)).symm
  · have hfactor : ∀ j ∈ Finset.Icc 1 N,
        weightTheta δ j l =
          (∏ i ∈ Finset.Icc (N + 1) l, weightAlpha δ i) * weightTheta δ j N := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [weightTheta, weightTheta]
      have hsub : Finset.Icc (j + 1) N ⊆ Finset.Icc (j + 1) l :=
        Finset.Icc_subset_Icc_right hNl
      have hsdiff : Finset.Icc (j + 1) l \ Finset.Icc (j + 1) N = Finset.Icc (N + 1) l := by
        ext i
        simp only [Finset.mem_sdiff, Finset.mem_Icc]
        omega
      rw [← Finset.prod_sdiff hsub, hsdiff]
      ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, sum_weightTheta_eq_one δ hN, mul_one]

/-- Tracking accuracy and sample-count event `E_good` (and `F_good` when `est = knownEpochAvg`),
capturing Eqs. (2.12) and (2.13). -/
@[expose] noncomputable def trackingGoodEvent (t M : ℕ) (s : ℕ → ℕ) (m : ℕ → ℝ)
    (b β γ : ℝ) (Z : ℕ → Ω → ℝ) (est : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ((samplingSet t Z ω).card : ℝ) ≤ 4 * (t : ℝ) ^ (1 - β) / (1 - β) ∧
    ∀ k ∈ Finset.Icc 1 (M - 1), ∀ l ∈ Finset.Icc 1 (samplingSet t Z ω).card,
      (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ) →
      samplingTime t Z l ω < s (k + 1) →
      |est l ω - m k| ≤ m k / (t : ℝ) ^ b}

theorem trackingGoodEvent_def (t M : ℕ) (s : ℕ → ℕ) (m : ℕ → ℝ)
    (b β γ : ℝ) (Z : ℕ → Ω → ℝ) (est : ℕ → Ω → ℝ) :
    trackingGoodEvent t M s m b β γ Z est =
      {ω | ((samplingSet t Z ω).card : ℝ) ≤ 4 * (t : ℝ) ^ (1 - β) / (1 - β) ∧
        ∀ k ∈ Finset.Icc 1 (M - 1), ∀ l ∈ Finset.Icc 1 (samplingSet t Z ω).card,
          (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ) →
          samplingTime t Z l ω < s (k + 1) →
          |est l ω - m k| ≤ m k / (t : ℝ) ^ b} := rfl

theorem mem_trackingGoodEvent {t M : ℕ} {s : ℕ → ℕ} {m : ℕ → ℝ}
    {b β γ : ℝ} {Z : ℕ → Ω → ℝ} {est : ℕ → Ω → ℝ} {ω : Ω} :
    ω ∈ trackingGoodEvent t M s m b β γ Z est ↔
      ((samplingSet t Z ω).card : ℝ) ≤ 4 * (t : ℝ) ^ (1 - β) / (1 - β) ∧
        ∀ k ∈ Finset.Icc 1 (M - 1), ∀ l ∈ Finset.Icc 1 (samplingSet t Z ω).card,
          (s k : ℝ) + (t : ℝ) ^ γ ≤ (samplingTime t Z l ω : ℝ) →
          samplingTime t Z l ω < s (k + 1) →
          |est l ω - m k| ≤ m k / (t : ℝ) ^ b := Iff.rfl

end Estimators

end Papers.arxiv_2404_02266

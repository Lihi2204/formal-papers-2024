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

public import Papers.arxiv_2401_15906.Grouping

import Mathlib.Tactic.FinCases

/-!
# Private Mean Estimation Algorithms: Baseline and Array-Averaging

This module formalizes Section III.B–C (`alg.tex`, lines 76–180) of
*Mean Estimation with User-Level Privacy for Spatio-Temporal IoT Datasets* (`arXiv:2401.15906v1`):

1. **Baseline (`alg.tex:78-84`)**: `baselineMechanism` and `isUserLevelDP_baselineMechanism`.
2. **Array-Averaging (`alg.tex:86-126`)**: `arrayAvgWrap`, `arrayAvgBest`, `bestFitCount`
   (`bestFitArrayCount_eq_bestFitCount`), exact `BestFit` sensitivity `U / Kbar`, sharp
   `WrapAround` sensitivity `U / K` (with refutations of
   `alg.tex:101` and `alg.tex:120`), `arrayAvgWrapMechanism`, `arrayAvgBestMechanism`,
   `isUserLevelDP_arrayAvgWrapPaperScale`, and `approxArrayAvgSens`.
3. **Sensitivity Gain Bounds (`alg.tex:139-180`)**: Lemma III.1
   (`approxArrayAvgSens_le_sampleAverage`), Eq. `(5)` with equality
   characterizations, `optGain`, and Lemma III.2 (`≥ OPT / 2`) in real (`centralSampleMedian`)
   and integer (`medianUserSamples`) median forms.

## Source notes

- `alg.tex:101` states `Δ_{f_{arr, wrap}} = 2U/K` and `alg.tex:120` states
  `Δ_{f_{arr, best}} ≤ U/K < Δ_{f_{arr, wrap}}`. Because every kept `WrapAround` array has exact
  fill `mUB` and each user contributes at most `mUB` slots total, `Δ_{f_{arr, wrap}} ≤ U/K < 2U/K`
  always (`userLevelSensitivity_arrayAvgWrap_lt_two_mul`), and for `m = ![4, 4]`, `mUB = 4` both
  sensitivities equal `U/2` (`not_userLevelSensitivity_arrayAvgBest_lt_wrap`).
-/

@[expose] public section

namespace Papers.arxiv_2401_15906

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators

section BaselineAlgorithm

/-- Baseline differentially private mean estimator adding Laplace noise calibrated to the
user-level sensitivity of `sampleAverage`. -/
noncomputable def baselineMechanism {L : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  laplaceMechanism (sampleAverage (m := m)) (userLevelSensitivity U (sampleAverage (m := m))) ε D

lemma baselineMechanism_def {L : ℕ} {m : Fin L → ℕ} (U ε : ℝ) (D : UserDatabase m) :
    baselineMechanism U ε D =
      laplaceMechanism (sampleAverage (m := m))
        (userLevelSensitivity U (sampleAverage (m := m))) ε D := rfl

lemma baselineMechanism_eq_laplaceMeasure {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) (ε : ℝ) (D : UserDatabase m) :
    baselineMechanism U ε D = TauCeti.Probability.laplaceMeasure (sampleAverage D)
      ((U * (maxUserSamples m : ℝ) / (totalSamples m : ℝ)) / ε) := by
  rw [baselineMechanism_def, laplaceMechanism_def, userLevelSensitivity_sampleAverage hL hm hU]

lemma isProbabilityMeasure_baselineMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) (D : UserDatabase m) :
    IsProbabilityMeasure (baselineMechanism U ε D) := by
  rw [baselineMechanism_eq_laplaceMeasure hL hm hU]
  exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (div_pos (div_pos
    (mul_pos hU (Nat.cast_pos.mpr (maxUserSamples_pos hL hm)))
    (Nat.cast_pos.mpr (totalSamples_pos hL hm))) hε) _

/-- User-level differential privacy of `baselineMechanism`. -/
theorem isUserLevelDP_baselineMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    UserLevelDP U (baselineMechanism (m := m) U ε) ε := by
  have hΔ : 0 < userLevelSensitivity U (sampleAverage (m := m)) := by
    rw [userLevelSensitivity_sampleAverage hL hm hU]
    exact div_pos (mul_pos hU (Nat.cast_pos.mpr (maxUserSamples_pos hL hm)))
      (Nat.cast_pos.mpr (totalSamples_pos hL hm))
  exact isUserLevelDP_laplaceMechanism U (sampleAverage (m := m)) hε hΔ

end BaselineAlgorithm

section GroupingStructureHelpers

private lemma list_forall₂_take {α : Type*} {R : α → α → Prop} :
    ∀ (n : ℕ) {l₁ l₂ : List α}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.take n) (l₂.take n)
  | 0, _, _, _ => by simp
  | _ + 1, [], _, .nil => by simp
  | n + 1, _ :: _, _ :: _, .cons ha ht => .cons ha (list_forall₂_take n ht)

private lemma list_forall₂_drop {α : Type*} {R : α → α → Prop} :
    ∀ (n : ℕ) {l₁ l₂ : List α}, List.Forall₂ R l₁ l₂ → List.Forall₂ R (l₁.drop n) (l₂.drop n)
  | 0, _, _, h => by simpa using h
  | _ + 1, [], _, .nil => by simp
  | n + 1, _ :: _, _ :: _, .cons _ ht => list_forall₂_drop n ht

private lemma list_forall₂_append {α : Type*} {R : α → α → Prop} {l₁ l₂ m₁ m₂ : List α}
    (hl : List.Forall₂ R l₁ l₂) (hm : List.Forall₂ R m₁ m₂) :
    List.Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂) := by
  induction hl with | nil => exact hm | cons ha _ ih => exact .cons ha ih

private lemma list_forall₂_flatMap {α β : Type*} {R : β → β → Prop} {l : List α}
    {f g : α → List β} (h : ∀ a ∈ l, List.Forall₂ R (f a) (g a)) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a _ ih =>
    exact List.flatMap_cons ▸ list_forall₂_append (h a List.mem_cons_self)
      (ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb))

private lemma list_forall₂_trans {α : Type*} {R : α → α → Prop}
    (ht : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l₁ l₂ l₃ : List α}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₂ l₃ → List.Forall₂ R l₁ l₃
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons ha hs, .cons hb ht' =>
    .cons (ht _ _ _ ha hb) (list_forall₂_trans ht hs ht')

private lemma binArray_eq_of_forall₂_ne {L : ℕ} {ℓ₀ : Fin L} :
    ∀ {B₁ B₂ : BinArray L}, List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
      e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value)) B₁ B₂ →
      (∀ e ∈ B₁, e.user ≠ ℓ₀) → B₁ = B₂
  | [], [], .nil, _ => rfl
  | a₁ :: _, a₂ :: _, .cons ha hr, hn => by
    have ha_eq : a₁ = a₂ := by
      cases a₁; cases a₂; exact congrArg₂ ArrayEntry.mk ha.1 (ha.2 (hn _ List.mem_cons_self))
    rw [ha_eq, binArray_eq_of_forall₂_ne hr fun e he ↦ hn e (List.mem_cons_of_mem _ he)]

private lemma sortedClippedStream_forall₂_of_ne {L : ℕ} {m : Fin L → ℕ}
    (D₁ D₂ : UserDatabase m) (mUB : ℕ) (ℓ₀ : Fin L) (huser : ∀ ℓ, ℓ ≠ ℓ₀ → D₁ ℓ = D₂ ℓ) :
    List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦
      e₁.user = e₂.user ∧ (e₁.user ≠ ℓ₀ → e₁.value = e₂.value))
      (sortedClippedStream D₁ mUB) (sortedClippedStream D₂ mUB) := by
  refine list_forall₂_flatMap fun s _ ↦ ?_
  change List.Forall₂ _ ((List.finRange _).map _) ((List.finRange _).map _)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ ⟨rfl, fun hne ↦ congrFun (huser _ hne) _⟩⟩

private lemma slice_countP_eq_take {α : Type*} (xs : List α) (mUB : ℕ) (p : α → Bool) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, ((xs.drop (i * mUB)).take mUB).countP p) =
      (xs.take (k * mUB)).countP p
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, slice_countP_eq_take xs mUB p k,
      show (k + 1) * mUB = k * mUB + mUB by ring, List.take_add, List.countP_append]

private lemma arrayMean_of_const {L : ℕ} (A : BinArray L) {mUB : ℕ} (hmUB : 0 < mUB)
    (hlen : A.length = mUB) (c : ℝ) (hc : ∀ e ∈ A, e.value = c) : arrayMean A = c := by
  have hmap : A.map ArrayEntry.value = List.replicate mUB c :=
    List.eq_replicate_iff.mpr ⟨by simp [hlen], fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; exact hc e he⟩
  rw [arrayMean_def, arrayFill_def, hlen, hmap, List.sum_replicate, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hmUB.ne']

private lemma bestFitBinsPrefix_succ_local {L : ℕ} {m : Fin L → ℕ}
    (D : UserDatabase m) (mUB : ℕ) {t : ℕ} (ht_lt : t < L) :
    bestFitBinsPrefix D mUB (t + 1) = bestFitStep mUB (bestFitBinsPrefix D mUB t)
      (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)) := by
  have hget : (List.finRange L)[t]? = some ⟨t, ht_lt⟩ := by
    rw [List.getElem?_eq_getElem (by simp only [List.length_finRange]; exact ht_lt)]; simp
  have htake : (List.finRange L).take (t + 1) = (List.finRange L).take t ++ [⟨t, ht_lt⟩] := by
    rw [List.take_add_one, hget]; rfl
  change (((List.finRange L).take (t + 1)).map _).foldl _ _ = _
  rw [htake, List.map_append, List.foldl_append]; rfl

private lemma bestFit_structure_forall₂ {L : ℕ} {m : Fin L → ℕ}
    (D₁ D₂ : UserDatabase m) (mUB : ℕ) :
    (∀ i : Fin L, List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦ e₁.user = e₂.user)
      (bestFitFinalBins D₁ mUB i) (bestFitFinalBins D₂ mUB i)) ∧
    bestFitNonEmptyFinset D₁ mUB = bestFitNonEmptyFinset D₂ mUB ∧
    bestFitArrayCount D₁ mUB = bestFitArrayCount D₂ mUB := by
  classical
  let mix : ℕ → UserDatabase m := fun t ℓ ↦ if ℓ.1 < t then D₂ ℓ else D₁ ℓ
  have hprefix : ∀ t ≤ L, ∀ i : Fin L, List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦ e₁.user = e₂.user)
      (bestFitFinalBins (mix 0) mUB i) (bestFitFinalBins (mix t) mUB i) := by
    intro t ht; induction t with
    | zero => intro i; exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ rfl⟩
    | succ t ih =>
      have ht_lt : t < L := by omega
      have huser : ∀ ℓ : Fin L, ℓ ≠ ⟨t, ht_lt⟩ → mix t ℓ = mix (t + 1) ℓ := fun ℓ hne ↦ by
        have : ℓ.1 ≠ t := fun h ↦ hne (Fin.ext h); simp [mix, show ℓ.1 < t ↔ ℓ.1 < t + 1 by omega]
      intro i
      exact list_forall₂_trans (fun _ _ _ hab hbc ↦ hab.trans hbc) (ih (Nat.le_of_lt ht_lt) i)
        (((bestFit_structure_independent_of_data (mix t) (mix (t + 1)) mUB ⟨t, ht_lt⟩
          huser).1 i).imp fun _ _ h ↦ h.1)
  have hmix0 : mix 0 = D₁ := by ext ℓ j; simp [mix]
  have hmixL : mix L = D₂ := by ext ℓ j; simp [mix, ℓ.isLt]
  have hrel : ∀ i : Fin L, List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦ e₁.user = e₂.user)
      (bestFitFinalBins D₁ mUB i) (bestFitFinalBins D₂ mUB i) := by
    simpa [hmix0, hmixL] using hprefix L le_rfl
  have hfinset : bestFitNonEmptyFinset D₁ mUB = bestFitNonEmptyFinset D₂ mUB := by
    change Finset.univ.filter _ = Finset.univ.filter _; congr 1; ext i; simp [(hrel i).length_eq]
  exact ⟨hrel, hfinset, by rw [bestFitArrayCount_def, bestFitArrayCount_def, hfinset]⟩

private lemma sortedUserPerm_zero_eq_max {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) :
    m (sortedUserPerm m ⟨0, hL⟩) = maxUserSamples m := by
  obtain ⟨ℓ₁, hℓ₁⟩ := exists_eq_maxUserSamples hL m
  have hge := sortedUserPerm_antitone m
    (show (⟨0, hL⟩ : Fin L) ≤ (sortedUserPerm m).symm ℓ₁ from Nat.zero_le _)
  dsimp only at hge; rw [Equiv.apply_symm_apply, hℓ₁] at hge
  exact le_antisymm (le_maxUserSamples m _) hge

private lemma bestFit_bin_zero_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (D : UserDatabase m) {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m) :
    bestFitFinalBins D mUB ⟨0, hL⟩ = clippedUserEntries D mUB (sortedUserPerm m ⟨0, hL⟩) ∧
    (∀ i : Fin L, i ≠ ⟨0, hL⟩ → ∀ e ∈ bestFitFinalBins D mUB i,
      e.user ≠ sortedUserPerm m ⟨0, hL⟩) := by
  let ℓ₀ := sortedUserPerm m ⟨0, hL⟩
  have hm0 : min (m ℓ₀) mUB = mUB :=
    min_eq_right (by rw [sortedUserPerm_zero_eq_max hL m]; exact hle)
  have hstep1 : bestFitBinsPrefix D mUB 1 =
      fun i : Fin L ↦ if i = ⟨0, hL⟩ then clippedUserEntries D mUB ℓ₀ else [] := by
    have hc : (bestFitCandidates mUB (clippedUserEntries D mUB ℓ₀).length
        (fun _ : Fin L ↦ [])).Nonempty :=
      ⟨⟨0, hL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [length_clippedUserEntries]⟩⟩
    have hsup : (bestFitCandidates mUB (clippedUserEntries D mUB ℓ₀).length
        (fun _ : Fin L ↦ ([] : BinArray L))).sup' hc (fun _ ↦ ([] : BinArray L).length) = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : Fin L ↦ ([] : BinArray L).length) hc.choose_spec)
    have hidx : bestFitChooseIdx mUB (clippedUserEntries D mUB ℓ₀).length
        (fun _ : Fin L ↦ []) hc = ⟨0, hL⟩ :=
      le_antisymm (Finset.min'_le _ (⟨0, hL⟩ : Fin L) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simp [length_clippedUserEntries]⟩, hsup.symm⟩))
        (Fin.mk_le_mk.mpr (Nat.zero_le _))
    ext1 i; change bestFitBinsPrefix D mUB (0 + 1) i = _
    rw [bestFitBinsPrefix_succ_local D mUB hL, show bestFitBinsPrefix D mUB 0 = fun _ ↦ [] from rfl,
      bestFitStep_eq_of_nonempty _ _ _ hc i, hidx]; simp
  have hprefix : ∀ t, 1 ≤ t → t ≤ L → bestFitBinsPrefix D mUB t ⟨0, hL⟩ =
      clippedUserEntries D mUB ℓ₀ ∧
      (∀ i : Fin L, i ≠ ⟨0, hL⟩ → ∀ e ∈ bestFitBinsPrefix D mUB t i, e.user ≠ ℓ₀) := by
    intro t ht1 htL; induction t with
    | zero => omega
    | succ t ih =>
      rcases eq_or_lt_of_le ht1 with h1 | hgt
      · have : t = 0 := by omega
        subst this
        exact ⟨by rw [hstep1]; simp, fun i hi e he ↦ by rw [hstep1] at he; simp [hi] at he⟩
      · have ih' := ih (by omega) (by omega)
        have ht_lt : t < L := by omega
        have hlen0 : (bestFitBinsPrefix D mUB t ⟨0, hL⟩).length = mUB := by
          rw [ih'.1, length_clippedUserEntries, hm0]
        let xs := clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)
        have hxs_pos : 0 < xs.length := by rw [length_clippedUserEntries]; exact lt_min (hm _) hmUB
        rw [bestFitBinsPrefix_succ_local D mUB ht_lt]
        by_cases hc : (bestFitCandidates mUB xs.length (bestFitBinsPrefix D mUB t)).Nonempty
        · have hj_ne : bestFitChooseIdx mUB xs.length (bestFitBinsPrefix D mUB t) hc ≠ ⟨0, hL⟩ := by
            intro heq
            have hmem := Finset.min'_mem _ (by
              obtain ⟨i, hi, himax⟩ := Finset.exists_mem_eq_sup' hc fun i ↦
                (bestFitBinsPrefix D mUB t i).length
              exact ⟨i, Finset.mem_filter.mpr ⟨hi, himax.symm⟩⟩)
            change bestFitChooseIdx mUB xs.length (bestFitBinsPrefix D mUB t) hc ∈ _ at hmem
            have hfit := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
            rw [heq, hlen0, Nat.sub_self] at hfit; omega
          refine ⟨by rw [bestFitStep_eq_of_nonempty _ _ _ hc ⟨0, hL⟩,
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj_ne]; exact ih'.1, fun i hi e he ↦ ?_⟩
          rw [bestFitStep_eq_of_nonempty _ _ _ hc i] at he; split_ifs at he with hij
          · rcases List.mem_append.mp he with he_old | he_new
            · rw [← hij] at he_old; exact ih'.2 i hi e he_old
            · change e ∈ (List.finRange _).map _ at he_new
              rcases List.mem_map.mp he_new with ⟨_, _, rfl⟩
              intro hsu; have hinj := congrArg Fin.val ((sortedUserPerm m).injective hsu)
              dsimp at hinj; omega
          · exact ih'.2 i hi e he
        · rw [bestFitStep_eq_of_empty _ _ _ hc]; exact ih'
  rw [bestFitFinalBins_eq_prefix]; exact hprefix L hL le_rfl

private lemma bestFitFinalBins_zero_arrayMean_of_const {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (D : UserDatabase m) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) (c : ℝ)
    (hDc : D (sortedUserPerm m ⟨0, hL⟩) = fun _ ↦ c) :
    arrayMean (bestFitFinalBins D mUB ⟨0, hL⟩) = c := by
  obtain ⟨hbin0, _⟩ := bestFit_bin_zero_eq hL hm D hmUB hle
  refine arrayMean_of_const _ hmUB (by rw [hbin0, length_clippedUserEntries,
    min_eq_right (by rw [sortedUserPerm_zero_eq_max hL m]; exact hle)]) c fun e he ↦ ?_
  rw [hbin0] at he; change e ∈ (List.finRange _).map _ at he
  rcases List.mem_map.mp he with ⟨_, _, rfl⟩; exact congrFun hDc _

end GroupingStructureHelpers

section ArrayAveragingAlgorithm

/-- Data-independent count of non-empty arrays produced by `BestFit`. -/
noncomputable def bestFitCount {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) : ℕ :=
  bestFitArrayCount (fun _ _ ↦ (0 : ℝ) : UserDatabase m) mUB

lemma bestFitCount_def {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    bestFitCount m mUB = bestFitArrayCount (fun _ _ ↦ (0 : ℝ) : UserDatabase m) mUB := rfl

/-- The `BestFit` array count depends only on `m` and `mUB`, not on database values `D`. -/
theorem bestFitArrayCount_eq_bestFitCount {L : ℕ} {m : Fin L → ℕ}
    (D : UserDatabase m) (mUB : ℕ) : bestFitArrayCount D mUB = bestFitCount m mUB :=
  (bestFit_structure_forall₂ D (fun _ _ ↦ (0 : ℝ)) mUB).2.2

lemma bestFitNonEmptyFinset_eq {L : ℕ} {m : Fin L → ℕ} (D₁ D₂ : UserDatabase m) (mUB : ℕ) :
    bestFitNonEmptyFinset D₁ mUB = bestFitNonEmptyFinset D₂ mUB :=
  (bestFit_structure_forall₂ D₁ D₂ mUB).2.1

lemma bestFitCount_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {mUB : ℕ} (hmUB : 0 < mUB) : 0 < bestFitCount m mUB :=
  bestFitArrayCount_pos hL hm (fun _ _ ↦ (0 : ℝ) : UserDatabase m) hmUB

lemma bestFitCount_le_users {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) : bestFitCount m mUB ≤ L :=
  bestFitArrayCount_le_users (fun _ _ ↦ (0 : ℝ) : UserDatabase m) mUB

lemma wrapAroundArrayCount_le_bestFitCount {L : ℕ} (m : Fin L → ℕ) {mUB : ℕ} (hmUB : 0 < mUB) :
    wrapAroundArrayCount m mUB ≤ bestFitCount m mUB :=
  wrapAroundArrayCount_le_bestFitArrayCount (fun _ _ ↦ (0 : ℝ) : UserDatabase m) hmUB

/-- Lower bound `clippedSampleSum m mUB ≤ bestFitCount m mUB * mUB`. -/
lemma clippedSampleSum_le_bestFitCount_mul {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    clippedSampleSum m mUB ≤ bestFitCount m mUB * mUB := by
  let D₀ : UserDatabase m := fun _ _ ↦ 0
  rw [← sum_length_bestFitFinalBins D₀ mUB, bestFitCount_def, bestFitArrayCount_def]
  calc
    ∑ i : Fin L, (bestFitFinalBins D₀ mUB i).length
        = ∑ i ∈ bestFitNonEmptyFinset D₀ mUB, (bestFitFinalBins D₀ mUB i).length :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
            exact hi).symm
    _ ≤ ∑ _i ∈ bestFitNonEmptyFinset D₀ mUB, mUB :=
        Finset.sum_le_sum fun i _ ↦ length_bestFitFinalBins_le D₀ mUB i
    _ = bestFitArrayCount D₀ mUB * mUB := by simp [bestFitArrayCount_def]

/-- Under `mUB ≤ m^★`, the first sorted user fills bin `0` exclusively in `BestFit`. -/
lemma bestFit_single_user_bin_zero {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (D : UserDatabase m) {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m) :
    let ℓ₀ := sortedUserPerm m ⟨0, hL⟩
    (bestFitFinalBins D mUB ⟨0, hL⟩).length = mUB ∧
    (∀ e ∈ bestFitFinalBins D mUB ⟨0, hL⟩, e.user = ℓ₀) ∧
    (∀ i : Fin L, i ≠ ⟨0, hL⟩ → ∀ e ∈ bestFitFinalBins D mUB i, e.user ≠ ℓ₀) := by
  obtain ⟨hbin0, hother⟩ := bestFit_bin_zero_eq hL hm D hmUB hle
  refine ⟨by rw [hbin0, length_clippedUserEntries, min_eq_right
    (by rw [sortedUserPerm_zero_eq_max hL m]; exact hle)], fun e he ↦ ?_, hother⟩
  rw [hbin0] at he; change e ∈ (List.finRange _).map _ at he
  rcases List.mem_map.mp he with ⟨_, _, rfl⟩; rfl

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α} {k₁ k₂ : ℕ}
    (hs : s₁ = s₂) (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂) (i : Fin k₁) :
    s₁.orderEmbOfFin h₁ i = s₂.orderEmbOfFin h₂ (Fin.cast (by subst hs; rw [← h₁, ← h₂]) i) := by
  subst hs; rfl

private noncomputable def bestFitCanonIdx {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    Fin (bestFitCount m mUB) → Fin L :=
  (bestFitNonEmptyFinset (fun _ _ ↦ (0 : ℝ) : UserDatabase m) mUB).orderEmbOfFin
    (bestFitArrayCount_def (fun _ _ ↦ (0 : ℝ) : UserDatabase m) mUB).symm

private lemma bestFitCanonIdx_injective {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    Function.Injective (bestFitCanonIdx m mUB) :=
  ((bestFitNonEmptyFinset (fun _ _ ↦ (0 : ℝ) : UserDatabase m) mUB).orderEmbOfFin _).injective

private lemma bestFitCanonIdx_mem {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (i : Fin (bestFitCount m mUB)) : bestFitCanonIdx m mUB i ∈ bestFitNonEmptyFinset D mUB := by
  rw [bestFitNonEmptyFinset_eq D (fun _ _ ↦ (0 : ℝ) : UserDatabase m) mUB]
  exact Finset.orderEmbOfFin_mem _ _ i

private lemma bestFitArrays_eq_canon {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (i : Fin (bestFitArrayCount D mUB)) :
    bestFitArrays D mUB i = bestFitFinalBins D mUB
      (bestFitCanonIdx m mUB (Fin.cast (bestFitArrayCount_eq_bestFitCount D mUB) i)) :=
  congrArg (bestFitFinalBins D mUB)
    (orderEmbOfFin_congr (bestFitNonEmptyFinset_eq D _ mUB) _ _ i)

private lemma sum_bestFitArrays_cast {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (f : BinArray L → ℝ) :
    ∑ i : Fin (bestFitArrayCount D mUB), f (bestFitArrays D mUB i) =
      ∑ i : Fin (bestFitCount m mUB), f (bestFitFinalBins D mUB (bestFitCanonIdx m mUB i)) :=
  Fintype.sum_equiv (finCongr (bestFitArrayCount_eq_bestFitCount D mUB)) _ _ fun i ↦ by
    rw [bestFitArrays_eq_canon]; rfl

private lemma bestFitCanonIdx_zero {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m) :
    bestFitCanonIdx m mUB ⟨0, bestFitCount_pos hL hm hmUB⟩ = ⟨0, hL⟩ := by
  let D₀ : UserDatabase m := fun _ _ ↦ 0
  obtain ⟨hlen, _, _⟩ := bestFit_single_user_bin_zero hL hm D₀ hmUB hle
  have hmem : (⟨0, hL⟩ : Fin L) ∈ bestFitNonEmptyFinset D₀ mUB :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlen]; exact hmUB⟩
  have h0 : bestFitCanonIdx m mUB ⟨0, bestFitCount_pos hL hm hmUB⟩ =
      (bestFitNonEmptyFinset D₀ mUB).min' ⟨⟨0, hL⟩, hmem⟩ :=
    Finset.orderEmbOfFin_zero (bestFitArrayCount_def D₀ mUB).symm
      (bestFitArrayCount_pos hL hm D₀ hmUB)
  rw [h0]; exact le_antisymm (Finset.min'_le _ _ hmem) (Fin.mk_le_mk.mpr (Nat.zero_le _))

/-- Two user-level neighboring databases agree on all `BestFit` bins except at most one `j₀`. -/
lemma bestFit_neighbors_single_bin {L : ℕ} {m : Fin L → ℕ}
    (D₁ D₂ : UserDatabase m) (mUB : ℕ) (ℓ₀ : Fin L) (huser : ∀ ℓ, ℓ ≠ ℓ₀ → D₁ ℓ = D₂ ℓ) :
    ∃ j₀ : Fin L, ∀ c : Fin L, c ≠ j₀ →
      bestFitFinalBins D₁ mUB c = bestFitFinalBins D₂ mUB c := by
  obtain ⟨j₀, hj₀⟩ := bestFit_user_unique_bin D₁ mUB ℓ₀
  have hstruct := bestFit_structure_independent_of_data D₁ D₂ mUB ℓ₀ huser
  exact ⟨j₀, fun c hc ↦
    binArray_eq_of_forall₂_ne (hstruct.1 c) fun e he heu ↦ hc (hj₀ c ⟨e, he, heu⟩)⟩

/-- Changing a single user changes at most one `BestFit` array mean, shifting any predicate
count across `BestFit` arrays by at most `1`. -/
lemma bestFit_finset_card_sub_le {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ)
    (D₁ D₂ : UserDatabase m) (ℓ₀ : Fin L) (huser : ∀ ℓ, ℓ ≠ ℓ₀ → D₁ ℓ = D₂ ℓ)
    (f : BinArray L → ℝ) (P : ℝ → Prop) [DecidablePred P] :
    let s1 := (Finset.univ.filter fun i : Fin (bestFitArrayCount D₁ mUB) ↦
      P (f (bestFitArrays D₁ mUB i))).card
    let s2 := (Finset.univ.filter fun i : Fin (bestFitArrayCount D₂ mUB) ↦
      P (f (bestFitArrays D₂ mUB i))).card
    s1 ≤ s2 + 1 ∧ s2 ≤ s1 + 1 := by
  classical
  obtain ⟨j₀, heq_ne⟩ := bestFit_neighbors_single_bin D₁ D₂ mUB ℓ₀ huser
  let mu₁ : Fin (bestFitCount m mUB) → ℝ :=
    fun i ↦ f (bestFitFinalBins D₁ mUB (bestFitCanonIdx m mUB i))
  let mu₂ : Fin (bestFitCount m mUB) → ℝ :=
    fun i ↦ f (bestFitFinalBins D₂ mUB (bestFitCanonIdx m mUB i))
  have hc1 : (Finset.univ.filter fun i : Fin (bestFitArrayCount D₁ mUB) ↦
      P (f (bestFitArrays D₁ mUB i))).card =
      (Finset.univ.filter fun i : Fin (bestFitCount m mUB) ↦ P (mu₁ i)).card :=
    Finset.card_equiv (finCongr (bestFitArrayCount_eq_bestFitCount D₁ mUB)) fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mu₁, bestFitArrays_eq_canon]; rfl
  have hc2 : (Finset.univ.filter fun i : Fin (bestFitArrayCount D₂ mUB) ↦
      P (f (bestFitArrays D₂ mUB i))).card =
      (Finset.univ.filter fun i : Fin (bestFitCount m mUB) ↦ P (mu₂ i)).card :=
    Finset.card_equiv (finCongr (bestFitArrayCount_eq_bestFitCount D₂ mUB)) fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mu₂, bestFitArrays_eq_canon]; rfl
  rw [hc1, hc2]
  by_cases hex : ∃ i₀ : Fin (bestFitCount m mUB), bestFitCanonIdx m mUB i₀ = j₀
  · obtain ⟨i₀, hi₀⟩ := hex
    have hagree : ∀ i, i ≠ i₀ → mu₁ i = mu₂ i := fun i hi ↦ by
      simp [mu₁, mu₂, heq_ne _ (fun h ↦ hi (bestFitCanonIdx_injective m mUB (h.trans hi₀.symm)))]
    refine ⟨(Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_insert_le i₀ _),
      (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_insert_le i₀ _)⟩
    · rcases eq_or_ne i i₀ with rfl | hi0
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [← hagree i hi0]; exact (Finset.mem_filter.mp hi).2⟩)
    · rcases eq_or_ne i i₀ with rfl | hi0
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hagree i hi0]; exact (Finset.mem_filter.mp hi).2⟩)
  · have heq_f : (Finset.univ.filter fun i ↦ P (mu₁ i)) = Finset.univ.filter fun i ↦ P (mu₂ i) := by
      ext i; simp [mu₁, mu₂, heq_ne _ (fun h ↦ hex ⟨i, h⟩)]
    rw [heq_f]; omega

/-- Generic user-level sensitivity upper bound for averages of `g (arrayMean A_i)` under
`BestFit`. -/
lemma bestFitAvg_abs_sub_le {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (_hU : 0 ≤ U) {mUB : ℕ} (hmUB : 0 < mUB) (g : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ x y : ℝ, x ∈ Set.Icc 0 U → y ∈ Set.Icc 0 U → |g x - g y| ≤ B)
    {D₁ D₂ : UserDatabase m} (h1 : InBoundedRange U D₁) (h2 : InBoundedRange U D₂)
    (hnbr : UserLevelNeighbors D₁ D₂) :
    |(∑ i : Fin (bestFitArrayCount D₁ mUB), g (arrayMean (bestFitArrays D₁ mUB i))) /
        (bestFitArrayCount D₁ mUB : ℝ) -
      (∑ i : Fin (bestFitArrayCount D₂ mUB), g (arrayMean (bestFitArrays D₂ mUB i))) /
        (bestFitArrayCount D₂ mUB : ℝ)| ≤ B / (bestFitCount m mUB : ℝ) := by
  rcases hnbr with ⟨ℓ₀, _, huser⟩
  have hK_pos : (0 : ℝ) < bestFitCount m mUB := Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB)
  obtain ⟨j₀, heq_ne⟩ := bestFit_neighbors_single_bin D₁ D₂ mUB ℓ₀ huser
  have hstruct := bestFit_structure_independent_of_data D₁ D₂ mUB ℓ₀ huser
  rw [sum_bestFitArrays_cast D₁ mUB (fun A ↦ g (arrayMean A)),
    sum_bestFitArrays_cast D₂ mUB (fun A ↦ g (arrayMean A)),
    bestFitArrayCount_eq_bestFitCount D₁, bestFitArrayCount_eq_bestFitCount D₂,
    ← sub_div, abs_div, abs_of_pos hK_pos]
  refine div_le_div_of_nonneg_right ?_ hK_pos.le
  rw [← Finset.sum_sub_distrib]
  by_cases hex : ∃ i₀ : Fin (bestFitCount m mUB), bestFitCanonIdx m mUB i₀ = j₀
  · obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
      rw [heq_ne _ fun h ↦ hi (bestFitCanonIdx_injective m mUB (h.trans hi₀.symm)), sub_self])
      (by simp)]
    have hf1 : 0 < (bestFitFinalBins D₁ mUB (bestFitCanonIdx m mUB i₀)).length :=
      (Finset.mem_filter.mp (bestFitCanonIdx_mem D₁ mUB i₀)).2
    have hf2 : 0 < (bestFitFinalBins D₂ mUB (bestFitCanonIdx m mUB i₀)).length := by
      rwa [← (hstruct.1 _).length_eq]
    exact hg _ _
      (arrayMean_mem_Icc (by rw [arrayFill_def]; exact hf1)
        (bestFitFinalBins_mem_bounded h1 mUB _))
      (arrayMean_mem_Icc (by rw [arrayFill_def]; exact hf2)
        (bestFitFinalBins_mem_bounded h2 mUB _))
  · rw [Finset.sum_eq_zero fun i _ ↦ by rw [heq_ne _ fun h ↦ hex ⟨i, h⟩, sub_self], abs_zero]
    exact hB

/-- Exact user-level sensitivity formula `(b - a) / bestFitCount m mUB` for `g`-projected
`BestFit` array averages when `0 ≤ a ≤ b ≤ U` and `mUB ≤ m^★`. -/
lemma bestFitAvg_sensitivity_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m)
    (g : ℝ → ℝ) (q : UserDatabase m → ℝ)
    (hq : ∀ D, q D = (∑ i : Fin (bestFitArrayCount D mUB),
      g (arrayMean (bestFitArrays D mUB i))) / (bestFitArrayCount D mUB : ℝ))
    (a b : ℝ) (ha0 : 0 ≤ a) (hab : a ≤ b) (hbU : b ≤ U)
    (hg : ∀ x y : ℝ, x ∈ Set.Icc 0 U → y ∈ Set.Icc 0 U → |g x - g y| ≤ b - a)
    (hga : g a = a) (hgb : g b = b) :
    userLevelSensitivity U q = (b - a) / (bestFitCount m mUB : ℝ) := by
  have hK := bestFitCount_pos hL hm hmUB
  have hub : ∀ ⦃D₁ D₂ : UserDatabase m⦄, InBoundedRange U D₁ → InBoundedRange U D₂ →
      UserLevelNeighbors D₁ D₂ → |q D₁ - q D₂| ≤ (b - a) / (bestFitCount m mUB : ℝ) := by
    intro D₁ D₂ h1 h2 hnbr; rw [hq D₁, hq D₂]
    exact bestFitAvg_abs_sub_le hL hm hU.le hmUB g (b - a) (sub_nonneg.mpr hab) hg h1 h2 hnbr
  refine le_antisymm (userLevelSensitivity_le (div_nonneg (sub_nonneg.mpr hab)
    (Nat.cast_nonneg _)) hub) ?_
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [userLevelSensitivity_nonneg]
  · let ℓ₀ := sortedUserPerm m ⟨0, hL⟩
    let D₁ : UserDatabase m := fun ℓ _ ↦ if ℓ = ℓ₀ then b else 0
    let D₂ : UserDatabase m := fun ℓ _ ↦ if ℓ = ℓ₀ then a else 0
    have h1 : InBoundedRange U D₁ := (inBoundedRange_iff U D₁).mpr fun ℓ j ↦ by
      dsimp [D₁]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have h2 : InBoundedRange U D₂ := (inBoundedRange_iff U D₂).mpr fun ℓ j ↦ by
      dsimp [D₂]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have hne : D₁ ℓ₀ ≠ D₂ ℓ₀ := fun heq ↦ by
      have h0 := congr_fun heq ⟨0, hm ℓ₀⟩; simp [D₁, D₂] at h0; linarith
    have hother : ∀ ℓ, ℓ ≠ ℓ₀ → D₁ ℓ = D₂ ℓ := fun ℓ hℓ ↦ by ext j; simp [D₁, D₂, hℓ]
    have hidx0 : bestFitCanonIdx m mUB ⟨0, hK⟩ = ⟨0, hL⟩ := bestFitCanonIdx_zero hL hm hmUB hle
    have hstruct := bestFit_structure_independent_of_data D₁ D₂ mUB ℓ₀ hother
    obtain ⟨_, _, hother1⟩ := bestFit_single_user_bin_zero hL hm D₁ hmUB hle
    have hm1 := bestFitFinalBins_zero_arrayMean_of_const hL hm D₁ hmUB hle b
      (by ext j; simp [D₁, ℓ₀])
    have hm2 := bestFitFinalBins_zero_arrayMean_of_const hL hm D₂ hmUB hle a
      (by ext j; simp [D₂, ℓ₀])
    have hdiff : |q D₁ - q D₂| = (b - a) / (bestFitCount m mUB : ℝ) := by
      rw [hq D₁, hq D₂, sum_bestFitArrays_cast D₁ mUB (fun A ↦ g (arrayMean A)),
        sum_bestFitArrays_cast D₂ mUB (fun A ↦ g (arrayMean A)),
        bestFitArrayCount_eq_bestFitCount D₁, bestFitArrayCount_eq_bestFitCount D₂,
        ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single ⟨0, hK⟩
          (fun i _ hi ↦ by
            rw [binArray_eq_of_forall₂_ne (hstruct.1 _) (hother1 _ fun h ↦
              hi (bestFitCanonIdx_injective m mUB (h.trans hidx0.symm))), sub_self])
          (by simp), hidx0, hm1, hm2, hgb, hga]
      exact abs_of_nonneg (div_nonneg (sub_pos.mpr hab_lt).le (Nat.cast_nonneg _))
    rw [← hdiff]; exact le_userLevelSensitivity hub h1 h2 ⟨ℓ₀, hne, hother⟩

/-- `Array-Averaging` query under `WrapAround` grouping. -/
noncomputable def arrayAvgWrap {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (D : UserDatabase m) : ℝ :=
  (∑ i : Fin (wrapAroundArrayCount m mUB), arrayMean (wrapAroundArrays D mUB i)) /
    (wrapAroundArrayCount m mUB : ℝ)

lemma arrayAvgWrap_def {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (D : UserDatabase m) :
    arrayAvgWrap mUB D =
      (∑ i : Fin (wrapAroundArrayCount m mUB), arrayMean (wrapAroundArrays D mUB i)) /
        (wrapAroundArrayCount m mUB : ℝ) := rfl

/-- `Array-Averaging` query under `BestFit` grouping. -/
noncomputable def arrayAvgBest {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (D : UserDatabase m) : ℝ :=
  (∑ i : Fin (bestFitArrayCount D mUB), arrayMean (bestFitArrays D mUB i)) /
    (bestFitArrayCount D mUB : ℝ)

lemma arrayAvgBest_def {L : ℕ} {m : Fin L → ℕ} (mUB : ℕ) (D : UserDatabase m) :
    arrayAvgBest mUB D =
      (∑ i : Fin (bestFitArrayCount D mUB), arrayMean (bestFitArrays D mUB i)) /
        (bestFitArrayCount D mUB : ℝ) := rfl

private lemma fin_avg_mem_Icc {n : ℕ} (hn : 0 < n) {U : ℝ} (f : Fin n → ℝ)
    (hf : ∀ i, f i ∈ Set.Icc 0 U) : (∑ i : Fin n, f i) / (n : ℝ) ∈ Set.Icc 0 U := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hf i).1) hn_pos.le,
    (div_le_iff₀ hn_pos).mpr ((Finset.sum_le_sum fun i _ ↦ (hf i).2).trans_eq (by simp [mul_comm]))⟩

lemma arrayAvgWrap_mem_Icc {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (_hU : 0 ≤ U) {D : UserDatabase m}
    (hD : InBoundedRange U D) {mUB : ℕ} (hmUB : 0 < mUB)
    (hK : 0 < wrapAroundArrayCount m mUB) : arrayAvgWrap mUB D ∈ Set.Icc 0 U :=
  fin_avg_mem_Icc hK _ fun i ↦ arrayMean_mem_Icc
    (by rw [arrayFill_def, length_wrapAroundArrays D hmUB i]; exact hmUB)
    (wrapAroundArrays_mem_bounded hD hmUB i)

lemma arrayAvgBest_mem_Icc {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    (_hU : 0 ≤ U) {D : UserDatabase m} (hD : InBoundedRange U D) {mUB : ℕ} (hmUB : 0 < mUB) :
    arrayAvgBest mUB D ∈ Set.Icc 0 U :=
  fin_avg_mem_Icc (bestFitArrayCount_pos hL hm D hmUB) _ fun i ↦ arrayMean_mem_Icc
    (by rw [arrayFill_def]; exact bestFitArrays_fill_pos D mUB i)
    (bestFitArrays_mem_bounded hD mUB i)

private lemma abs_arrayAvgWrap_sub_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    {mUB : ℕ} (hmUB : 0 < mUB) (hK : 0 < wrapAroundArrayCount m mUB)
    {D₁ D₂ : UserDatabase m} (h1 : InBoundedRange U D₁) (h2 : InBoundedRange U D₂)
    (hnbr : UserLevelNeighbors D₁ D₂) :
    |arrayAvgWrap mUB D₁ - arrayAvgWrap mUB D₂| ≤ U / (wrapAroundArrayCount m mUB : ℝ) := by
  rcases hnbr with ⟨ℓ₀, _, huser⟩
  have hK_pos : (0 : ℝ) < wrapAroundArrayCount m mUB := Nat.cast_pos.mpr hK
  have hmUB_pos : (0 : ℝ) < mUB := Nat.cast_pos.mpr hmUB
  let p : ArrayEntry L → Bool := fun e ↦ decide (e.user = ℓ₀)
  have hterm : ∀ i : Fin (wrapAroundArrayCount m mUB),
      |arrayMean (wrapAroundArrays D₁ mUB i) - arrayMean (wrapAroundArrays D₂ mUB i)| ≤
        ((wrapAroundArrays D₁ mUB i).countP p : ℝ) * U / (mUB : ℝ) := fun i ↦ by
    have hlen1 := length_wrapAroundArrays D₁ hmUB i
    have hrel := list_forall₂_take mUB (list_forall₂_drop (i.1 * mUB)
      (sortedClippedStream_forall₂_of_ne D₁ D₂ mUB ℓ₀ huser))
    rw [← wrapAroundArrays_eq_slice D₁ hmUB i, ← wrapAroundArrays_eq_slice D₂ hmUB i] at hrel
    have h := abs_arrayMean_sub_le_of_same_fill
      (hlen1.trans (length_wrapAroundArrays D₂ hmUB i).symm) (by rw [hlen1]; exact hmUB)
      (wrapAroundArrays_mem_bounded h1 hmUB i) (wrapAroundArrays_mem_bounded h2 hmUB i) ℓ₀ hrel
    rwa [hlen1, ← List.countP_eq_length_filter] at h
  have hcount_sum : ∑ i : Fin (wrapAroundArrayCount m mUB),
      (wrapAroundArrays D₁ mUB i).countP p ≤ mUB := by
    calc
      ∑ i : Fin (wrapAroundArrayCount m mUB), (wrapAroundArrays D₁ mUB i).countP p
          = ∑ i ∈ Finset.range (wrapAroundArrayCount m mUB),
              (((sortedClippedStream D₁ mUB).drop (i * mUB)).take mUB).countP p :=
            Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ ↦ congrArg (List.countP p) (wrapAroundArrays_eq_slice D₁ hmUB i))
      _ = ((sortedClippedStream D₁ mUB).take (wrapAroundArrayCount m mUB * mUB)).countP p :=
            slice_countP_eq_take _ _ _ _
      _ ≤ (sortedClippedStream D₁ mUB).countP p := by
            conv_rhs => rw [← List.take_append_drop (wrapAroundArrayCount m mUB * mUB)
              (sortedClippedStream D₁ mUB)]
            rw [List.countP_append]; exact Nat.le_add_right _ _
      _ ≤ mUB := by
            change ((List.finRange L).flatMap
              fun s ↦ clippedUserEntries D₁ mUB (sortedUserPerm m s)).countP p ≤ mUB
            rw [List.countP_flatMap]; simp only [Function.comp_def, ← Fin.sum_univ_def]
            rw [Finset.sum_eq_single ((sortedUserPerm m).symm ℓ₀) (fun s _ hs ↦
              List.countP_eq_zero.mpr fun e he ↦ by
                change e ∈ (List.finRange _).map _ at he
                rcases List.mem_map.mp he with ⟨_, _, rfl⟩
                simp only [p, decide_eq_true_eq]
                exact fun heq ↦ hs ((sortedUserPerm m).symm_apply_eq.mpr heq.symm).symm) (by simp)]
            exact List.countP_le_length.trans
              (by rw [length_clippedUserEntries]; exact min_le_right _ _)
  rw [arrayAvgWrap_def, arrayAvgWrap_def, ← sub_div, abs_div, abs_of_pos hK_pos]
  refine div_le_div_of_nonneg_right ?_ hK_pos.le
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (arrayMean (wrapAroundArrays D₁ mUB i) - arrayMean (wrapAroundArrays D₂ mUB i))|
        ≤ ∑ i, |arrayMean (wrapAroundArrays D₁ mUB i) - arrayMean (wrapAroundArrays D₂ mUB i)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((wrapAroundArrays D₁ mUB i).countP p : ℝ) * U / (mUB : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((∑ i, ((wrapAroundArrays D₁ mUB i).countP p : ℝ)) * U) / (mUB : ℝ) := by
          rw [← Finset.sum_div, ← Finset.sum_mul]
    _ ≤ ((mUB : ℝ) * U) / (mUB : ℝ) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hcount_sum) hU) hmUB_pos.le
    _ = U := by field_simp [hmUB_pos.ne']

/-- Sharp upper bound on the user-level sensitivity of `arrayAvgWrap`: `≤ U / K`. -/
theorem userLevelSensitivity_arrayAvgWrap_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    {mUB : ℕ} (hmUB : 0 < mUB) (hK : 0 < wrapAroundArrayCount m mUB) :
    userLevelSensitivity U (arrayAvgWrap (m := m) mUB) ≤
      U / (wrapAroundArrayCount m mUB : ℝ) :=
  userLevelSensitivity_le (div_nonneg hU (Nat.cast_nonneg _)) fun _ _ h1 h2 hnbr ↦
    abs_arrayAvgWrap_sub_le hU hmUB hK h1 h2 hnbr

/-- Exact user-level sensitivity of `arrayAvgWrap` whenever `0 < mUB ≤ m^★` and `0 < U`: `U / K`. -/
theorem userLevelSensitivity_arrayAvgWrap_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) :
    userLevelSensitivity U (arrayAvgWrap (m := m) mUB) =
      U / (wrapAroundArrayCount m mUB : ℝ) := by
  have hK := wrapAroundArrayCount_pos hL m hmUB hle
  refine le_antisymm (userLevelSensitivity_arrayAvgWrap_le hU.le hmUB hK) ?_
  let ℓ₀ := sortedUserPerm m ⟨0, hL⟩
  obtain ⟨D₁, D₂, h1, h2, hnbr, hD10, hD20, hother⟩ :=
    exists_userLevelNeighbors_of_pos hL hU (hm ℓ₀)
  have hm0 : min (m ℓ₀) mUB = mUB :=
    min_eq_right (by rw [sortedUserPerm_zero_eq_max hL m]; exact hle)
  have hrange : List.finRange L = ⟨0, hL⟩ ::
      (List.finRange (L - 1)).map fun k ↦ ⟨k.1 + 1, by omega⟩ :=
    List.ext_getElem (by simp; omega) fun k hk1 _ ↦ by
      ext; rcases k with _ | k; · simp
      · simp only [List.length_finRange] at hk1; simp
  have hwrap0 : ∀ (D : UserDatabase m) (c : ℝ), D ℓ₀ = (fun _ ↦ c) →
      arrayMean (wrapAroundArrays D mUB ⟨0, hK⟩) = c := fun D c hDc ↦ by
    have hslice : wrapAroundArrays D mUB ⟨0, hK⟩ = clippedUserEntries D mUB ℓ₀ := by
      rw [wrapAroundArrays_eq_slice D hmUB ⟨0, hK⟩, Nat.zero_mul, List.drop_zero]
      change ((List.finRange L).flatMap _).take mUB = _
      rw [hrange, List.flatMap_cons]; exact List.take_left' (by rw [length_clippedUserEntries, hm0])
    refine arrayMean_of_const _ hmUB
      (by rw [hslice, length_clippedUserEntries, hm0]) c fun e he ↦ ?_
    rw [hslice] at he; change e ∈ (List.finRange _).map _ at he
    rcases List.mem_map.mp he with ⟨_, _, rfl⟩; exact congrFun hDc _
  have hwrap_gt : ∀ i : Fin (wrapAroundArrayCount m mUB), i ≠ ⟨0, hK⟩ →
      arrayMean (wrapAroundArrays D₁ mUB i) = arrayMean (wrapAroundArrays D₂ mUB i) := fun i hi ↦ by
    have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
    have hrel := list_forall₂_take mUB (list_forall₂_drop (i.1 * mUB)
      (sortedClippedStream_forall₂_of_ne D₁ D₂ mUB ℓ₀
        (fun ℓ hℓ ↦ (hother ℓ hℓ).1.trans (hother ℓ hℓ).2.symm)))
    rw [← wrapAroundArrays_eq_slice D₁ hmUB i, ← wrapAroundArrays_eq_slice D₂ hmUB i] at hrel
    have hno : ∀ e ∈ wrapAroundArrays D₁ mUB i, e.user ≠ ℓ₀ := fun e he heu ↦ by
      rw [wrapAroundArrays_eq_slice D₁ hmUB i] at he
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
      have hj_lt : j < mUB := lt_of_lt_of_le (by simpa using hj) (min_le_left _ _)
      have hmul : wrapAroundArrayCount m mUB * mUB ≤ clippedSampleSum m mUB := by
        rw [wrapAroundArrayCount_def, mul_comm]; exact Nat.mul_div_le _ _
      have hk_lt : i.1 * mUB + j < (sortedClippedStream D₁ mUB).length := by
        rw [length_sortedClippedStream]
        have : i.1 + 1 ≤ wrapAroundArrayCount m mUB := i.2; nlinarith
      have hget : (((sortedClippedStream D₁ mUB).drop (i.1 * mUB)).take mUB)[j] =
          (sortedClippedStream D₁ mUB)[i.1 * mUB + j] := by
        rw [List.getElem_take, List.getElem_drop]
      have hmem : (sortedClippedStream D₁ mUB)[i.1 * mUB + j] ∈
          ((List.finRange (L - 1)).map fun k ↦ ⟨k.1 + 1, by omega⟩).flatMap
            fun s ↦ clippedUserEntries D₁ mUB (sortedUserPerm m s) := by
        change ((List.finRange L).flatMap _)[i.1 * mUB + j] ∈ _
        simp_rw [hrange, List.flatMap_cons]
        rw [List.getElem_append_right (by rw [length_clippedUserEntries, hm0]; nlinarith)]
        exact List.getElem_mem _
      rcases List.mem_flatMap.mp hmem with ⟨s, hs, hse⟩
      rcases List.mem_map.mp hs with ⟨k, _, rfl⟩
      change _ ∈ (List.finRange _).map _ at hse; rcases List.mem_map.mp hse with ⟨_, _, h_eq⟩
      have heu' : sortedUserPerm m ⟨k.1 + 1, by omega⟩ = ℓ₀ := by
        have h1 := congrArg ArrayEntry.user h_eq; dsimp at h1; rw [h1, ← hget]; exact heu
      have hinj := congrArg Fin.val ((sortedUserPerm m).injective heu'); dsimp at hinj; omega
    rw [binArray_eq_of_forall₂_ne hrel hno]
  have hdiff : |arrayAvgWrap mUB D₁ - arrayAvgWrap mUB D₂| =
      U / (wrapAroundArrayCount m mUB : ℝ) := by
    rw [arrayAvgWrap_def, arrayAvgWrap_def, ← sub_div, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single ⟨0, hK⟩ (fun i _ hi ↦ by rw [hwrap_gt i hi, sub_self]) (by simp),
      hwrap0 D₁ U hD10, hwrap0 D₂ 0 hD20, sub_zero]
    exact abs_of_nonneg (div_nonneg hU.le (Nat.cast_nonneg _))
  rw [← hdiff]; exact le_userLevelSensitivity (fun _ _ ha hb hnab ↦
    abs_arrayAvgWrap_sub_le hU.le hmUB hK ha hb hnab) h1 h2 hnbr

/-- Refutation of the doubled sensitivity formula:
`userLevelSensitivity U (arrayAvgWrap mUB) < 2 * U / K`. -/
theorem userLevelSensitivity_arrayAvgWrap_lt_two_mul {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 < U)
    {mUB : ℕ} (hmUB : 0 < mUB) (hK : 0 < wrapAroundArrayCount m mUB) :
    userLevelSensitivity U (arrayAvgWrap (m := m) mUB) <
      2 * U / (wrapAroundArrayCount m mUB : ℝ) :=
  (userLevelSensitivity_arrayAvgWrap_le hU.le hmUB hK).trans_lt
    (div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hK))

/-- Exact user-level sensitivity of `arrayAvgBest`: `U / bestFitCount m mUB`. -/
theorem userLevelSensitivity_arrayAvgBest_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) :
    userLevelSensitivity U (arrayAvgBest (m := m) mUB) = U / (bestFitCount m mUB : ℝ) := by
  simpa using bestFitAvg_sensitivity_eq hL hm hU hmUB hle id (arrayAvgBest mUB)
    (fun D ↦ by simp [arrayAvgBest_def]) 0 U le_rfl hU.le le_rfl
    (fun x y hx hy ↦ by dsimp; rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
    rfl rfl

/-- Counterexample refuting strict separation between `BestFit` and `WrapAround` sensitivities:
for `L = 2`, `m = ![4, 4]`, `mUB = 4`, both equal `U / 2`. -/
theorem not_userLevelSensitivity_arrayAvgBest_lt_wrap {U : ℝ} (hU : 0 < U) :
    let m : Fin 2 → ℕ := ![4, 4]
    userLevelSensitivity U (arrayAvgBest (m := m) 4) =
      userLevelSensitivity U (arrayAvgWrap (m := m) 4) := by
  intro m
  have hm : ∀ ℓ : Fin 2, 0 < m ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
  have hmax : maxUserSamples m = 4 :=
    le_antisymm ((maxUserSamples_le_iff (by decide) m 4).mpr fun ℓ ↦ by fin_cases ℓ <;> rfl)
      (le_maxUserSamples m 0)
  have hK : wrapAroundArrayCount m 4 = 2 := by
    rw [wrapAroundArrayCount_def, clippedSampleSum_def, Fin.sum_univ_two]; decide
  have hKbar : bestFitCount m 4 = 2 := le_antisymm (bestFitCount_le_users m 4)
    (by simpa [hK] using wrapAroundArrayCount_le_bestFitCount m (by decide : 0 < 4))
  rw [userLevelSensitivity_arrayAvgBest_eq (by decide) hm hU (by decide) (by rw [hmax]),
    userLevelSensitivity_arrayAvgWrap_eq (by decide) hm hU (by decide) (by rw [hmax]), hK, hKbar]

/-- `Array-Averaging` mechanism with `WrapAround` grouping using true sensitivity. -/
noncomputable def arrayAvgWrapMechanism {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (mUB : ℕ) (ε : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  laplaceMechanism (arrayAvgWrap mUB) (userLevelSensitivity U (arrayAvgWrap (m := m) mUB)) ε D

/-- `Array-Averaging` mechanism with `BestFit` grouping. -/
noncomputable def arrayAvgBestMechanism {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (mUB : ℕ) (ε : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  laplaceMechanism (arrayAvgBest mUB) (userLevelSensitivity U (arrayAvgBest (m := m) mUB)) ε D

/-- User-level differential privacy of `arrayAvgWrapMechanism`. -/
theorem isUserLevelDP_arrayAvgWrapMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) :
    UserLevelDP U (arrayAvgWrapMechanism (m := m) U mUB ε) ε := by
  have hK := wrapAroundArrayCount_pos hL m hmUB hle
  have hΔ : 0 < userLevelSensitivity U (arrayAvgWrap (m := m) mUB) := by
    rw [userLevelSensitivity_arrayAvgWrap_eq hL hm hU hmUB hle]
    exact div_pos hU (Nat.cast_pos.mpr hK)
  exact isUserLevelDP_laplaceMechanism U (arrayAvgWrap mUB) hε hΔ

/-- User-level differential privacy also holds when `Laplace` noise uses scale `2 * U / (K * ε)`. -/
theorem isUserLevelDP_arrayAvgWrapPaperScale {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (_hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) :
    UserLevelDP U (laplaceMechanism (arrayAvgWrap (m := m) mUB)
      (2 * U / (wrapAroundArrayCount m mUB : ℝ)) ε) ε := by
  have hK := wrapAroundArrayCount_pos hL m hmUB hle
  have hK_pos : (0 : ℝ) < wrapAroundArrayCount m mUB := Nat.cast_pos.mpr hK
  refine isUserLevelDP_laplaceMechanism_of_le U (arrayAvgWrap mUB)
    (div_pos (mul_pos two_pos hU) hK_pos) hε fun _ _ h1 h2 hnbr ↦ ?_
  exact (abs_arrayAvgWrap_sub_le hU.le hmUB hK h1 h2 hnbr).trans
    (div_le_div_of_nonneg_right (by linarith) hK_pos.le)

/-- User-level differential privacy of `arrayAvgBestMechanism`. -/
theorem isUserLevelDP_arrayAvgBestMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) :
    UserLevelDP U (arrayAvgBestMechanism (m := m) U mUB ε) ε := by
  have hΔ : 0 < userLevelSensitivity U (arrayAvgBest (m := m) mUB) := by
    rw [userLevelSensitivity_arrayAvgBest_eq hL hm hU hmUB hle]
    exact div_pos hU (Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB))
  exact isUserLevelDP_laplaceMechanism U (arrayAvgBest mUB) hε hΔ

/-- Proxy sensitivity `U * mUB / ∑ ℓ, min (m ℓ) mUB` for `Array-Averaging`. -/
noncomputable def approxArrayAvgSens {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (mUB : ℕ) : ℝ :=
  U * (mUB : ℝ) / (clippedSampleSum m mUB : ℝ)

lemma approxArrayAvgSens_def {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (mUB : ℕ) :
    approxArrayAvgSens U m mUB = U * (mUB : ℝ) / (clippedSampleSum m mUB : ℝ) := rfl

private lemma clippedSampleSum_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {mUB : ℕ} (hmUB : 0 < mUB) : 0 < clippedSampleSum m mUB := by
  rw [clippedSampleSum_def]
  exact Finset.sum_pos (fun ℓ _ ↦ lt_min (hm ℓ) hmUB) ⟨⟨0, hL⟩, Finset.mem_univ _⟩

lemma userLevelSensitivity_arrayAvgBest_le_approxArrayAvgSens {L : ℕ} (hL : 0 < L)
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) :
    userLevelSensitivity U (arrayAvgBest (m := m) mUB) ≤ approxArrayAvgSens U m mUB := by
  rw [userLevelSensitivity_arrayAvgBest_eq hL hm hU hmUB hle, approxArrayAvgSens_def,
    div_le_div_iff₀ (Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB))
      (Nat.cast_pos.mpr (clippedSampleSum_pos hL hm hmUB))]
  have : (clippedSampleSum m mUB : ℝ) ≤ (bestFitCount m mUB : ℝ) * (mUB : ℝ) := by
    exact_mod_cast clippedSampleSum_le_bestFitCount_mul m mUB
  nlinarith

end ArrayAveragingAlgorithm

section SensitivityComparisonsAndMedian

/-- Sensitivity comparison between `Baseline` and `Array-Averaging`:
for `0 < mUB ≤ m^★`, `approxArrayAvgSens U m mUB ≤ userLevelSensitivity U sampleAverage`. -/
theorem approxArrayAvgSens_le_sampleAverage {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) :
    approxArrayAvgSens U m mUB ≤ userLevelSensitivity U (sampleAverage (m := m)) := by
  rw [approxArrayAvgSens_def, userLevelSensitivity_sampleAverage hL hm hU,
    div_le_div_iff₀ (Nat.cast_pos.mpr (clippedSampleSum_pos hL hm hmUB))
      (Nat.cast_pos.mpr (totalSamples_pos hL hm))]
  have hsum : (mUB : ℝ) * (totalSamples m : ℝ) ≤
      (maxUserSamples m : ℝ) * (clippedSampleSum m mUB : ℝ) := by
    exact_mod_cast calc
      mUB * totalSamples m = ∑ ℓ : Fin L, mUB * m ℓ := by rw [totalSamples_def, Finset.mul_sum]
      _ ≤ ∑ ℓ : Fin L, maxUserSamples m * min (m ℓ) mUB := Finset.sum_le_sum fun ℓ _ ↦ by
        by_cases hlt : m ℓ ≤ mUB
        · rw [min_eq_left hlt]; exact Nat.mul_le_mul_right _ hle
        · rw [min_eq_right (Nat.le_of_not_ge hlt), mul_comm (maxUserSamples m) mUB]
          exact Nat.mul_le_mul_left mUB (le_maxUserSamples m ℓ)
      _ = maxUserSamples m * clippedSampleSum m mUB := by rw [clippedSampleSum_def, Finset.mul_sum]
  nlinarith

/-- Optimal sensitivity gain factor `m^★ * L / ∑ ℓ, m ℓ`. -/
noncomputable def optGain {L : ℕ} (m : Fin L → ℕ) : ℝ :=
  (maxUserSamples m : ℝ) * (L : ℝ) / (totalSamples m : ℝ)

lemma optGain_def {L : ℕ} (m : Fin L → ℕ) :
    optGain m = (maxUserSamples m : ℝ) * (L : ℝ) / (totalSamples m : ℝ) := rfl

lemma one_le_optGain {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) : 1 ≤ optGain m := by
  rw [optGain_def, one_le_div (Nat.cast_pos.mpr (totalSamples_pos hL hm))]
  exact_mod_cast (Finset.sum_le_sum fun ℓ _ ↦ le_maxUserSamples m ℓ).trans_eq (by simp [mul_comm])

/-- Exact formula for the sensitivity gain ratio in terms of `m^★ / mUB`. -/
theorem sampleAverage_div_approxArrayAvgSens_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB) :
    userLevelSensitivity U (sampleAverage (m := m)) / approxArrayAvgSens U m mUB =
      ((maxUserSamples m : ℝ) / (mUB : ℝ)) / (totalSamples m : ℝ) *
        (clippedSampleSum m mUB : ℝ) := by
  rw [userLevelSensitivity_sampleAverage hL hm hU, approxArrayAvgSens_def]
  have h1 : (totalSamples m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (totalSamples_pos hL hm).ne'
  have h2 : (mUB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmUB.ne'
  have h3 : (clippedSampleSum m mUB : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (clippedSampleSum_pos hL hm hmUB).ne'
  field_simp [hU.ne']

/-- Upper bound `Δ_f / \tilde{Δ}_{f_{arr}} ≤ min (m^★ / mUB) (optGain m)`. -/
theorem sampleAverage_div_approxArrayAvgSens_le {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB) :
    userLevelSensitivity U (sampleAverage (m := m)) / approxArrayAvgSens U m mUB ≤
      min ((maxUserSamples m : ℝ) / (mUB : ℝ)) (optGain m) := by
  rw [sampleAverage_div_approxArrayAvgSens_eq hL hm hU hmUB, optGain_def]
  have htot : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hmub : (0 : ℝ) < mUB := Nat.cast_pos.mpr hmUB
  have hc : 0 ≤ (maxUserSamples m : ℝ) / (mUB : ℝ) / (totalSamples m : ℝ) := by positivity
  refine le_min
    ((mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr
      (clippedSampleSum_le_totalSamples m mUB)) hc).trans_eq (by field_simp [htot.ne']))
    ((mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ).mpr
      (clippedSampleSum_le_mul m mUB)).trans_eq (Nat.cast_mul L mUB)) hc).trans_eq
      (by field_simp [hmub.ne', htot.ne']))

/-- Characterization of attaining the `m^★ / mUB` branch of the sensitivity gain ratio. -/
theorem sampleAverage_div_approxArrayAvgSens_eq_alpha_iff {L : ℕ} (hL : 0 < L)
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB) :
    userLevelSensitivity U (sampleAverage (m := m)) / approxArrayAvgSens U m mUB =
        (maxUserSamples m : ℝ) / (mUB : ℝ) ↔ ∀ ℓ : Fin L, m ℓ ≤ mUB := by
  rw [sampleAverage_div_approxArrayAvgSens_eq hL hm hU hmUB]
  have h1 : (totalSamples m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (totalSamples_pos hL hm)).ne'
  have h2 : (mUB : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmUB).ne'
  have h3 : (maxUserSamples m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (maxUserSamples_pos hL hm)).ne'
  have heq : (((maxUserSamples m : ℝ) / (mUB : ℝ)) / (totalSamples m : ℝ) *
        (clippedSampleSum m mUB : ℝ) = (maxUserSamples m : ℝ) / (mUB : ℝ)) ↔
      clippedSampleSum m mUB = totalSamples m :=
    ⟨fun h ↦ by
      have hmul := congrArg (· * ((totalSamples m : ℝ) * (mUB : ℝ) / (maxUserSamples m : ℝ))) h
      field_simp [h1, h2, h3] at hmul; exact_mod_cast hmul,
     fun h ↦ by rw [h]; field_simp [h1]⟩
  rw [heq, clippedSampleSum_def, totalSamples_def]
  refine ⟨fun hsum ℓ ↦ ?_, fun hle ↦ Finset.sum_congr rfl fun ℓ _ ↦ min_eq_left (hle ℓ)⟩
  by_contra hgt
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ ↦ min_le_left (m i) mUB)
    ⟨ℓ, Finset.mem_univ ℓ, by omega⟩
  omega

/-- Under `mUB ≤ m^★`, attaining `Δ_f / \tilde{Δ}_{f_{arr}} = m^★ / mUB` iff `mUB = m^★`. -/
theorem sampleAverage_div_approxArrayAvgSens_eq_alpha_iff_of_le {L : ℕ} (hL : 0 < L)
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) :
    userLevelSensitivity U (sampleAverage (m := m)) / approxArrayAvgSens U m mUB =
        (maxUserSamples m : ℝ) / (mUB : ℝ) ↔ mUB = maxUserSamples m := by
  rw [sampleAverage_div_approxArrayAvgSens_eq_alpha_iff hL hm hU hmUB,
    ← maxUserSamples_le_iff hL m mUB]
  exact ⟨fun h ↦ le_antisymm hle h, fun h ↦ h.symm.le⟩

/-- Characterization of attaining the `optGain m` branch of the sensitivity gain ratio. -/
theorem sampleAverage_div_approxArrayAvgSens_eq_optGain_iff {L : ℕ} (hL : 0 < L)
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB) :
    userLevelSensitivity U (sampleAverage (m := m)) / approxArrayAvgSens U m mUB = optGain m ↔
      ∀ ℓ : Fin L, mUB ≤ m ℓ := by
  rw [sampleAverage_div_approxArrayAvgSens_eq hL hm hU hmUB, optGain_def]
  have h1 : (totalSamples m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (totalSamples_pos hL hm)).ne'
  have h2 : (mUB : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmUB).ne'
  have h3 : (maxUserSamples m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (maxUserSamples_pos hL hm)).ne'
  have heq : (((maxUserSamples m : ℝ) / (mUB : ℝ)) / (totalSamples m : ℝ) *
        (clippedSampleSum m mUB : ℝ) = (maxUserSamples m : ℝ) * (L : ℝ) / (totalSamples m : ℝ)) ↔
      clippedSampleSum m mUB = L * mUB :=
    ⟨fun h ↦ by
      have hmul := congrArg (· * ((totalSamples m : ℝ) * (mUB : ℝ) / (maxUserSamples m : ℝ))) h
      field_simp [h1, h2, h3] at hmul; rw [mul_comm (mUB : ℝ) (L : ℝ)] at hmul; exact_mod_cast hmul,
     fun h ↦ by rw [h]; push_cast; field_simp [h2, h1]⟩
  rw [heq, clippedSampleSum_def]
  refine ⟨fun hsum ℓ ↦ ?_, fun hge ↦
    (Finset.sum_congr rfl fun ℓ _ ↦ min_eq_right (hge ℓ)).trans (by simp)⟩
  by_contra hgt
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ ↦ min_le_right (m i) mUB)
    ⟨ℓ, Finset.mem_univ ℓ, by omega⟩
  simp at hlt; omega

/-- Under `m_⋆ ≤ mUB`, attaining `Δ_f / \tilde{Δ}_{f_{arr}} = optGain m` iff `mUB = m_⋆`. -/
theorem sampleAverage_div_approxArrayAvgSens_eq_optGain_iff_of_ge {L : ℕ} (hL : 0 < L)
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB)
    (hge : minUserSamples m ≤ mUB) :
    userLevelSensitivity U (sampleAverage (m := m)) / approxArrayAvgSens U m mUB = optGain m ↔
      mUB = minUserSamples m := by
  rw [sampleAverage_div_approxArrayAvgSens_eq_optGain_iff hL hm hU hmUB,
    ← le_minUserSamples_iff hL m mUB]
  exact ⟨fun h ↦ le_antisymm h hge, fun h ↦ h.le⟩

/-- Floored median sample count `⌊med(m_1, ..., m_L)⌋₊`. -/
noncomputable def medianUserSamples {L : ℕ} [NeZero L] (m : Fin L → ℕ) : ℕ :=
  Nat.floor (centralSampleMedian fun ℓ : Fin L ↦ (m ℓ : ℝ))

lemma medianUserSamples_pos {L : ℕ} [NeZero L] {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    0 < medianUserSamples m := by
  rw [medianUserSamples, Nat.floor_pos]
  exact le_centralSampleMedian_of_forall_le fun ℓ ↦ by exact_mod_cast hm ℓ

lemma minUserSamples_le_medianUserSamples {L : ℕ} [NeZero L] (m : Fin L → ℕ) :
    minUserSamples m ≤ medianUserSamples m := by
  rw [medianUserSamples, Nat.le_floor_iff
    (centralSampleMedian_nonneg_of_forall_nonneg fun _ ↦ Nat.cast_nonneg _)]
  exact le_centralSampleMedian_of_forall_le fun ℓ ↦ Nat.cast_le.mpr (minUserSamples_le m ℓ)

lemma medianUserSamples_le_maxUserSamples {L : ℕ} [NeZero L] (m : Fin L → ℕ) :
    medianUserSamples m ≤ maxUserSamples m :=
  Nat.cast_le.mp ((Nat.floor_le (centralSampleMedian_nonneg_of_forall_nonneg
    fun _ ↦ Nat.cast_nonneg _)).trans (centralSampleMedian_le_of_forall_le
      fun ℓ ↦ Nat.cast_le.mpr (le_maxUserSamples m ℓ)))

lemma card_ge_medianUserSamples_ge_ceil_half {L : ℕ} [NeZero L] (m : Fin L → ℕ) :
    (L + 1) / 2 ≤ (Finset.univ.filter fun ℓ : Fin L ↦ medianUserSamples m ≤ m ℓ).card := by
  refine (card_ge_centralSampleMedian_ge_ceil_half (fun ℓ : Fin L ↦ (m ℓ : ℝ))).trans
    (Finset.card_le_card fun ℓ hℓ ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
  exact Nat.cast_le.mp ((Nat.floor_le (centralSampleMedian_nonneg_of_forall_nonneg
    fun _ ↦ Nat.cast_nonneg _)).trans hℓ)

/-- Real-parameterized proxy sensitivity `\tilde{Δ}_{f_{arr}}` allowing real-valued caps `mUB`. -/
noncomputable def approxArrayAvgSensReal {L : ℕ} (U : ℝ) (m : Fin L → ℕ) (mUB : ℝ) : ℝ :=
  U * mUB / ∑ ℓ : Fin L, min (m ℓ : ℝ) mUB

private lemma half_optGain_le_ratio_of_card_ge_ceil_half {L : ℕ} (hL : 0 < L)
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {mUB s : ℝ} (hmUB : 0 < mUB)
    (hcard : (L : ℝ) / 2 * mUB ≤ s) :
    optGain m / 2 ≤ ((maxUserSamples m : ℝ) / mUB) / (totalSamples m : ℝ) * s := by
  have htot_ne : (totalSamples m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (totalSamples_pos hL hm)).ne'
  rw [optGain_def, show (maxUserSamples m : ℝ) * (L : ℝ) / (totalSamples m : ℝ) / 2 =
    ((maxUserSamples m : ℝ) / mUB) / (totalSamples m : ℝ) * ((L : ℝ) / 2 * mUB) by
    field_simp [hmUB.ne', htot_ne]]
  exact mul_le_mul_of_nonneg_left hcard (by positivity)

/-- Real-valued median sensitivity gain bound:
`centralSampleMedian` achieves gain `≥ optGain m / 2`. -/
theorem sampleAverage_div_approxArrayAvgSensReal_median_ge_half_optGain {L : ℕ} [NeZero L]
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) :
    let mUB := centralSampleMedian (fun ℓ : Fin L ↦ (m ℓ : ℝ))
    optGain m / 2 ≤ userLevelSensitivity U (sampleAverage (m := m)) /
      approxArrayAvgSensReal U m mUB := by
  intro mUB
  have hL : 0 < L := NeZero.pos L
  have hmUB_pos : 0 < mUB := centralSampleMedian_pos_of_forall_pos fun ℓ ↦ Nat.cast_pos.mpr (hm ℓ)
  have htot_ne : (totalSamples m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (totalSamples_pos hL hm)).ne'
  have hsum_ne : (∑ ℓ : Fin L, min (m ℓ : ℝ) mUB) ≠ 0 := (Finset.sum_pos
    (fun ℓ _ ↦ lt_min (Nat.cast_pos.mpr (hm ℓ)) hmUB_pos) Finset.univ_nonempty).ne'
  rw [userLevelSensitivity_sampleAverage hL hm hU, approxArrayAvgSensReal,
    show (U * (maxUserSamples m : ℝ) / (totalSamples m : ℝ)) /
        (U * mUB / ∑ ℓ : Fin L, min (m ℓ : ℝ) mUB) =
      ((maxUserSamples m : ℝ) / mUB) / (totalSamples m : ℝ) * ∑ ℓ : Fin L, min (m ℓ : ℝ) mUB by
      field_simp [hU.ne', htot_ne, hmUB_pos.ne', hsum_ne]]
  let S := Finset.univ.filter fun ℓ : Fin L ↦ mUB ≤ (m ℓ : ℝ)
  have hcard : (L + 1) / 2 ≤ S.card :=
    card_ge_centralSampleMedian_ge_ceil_half (fun ℓ : Fin L ↦ (m ℓ : ℝ))
  have hL_half : (L : ℝ) / 2 ≤ (S.card : ℝ) := by
    have : (L : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast (by omega : L ≤ 2 * S.card)
    linarith
  refine half_optGain_le_ratio_of_card_ge_ceil_half hL hm hmUB_pos (calc
    (L : ℝ) / 2 * mUB ≤ (S.card : ℝ) * mUB := mul_le_mul_of_nonneg_right hL_half hmUB_pos.le
    _ = ∑ _ℓ ∈ S, mUB := by simp [mul_comm]
    _ = ∑ ℓ ∈ S, min (m ℓ : ℝ) mUB :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ (min_eq_right (Finset.mem_filter.mp hℓ).2).symm
    _ ≤ ∑ ℓ : Fin L, min (m ℓ : ℝ) mUB :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_min (Nat.cast_nonneg _) hmUB_pos.le)

/-- General Lemma III.2 (`alg.tex:165-179`): any positive integer threshold `mUB` that at least
`⌈L / 2⌉ = (L + 1) / 2` users attain (`mUB ≤ m ℓ`) achieves sensitivity gain `≥ optGain m / 2`.
This covers both floored (`⌊med(m)⌋₊`) and ceiled (`⌈med(m)⌉₊`) median choices. -/
theorem sampleAverage_div_approxArrayAvgSens_ge_half_optGain_of_card_ge {L : ℕ} (hL : 0 < L)
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {mUB : ℕ} (hmUB : 0 < mUB)
    (hcard : (L + 1) / 2 ≤ (Finset.univ.filter fun ℓ : Fin L ↦ mUB ≤ m ℓ).card) :
    optGain m / 2 ≤ userLevelSensitivity U (sampleAverage (m := m)) /
      approxArrayAvgSens U m mUB := by
  have hmUB_pos : (0 : ℝ) < mUB := Nat.cast_pos.mpr hmUB
  rw [sampleAverage_div_approxArrayAvgSens_eq hL hm hU hmUB]
  set S := Finset.univ.filter fun ℓ : Fin L ↦ mUB ≤ m ℓ
  have hL_half : (L : ℝ) / 2 ≤ (S.card : ℝ) := by
    have : (L : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast (by omega : L ≤ 2 * S.card)
    linarith
  refine half_optGain_le_ratio_of_card_ge_ceil_half hL hm hmUB_pos (calc
    (L : ℝ) / 2 * (mUB : ℝ) ≤ (S.card : ℝ) * (mUB : ℝ) :=
      mul_le_mul_of_nonneg_right hL_half hmUB_pos.le
    _ ≤ (clippedSampleSum m mUB : ℝ) := by
      exact_mod_cast (calc
        S.card * mUB = ∑ _ℓ ∈ S, mUB := by simp [mul_comm]
        _ = ∑ ℓ ∈ S, min (m ℓ) mUB :=
            Finset.sum_congr rfl fun ℓ hℓ ↦ (min_eq_right (Finset.mem_filter.mp hℓ).2).symm
        _ ≤ clippedSampleSum m mUB :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _))

/-- Integer median sensitivity gain bound: `medianUserSamples m` achieves gain `≥ optGain m / 2`. -/
theorem sampleAverage_div_approxArrayAvgSens_median_ge_half_optGain {L : ℕ} [NeZero L]
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) :
    optGain m / 2 ≤ userLevelSensitivity U (sampleAverage (m := m)) /
      approxArrayAvgSens U m (medianUserSamples m) :=
  sampleAverage_div_approxArrayAvgSens_ge_half_optGain_of_card_ge (NeZero.pos L) hm hU
    (medianUserSamples_pos hm) (card_ge_medianUserSamples_ge_ceil_half m)

/-- Ceiled integer median sensitivity gain bound: `⌈centralSampleMedian m⌉₊` also achieves gain
`≥ optGain m / 2` (`alg.tex:165-179`). -/
theorem sampleAverage_div_approxArrayAvgSens_ceil_median_ge_half_optGain {L : ℕ} [NeZero L]
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) :
    let mCeil := Nat.ceil (centralSampleMedian fun ℓ : Fin L ↦ (m ℓ : ℝ))
    optGain m / 2 ≤ userLevelSensitivity U (sampleAverage (m := m)) /
      approxArrayAvgSens U m mCeil := by
  intro mCeil
  have hL : 0 < L := NeZero.pos L
  have hm_pos_real : ∀ ℓ : Fin L, (0 : ℝ) < m ℓ := fun ℓ ↦ Nat.cast_pos.mpr (hm ℓ)
  have hmed_pos : 0 < centralSampleMedian (fun ℓ : Fin L ↦ (m ℓ : ℝ)) :=
    centralSampleMedian_pos_of_forall_pos hm_pos_real
  have hmCeil_pos : 0 < mCeil := Nat.ceil_pos.mpr hmed_pos
  have hcard : (L + 1) / 2 ≤ (Finset.univ.filter fun ℓ : Fin L ↦ mCeil ≤ m ℓ).card := by
    refine (card_ge_centralSampleMedian_ge_ceil_half (fun ℓ : Fin L ↦ (m ℓ : ℝ))).trans
      (Finset.card_le_card fun ℓ hℓ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ ⊢
    exact Nat.ceil_le.mpr hℓ
  exact sampleAverage_div_approxArrayAvgSens_ge_half_optGain_of_card_ge hL hm hU hmCeil_pos hcard

end SensitivityComparisonsAndMedian

end Papers.arxiv_2401_15906

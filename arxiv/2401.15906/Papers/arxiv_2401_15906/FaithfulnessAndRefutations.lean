module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   Prajjwal Gupta, Aditya Vikram Singh, Novoneel Chakraborty, Abhay Sharma, "Mean Estimation
   with User-Level Privacy for Spatio-Temporal IoT Datasets", arXiv:2401.15906 (v7),
   https://arxiv.org/abs/2401.15906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15906.Scaling
public import Papers.arxiv_2401_15906.OptArrayAveraging

import Mathlib.Tactic.FinCases

/-!
# Faithfulness Bridges, Non-Vacuity Witnesses, and Case-2 Refutations

Completes `arXiv:2401.15906v7` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): measure-real DP equivalence, unique `BestFit` user placement, `Array-Averaging`
and `PrivateInterval` sensitivity refutations and witnesses, exact Gibbs grid probabilities,
`ubOptimLevy` evaluations and Lemma IV.2 refutations, Section V full-array bridges and minimizer
monotonicity, and Section VI Lemma VI.2 / Step (ii) refutations.
-/

public section

namespace Papers.arxiv_2401_15906

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped BigOperators ENNReal NNReal

section PreliminariesAndGroupingBridges

/-- Measure-real equivalence for `UserLevelDP` on finite-measure mechanisms (`prelim.tex:31-36`). -/
theorem userLevelDP_iff_measureReal {L : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (M : UserDatabase m → Measure ℝ) (ε : ℝ)
    (hfin : ∀ D : UserDatabase m, InBoundedRange U D → IsFiniteMeasure (M D)) :
    UserLevelDP U M ε ↔
      ∀ ⦃D₁ D₂ : UserDatabase m⦄, InBoundedRange U D₁ → InBoundedRange U D₂ →
        UserLevelNeighbors D₁ D₂ → ∀ Y : Set ℝ, MeasurableSet Y →
          (M D₁).real Y ≤ Real.exp ε * (M D₂).real Y := by
  rw [userLevelDP_def]
  refine ⟨fun h D₁ D₂ h1 h2 hnbr Y hY ↦ ((approxIndistinguishableReal_iff ε 0 _ _).mp
    ((h h1 h2 hnbr).approxIndistinguishableReal hY)).1.trans_eq (add_zero _),
    fun h D₁ D₂ h1 h2 hnbr ↦ ?_⟩
  have _ := hfin D₁ h1; have _ := hfin D₂ h2
  rw [isApproxIndistinguishable_iff_forall]
  intro Y hY; rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨h h1 h2 hnbr Y hY, h h2 h1 hnbr.symm Y hY⟩

private lemma bestFitBinsPrefix_succ_eq' {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    {t : ℕ} (ht_lt : t < L) :
    bestFitBinsPrefix D mUB (t + 1) = bestFitStep mUB (bestFitBinsPrefix D mUB t)
      (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)) := by
  have hget : (List.finRange L)[t]? = some ⟨t, ht_lt⟩ := by
    rw [List.getElem?_eq_getElem (by simp [ht_lt])]; simp
  have htake : (List.finRange L).take (t + 1) = (List.finRange L).take t ++ [⟨t, ht_lt⟩] := by
    rw [List.take_add_one, hget]; rfl
  change (((List.finRange L).take (t + 1)).map _).foldl _ _ = _
  rw [htake, List.map_append, List.foldl_append]; rfl

private lemma mem_bestFitStep_of_mem {L : ℕ} (mUB : ℕ) (bins : Fin L → BinArray L)
    (xs : BinArray L) (j : Fin L) {e : ArrayEntry L} (he : e ∈ bins j) :
    e ∈ bestFitStep mUB bins xs j := by
  by_cases hc : (bestFitCandidates mUB xs.length bins).Nonempty
  · rw [bestFitStep_eq_of_nonempty mUB bins xs hc j]
    split_ifs with h
    · subst h; exact List.mem_append_left xs he
    · exact he
  · rw [bestFitStep_eq_of_empty mUB bins xs hc]; exact he

private lemma mem_bestFitBinsPrefix_add {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB t : ℕ)
    (j : Fin L) {e : ArrayEntry L} :
    ∀ d : ℕ, t + d ≤ L → e ∈ bestFitBinsPrefix D mUB t j →
      e ∈ bestFitBinsPrefix D mUB (t + d) j
  | 0, _, he => by simpa using he
  | d + 1, hd, he => by
    have htd : t + d < L := by omega
    rw [← Nat.add_assoc, bestFitBinsPrefix_succ_eq' D mUB htd]
    exact mem_bestFitStep_of_mem mUB _ _ j (mem_bestFitBinsPrefix_add D mUB t j d htd.le he)

/-- Every user `ℓ₀` with `0 < m ℓ₀` appears in a unique nonempty `BestFit` array (`alg.tex:24`). -/
theorem bestFitArrays_existsUnique_user {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    {mUB : ℕ} (hmUB : 0 < mUB) {ℓ₀ : Fin L} (hm0 : 0 < m ℓ₀) :
    ∃! i : Fin (bestFitArrayCount D mUB), ∃ e ∈ bestFitArrays D mUB i, e.user = ℓ₀ := by
  set k : ℕ := ((sortedUserPerm m).symm ℓ₀).1
  have hk : k < L := ((sortedUserPerm m).symm ℓ₀).2
  have hs₀ : sortedUserPerm m ⟨k, hk⟩ = ℓ₀ := Equiv.apply_symm_apply _ _
  let xs := clippedUserEntries D mUB (sortedUserPerm m ⟨k, hk⟩)
  have hxs_pos : 0 < xs.length := by
    rw [length_clippedUserEntries, hs₀]; exact lt_min hm0 hmUB
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
    (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hk) (bestFitBinsPrefix_inv D mUB hk.le).2)
  have hc : (bestFitCandidates mUB xs.length (bestFitBinsPrefix D mUB k)).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [(Finset.mem_filter.mp hi₀).2, List.length_nil, Nat.sub_zero, length_clippedUserEntries]
      exact min_le_right _ _⟩⟩
  let j := bestFitChooseIdx mUB xs.length (bestFitBinsPrefix D mUB k) hc
  have he₀_mem : xs[0] ∈ bestFitFinalBins D mUB j := by
    have hmem := mem_bestFitBinsPrefix_add D mUB (k + 1) j (L - (k + 1)) (by omega) (by
      rw [bestFitBinsPrefix_succ_eq' D mUB hk, bestFitStep_eq_of_nonempty _ _ _ hc j,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact List.mem_append_right _ (List.getElem_mem hxs_pos))
    rw [bestFitFinalBins_eq_prefix]
    rwa [show k + 1 + (L - (k + 1)) = L by omega] at hmem
  have he₀_user : xs[0].user = ℓ₀ := by
    rcases List.mem_map.mp (by simp [xs, hs₀] : xs[0] ∈ clippedUserEntries D mUB ℓ₀) with
      ⟨_, _, h⟩
    exact (congrArg ArrayEntry.user h).symm
  have hj_mem : j ∈ bestFitNonEmptyFinset D mUB :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.length_pos_of_mem he₀_mem⟩
  let iso := (bestFitNonEmptyFinset D mUB).orderIsoOfFin (bestFitArrayCount_def D mUB).symm
  let iStar := iso.symm ⟨j, hj_mem⟩
  have hiStar_eq : ((bestFitNonEmptyFinset D mUB).orderEmbOfFin
      (bestFitArrayCount_def D mUB).symm iStar) = j :=
    congrArg Subtype.val (iso.apply_symm_apply ⟨j, hj_mem⟩)
  refine ⟨iStar, ⟨xs[0], by rw [bestFitArrays_apply, hiStar_eq]; exact he₀_mem, he₀_user⟩, ?_⟩
  obtain ⟨j₀, hj₀⟩ := bestFitArrays_user_unique D mUB ℓ₀
  exact fun i hi ↦ (Finset.orderEmbOfFin _ _).injective ((hj₀ i hi).trans (hj₀ iStar
    ⟨xs[0], by rw [bestFitArrays_apply, hiStar_eq]; exact he₀_mem, he₀_user⟩).symm)

/-- Non-vacuity witness for Section II (`prelim.tex`): `L = 3`, `m = ![4, 2, 1]`, `U = 65`,
`ε = 1`, `δ = 1 / 10`. -/
theorem exists_preliminaries_standing_witness :
    ∃ (L : ℕ) (m : Fin L → ℕ) (U ε δ : ℝ) (D₁ D₂ : UserDatabase m),
      0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧ minUserSamples m < maxUserSamples m ∧
      0 < U ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧
      InBoundedRange U D₁ ∧ InBoundedRange U D₂ ∧ UserLevelNeighbors D₁ D₂ ∧
      0 < userLevelSensitivity U (sampleAverage (m := m)) ∧
      UserLevelDP U
        (laplaceMechanism (sampleAverage (m := m))
          (userLevelSensitivity U (sampleAverage (m := m))) ε) ε ∧
      (laplaceMechanism (sampleAverage (m := m))
        (userLevelSensitivity U (sampleAverage (m := m))) ε D₁).real
        {y : ℝ | userLevelSensitivity U (sampleAverage (m := m)) * Real.log (1 / δ) / ε ≤
          |y - sampleAverage D₁|} ≤ δ := by
  let m : Fin 3 → ℕ := ![4, 2, 1]; have hm : ∀ ℓ : Fin 3, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 4 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have htot : totalSamples m = 7 := by rw [totalSamples_def]; decide
  have hU : (0 : ℝ) < 65 := by norm_num
  have hΔ : 0 < userLevelSensitivity 65 (sampleAverage (m := m)) := by
    rw [userLevelSensitivity_sampleAverage (by decide) hm hU, hmax, htot]
    norm_num
  obtain ⟨D₁, D₂, h1, h2, hnbr, _⟩ :=
    exists_userLevelNeighbors_of_pos (by decide : 0 < 3) hU (hm 0)
  exact ⟨3, m, 65, 1, 1 / 10, D₁, D₂, by decide, hm, by rw [hmin, hmax]; decide,
    hU, one_pos, by norm_num, by norm_num, h1, h2, hnbr, hΔ,
    isUserLevelDP_laplaceMechanism 65 (sampleAverage (m := m)) one_pos hΔ,
    laplaceMechanism_tail_le (sampleAverage (m := m)) hΔ one_pos (by norm_num) (by norm_num) D₁⟩

end PreliminariesAndGroupingBridges

section ArrayAveragingAndLevyFaithfulness

/-- Sharp sensitivity comparison `Δ_{f_{arr,best}} ≤ U / K` (`alg.tex:120`). -/
lemma userLevelSensitivity_arrayAvgBest_le_div_wrapAround {L : ℕ} (hL : 0 < L)
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U)
    {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m) :
    userLevelSensitivity U (arrayAvgBest (m := m) mUB) ≤
      U / (wrapAroundArrayCount m mUB : ℝ) := by
  rw [userLevelSensitivity_arrayAvgBest_eq hL hm hU hmUB hle]
  exact div_le_div_of_nonneg_left hU.le
    (Nat.cast_pos.mpr (wrapAroundArrayCount_pos hL m hmUB hle))
    (Nat.cast_le.mpr (wrapAroundArrayCount_le_bestFitCount m hmUB))

/-- Heuristic sensitivity upper bound `approxArrayAvgSens U m mUB ≤ U / K` (`alg.tex:126`). -/
theorem approxArrayAvgSens_le_div_wrapAround {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U)
    {mUB : ℕ} (hmUB : 0 < mUB) (hK : 0 < wrapAroundArrayCount m mUB) :
    approxArrayAvgSens U m mUB ≤ U / (wrapAroundArrayCount m mUB : ℝ) := by
  have hK_pos : (0 : ℝ) < wrapAroundArrayCount m mUB := Nat.cast_pos.mpr hK
  have hsum_pos : (0 : ℝ) < clippedSampleSum m mUB := by
    have hmul : 0 < wrapAroundArrayCount m mUB * mUB := Nat.mul_pos hK hmUB
    have hle : wrapAroundArrayCount m mUB * mUB ≤ clippedSampleSum m mUB := by
      rw [wrapAroundArrayCount_def]; exact Nat.div_mul_le_self _ _
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hmul hle)
  rw [approxArrayAvgSens_def, div_le_div_iff₀ hsum_pos hK_pos]
  have hle : (wrapAroundArrayCount m mUB : ℝ) * (mUB : ℝ) ≤ (clippedSampleSum m mUB : ℝ) := by
    exact_mod_cast (by rw [wrapAroundArrayCount_def]; exact Nat.div_mul_le_self _ _ :
      wrapAroundArrayCount m mUB * mUB ≤ clippedSampleSum m mUB)
  nlinarith

/-- Case-2 refutation of `alg.tex:101`: `Δ_{f_{arr,wrap}} = 2U / K` under all standing hyps. -/
theorem not_arrayAvgWrap_sensitivity_eq_two_mul :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → ∀ {U : ℝ}, 0 < U →
      ∀ {mUB : ℕ}, minUserSamples m ≤ mUB → mUB ≤ maxUserSamples m →
      2 ≤ wrapAroundArrayCount m mUB →
      userLevelSensitivity U (arrayAvgWrap (m := m) mUB) =
        2 * U / (wrapAroundArrayCount m mUB : ℝ)) := by
  intro h; let m : Fin 4 → ℕ := ![3, 2, 2, 2]; have hm : ∀ ℓ : Fin 4, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 2 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 3 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have hK : wrapAroundArrayCount m 3 = 3 := by
    rw [wrapAroundArrayCount_def, clippedSampleSum_def]; decide
  have heq := h (by decide) hm (by decide) (by rw [hmin, hmax]; decide) one_pos (mUB := 3)
    (by rw [hmin]; decide) (by rw [hmax]) (by rw [hK]; decide)
  have hlt := userLevelSensitivity_arrayAvgWrap_lt_two_mul (m := m) one_pos (mUB := 3)
    (by decide) (by rw [hK]; decide)
  linarith

private lemma apply_orderPermDesc_of_antitone {L : ℕ} {m : Fin L → ℕ} (hm : Antitone m)
    (s : Fin L) : m (orderPermDesc m s) = m s := by
  have hc (c : ℕ) : (Finset.univ.filter fun j ↦ c ≤ m (orderPermDesc m j)).card =
      (Finset.univ.filter fun j ↦ c ≤ m j).card :=
    Finset.card_bij (fun a _ ↦ orderPermDesc m a) (fun _ ha ↦ by simpa using ha)
      (fun _ _ _ _ h ↦ (orderPermDesc m).injective h)
      (fun b hb ↦ ⟨(orderPermDesc m).symm b, by simpa using hb, by simp⟩)
  have hle : ∀ {f g : Fin L → ℕ}, Antitone f → Antitone g →
      (∀ c, (Finset.univ.filter fun j ↦ c ≤ f j).card =
        (Finset.univ.filter fun j ↦ c ≤ g j).card) → ∀ i, f i ≤ g i := by
    intro f g hf hg hcard i; by_contra hgt; push Not at hgt
    have h1 : i.1 + 1 ≤ (Finset.univ.filter fun j : Fin L ↦ f i ≤ f j).card :=
      (Finset.card_range (i.1 + 1)).symm.trans_le (Finset.card_le_card_of_injOn
        (fun k ↦ if hk : k < L then (⟨k, hk⟩ : Fin L) else i)
        (fun k hk ↦ by
          have hkL := lt_of_lt_of_le (Finset.mem_range.mp hk) i.isLt
          simp [hkL, hf (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))])
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have h1 := lt_of_lt_of_le (Finset.mem_range.mp hk₁) i.isLt
          have h2 := lt_of_lt_of_le (Finset.mem_range.mp hk₂) i.isLt
          simp only [h1, ↓reduceDIte, h2, Fin.mk.injEq] at h; exact h))
    have h2 : (Finset.univ.filter fun j : Fin L ↦ f i ≤ g j).card ≤ i.1 :=
      (Finset.card_le_card_of_injOn Fin.val (fun j hj ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
        (by by_contra hji; have := hg (Fin.le_def.mpr (not_lt.mp hji))
            have := (Finset.mem_filter.mp hj).2; omega)))
        (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range i.1)
    rw [hcard (f i)] at h1; omega
  exact le_antisymm (hle (orderPermDesc_antitone m) hm hc s)
    (hle hm (orderPermDesc_antitone m) (fun c ↦ (hc c).symm) s)

private lemma apply_sortedUserPerm_of_antitone {L : ℕ} {m : Fin L → ℕ} (hm : Antitone m)
    (s : Fin L) : m (sortedUserPerm m s) = m s :=
  apply_orderPermDesc_of_antitone hm s

private def bfPickStep {L : ℕ} (mUB r : ℕ) (lens : Fin L → ℕ)
    (acc : Option (Fin L)) (i : Fin L) : Option (Fin L) :=
  if r ≤ mUB - lens i then match acc with
    | none => some i | some b => if lens b < lens i then some i else some b
  else acc

private def bfLenStep (L mUB : ℕ) (lens : Fin L → ℕ) (r : ℕ) : Fin L → ℕ :=
  match (List.finRange L).foldl (bfPickStep mUB r lens) none with
  | some j => fun i ↦ if i = j then lens j + r else lens i | none => lens

private def bfLenRun {L : ℕ} (mUB : ℕ) (m : Fin L → ℕ) : Fin L → ℕ :=
  (List.finRange L).foldl (fun lens s ↦ bfLenStep L mUB lens (min (m s) mUB)) (fun _ ↦ 0)

private def bfInv {L : ℕ} (mUB r : ℕ) (lens : Fin L → ℕ) (t : ℕ) : Option (Fin L) → Prop
  | none => ∀ i : Fin L, i.1 < t → ¬ (r ≤ mUB - lens i)
  | some b => b.1 < t ∧ r ≤ mUB - lens b ∧ ∀ i : Fin L, i.1 < t → r ≤ mUB - lens i →
      lens i ≤ lens b ∧ (lens i = lens b → b ≤ i)

private lemma bfPick_spec {L : ℕ} (mUB r : ℕ) (lens : Fin L → ℕ) :
    bfInv mUB r lens L ((List.finRange L).foldl (bfPickStep mUB r lens) none) := by
  have h : ∀ t ≤ L, bfInv mUB r lens t
      (((List.finRange L).take t).foldl (bfPickStep mUB r lens) none) := by
    intro t ht; induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      have ht_lt : t < L := by omega
      have htake : (List.finRange L).take (t + 1) = (List.finRange L).take t ++ [⟨t, ht_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ht_lt])]; simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ih' := ih ht_lt.le
      cases hcur : ((List.finRange L).take t).foldl (bfPickStep mUB r lens) none <;>
        rw [hcur] at ih' <;> dsimp only [bfPickStep, bfInv]
      · split_ifs with hfit
        · exact ⟨Nat.lt_succ_self t, hfit, fun i hi hif ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
            (fun hlt ↦ False.elim (ih' i hlt hif))
            fun heq ↦ (Fin.ext heq : i = ⟨t, ht_lt⟩) ▸ ⟨le_rfl, fun _ ↦ le_rfl⟩⟩
        · exact fun i hi hif ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun hlt ↦ ih' i hlt hif)
            fun heq ↦ hfit ((Fin.ext heq : i = ⟨t, ht_lt⟩) ▸ hif)
      · obtain ⟨hb_lt, hbfit, hball⟩ := ih'
        split_ifs with hfit hlt_len
        · exact ⟨Nat.lt_succ_self t, hfit, fun i hi hif ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
            (fun hlt ↦ ⟨(hball i hlt hif).1.trans hlt_len.le, fun heql ↦
              absurd (heql ▸ (hball i hlt hif).1) (not_le_of_gt hlt_len)⟩)
            fun heq ↦ (Fin.ext heq : i = ⟨t, ht_lt⟩) ▸ ⟨le_rfl, fun _ ↦ le_rfl⟩⟩
        · exact ⟨Nat.lt_succ_of_lt hb_lt, hbfit, fun i hi hif ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi
            ).elim (fun hlt ↦ hball i hlt hif) fun heq ↦ (Fin.ext heq : i = ⟨t, ht_lt⟩) ▸
            ⟨not_lt.mp hlt_len, fun _ ↦ Fin.mk_le_mk.mpr hb_lt.le⟩⟩
        · exact ⟨Nat.lt_succ_of_lt hb_lt, hbfit, fun i hi hif ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi
            ).elim (fun hlt ↦ hball i hlt hif) fun heq ↦
            False.elim (hfit ((Fin.ext heq : i = ⟨t, ht_lt⟩) ▸ hif))⟩
  simpa [List.take_of_length_le (by simp : (List.finRange L).length ≤ L)] using h L le_rfl

private lemma bestFitCount_eq_countP_of_antitone {L : ℕ} (m : Fin L → ℕ) (hanti : Antitone m)
    (mUB : ℕ) :
    bestFitCount m mUB =
      (List.finRange L).countP (fun i : Fin L ↦ decide (0 < bfLenRun mUB m i)) := by
  classical
  have hstep : ∀ (bins : Fin L → BinArray L) (xs : BinArray L) (i : Fin L),
      (bestFitStep mUB bins xs i).length =
        bfLenStep L mUB (fun k ↦ (bins k).length) xs.length i := by
    intro bins xs i; have hspec := bfPick_spec mUB xs.length (fun k ↦ (bins k).length)
    dsimp [bfLenStep]
    cases hp : (List.finRange L).foldl (bfPickStep mUB xs.length fun k ↦ (bins k).length) none <;>
      rw [hp] at hspec <;> dsimp only [bfInv] at hspec
    · rw [bestFitStep_eq_of_empty mUB bins xs fun ⟨k, hk⟩ ↦
        hspec k k.isLt (Finset.mem_filter.mp hk).2]
    · rename_i b; have hc : (bestFitCandidates mUB xs.length bins).Nonempty :=
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.1⟩⟩
      have hjb : b = bestFitChooseIdx mUB xs.length bins hc := by
        have hk_mem := Finset.min'_mem _ (by
          obtain ⟨k, hk, hkmax⟩ := Finset.exists_mem_eq_sup' hc fun k ↦ (bins k).length
          exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkmax.symm⟩⟩)
        set k := bestFitChooseIdx mUB xs.length bins hc
        obtain ⟨hk1, hk2⟩ := Finset.mem_filter.mp hk_mem
        have hlen := le_antisymm (hspec.2.2 k k.isLt (Finset.mem_filter.mp hk1).2).1
          (hk2 ▸ Finset.le_sup' (fun z ↦ (bins z).length)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.1⟩))
        exact le_antisymm ((hspec.2.2 k k.isLt (Finset.mem_filter.mp hk1).2).2 hlen)
          (Finset.min'_le _ b (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.1⟩, hlen.symm.trans hk2⟩))
      rw [bestFitStep_eq_of_nonempty mUB bins xs hc i, ← hjb]
      by_cases hi : i = b <;> simp [hi, List.length_append]
  let D₀ : UserDatabase m := fun _ _ ↦ 0
  have hpref : ∀ t ≤ L, ∀ i : Fin L, (bestFitBinsPrefix D₀ mUB t i).length =
      (((List.finRange L).take t).foldl (fun lens s ↦
        bfLenStep L mUB lens (min (m s) mUB)) (fun _ ↦ 0)) i := by
    intro t ht; induction t with
    | zero => intro i; rfl
    | succ t ih =>
      have ht_lt : t < L := by omega
      have htake : (List.finRange L).take (t + 1) = (List.finRange L).take t ++ [⟨t, ht_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [ht_lt])]; simp
      intro i
      rw [bestFitBinsPrefix_succ_eq' D₀ mUB ht_lt, hstep, htake, List.foldl_append,
        List.foldl_cons, List.foldl_nil, length_clippedUserEntries,
        apply_sortedUserPerm_of_antitone hanti ⟨t, ht_lt⟩,
        show (fun k : Fin L ↦ (bestFitBinsPrefix D₀ mUB t k).length) =
          ((List.finRange L).take t).foldl (fun lens s ↦
            bfLenStep L mUB lens (min (m s) mUB)) (fun _ ↦ 0) from funext (ih ht_lt.le)]
  have hfinal (i : Fin L) : (bestFitFinalBins D₀ mUB i).length = bfLenRun mUB m i := by
    rw [bestFitFinalBins_eq_prefix, bfLenRun,
      ← List.take_of_length_le (by simp : (List.finRange L).length ≤ L)]
    exact hpref L le_rfl i
  rw [bestFitCount_def, bestFitArrayCount_def, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange L).filter _)]
  change (Finset.univ.filter fun i : Fin L ↦ 0 < (bestFitFinalBins D₀ mUB i).length).card = _
  congr 1; ext i; simp [hfinal i]

/-- Case-2 refutation of `alg.tex:120`: `Δ_{f_{arr,best}} < Δ_{f_{arr,wrap}}` under standing hyps.
-/
theorem not_arrayAvgBest_sensitivity_lt_wrap :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → ∀ {U : ℝ}, 0 < U →
      ∀ {mUB : ℕ}, minUserSamples m ≤ mUB → mUB ≤ maxUserSamples m →
      userLevelSensitivity U (arrayAvgBest (m := m) mUB) <
        userLevelSensitivity U (arrayAvgWrap (m := m) mUB)) := by
  intro h; let m : Fin 4 → ℕ := ![4, 4, 2, 2]; have hm : ∀ ℓ : Fin 4, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 2 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 4 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have hK : wrapAroundArrayCount m 4 = 3 := by
    rw [wrapAroundArrayCount_def, clippedSampleSum_def]; decide
  have hbest : bestFitCount m 4 = 3 := by
    rw [bestFitCount_eq_countP_of_antitone m (by decide) 4]; decide
  have hlt := h (by decide) hm (by decide) (by rw [hmin, hmax]; decide) one_pos (mUB := 4)
    (by rw [hmin]; decide) (by rw [hmax])
  rw [userLevelSensitivity_arrayAvgBest_eq (by decide) hm one_pos (by decide) (by rw [hmax]),
    userLevelSensitivity_arrayAvgWrap_eq (by decide) hm one_pos (by decide) (by rw [hmax]),
    hbest, hK] at hlt
  exact lt_irrefl _ hlt

/-- Standing non-vacuity witness for `Array-Averaging` mechanisms and sensitivity gain. -/
theorem exists_arrayAvg_standing_witness :
    ∃ (L : ℕ) (m : Fin L → ℕ) (U ε : ℝ) (mUB : ℕ) (D₁ D₂ : UserDatabase m),
      0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧ minUserSamples m < maxUserSamples m ∧
      0 < U ∧ 0 < ε ∧ minUserSamples m ≤ mUB ∧ mUB ≤ maxUserSamples m ∧
      InBoundedRange U D₁ ∧ InBoundedRange U D₂ ∧ UserLevelNeighbors D₁ D₂ ∧
      UserLevelDP U (arrayAvgWrapMechanism (m := m) U mUB ε) ε ∧
      UserLevelDP U (arrayAvgBestMechanism (m := m) U mUB ε) ε ∧
      approxArrayAvgSens U m mUB < userLevelSensitivity U (sampleAverage (m := m)) := by
  let m : Fin 3 → ℕ := ![4, 2, 1]; have hm : ∀ ℓ : Fin 3, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 4 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have htot : totalSamples m = 7 := by rw [totalSamples_def]; decide
  have hclip : clippedSampleSum m 2 = 5 := by rw [clippedSampleSum_def]; decide
  obtain ⟨D₁, D₂, h1, h2, hnbr, _⟩ :=
    exists_userLevelNeighbors_of_pos (by decide : 0 < 3) one_pos (hm 0)
  refine ⟨3, m, 1, 1, 2, D₁, D₂, by decide, hm, by rw [hmin, hmax]; decide,
    one_pos, one_pos, by rw [hmin]; decide, by rw [hmax]; decide, h1, h2, hnbr,
    isUserLevelDP_arrayAvgWrapMechanism (by decide) hm one_pos one_pos (by decide)
      (by rw [hmax]; decide),
    isUserLevelDP_arrayAvgBestMechanism (by decide) hm one_pos one_pos (by decide)
      (by rw [hmax]; decide), ?_⟩
  rw [approxArrayAvgSens_def, userLevelSensitivity_sampleAverage (by decide) hm one_pos,
    hclip, hmax, htot]; norm_num

/-- Exact Gibbs grid probability formula for `PrivateInterval` (`alg.tex:242`). -/
theorem privateIntervalGridProbs_eq {L M : ℕ} [NeZero M] {m : Fin L → ℕ}
    (mUB : ℕ) (T : Fin M → ℝ) (ε : ℝ) (D : UserDatabase m) (k : Fin M) :
    privateIntervalGridProbs mUB T ε D k =
      Real.exp (-ε * (privateIntervalCost mUB T D k : ℝ) / 4) /
        ∑ k' : Fin M, Real.exp (-ε * (privateIntervalCost mUB T D k' : ℝ) / 4) := by
  have hdef : privateIntervalGridProbs mUB T ε D k =
      expMechanism (privateIntervalScore mUB T) 1 (ε / 2) D k := rfl
  have hscore : ∀ k' : Fin M, privateIntervalScore mUB T D k' =
      -(privateIntervalCost mUB T D k' : ℝ) := fun _ ↦ rfl
  rw [hdef, expMechanism_apply, expMechanismZ_apply]; simp_rw [hscore]
  congr 1; · congr 1; ring
  · refine Finset.sum_congr rfl fun k' _ ↦ ?_; congr 1; ring

/-- When `b - a < U / 2`, `Levy` Laplace noise std dev is strictly below `Array-Averaging`
with `BestFit` (`alg.tex:207`). -/
lemma levy_noise_std_lt_arrayAvgBest_of_width_lt {L : ℕ} (hL : 0 < L)
    {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    {mUB : ℕ} (hmUB : 0 < mUB) (hle : mUB ≤ maxUserSamples m)
    {a b : ℝ} (hwidth : b - a < U / 2) :
    laplaceStdDev (2 * ((b - a) / (bestFitCount m mUB : ℝ))) ε <
      laplaceStdDev (userLevelSensitivity U (arrayAvgBest (m := m) mUB)) ε := by
  have hK : (0 : ℝ) < bestFitCount m mUB := Nat.cast_pos.mpr (bestFitCount_pos hL hm hmUB)
  rw [userLevelSensitivity_arrayAvgBest_eq hL hm hU hmUB hle, laplaceStdDev_def, laplaceStdDev_def]
  have hsens : 2 * ((b - a) / (bestFitCount m mUB : ℝ)) < U / (bestFitCount m mUB : ℝ) := by
    rw [← mul_div_assoc]; exact div_lt_div_of_pos_right (by linarith) hK
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hsens hε) (Real.sqrt_pos.mpr (by norm_num))

/-- Case-2 refutation of `alg.tex:253` Eq. `(8)` at boundary grid points. -/
theorem not_eq_deltalevy :
    ¬ (∀ {U τ : ℝ}, 0 < U → 0 < τ → ∀ {Kbar : ℕ}, 0 < Kbar →
      ∀ k : Fin (intervalGridSize U τ),
        let μhat := intervalGridPoints U τ k
        let ab := privateIntervalBounds U τ μhat
        (ab.2 - ab.1) / (Kbar : ℝ) = min (3 * τ / (Kbar : ℝ)) (U / (Kbar : ℝ))) := fun h ↦
  (exists_levyIntervalSens_lt_min (U := 3) (τ := 1) one_pos (by norm_num) one_pos).ne
    (h (U := 3) (τ := 1) (by norm_num) one_pos (Kbar := 1) one_pos ⟨0, intervalGridSize_pos 3 1⟩)

/-- Case-2 refutation of `alg.tex:253-254` Eq. `(8)` stated directly via
`userLevelSensitivity U (levyQuery (m := m) mUB ab.1 ab.2)` with `τ = levyRadius U Kbar mUB γ`.
-/
theorem not_eq_deltalevy_sensitivity :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → ∀ {U γ : ℝ}, 0 < U → 0 < γ → γ < 1 →
      ∀ {mUB : ℕ}, minUserSamples m ≤ mUB → mUB ≤ maxUserSamples m →
      let Kbar := bestFitCount m mUB
      let τ := levyRadius U Kbar mUB γ
      ∀ k : Fin (intervalGridSize U τ),
        let μhat := intervalGridPoints U τ k
        let ab := privateIntervalBounds U τ μhat
        userLevelSensitivity U (levyQuery (m := m) mUB ab.1 ab.2) =
          min (3 * τ / (Kbar : ℝ)) (U / (Kbar : ℝ))) := by
  intro h; let m : Fin 2 → ℕ := ![20, 19]; have hm : ∀ ℓ : Fin 2, 0 < m ℓ := by decide
  have hanti : Antitone m := by decide
  have hmin : minUserSamples m = 19 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 20 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have hK : bestFitCount m 19 = 2 := by
    rw [bestFitCount_eq_countP_of_antitone m hanti 19]; decide
  let γ : ℝ := 2 * Real.exp (-3)
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := mul_lt_mul hexp1 hexp1.le zero_lt_two (Real.exp_pos 1).le
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hexp3 : (8 : ℝ) < Real.exp 3 := by
    calc (8 : ℝ) = 4 * 2 := by norm_num
      _ < Real.exp 2 * Real.exp 1 := mul_lt_mul hexp2 hexp1.le zero_lt_two (Real.exp_pos 2).le
      _ = Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by
    dsimp [γ]; rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  let τ : ℝ := levyRadius 1 (bestFitCount m 19) 19 γ
  have hτ_pos : 0 < τ :=
    levyRadius_pos one_pos (by rw [hK]; decide) (by decide) hγ0 hγ1.le
  have hlog2 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log zero_lt_two hexp1
  have hlog_eq : Real.log (2 * ((bestFitCount m 19 : ℕ) : ℝ) / γ) = Real.log 2 + 3 := by
    rw [hK]; push_cast; dsimp [γ]
    rw [show (2 : ℝ) * 2 / (2 * Real.exp (-3)) = 2 * Real.exp 3 by
      rw [Real.exp_neg]; field_simp,
      Real.log_mul two_ne_zero (Real.exp_pos 3).ne', Real.log_exp]
  have hτ_lt : τ < 1 / 3 := by
    dsimp [τ]; rw [levyRadius_def, hlog_eq, one_mul]
    have hdiv : (Real.log 2 + 3) / (2 * ((19 : ℕ) : ℝ)) < (1 / 3) ^ 2 := by norm_num; linarith
    calc √((Real.log 2 + 3) / (2 * ((19 : ℕ) : ℝ)))
        < √((1 / 3 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (div_nonneg (by positivity) (by norm_num)) hdiv
      _ = 1 / 3 := Real.sqrt_sq (by norm_num)
  have h3τ : 3 * τ ≤ 1 := by linarith
  have hab := privateIntervalBounds_mem_and_lt one_pos hτ_pos
    (intervalGridPoints_mem_Icc zero_le_one hτ_pos.le ⟨0, intervalGridSize_pos 1 τ⟩)
  have hsens := userLevelSensitivity_levyQuery (by decide) hm one_pos (by decide : 0 < 19)
    (by rw [hmax]; decide) hab.1 hab.2.1.le hab.2.2
  have heq := h (by decide) hm hanti (by rw [hmin, hmax]; decide) one_pos hγ0 hγ1
    (by rw [hmin]) (by rw [hmax]; decide) ⟨0, intervalGridSize_pos 1 τ⟩
  have hKpos : 0 < bestFitCount m 19 := bestFitCount_pos (by decide) hm (by decide)
  have h3τ_div := @exists_levyIntervalSens_lt_min 1 τ hτ_pos h3τ (bestFitCount m 19) hKpos
  exact h3τ_div.ne (hsens.symm.trans heq)

/-- End-to-end user-level `ε`-DP of `levyMechanism` at `mUB = ubOptimLevy m` and
`τ = levyRadius U (bestFitCount m (ubOptimLevy m)) (ubOptimLevy m) γ`. -/
theorem isUserLevelDP_levyMechanism_ubOptim {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε γ : ℝ} (hU : 0 < U) (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    let mUB := ubOptimLevy m
    let τ := levyRadius U (bestFitCount m mUB) mUB γ
    UserLevelDP U (levyMechanism (m := m) U mUB τ ε) ε := by
  intro mUB τ
  have hmUB : 0 < mUB := lt_of_lt_of_le (minUserSamples_pos hL hm) (ubOptimLevy_spec m).1
  have hK : 0 < bestFitCount m mUB := bestFitCount_pos hL hm hmUB
  exact isUserLevelDP_levyMechanism hL hm hU (levyRadius_pos hU hK hmUB hγ0 hγ1) hε hmUB

/-- End-to-end user-level `ε`-DP of `fixedQuantileMechanism` at `mUB = ubOptimLevy m`. -/
theorem isUserLevelDP_fixedQuantileMechanism_ubOptim {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    UserLevelDP U (fixedQuantileMechanism (m := m) U (ubOptimLevy m) ε) ε :=
  isUserLevelDP_fixedQuantileMechanism hL hm hU hε
    (lt_of_lt_of_le (minUserSamples_pos hL hm) (ubOptimLevy_spec m).1)

/-- End-to-end user-level `ε`-DP of `optimizedQuantileMechanism` at `mUB = ubOptimLevy m`. -/
theorem isUserLevelDP_optimizedQuantileMechanism_ubOptim {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    UserLevelDP U (optimizedQuantileMechanism (m := m) U (ubOptimLevy m) ε) ε :=
  isUserLevelDP_optimizedQuantileMechanism hL hm hU hε
    (lt_of_lt_of_le (minUserSamples_pos hL hm) (ubOptimLevy_spec m).1)

/-- Standing non-vacuity witness for `levyMechanism`, `fixedQuantileMechanism`, and
`optimizedQuantileMechanism`. -/
theorem exists_levyQuantile_standing_witness :
    ∃ (L : ℕ) (m : Fin L → ℕ) (U τ ε : ℝ) (mUB : ℕ),
      0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧ minUserSamples m < maxUserSamples m ∧
      0 < U ∧ 0 < τ ∧ 0 < ε ∧ minUserSamples m ≤ mUB ∧ mUB ≤ maxUserSamples m ∧
      UserLevelDP U (levyMechanism (m := m) U mUB τ ε) ε ∧
      UserLevelDP U (fixedQuantileMechanism (m := m) U mUB ε) ε ∧
      UserLevelDP U (optimizedQuantileMechanism (m := m) U mUB ε) ε := by
  let m : Fin 5 → ℕ := ![2, 1, 1, 1, 1]; have hm : ∀ ℓ : Fin 5, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 2 := by rw [maxUserSamples_pos_def (by decide)]; decide
  exact ⟨5, m, 1, 1, 1, 1, by decide, hm, by rw [hmin, hmax]; decide,
    one_pos, one_pos, one_pos, by rw [hmin], by rw [hmax]; decide,
    isUserLevelDP_levyMechanism (by decide) hm one_pos one_pos one_pos (by decide),
    isUserLevelDP_fixedQuantileMechanism (by decide) hm one_pos one_pos (by decide),
    isUserLevelDP_optimizedQuantileMechanism (by decide) hm one_pos one_pos (by decide)⟩

end ArrayAveragingAndLevyFaithfulness

section ScalingRefutationsAndInstantiations

/-- Instantiation of Proposition IV.1 (`results.tex:121-134`) with `BestFit` counts (Lemma IV.1). -/
theorem prop_sampleScaling_sensitivities_bestFit {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) {lam mUB : ℕ} (hlam : 0 < lam) (hmUB : 0 < mUB)
    (hle : mUB ≤ maxUserSamples m) (γ : ℝ) :
    let Kbar := bestFitCount m mUB
    let KbarHat := bestFitCount (sampleScaledCounts lam m) (lam * mUB)
    userLevelSensitivity U (sampleAverage (m := sampleScaledCounts lam m)) =
        userLevelSensitivity U (sampleAverage (m := m)) ∧
      userLevelSensitivity U (arrayAvgWrap (m := sampleScaledCounts lam m) (lam * mUB)) =
        userLevelSensitivity U (arrayAvgWrap (m := m) mUB) ∧
      userLevelSensitivity U (arrayAvgBest (m := sampleScaledCounts lam m) (lam * mUB)) =
        userLevelSensitivity U (arrayAvgBest (m := m) mUB) ∧
      (1 / √(lam : ℝ)) * levyHeuristicSens U Kbar mUB γ ≤
        levyHeuristicSens U KbarHat (lam * mUB) γ ∧
      levyHeuristicSens U KbarHat (lam * mUB) γ ≤ levyHeuristicSens U Kbar mUB γ ∧
      (3 * levyRadius U Kbar mUB γ ≤ U →
        levyHeuristicSens U KbarHat (lam * mUB) γ =
          (1 / √(lam : ℝ)) * levyHeuristicSens U Kbar mUB γ) := by
  intro Kbar KbarHat; rw [show KbarHat = Kbar from bestFitCount_sampleScaledCounts hlam m mUB]
  exact prop_sampleScaling_sensitivities hL hm hU hlam hmUB hle Kbar γ

private lemma ubOptimLevy_eq_of_unique_range {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {mUB : ℕ} (hm1 : minUserSamples m ≤ mUB) (hm2 : mUB ≤ maxUserSamples m)
    (huniq : ∀ ℓ : Fin L, m ℓ ≠ mUB →
      (clippedSampleSum m (m ℓ)) ^ 2 * mUB < (clippedSampleSum m mUB) ^ 2 * m ℓ) :
    ubOptimLevy m = mUB := by
  obtain ⟨ℓ, hℓ⟩ := isUbOptimLevy_mem_range hL hm (ubOptimLevy_spec m); by_contra hne
  have hmUB_pos : (0 : ℝ) < mUB := Nat.cast_pos.mpr (lt_of_lt_of_le (minUserSamples_pos hL hm) hm1)
  have hmℓ_pos : (0 : ℝ) < m ℓ := Nat.cast_pos.mpr (hm ℓ)
  have hsq : ((clippedSampleSum m (m ℓ) : ℝ) * √(mUB : ℝ)) ^ 2 <
      ((clippedSampleSum m mUB : ℝ) * √(m ℓ : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hmUB_pos.le, Real.sq_sqrt hmℓ_pos.le]
    exact_mod_cast huniq ℓ (hℓ ▸ hne)
  have hobj : levyObj m (ubOptimLevy m) < levyObj m mUB := by
    rw [← hℓ, levyObj_def, levyObj_def, div_lt_div_iff₀ (Real.sqrt_pos.mpr hmℓ_pos)
      (Real.sqrt_pos.mpr hmUB_pos)]
    exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
  linarith [(ubOptimLevy_spec m).2.2 mUB hm1 hm2]

private lemma ubOptimLevy_eq_of_decide {L : ℕ} [NeZero L] (m : Fin L → ℕ) (mUB : ℕ)
    (hm : ∀ ℓ : Fin L, 0 < m ℓ)
    (hmin : (Finset.univ : Finset (Fin L)).inf' Finset.univ_nonempty m ≤ mUB)
    (hmax : mUB ≤ (Finset.univ : Finset (Fin L)).sup' Finset.univ_nonempty m)
    (huniq : ∀ ℓ : Fin L, m ℓ ≠ mUB →
      (∑ i : Fin L, min (m i) (m ℓ)) ^ 2 * mUB < (∑ i : Fin L, min (m i) mUB) ^ 2 * m ℓ) :
    ubOptimLevy m = mUB := by
  have hL : 0 < L := NeZero.pos L
  refine ubOptimLevy_eq_of_unique_range hL hm
    (by rw [minUserSamples_pos_def hL]; exact hmin)
    (by rw [maxUserSamples_pos_def hL]; exact hmax) fun ℓ hℓ ↦ ?_
  simpa only [clippedSampleSum_def] using huniq ℓ hℓ

private lemma ubOptimLevy_ex2_1 : ubOptimLevy (![2, 1] : Fin 2 → ℕ) = 2 :=
  ubOptimLevy_eq_of_decide ![2, 1] 2 (by decide) (by decide) (by decide) (by decide)

private lemma isUbOptimLevy_ex2_1 : IsUbOptimLevy (![2, 1] : Fin 2 → ℕ) 2 := by
  have h := ubOptimLevy_spec (![2, 1] : Fin 2 → ℕ); rwa [ubOptimLevy_ex2_1] at h

private lemma ubOptimLevy_ex8_4 :
    ubOptimLevy (sampleScaledCounts 4 (![2, 1] : Fin 2 → ℕ)) = 8 :=
  ubOptimLevy_eq_of_decide (sampleScaledCounts 4 (![2, 1] : Fin 2 → ℕ)) 8
    (by decide) (by decide) (by decide) (by decide)

private lemma levyHeuristicSens_ex2_1_ne :
    let m : Fin 2 → ℕ := ![2, 1]
    let γ : ℝ := 4 * Real.exp (-4)
    0 < γ ∧ γ ≤ 1 ∧
      levyHeuristicSens 1 (bestFitCount (sampleScaledCounts 4 m) (4 * 2)) (4 * 2) γ ≠
        (1 / √(4 : ℝ)) * levyHeuristicSens 1 (bestFitCount m 2) 2 γ := by
  intro m γ
  have hK2 : bestFitCount m 2 = 2 := by
    rw [bestFitCount_eq_countP_of_antitone m (by decide) 2]; decide
  have hK8 : bestFitCount (sampleScaledCounts 4 m) (4 * 2) = 2 := by
    rw [bestFitCount_sampleScaledCounts (by decide) m 2, hK2]
  have hexp : (4 : ℝ) < Real.exp 4 := by
    linarith [Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)]
  have hγ1 : γ ≤ 1 := by
    dsimp [γ]; rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 4)]; linarith
  have hlog : Real.log (2 * (2 : ℝ) / γ) = 4 := by
    dsimp [γ]; rw [show 2 * (2 : ℝ) / (4 * Real.exp (-4)) = Real.exp 4 by
      rw [Real.exp_neg]; field_simp; norm_num, Real.log_exp]
  have hrad2 : levyRadius 1 2 2 γ = 1 := by
    rw [levyRadius_def]; simp only [Nat.cast_ofNat] at hlog ⊢
    rw [hlog, show (4 : ℝ) / (2 * 2) = 1 by norm_num, Real.sqrt_one, mul_one]
  have hsq4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad8 : levyRadius 1 2 (4 * 2) γ = 1 / 2 := by
    rw [levyRadius_sampleScaled (by decide), hrad2, Nat.cast_ofNat, hsq4]; norm_num
  refine ⟨by positivity, hγ1, ?_⟩
  rw [hK8, hK2, levyHeuristicSens_def, levyHeuristicSens_def, hrad2, hrad8]
  push_cast; rw [hsq4]; norm_num

/-- Case-2 refutation of the unconditional (`3τ ≤ U`-free) scaling equality in Proposition IV.1
(`results.tex:129`) under all standing hypotheses and `\eqref{eq:uboptim}`. -/
theorem not_prop_sampleScaling_levy :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → ∀ {U γ : ℝ}, 0 < U → 0 < γ → γ ≤ 1 →
      ∀ {lam mUB : ℕ}, 1 < lam → IsUbOptimLevy m mUB →
      let Kbar := bestFitCount m mUB
      let KbarHat := bestFitCount (sampleScaledCounts lam m) (lam * mUB)
      levyHeuristicSens U KbarHat (lam * mUB) γ =
        (1 / √(lam : ℝ)) * levyHeuristicSens U Kbar mUB γ) := by
  intro h; let m : Fin 2 → ℕ := ![2, 1]; have hm : ∀ ℓ : Fin 2, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 2 := by rw [maxUserSamples_pos_def (by decide)]; decide
  obtain ⟨hγ0, hγ1, hne⟩ := levyHeuristicSens_ex2_1_ne
  exact hne (h (by decide) hm (by decide) (by rw [hmin, hmax]; decide) one_pos hγ0 hγ1
    (by decide : 1 < 4) isUbOptimLevy_ex2_1)

/-- Case-2 refutation of the unconditional (`3τ ≤ U`-free) scaling equality in Proposition IV.1
(`results.tex:129`) directly using `ubOptimLevy` for both `m` and `sampleScaledCounts lam m`. -/
theorem not_prop_sampleScaling_levy_ubOptim :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → ∀ {U γ : ℝ}, 0 < U → 0 < γ → γ ≤ 1 →
      ∀ {lam : ℕ}, 1 < lam →
      let mUB := ubOptimLevy m
      let mUBHat := ubOptimLevy (sampleScaledCounts lam m)
      let Kbar := bestFitCount m mUB
      let KbarHat := bestFitCount (sampleScaledCounts lam m) mUBHat
      levyHeuristicSens U KbarHat mUBHat γ =
        (1 / √(lam : ℝ)) * levyHeuristicSens U Kbar mUB γ) := by
  intro h; let m : Fin 2 → ℕ := ![2, 1]; have hm : ∀ ℓ : Fin 2, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 2 := by rw [maxUserSamples_pos_def (by decide)]; decide
  obtain ⟨hγ0, hγ1, hne⟩ := levyHeuristicSens_ex2_1_ne
  have heq := h (by decide) hm (by decide) (by rw [hmin, hmax]; decide)
    one_pos hγ0 hγ1 (by decide : 1 < 4)
  dsimp only at heq
  rw [ubOptimLevy_ex2_1, ubOptimLevy_ex8_4] at heq
  exact hne heq

/-- Exact `ubOptimLevy` value `10` on `![10, 1]`. -/
theorem ubOptimLevy_ex10_1 : ubOptimLevy (![10, 1] : Fin 2 → ℕ) = 10 :=
  ubOptimLevy_eq_of_decide ![10, 1] 10 (by decide) (by decide) (by decide) (by decide)

/-- `IsUbOptimLevy (![10, 1] : Fin 2 → ℕ) 10`. -/
theorem isUbOptimLevy_ex10_1 : IsUbOptimLevy (![10, 1] : Fin 2 → ℕ) 10 := by
  have h := ubOptimLevy_spec (![10, 1] : Fin 2 → ℕ); rwa [ubOptimLevy_ex10_1] at h

/-- Exact `ubOptimLevy` value `10` on `![10, 10, 4, 3, 3]`. -/
theorem ubOptimLevy_ex10_10_4_3_3 : ubOptimLevy (![10, 10, 4, 3, 3] : Fin 5 → ℕ) = 10 :=
  ubOptimLevy_eq_of_decide ![10, 10, 4, 3, 3] 10 (by decide) (by decide) (by decide) (by decide)

/-- `IsUbOptimLevy (![10, 10, 4, 3, 3] : Fin 5 → ℕ) 10`. -/
theorem isUbOptimLevy_ex10_10_4_3_3 : IsUbOptimLevy (![10, 10, 4, 3, 3] : Fin 5 → ℕ) 10 := by
  have h := ubOptimLevy_spec (![10, 10, 4, 3, 3] : Fin 5 → ℕ); rwa [ubOptimLevy_ex10_10_4_3_3] at h

/-- Case-2 refutation of Lemma IV.2 (`results.tex:219`) for `WrapAround` (`IsUbOptimLevy`). -/
theorem not_wrapAroundArrayCount_userScaled_eq_of_ubOptim :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → ∀ {lam : ℕ}, 0 < lam →
      ∀ {mUB : ℕ}, IsUbOptimLevy m mUB →
      wrapAroundArrayCount (userScaledCounts lam m) mUB =
        lam * wrapAroundArrayCount m mUB) := by
  intro h; let m : Fin 2 → ℕ := ![10, 1]; have hm : ∀ ℓ : Fin 2, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 10 := by rw [maxUserSamples_pos_def (by decide)]; decide
  exact not_wrapAroundArrayCount_userScaled_eq
    (h (by decide) hm (by decide) (by rw [hmin, hmax]; decide)
      (by decide : 0 < 10) isUbOptimLevy_ex10_1)

/-- Case-2 refutation of Lemma IV.2 (`results.tex:219`, upper bound) (`IsUbOptimLevy`). -/
theorem not_bestFitCount_userScaled_le_of_ubOptim :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → ∀ {lam : ℕ}, 0 < lam →
      ∀ {mUB : ℕ}, IsUbOptimLevy m mUB →
      bestFitCount (userScaledCounts lam m) mUB ≤
        lam * bestFitCount m mUB) := by
  intro h; let m : Fin 5 → ℕ := ![10, 10, 4, 3, 3]; have hm : ∀ ℓ : Fin 5, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 3 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 10 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have hle := h (by decide) hm (by decide) (by rw [hmin, hmax]; decide) (by decide : 0 < 2)
    isUbOptimLevy_ex10_10_4_3_3
  have h1 : bestFitCount m 10 = 3 := by
    rw [bestFitCount_eq_countP_of_antitone m (by decide) 10]; decide
  have h2 : bestFitCount (userScaledCounts 2 m) 10 = 7 := by
    rw [bestFitCount_eq_countP_of_antitone (userScaledCounts 2 m) (by decide) 10]; decide
  omega

/-- Case-2 refutation of Lemma IV.2 (`results.tex:219`, lower bound) (`IsUbOptimLevy`). -/
theorem not_bestFitCount_userScaled_ge_of_ubOptim :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → ∀ {lam : ℕ}, 0 < lam →
      ∀ {mUB : ℕ}, IsUbOptimLevy m mUB →
      lam * bestFitCount m mUB ≤
        bestFitCount (userScaledCounts lam m) mUB) := by
  intro h; let m : Fin 2 → ℕ := ![10, 1]; have hm : ∀ ℓ : Fin 2, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 10 := by rw [maxUserSamples_pos_def (by decide)]; decide
  exact not_lt_of_ge
    (h (by decide) hm (by decide) (by rw [hmin, hmax]; decide)
      (by decide : 0 < 2) isUbOptimLevy_ex10_1)
    not_bestFitCount_userScaled_ge

/-- Full Case-2 refutation of Lemma IV.2 (`results.tex:215-222`) at `mUB = ubOptimLevy m`. -/
theorem not_lemma_user_scale :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → ∀ {lam : ℕ}, 0 < lam →
      let mUB := ubOptimLevy m
      let mUBHat := ubOptimLevy (userScaledCounts lam m)
      mUBHat = mUB ∧
        wrapAroundArrayCount (userScaledCounts lam m) mUBHat =
          lam * wrapAroundArrayCount m mUB ∧
        bestFitCount (userScaledCounts lam m) mUBHat =
          lam * bestFitCount m mUB) := by
  intro h; let m : Fin 2 → ℕ := ![10, 1]; have hm : ∀ ℓ : Fin 2, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 10 := by rw [maxUserSamples_pos_def (by decide)]; decide
  obtain ⟨hmub, hwrap, _⟩ := h (by decide) hm (by decide)
    (by rw [hmin, hmax]; decide) (by decide : 0 < 10)
  rw [hmub, ubOptimLevy_ex10_1] at hwrap
  exact not_wrapAroundArrayCount_userScaled_eq hwrap

/-- Instantiation of Proposition IV.2 (`results.tex:224-276`) at `mUB = ubOptimLevy m`. -/
theorem prop_userScaling_arrayAvg_dominates_ubOptim {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε γ : ℝ} (hU : 0 < U) (hε : 0 < ε) (hγ0 : 0 < γ)
    (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ β : ℝ} (hδ0 : 0 < δ) (hδU : δ < U / 4)
    (hβ0 : 0 < β) :
    let mUB := ubOptimLevy m
    ∃ lam₀ : ℕ, 1 ≤ lam₀ ∧ ∀ lam : ℕ, lam₀ ≤ lam →
      let mHat := userScaledCounts lam m; let KbarHat := bestFitCount mHat mUB
      let D₀ : UserDatabase mHat := fun _ _ ↦ 0
      let w : Fin KbarHat → ℕ := fun i ↦ (bestFitArrays D₀ mUB i).length
      let P := userScaledArrayMeasure KbarHat w μ v U; let t := Nat.ceil (2 / ε)
      ∃ hK : 0 < KbarHat,
        let a' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
          fun ω ↦ empiricalLowerQuantile hK t (fun i ↦ arrayMeanRV i ω)
        let b' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
          fun ω ↦ empiricalUpperQuantile hK t (fun i ↦ arrayMeanRV i ω)
        laplaceStdDev (U / (KbarHat : ℝ)) ε <
            laplaceStdDev (2 * levyHeuristicSens U KbarHat mUB γ) ε ∧
          1 - β < P.real {ω | a' ω ≤ δ ∧ U - δ ≤ b' ω ∧
            laplaceStdDev (U / (KbarHat : ℝ)) ε <
              laplaceStdDev (2 * ((b' ω - a' ω) / (KbarHat : ℝ))) ε} :=
  prop_userScaling_arrayAvg_dominates hL hm hU hε hγ0
    (lt_of_lt_of_le (minUserSamples_pos hL hm) (ubOptimLevy_spec m).1)
    (ubOptimLevy_spec m).2.1 μ hv hδ0 hδU hβ0

/-- Standing non-vacuity witness for user-scaling dominance at `mUB = ubOptimLevy m`. -/
theorem exists_userScaling_standing_witness :
    ∃ (L : ℕ) (m : Fin L → ℕ) (U ε γ μ : ℝ) (v : ℝ≥0) (δ β : ℝ),
      0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧ minUserSamples m < maxUserSamples m ∧
      0 < U ∧ 0 < ε ∧ 0 < γ ∧ γ ≤ 1 ∧ μ ∈ Set.Icc 0 U ∧ v ≠ 0 ∧
      0 < δ ∧ δ < U / 4 ∧ 0 < β ∧ β < 1 ∧
      let mUB := ubOptimLevy m
      ∃ lam₀ : ℕ, 1 ≤ lam₀ ∧ ∀ lam : ℕ, lam₀ ≤ lam →
        let mHat := userScaledCounts lam m; let KbarHat := bestFitCount mHat mUB
        let D₀ : UserDatabase mHat := fun _ _ ↦ 0
        let w : Fin KbarHat → ℕ := fun i ↦ (bestFitArrays D₀ mUB i).length
        let P := userScaledArrayMeasure KbarHat w μ v U; let t := Nat.ceil (2 / ε)
        ∃ hK : 0 < KbarHat,
          let a' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
            fun ω ↦ empiricalLowerQuantile hK t (fun i ↦ arrayMeanRV i ω)
          let b' : ((i : Fin KbarHat) → Fin (w i) → ℝ) → ℝ :=
            fun ω ↦ empiricalUpperQuantile hK t (fun i ↦ arrayMeanRV i ω)
          laplaceStdDev (U / (KbarHat : ℝ)) ε <
              laplaceStdDev (2 * levyHeuristicSens U KbarHat mUB γ) ε ∧
            1 - β < P.real {ω | a' ω ≤ δ ∧ U - δ ≤ b' ω ∧
              laplaceStdDev (U / (KbarHat : ℝ)) ε <
                laplaceStdDev (2 * ((b' ω - a' ω) / (KbarHat : ℝ))) ε} := by
  let m : Fin 2 → ℕ := ![10, 1]; have hm : ∀ ℓ : Fin 2, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 10 := by rw [maxUserSamples_pos_def (by decide)]; decide
  exact ⟨2, m, 8, 1, 1 / 2, 4, 1, 1, 1 / 2, by decide, hm, by rw [hmin, hmax]; decide,
    by norm_num, one_pos, by norm_num, by norm_num, by norm_num, one_ne_zero,
    one_pos, by norm_num, by norm_num, by norm_num,
    prop_userScaling_arrayAvg_dominates_ubOptim (by decide) hm (by norm_num) one_pos (by norm_num)
      4 one_ne_zero one_pos (by norm_num) (by norm_num)⟩

end ScalingRefutationsAndInstantiations

section SectionVAndSectionVIBridges

private lemma clippedSampleSum_eq_gammaSum {L : ℕ} (m : Fin L → ℕ) (mUB : ℕ) :
    clippedSampleSum m mUB = gammaSum m mUB := by rw [clippedSampleSum_def, gammaSum_def]

private lemma sum_map_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.flatMap_cons, ih]

private lemma sum_map_value_clippedUserEntries {L : ℕ} {m : Fin L → ℕ}
    (D : UserDatabase m) (mUB : ℕ) :
    (∑ ℓ : Fin L, ((clippedUserEntries D mUB ℓ).map ArrayEntry.value).sum) =
      ∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
        D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩ := by
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  change (((List.finRange (min (m ℓ) mUB)).map _).map ArrayEntry.value).sum = _
  rw [List.map_map, ← Fin.sum_univ_def]; rfl

private lemma slice_sum_map_eq_take {α : Type*} (xs : List α) (mUB : ℕ) (f : α → ℝ) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, (((xs.drop (i * mUB)).take mUB).map f).sum) =
      ((xs.take (k * mUB)).map f).sum
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, slice_sum_map_eq_take xs mUB f k,
      show (k + 1) * mUB = k * mUB + mUB by ring, List.take_add, List.map_append, List.sum_append]

/-- Full-array bridge for `WrapAround` when `mUB ∣ ∑ ℓ, min (m ℓ) mUB` (`minimax.tex:4`). -/
theorem arrayAvgWrap_eq_fArrIdeal_of_dvd {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    {mUB : ℕ} (hmUB : 0 < mUB) (hdvd : mUB ∣ clippedSampleSum m mUB) :
    arrayAvgWrap mUB D = fArrIdeal D mUB := by
  have hKmUB : wrapAroundArrayCount m mUB * mUB = gammaSum m mUB := by
    rw [wrapAroundArrayCount_def, Nat.div_mul_cancel hdvd, clippedSampleSum_eq_gammaSum]
  rcases eq_or_lt_of_le (Nat.zero_le (wrapAroundArrayCount m mUB)) with hK0 | _
  · have hK0R : (wrapAroundArrayCount m mUB : ℝ) = 0 := by rw [← hK0, Nat.cast_zero]
    have hg0R : (gammaSum m mUB : ℝ) = 0 := by
      rw [show gammaSum m mUB = 0 by rw [← hKmUB, ← hK0, zero_mul], Nat.cast_zero]
    rw [arrayAvgWrap_def, fArrIdeal_def, hK0R, hg0R, div_zero, div_zero]
  · have hstream : ((sortedClippedStream D mUB).map ArrayEntry.value).sum =
        ∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
          D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩ := by
      change (((List.finRange L).flatMap fun s ↦
        clippedUserEntries D mUB (sortedUserPerm m s)).map ArrayEntry.value).sum = _
      rw [sum_map_flatMap, ← Fin.sum_univ_def, Equiv.sum_comp (sortedUserPerm m) fun ℓ ↦
        ((clippedUserEntries D mUB ℓ).map ArrayEntry.value).sum]
      exact sum_map_value_clippedUserEntries D mUB
    have hsum : ∑ i : Fin (wrapAroundArrayCount m mUB), arrayMean (wrapAroundArrays D mUB i) =
        ((sortedClippedStream D mUB).map ArrayEntry.value).sum / (mUB : ℝ) := by
      simp_rw [arrayMean_def, arrayFill_def, length_wrapAroundArrays D hmUB, ← Finset.sum_div]
      congr 1
      calc ∑ i : Fin (wrapAroundArrayCount m mUB),
            ((wrapAroundArrays D mUB i).map ArrayEntry.value).sum
          = ∑ i ∈ Finset.range (wrapAroundArrayCount m mUB),
              (((sortedClippedStream D mUB).drop (i * mUB)).take mUB |>.map
                ArrayEntry.value).sum :=
            Finset.sum_bij (fun i _ ↦ i.1) (fun i _ ↦ Finset.mem_range.mpr i.2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
              (fun i _ ↦ by rw [wrapAroundArrays_eq_slice D hmUB i])
        _ = ((sortedClippedStream D mUB).take (wrapAroundArrayCount m mUB * mUB) |>.map
              ArrayEntry.value).sum := slice_sum_map_eq_take _ _ _ _
        _ = ((sortedClippedStream D mUB).map ArrayEntry.value).sum := by
            rw [List.take_of_length_le (by
              rw [length_sortedClippedStream, clippedSampleSum_eq_gammaSum, hKmUB])]
    rw [arrayAvgWrap_def, hsum, div_div, ← Nat.cast_mul, mul_comm mUB _, hKmUB,
      hstream, fArrIdeal_def]

private lemma sum_bestFitArrays_eq {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    {M : Type*} [AddCommMonoid M] (g : BinArray L → M) :
    ∑ i : Fin (bestFitArrayCount D mUB), g (bestFitArrays D mUB i) =
      ∑ i ∈ bestFitNonEmptyFinset D mUB, g (bestFitFinalBins D mUB i) :=
  Finset.sum_bij
    (fun (i : Fin (bestFitArrayCount D mUB)) _ ↦
      (bestFitNonEmptyFinset D mUB).orderEmbOfFin (bestFitArrayCount_def D mUB).symm i)
    (fun i _ ↦ Finset.orderEmbOfFin_mem _ _ i)
    (fun _ _ _ _ h ↦ (Finset.orderEmbOfFin _ _).injective h)
    (fun j hj ↦ ⟨((bestFitNonEmptyFinset D mUB).orderIsoOfFin
      (bestFitArrayCount_def D mUB).symm).symm ⟨j, hj⟩, Finset.mem_univ _,
      congrArg Subtype.val (((bestFitNonEmptyFinset D mUB).orderIsoOfFin
        (bestFitArrayCount_def D mUB).symm).apply_symm_apply ⟨j, hj⟩)⟩) (fun _ _ ↦ rfl)

private lemma sum_bestFitFinalBins_map_value {L : ℕ} {m : Fin L → ℕ}
    (D : UserDatabase m) (mUB : ℕ) :
    ∑ i : Fin L, ((bestFitFinalBins D mUB i).map ArrayEntry.value).sum =
      ∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
        D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩ := by
  have hstep : ∀ (bins : Fin L → BinArray L) (xs : BinArray L),
      (Finset.univ.filter fun i : Fin L ↦ bins i = []).Nonempty → xs.length ≤ mUB →
      ∑ i : Fin L, ((bestFitStep mUB bins xs i).map ArrayEntry.value).sum =
        (∑ i : Fin L, ((bins i).map ArrayEntry.value).sum) + (xs.map ArrayEntry.value).sum := by
    intro bins xs ⟨i₀, hi₀⟩ hxs
    have hc : (bestFitCandidates mUB xs.length bins).Nonempty :=
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(Finset.mem_filter.mp hi₀).2, hxs]⟩⟩
    set j := bestFitChooseIdx mUB xs.length bins hc
    have hstep_eq : ∀ i, bestFitStep mUB bins xs i = if i = j then bins j ++ xs else bins i :=
      fun i ↦ bestFitStep_eq_of_nonempty mUB bins xs hc i
    simp_rw [hstep_eq]
    rw [← Finset.add_sum_erase Finset.univ
      (fun i ↦ ((if i = j then bins j ++ xs else bins i).map ArrayEntry.value).sum)
      (Finset.mem_univ j), ← Finset.add_sum_erase Finset.univ
      (fun i ↦ ((bins i).map ArrayEntry.value).sum) (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j,
        ((if i = j then bins j ++ xs else bins i).map ArrayEntry.value).sum =
        ∑ i ∈ Finset.univ.erase j, ((bins i).map ArrayEntry.value).sum :=
      Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, List.map_append, List.sum_append, hrest]; ring
  have hprefix : ∀ t ≤ L, ∑ i : Fin L, ((bestFitBinsPrefix D mUB t i).map ArrayEntry.value).sum =
      ∑ s ∈ Finset.univ.filter (fun s : Fin L ↦ s.1 < t),
        ((clippedUserEntries D mUB (sortedUserPerm m s)).map ArrayEntry.value).sum := by
    intro t ht; induction t with
    | zero => simp [bestFitBinsPrefix_zero]
    | succ t ih =>
      have ht_lt : t < L := by omega
      have hne : (Finset.univ.filter fun i : Fin L ↦ bestFitBinsPrefix D mUB t i = []).Nonempty :=
        Finset.card_pos.mp (by have := (bestFitBinsPrefix_inv D mUB ht_lt.le).2; omega)
      rw [bestFitBinsPrefix_succ_eq' D mUB ht_lt,
        hstep _ _ hne (by rw [length_clippedUserEntries]; exact min_le_right _ _), ih ht_lt.le]
      have hpart : (Finset.univ.filter fun s : Fin L ↦ s.1 < t + 1) =
          insert ⟨t, ht_lt⟩ (Finset.univ.filter fun s : Fin L ↦ s.1 < t) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hpart, Finset.sum_insert (by simp)]; ring
  rw [bestFitFinalBins_eq_prefix, hprefix L le_rfl,
    show (Finset.univ.filter fun s : Fin L ↦ s.1 < L) = Finset.univ by ext s; simp,
    Equiv.sum_comp (sortedUserPerm m) fun ℓ ↦
      ((clippedUserEntries D mUB ℓ).map ArrayEntry.value).sum]
  exact sum_map_value_clippedUserEntries D mUB

/-- Full-array bridge for `BestFit` when all nonempty arrays have length `mUB` (`minimax.tex:4`). -/
theorem arrayAvgBest_eq_fArrIdeal_of_full {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    {mUB : ℕ}
    (hfull : ∀ i : Fin (bestFitArrayCount D mUB), (bestFitArrays D mUB i).length = mUB) :
    arrayAvgBest mUB D = fArrIdeal D mUB := by
  have hKmUB : bestFitArrayCount D mUB * mUB = gammaSum m mUB := by
    rw [← clippedSampleSum_eq_gammaSum, ← sum_length_bestFitFinalBins D mUB]
    have hsub : ∑ i : Fin L, (bestFitFinalBins D mUB i).length =
        ∑ i ∈ bestFitNonEmptyFinset D mUB, (bestFitFinalBins D mUB i).length := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
      have hni : ¬ (0 < (bestFitFinalBins D mUB i).length) :=
        fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
      omega
    rw [hsub, ← sum_bestFitArrays_eq D mUB List.length]; simp [hfull, mul_comm]
  rcases eq_or_lt_of_le (Nat.zero_le (bestFitArrayCount D mUB)) with hK0 | _
  · have hK0R : (bestFitArrayCount D mUB : ℝ) = 0 := by rw [← hK0, Nat.cast_zero]
    have hg0R : (gammaSum m mUB : ℝ) = 0 := by
      rw [show gammaSum m mUB = 0 by rw [← hKmUB, ← hK0, zero_mul], Nat.cast_zero]
    rw [arrayAvgBest_def, fArrIdeal_def, hK0R, hg0R, div_zero, div_zero]
  · have hbins_sum : ∑ i : Fin (bestFitArrayCount D mUB),
        ((bestFitArrays D mUB i).map ArrayEntry.value).sum =
        ∑ ℓ : Fin L, ∑ j : Fin (gamma (m ℓ) mUB),
          D ℓ ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩ := by
      rw [sum_bestFitArrays_eq D mUB fun A ↦ (A.map ArrayEntry.value).sum]
      have hsub : ∑ i ∈ bestFitNonEmptyFinset D mUB,
          ((bestFitFinalBins D mUB i).map ArrayEntry.value).sum =
          ∑ i : Fin L, ((bestFitFinalBins D mUB i).map ArrayEntry.value).sum := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        have hni : ¬ (0 < (bestFitFinalBins D mUB i).length) :=
          fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)
        have hnil : bestFitFinalBins D mUB i = [] := List.length_eq_zero_iff.mp (by omega)
        simp [hnil]
      rw [hsub, sum_bestFitFinalBins_map_value]
    have hmean_sum : ∑ i : Fin (bestFitArrayCount D mUB), arrayMean (bestFitArrays D mUB i) =
        (∑ i : Fin (bestFitArrayCount D mUB),
          ((bestFitArrays D mUB i).map ArrayEntry.value).sum) / (mUB : ℝ) := by
      simp_rw [arrayMean_def, arrayFill_def, hfull, ← Finset.sum_div]
    rw [arrayAvgBest_def, hmean_sum, hbins_sum, div_div, ← Nat.cast_mul, mul_comm mUB _,
      hKmUB, fArrIdeal_def]

/-- Monotonicity of any minimax minimizers `k₁, k₂ ∈ [m_⋆, m^★]` at `0 < ε₁ < ε₂` (`0 < U`). -/
theorem le_of_isMin_EEpsWorst_lt {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    {U : ℝ} (hU : 0 < U) {ε₁ ε₂ : ℝ} (hε1 : 0 < ε₁) (hε12 : ε₁ < ε₂) {k₁ k₂ : ℕ}
    (hk1_lo : minUserSamples m ≤ k₁) (hk1_hi : k₁ ≤ maxUserSamples m)
    (hmin1 : EEpsWorst U m ε₁ k₁ = EEpsMin U m ε₁)
    (hk2_lo : minUserSamples m ≤ k₂) (hk2_hi : k₂ ≤ maxUserSamples m)
    (hmin2 : EEpsWorst U m ε₂ k₂ = EEpsMin U m ε₂) :
    k₁ ≤ k₂ := by
  by_contra hnot; push Not at hnot
  have hε2 : 0 < ε₂ := lt_trans hε1 hε12
  have hk1_pos : 0 < k₁ := lt_of_lt_of_le (minUserSamples_pos hL hm) hk1_lo
  have hk2_pos : 0 < k₂ := lt_of_lt_of_le (minUserSamples_pos hL hm) hk2_lo
  have hE1_le := hmin1 ▸ EEpsMin_le U m ε₁ hk2_lo hk2_hi
  have hE2_le := hmin2 ▸ EEpsMin_le U m ε₂ hk1_lo hk1_hi
  have hgap := minimaxScaleGap_strictMono_Icc hL hm hU hε1 hε12 hk2_lo hnot
  have hdiff1 := EEpsWorst_sub_minimaxScaleGap hL hm hU.le hε1 hε2 hk1_pos
  have hdiff2 := EEpsWorst_sub_minimaxScaleGap hL hm hU.le hε1 hε2 hk2_pos
  linarith

/-- Non-vacuity witness for Section V (`minimax.tex`): `L = 3`, `m = ![4, 2, 1]`, `U = 65`,
`ε = 1 / 2`, where `m^{(ε)} = 2` lies strictly between `m_⋆ = 1` and `m^★ = 4`,
`ε ∈ (ε_min, ε_max)`, and `EEpsBestFor U D ε < EEpsMin U m ε`. -/
theorem exists_minimax_standing_witness :
    ∃ (L : ℕ) (m : Fin L → ℕ) (U ε : ℝ) (D : UserDatabase m),
      0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧ minUserSamples m < maxUserSamples m ∧
      0 < U ∧ 0 < ε ∧ InBoundedRange U D ∧
      0 < E1 D (mEps U m ε) ∧
      EEpsBestFor U D ε < EEpsMin U m ε ∧
      minUserSamples m < mEps U m ε ∧ mEps U m ε < maxUserSamples m ∧
      epsMin m < ε ∧ ε < epsMax m := by
  let D : UserDatabase exampleCounts := fun ℓ _ ↦ if ℓ = 0 then 65 else 0
  have hm_pos : ∀ ℓ : Fin 3, 0 < exampleCounts ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
  have hmin : minUserSamples exampleCounts = 1 := by
    rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples exampleCounts = 4 := by
    rw [maxUserSamples_pos_def (by decide)]; decide
  have htot : totalSamples exampleCounts = 7 := by rw [totalSamples_def]; decide
  have hU : (0 : ℝ) < 65 := by norm_num
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hD : InBoundedRange (65 : ℝ) D := (inBoundedRange_iff 65 D).mpr fun ℓ j ↦ by
    dsimp [D]; split_ifs <;> norm_num
  have hmEps : mEps (65 : ℝ) exampleCounts (1 / 2) = 2 := mEps_exampleCounts_mid
  have hfArr : fArrIdeal D 2 = 26 := by
    rw [fArrIdeal_def, show gammaSum exampleCounts 2 = 5 by rw [gammaSum_def]; decide]
    rw [Fin.sum_univ_three]
    have hg0 : gamma (exampleCounts 0) 2 = 2 := rfl
    have hg1 : gamma (exampleCounts 1) 2 = 2 := rfl
    have hg2 : gamma (exampleCounts 2) 2 = 1 := rfl
    have h0 : (∑ j : Fin (gamma (exampleCounts 0) 2),
        D 0 ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) = 130 := by
      simp [D, hg0]; norm_num
    have h1 : (∑ j : Fin (gamma (exampleCounts 1) 2),
        D 1 ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) = 0 := by
      simp [D]
    have h2 : (∑ j : Fin (gamma (exampleCounts 2) 2),
        D 2 ⟨j.1, lt_of_lt_of_le j.2 (gamma_le_left _ _)⟩) = 0 := by
      simp [D]
    rw [h0, h1, h2]; norm_num
  have hsamp : sampleAverage D = 260 / 7 := by
    rw [sampleAverage_def, htot, Fin.sum_univ_three]
    have h0 : (∑ j : Fin (exampleCounts 0), D 0 j) = 260 := by
      simp [D, show exampleCounts 0 = 4 from rfl]; norm_num
    have h1 : (∑ j : Fin (exampleCounts 1), D 1 j) = 0 := by simp [D]
    have h2 : (∑ j : Fin (exampleCounts 2), D 2 j) = 0 := by simp [D]
    rw [h0, h1, h2]; norm_num
  have hE1_pos : 0 < E1 D (mEps (65 : ℝ) exampleCounts (1 / 2)) := by
    rw [hmEps, E1_def, hfArr, hsamp]; norm_num
  have hE1_lt : E1 D 2 < E1Worst (65 : ℝ) exampleCounts 2 := by
    rw [E1_def, hfArr, hsamp, E1Worst_eq (by decide) hm_pos hU.le (by decide),
      show gammaSum exampleCounts 2 = 5 by rw [gammaSum_def]; decide, htot]
    norm_num
  have hbest_lt : EEpsBestFor (65 : ℝ) D (1 / 2) < EEpsMin (65 : ℝ) exampleCounts (1 / 2) := by
    calc EEpsBestFor (65 : ℝ) D (1 / 2)
        ≤ EEps (65 : ℝ) D (1 / 2) 2 :=
          EEpsBestFor_le 65 D (1 / 2) (by rw [hmin]; decide) (by rw [hmax]; decide)
      _ = E1 D 2 + E2Eps (65 : ℝ) exampleCounts (1 / 2) 2 := rfl
      _ < E1Worst (65 : ℝ) exampleCounts 2 + E2Eps (65 : ℝ) exampleCounts (1 / 2) 2 := by
          linarith [hE1_lt]
      _ = EEpsWorst (65 : ℝ) exampleCounts (1 / 2) 2 := rfl
      _ = EEpsMin (65 : ℝ) exampleCounts (1 / 2) := by
          rw [← hmEps, EEpsWorst_mEps_eq]
  refine ⟨3, exampleCounts, 65, 1 / 2, D, by decide, hm_pos, by rw [hmin, hmax]; decide,
    hU, hε, hD, hE1_pos, hbest_lt, by rw [hmin, hmEps]; decide, by rw [hmEps, hmax]; decide,
    ?_, ?_⟩
  · rw [epsMin_def, hmin, htot]; norm_num
  · rw [epsMax_def, hmin, htot]; norm_num

/-- `OPT-Array-Averaging` mechanism (`opt-array-av.tex:2`) using `BestFit` grouping with the
minimax-optimal clipping threshold `m^{(ε)} = mEps U m ε`. -/
@[expose] noncomputable def optArrayAvgMechanism {L : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  arrayAvgBestMechanism U (mEps U m ε) ε D

lemma optArrayAvgMechanism_def {L : ℕ} {m : Fin L → ℕ} (U ε : ℝ) (D : UserDatabase m) :
    optArrayAvgMechanism U ε D = arrayAvgBestMechanism U (mEps U m ε) ε D := rfl

/-- User-level `ε`-DP of `optArrayAvgMechanism` (`opt-array-av.tex:2`). -/
theorem isUserLevelDP_optArrayAvgMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    UserLevelDP U (optArrayAvgMechanism (m := m) U ε) ε :=
  isUserLevelDP_arrayAvgBestMechanism hL hm hU hε
    (mEps_pos hL hm U ε) (mEps_le_maxUserSamples U m ε)

/-- Case-2 refutation of Lemma VI.2 (`opt-array-av.tex:40-48`, `HasDerivAt` reading). -/
theorem not_lemma_derivative_hasDerivAt :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m →
      ∀ x ∈ Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ),
      HasDerivAt (EBar m) 0 x ↔ IsPaperStationaryCond m x) := by
  intro h
  let m : Fin 3 → ℕ := ![4, 3, 1]; have hm : ∀ ℓ : Fin 3, 0 < m ℓ := by decide
  have hanti : Antitone m := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 4 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have htot : totalSamples m = 8 := by rw [totalSamples_def]; decide
  have hq : qRatio m = 2 := by rw [qRatio_def, htot, hmax]; norm_num
  have hmean : meanUserSamples m = 8 / 3 := by rw [meanUserSamples_def, htot]; norm_num
  have hperm1 : orderPermDesc m 1 = 1 := by
    have h1 := apply_orderPermDesc_of_antitone hanti 1
    revert h1; generalize orderPermDesc m 1 = x; fin_cases x <;> simp [m]
  have hstat : IsPaperStationaryCond m 3 := ⟨2, by decide, by decide, hq, by
    rw [hmean]; change (8 : ℝ) / 3 ≤ (m (orderPermDesc m 1) : ℝ); rw [hperm1]; norm_num [m],
    by change (3 : ℝ) = (m (orderPermDesc m 1) : ℝ); rw [hperm1]; norm_num [m]⟩
  have hL0 : EBarLeftSlope m 3 = 0 := by
    rw [EBarLeftSlope_def, geCount_def, htot, hmax, hmean, Finset.card_filter, Nat.cast_sum]
    simp only [Fin.sum_univ_three, m]; norm_num
  have hR0 : EBarRightSlope m 3 = 1 / 8 := by
    rw [EBarRightSlope_def, gtCount_def, htot, hmax, hmean, Finset.card_filter, Nat.cast_sum]
    simp only [Fin.sum_univ_three, m]; norm_num
  exact not_differentiableAt_EBar_of_lt m (by rw [hL0, hR0]; norm_num)
    ((h (by decide) hm hanti (by rw [hmin, hmax]; decide) 3
      (by rw [hmin, hmax, Set.mem_Icc]; norm_num)).mpr hstat).differentiableAt

private lemma exampleCounts_optArrayAvg_witness :
    Antitone exampleCounts ∧ (∀ ℓ : Fin 3, 0 < exampleCounts ℓ) ∧
      minUserSamples exampleCounts < maxUserSamples exampleCounts ∧
      (∀ y : ℝ, ¬ IsPaperStationaryCond exampleCounts y) ∧
      (7 / 3 : ℝ) ∈ Set.Icc (minUserSamples exampleCounts : ℝ) (maxUserSamples exampleCounts : ℝ) ∧
      (0 : ℝ) ∈ EBarSubdiff exampleCounts (7 / 3) ∧
      EBar exampleCounts (7 / 3) <
        min (EBar exampleCounts (minUserSamples exampleCounts : ℝ))
          (EBar exampleCounts (maxUserSamples exampleCounts : ℝ)) ∧
      (2 : ℕ) ∈ Finset.Icc (minUserSamples exampleCounts) (maxUserSamples exampleCounts) ∧
      EBar exampleCounts (2 : ℝ) <
        min (EBar exampleCounts (minUserSamples exampleCounts : ℝ))
          (EBar exampleCounts (maxUserSamples exampleCounts : ℝ)) := by
  have hm : ∀ ℓ : Fin 3, 0 < exampleCounts ℓ := by decide
  have hanti : Antitone exampleCounts := by decide
  have hmin : minUserSamples exampleCounts = 1 := by
    rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples exampleCounts = 4 := by
    rw [maxUserSamples_pos_def (by decide)]; decide
  have htot : totalSamples exampleCounts = 7 := by rw [totalSamples_def]; decide
  have hq : qRatio exampleCounts = 7 / 4 := by rw [qRatio_def, htot, hmax]; norm_num
  have hmean : meanUserSamples exampleCounts = 7 / 3 := by
    rw [meanUserSamples_def, htot]; norm_num
  have hnot : ∀ y : ℝ, ¬ IsPaperStationaryCond exampleCounts y := by
    rintro y ⟨k, _, _, hkq, _⟩
    rw [hq] at hkq
    have : 7 = k * 4 := Nat.cast_injective (R := ℝ) (by simp; linarith)
    omega
  have hL0 : EBarLeftSlope exampleCounts (7 / 3) = -1 / 7 := by
    rw [EBarLeftSlope_def, geCount_def, htot, hmax, hmean, Finset.card_filter, Nat.cast_sum]
    simp only [Fin.sum_univ_three, exampleCounts]
    norm_num
  have hR0 : EBarRightSlope exampleCounts (7 / 3) = 3 / 28 := by
    rw [EBarRightSlope_def, gtCount_def, htot, hmax, hmean, Finset.card_filter, Nat.cast_sum]
    simp only [Fin.sum_univ_three, exampleCounts]
    norm_num
  have h0 : (0 : ℝ) ∈ EBarSubdiff exampleCounts (7 / 3) := by
    rw [mem_EBarSubdiff_iff, hL0, hR0]; norm_num
  have hE (y : ℝ) : EBar exampleCounts y =
      1 - (min 4 y + min 2 y + min 1 y) / 7 + max (y / 4) (7 / 3 / 4) := by
    rw [EBar_def, E2Bar_def, gammaSumReal_def, Fin.sum_univ_three, htot, hmax, hmean]
    simp [exampleCounts]
  refine ⟨hanti, hm, by rw [hmin, hmax]; decide, hnot,
    by rw [hmin, hmax, Set.mem_Icc]; norm_num, h0,
    by rw [hmin, hmax, hE, hE, hE]; norm_num,
    by rw [hmin, hmax, Finset.mem_Icc]; decide,
    by rw [hmin, hmax, hE, hE, hE]; norm_num⟩

/-- Case-2 refutation of Lemma VI.2 (`opt-array-av.tex:40-48`, subdifferential reading). -/
theorem not_lemma_derivative_subdiff :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m →
      ∀ x ∈ Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ),
      (0 : ℝ) ∈ EBarSubdiff m x ↔ IsPaperStationaryCond m x) := by
  intro h
  obtain ⟨hanti, hm, hlt, hnot, hx_mem, h0, _, _, _⟩ := exampleCounts_optArrayAvg_witness
  exact hnot (7 / 3) ((h (by decide) hm hanti hlt (7 / 3) hx_mem).mp h0)

/-- Case-2 refutation of Lemma VI.2 (`opt-array-av.tex:40-58`, `paperSubderivFormula` reading). -/
theorem not_lemma_derivative_paperSubderivFormula :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m →
      ∀ x ∈ Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ),
      paperSubderivFormula m x = 0 ↔ IsPaperStationaryCond m x) := by
  intro h
  let m : Fin 7 → ℕ := ![10, 3, 3, 1, 1, 1, 1]; have hm : ∀ ℓ : Fin 7, 0 < m ℓ := by decide
  have hanti : Antitone m := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 10 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have htot : totalSamples m = 20 := by rw [totalSamples_def]; decide
  have hq : qRatio m = 2 := by rw [qRatio_def, htot, hmax]; norm_num
  have hmean : meanUserSamples m = 20 / 7 := by rw [meanUserSamples_def, htot]; norm_num
  have hperm1 : orderPermDesc m 1 = 1 ∨ orderPermDesc m 1 = 2 := by
    have h1 := apply_orderPermDesc_of_antitone hanti 1
    revert h1; generalize orderPermDesc m 1 = x; fin_cases x <;> simp [m]
  have hm_perm1 : m (orderPermDesc m 1) = 3 := by
    rcases hperm1 with h1 | h1 <;> simp [h1, m]
  have hstat : IsPaperStationaryCond m 3 := ⟨2, by decide, by decide, hq, by
    rw [hmean]; change (20 : ℝ) / 7 ≤ (m (orderPermDesc m 1) : ℝ); rw [hm_perm1]; norm_num,
    by change (3 : ℝ) = (m (orderPermDesc m 1) : ℝ); rw [hm_perm1]; norm_num⟩
  have hne : paperSubderivFormula m 3 ≠ 0 := by
    rw [paperSubderivFormula_def, geCount_def, htot, hmax, hmean, Finset.card_filter, Nat.cast_sum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, m]
    norm_num
  exact hne ((h (by decide) hm hanti (by rw [hmin, hmax]; decide) 3
    (by rw [hmin, hmax, Set.mem_Icc]; norm_num)).mpr hstat)

/-- Case-2 refutation of Step (ii) (`opt-array-av.tex:60-64`) under all standing hypotheses. -/
theorem not_optArrayAvg_step_ii :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → (∀ y : ℝ, ¬ IsPaperStationaryCond m y) →
      ∃ x : ℝ, (x = (minUserSamples m : ℝ) ∨ x = (maxUserSamples m : ℝ)) ∧
        IsMinOn (EBar m) (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) x) := by
  intro h
  obtain ⟨hanti, hm, hlt, hnot, hx_mem, _, hlt_min, _, _⟩ := exampleCounts_optArrayAvg_witness
  obtain ⟨xb, hxb_eq, hxb_min⟩ := h (by decide) hm hanti hlt hnot
  have hle : EBar exampleCounts xb ≤ EBar exampleCounts (7 / 3) := hxb_min hx_mem
  rcases hxb_eq with rfl | rfl <;> linarith [min_le_left
    (EBar exampleCounts (minUserSamples exampleCounts : ℝ))
    (EBar exampleCounts (maxUserSamples exampleCounts : ℝ)),
    min_le_right (EBar exampleCounts (minUserSamples exampleCounts : ℝ))
    (EBar exampleCounts (maxUserSamples exampleCounts : ℝ))]

/-- Case-2 refutation of Step (ii) (`opt-array-av.tex:60-64`) over integer thresholds
`k ∈ Finset.Icc (minUserSamples m) (maxUserSamples m)` under all standing hypotheses. -/
theorem not_optArrayAvg_step_ii_nat :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → (∀ y : ℝ, ¬ IsPaperStationaryCond m y) →
      ∃ k ∈ Finset.Icc (minUserSamples m) (maxUserSamples m),
        (k = minUserSamples m ∨ k = maxUserSamples m) ∧
        ∀ j ∈ Finset.Icc (minUserSamples m) (maxUserSamples m),
          EBar m (k : ℝ) ≤ EBar m (j : ℝ)) := by
  intro h
  obtain ⟨hanti, hm, hlt, hnot, _, _, _, h2_mem, hlt2⟩ := exampleCounts_optArrayAvg_witness
  obtain ⟨kb, _, hkb_eq, hkb_min⟩ := h (by decide) hm hanti hlt hnot
  have hle : EBar exampleCounts (kb : ℝ) ≤ EBar exampleCounts (2 : ℝ) := hkb_min 2 h2_mem
  rcases hkb_eq with rfl | rfl <;> linarith [min_le_left
    (EBar exampleCounts (minUserSamples exampleCounts : ℝ))
    (EBar exampleCounts (maxUserSamples exampleCounts : ℝ)),
    min_le_right (EBar exampleCounts (minUserSamples exampleCounts : ℝ))
    (EBar exampleCounts (maxUserSamples exampleCounts : ℝ))]

/-- Standing non-vacuity witness for Section VI (`opt-array-av.tex`). -/
theorem exists_optArrayAvg_standing_witness :
    ∃ (L : ℕ) (m : Fin L → ℕ) (U x : ℝ),
      0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧ minUserSamples m < maxUserSamples m ∧ 0 < U ∧
      IsPaperStationaryCond m x ∧ (0 : ℝ) ∈ EBarSubdiff m x ∧
      IsMinOn (EBar m) Set.univ x ∧
      IsMinOn (EBar m) (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) x ∧
      IsMinOn (EBar m) Set.univ (EBarOpt m) ∧
      UserLevelDP U (optArrayAvgMechanism (m := m) U 1) 1 := by
  let m : Fin 3 → ℕ := ![4, 3, 1]; have hm : ∀ ℓ : Fin 3, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 4 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have htot : totalSamples m = 8 := by rw [totalSamples_def]; decide
  have hq : qRatio m = 2 := by rw [qRatio_def, htot, hmax]; norm_num
  have hmean : meanUserSamples m = 8 / 3 := by rw [meanUserSamples_def, htot]; norm_num
  have hperm1 : orderPermDesc m 1 = 1 := by
    have h1 := apply_orderPermDesc_of_antitone (by decide : Antitone m) 1
    revert h1; generalize orderPermDesc m 1 = x; fin_cases x <;> simp [m]
  have hidx : (⟨2 - 1, by omega⟩ : Fin 3) = 1 := rfl
  have hstat : IsPaperStationaryCond m 3 := ⟨2, by decide, by decide, hq, by
    rw [hmean, hidx, hperm1]; norm_num [m], by rw [hidx, hperm1]; norm_num [m]⟩
  obtain ⟨h0, huniv, hicc⟩ := isMinOn_of_isPaperStationaryCond (by decide) hm hstat
  exact ⟨3, m, 65, 3, by decide, hm, by rw [hmin, hmax]; decide, by norm_num, hstat, h0, huniv,
    hicc, (EBarOpt_isMinOn (by decide) hm).1,
    isUserLevelDP_optArrayAvgMechanism (by decide) hm (by norm_num) one_pos⟩

end SectionVAndSectionVIBridges

end Papers.arxiv_2401_15906

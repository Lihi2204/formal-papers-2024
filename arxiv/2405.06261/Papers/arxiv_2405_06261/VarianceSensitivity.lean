module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, "On
   Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error",
   arXiv:2405.06261 (v1), https://arxiv.org/abs/2405.06261. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06261.Defs
public import PaperLib.Probability.PopoviciuVariance

import Mathlib.Tactic

/-!
# Single-Grid Mean and Variance Sensitivities (`arXiv:2405.06261v1`, §3 & App. A–C)

Formalizes Section 3 (`pseudo-user.tex`) and Appendices A–C (`app-lem-app1.tex`,
`app-lem-app2.tex`, `app-varsens.tex`) of V. Arvind Rameshwar and Anshoo Tandon, *On Improving
the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error*
(`arXiv:2405.06261v1`):

- **Mean sensitivity (`eq:deltamean`)**: `gridScalarSensitivity_singleMean`,
  `userSensitivity_comp_toGrid`, `userSensitivity_gridMean`.
- **Variance decomposition & reduction (`lem:app1`, `lem:app2`)**: `userMean`, `otherMean`,
  `singleVar_decomp_user`, `lem_app1`, `lem_app2`.
- **Variance sensitivity (`prop:varsens`, `cor:sensvaritem`)**: `prop_varsens_upper`,
  `prop_varsens`, `cor_sensvaritem`.
- **Clipped estimators (`eq:muarrsens`, `lem:vararrsens`)**: `clipCount`, `clipGridDataset`,
  `extendClipGridDataset`, `eq_muarrsens`, `lem_vararrsens`.
- **Mechanisms `M_b` and `M_clip`**: `gridBaselineMechanism`, `gridClipMechanism`,
  `baselineGridMechanism`, `clipGridMechanism`, DP guarantees, and
  `nonvacuity_varianceSensitivity`.
-/

namespace Papers.arxiv_2405_06261

open MeasureTheory InformationTheory

public section

/-! ## Mean sensitivity (`eq:deltamean`, `pseudo-user.tex:50-54`) -/

lemma pos_of_singleTotalSamples_pos {L : ℕ} {m : Fin L → ℕ}
    (hm : 0 < singleTotalSamples m) : 0 < L :=
  Nat.pos_of_ne_zero fun h0 ↦ by subst h0; rw [singleTotalSamples_def] at hm; simp at hm

private lemma sum_univ_const_mul {L : ℕ} (m : Fin L → ℕ) (c : ℝ) :
    ∑ ℓ : Fin L, ∑ _j : Fin (m ℓ), c = (singleTotalSamples m : ℝ) * c := by
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
    ← Nat.cast_sum, ← singleTotalSamples_def]

private def zeroGrid {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) : GridDataset m U :=
  constGridDataset m 0 (Set.left_mem_Icc.mpr hU)

private lemma zeroGrid_samples {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U)
    (ℓ : Fin L) (j : Fin (m ℓ)) : (zeroGrid m hU).samples ℓ j = 0 := by
  unfold zeroGrid; exact constGridDataset_samples m 0 (Set.left_mem_Icc.mpr hU) ℓ j

private lemma singleMean_eq_of_all_eq {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hm : 0 < singleTotalSamples m) {D : GridDataset m U} (c : ℝ)
    (h : ∀ ℓ j, D.samples ℓ j = c) : singleMean D = c := by
  rw [singleMean_def, Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ h ℓ j,
    sum_univ_const_mul, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hm).ne']

private lemma singleVar_eq_zero_of_all_eq {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {D : GridDataset m U} (c : ℝ) (h : ∀ ℓ j, D.samples ℓ j = c) : singleVar D = 0 := by
  rw [singleVar_def]
  by_cases hm : singleTotalSamples m = 0
  · simp [hm]
  · have hμ := singleMean_eq_of_all_eq (Nat.pos_of_ne_zero hm) c h
    rw [Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [h ℓ j, hμ, sub_self, sq, mul_zero], zero_div]

private lemma singleMean_zeroGrid {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) :
    singleMean (zeroGrid m hU) = 0 := by
  rw [singleMean_def, Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun j _ ↦
    zeroGrid_samples m hU ℓ j, zero_div]

private lemma singleVar_zeroGrid {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) :
    singleVar (zeroGrid m hU) = 0 :=
  singleVar_eq_zero_of_all_eq 0 (zeroGrid_samples m hU)

private noncomputable def spikeGridDataset {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U)
    (k : Fin L) (h : ℕ) : GridDataset m U where
  samples ℓ j := if ℓ = k ∧ (j : ℕ) < h then U else 0
  mem_Icc ℓ j := by split_ifs <;> [exact ⟨hU, le_rfl⟩; exact ⟨le_rfl, hU⟩]

private lemma spikeGridDataset_samples {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U)
    (k : Fin L) (h : ℕ) (ℓ : Fin L) (j : Fin (m ℓ)) :
    (spikeGridDataset m hU k h).samples ℓ j = if ℓ = k ∧ (j : ℕ) < h then U else 0 := by
  unfold spikeGridDataset; rfl

private lemma gridUserNeighbors_spike_zeroGrid {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U)
    (k : Fin L) (h : ℕ) : GridUserNeighbors (spikeGridDataset m hU k h) (zeroGrid m hU) := by
  rw [gridUserNeighbors_iff]; refine ⟨k, (gridUserDiffersAt_iff _ _ k).mpr fun ℓ hne ↦ ?_⟩
  funext j; rw [spikeGridDataset_samples, zeroGrid_samples]; exact ite_eq_right fun hc ↦ hne hc.1

private lemma sum_fin_ite_lt (n h : ℕ) (hn : h ≤ n) (a b : ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < h then a else b) = (h : ℝ) * a + ((n - h : ℕ) : ℝ) * b := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < h then a else b)]
  conv_lhs => rw [(Nat.add_sub_cancel' hn).symm, Finset.sum_range_add]
  rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi),
    Finset.sum_congr rfl fun _ _ ↦ ite_eq_right (by omega), Finset.sum_const,
    Finset.sum_const, Finset.card_range, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]

private lemma sum_spikeGrid_k {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (k : Fin L) {h : ℕ} (hh : h ≤ m k) (f : ℝ → ℝ) :
    ∑ j : Fin (m k), f ((spikeGridDataset m hU k h).samples k j) =
      (h : ℝ) * f U + ((m k - h : ℕ) : ℝ) * f 0 := by
  have hcongr : ∑ j : Fin (m k), f ((spikeGridDataset m hU k h).samples k j) =
      ∑ j : Fin (m k), (if (j : ℕ) < h then f U else f 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [spikeGridDataset_samples]; by_cases hj : (j : ℕ) < h
      · rw [ite_eq_left ⟨rfl, hj⟩, ite_eq_left hj]
      · rw [ite_eq_right fun hc ↦ hj hc.2, ite_eq_right hj]
  rw [hcongr, sum_fin_ite_lt (m k) h hh (f U) (f 0)]

private lemma singleMean_spikeGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (k : Fin L) {h : ℕ} (hh : h ≤ m k) :
    singleMean (spikeGridDataset m hU k h) = (h : ℝ) * U / (singleTotalSamples m : ℝ) := by
  rw [singleMean_def, Finset.sum_eq_single k (fun ℓ _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by
    rw [spikeGridDataset_samples]; exact ite_eq_right fun hc ↦ hne hc.1) (by simp),
    sum_spikeGrid_k hU k hh (fun x ↦ x), mul_zero, add_zero]

private lemma singleVar_spikeGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (hm : 0 < singleTotalSamples m) (k : Fin L) {h : ℕ} (hh : h ≤ m k) :
    singleVar (spikeGridDataset m hU k h) =
      U ^ 2 * (h : ℝ) * ((singleTotalSamples m : ℝ) - (h : ℝ)) /
        (singleTotalSamples m : ℝ) ^ 2 := by
  set N : ℝ := (singleTotalSamples m : ℝ)
  have hNne : N ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  set μ : ℝ := singleMean (spikeGridDataset m hU k h)
  have hμ : μ = (h : ℝ) * U / N := singleMean_spikeGridDataset hU k hh
  have hsum_k := sum_spikeGrid_k hU k hh (fun x ↦ (x - μ) ^ 2)
  have hsum_ot : ∑ ℓ ∈ Finset.univ.erase k,
      ∑ j : Fin (m ℓ), ((spikeGridDataset m hU k h).samples ℓ j - μ) ^ 2 =
      (∑ ℓ ∈ Finset.univ.erase k, (m ℓ : ℝ)) * μ ^ 2 := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [spikeGridDataset_samples, ite_eq_right fun hc ↦ Finset.ne_of_mem_erase hℓ hc.1,
        zero_sub, neg_sq]]
    simp
  have hNcast : ∑ ℓ ∈ Finset.univ.erase k, (m ℓ : ℝ) = N - (m k : ℝ) := by
    have hadd : (m k : ℝ) + ∑ ℓ ∈ Finset.univ.erase k, (m ℓ : ℝ) = N := by
      rw [← Nat.cast_sum, ← Nat.cast_add,
        Finset.add_sum_erase Finset.univ m (Finset.mem_univ k), ← singleTotalSamples_def]
    linarith
  rw [singleVar_def]
  change (∑ ℓ : Fin L, ∑ j : Fin (m ℓ),
      ((spikeGridDataset m hU k h).samples ℓ j - μ) ^ 2) / N = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hsum_k, hsum_ot, Nat.cast_sub hh,
    zero_sub, neg_sq, hNcast, hμ]
  field_simp [hNne]; ring

/-- **Mean sensitivity (`eq:deltamean`, `pseudo-user.tex:50-54`)**: On a single grid with
`0 ≤ U` and `0 < singleTotalSamples m`,
`gridScalarSensitivity singleMean = U * singleMaxContrib m / singleTotalSamples m`. -/
theorem gridScalarSensitivity_singleMean {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hm : 0 < singleTotalSamples m) :
    gridScalarSensitivity (singleMean (m := m) (U := U)) =
      U * (singleMaxContrib m : ℝ) / (singleTotalSamples m : ℝ) := by
  have hL : 0 < L := pos_of_singleTotalSamples_pos hm
  have hden : (0 : ℝ) < (singleTotalSamples m : ℝ) := Nat.cast_pos.mpr hm
  let D₀ := zeroGrid m hU
  have hne : ({ r : ℝ | ∃ D₁ D₂ : GridDataset m U,
      GridUserNeighbors D₁ D₂ ∧ r = |singleMean D₁ - singleMean D₂| }).Nonempty :=
    ⟨0, D₀, D₀, (gridUserNeighbors_iff _ _).mpr
      ⟨⟨0, hL⟩, (gridUserDiffersAt_iff _ _ _).mpr fun _ _ ↦ rfl⟩, by simp⟩
  refine le_antisymm ?_ ?_
  · rw [gridScalarSensitivity_def]; refine csSup_le hne ?_; rintro _ ⟨D₁, D₂, hN, rfl⟩
    rw [gridUserNeighbors_iff] at hN; rcases hN with ⟨k, hk⟩; rw [gridUserDiffersAt_iff] at hk
    have hdiff : singleMean D₁ - singleMean D₂ =
        (∑ j : Fin (m k), (D₁.samples k j - D₂.samples k j)) / (singleTotalSamples m : ℝ) := by
      rw [singleMean_def, singleMean_def, ← sub_div, ← Finset.sum_sub_distrib]; congr 1
      rw [Finset.sum_eq_single k (fun ℓ _ hne_k ↦ by rw [hk ℓ hne_k, sub_self]) (by simp),
        Finset.sum_sub_distrib]
    have habs : |∑ j : Fin (m k), (D₁.samples k j - D₂.samples k j)| ≤
        U * (singleMaxContrib m : ℝ) := calc
      _ ≤ ∑ j : Fin (m k), |D₁.samples k j - D₂.samples k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (m k), U := Finset.sum_le_sum fun j _ ↦ abs_sub_le_of_nonneg_of_le
          (D₁.mem_Icc k j).1 (D₁.mem_Icc k j).2 (D₂.mem_Icc k j).1 (D₂.mem_Icc k j).2
      _ = (m k : ℝ) * U := by simp
      _ ≤ (singleMaxContrib m : ℝ) * U :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_singleMaxContrib m k)) hU
      _ = U * (singleMaxContrib m : ℝ) := mul_comm _ _
    rw [hdiff, abs_div, abs_of_pos hden]; exact div_le_div_of_nonneg_right habs hden.le
  · obtain ⟨k, hk⟩ := exists_eq_singleMaxContrib hL m
    have hval : |singleMean (spikeGridDataset m hU k (m k)) - singleMean D₀| =
        U * (singleMaxContrib m : ℝ) / (singleTotalSamples m : ℝ) := by
      rw [singleMean_spikeGridDataset hU k le_rfl, singleMean_zeroGrid m hU, sub_zero,
        abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hU) hden.le), hk, mul_comm U]
    rw [← hval]
    exact abs_sub_le_gridScalarSensitivity (continuous_singleMean m U)
      (gridUserNeighbors_spike_zeroGrid m hU k (m k))

private def replaceGridDataset {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (g : Fin G) (A : GridDataset (m g) U) : Dataset m U where
  samples g' ℓ j := if h : g' = g then A.samples ℓ (Fin.cast (by rw [h]) j) else 0
  mem_Icc g' ℓ j := by split_ifs <;> [exact A.mem_Icc ℓ _; exact ⟨le_rfl, hU⟩]

private lemma replaceGridDataset_toGrid {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (g : Fin G) (A : GridDataset (m g) U) : (replaceGridDataset hU g A).toGrid g = A := by
  ext ℓ j; rw [Dataset.toGrid_samples]; dsimp only [replaceGridDataset]
  rw [dite_eq_left rfl]; rfl

private lemma userNeighbors_replaceGridDataset {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (g : Fin G) {A₁ A₂ : GridDataset (m g) U}
    (hN : GridUserNeighbors A₁ A₂) :
    UserNeighbors (replaceGridDataset hU g A₁) (replaceGridDataset hU g A₂) := by
  rw [gridUserNeighbors_iff] at hN; rcases hN with ⟨k, hk⟩
  rw [gridUserDiffersAt_iff] at hk; rw [userNeighbors_iff]
  refine ⟨k, (userDiffersAt_iff _ _ k).mpr fun g' ℓ hne ↦ ?_⟩
  funext j; dsimp only [replaceGridDataset]
  by_cases hg : g' = g
  · rw [dite_eq_left hg, dite_eq_left hg]; exact congrFun (hk ℓ hne) _
  · rw [dite_eq_right hg, dite_eq_right hg]

/-- Bridge relating multi-grid `userSensitivity` of a grid-local scalar statistic
`D ↦ ![θ (D.toGrid g)]` to single-grid `gridScalarSensitivity θ`. -/
theorem userSensitivity_comp_toGrid {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (g : Fin G) (θ : GridDataset (m g) U → ℝ) :
    userSensitivity (fun D : Dataset m U ↦ ![θ (D.toGrid g)]) = gridScalarSensitivity θ := by
  rw [userSensitivity_def, gridScalarSensitivity_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨D₁, D₂, hN, rfl⟩; exact ⟨D₁.toGrid g, D₂.toGrid g, hN.toGrid g, by simp [l1Norm_def]⟩
  · rintro ⟨A₁, A₂, hN, rfl⟩
    exact ⟨replaceGridDataset hU g A₁, replaceGridDataset hU g A₂,
      userNeighbors_replaceGridDataset hU g hN, by simp [l1Norm_def, replaceGridDataset_toGrid]⟩

/-- Multi-grid mean sensitivity on grid `g` (`eq:deltamean`). -/
theorem userSensitivity_gridMean {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (g : Fin G) (hm : 0 < gridTotalSamples m g) :
    userSensitivity (fun D : Dataset m U ↦ ![gridMean D g]) =
      U * (gridMaxContrib m g : ℝ) / (gridTotalSamples m g : ℝ) := by
  have hfun : (fun D : Dataset m U ↦ ![gridMean D g]) =
      fun D : Dataset m U ↦ ![singleMean (D.toGrid g)] := by
    ext D i; fin_cases i; exact gridMean_def D g
  rw [hfun, userSensitivity_comp_toGrid hU g (singleMean (m := m g) (U := U))]
  have hm' : 0 < singleTotalSamples (m g) := by
    rwa [singleTotalSamples_def, ← gridTotalSamples_def]
  have hres := gridScalarSensitivity_singleMean hU hm'
  rwa [singleMaxContrib_def, singleTotalSamples_def, ← gridMaxContrib_def,
    ← gridTotalSamples_def] at hres

/-! ## User-wise variance decomposition, `lem:app1`, and `lem:app2` -/

/-- Total sample count contributed by users other than `k`. -/
def otherTotalSamples {L : ℕ} (m : Fin L → ℕ) (k : Fin L) : ℕ :=
  ∑ ℓ ∈ Finset.univ.erase k, m ℓ

lemma otherTotalSamples_def {L : ℕ} (m : Fin L → ℕ) (k : Fin L) :
    otherTotalSamples m k = ∑ ℓ ∈ Finset.univ.erase k, m ℓ := by unfold otherTotalSamples; rfl

lemma singleTotalSamples_eq_add_otherTotalSamples {L : ℕ} (m : Fin L → ℕ) (k : Fin L) :
    singleTotalSamples m = m k + otherTotalSamples m k := by
  rw [singleTotalSamples_def, otherTotalSamples_def,
    Finset.add_sum_erase Finset.univ m (Finset.mem_univ k)]

private lemma sum_erase_const_mul {L : ℕ} (m : Fin L → ℕ) (k : Fin L) (c : ℝ) :
    ∑ ℓ ∈ Finset.univ.erase k, ∑ _j : Fin (m ℓ), c = (otherTotalSamples m k : ℝ) * c := by
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_mul,
    ← Nat.cast_sum, ← otherTotalSamples_def]

private def otherFinset {L : ℕ} (m : Fin L → ℕ) (k : Fin L) :
    Finset ((ℓ : Fin L) × Fin (m ℓ)) :=
  (Finset.univ.erase k).sigma fun ℓ ↦ (Finset.univ : Finset (Fin (m ℓ)))

private lemma otherFinset_card {L : ℕ} (m : Fin L → ℕ) (k : Fin L) :
    (otherFinset m k).card = otherTotalSamples m k := by
  unfold otherFinset; simp [Finset.card_sigma, otherTotalSamples_def]

private lemma sum_otherFinset {L : ℕ} (m : Fin L → ℕ) (k : Fin L)
    (f : (ℓ : Fin L) → Fin (m ℓ) → ℝ) :
    ∑ p ∈ otherFinset m k, f p.1 p.2 = ∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), f ℓ j := by
  unfold otherFinset; simp [Finset.sum_sigma]

private lemma finset_mean_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ) {U : ℝ} (hU : 0 ≤ U)
    (hf : ∀ i ∈ s, f i ∈ Set.Icc 0 U) : (∑ i ∈ s, f i) / (s.card : ℝ) ∈ Set.Icc 0 U := by
  by_cases h0 : s.card = 0
  · simp [h0, hU]
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hle : ∑ i ∈ s, f i ≤ (s.card : ℝ) * U := calc
      ∑ i ∈ s, f i ≤ ∑ _i ∈ s, U := Finset.sum_le_sum fun i hi ↦ (hf i hi).2
      _ = (s.card : ℝ) * U := by simp
    exact ⟨div_nonneg (Finset.sum_nonneg fun i hi ↦ (hf i hi).1) hpos.le,
      (div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hle)⟩

/-- Sample mean of user `k`'s records in a single grid (`ν(A)`, `pseudo-user.tex:96`), equal to
`0` when `m k = 0`. -/
noncomputable def userMean {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) : ℝ :=
  (∑ j : Fin (m k), D.samples k j) / (m k : ℝ)

lemma userMean_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) (k : Fin L) :
    userMean D k = (∑ j : Fin (m k), D.samples k j) / (m k : ℝ) := by unfold userMean; rfl

lemma userMean_mem_Icc {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (D : GridDataset m U) (k : Fin L) : userMean D k ∈ Set.Icc 0 U := by
  rw [userMean_def]
  simpa [Finset.card_fin] using finset_mean_mem_Icc (Finset.univ : Finset (Fin (m k)))
    (D.samples k) hU fun j _ ↦ D.mem_Icc k j

/-- Sample mean of all records contributed by users other than `k` (`ν(A^c)`,
`pseudo-user.tex:102`), equal to `0` when `otherTotalSamples m k = 0`. -/
noncomputable def otherMean {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) : ℝ :=
  (∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), D.samples ℓ j) / (otherTotalSamples m k : ℝ)

lemma otherMean_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) (k : Fin L) :
    otherMean D k = (∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), D.samples ℓ j) /
      (otherTotalSamples m k : ℝ) := by unfold otherMean; rfl

lemma otherMean_mem_Icc {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (D : GridDataset m U) (k : Fin L) : otherMean D k ∈ Set.Icc 0 U := by
  rw [otherMean_def, ← sum_otherFinset, ← otherFinset_card]
  exact finset_mean_mem_Icc (otherFinset m k) (fun p ↦ D.samples p.1 p.2) hU
    fun p _ ↦ D.mem_Icc p.1 p.2

lemma otherMean_eq_of_gridUserDiffersAt {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {D₁ D₂ : GridDataset m U} {k : Fin L} (h : GridUserDiffersAt D₁ D₂ k) :
    otherMean D₁ k = otherMean D₂ k := by
  rw [gridUserDiffersAt_iff] at h; rw [otherMean_def, otherMean_def]; congr 1
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [h ℓ (Finset.ne_of_mem_erase hℓ)]

private lemma otherMean_zeroGrid {L : ℕ} (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) (k : Fin L) :
    otherMean (zeroGrid m hU) k = 0 := by
  rw [otherMean_def, Finset.sum_eq_zero fun ℓ _ ↦ Finset.sum_eq_zero fun j _ ↦
    zeroGrid_samples m hU ℓ j, zero_div]

lemma singleMean_eq_weighted_userMean_otherMean {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) :
    (singleTotalSamples m : ℝ) * singleMean D =
      (m k : ℝ) * userMean D k + (otherTotalSamples m k : ℝ) * otherMean D k := by
  have h1 : (singleTotalSamples m : ℝ) * singleMean D =
      ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D.samples ℓ j := by
    by_cases hm : singleTotalSamples m = 0
    · rw [singleTotalSamples_def, Finset.sum_eq_zero_iff] at hm
      simp [singleTotalSamples_def, hm]
    · rw [singleMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]
  have h2 : (m k : ℝ) * userMean D k = ∑ j : Fin (m k), D.samples k j := by
    by_cases hmk : m k = 0
    · simp [hmk]
    · rw [userMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hmk)]
  have h3 : (otherTotalSamples m k : ℝ) * otherMean D k =
      ∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), D.samples ℓ j := by
    by_cases hot : otherTotalSamples m k = 0
    · have hot' : ∀ ℓ ∈ Finset.univ.erase k, m ℓ = 0 := by
        rwa [otherTotalSamples_def, Finset.sum_eq_zero_iff] at hot
      rw [hot, Nat.cast_zero, zero_mul]
      exact (Finset.sum_eq_zero fun ℓ hℓ ↦ by simp [hot' ℓ hℓ]).symm
    · rw [otherMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hot)]
  rw [h1, h2, h3, ← Finset.add_sum_erase Finset.univ (fun ℓ ↦ ∑ j : Fin (m ℓ), D.samples ℓ j)
    (Finset.mem_univ k)]

private lemma sum_sq_sub_eq_mean {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    let μ := (∑ i ∈ s, f i) / (s.card : ℝ)
    ∑ i ∈ s, (f i - c) ^ 2 = ∑ i ∈ s, (f i - μ) ^ 2 + (s.card : ℝ) * (μ - c) ^ 2 := by
  intro μ; by_cases h0 : s.card = 0
  · rw [Finset.card_eq_zero.mp h0]; simp
  · have hz : ∑ i ∈ s, (f i - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h0), sub_self]
    have hc : ∀ i, (f i - c) ^ 2 = (f i - μ) ^ 2 + 2 * (μ - c) * (f i - μ) + (μ - c) ^ 2 :=
      fun i ↦ by ring
    simp_rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]

private lemma sum_sq_sub_eq_otherMean {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ) :
    ∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), (D.samples ℓ j - c) ^ 2 =
      (∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), (D.samples ℓ j - otherMean D k) ^ 2) +
        (otherTotalSamples m k : ℝ) * (otherMean D k - c) ^ 2 := by
  have hid := sum_sq_sub_eq_mean (otherFinset m k) (fun p ↦ D.samples p.1 p.2) c
  dsimp only at hid
  rw [sum_otherFinset, otherFinset_card, ← otherMean_def,
    sum_otherFinset (f := fun ℓ j ↦ (D.samples ℓ j - c) ^ 2),
    sum_otherFinset (f := fun ℓ j ↦ (D.samples ℓ j - otherMean D k) ^ 2)] at hid
  exact hid

/-- Exact total-variance decomposition across user `k` and the remaining users `ℓ ≠ k`
(`app-lem-app1.tex:32-33`). -/
theorem singleVar_decomp_user {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) :
    (singleTotalSamples m : ℝ) * singleVar D =
      ∑ j : Fin (m k), (D.samples k j - userMean D k) ^ 2 +
        (m k : ℝ) * (userMean D k - singleMean D) ^ 2 +
        ∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), (D.samples ℓ j - otherMean D k) ^ 2 +
        (otherTotalSamples m k : ℝ) * (otherMean D k - singleMean D) ^ 2 := by
  by_cases hm : singleTotalSamples m = 0
  · have htot := singleTotalSamples_eq_add_otherTotalSamples m k; rw [hm] at htot
    have hmk : m k = 0 := by omega
    have hot : otherTotalSamples m k = 0 := by omega
    have hall : ∀ ℓ ∈ Finset.univ.erase k, m ℓ = 0 := by
      rwa [otherTotalSamples_def, Finset.sum_eq_zero_iff] at hot
    have h0 : ∑ ℓ ∈ Finset.univ.erase k,
        ∑ j : Fin (m ℓ), (D.samples ℓ j - otherMean D k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by simp [hall ℓ hℓ]
    have hkj : ∑ j : Fin (m k), (D.samples k j - userMean D k) ^ 2 = 0 := by simp [hmk]
    rw [singleVar_def, hm, h0, hkj, hmk, hot]; simp
  · have huser := sum_sq_sub_eq_mean (Finset.univ : Finset (Fin (m k))) (D.samples k)
      (singleMean D)
    dsimp only at huser; rw [Finset.card_fin, ← userMean_def] at huser
    rw [singleVar_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm), ← Finset.add_sum_erase
      Finset.univ (fun ℓ ↦ ∑ j : Fin (m ℓ), (D.samples ℓ j - singleMean D) ^ 2)
      (Finset.mem_univ k), huser, sum_sq_sub_eq_otherMean D k]
    ring

private lemma singleVar_decomp_user' {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hm : 0 < singleTotalSamples m) (D : GridDataset m U) (k : Fin L) :
    (singleTotalSamples m : ℝ) * singleVar D =
      ∑ j : Fin (m k), (D.samples k j - userMean D k) ^ 2 +
        (∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), (D.samples ℓ j - otherMean D k) ^ 2) +
        (m k : ℝ) * (otherTotalSamples m k : ℝ) / (singleTotalSamples m : ℝ) *
          (userMean D k - otherMean D k) ^ 2 := by
  have hNne : (singleTotalSamples m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have htot : (m k : ℝ) + (otherTotalSamples m k : ℝ) = (singleTotalSamples m : ℝ) := by
    exact_mod_cast (singleTotalSamples_eq_add_otherTotalSamples m k).symm
  have hμ : singleMean D = ((m k : ℝ) * userMean D k + (otherTotalSamples m k : ℝ) *
      otherMean D k) / (singleTotalSamples m : ℝ) := by
    rw [← singleMean_eq_weighted_userMean_otherMean D k, mul_div_cancel_left₀ _ hNne]
  rw [singleVar_decomp_user D k, hμ]; field_simp [hNne]; rw [← htot]; ring

private def replaceUserConstDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ) (hc : c ∈ Set.Icc 0 U) : GridDataset m U where
  samples ℓ _j := if ℓ = k then c else D.samples ℓ _j
  mem_Icc ℓ j := by split_ifs <;> [exact hc; exact D.mem_Icc ℓ j]

private lemma replaceUserConstDataset_samples_self {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ) (hc : c ∈ Set.Icc 0 U) (j : Fin (m k)) :
    (replaceUserConstDataset D k c hc).samples k j = c := by
  unfold replaceUserConstDataset; dsimp only; exact ite_eq_left rfl

private lemma replaceUserConstDataset_samples_ne {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ) (hc : c ∈ Set.Icc 0 U)
    {ℓ : Fin L} (hℓ : ℓ ≠ k) :
    (replaceUserConstDataset D k c hc).samples ℓ = D.samples ℓ := by
  unfold replaceUserConstDataset; dsimp only; funext j; exact ite_eq_right hℓ

private def replaceOtherConstDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ) (hc : c ∈ Set.Icc 0 U) : GridDataset m U where
  samples ℓ j := if h : ℓ = k then D.samples k (Fin.cast (by rw [h]) j) else c
  mem_Icc ℓ j := by split_ifs <;> [exact D.mem_Icc k _; exact hc]

private lemma replaceOtherConstDataset_samples_self {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ) (hc : c ∈ Set.Icc 0 U) (j : Fin (m k)) :
    (replaceOtherConstDataset D k c hc).samples k j = D.samples k j := by
  unfold replaceOtherConstDataset; dsimp only; rw [dite_eq_left rfl]; rfl

private lemma replaceOtherConstDataset_samples_ne {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ) (hc : c ∈ Set.Icc 0 U)
    {ℓ : Fin L} (hℓ : ℓ ≠ k) (j : Fin (m ℓ)) :
    (replaceOtherConstDataset D k c hc).samples ℓ j = c := by
  unfold replaceOtherConstDataset; dsimp only; exact dite_eq_right hℓ

private lemma userMean_replaceUserConst {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ) (hc : c ∈ Set.Icc 0 U) (hmk : 0 < m k) :
    userMean (replaceUserConstDataset D k c hc) k = c := by
  rw [userMean_def, Finset.sum_congr rfl fun j _ ↦
    replaceUserConstDataset_samples_self D k c hc j]
  simp [hmk.ne']

private lemma userMean_replaceOtherConst {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ) (hc : c ∈ Set.Icc 0 U) :
    userMean (replaceOtherConstDataset D k c hc) k = userMean D k := by
  rw [userMean_def, userMean_def]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ replaceOtherConstDataset_samples_self D k c hc j

private lemma otherMean_eq_of_other_const {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) (k : Fin L) (c : ℝ)
    (hother : ∀ ℓ ≠ k, ∀ j : Fin (m ℓ), D.samples ℓ j = c)
    (hot : 0 < otherTotalSamples m k) : otherMean D k = c := by
  rw [otherMean_def, Finset.sum_congr rfl fun ℓ hℓ ↦ Finset.sum_congr rfl fun j _ ↦
    hother ℓ (Finset.ne_of_mem_erase hℓ) j, sum_erase_const_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hot.ne')]

private lemma singleVar_eq_of_other_const {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hm : 0 < singleTotalSamples m) (D : GridDataset m U) (k : Fin L) (c : ℝ)
    (hother : ∀ ℓ ≠ k, ∀ j : Fin (m ℓ), D.samples ℓ j = c) :
    singleVar D =
      (∑ j : Fin (m k), (D.samples k j - userMean D k) ^ 2) / (singleTotalSamples m : ℝ) +
        (m k : ℝ) * (otherTotalSamples m k : ℝ) / (singleTotalSamples m : ℝ) ^ 2 *
          (userMean D k - c) ^ 2 ∧
      singleMean D = ((m k : ℝ) * userMean D k + (otherTotalSamples m k : ℝ) * c) /
        (singleTotalSamples m : ℝ) := by
  have hNpos : (0 : ℝ) < (singleTotalSamples m : ℝ) := Nat.cast_pos.mpr hm
  have hot_mul : (otherTotalSamples m k : ℝ) * otherMean D k =
      (otherTotalSamples m k : ℝ) * c := by
    by_cases hot0 : otherTotalSamples m k = 0
    · simp [hot0]
    · rw [otherMean_eq_of_other_const D k c hother (Nat.pos_of_ne_zero hot0)]
  have hμ : singleMean D = ((m k : ℝ) * userMean D k + (otherTotalSamples m k : ℝ) * c) /
      (singleTotalSamples m : ℝ) := by
    rw [← hot_mul, ← singleMean_eq_weighted_userMean_otherMean D k,
      mul_div_cancel_left₀ _ hNpos.ne']
  have hSS_ot : ∑ ℓ ∈ Finset.univ.erase k,
      ∑ j : Fin (m ℓ), (D.samples ℓ j - otherMean D k) ^ 2 = 0 := by
    by_cases hot0 : otherTotalSamples m k = 0
    · rw [otherTotalSamples_def, Finset.sum_eq_zero_iff] at hot0
      exact Finset.sum_eq_zero fun ℓ hℓ ↦ by simp [hot0 ℓ hℓ]
    · have hc := otherMean_eq_of_other_const D k c hother (Nat.pos_of_ne_zero hot0)
      exact Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hother ℓ (Finset.ne_of_mem_erase hℓ) j, hc, sub_self, sq, mul_zero]
  have hterm : (m k : ℝ) * (otherTotalSamples m k : ℝ) / (singleTotalSamples m : ℝ) *
      (userMean D k - otherMean D k) ^ 2 = (m k : ℝ) * (otherTotalSamples m k : ℝ) /
        (singleTotalSamples m : ℝ) * (userMean D k - c) ^ 2 := by
    by_cases hot0 : otherTotalSamples m k = 0
    · simp [hot0]
    · rw [otherMean_eq_of_other_const D k c hother (Nat.pos_of_ne_zero hot0)]
  have hd := singleVar_decomp_user' hm D k
  rw [hSS_ot, add_zero, hterm] at hd
  refine ⟨mul_left_cancel₀ hNpos.ne' ?_, hμ⟩
  rw [hd]; field_simp [hNpos.ne']

private lemma singleVar_of_user_const {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hm : 0 < singleTotalSamples m) {D₁ D₂ : GridDataset m U} {k : Fin L}
    (hk : GridUserDiffersAt D₁ D₂ k)
    (hD₂_k : ∀ j : Fin (m k), D₂.samples k j = otherMean D₁ k)
    (hD₂_u : 0 < m k → userMean D₂ k = otherMean D₁ k) :
    (singleTotalSamples m : ℝ) * singleVar D₂ =
      ∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), (D₁.samples ℓ j - otherMean D₁ k) ^ 2 := by
  have hother2 : otherMean D₂ k = otherMean D₁ k := (otherMean_eq_of_gridUserDiffersAt hk).symm
  have hSS_k : ∑ j : Fin (m k), (D₂.samples k j - userMean D₂ k) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [hD₂_k j, hD₂_u (lt_of_le_of_lt (Nat.zero_le _) j.2), sub_self, sq, mul_zero]
  have hcross : (m k : ℝ) * (otherTotalSamples m k : ℝ) / (singleTotalSamples m : ℝ) *
      (userMean D₂ k - otherMean D₂ k) ^ 2 = 0 := by
    by_cases hmk : m k = 0
    · simp [hmk]
    · rw [hD₂_u (Nat.pos_of_ne_zero hmk), hother2, sub_self, sq, mul_zero, mul_zero]
  have hd := singleVar_decomp_user' hm D₂ k
  rw [hSS_k, hcross, zero_add, add_zero, hother2] at hd; rw [hd]
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
    rw [(gridUserDiffersAt_iff _ _ k).mp hk ℓ (Finset.ne_of_mem_erase hℓ)]

private lemma exists_max_gridUserNeighbors_singleVar {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hm : 0 < singleTotalSamples m) :
    ∃ D₁ D₂ : GridDataset m U, GridUserNeighbors D₁ D₂ ∧ singleVar D₂ ≤ singleVar D₁ ∧
      singleVar D₁ - singleVar D₂ = gridScalarSensitivity (singleVar (m := m) (U := U)) := by
  have hL : 0 < L := pos_of_singleTotalSamples_pos hm
  let S : Set (GridDataset m U × GridDataset m U) := { p | GridUserNeighbors p.1 p.2 }
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋃ k : Fin L,
        { p : GridDataset m U × GridDataset m U | GridUserDiffersAt p.1 p.2 k } := by
      ext p; simp [S, gridUserNeighbors_iff]
    rw [hS_eq]; refine isClosed_iUnion_of_finite fun k ↦ ?_
    have hk_eq : { p : GridDataset m U × GridDataset m U | GridUserDiffersAt p.1 p.2 k } =
        ⋂ (ℓ : Fin L) (_ : ℓ ≠ k) (j : Fin (m ℓ)),
          { p : GridDataset m U × GridDataset m U | p.1.samples ℓ j = p.2.samples ℓ j } := by
      ext p; simp [gridUserDiffersAt_iff, funext_iff]
    rw [hk_eq]
    exact isClosed_iInter fun ℓ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
      isClosed_eq ((continuous_gridSample ℓ j).comp continuous_fst)
        ((continuous_gridSample ℓ j).comp continuous_snd)
  let D₀ := zeroGrid m hU
  have hD₀ : (D₀, D₀) ∈ S :=
    (gridUserNeighbors_iff D₀ D₀).mpr ⟨⟨0, hL⟩, (gridUserDiffersAt_iff _ _ _).mpr fun _ _ ↦ rfl⟩
  have hcont : Continuous (fun p : GridDataset m U × GridDataset m U ↦
      |singleVar p.1 - singleVar p.2|) :=
    (((continuous_singleVar m U).comp continuous_fst).sub
      ((continuous_singleVar m U).comp continuous_snd)).abs
  obtain ⟨⟨A, B⟩, hAB_mem, hAB_max⟩ :=
    hS_closed.isCompact.exists_isMaxOn ⟨(D₀, D₀), hD₀⟩ hcont.continuousOn
  have hsens_eq : |singleVar A - singleVar B| =
      gridScalarSensitivity (singleVar (m := m) (U := U)) := by
    refine le_antisymm (abs_sub_le_gridScalarSensitivity (continuous_singleVar m U) hAB_mem) ?_
    rw [gridScalarSensitivity_def]
    refine csSup_le ⟨|singleVar D₀ - singleVar D₀|, D₀, D₀, hD₀, rfl⟩ ?_
    rintro _ ⟨X, Y, hXY, rfl⟩; exact hAB_max (show (X, Y) ∈ S from hXY)
  rcases le_total (singleVar B) (singleVar A) with hle | hle
  · exact ⟨A, B, hAB_mem, hle, by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hsens_eq⟩
  · exact ⟨B, A, gridUserNeighbors_symm hAB_mem, hle,
      by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hsens_eq⟩

/-- **Lemma (`lem:app1`, `pseudo-user.tex:107-114`, `app-lem-app1.tex`)**: There exists a
maximizing neighbor pair `(D₁, D₂)` differing at user `k` such that every record of user `k` in
`D₂` equals `otherMean D₁ k`. -/
theorem lem_app1 {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hm : 0 < singleTotalSamples m) :
    ∃ (D₁ D₂ : GridDataset m U) (k : Fin L),
      GridUserDiffersAt D₁ D₂ k ∧ singleVar D₂ ≤ singleVar D₁ ∧
      singleVar D₁ - singleVar D₂ = gridScalarSensitivity (singleVar (m := m) (U := U)) ∧
      (∀ j : Fin (m k), D₂.samples k j = otherMean D₁ k) ∧
      (0 < m k → userMean D₂ k = otherMean D₁ k) := by
  obtain ⟨D₁, B, hN, hB_le, _⟩ := exists_max_gridUserNeighbors_singleVar hU hm
  rw [gridUserNeighbors_iff] at hN; rcases hN with ⟨k, hkB⟩
  have hc : otherMean D₁ k ∈ Set.Icc 0 U := otherMean_mem_Icc hU D₁ k
  let D₂ : GridDataset m U := replaceUserConstDataset D₁ k (otherMean D₁ k) hc
  have hk2 : GridUserDiffersAt D₁ D₂ k := (gridUserDiffersAt_iff _ _ k).mpr fun ℓ hne ↦
    (replaceUserConstDataset_samples_ne D₁ k (otherMean D₁ k) hc hne).symm
  have hvar2_le_B : singleVar D₂ ≤ singleVar B := by
    have h2 := singleVar_of_user_const hm hk2 (replaceUserConstDataset_samples_self D₁ k _ hc)
      (userMean_replaceUserConst D₁ k _ hc)
    have hB := singleVar_decomp_user' hm B k
    have hSS_eq :
        ∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), (D₁.samples ℓ j - otherMean D₁ k) ^ 2 =
        ∑ ℓ ∈ Finset.univ.erase k, ∑ j : Fin (m ℓ), (B.samples ℓ j - otherMean B k) ^ 2 := by
      rw [(otherMean_eq_of_gridUserDiffersAt hkB).symm]
      exact Finset.sum_congr rfl fun ℓ hℓ ↦ by
        rw [(gridUserDiffersAt_iff _ _ k).mp hkB ℓ (Finset.ne_of_mem_erase hℓ)]
    have h1 : 0 ≤ ∑ j : Fin (m k), (B.samples k j - userMean B k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ (m k : ℝ) * (otherTotalSamples m k : ℝ) / (singleTotalSamples m : ℝ) *
        (userMean B k - otherMean B k) ^ 2 := by positivity
    exact le_of_mul_le_mul_left (by linarith : (singleTotalSamples m : ℝ) * singleVar D₂ ≤
      (singleTotalSamples m : ℝ) * singleVar B) (Nat.cast_pos.mpr hm)
  have hvar2_le : singleVar D₂ ≤ singleVar D₁ := hvar2_le_B.trans hB_le
  have habs2 := abs_sub_le_gridScalarSensitivity (continuous_singleVar m U)
    ((gridUserNeighbors_iff _ _).mpr ⟨k, hk2⟩)
  have hgap2 : singleVar D₁ - singleVar D₂ =
      gridScalarSensitivity (singleVar (m := m) (U := U)) :=
    le_antisymm (by rwa [← abs_of_nonneg (sub_nonneg.mpr hvar2_le)]) (by linarith)
  exact ⟨D₁, D₂, k, hk2, hvar2_le, hgap2, replaceUserConstDataset_samples_self D₁ k _ hc,
    userMean_replaceUserConst D₁ k _ hc⟩

/-- **Lemma (`lem:app2`, `pseudo-user.tex:120-127`, `app-lem-app2.tex`)**: On a single grid with
`0 ≤ U` and `0 < singleTotalSamples m`, `gridScalarSensitivity singleVar` equals the supremum of
`singleVar D` over datasets `D` that are constant outside some user `k`. -/
theorem lem_app2 {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hm : 0 < singleTotalSamples m) :
    gridScalarSensitivity (singleVar (m := m) (U := U)) =
      sSup { r : ℝ | ∃ (k : Fin L) (D : GridDataset m U),
        (∀ ℓ ≠ k, ∀ j : Fin (m ℓ), D.samples ℓ j = otherMean D k) ∧ r = singleVar D } := by
  have hL : 0 < L := pos_of_singleTotalSamples_pos hm
  let T : Set ℝ := { r : ℝ | ∃ (k : Fin L) (D : GridDataset m U),
    (∀ ℓ ≠ k, ∀ j : Fin (m ℓ), D.samples ℓ j = otherMean D k) ∧ r = singleVar D }
  have hT_ne : T.Nonempty := ⟨singleVar (zeroGrid m hU), ⟨0, hL⟩, zeroGrid m hU,
    fun ℓ _ j ↦ by rw [zeroGrid_samples, otherMean_zeroGrid], rfl⟩
  have hT_bdd : BddAbove T := by
    obtain ⟨C, hC⟩ := (isCompact_univ.image (continuous_singleVar m U)).bddAbove
    exact ⟨C, by rintro _ ⟨_, D, _, rfl⟩; exact hC ⟨D, Set.mem_univ _, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨D₁, D₂, k, hk, _, hgap, hD₂_k, hD₂_u⟩ := lem_app1 hU hm
    let c : ℝ := otherMean D₁ k
    have hc : c ∈ Set.Icc 0 U := otherMean_mem_Icc hU D₁ k
    let D' : GridDataset m U := replaceOtherConstDataset D₁ k c hc
    have hD'_ot : ∀ ℓ ≠ k, ∀ j : Fin (m ℓ), D'.samples ℓ j = c :=
      fun ℓ hne j ↦ replaceOtherConstDataset_samples_ne D₁ k c hc hne j
    have hother'_eq : ∀ ℓ ≠ k, ∀ j : Fin (m ℓ), D'.samples ℓ j = otherMean D' k := by
      intro ℓ hne j
      have hot_pos : 0 < otherTotalSamples m k := by
        rw [otherTotalSamples_def]
        exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨ℓ, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ ℓ⟩, lt_of_le_of_lt (Nat.zero_le _) j.2⟩
      rw [otherMean_eq_of_other_const D' k c hD'_ot hot_pos, hD'_ot ℓ hne j]
    have hNpos : (0 : ℝ) < (singleTotalSamples m : ℝ) := Nat.cast_pos.mpr hm
    have hd2 := singleVar_of_user_const hm hk hD₂_k hD₂_u
    have hu' : userMean D' k = userMean D₁ k := userMean_replaceOtherConst D₁ k c hc
    have hSS'_k : ∑ j : Fin (m k), (D'.samples k j - userMean D' k) ^ 2 =
        ∑ j : Fin (m k), (D₁.samples k j - userMean D₁ k) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
      rw [hu', replaceOtherConstDataset_samples_self D₁ k c hc j]
    have hvar_eq : singleVar D' = singleVar D₁ - singleVar D₂ := by
      have hsub : (singleTotalSamples m : ℝ) * (singleVar D₁ - singleVar D₂) =
          (singleTotalSamples m : ℝ) * singleVar D' := by
        rw [mul_sub, singleVar_decomp_user' hm D₁ k, hd2,
          (singleVar_eq_of_other_const hm D' k c hD'_ot).1, hSS'_k, hu']
        field_simp [hNpos.ne']; ring
      exact (mul_left_cancel₀ hNpos.ne' hsub).symm
    rw [← hgap, ← hvar_eq]; exact le_csSup hT_bdd ⟨k, D', hother'_eq, rfl⟩
  · refine csSup_le hT_ne ?_; rintro _ ⟨k, D, hother, rfl⟩
    let c : ℝ := otherMean D k
    let D' : GridDataset m U := replaceUserConstDataset D k c (otherMean_mem_Icc hU D k)
    have hN : GridUserNeighbors D D' := (gridUserNeighbors_iff _ _).mpr
      ⟨k, (gridUserDiffersAt_iff _ _ k).mpr fun ℓ hne ↦
        (replaceUserConstDataset_samples_ne D k c _ hne).symm⟩
    have hall_c : ∀ ℓ : Fin L, ∀ j : Fin (m ℓ), D'.samples ℓ j = c := fun ℓ j ↦ by
      by_cases hℓ : ℓ = k
      · subst hℓ; exact replaceUserConstDataset_samples_self D ℓ c _ j
      · rw [replaceUserConstDataset_samples_ne D k c _ hℓ]; exact hother ℓ hℓ j
    have hle := abs_sub_le_gridScalarSensitivity (continuous_singleVar m U) hN
    rwa [singleVar_eq_zero_of_all_eq c hall_c, sub_zero,
      abs_of_nonneg (singleVar_nonneg D)] at hle

/-! ## Finite-sample Popoviciu / Bhatia–Davis bounds and `prop:varsens` -/

private lemma singleMean_eq_finset_sum {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) :
    singleMean D = ∑ q ∈ (Finset.univ : Finset ((ℓ : Fin L) × Fin (m ℓ))),
        ((1 : ℝ) / (singleTotalSamples m : ℝ)) * D.samples q.1 q.2 := by
  rw [singleMean_def, ← Finset.mul_sum, ← Fintype.sum_sigma', div_eq_mul_inv, one_div]
  exact mul_comm _ _

private lemma singleVar_eq_finset_sum {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) :
    singleVar D = ∑ q ∈ (Finset.univ : Finset ((ℓ : Fin L) × Fin (m ℓ))),
      ((1 : ℝ) / (singleTotalSamples m : ℝ)) * (D.samples q.1 q.2 -
        ∑ r ∈ (Finset.univ : Finset ((ℓ : Fin L) × Fin (m ℓ))),
          ((1 : ℝ) / (singleTotalSamples m : ℝ)) * D.samples r.1 r.2) ^ 2 := by
  rw [← singleMean_eq_finset_sum D, singleVar_def, ← Finset.mul_sum, ← Fintype.sum_sigma',
    div_eq_mul_inv, one_div]; exact mul_comm _ _

private lemma sum_sigma_weights_eq_one {L : ℕ} {m : Fin L → ℕ} (hm : 0 < singleTotalSamples m) :
    ∑ _q ∈ (Finset.univ : Finset ((ℓ : Fin L) × Fin (m ℓ))),
      ((1 : ℝ) / (singleTotalSamples m : ℝ)) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [← singleTotalSamples_def, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hm.ne')]

/-- Finite-sample Bhatia–Davis inequality for `singleVar` via
`ProbabilityTheory.finset_variance_le_sub_mul_sub`. -/
theorem singleVar_le_sub_mul_sub {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hm : 0 < singleTotalSamples m) (D : GridDataset m U) :
    singleVar D ≤ (U - singleMean D) * singleMean D := by
  have hbd := ProbabilityTheory.finset_variance_le_sub_mul_sub
    (s := (Finset.univ : Finset ((ℓ : Fin L) × Fin (m ℓ))))
    (p := fun _ ↦ (1 : ℝ) / (singleTotalSamples m : ℝ))
    (X := fun q ↦ D.samples q.1 q.2) (a := 0) (b := U)
    (fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
    (sum_sigma_weights_eq_one hm) (fun q _ ↦ D.mem_Icc q.1 q.2)
  rwa [← singleVar_eq_finset_sum D, ← singleMean_eq_finset_sum D, sub_zero] at hbd

/-- General Popoviciu upper bound `singleVar D ≤ U ^ 2 / 4` via
`ProbabilityTheory.finset_variance_le_sq_of_bounded`. -/
theorem singleVar_le_sq_div_four {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (D : GridDataset m U) : singleVar D ≤ U ^ 2 / 4 := by
  by_cases hm : singleTotalSamples m = 0
  · rw [singleVar_def, hm, Nat.cast_zero, div_zero]; exact div_nonneg (sq_nonneg U) (by norm_num)
  · have hpop := ProbabilityTheory.finset_variance_le_sq_of_bounded
      (s := (Finset.univ : Finset ((ℓ : Fin L) × Fin (m ℓ))))
      (p := fun _ ↦ (1 : ℝ) / (singleTotalSamples m : ℝ))
      (X := fun q ↦ D.samples q.1 q.2) (a := 0) (b := U)
      (fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _))
      (sum_sigma_weights_eq_one (Nat.pos_of_ne_zero hm)) (fun q _ ↦ D.mem_Icc q.1 q.2)
    rw [← singleVar_eq_finset_sum D, sub_zero] at hpop; linarith

private noncomputable def finVar (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) ^ 2) / (n : ℝ)

private lemma finVar_update_sub (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (i₀ : Fin n) (v : ℝ) :
    let μ₀ : ℝ := (∑ i ∈ Finset.univ.erase i₀, x i) / ((n - 1 : ℕ) : ℝ)
    finVar n (Function.update x i₀ v) - finVar n x =
      ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 * ((v - μ₀) ^ 2 - (x i₀ - μ₀) ^ 2) := by
  intro μ₀; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let s₀ := Finset.univ.erase i₀
  have hcard : s₀.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  have hdecomp : ∀ y : ℝ, let xy := Function.update x i₀ y
      ∑ i : Fin n, (xy i - (∑ j : Fin n, xy j) / (n : ℝ)) ^ 2 =
        (∑ i ∈ s₀, (x i - μ₀) ^ 2) + ((n - 1 : ℕ) : ℝ) / (n : ℝ) * (y - μ₀) ^ 2 := by
    intro y xy; set μ := (∑ j : Fin n, xy j) / (n : ℝ)
    have hcongr : ∀ φ : ℝ → ℝ, ∑ i ∈ s₀, φ (xy i) = ∑ i ∈ s₀, φ (x i) := fun φ ↦
      Finset.sum_congr rfl fun i hi ↦ congrArg φ (Function.update_of_ne
        (Finset.ne_of_mem_erase (show i ∈ Finset.univ.erase i₀ from hi)) y x)
    have hsum_erase : ∑ i ∈ s₀, (xy i - μ) ^ 2 =
        ∑ i ∈ s₀, (x i - μ₀) ^ 2 + ((n - 1 : ℕ) : ℝ) * (μ₀ - μ) ^ 2 := by
      have hid := sum_sq_sub_eq_mean s₀ x μ; dsimp only at hid
      rw [hcard, show (∑ i ∈ s₀, x i) / ((n - 1 : ℕ) : ℝ) = μ₀ from rfl] at hid
      rw [hcongr (fun t ↦ (t - μ) ^ 2), hid]
    have hμ : μ = (((n - 1 : ℕ) : ℝ) * μ₀ + y) / (n : ℝ) := by
      have hsx : ∑ j ∈ s₀, x j = ((n - 1 : ℕ) : ℝ) * μ₀ := by
        dsimp only [μ₀, s₀]; rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : n - 1 ≠ 0))]
      change (∑ j : Fin n, xy j) / (n : ℝ) = _
      rw [← Finset.add_sum_erase Finset.univ xy (Finset.mem_univ i₀),
        show Finset.univ.erase i₀ = s₀ from rfl, hcongr (fun t ↦ t), hsx,
        show xy i₀ = y from Function.update_self i₀ y x, add_comm]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (xy i - μ) ^ 2) (Finset.mem_univ i₀),
      show Finset.univ.erase i₀ = s₀ from rfl, hsum_erase,
      show xy i₀ = y from Function.update_self i₀ y x, hμ, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
    field_simp [hn0]; ring
  have h1 := hdecomp v; have h2 := hdecomp (x i₀); rw [Function.update_eq_self i₀ x] at h2
  rw [finVar, finVar, ← sub_div, h1, h2]; field_simp [hn0]; ring

private lemma sq_sub_le_max_endpoints {x U : ℝ} (hx0 : 0 ≤ x) (hxU : x ≤ U) (c : ℝ) :
    (x - c) ^ 2 ≤ max ((0 - c) ^ 2) ((U - c) ^ 2) := by
  rcases le_total x c with hxc | hcx
  · exact le_max_of_le_left (by nlinarith)
  · exact le_max_of_le_right (by nlinarith)

private lemma exists_binary_finVar_ge (n : ℕ) (U : ℝ) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc 0 U) :
    ∃ g : Fin n → ℝ, (∀ i, g i = 0 ∨ g i = U) ∧ finVar n x ≤ finVar n g := by
  by_cases hn2 : n ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn2 with rfl | rfl <;>
      exact ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, by simp [finVar]⟩
  · have hn : 2 ≤ n := by omega
    have hind : ∀ k : ℕ, k ≤ n → ∃ g : Fin n → ℝ, (∀ i, g i ∈ Set.Icc 0 U) ∧
        (∀ i : Fin n, (i : ℕ) < k → g i = 0 ∨ g i = U) ∧ finVar n x ≤ finVar n g := by
      intro k hk; induction k with
      | zero => exact ⟨x, hx, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), le_rfl⟩
      | succ k ih =>
        obtain ⟨g, hg_mem, hg_bin, hg_var⟩ := ih (Nat.le_of_succ_le hk)
        let i₀ : Fin n := ⟨k, hk⟩
        let μ₀ : ℝ := (∑ i ∈ Finset.univ.erase i₀, g i) / ((n - 1 : ℕ) : ℝ)
        have hU0 : 0 ≤ U := (hg_mem i₀).1.trans (hg_mem i₀).2
        have hmax := sq_sub_le_max_endpoints (hg_mem i₀).1 (hg_mem i₀).2 μ₀
        obtain ⟨v, hv_bin, hv_sq⟩ :
            ∃ v : ℝ, (v = 0 ∨ v = U) ∧ (g i₀ - μ₀) ^ 2 ≤ (v - μ₀) ^ 2 := by
          rcases le_total ((0 - μ₀) ^ 2) ((U - μ₀) ^ 2) with hle | hle
          · exact ⟨U, Or.inr rfl, hmax.trans (max_eq_right hle).le⟩
          · exact ⟨0, Or.inl rfl, hmax.trans (max_eq_left hle).le⟩
        have hvar_le : finVar n g ≤ finVar n (Function.update g i₀ v) := by
          have h0 : 0 ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 * ((v - μ₀) ^ 2 - (g i₀ - μ₀) ^ 2) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hv_sq)
          linarith [finVar_update_sub n hn g i₀ v]
        refine ⟨Function.update g i₀ v, fun i ↦ ?_, fun i hi ↦ ?_, hg_var.trans hvar_le⟩
        · rcases eq_or_ne i i₀ with rfl | hik
          · simp only [Function.update_self]
            rcases hv_bin with rfl | rfl <;> [exact ⟨le_rfl, hU0⟩; exact ⟨hU0, le_rfl⟩]
          · simpa [Function.update_of_ne hik] using hg_mem i
        · rcases eq_or_ne i i₀ with rfl | hik
          · simpa [Function.update_self] using hv_bin
          · have : (i : ℕ) ≠ k := fun heq ↦ hik (Fin.ext heq)
            simpa [Function.update_of_ne hik] using hg_bin i (by omega)
    obtain ⟨g, _, hg_bin, hg_var⟩ := hind n le_rfl
    exact ⟨g, fun i ↦ hg_bin i i.2, hg_var⟩

private lemma finVar_binary_eq {n : ℕ} (hn : 0 < n) {U : ℝ} (g : Fin n → ℝ)
    (hg : ∀ i, g i = 0 ∨ g i = U) :
    let k : ℕ := (Finset.univ.filter (fun i : Fin n ↦ g i = 0)).card
    finVar n g = (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ) ^ 2 * U ^ 2 := by
  intro k; let S₀ : Finset (Fin n) := Finset.univ.filter (fun i ↦ g i = 0)
  have hk_le : k ≤ n := (Finset.card_le_univ S₀).trans_eq (Finset.card_fin n)
  have hcomp_card : (Finset.univ \ S₀).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_fin]
  have hmem_sdiff : ∀ i ∈ Finset.univ \ S₀, g i = U := fun i hi ↦ (hg i).resolve_left fun h0 ↦
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
  have hsum : ∑ i : Fin n, g i = ((n - k : ℕ) : ℝ) * U := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S₀),
      Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2,
      Finset.sum_congr rfl fun i hi ↦ hmem_sdiff i hi,
      Finset.sum_const, hcomp_card, nsmul_eq_mul, add_zero]
  set μ : ℝ := (∑ j : Fin n, g j) / (n : ℝ)
  have hsum_sq : ∑ i : Fin n, (g i - μ) ^ 2 =
      (k : ℝ) * (0 - μ) ^ 2 + ((n - k : ℕ) : ℝ) * (U - μ) ^ 2 := by
    have h0 : ∑ i ∈ S₀, (g i - μ) ^ 2 = ∑ _i ∈ S₀, (0 - μ) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    have hU : ∑ i ∈ Finset.univ \ S₀, (g i - μ) ^ 2 = ∑ _i ∈ Finset.univ \ S₀, (U - μ) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hmem_sdiff i hi]
    rw [← Finset.sum_sdiff (Finset.subset_univ S₀), h0, hU, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hcomp_card, show S₀.card = k from rfl]; ring
  rw [finVar]; change (∑ i : Fin n, (g i - μ) ^ 2) / (n : ℝ) = _
  rw [hsum_sq, show μ = ((n - k : ℕ) : ℝ) * U / (n : ℝ) by rw [← hsum], Nat.cast_sub hk_le]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring

/-- Upper bound for `singleVar` on odd total sample counts `N` (`app-varsens.tex:27-51`):
`singleVar D ≤ U ^ 2 / 4 * (1 - 1 / N ^ 2)`. -/
theorem singleVar_le_of_odd {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hodd : Odd (singleTotalSamples m)) (D : GridDataset m U) :
    singleVar D ≤ U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) := by
  have hm : 0 < singleTotalSamples m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hodd; exact absurd hodd (by decide)
  let e : (ℓ : Fin L) × Fin (m ℓ) ≃ Fin (singleTotalSamples m) :=
    finSigmaFinEquiv.trans (Fin.castOrderIso (singleTotalSamples_def m).symm).toEquiv
  let x : Fin (singleTotalSamples m) → ℝ := fun q ↦ D.samples (e.symm q).1 (e.symm q).2
  have hvar_eq : singleVar D = finVar (singleTotalSamples m) x := by
    have hsx : ∑ q : Fin (singleTotalSamples m), x q =
        ∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D.samples ℓ j := by
      rw [← Fintype.sum_sigma']
      exact Equiv.sum_comp e.symm (fun p : (ℓ : Fin L) × Fin (m ℓ) ↦ D.samples p.1 p.2)
    rw [singleVar_def, finVar]; congr 1; rw [hsx, ← singleMean_def, ← Fintype.sum_sigma']
    exact (Equiv.sum_comp e.symm
      (fun p : (ℓ : Fin L) × Fin (m ℓ) ↦ (D.samples p.1 p.2 - singleMean D) ^ 2)).symm
  obtain ⟨g, hg_bin, hg_var⟩ :=
    exists_binary_finVar_ge (singleTotalSamples m) U x fun q ↦ D.mem_Icc _ _
  have hbin_eq := finVar_binary_eq hm g hg_bin
  set k : ℕ := (Finset.univ.filter (fun i : Fin (singleTotalSamples m) ↦ g i = 0)).card
  have hk_le : k ≤ singleTotalSamples m := (Finset.card_le_univ _).trans_eq (Finset.card_fin _)
  have hodd_int : (1 : ℤ) ≤ (2 * (k : ℤ) - (singleTotalSamples m : ℤ)) ^ 2 := by
    rcases hodd with ⟨t, ht⟩
    simpa using Int.add_one_le_of_lt (sq_pos_iff.mpr (by omega : 2 * (k : ℤ) - _ ≠ 0))
  have hk_bound : 4 * (k : ℝ) * ((singleTotalSamples m - k : ℕ) : ℝ) ≤
      (singleTotalSamples m : ℝ) ^ 2 - 1 := by
    have hz : 4 * (k : ℤ) * ((singleTotalSamples m : ℤ) - (k : ℤ)) ≤
        (singleTotalSamples m : ℤ) ^ 2 - 1 := by nlinarith [hodd_int]
    rw [Nat.cast_sub hk_le]; exact_mod_cast hz
  have hNpos : (0 : ℝ) < (singleTotalSamples m : ℝ) := Nat.cast_pos.mpr hm
  have hcoeff : (k : ℝ) * ((singleTotalSamples m - k : ℕ) : ℝ) /
      (singleTotalSamples m : ℝ) ^ 2 ≤ 1 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) := by
    rw [show 1 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) =
      (((singleTotalSamples m : ℝ) ^ 2 - 1) / 4) / (singleTotalSamples m : ℝ) ^ 2 by
        field_simp [hNpos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [hvar_eq]
  calc finVar (singleTotalSamples m) x ≤ finVar (singleTotalSamples m) g := hg_var
    _ = (k : ℝ) * ((singleTotalSamples m - k : ℕ) : ℝ) /
          (singleTotalSamples m : ℝ) ^ 2 * U ^ 2 := hbin_eq
    _ ≤ 1 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) * U ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg U)
    _ = U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) := by ring

/-- Parity-aware Popoviciu upper bound on `singleVar`: at most `U ^ 2 / 4` when
`singleTotalSamples m` is even, and `U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m) ^ 2)` when
odd. -/
theorem prop_varsens_upper {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (D : GridDataset m U) :
    singleVar D ≤ if Even (singleTotalSamples m) then U ^ 2 / 4
      else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) := by
  by_cases hev : Even (singleTotalSamples m)
  · rw [ite_eq_left hev]; exact singleVar_le_sq_div_four D
  · rw [ite_eq_right hev]; exact singleVar_le_of_odd (Nat.not_even_iff_odd.mp hev) D

/-- **Proposition (`prop:varsens`, `pseudo-user.tex:56-63`, `app-varsens.tex`)**: Exact
user-level sensitivity of the sample variance `singleVar` on a single grid. -/
theorem prop_varsens {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hm : 0 < singleTotalSamples m) :
    gridScalarSensitivity (singleVar (m := m) (U := U)) =
      if 2 * singleMaxContrib m < singleTotalSamples m then
        U ^ 2 * (singleMaxContrib m : ℝ) *
          ((singleTotalSamples m : ℝ) - (singleMaxContrib m : ℝ)) /
          (singleTotalSamples m : ℝ) ^ 2
      else if Even (singleTotalSamples m) then U ^ 2 / 4
      else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) := by
  have hL : 0 < L := pos_of_singleTotalSamples_pos hm
  obtain ⟨kStar, hkStar⟩ := exists_eq_singleMaxContrib hL m
  have hNpos : (0 : ℝ) < (singleTotalSamples m : ℝ) := Nat.cast_pos.mpr hm
  let D₀ := zeroGrid m hU
  have hne_sens : ({ r : ℝ | ∃ D₁ D₂ : GridDataset m U,
      GridUserNeighbors D₁ D₂ ∧ r = |singleVar D₁ - singleVar D₂| }).Nonempty :=
    ⟨0, D₀, D₀, (gridUserNeighbors_iff _ _).mpr
      ⟨⟨0, hL⟩, (gridUserDiffersAt_iff _ _ _).mpr fun _ _ ↦ rfl⟩, by simp⟩
  by_cases hregime : 2 * singleMaxContrib m < singleTotalSamples m
  · rw [ite_eq_left hregime]; refine le_antisymm ?_ ?_
    · rw [lem_app2 hU hm]
      have hne_T : ({ r : ℝ | ∃ (k : Fin L) (D : GridDataset m U),
          (∀ ℓ ≠ k, ∀ j : Fin (m ℓ), D.samples ℓ j = otherMean D k) ∧
          r = singleVar D }).Nonempty := ⟨singleVar D₀, ⟨0, hL⟩, D₀,
        fun _ _ _ ↦ by rw [zeroGrid_samples, otherMean_zeroGrid], rfl⟩
      refine csSup_le hne_T ?_; rintro _ ⟨k, D, hother, rfl⟩
      set ν₁ : ℝ := userMean D k; set c : ℝ := otherMean D k
      have hν₁_mem := userMean_mem_Icc hU D k; have hc_mem := otherMean_mem_Icc hU D k
      have hD_form := singleVar_eq_of_other_const hm D k c hother
      have hbd_end : ∀ b : ℝ, (b = 0 ∨ b = U) → (hb_mem : b ∈ Set.Icc 0 U) →
          (ν₁ - c) ^ 2 ≤ (ν₁ - b) ^ 2 →
          singleVar D ≤ U ^ 2 * (singleMaxContrib m : ℝ) *
            ((singleTotalSamples m : ℝ) - (singleMaxContrib m : ℝ)) /
            (singleTotalSamples m : ℝ) ^ 2 := by
        intro b hb_or hb_mem hsq_le; let D' := replaceOtherConstDataset D k b hb_mem
        have hother' : ∀ ℓ ≠ k, ∀ j : Fin (m ℓ), D'.samples ℓ j = b :=
          fun ℓ hne j ↦ replaceOtherConstDataset_samples_ne D k b hb_mem hne j
        have hu' : userMean D' k = ν₁ := userMean_replaceOtherConst D k b hb_mem
        have hSS_k : ∑ j : Fin (m k), (D'.samples k j - userMean D' k) ^ 2 =
            ∑ j : Fin (m k), (D.samples k j - ν₁) ^ 2 := Finset.sum_congr rfl fun j _ ↦ by
          rw [hu', replaceOtherConstDataset_samples_self D k b hb_mem j]
        have hD'_form := singleVar_eq_of_other_const hm D' k b hother'
        have hD_le_D' : singleVar D ≤ singleVar D' := by
          rw [hD_form.1, hD'_form.1, hSS_k, hu']
          have hc0 : 0 ≤ (m k : ℝ) * (otherTotalSamples m k : ℝ) /
              (singleTotalSamples m : ℝ) ^ 2 := by positivity
          linarith [mul_le_mul_of_nonneg_left hsq_le hc0]
        set a : ℝ := (singleMaxContrib m : ℝ) * U / (singleTotalSamples m : ℝ)
        have ha_le : a ≤ U / 2 := by
          have h2m : (2 : ℝ) * (singleMaxContrib m : ℝ) ≤ (singleTotalSamples m : ℝ) := by
            exact_mod_cast hregime.le
          rw [div_le_div_iff₀ hNpos zero_lt_two]; nlinarith
        have htarget : U ^ 2 * (singleMaxContrib m : ℝ) *
            ((singleTotalSamples m : ℝ) - (singleMaxContrib m : ℝ)) /
            (singleTotalSamples m : ℝ) ^ 2 = (U - a) * a := by
          simp only [a]; field_simp [hNpos.ne']
        have htot : (m k : ℝ) + (otherTotalSamples m k : ℝ) = (singleTotalSamples m : ℝ) := by
          exact_mod_cast (singleTotalSamples_eq_add_otherTotalSamples m k).symm
        have hμ' : singleMean D' = ((m k : ℝ) * ν₁ + (otherTotalSamples m k : ℝ) * b) /
            (singleTotalSamples m : ℝ) := by rw [hD'_form.2, hu']
        have hmk_cast : (m k : ℝ) ≤ (singleMaxContrib m : ℝ) :=
          Nat.cast_le.mpr (le_singleMaxContrib m k)
        have hquad : ∀ t : ℝ, 0 ≤ t → t ≤ a → (U - t) * t ≤ (U - a) * a := fun t _ hta ↦ by
          have hdiff : (U - a) * a - (U - t) * t = (a - t) * (U - a - t) := by ring
          nlinarith [mul_nonneg (sub_nonneg.mpr hta) (by linarith : 0 ≤ U - a - t)]
        have hprod : (U - singleMean D') * singleMean D' ≤ (U - a) * a := by
          rcases hb_or with hb0 | hbU
          · refine hquad (singleMean D') (singleMean_mem_Icc hm D').1 ?_
            rw [hμ', hb0, mul_zero, add_zero]
            exact div_le_div_of_nonneg_right
              (mul_le_mul hmk_cast hν₁_mem.2 hν₁_mem.1 (Nat.cast_nonneg _)) hNpos.le
          · set s : ℝ := U - singleMean D'
            have hsa : s ≤ a := by
              rw [show s = (m k : ℝ) * (U - ν₁) / (singleTotalSamples m : ℝ) by
                simp only [s, hμ', hbU]; field_simp [hNpos.ne']; rw [← htot]; ring]
              exact div_le_div_of_nonneg_right (mul_le_mul hmk_cast (sub_le_self U hν₁_mem.1)
                (sub_nonneg.mpr hν₁_mem.2) (Nat.cast_nonneg _)) hNpos.le
            rw [show (U - singleMean D') * singleMean D' = (U - s) * s by simp only [s]; ring]
            exact hquad s (sub_nonneg.mpr (singleMean_mem_Icc hm D').2) hsa
        rw [htarget]; exact (hD_le_D'.trans (singleVar_le_sub_mul_sub hm D')).trans hprod
      have hmax_c : (ν₁ - c) ^ 2 ≤ max ((ν₁ - 0) ^ 2) ((ν₁ - U) ^ 2) := by
        simpa [sub_sq_comm] using sq_sub_le_max_endpoints hc_mem.1 hc_mem.2 ν₁
      rcases le_total ((ν₁ - 0) ^ 2) ((ν₁ - U) ^ 2) with h0U | h0U
      · exact hbd_end U (Or.inr rfl) ⟨hU, le_rfl⟩ (hmax_c.trans (max_eq_right h0U).le)
      · exact hbd_end 0 (Or.inl rfl) ⟨le_rfl, hU⟩ (hmax_c.trans (max_eq_left h0U).le)
    · have hle := abs_sub_le_gridScalarSensitivity (continuous_singleVar m U)
        (gridUserNeighbors_spike_zeroGrid m hU kStar (m kStar))
      have hle_N : (singleMaxContrib m : ℝ) ≤ (singleTotalSamples m : ℝ) := by
        exact_mod_cast (show singleMaxContrib m ≤ singleTotalSamples m by omega)
      rwa [singleVar_spikeGridDataset hU hm kStar le_rfl, singleVar_zeroGrid m hU, sub_zero,
        hkStar, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg U)
          (Nat.cast_nonneg _)) (sub_nonneg.mpr hle_N)) (sq_nonneg _))] at hle
  · rw [ite_eq_right hregime]
    have hle_sup : gridScalarSensitivity (singleVar (m := m) (U := U)) ≤
        if Even (singleTotalSamples m) then U ^ 2 / 4
        else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) := by
      rw [gridScalarSensitivity_def]; refine csSup_le hne_sens ?_; rintro _ ⟨D₁, D₂, _, rfl⟩
      exact abs_sub_le_of_nonneg_of_le (singleVar_nonneg D₁) (prop_varsens_upper D₁)
        (singleVar_nonneg D₂) (prop_varsens_upper D₂)
    refine le_antisymm hle_sup ?_
    have hhalf_le : singleTotalSamples m / 2 ≤ m kStar := by rw [hkStar]; omega
    let h := singleTotalSamples m / 2
    have hsens_ge := abs_sub_le_gridScalarSensitivity (continuous_singleVar m U)
      (gridUserNeighbors_spike_zeroGrid m hU kStar h)
    rw [singleVar_zeroGrid m hU, sub_zero,
      abs_of_nonneg (singleVar_nonneg (spikeGridDataset m hU kStar h)),
      singleVar_spikeGridDataset hU hm kStar hhalf_le] at hsens_ge
    by_cases hev : Even (singleTotalSamples m)
    · rw [ite_eq_left hev]; obtain ⟨t, ht⟩ := hev
      have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
      rwa [show U ^ 2 * (h : ℝ) * ((singleTotalSamples m : ℝ) - (h : ℝ)) /
          (singleTotalSamples m : ℝ) ^ 2 = U ^ 2 / 4 by
        rw [show h = t by simp only [h]; omega,
          show (singleTotalSamples m : ℝ) = 2 * (t : ℝ) by exact_mod_cast (by omega : _ = 2 * t)]
        field_simp [ht0]; ring] at hsens_ge
    · rw [ite_eq_right hev]; obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev
      rwa [show U ^ 2 * (h : ℝ) * ((singleTotalSamples m : ℝ) - (h : ℝ)) /
          (singleTotalSamples m : ℝ) ^ 2 =
          U ^ 2 / 4 * (1 - 1 / (singleTotalSamples m : ℝ) ^ 2) by
        rw [show h = t by simp only [h]; omega,
          show (singleTotalSamples m : ℝ) = 2 * (t : ℝ) + 1 by exact_mod_cast ht]
        field_simp [hNpos.ne']; ring] at hsens_ge

/-- **Corollary (`cor:sensvaritem`, `pseudo-user.tex:65-70`)**: In the item-level DP setting
(`m ℓ = 1` for all `ℓ : Fin L`) with `L ≥ 1` and `U ≥ 0`,
`gridScalarSensitivity singleVar = U ^ 2 * (L - 1) / L ^ 2`. -/
theorem cor_sensvaritem {L : ℕ} (hL : 0 < L) {U : ℝ} (hU : 0 ≤ U) :
    gridScalarSensitivity (singleVar (m := fun _ : Fin L ↦ 1) (U := U)) =
      U ^ 2 * ((L : ℝ) - 1) / (L : ℝ) ^ 2 := by
  let m : Fin L → ℕ := fun _ ↦ 1
  have htot : singleTotalSamples m = L := by simp [m, singleTotalSamples_def]
  have hmax : singleMaxContrib m = 1 := by
    obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_singleMaxContrib hL m; simpa [m] using hℓ₀.symm
  rw [prop_varsens hU (by rwa [htot]), htot, hmax]
  by_cases hgt : 2 * 1 < L
  · rw [ite_eq_left hgt]; simp
  · rw [ite_eq_right hgt]; rcases (by omega : L = 1 ∨ L = 2) with rfl | rfl
    · rw [ite_eq_right (by decide : ¬ Even (1 : ℕ))]; norm_num
    · rw [ite_eq_left (by decide : Even (2 : ℕ))]; norm_num

/-! ## Clipped estimators (`eq:muarrsens`, `lem:vararrsens`, `pseudo-user.tex:135-213`) -/

/-- Effective retained sample count `min (Γ ℓ) (m ℓ)` for user `ℓ`. -/
def clipCount {L : ℕ} (m Γ : Fin L → ℕ) (ℓ : Fin L) : ℕ := min (Γ ℓ) (m ℓ)

lemma clipCount_def {L : ℕ} (m Γ : Fin L → ℕ) (ℓ : Fin L) :
    clipCount m Γ ℓ = min (Γ ℓ) (m ℓ) := by unfold clipCount; rfl

lemma clipCount_eq_self {L : ℕ} {m Γ : Fin L → ℕ} (hΓ : ∀ ℓ, Γ ℓ ≤ m ℓ) : clipCount m Γ = Γ :=
  funext fun ℓ ↦ by rw [clipCount_def, min_eq_left (hΓ ℓ)]

lemma clipCount_le_left {L : ℕ} (m Γ : Fin L → ℕ) (ℓ : Fin L) : clipCount m Γ ℓ ≤ Γ ℓ :=
  clipCount_def m Γ ℓ ▸ min_le_left _ _

lemma clipCount_le_right {L : ℕ} (m Γ : Fin L → ℕ) (ℓ : Fin L) : clipCount m Γ ℓ ≤ m ℓ :=
  clipCount_def m Γ ℓ ▸ min_le_right _ _

lemma singleTotalSamples_clipCount_le {L : ℕ} (m Γ : Fin L → ℕ) :
    singleTotalSamples (clipCount m Γ) ≤ singleTotalSamples m := by
  rw [singleTotalSamples_def, singleTotalSamples_def]
  exact Finset.sum_le_sum fun ℓ _ ↦ clipCount_le_right m Γ ℓ

/-- Restrict a single-grid dataset `D : GridDataset m U` to its clipped prefix
`GridDataset (clipCount m Γ) U`. -/
def clipGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : GridDataset (clipCount m Γ) U where
  samples ℓ j := D.samples ℓ ⟨j.1, lt_of_lt_of_le j.2 (clipCount_le_right m Γ ℓ)⟩
  mem_Icc ℓ j := D.mem_Icc ℓ ⟨j.1, lt_of_lt_of_le j.2 (clipCount_le_right m Γ ℓ)⟩

lemma clipGridDataset_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) : clipGridDataset Γ D =
      { samples := fun ℓ j ↦ D.samples ℓ ⟨j.1, lt_of_lt_of_le j.2 (clipCount_le_right m Γ ℓ)⟩
        mem_Icc := fun ℓ j ↦ D.mem_Icc ℓ
          ⟨j.1, lt_of_lt_of_le j.2 (clipCount_le_right m Γ ℓ)⟩ } := by unfold clipGridDataset; rfl

@[simp]
lemma clipGridDataset_samples {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) (ℓ : Fin L) (j : Fin (clipCount m Γ ℓ)) :
    (clipGridDataset Γ D).samples ℓ j =
      D.samples ℓ ⟨j.1, lt_of_lt_of_le j.2 (clipCount_le_right m Γ ℓ)⟩ := by
  unfold clipGridDataset; rfl

/-- Extend a clipped dataset `A : GridDataset (clipCount m Γ) U` back to `GridDataset m U` by
zero-padding discarded slots (`0 ≤ U`). -/
def extendClipGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) (A : GridDataset (clipCount m Γ) U) : GridDataset m U where
  samples ℓ j := if h : (j : ℕ) < clipCount m Γ ℓ then A.samples ℓ ⟨j.1, h⟩ else 0
  mem_Icc ℓ j := by split_ifs <;> [exact A.mem_Icc ℓ _; exact ⟨le_rfl, hU⟩]

lemma extendClipGridDataset_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) (A : GridDataset (clipCount m Γ) U) : extendClipGridDataset hU Γ A =
      { samples := fun ℓ j ↦ if h : (j : ℕ) < clipCount m Γ ℓ then A.samples ℓ ⟨j.1, h⟩ else 0
        mem_Icc := fun ℓ j ↦ by split_ifs <;> [exact A.mem_Icc ℓ _; exact ⟨le_rfl, hU⟩] } := by
  unfold extendClipGridDataset; rfl

@[simp]
lemma extendClipGridDataset_samples {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) (A : GridDataset (clipCount m Γ) U) (ℓ : Fin L) (j : Fin (m ℓ)) :
    (extendClipGridDataset hU Γ A).samples ℓ j =
      if h : (j : ℕ) < clipCount m Γ ℓ then A.samples ℓ ⟨j.1, h⟩ else 0 := by
  unfold extendClipGridDataset; rfl

@[simp]
lemma clipGridDataset_extendClipGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) (A : GridDataset (clipCount m Γ) U) :
    clipGridDataset Γ (extendClipGridDataset hU Γ A) = A := by
  ext ℓ j; rw [clipGridDataset_samples, extendClipGridDataset_samples]; exact dite_eq_left j.2

lemma gridUserNeighbors_clipGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) {D₁ D₂ : GridDataset m U} (hN : GridUserNeighbors D₁ D₂) :
    GridUserNeighbors (clipGridDataset Γ D₁) (clipGridDataset Γ D₂) := by
  rw [gridUserNeighbors_iff] at hN ⊢; rcases hN with ⟨k, hk⟩; rw [gridUserDiffersAt_iff] at hk
  refine ⟨k, (gridUserDiffersAt_iff _ _ k).mpr fun ℓ hne ↦ ?_⟩
  funext j; simp [clipGridDataset_samples, hk ℓ hne]

lemma gridUserNeighbors_extendClipGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) {A₁ A₂ : GridDataset (clipCount m Γ) U} (hN : GridUserNeighbors A₁ A₂) :
    GridUserNeighbors (extendClipGridDataset hU Γ A₁) (extendClipGridDataset hU Γ A₂) := by
  rw [gridUserNeighbors_iff] at hN ⊢; rcases hN with ⟨k, hk⟩; rw [gridUserDiffersAt_iff] at hk
  refine ⟨k, (gridUserDiffersAt_iff _ _ k).mpr fun ℓ hne ↦ ?_⟩
  funext j; simp only [extendClipGridDataset_samples]
  by_cases h : (j : ℕ) < clipCount m Γ ℓ
  · rw [dite_eq_left h, dite_eq_left h, hk ℓ hne]
  · rw [dite_eq_right h, dite_eq_right h]

private lemma sum_fin_ite_lt_clip {a b c : ℕ} (hc : c = min a b) (f : Fin b → ℝ) :
    (∑ j : Fin b, if (j : ℕ) < a then f j else 0) =
      ∑ j : Fin c, f ⟨j.1, lt_of_lt_of_le j.2 (hc ▸ min_le_right a b)⟩ := by
  subst hc; let F : ℕ → ℝ := fun i ↦ if h : i < b then f ⟨i, h⟩ else 0
  have hL : (∑ j : Fin b, if (j : ℕ) < a then f j else 0) =
      ∑ j : Fin b, if (j : ℕ) < a then F j else 0 := Finset.sum_congr rfl fun j _ ↦ by
    simp only [F, dite_eq_left j.2]
  have hR : (∑ j : Fin (min a b), f ⟨j.1, lt_of_lt_of_le j.2 (min_le_right a b)⟩) =
      ∑ j : Fin (min a b), F j := Finset.sum_congr rfl fun j _ ↦ by
    simp only [F, dite_eq_left (lt_of_lt_of_le j.2 (min_le_right a b))]
  rw [hL, hR, Fin.sum_univ_eq_sum_range (fun j ↦ if j < a then F j else 0),
    Fin.sum_univ_eq_sum_range F]
  conv_lhs => rw [(Nat.add_sub_cancel' (min_le_right a b)).symm, Finset.sum_range_add]
  rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left
      (lt_of_lt_of_le (Finset.mem_range.mp hi) (min_le_left a b)),
    Finset.sum_eq_zero (s := Finset.range (b - min a b))
      fun i hi ↦ by rw [Finset.mem_range] at hi; exact ite_eq_right (by omega),
    add_zero]

lemma singleClippedMean_eq_singleMean_clipGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    singleClippedMean Γ D = singleMean (clipGridDataset Γ D) := by
  rw [singleClippedMean_def, singleMean_def, singleTotalSamples_def]
  simp_rw [← clipCount_def]; congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [sum_fin_ite_lt_clip (clipCount_def m Γ ℓ) (D.samples ℓ)]
  exact Finset.sum_congr rfl fun j _ ↦ (clipGridDataset_samples Γ D ℓ j).symm

lemma singleClippedVar_eq_singleVar_clipGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (D : GridDataset m U) :
    singleClippedVar Γ D = singleVar (clipGridDataset Γ D) := by
  rw [singleClippedVar_def, singleVar_def, singleTotalSamples_def,
    singleClippedMean_eq_singleMean_clipGridDataset]; simp_rw [← clipCount_def]; congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [sum_fin_ite_lt_clip (clipCount_def m Γ ℓ)
    (fun j ↦ (D.samples ℓ j - singleMean (clipGridDataset Γ D)) ^ 2)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [clipGridDataset_samples]

lemma gridScalarSensitivity_clipGridDataset {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) (θ : GridDataset (clipCount m Γ) U → ℝ) :
    gridScalarSensitivity (fun D : GridDataset m U ↦ θ (clipGridDataset Γ D)) =
      gridScalarSensitivity θ := by
  rw [gridScalarSensitivity_def, gridScalarSensitivity_def]; congr 1; ext r
  simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨D₁, D₂, hN, rfl⟩
    exact ⟨clipGridDataset Γ D₁, clipGridDataset Γ D₂,
      gridUserNeighbors_clipGridDataset Γ hN, rfl⟩
  · rintro ⟨A₁, A₂, hN, rfl⟩
    exact ⟨extendClipGridDataset hU Γ A₁, extendClipGridDataset hU Γ A₂,
      gridUserNeighbors_extendClipGridDataset hU Γ hN,
      by rw [clipGridDataset_extendClipGridDataset, clipGridDataset_extendClipGridDataset]⟩

/-- **Clipped mean sensitivity (`eq:muarrsens`, `pseudo-user.tex:197-200`)** for arbitrary
`Γ : Fin L → ℕ` using effective counts `clipCount m Γ`. -/
theorem eq_muarrsens {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) (hΓ : 0 < singleTotalSamples (clipCount m Γ)) :
    gridScalarSensitivity (singleClippedMean (m := m) (U := U) Γ) =
      U * (singleMaxContrib (clipCount m Γ) : ℝ) /
        (singleTotalSamples (clipCount m Γ) : ℝ) := by
  rw [show singleClippedMean (m := m) (U := U) Γ =
      fun D : GridDataset m U ↦ singleMean (clipGridDataset Γ D) from
    funext (singleClippedMean_eq_singleMean_clipGridDataset Γ),
    gridScalarSensitivity_clipGridDataset hU Γ, gridScalarSensitivity_singleMean hU hΓ]

/-- Specialization of `eq_muarrsens` when `∀ ℓ, Γ ℓ ≤ m ℓ` (`pseudo-user.tex:135, 199`). -/
theorem eq_muarrsens_of_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    {Γ : Fin L → ℕ} (hΓ_le : ∀ ℓ, Γ ℓ ≤ m ℓ) (hΓ_pos : 0 < singleTotalSamples Γ) :
    gridScalarSensitivity (singleClippedMean (m := m) (U := U) Γ) =
      U * (singleMaxContrib Γ : ℝ) / (singleTotalSamples Γ : ℝ) := by
  have hclip : clipCount m Γ = Γ := clipCount_eq_self hΓ_le
  rw [eq_muarrsens hU Γ (by rwa [hclip]), hclip]

/-- **Clipped variance sensitivity (`lem:vararrsens`, `pseudo-user.tex:202-213`)** for arbitrary
`Γ : Fin L → ℕ` using effective counts `clipCount m Γ`. -/
theorem lem_vararrsens {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    (Γ : Fin L → ℕ) (hΓ : 0 < singleTotalSamples (clipCount m Γ)) :
    gridScalarSensitivity (singleClippedVar (m := m) (U := U) Γ) =
      if 2 * singleMaxContrib (clipCount m Γ) < singleTotalSamples (clipCount m Γ) then
        U ^ 2 * (singleMaxContrib (clipCount m Γ) : ℝ) *
          ((singleTotalSamples (clipCount m Γ) : ℝ) -
            (singleMaxContrib (clipCount m Γ) : ℝ)) /
          (singleTotalSamples (clipCount m Γ) : ℝ) ^ 2
      else if Even (singleTotalSamples (clipCount m Γ)) then U ^ 2 / 4
      else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples (clipCount m Γ) : ℝ) ^ 2) := by
  rw [show singleClippedVar (m := m) (U := U) Γ =
      fun D : GridDataset m U ↦ singleVar (clipGridDataset Γ D) from
    funext (singleClippedVar_eq_singleVar_clipGridDataset Γ),
    gridScalarSensitivity_clipGridDataset hU Γ, prop_varsens hU hΓ]

/-- Specialization of `lem_vararrsens` when `∀ ℓ, Γ ℓ ≤ m ℓ` (`pseudo-user.tex:135, 202-213`). -/
theorem lem_vararrsens_of_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U)
    {Γ : Fin L → ℕ} (hΓ_le : ∀ ℓ, Γ ℓ ≤ m ℓ) (hΓ_pos : 0 < singleTotalSamples Γ) :
    gridScalarSensitivity (singleClippedVar (m := m) (U := U) Γ) =
      if 2 * singleMaxContrib Γ < singleTotalSamples Γ then
        U ^ 2 * (singleMaxContrib Γ : ℝ) *
          ((singleTotalSamples Γ : ℝ) - (singleMaxContrib Γ : ℝ)) /
          (singleTotalSamples Γ : ℝ) ^ 2
      else if Even (singleTotalSamples Γ) then U ^ 2 / 4
      else U ^ 2 / 4 * (1 - 1 / (singleTotalSamples Γ : ℝ) ^ 2) := by
  have hclip : clipCount m Γ = Γ := clipCount_eq_self hΓ_le
  rw [lem_vararrsens hU Γ (by rwa [hclip]), hclip]

/-! ## `M_b` and `M_clip` mechanisms and DP guarantees (`pseudo-user.tex:31-46, 172-192`) -/

/-- Single-grid scalar Laplace mechanism with deterministic point mass at `Δ = 0`. -/
noncomputable def gridLaplaceScalar {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) (Δ ε : ℝ) (D : GridDataset m U) : Measure ℝ :=
  if Δ = 0 then Measure.dirac (θ D) else TauCeti.Probability.laplaceMeasure (θ D) (Δ / ε)

lemma gridLaplaceScalar_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) (Δ ε : ℝ) (D : GridDataset m U) :
    gridLaplaceScalar θ Δ ε D = if Δ = 0 then Measure.dirac (θ D)
      else TauCeti.Probability.laplaceMeasure (θ D) (Δ / ε) := by unfold gridLaplaceScalar; rfl

lemma gridLaplaceScalar_zero {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) (ε : ℝ) (D : GridDataset m U) :
    gridLaplaceScalar θ 0 ε D = Measure.dirac (θ D) :=
  gridLaplaceScalar_def θ 0 ε D ▸ ite_eq_left rfl

lemma gridLaplaceScalar_of_pos {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (ε : ℝ) (D : GridDataset m U) :
    gridLaplaceScalar θ Δ ε D = TauCeti.Probability.laplaceMeasure (θ D) (Δ / ε) :=
  gridLaplaceScalar_def θ Δ ε D ▸ ite_eq_right hΔ.ne'

lemma isProbabilityMeasure_gridLaplaceScalar {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε) (D : GridDataset m U) :
    IsProbabilityMeasure (gridLaplaceScalar θ Δ ε D) := by
  by_cases h0 : Δ = 0
  · subst h0; rw [gridLaplaceScalar_zero]; infer_instance
  · have hpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm h0); rw [gridLaplaceScalar_of_pos θ hpos]
    exact TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (div_pos hpos hε) (θ D)

theorem isGridUserDP_gridLaplaceScalar {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ : GridDataset m U → ℝ) {Δ ε : ℝ} (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (hθ : ∀ D₁ D₂ : GridDataset m U, GridUserNeighbors D₁ D₂ → |θ D₁ - θ D₂| ≤ Δ) :
    IsGridUserDP (gridLaplaceScalar θ Δ ε) ε := by
  rw [isGridUserDP_def]; intro D₁ D₂ hN; have hle : |θ D₁ - θ D₂| ≤ Δ := hθ D₁ D₂ hN
  by_cases h0 : Δ = 0
  · subst h0
    have heq : θ D₁ = θ D₂ := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
    rw [gridLaplaceScalar_zero, gridLaplaceScalar_zero, heq]
    have hself : IsApproxIndistinguishable 0 0 (Measure.dirac (θ D₂)) (Measure.dirac (θ D₂)) := by
      rw [isApproxIndistinguishable_iff_forall]; intro E _; simp
    exact hself.mono hε.le le_rfl
  · have hpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm h0); have hb : 0 < Δ / ε := div_pos hpos hε
    rw [gridLaplaceScalar_of_pos θ hpos, gridLaplaceScalar_of_pos θ hpos]
    refine (isApproxIndistinguishable_laplaceMeasure hb (θ D₁) (θ D₂)).mono ?_ le_rfl
    simpa [div_div_eq_mul_div, hpos.ne'] using div_le_div_of_nonneg_right hle hb.le

private lemma isProbabilityMeasure_twoLaplace {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ₁ θ₂ : GridDataset m U → ℝ) {ε : ℝ} (hε : 0 < ε) (D : GridDataset m U) :
    IsProbabilityMeasure (Measure.pi
      ![gridLaplaceScalar θ₁ (gridScalarSensitivity θ₁) (ε / 2) D,
        gridLaplaceScalar θ₂ (gridScalarSensitivity θ₂) (ε / 2) D]) := by
  have hinst : ∀ i : Fin 2, IsProbabilityMeasure
      (![gridLaplaceScalar θ₁ (gridScalarSensitivity θ₁) (ε / 2) D,
        gridLaplaceScalar θ₂ (gridScalarSensitivity θ₂) (ε / 2) D] i) := fun i ↦ by
    fin_cases i <;> exact isProbabilityMeasure_gridLaplaceScalar _
      (gridScalarSensitivity_nonneg _) (half_pos hε) D
  infer_instance

private lemma isGridUserDP_twoLaplace {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (θ₁ θ₂ : GridDataset m U → ℝ) (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    {ε : ℝ} (hε : 0 < ε) : IsGridUserDP (fun D ↦ Measure.pi
      ![gridLaplaceScalar θ₁ (gridScalarSensitivity θ₁) (ε / 2) D,
        gridLaplaceScalar θ₂ (gridScalarSensitivity θ₂) (ε / 2) D]) ε := by
  have h1 := isGridUserDP_gridLaplaceScalar θ₁ (gridScalarSensitivity_nonneg _) (half_pos hε)
    fun _ _ hN ↦ abs_sub_le_gridScalarSensitivity hθ₁ hN
  have h2 := isGridUserDP_gridLaplaceScalar θ₂ (gridScalarSensitivity_nonneg _) (half_pos hε)
    fun _ _ hN ↦ abs_sub_le_gridScalarSensitivity hθ₂ hN
  rw [isGridUserDP_def] at h1 h2 ⊢; intro D₁ D₂ hN
  have hcoord : ∀ i : Fin 2, IsApproxIndistinguishable (ε / 2) 0
      (![gridLaplaceScalar θ₁ (gridScalarSensitivity θ₁) (ε / 2) D₁,
         gridLaplaceScalar θ₂ (gridScalarSensitivity θ₂) (ε / 2) D₁] i)
      (![gridLaplaceScalar θ₁ (gridScalarSensitivity θ₁) (ε / 2) D₂,
         gridLaplaceScalar θ₂ (gridScalarSensitivity θ₂) (ε / 2) D₂] i) := fun i ↦ by
    fin_cases i
    · exact h1 D₁ D₂ hN
    · exact h2 D₁ D₂ hN
  have hpi := IsApproxIndistinguishable.pi hcoord
  rwa [show ∑ _i : Fin 2, (ε / 2) = ε by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring] at hpi

/-- Single-grid **Baseline** mechanism `M_b` (`pseudo-user.tex:31-46`) releasing
`(μ(D), Var(D))` with Laplace noise calibrated to `ε / 2` per coordinate. -/
noncomputable def gridBaselineMechanism {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (ε : ℝ) (D : GridDataset m U) : Measure (Fin 2 → ℝ) := Measure.pi
  ![gridLaplaceScalar (singleMean (m := m) (U := U))
      (gridScalarSensitivity (singleMean (m := m) (U := U))) (ε / 2) D,
    gridLaplaceScalar (singleVar (m := m) (U := U))
      (gridScalarSensitivity (singleVar (m := m) (U := U))) (ε / 2) D]

lemma gridBaselineMechanism_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (ε : ℝ) (D : GridDataset m U) : gridBaselineMechanism ε D = Measure.pi
      ![gridLaplaceScalar (singleMean (m := m) (U := U))
          (gridScalarSensitivity (singleMean (m := m) (U := U))) (ε / 2) D,
        gridLaplaceScalar (singleVar (m := m) (U := U))
          (gridScalarSensitivity (singleVar (m := m) (U := U))) (ε / 2) D] := by
  unfold gridBaselineMechanism; rfl

lemma isProbabilityMeasure_gridBaselineMechanism {L : ℕ} {m : Fin L → ℕ} {U ε : ℝ}
    (hε : 0 < ε) (D : GridDataset m U) : IsProbabilityMeasure (gridBaselineMechanism ε D) :=
  (gridBaselineMechanism_def ε D).symm ▸ isProbabilityMeasure_twoLaplace _ _ hε D

/-- Single-grid **Clip** mechanism `M_clip` (`pseudo-user.tex:172-192`) releasing
`(μ_clip(D), Var_clip(D))` with Laplace noise calibrated to `ε / 2` per coordinate. -/
noncomputable def gridClipMechanism {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (ε : ℝ) (D : GridDataset m U) : Measure (Fin 2 → ℝ) := Measure.pi
  ![gridLaplaceScalar (singleClippedMean (m := m) (U := U) Γ)
      (gridScalarSensitivity (singleClippedMean (m := m) (U := U) Γ)) (ε / 2) D,
    gridLaplaceScalar (singleClippedVar (m := m) (U := U) Γ)
      (gridScalarSensitivity (singleClippedVar (m := m) (U := U) Γ)) (ε / 2) D]

lemma gridClipMechanism_def {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) (ε : ℝ) (D : GridDataset m U) : gridClipMechanism Γ ε D = Measure.pi
      ![gridLaplaceScalar (singleClippedMean (m := m) (U := U) Γ)
          (gridScalarSensitivity (singleClippedMean (m := m) (U := U) Γ)) (ε / 2) D,
        gridLaplaceScalar (singleClippedVar (m := m) (U := U) Γ)
          (gridScalarSensitivity (singleClippedVar (m := m) (U := U) Γ)) (ε / 2) D] := by
  unfold gridClipMechanism; rfl

lemma isProbabilityMeasure_gridClipMechanism {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (Γ : Fin L → ℕ) {ε : ℝ} (hε : 0 < ε) (D : GridDataset m U) :
    IsProbabilityMeasure (gridClipMechanism Γ ε D) :=
  (gridClipMechanism_def Γ ε D).symm ▸ isProbabilityMeasure_twoLaplace _ _ hε D

/-- Multi-grid **Baseline** grid component `M_g^b` (`pseudo-user.tex:31-46`,
`alg-clip.tex:37`). -/
noncomputable def baselineGridMechanism {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (ε : ℝ) (g : Fin G) (D : Dataset m U) : Measure (Fin 2 → ℝ) :=
  gridBaselineMechanism ε (D.toGrid g)

lemma baselineGridMechanism_def {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (ε : ℝ) (g : Fin G)
    (D : Dataset m U) : baselineGridMechanism ε g D = gridBaselineMechanism ε (D.toGrid g) := by
  unfold baselineGridMechanism; rfl

lemma isProbabilityMeasure_baselineGridMechanism {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    {ε : ℝ} (hε : 0 < ε) (g : Fin G) (D : Dataset m U) :
    IsProbabilityMeasure (baselineGridMechanism ε g D) :=
  (baselineGridMechanism_def ε g D).symm ▸ isProbabilityMeasure_gridBaselineMechanism hε _

/-- Multi-grid **Clip** grid component `M_g^clip` (`pseudo-user.tex:172-192`). -/
noncomputable def clipGridMechanism {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (Γ : Fin G → Fin L → ℕ) (ε : ℝ) (g : Fin G) (D : Dataset m U) : Measure (Fin 2 → ℝ) :=
  gridClipMechanism (Γ g) ε (D.toGrid g)

lemma clipGridMechanism_def {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (Γ : Fin G → Fin L → ℕ)
    (ε : ℝ) (g : Fin G) (D : Dataset m U) :
    clipGridMechanism Γ ε g D = gridClipMechanism (Γ g) ε (D.toGrid g) := by
  unfold clipGridMechanism; rfl

lemma isProbabilityMeasure_clipGridMechanism {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (Γ : Fin G → Fin L → ℕ) {ε : ℝ} (hε : 0 < ε) (g : Fin G) (D : Dataset m U) :
    IsProbabilityMeasure (clipGridMechanism Γ ε g D) :=
  (clipGridMechanism_def Γ ε g D).symm ▸ isProbabilityMeasure_gridClipMechanism (Γ g) hε _

/-- Single-grid **Baseline** `M_b` is user-level `ε`-DP (`pseudo-user.tex:46`). -/
theorem isGridUserDP_baseline {L : ℕ} {m : Fin L → ℕ} {U ε : ℝ} (hε : 0 < ε) :
    IsGridUserDP (gridBaselineMechanism (m := m) (U := U) ε) ε := by
  rw [show gridBaselineMechanism (m := m) (U := U) ε = _ from
    funext (gridBaselineMechanism_def ε)]
  exact isGridUserDP_twoLaplace _ _ (continuous_singleMean m U) (continuous_singleVar m U) hε

/-- Single-grid **Clip** `M_clip` is user-level `ε`-DP (`pseudo-user.tex:192`). -/
theorem isGridUserDP_clip {L : ℕ} {m : Fin L → ℕ} {U : ℝ} (Γ : Fin L → ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsGridUserDP (gridClipMechanism (m := m) (U := U) Γ ε) ε := by
  rw [show gridClipMechanism (m := m) (U := U) Γ ε = _ from funext (gridClipMechanism_def Γ ε)]
  exact isGridUserDP_twoLaplace _ _
    (continuous_singleClippedMean m U Γ) (continuous_singleClippedVar m U Γ) hε

/-- Multi-grid **Baseline** mechanism on grid `g` is user-level `ε`-DP. -/
theorem isUserDP_baselineGrid {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (g : Fin G) {ε : ℝ}
    (hε : 0 < ε) : IsUserDP (baselineGridMechanism (m := m) (U := U) ε g) ε := by
  rw [show baselineGridMechanism (m := m) (U := U) ε g = _ from
    funext (baselineGridMechanism_def ε g)]
  exact isUserDP_comp_toGrid g (isGridUserDP_baseline hε)

/-- Multi-grid **Clip** mechanism on grid `g` is user-level `ε`-DP. -/
theorem isUserDP_clipGrid {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} (Γ : Fin G → Fin L → ℕ)
    (g : Fin G) {ε : ℝ} (hε : 0 < ε) :
    IsUserDP (clipGridMechanism (m := m) (U := U) Γ ε g) ε := by
  rw [show clipGridMechanism (m := m) (U := U) Γ ε g = _ from
    funext (clipGridMechanism_def Γ ε g)]
  exact isUserDP_comp_toGrid g (isGridUserDP_clip (Γ g) hε)

lemma gridLocal_baselineGridMechanism {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (ε : ℝ) (g : Fin G) : GridLocal g (baselineGridMechanism (m := m) (U := U) ε g) := by
  rw [gridLocal_iff]; intro D₁ D₂ hEq
  rw [baselineGridMechanism_def, baselineGridMechanism_def, hEq]

lemma gridLocal_clipGridMechanism {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (Γ : Fin G → Fin L → ℕ) (ε : ℝ) (g : Fin G) :
    GridLocal g (clipGridMechanism (m := m) (U := U) Γ ε g) := by
  rw [gridLocal_iff]; intro D₁ D₂ hEq; rw [clipGridMechanism_def, clipGridMechanism_def, hEq]

/-- Product composition of `baselineGridMechanism` over all grids is `(G₁ ε)`-DP (`cor:naive`). -/
theorem isUserDP_baseline_pi {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ} {ε : ℝ} (hε : 0 < ε) :
    IsUserDP (fun D : Dataset m U ↦ Measure.pi fun g : Fin G ↦ baselineGridMechanism ε g D)
      ((maxUserGrids m : ℝ) * ε) :=
  cor_naive_pi (baselineGridMechanism ε) hε.le
    (fun g D ↦ isProbabilityMeasure_baselineGridMechanism hε g D)
    (fun g ↦ isUserDP_baselineGrid g hε) (gridLocal_baselineGridMechanism ε)

/-- Product composition of `clipGridMechanism` over all grids is `(G₁ ε)`-DP (`cor:naive`). -/
theorem isUserDP_clip_pi {G L : ℕ} {m : Fin G → Fin L → ℕ} {U : ℝ}
    (Γ : Fin G → Fin L → ℕ) {ε : ℝ} (hε : 0 < ε) :
    IsUserDP (fun D : Dataset m U ↦ Measure.pi fun g : Fin G ↦ clipGridMechanism Γ ε g D)
      ((maxUserGrids m : ℝ) * ε) :=
  cor_naive_pi (clipGridMechanism Γ ε) hε.le
    (fun g D ↦ isProbabilityMeasure_clipGridMechanism Γ hε g D)
    (fun g ↦ isUserDP_clipGrid Γ g hε) (gridLocal_clipGridMechanism Γ ε)

/-! ## Non-vacuity witness -/

/-- Non-vacuity witness instantiating `prop_varsens`, `cor_sensvaritem`, `eq_muarrsens_of_le`,
`lem_vararrsens_of_le`, `isGridUserDP_baseline`, `isGridUserDP_clip`, `isUserDP_baselineGrid`, and
`isUserDP_clipGrid` on `m = ![3, 2, 2]` with `Γ = ![2, 2, 1]` and `U = 2`. -/
theorem nonvacuity_varianceSensitivity :
    let m : Fin 3 → ℕ := ![3, 2, 2]
    let Γ : Fin 3 → ℕ := ![2, 2, 1]
    let M : Fin 2 → Fin 3 → ℕ := ![m, ![1, 0, 2]]
    ∃ D₁ D₂ : GridDataset m 2, GridUserNeighbors D₁ D₂ ∧ D₁ ≠ D₂ ∧
      gridScalarSensitivity (singleMean (m := m) (U := 2)) = 6 / 7 ∧
      gridScalarSensitivity (singleVar (m := m) (U := 2)) = 48 / 49 ∧
      gridScalarSensitivity (singleVar (m := fun _ : Fin 3 ↦ 1) (U := 2)) = 8 / 9 ∧
      gridScalarSensitivity (singleClippedMean (m := m) (U := 2) Γ) = 4 / 5 ∧
      gridScalarSensitivity (singleClippedVar (m := m) (U := 2) Γ) = 24 / 25 ∧
      IsGridUserDP (gridBaselineMechanism (m := m) (U := 2) 1) 1 ∧
      IsGridUserDP (gridClipMechanism (m := m) (U := 2) Γ 1) 1 ∧
      IsUserDP (baselineGridMechanism (m := M) (U := 2) 1 0) 1 ∧
      IsUserDP (clipGridMechanism (m := M) (U := 2) ![Γ, ![1, 0, 1]] 1 0) 1 := by
  intro m Γ M
  let D₁ : GridDataset m 2 := zeroGrid m zero_le_two
  let D₂ : GridDataset m 2 :=
    { samples := fun ℓ _ ↦ if ℓ = 0 then 2 else 0
      mem_Icc := fun ℓ _ ↦ by split_ifs <;> norm_num }
  have hN : GridUserNeighbors D₁ D₂ := (gridUserNeighbors_iff _ _).mpr
    ⟨0, (gridUserDiffersAt_iff _ _ 0).mpr fun ℓ hne ↦ by
      funext j; rw [zeroGrid_samples m zero_le_two]; exact (ite_eq_right hne).symm⟩
  have hne : D₁ ≠ D₂ := fun hEq ↦ by
    have h0 := congrFun (congrFun (congrArg GridDataset.samples hEq) 0) ⟨0, by decide⟩
    rw [zeroGrid_samples] at h0; dsimp only [D₂] at h0; rw [ite_eq_left rfl] at h0; linarith
  have hm_tot : singleTotalSamples m = 7 := by rw [singleTotalSamples_def]; decide
  have hm_max : singleMaxContrib m = 3 := by rw [singleMaxContrib_def]; decide
  have hΓ_le : ∀ ℓ, Γ ℓ ≤ m ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
  have hΓ_tot : singleTotalSamples Γ = 5 := by rw [singleTotalSamples_def]; decide
  have hΓ_max : singleMaxContrib Γ = 2 := by rw [singleMaxContrib_def]; decide
  exact ⟨D₁, D₂, hN, hne,
    by rw [gridScalarSensitivity_singleMean zero_le_two (by omega), hm_tot, hm_max]; norm_num,
    by rw [prop_varsens zero_le_two (by omega), hm_tot, hm_max]; norm_num,
    by rw [cor_sensvaritem (by decide) zero_le_two]; norm_num,
    by rw [eq_muarrsens_of_le zero_le_two hΓ_le (by omega), hΓ_tot, hΓ_max]; norm_num,
    by rw [lem_vararrsens_of_le zero_le_two hΓ_le (by omega), hΓ_tot, hΓ_max]; norm_num,
    isGridUserDP_baseline zero_lt_one, isGridUserDP_clip Γ zero_lt_one,
    isUserDP_baselineGrid 0 zero_lt_one, isUserDP_clipGrid ![Γ, ![1, 0, 1]] 0 zero_lt_one⟩

end

end Papers.arxiv_2405_06261

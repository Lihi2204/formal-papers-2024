module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Prasad, Ellen Vitercik,
   Maria-Florina Balcan, Tuomas Sandholm, "New Sequence-Independent Lifting Techniques for
   Cutting Planes and When They Induce Facets", arXiv:2401.13773,
   https://arxiv.org/abs/2401.13773. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13773.Defs

/-!
# Comparisons Between Piecewise-Constant and GNS Lifting

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
domination comparison results in Section 2.1 and Appendix C of Prasad, Vitercik, Balcan, and
Sandholm (`arXiv:2401.13773`):

- **Proposition 2.4 and Appendix C** (`prop_domination_impossible_of_lt_two`, `prop_domination`):
  impossibility of minimal covers of size `t < 2` under `0 < a_j ≤ b`, and an explicit
  construction for every `ε > 0`, `t ≥ 2`, `m ≥ 1` giving `g_0(a_j) = 1 / 2` while
  `g_{1/ρ₁}(a_j) ≤ ε` for all `j ∉ C`.
- **Proposition 2.5** (`pc_eq_gns_outside_sloped`, `gns_eq_pc_of_no_sloped`,
  `general_domination_case3_counterexample`, `general_domination_case1`,
  `general_domination_case2`, `general_domination_case3`, `general_domination_case4`,
  `general_domination_iff`): full four-way `[0, 1]^ι` cut-domination characterization between PC
  (`g_0`) and GNS (`g_{1/ρ₁}`) lifting, including a `Fin 6` counterexample disproving the strict
  inequality in literal Case 3 and the repaired characterization.
- **Example 2.6** (`example_comparison_case1`, `example_comparison_case2`,
  `example_comparison_case3`, `example_comparison_case4`): concrete `Fin 7` instances
  exhibiting all four domination regimes.

## Source correspondence

- `arxiv.tex:97-99`, `appendix.tex:83-89`:
  `prop_domination_impossible_of_lt_two`, `prop_domination`.
- `arxiv.tex:103-111`: `pc_eq_gns_outside_sloped`,
  `gns_eq_pc_of_no_sloped`, `general_domination_case3_counterexample`,
  `general_domination_case1`, `general_domination_case2`, `general_domination_case3`,
  `general_domination_case4`, `general_domination_iff`.
- `arxiv.tex:113-121`: `example_comparison_case1`,
  `example_comparison_case2`, `example_comparison_case3`, `example_comparison_case4`.

## Formalization Notes

- Proposition 2.4 (`arxiv.tex:97-99`) requires `2 ≤ t` when `0 < a_j ≤ b`, and at least one
  non-cover variable (`1 ≤ m`) for strict cut domination when `ε < 1 / 2`.
- Proposition 2.5, Case 3 (`arxiv.tex:108`) requires `a_j > μ_h - λ + ρ_h - ρ₁ / 2` strictly on
  all sloped variables, missing mixed midpoint/strict instances (`a = ![16, 14, 13, 9, 11, 12]`,
  `b = 44`); the repaired condition requires `≤` (`≥`) everywhere on sloped intervals with at
  least one witness satisfying `ρ_h ≤ ρ₁ / 2` or `μ_h - λ + ρ_h - ρ₁ / 2 < a_j`.
-/

public section

namespace Papers.arxiv_2401_13773

open Optimization.KnapsackCover

section CutDominationHelpers

private lemma cutDominates_liftedCut_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset ι} {α₁ α₂ : ι → ℝ} (h : ∀ j ∉ C, α₂ j ≤ α₁ j) :
    CutDominates (liftedCutCoeffs C α₁) (liftedCutCoeffs C α₂)
      ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  rw [cutDominates_iff]
  intro x hx
  rw [mem_unitCubeHalfspace_iff] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have h1 := hx.2
  rw [sum_liftedCutCoeffs_mul] at h1 ⊢
  have hs : ∑ j ∈ Finset.univ \ C, α₂ j * x j ≤ ∑ j ∈ Finset.univ \ C, α₁ j * x j :=
    Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
      (h j (Finset.mem_sdiff.mp hj).2) (hx.1 j).1
  linarith

private lemma liftedCut_halfspace_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset ι} (hC : C.Nonempty) {α₁ α₂ : ι → ℝ}
    (hα₁ : ∀ j ∉ C, α₁ j ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1))
    (hα₂ : ∀ j ∉ C, α₂ j ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1)) :
    unitCubeHalfspace (liftedCutCoeffs C α₁) ((C.card : ℝ) - 1) =
        unitCubeHalfspace (liftedCutCoeffs C α₂) ((C.card : ℝ) - 1) ↔
      ∀ j ∉ C, α₁ j = α₂ j := by
  rw [Set.Subset.antisymm_iff, ← cutDominates_iff, ← cutDominates_iff,
    cutDominates_liftedCut_iff hC hα₁, cutDominates_liftedCut_iff hC hα₂]
  exact ⟨fun ⟨h21, h12⟩ j hj ↦ le_antisymm (h12 j hj) (h21 j hj),
    fun heq ↦ ⟨fun j hj ↦ (heq j hj).ge, fun j hj ↦ (heq j hj).le⟩⟩

private lemma gnsLiftingFn_eq_liftingFn_of_gt {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) (w : ℝ → ℝ) {z : ℝ} (hz : (b : ℝ) < z) :
    gnsLiftingFn a b C w z = liftingFn a b C z := by
  classical
  have hzp : 0 < z := (Nat.cast_nonneg b).trans_lt hz
  rw [gnsLiftingFn_def, ite_eq_right_iff.mpr fun h ↦ absurd hzp (not_lt.mpr h),
    dite_eq_right fun ⟨_, hk, hzk⟩ ↦ not_lt_of_ge
      (flatInterval_subset_Ioc hC (Finset.mem_range.mp hk) hzk).2 hz,
    dite_eq_right fun ⟨_, hk, hzk⟩ ↦ not_lt_of_ge
      (slopedInterval_subset_Ioc hC (Finset.mem_Ico.mp hk).1
        (Finset.mem_Ico.mp hk).2 hzk).2 hz]

end CutDominationHelpers

section ArbitraryGapDomination

/-- For `t < 2`, no knapsack instance `(a, b)` with `∀ j, 0 < a j ∧ a j ≤ b` admits a minimal
cover `C` of cardinality `t`. -/
theorem prop_domination_impossible_of_lt_two {ι : Type*} [DecidableEq ι]
    {t : ℕ} (ht : t < 2) (a : ι → ℕ) (b : ℕ) (C : Finset ι)
    (ha : ∀ j, 0 < a j ∧ a j ≤ b) (hC : IsMinimalCover a b C) :
    C.card ≠ t := by
  have h2 : 2 ≤ C.card := hC.two_le_card fun j _ ↦ (ha j).2
  omega

/-- Arbitrary gap between PC and GNS lifting: for every `ε > 0`, `t ≥ 2`, and `m ≥ 1`, there
exists a knapsack instance on `Fin (t + m)` with minimal cover `C` of cardinality `t` satisfying
`0 < a_j ≤ b` and `0 < ρ₁ ≤ μ₁ - λ` such that `pcLiftingFn` gives `1 / 2` while
`gnsPaperLiftingFn` is at most `ε` for all `j ∉ C`; hence GNS is dominated by the `ε`-cut and
strictly dominated by the PC cut whenever `ε < 1 / 2`. -/
theorem prop_domination {ε : ℝ} (hε : 0 < ε) {t m : ℕ} (ht : 2 ≤ t) (hm : 1 ≤ m) :
    ∃ (a : Fin (t + m) → ℕ) (b : ℕ) (C : Finset (Fin (t + m))),
      (∀ j, 0 < a j ∧ a j ≤ b) ∧
      IsMinimalCover a b C ∧
      C.card = t ∧
      guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C ∧
      0 < guRho a b C 1 ∧
      (∀ j ∉ C, pcLiftingFn a b C (a j : ℝ) = 1 / 2) ∧
      (∀ j ∉ C, gnsPaperLiftingFn a b C (a j : ℝ) ≤ ε) ∧
      CutDominates (liftedCutCoeffs C (fun _ ↦ ε))
        (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) ∧
      (ε < 1 / 2 →
        CutStrictlyDominates (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
          (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1) ((C.card : ℝ) - 1)) := by
  let M : ℕ := max 1 (Nat.ceil (1 / ε))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMε : 1 / (M : ℝ) ≤ ε := by
    have hleM : 1 / ε ≤ (M : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (Nat.cast_le.mpr (le_max_right _ _))
    exact (div_le_iff₀ hMpos).mpr (by linarith [(div_le_iff₀ hε).mp hleM])
  let a : Fin (t + m) → ℕ := fun j ↦ if (j : ℕ) < t then 4 * M else 1 + 3 * M
  let b : ℕ := (4 * t - 1) * M
  let C : Finset (Fin (t + m)) := Finset.univ.filter fun j ↦ (j : ℕ) < t
  let e : Fin t ≃ C :=
    { toFun := fun k ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
      invFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hCcard : C.card = t := by
    rw [← Fintype.card_coe C, Fintype.card_congr e.symm, Fintype.card_fin]
  have ha_memC : ∀ {j : Fin (t + m)}, j ∈ C → a j = 4 * M := fun {j} hj ↦ by
    dsimp [a]; exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2 h
  have ha_notMemC : ∀ {j : Fin (t + m)}, j ∉ C → a j = 1 + 3 * M := fun {j} hj ↦ by
    have hnot : ¬ (j : ℕ) < t := fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    dsimp [a]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have ha_bound : ∀ j, 0 < a j ∧ a j ≤ b := fun j ↦ by
    by_cases hj : j ∈ C
    · rw [ha_memC hj]; exact ⟨by omega, Nat.mul_le_mul_right M (by omega)⟩
    · rw [ha_notMemC hj]
      refine ⟨by omega, le_trans (by omega : 1 + 3 * M ≤ 4 * M) ?_⟩
      exact Nat.mul_le_mul_right M (by omega)
  have hsumC : ∑ j ∈ C, a j = t * (4 * M) := by
    rw [Finset.sum_congr rfl fun j hj ↦ ha_memC hj, Finset.sum_const, smul_eq_mul, hCcard]
  have hbm : b + M = t * (4 * M) := by
    dsimp [b]
    calc (4 * t - 1) * M + M = (4 * t - 1 + 1) * M := by ring
      _ = 4 * t * M := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 4 * t)]
      _ = t * (4 * M) := by ring
  have hCmin : IsMinimalCover a b C := by
    refine isMinimalCover_iff.mpr ⟨isCover_iff.mpr (by omega), fun i hi ↦ ?_⟩
    rw [Finset.sum_congr rfl fun j hj ↦ ha_memC (Finset.erase_subset i C hj), Finset.sum_const,
      Finset.card_erase_of_mem hi, hCcard, smul_eq_mul]
    have h4t : (t - 1) * (4 * M) = (4 * t - 4) * M := by
      zify [show 1 ≤ t by omega, show 4 ≤ 4 * t by omega]; ring
    rw [h4t]
    exact Nat.mul_le_mul_right M (by omega)
  let c : Fin C.card ≃ C := (finCongr hCcard).trans e
  have hc_anti : Antitone (fun k ↦ a (c k)) := fun k₁ k₂ _ ↦ by
    dsimp only; rw [ha_memC (c k₁).2, ha_memC (c k₂).2]
  have hsw0 : sortedWeights a C 0 = 4 * M := by
    have := sortedWeights_eq_of_bij a C c hc_anti ⟨0, by omega⟩
    simpa [ha_memC (c ⟨0, by omega⟩).2] using this
  have hsw1 : sortedWeights a C 1 = 4 * M := by
    have := sortedWeights_eq_of_bij a C c hc_anti ⟨1, by omega⟩
    simpa [ha_memC (c ⟨1, by omega⟩).2] using this
  have hμ1 : prefixSum a C 1 = 4 * M := by
    rw [prefixSum_succ, prefixSum_zero, zero_add, hsw0]
  have hlam : coverExcess a b C = (M : ℝ) := by
    rw [coverExcess_def, prefixSum_card_eq_sum, hsumC, ← hbm, Nat.cast_add]; ring
  have hρ1 : guRho a b C 1 = (M : ℝ) := by
    rw [guRho_def, hsw0, hsw1, hlam]
    rw [show ((4 * M : ℕ) : ℝ) - (((4 * M : ℕ) : ℝ) - (M : ℝ)) = (M : ℝ) by ring]
    exact max_eq_right hMpos.le
  have hμρ : guRho a b C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a b C := by
    rw [hρ1, hμ1, hlam, Nat.cast_mul]; norm_num; linarith
  have hρpos : 0 < guRho a b C 1 := by rw [hρ1]; exact hMpos
  have hsl_out : ∀ {j : Fin (t + m)}, j ∉ C → (a j : ℝ) ∈ slopedInterval a b C 1 := by
    intro j hj
    rw [mem_slopedInterval_iff, hμ1, hlam, hρ1, ha_notMemC hj, Nat.cast_add, Nat.cast_one,
      Nat.cast_mul]
    norm_num
    exact ⟨by linarith, by linarith⟩
  have hpc_out : ∀ j ∉ C, pcLiftingFn a b C (a j : ℝ) = 1 / 2 := fun j hj ↦ by
    rw [pcLiftingFn_eq_of_mem_slopedInterval hCmin le_rfl (by omega) (hsl_out hj)]; norm_num
  have hgns_out : ∀ j ∉ C, gnsPaperLiftingFn a b C (a j : ℝ) ≤ ε := fun j hj ↦ by
    rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hCmin le_rfl (by omega) (hsl_out hj),
      hμ1, hlam, hρ1, ha_notMemC hj, Nat.cast_add, Nat.cast_one]
    calc 1 - ((4 * M : ℕ) - (M : ℝ) + (M : ℝ) - (1 + ((3 * M : ℕ) : ℝ))) / (M : ℝ)
        = 1 / (M : ℝ) := by simp only [Nat.cast_mul]; norm_num; field_simp [hMpos.ne']; ring
      _ ≤ ε := hMε
  refine ⟨a, b, C, ha_bound, hCmin, hCcard, hμρ, hρpos, hpc_out, hgns_out,
    cutDominates_liftedCut_of_le hgns_out, fun hlt ↦ ?_⟩
  rw [cutStrictlyDominates_liftedCut_iff hCmin.nonempty
    (fun j _ ↦ pcLiftingFn_mem_Icc hCmin (Nat.cast_nonneg _))
    (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hCmin (Nat.cast_nonneg _))]
  refine ⟨fun j hj ↦ (hgns_out j hj).trans (by rw [hpc_out j hj]; exact hlt.le), ?_⟩
  let j₀ : Fin (t + m) := ⟨t, by omega⟩
  have hj₀ : j₀ ∉ C := fun hmem ↦ by
    have := (Finset.mem_filter.mp hmem).2; dsimp [j₀] at this; omega
  exact ⟨j₀, hj₀, (hgns_out j₀ hj₀).trans_lt (by rw [hpc_out j₀ hj₀]; exact hlt)⟩

end ArbitraryGapDomination

section GeneralDominationCriteria

/-- Outside all sloped intervals `S_h` (`1 ≤ h < |C|`), `pcLiftingFn` and `gnsPaperLiftingFn`
agree pointwise. -/
theorem pc_eq_gns_outside_sloped {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {z : ℝ}
    (hz : ∀ h ∈ Finset.Ico 1 C.card, z ∉ slopedInterval a b C h) :
    pcLiftingFn a b C z = gnsPaperLiftingFn a b C z := by
  by_cases hz0 : z ≤ 0
  · rw [pcLiftingFn_def, linearLiftingFn_eq_zero_of_nonpos a b C 0 hz0,
      gnsPaperLiftingFn_def, gnsLiftingFn_eq_zero_of_nonpos a b C _ hz0]
  have hzp : 0 < z := not_le.mp hz0
  by_cases hzb : z ≤ (b : ℝ)
  · rcases exists_mem_flatInterval_or_slopedInterval_of_mem_Ioc hC ⟨hzp, hzb⟩ with
      ⟨h, hh, hzf⟩ | ⟨h, h1, hh, hzs⟩
    · rw [pcLiftingFn_eq_of_mem_flatInterval hC hh hzf,
        gnsPaperLiftingFn_eq_of_mem_flatInterval hC hh hzf]
    · exact absurd hzs (hz h (Finset.mem_Ico.mpr ⟨h1, hh⟩))
  · have hb : (b : ℝ) < z := not_le.mp hzb
    rw [pcLiftingFn_def, linearLiftingFn_def, gnsPaperLiftingFn_def,
      gnsLiftingFn_eq_liftingFn_of_gt hC _ hb, gnsLiftingFn_eq_liftingFn_of_gt hC _ hb]

/-- If no non-cover item weight lies in any sloped interval `S_h`, PC and GNS assign identical
coefficients outside `C` and yield identical `[0, 1]^ι` cut halfspaces. -/
theorem gns_eq_pc_of_no_sloped {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C)
    (hempty : ({j : ι |
      j ∉ C ∧ ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h} : Set ι) = ∅) :
    (∀ j ∉ C, pcLiftingFn a b C (a j : ℝ) = gnsPaperLiftingFn a b C (a j : ℝ)) ∧
      unitCubeHalfspace (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1) =
        unitCubeHalfspace (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1) := by
  have heq : ∀ j ∉ C, pcLiftingFn a b C (a j : ℝ) = gnsPaperLiftingFn a b C (a j : ℝ) := by
    intro j hj
    refine pc_eq_gns_outside_sloped hC fun h hh hzs ↦ ?_
    have hmem : j ∈ ({j : ι |
        j ∉ C ∧ ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h} : Set ι) :=
      ⟨hj, h, hh, hzs⟩
    rw [hempty] at hmem
    exact Set.notMem_empty j hmem
  refine ⟨heq, (liftedCut_halfspace_eq_iff hC.nonempty
    (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
    (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))).mpr heq⟩

private lemma pc_sub_gns_of_mem_sloped {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card)
    {z : ℝ} (hz : z ∈ slopedInterval a b C h) :
    0 < guRho a b C 1 ∧
      pcLiftingFn a b C z - gnsPaperLiftingFn a b C z =
        ((prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
          guRho a b C 1 / 2 - z) / guRho a b C 1 := by
  have hrp : 0 < guRho a b C h := slopedInterval_nonempty_iff.mp ⟨z, hz⟩
  have hρ1 : 0 < guRho a b C 1 := lt_of_lt_of_le hrp (guRho_antitone a b C h1)
  refine ⟨hρ1, ?_⟩
  rw [pcLiftingFn_eq_of_mem_slopedInterval hC h1 hh hz,
    gnsPaperLiftingFn_eq_of_mem_slopedInterval hC h1 hh hz]
  field_simp [hρ1.ne']; ring

private lemma gns_lt_pc_iff_of_mem_sloped {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card)
    {z : ℝ} (hz : z ∈ slopedInterval a b C h) :
    gnsPaperLiftingFn a b C z < pcLiftingFn a b C z ↔
      z < (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 := by
  obtain ⟨hρ1, hdiff⟩ := pc_sub_gns_of_mem_sloped hC h1 hh hz
  rw [← sub_pos, hdiff, div_pos_iff_of_pos_right hρ1, sub_pos]

private lemma gns_le_pc_iff_of_mem_sloped {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card)
    {z : ℝ} (hz : z ∈ slopedInterval a b C h) :
    gnsPaperLiftingFn a b C z ≤ pcLiftingFn a b C z ↔
      z ≤ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 := by
  obtain ⟨hρ1, hdiff⟩ := pc_sub_gns_of_mem_sloped hC h1 hh hz
  rw [← sub_nonneg, hdiff]
  exact ⟨fun hnn ↦ sub_nonneg.mp (by
      have := mul_nonneg hnn hρ1.le
      rwa [div_mul_cancel₀ _ hρ1.ne'] at this),
    fun hle ↦ div_nonneg (sub_nonneg.mpr hle) hρ1.le⟩

private lemma pc_lt_gns_iff_of_mem_sloped {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card)
    {z : ℝ} (hz : z ∈ slopedInterval a b C h) :
    pcLiftingFn a b C z < gnsPaperLiftingFn a b C z ↔
      guRho a b C h ≤ guRho a b C 1 / 2 ∨
        (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 < z := by
  obtain ⟨hρ1, hdiff⟩ := pc_sub_gns_of_mem_sloped hC h1 hh hz
  have hsub : pcLiftingFn a b C z < gnsPaperLiftingFn a b C z ↔
      (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 < z := by
    rw [← sub_lt_zero, hdiff, div_lt_iff₀ hρ1, zero_mul, sub_lt_zero]
  rw [hsub]
  refine ⟨fun hlt ↦ Or.inr hlt, ?_⟩
  rintro (hle | hlt)
  · linarith [(mem_slopedInterval_iff.mp hz).1]
  · exact hlt

private lemma pc_le_gns_iff_of_mem_sloped {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {h : ℕ} (h1 : 1 ≤ h) (hh : h < C.card)
    {z : ℝ} (hz : z ∈ slopedInterval a b C h) :
    pcLiftingFn a b C z ≤ gnsPaperLiftingFn a b C z ↔
      guRho a b C h ≤ guRho a b C 1 / 2 ∨
        (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 ≤ z := by
  obtain ⟨hρ1, hdiff⟩ := pc_sub_gns_of_mem_sloped hC h1 hh hz
  have hsub : pcLiftingFn a b C z ≤ gnsPaperLiftingFn a b C z ↔
      (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 ≤ z := by
    rw [← sub_nonpos, hdiff, div_le_iff₀ hρ1, zero_mul, sub_nonpos]
  rw [hsub]
  refine ⟨fun hle ↦ Or.inr hle, ?_⟩
  rintro (hle | hle)
  · linarith [(mem_slopedInterval_iff.mp hz).1]
  · exact hle

/-- **PC strictly dominates GNS**: PC strictly dominates GNS on `[0, 1]^ι` iff for every `j ∉ C`
and `h ∈ [1, |C|)` with `a_j ∈ S_h`, we have `ρ₁ / 2 < ρ_h` and `a_j ≤ μ_h - λ + ρ_h - ρ₁ / 2`,
with strict inequality for at least one such `j, h`. -/
theorem general_domination_case1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) :
    ((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
        guRho a b C 1 / 2 < guRho a b C h ∧
          (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
            guRho a b C 1 / 2) ∧
      (∃ j ∉ C, ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h ∧
        (a j : ℝ) < (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
          guRho a b C 1 / 2)) ↔
      CutStrictlyDominates (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
        (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  rw [cutStrictlyDominates_liftedCut_iff hC.nonempty
    (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
    (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
  constructor
  · rintro ⟨halle, j₀, hj₀, h₀, hh₀, hzs₀, hlt₀⟩
    refine ⟨fun j hj ↦ ?_, j₀, hj₀, ?_⟩
    · by_cases hex : ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h
      · obtain ⟨h, hh, hzs⟩ := hex
        obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh
        exact (gns_le_pc_iff_of_mem_sloped hC h1 hlt hzs).mpr (halle j hj h hh hzs).2
      · push Not at hex
        exact (pc_eq_gns_outside_sloped hC hex).ge
    · obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh₀
      exact (gns_lt_pc_iff_of_mem_sloped hC h1 hlt hzs₀).mpr hlt₀
  · rintro ⟨hle, j₀, hj₀, hlt₀⟩
    refine ⟨fun j hj h hh hzs ↦ ?_, ?_⟩
    · obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh
      have hle_a := (gns_le_pc_iff_of_mem_sloped hC h1 hlt hzs).mp (hle j hj)
      exact ⟨by linarith [(mem_slopedInterval_iff.mp hzs).1], hle_a⟩
    · have hex : ∃ h ∈ Finset.Ico 1 C.card, (a j₀ : ℝ) ∈ slopedInterval a b C h := by
        by_contra hno; push Not at hno
        linarith [pc_eq_gns_outside_sloped hC hno]
      obtain ⟨h₀, hh₀, hzs₀⟩ := hex
      obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh₀
      exact ⟨j₀, hj₀, h₀, hh₀, hzs₀, (gns_lt_pc_iff_of_mem_sloped hC h1 hlt hzs₀).mp hlt₀⟩

/-- **PC and GNS yield the same cut**: PC and GNS lifting assign equal coefficients outside `C`
(and yield identical `[0, 1]^ι` cut halfspaces) iff for every `j ∉ C` and `h ∈ [1, |C|)` with
`a_j ∈ S_h`, `ρ₁ / 2 < ρ_h` and `a_j = μ_h - λ + ρ_h - ρ₁ / 2`. -/
theorem general_domination_case2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) :
    (∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
      guRho a b C 1 / 2 < guRho a b C h ∧
        (a j : ℝ) = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
          guRho a b C 1 / 2) ↔
      (∀ j ∉ C, pcLiftingFn a b C (a j : ℝ) = gnsPaperLiftingFn a b C (a j : ℝ)) ∧
        unitCubeHalfspace (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
            ((C.card : ℝ) - 1) =
          unitCubeHalfspace (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
            ((C.card : ℝ) - 1) := by
  have heq_iff := liftedCut_halfspace_eq_iff (C := C) hC.nonempty
    (α₁ := fun j ↦ pcLiftingFn a b C (a j : ℝ))
    (α₂ := fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
    (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
    (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
  rw [heq_iff, and_self]
  constructor
  · intro hmid j hj
    by_cases hex : ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h
    · obtain ⟨h, hh, hzs⟩ := hex
      obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh
      have heq_a := (hmid j hj h hh hzs).2
      exact le_antisymm ((pc_le_gns_iff_of_mem_sloped hC h1 hlt hzs).mpr (Or.inr heq_a.ge))
        ((gns_le_pc_iff_of_mem_sloped hC h1 hlt hzs).mpr heq_a.le)
    · push Not at hex
      exact pc_eq_gns_outside_sloped hC hex
  · intro heq j hj h hh hzs
    obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh
    have hle1 := (gns_le_pc_iff_of_mem_sloped hC h1 hlt hzs).mp (heq j hj).ge
    have hle2 := (pc_le_gns_iff_of_mem_sloped hC h1 hlt hzs).mp (heq j hj).le
    have heq_a : (a j : ℝ) =
        (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 := by
      rcases hle2 with hr | hge
      · exfalso; linarith [(mem_slopedInterval_iff.mp hzs).1]
      · exact le_antisymm hle1 hge
    exact ⟨by linarith [(mem_slopedInterval_iff.mp hzs).1], heq_a⟩

/-- **GNS strictly dominates PC**: GNS strictly dominates PC on `[0, 1]^ι` iff for every `j ∉ C`
and `h ∈ [1, |C|)` with `a_j ∈ S_h`, either `ρ_h ≤ ρ₁ / 2` or `μ_h - λ + ρ_h - ρ₁ / 2 ≤ a_j`,
with at least one such witness satisfying `ρ_h ≤ ρ₁ / 2` or `μ_h - λ + ρ_h - ρ₁ / 2 < a_j`. -/
theorem general_domination_case3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) :
    ((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
        guRho a b C h ≤ guRho a b C 1 / 2 ∨
          (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 ≤
            (a j : ℝ)) ∧
      (∃ j ∉ C, ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h ∧
        (guRho a b C h ≤ guRho a b C 1 / 2 ∨
          (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 <
            (a j : ℝ)))) ↔
      CutStrictlyDominates (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
        (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  rw [cutStrictlyDominates_liftedCut_iff hC.nonempty
    (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
    (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
  constructor
  · rintro ⟨hall, j₀, hj₀, h₀, hh₀, hzs₀, hor₀⟩
    refine ⟨fun j hj ↦ ?_, j₀, hj₀, ?_⟩
    · by_cases hex : ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h
      · obtain ⟨h, hh, hzs⟩ := hex
        obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh
        exact (pc_le_gns_iff_of_mem_sloped hC h1 hlt hzs).mpr (hall j hj h hh hzs)
      · push Not at hex
        exact (pc_eq_gns_outside_sloped hC hex).le
    · obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh₀
      exact (pc_lt_gns_iff_of_mem_sloped hC h1 hlt hzs₀).mpr hor₀
  · rintro ⟨hle, j₀, hj₀, hlt₀⟩
    refine ⟨fun j hj h hh hzs ↦ ?_, ?_⟩
    · obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh
      exact (pc_le_gns_iff_of_mem_sloped hC h1 hlt hzs).mp (hle j hj)
    · have hex : ∃ h ∈ Finset.Ico 1 C.card, (a j₀ : ℝ) ∈ slopedInterval a b C h := by
        by_contra hno; push Not at hno
        linarith [pc_eq_gns_outside_sloped hC hno]
      obtain ⟨h₀, hh₀, hzs₀⟩ := hex
      obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hh₀
      exact ⟨j₀, hj₀, h₀, hh₀, hzs₀, (pc_lt_gns_iff_of_mem_sloped hC h1 hlt hzs₀).mp hlt₀⟩

/-- **Cut incomparability**: neither PC nor GNS dominates the other on `[0, 1]^ι` iff none of
the strict-domination or cut-equality conditions holds. -/
theorem general_domination_case4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) :
    (¬ ((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
          guRho a b C 1 / 2 < guRho a b C h ∧
            (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
              guRho a b C 1 / 2) ∧
        (∃ j ∉ C, ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h ∧
          (a j : ℝ) < (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
            guRho a b C 1 / 2)) ∧
      ¬ (∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
          guRho a b C 1 / 2 < guRho a b C h ∧
            (a j : ℝ) = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
              guRho a b C 1 / 2) ∧
      ¬ ((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
          guRho a b C h ≤ guRho a b C 1 / 2 ∨
            (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 ≤
              (a j : ℝ)) ∧
        (∃ j ∉ C, ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h ∧
          (guRho a b C h ≤ guRho a b C 1 / 2 ∨
            (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 <
              (a j : ℝ))))) ↔
      ¬ CutDominates (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
          (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) ∧
        ¬ CutDominates (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
          (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  have heq_iff := liftedCut_halfspace_eq_iff (C := C) hC.nonempty
    (α₁ := fun j ↦ pcLiftingFn a b C (a j : ℝ))
    (α₂ := fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
    (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
    (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
  rw [general_domination_case1 hC, general_domination_case2 hC, general_domination_case3 hC,
    ← heq_iff, and_self, cutDominates_iff, cutDominates_iff,
    cutStrictlyDominates_iff, cutStrictlyDominates_iff,
    ssubset_iff_subset_ne, ssubset_iff_subset_ne, ne_eq, ne_eq,
    eq_comm (a := unitCubeHalfspace (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
      ((C.card : ℝ) - 1))]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun h ↦ h1 ⟨h, h2⟩, fun h ↦ h3 ⟨h, h2⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun ⟨h, _⟩ ↦ h1 h, fun heq ↦ h1 heq.subset, fun ⟨h, _⟩ ↦ h2 h⟩

/-- **Complete four-way domination characterization**: packages all four equivalences relating
the sloped-interval conditions to PC/GNS `[0, 1]^ι` cut domination. -/
theorem general_domination_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℕ} {b : ℕ} {C : Finset ι} (hC : IsMinimalCover a b C) :
    (((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
          guRho a b C 1 / 2 < guRho a b C h ∧
            (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
              guRho a b C 1 / 2) ∧
        (∃ j ∉ C, ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h ∧
          (a j : ℝ) < (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
            guRho a b C 1 / 2)) ↔
        CutStrictlyDominates (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
          (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1) ((C.card : ℝ) - 1)) ∧
      ((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
          guRho a b C 1 / 2 < guRho a b C h ∧
            (a j : ℝ) = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
              guRho a b C 1 / 2) ↔
        (∀ j ∉ C, pcLiftingFn a b C (a j : ℝ) = gnsPaperLiftingFn a b C (a j : ℝ)) ∧
          unitCubeHalfspace (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
              ((C.card : ℝ) - 1) =
            unitCubeHalfspace (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
              ((C.card : ℝ) - 1)) ∧
      (((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
          guRho a b C h ≤ guRho a b C 1 / 2 ∨
            (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 ≤
              (a j : ℝ)) ∧
        (∃ j ∉ C, ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h ∧
          (guRho a b C h ≤ guRho a b C 1 / 2 ∨
            (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 <
              (a j : ℝ)))) ↔
        CutStrictlyDominates (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
          (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
          ((C.card : ℝ) - 1) ((C.card : ℝ) - 1)) ∧
      ((¬ ((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
            guRho a b C 1 / 2 < guRho a b C h ∧
              (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
                guRho a b C 1 / 2) ∧
          (∃ j ∉ C, ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h ∧
            (a j : ℝ) < (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
              guRho a b C 1 / 2)) ∧
        ¬ (∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
            guRho a b C 1 / 2 < guRho a b C h ∧
              (a j : ℝ) = (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h -
                guRho a b C 1 / 2) ∧
        ¬ ((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h →
            guRho a b C h ≤ guRho a b C 1 / 2 ∨
              (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 ≤
                (a j : ℝ)) ∧
          (∃ j ∉ C, ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a b C h ∧
            (guRho a b C h ≤ guRho a b C 1 / 2 ∨
              (prefixSum a C h : ℝ) - coverExcess a b C + guRho a b C h - guRho a b C 1 / 2 <
                (a j : ℝ))))) ↔
        ¬ CutDominates (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
            (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
            ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) ∧
          ¬ CutDominates (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a b C (a j : ℝ))
            (liftedCutCoeffs C fun j ↦ pcLiftingFn a b C (a j : ℝ))
            ((C.card : ℝ) - 1) ((C.card : ℝ) - 1)) :=
  ⟨general_domination_case1 hC, general_domination_case2 hC,
    general_domination_case3 hC, general_domination_case4 hC⟩

end GeneralDominationCriteria

section ExamplesAndCounterexample

private lemma example_cover_params {n : ℕ} (hn : 4 ≤ n) (a : Fin n → ℕ)
    (C : Finset (Fin n)) (hC_eq : C = Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < 4)
    (ha0 : a ⟨0, by omega⟩ = 16) (ha1 : a ⟨1, by omega⟩ = 14)
    (ha2 : a ⟨2, by omega⟩ = 13) (ha3 : a ⟨3, by omega⟩ = 9) :
    IsMinimalCover a 44 C ∧ C.card = 4 ∧
      prefixSum a C 1 = 16 ∧ prefixSum a C 2 = 30 ∧ prefixSum a C 3 = 43 ∧
      coverExcess a 44 C = 8 ∧ guRho a 44 C 1 = 6 ∧ guRho a 44 C 2 = 5 ∧ guRho a 44 C 3 = 1 := by
  subst hC_eq
  let e : Fin 4 ≃ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < 4) :=
    { toFun := fun k ↦ ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
      invFun := fun j ↦ ⟨j.1.1, (Finset.mem_filter.mp j.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let C := Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < 4)
  have hcard : C.card = 4 := by
    rw [← Fintype.card_coe C, Fintype.card_congr e.symm, Fintype.card_fin]
  have hsum_all : ∑ j ∈ C, a j = 52 := by
    rw [← Finset.sum_coe_sort C a,
      ← Fintype.sum_equiv e (fun k ↦ a (e k)) (fun j : C ↦ a j) (fun _ ↦ rfl),
      Fin.sum_univ_four]
    change a ⟨0, by omega⟩ + a ⟨1, by omega⟩ + a ⟨2, by omega⟩ + a ⟨3, by omega⟩ = 52
    rw [ha0, ha1, ha2, ha3]
  have hCmin : IsMinimalCover a 44 C := by
    refine isMinimalCover_iff.mpr ⟨isCover_iff.mpr (by omega), fun i hi ↦ ?_⟩
    have hsplit := Finset.add_sum_erase C a hi
    have hi4 : (i : ℕ) < 4 := (Finset.mem_filter.mp hi).2
    have hi_ge : 9 ≤ a i := by
      rcases (by omega : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3) with h0 | h1 | h2 | h3
      · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, ha0]; omega
      · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, ha1]; omega
      · rw [show i = ⟨2, by omega⟩ from Fin.ext h2, ha2]; omega
      · rw [show i = ⟨3, by omega⟩ from Fin.ext h3, ha3]
    omega
  let c : Fin C.card ≃ C := (finCongr hcard).trans e
  have hc_val (k : Fin C.card) : a (c k) = ![16, 14, 13, 9] (Fin.cast hcard k) := by
    rcases (by omega : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 2 ∨ k.1 = 3) with h0 | h1 | h2 | h3
    · have hck : (c k : Fin n) = ⟨0, by omega⟩ := Fin.ext h0
      rw [hck, ha0, show Fin.cast hcard k = 0 from Fin.ext h0]; rfl
    · have hck : (c k : Fin n) = ⟨1, by omega⟩ := Fin.ext h1
      rw [hck, ha1, show Fin.cast hcard k = 1 from Fin.ext h1]; rfl
    · have hck : (c k : Fin n) = ⟨2, by omega⟩ := Fin.ext h2
      rw [hck, ha2, show Fin.cast hcard k = 2 from Fin.ext h2]; rfl
    · have hck : (c k : Fin n) = ⟨3, by omega⟩ := Fin.ext h3
      rw [hck, ha3, show Fin.cast hcard k = 3 from Fin.ext h3]; rfl
  have hc_anti : Antitone (fun k ↦ a (c k)) := fun k₁ k₂ hk ↦ by
    dsimp only; rw [hc_val k₁, hc_val k₂]
    have hk' : Fin.cast hcard k₁ ≤ Fin.cast hcard k₂ := hk
    generalize Fin.cast hcard k₁ = m₁ at hk' ⊢
    generalize Fin.cast hcard k₂ = m₂ at hk' ⊢
    fin_cases m₁ <;> fin_cases m₂ <;> revert hk' <;> decide
  have hsw0 : sortedWeights a C 0 = 16 := by
    have h := sortedWeights_eq_of_bij a C c hc_anti ⟨0, by omega⟩
    rw [hc_val] at h; exact h
  have hsw1 : sortedWeights a C 1 = 14 := by
    have h := sortedWeights_eq_of_bij a C c hc_anti ⟨1, by omega⟩
    rw [hc_val] at h; exact h
  have hsw2 : sortedWeights a C 2 = 13 := by
    have h := sortedWeights_eq_of_bij a C c hc_anti ⟨2, by omega⟩
    rw [hc_val] at h; exact h
  have hsw3 : sortedWeights a C 3 = 9 := by
    have h := sortedWeights_eq_of_bij a C c hc_anti ⟨3, by omega⟩
    rw [hc_val] at h; exact h
  have hμ1 : prefixSum a C 1 = 16 := by rw [prefixSum_succ, prefixSum_zero, zero_add, hsw0]
  have hμ2 : prefixSum a C 2 = 30 := by rw [prefixSum_succ, hμ1, hsw1]
  have hμ3 : prefixSum a C 3 = 43 := by rw [prefixSum_succ, hμ2, hsw2]
  have hlam : coverExcess a 44 C = 8 := by
    rw [coverExcess_def, prefixSum_card_eq_sum, hsum_all]; norm_num
  have hρ1 : guRho a 44 C 1 = 6 := by rw [guRho_def, hsw0, hsw1, hlam]; norm_num
  have hρ2 : guRho a 44 C 2 = 5 := by rw [guRho_def, hsw0, hsw2, hlam]; norm_num
  have hρ3 : guRho a 44 C 3 = 1 := by rw [guRho_def, hsw0, hsw3, hlam]; norm_num
  exact ⟨hCmin, hcard, hμ1, hμ2, hμ3, hlam, hρ1, hρ2, hρ3⟩

private lemma example_eval_sloped1 {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {C : Finset ι}
    (hC : IsMinimalCover a 44 C) (hcard : C.card = 4) (hμ1 : prefixSum a C 1 = 16)
    (hlam : coverExcess a 44 C = 8) (hρ1 : guRho a 44 C 1 = 6) {z : ℝ} (hz1 : 8 < z)
    (hz2 : z ≤ 14) :
    z ∈ slopedInterval a 44 C 1 ∧ pcLiftingFn a 44 C z = 1 / 2 ∧
      gnsPaperLiftingFn a 44 C z = 1 - (14 - z) / 6 := by
  have hz : z ∈ slopedInterval a 44 C 1 := by
    rw [mem_slopedInterval_iff, hμ1, hlam, hρ1]; norm_num; exact ⟨hz1, hz2⟩
  refine ⟨hz, ?_, ?_⟩
  · rw [pcLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by omega) hz]; norm_num
  · rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC le_rfl (by omega) hz, hμ1, hlam, hρ1]
    norm_num

private lemma example_eval_flat1 {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {C : Finset ι}
    (hC : IsMinimalCover a 44 C) (hcard : C.card = 4) (hμ1 : prefixSum a C 1 = 16)
    (hμ2 : prefixSum a C 2 = 30) (hlam : coverExcess a 44 C = 8) (hρ1 : guRho a 44 C 1 = 6)
    {z : ℝ} (hz1 : 14 < z) (hz2 : z ≤ 22) :
    pcLiftingFn a 44 C z = 1 ∧ gnsPaperLiftingFn a 44 C z = 1 := by
  have hz : z ∈ flatInterval a 44 C 1 := by
    rw [mem_flatInterval_iff, hμ1, hμ2, hlam, hρ1]; norm_num; exact ⟨hz1, hz2⟩
  exact ⟨by simpa using pcLiftingFn_eq_of_mem_flatInterval hC (by omega) hz,
    by simpa using gnsPaperLiftingFn_eq_of_mem_flatInterval hC (by omega) hz⟩

private lemma example_eval_sloped2 {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {C : Finset ι}
    (hC : IsMinimalCover a 44 C) (hcard : C.card = 4) (hμ2 : prefixSum a C 2 = 30)
    (hlam : coverExcess a 44 C = 8) (hρ1 : guRho a 44 C 1 = 6) (hρ2 : guRho a 44 C 2 = 5)
    {z : ℝ} (hz1 : 22 < z) (hz2 : z ≤ 27) :
    pcLiftingFn a 44 C z = 3 / 2 ∧ gnsPaperLiftingFn a 44 C z = 2 - (27 - z) / 6 := by
  have hz : z ∈ slopedInterval a 44 C 2 := by
    rw [mem_slopedInterval_iff, hμ2, hlam, hρ2]; norm_num; exact ⟨hz1, hz2⟩
  refine ⟨by rw [pcLiftingFn_eq_of_mem_slopedInterval hC (by decide) (by omega) hz]; norm_num, ?_⟩
  rw [gnsPaperLiftingFn_eq_of_mem_slopedInterval hC (by decide) (by omega) hz,
    hμ2, hlam, hρ2, hρ1]
  norm_num

private lemma example_eval_sloped112 (a : Fin 7 → ℕ)
    (ha0 : a 0 = 16) (ha1 : a 1 = 14) (ha2 : a 2 = 13) (ha3 : a 3 = 9)
    (ha4_lo : 8 < (a 4 : ℝ)) (ha4_hi : (a 4 : ℝ) ≤ 14)
    (ha5_lo : 8 < (a 5 : ℝ)) (ha5_hi : (a 5 : ℝ) ≤ 14)
    (ha6_lo : 22 < (a 6 : ℝ)) (ha6_hi : (a 6 : ℝ) ≤ 27) :
    let C : Finset (Fin 7) := {0, 1, 2, 3}
    IsMinimalCover a 44 C ∧
      pcLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 5 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 6 : ℝ) = 3 / 2 ∧
      gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 - (14 - (a 4 : ℝ)) / 6 ∧
      gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 1 - (14 - (a 5 : ℝ)) / 6 ∧
      gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 2 - (27 - (a 6 : ℝ)) / 6 := by
  intro C
  obtain ⟨hC, hcard, hμ1, hμ2, _, hlam, hρ1, hρ2, _⟩ :=
    example_cover_params (by omega : 4 ≤ 7) a C (by decide) ha0 ha1 ha2 ha3
  obtain ⟨_, hpc4, hgns4⟩ := example_eval_sloped1 hC hcard hμ1 hlam hρ1 ha4_lo ha4_hi
  obtain ⟨_, hpc5, hgns5⟩ := example_eval_sloped1 hC hcard hμ1 hlam hρ1 ha5_lo ha5_hi
  obtain ⟨hpc6, hgns6⟩ := example_eval_sloped2 hC hcard hμ2 hlam hρ1 hρ2 ha6_lo ha6_hi
  exact ⟨hC, hpc4, hpc5, hpc6, hgns4, hgns5, hgns6⟩

/-- **Counterexample to strict sloped-weight domination criterion**: on `Fin 6` with
`a = ![16, 14, 13, 9, 11, 12]`, `b = 44`, and `C = {0, 1, 2, 3}`, all standing hypotheses hold
(`0 < a_j ≤ 44`, `IsMinimalCover a 44 C`, `ρ₁ ≤ μ₁ - λ`, sloped set nonempty), all three naive
strict/equality/lower-bound sloped-weight criteria fail because `a 4 = 11` lies at the midpoint
of `S_1`, yet GNS strictly dominates PC (`gns(11) = 1/2 = pc(11)` and
`gns(12) = 2/3 > 1/2 = pc(12)`). -/
theorem general_domination_case3_counterexample :
    let a : Fin 6 → ℕ := ![16, 14, 13, 9, 11, 12]
    let C : Finset (Fin 6) := {0, 1, 2, 3}
    (∀ j, 0 < a j ∧ a j ≤ 44) ∧
      IsMinimalCover a 44 C ∧
      guRho a 44 C 1 ≤ (prefixSum a C 1 : ℝ) - coverExcess a 44 C ∧
      ({j : Fin 6 |
        j ∉ C ∧ ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a 44 C h} :
          Set (Fin 6)).Nonempty ∧
      ¬ ((∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a 44 C h →
            guRho a 44 C 1 / 2 < guRho a 44 C h ∧
              (a j : ℝ) ≤ (prefixSum a C h : ℝ) - coverExcess a 44 C + guRho a 44 C h -
                guRho a 44 C 1 / 2) ∧
          (∃ j ∉ C, ∃ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a 44 C h ∧
            (a j : ℝ) < (prefixSum a C h : ℝ) - coverExcess a 44 C + guRho a 44 C h -
              guRho a 44 C 1 / 2)) ∧
      ¬ (∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a 44 C h →
          guRho a 44 C 1 / 2 < guRho a 44 C h ∧
            (a j : ℝ) = (prefixSum a C h : ℝ) - coverExcess a 44 C + guRho a 44 C h -
              guRho a 44 C 1 / 2) ∧
      ¬ (∀ j ∉ C, ∀ h ∈ Finset.Ico 1 C.card, (a j : ℝ) ∈ slopedInterval a 44 C h →
          guRho a 44 C h ≤ guRho a 44 C 1 / 2 ∨
            (guRho a 44 C 1 / 2 < guRho a 44 C h ∧
              (prefixSum a C h : ℝ) - coverExcess a 44 C + guRho a 44 C h -
                guRho a 44 C 1 / 2 < (a j : ℝ))) ∧
      CutStrictlyDominates (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
        (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  intro a C
  obtain ⟨hC, hcard, hμ1, _, _, hlam, hρ1, _, _⟩ :=
    example_cover_params (by omega : 4 ≤ 6) a C (by decide) rfl rfl rfl rfl
  obtain ⟨hs4, hpc4, hgns4⟩ := example_eval_sloped1 hC hcard hμ1 hlam hρ1
    (z := (a 4 : ℝ)) (by norm_num [a]) (by norm_num [a])
  obtain ⟨hs5, hpc5, hgns5⟩ := example_eval_sloped1 hC hcard hμ1 hlam hρ1
    (z := (a 5 : ℝ)) (by norm_num [a]) (by norm_num [a])
  have hgns4' : gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 := by rw [hgns4]; norm_num [a]
  have hgns5' : gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 2 / 3 := by rw [hgns5]; norm_num [a]
  have h4nC : (4 : Fin 6) ∉ C := by decide
  have h5nC : (5 : Fin 6) ∉ C := by decide
  have h1mem : (1 : ℕ) ∈ Finset.Ico 1 C.card := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hdom : CutStrictlyDominates
      (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
      (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
      ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
    rw [cutStrictlyDominates_liftedCut_iff hC.nonempty
      (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
      (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
    refine ⟨fun j hj ↦ ?_, 5, h5nC, by rw [hpc5, hgns5']; norm_num⟩
    rcases (by decide : ∀ j ∉ ({0, 1, 2, 3} : Finset (Fin 6)), j = 4 ∨ j = 5) j hj with
      rfl | rfl
    · rw [hpc4, hgns4']
    · rw [hpc5, hgns5']; norm_num
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [a], hC, by rw [hρ1, hμ1, hlam]; norm_num,
    ⟨4, h4nC, 1, h1mem, hs4⟩, ?_, ?_, ?_, hdom⟩
  · rintro ⟨halle, _⟩
    have := (halle 5 h5nC 1 h1mem hs5).2
    rw [hμ1, hlam, hρ1] at this; norm_num [a] at this
  · intro heq
    have := (heq 5 h5nC 1 h1mem hs5).2
    rw [hμ1, hlam, hρ1] at this; norm_num [a] at this
  · intro hlit
    rcases hlit 4 h4nC 1 h1mem hs4 with hle | ⟨_, hlt⟩
    · rw [hρ1] at hle; norm_num at hle
    · rw [hμ1, hlam, hρ1] at hlt; norm_num [a] at hlt

/-- **PC-strict-domination worked instance**: `a = ![16, 14, 13, 9, 9, 10, 23]`, `b = 44`,
`C = {0, 1, 2, 3}` yields GNS coefficients `(1 / 6, 1 / 3, 4 / 3)` and PC coefficients
`(1 / 2, 1 / 2, 3 / 2)`, so PC strictly dominates GNS. -/
theorem example_comparison_case1 :
    let a : Fin 7 → ℕ := ![16, 14, 13, 9, 9, 10, 23]
    let C : Finset (Fin 7) := {0, 1, 2, 3}
    IsMinimalCover a 44 C ∧
      gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 / 6 ∧
      gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 1 / 3 ∧
      gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 4 / 3 ∧
      pcLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 5 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 6 : ℝ) = 3 / 2 ∧
      CutStrictlyDominates (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
        (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  intro a C
  obtain ⟨hC, hpc4, hpc5, hpc6, hgns4, hgns5, hgns6⟩ :=
    example_eval_sloped112 a rfl rfl rfl rfl (by norm_num [a]) (by norm_num [a])
      (by norm_num [a]) (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
  have hgns4' : gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 / 6 := by rw [hgns4]; norm_num [a]
  have hgns5' : gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 1 / 3 := by rw [hgns5]; norm_num [a]
  have hgns6' : gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 4 / 3 := by rw [hgns6]; norm_num [a]
  refine ⟨hC, hgns4', hgns5', hgns6', hpc4, hpc5, hpc6, ?_⟩
  rw [cutStrictlyDominates_liftedCut_iff hC.nonempty
    (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
    (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
  refine ⟨fun j hj ↦ ?_, 4, by decide, by rw [hgns4', hpc4]; norm_num⟩
  rcases (by decide : ∀ j ∉ ({0, 1, 2, 3} : Finset (Fin 7)), j = 4 ∨ j = 5 ∨ j = 6) j hj with
    rfl | rfl | rfl
  · rw [hgns4', hpc4]; norm_num
  · rw [hgns5', hpc5]; norm_num
  · rw [hgns6', hpc6]; norm_num

/-- **Equal-cuts worked instance**: `a = ![16, 14, 13, 9, 11, 17, 24]`, `b = 44`,
`C = {0, 1, 2, 3}` yields identical coefficients `(1 / 2, 1, 3 / 2)` and identical `[0, 1]^7`
halfspaces for GNS and PC. -/
theorem example_comparison_case2 :
    let a : Fin 7 → ℕ := ![16, 14, 13, 9, 11, 17, 24]
    let C : Finset (Fin 7) := {0, 1, 2, 3}
    IsMinimalCover a 44 C ∧
      gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 ∧
      gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 1 ∧
      gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 3 / 2 ∧
      pcLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 5 : ℝ) = 1 ∧
      pcLiftingFn a 44 C (a 6 : ℝ) = 3 / 2 ∧
      unitCubeHalfspace (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
          ((C.card : ℝ) - 1) =
        unitCubeHalfspace (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
          ((C.card : ℝ) - 1) := by
  intro a C
  obtain ⟨hC, hcard, hμ1, hμ2, _, hlam, hρ1, hρ2, _⟩ :=
    example_cover_params (by omega : 4 ≤ 7) a C (by decide) rfl rfl rfl rfl
  obtain ⟨_, hpc4, hgns4⟩ := example_eval_sloped1 hC hcard hμ1 hlam hρ1
    (z := (a 4 : ℝ)) (by norm_num [a]) (by norm_num [a])
  obtain ⟨hpc5, hgns5⟩ := example_eval_flat1 hC hcard hμ1 hμ2 hlam hρ1
    (z := (a 5 : ℝ)) (by norm_num [a]) (by norm_num [a])
  obtain ⟨hpc6, hgns6⟩ := example_eval_sloped2 hC hcard hμ2 hlam hρ1 hρ2
    (z := (a 6 : ℝ)) (by norm_num [a]) (by norm_num [a])
  have hgns4' : gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 := by rw [hgns4]; norm_num [a]
  have hgns6' : gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 3 / 2 := by rw [hgns6]; norm_num [a]
  refine ⟨hC, hgns4', hgns5, hgns6', hpc4, hpc5, hpc6, ?_⟩
  rw [liftedCut_halfspace_eq_iff hC.nonempty
    (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
    (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
  intro j hj
  rcases (by decide : ∀ j ∉ ({0, 1, 2, 3} : Finset (Fin 7)), j = 4 ∨ j = 5 ∨ j = 6) j hj with
    rfl | rfl | rfl
  · rw [hpc4, hgns4']
  · rw [hpc5, hgns5]
  · rw [hpc6, hgns6']

/-- **GNS-strict-domination worked instance**: `a = ![16, 14, 13, 9, 12, 13, 26]`, `b = 44`,
`C = {0, 1, 2, 3}` yields GNS coefficients `(2 / 3, 5 / 6, 11 / 6)` and PC coefficients
`(1 / 2, 1 / 2, 3 / 2)`, so GNS strictly dominates PC. -/
theorem example_comparison_case3 :
    let a : Fin 7 → ℕ := ![16, 14, 13, 9, 12, 13, 26]
    let C : Finset (Fin 7) := {0, 1, 2, 3}
    IsMinimalCover a 44 C ∧
      gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 2 / 3 ∧
      gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 5 / 6 ∧
      gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 11 / 6 ∧
      pcLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 5 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 6 : ℝ) = 3 / 2 ∧
      CutStrictlyDominates (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
        (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
        ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  intro a C
  obtain ⟨hC, hpc4, hpc5, hpc6, hgns4, hgns5, hgns6⟩ :=
    example_eval_sloped112 a rfl rfl rfl rfl (by norm_num [a]) (by norm_num [a])
      (by norm_num [a]) (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
  have hgns4' : gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 2 / 3 := by rw [hgns4]; norm_num [a]
  have hgns5' : gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 5 / 6 := by rw [hgns5]; norm_num [a]
  have hgns6' : gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 11 / 6 := by rw [hgns6]; norm_num [a]
  refine ⟨hC, hgns4', hgns5', hgns6', hpc4, hpc5, hpc6, ?_⟩
  rw [cutStrictlyDominates_liftedCut_iff hC.nonempty
    (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))
    (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
  refine ⟨fun j hj ↦ ?_, 4, by decide, by rw [hpc4, hgns4']; norm_num⟩
  rcases (by decide : ∀ j ∉ ({0, 1, 2, 3} : Finset (Fin 7)), j = 4 ∨ j = 5 ∨ j = 6) j hj with
    rfl | rfl | rfl
  · rw [hpc4, hgns4']; norm_num
  · rw [hpc5, hgns5']; norm_num
  · rw [hpc6, hgns6']; norm_num

/-- **Incomparable-cuts worked instance**: `a = ![16, 14, 13, 9, 9, 13, 24]`, `b = 44`,
`C = {0, 1, 2, 3}` yields GNS coefficients `(1 / 6, 5 / 6, 3 / 2)` and PC coefficients
`(1 / 2, 1 / 2, 3 / 2)`, so neither cut dominates the other. -/
theorem example_comparison_case4 :
    let a : Fin 7 → ℕ := ![16, 14, 13, 9, 9, 13, 24]
    let C : Finset (Fin 7) := {0, 1, 2, 3}
    IsMinimalCover a 44 C ∧
      gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 / 6 ∧
      gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 5 / 6 ∧
      gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 3 / 2 ∧
      pcLiftingFn a 44 C (a 4 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 5 : ℝ) = 1 / 2 ∧
      pcLiftingFn a 44 C (a 6 : ℝ) = 3 / 2 ∧
      ¬ CutDominates (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
          (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
          ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) ∧
      ¬ CutDominates (liftedCutCoeffs C fun j ↦ gnsPaperLiftingFn a 44 C (a j : ℝ))
          (liftedCutCoeffs C fun j ↦ pcLiftingFn a 44 C (a j : ℝ))
          ((C.card : ℝ) - 1) ((C.card : ℝ) - 1) := by
  intro a C
  obtain ⟨hC, hpc4, hpc5, hpc6, hgns4, hgns5, hgns6⟩ :=
    example_eval_sloped112 a rfl rfl rfl rfl (by norm_num [a]) (by norm_num [a])
      (by norm_num [a]) (by norm_num [a]) (by norm_num [a]) (by norm_num [a])
  have hgns4' : gnsPaperLiftingFn a 44 C (a 4 : ℝ) = 1 / 6 := by rw [hgns4]; norm_num [a]
  have hgns5' : gnsPaperLiftingFn a 44 C (a 5 : ℝ) = 5 / 6 := by rw [hgns5]; norm_num [a]
  have hgns6' : gnsPaperLiftingFn a 44 C (a 6 : ℝ) = 3 / 2 := by rw [hgns6]; norm_num [a]
  refine ⟨hC, hgns4', hgns5', hgns6', hpc4, hpc5, hpc6, ?_, ?_⟩
  · rw [cutDominates_liftedCut_iff hC.nonempty
      (fun j _ ↦ pcLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
    push Not
    exact ⟨5, by decide, by rw [hpc5, hgns5']; norm_num⟩
  · rw [cutDominates_liftedCut_iff hC.nonempty
      (fun j _ ↦ gnsPaperLiftingFn_mem_Icc hC (Nat.cast_nonneg _))]
    push Not
    exact ⟨4, by decide, by rw [hgns4', hpc4]; norm_num⟩

end ExamplesAndCounterexample

end Papers.arxiv_2401_13773

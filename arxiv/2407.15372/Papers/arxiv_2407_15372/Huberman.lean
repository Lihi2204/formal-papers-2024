module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsófia Dornai, Miklós Pintér, "TU-games
   with utilities: the prenucleolus and its characterization set", arXiv:2407.15372 (v1),
   https://arxiv.org/abs/2407.15372. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15372.Essential

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Generalized Huberman Characterization Theorems

This module completes the formalization of Section 8 (`\label{sec:essential}`) of Dornai and
Pintér (`arXiv:2407.15372v1`):

- Parametric Huberman iteration equivalence (`uHuberman_eq_iterSet_of_subset`,
  `uHuberman_eq_iterSet_on`, and `uHuberman_eq_iterSet` for `\label{th:u-Huberman}` and
  `\label{rem:szukmag}`): for a `u`-balanced game `v` on `[Nonempty N]` with balanced `𝒜*`,
  restricting each LP step `X_k` to `ℰ_X^u \ ⋃_{r=1}^{k-1} W_r` (when `lexiSet 𝒜 v u 1 ⊆ X`)
  yields the exact same sequence `X_k = Y_k` for all `k ≥ 1`.
- Characterization set invariance (`uPrenucleolus_eq_of_essential_subset`,
  `uPrenucleolus_uEssentialCoalitionsOn_eq`, `uPrenucleolus_uEssentialCoalitions_eq`, and
  `uPrenucleolus_eq_of_eqOn_uEssentialCoalitions`): computing the `u`-prenucleolus on `ℰ_v^u`
  (or any balanced `𝒮` with `ℰ_X^u ⊆ 𝒮 ⊆ 𝒜*`) gives the exact same `uPrenucleolus`.
- Classical specialization (`prenucleolus_eq_nucleolus_of_balanced`, `huberman_prenucleolus_eq`,
  `huberman_nucleolus_eq`, and `nucleolus_eq_of_eqOn_essentialCoalitions` for
  `\label{th:Huberman}`): for balanced classical TU-games, `prenucleolus = nucleolus` and
  the classical essential coalitions `ℰ_v` form a characterization set.
- Sharpness counterexample (`exists_counterexample_section8_unbalanced_nontrivialCoalitions`):
  showing that `IsBalancedSystem 𝒜*` cannot be omitted in Section 8 even when `uCore 𝒜 v u`
  is nonempty and `u = idUtility`.

## Main declarations

- `Papers.«arxiv-2407.15372».uEssentialIterSet`.
- `Papers.«arxiv-2407.15372».uHuberman_eq_iterSet_of_subset`,
  `Papers.«arxiv-2407.15372».uHuberman_eq_iterSet_on`,
  `Papers.«arxiv-2407.15372».uHuberman_eq_iterSet`.
- `Papers.«arxiv-2407.15372».lexiSet_uEssentialCoalitionsOn_eq`,
  `Papers.«arxiv-2407.15372».uPrenucleolus_eq_of_essential_subset`,
  `Papers.«arxiv-2407.15372».uPrenucleolus_uEssentialCoalitionsOn_eq`,
  `Papers.«arxiv-2407.15372».uPrenucleolus_uEssentialCoalitions_eq`,
  `Papers.«arxiv-2407.15372».uPrenucleolus_eq_of_eqOn_uEssentialCoalitions`.
- `Papers.«arxiv-2407.15372».prenucleolus_eq_nucleolus_of_balanced`,
  `Papers.«arxiv-2407.15372».huberman_prenucleolus_eq`,
  `Papers.«arxiv-2407.15372».huberman_nucleolus_eq`,
  `Papers.«arxiv-2407.15372».nucleolus_eq_of_eqOn_essentialCoalitions`.
- `Papers.«arxiv-2407.15372».exists_counterexample_section8_unbalanced_nontrivialCoalitions`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.15372v1`), Section 8
(`\label{sec:essential}`), lines 696–700 (`\label{th:Huberman}`) and lines 1079–1125
(`\label{th:u-Huberman}`).

Note: In `main.tex:1081` (`\label{th:u-Huberman}`), the paper assumes only that `v` is
`u`-balanced, without explicitly assuming `IsBalancedSystem (nontrivialCoalitions 𝒜)`. When
`𝒜*` is not balanced, `uCore 𝒜 v u` can still be nonempty while `t_1, ..., t_k` do not exist
and `uPrenucleolus 𝒜 v u = ∅` (`exists_counterexample_section8_unbalanced_nontrivialCoalitions`).
The formalization supplies the sharp hypothesis `IsBalancedSystem (nontrivialCoalitions 𝒜)`.
-/

public section

namespace Papers.arxiv_2407_15372

open scoped BigOperators

section GeneralizedHuberman

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Restricted Huberman iteration set `Y_k` (`\label{th:u-Huberman}`): `Y_0 = I*(v)`,
`Y_1 = X(ℰ, t_1)`, and for `k ≥ 2`, `Y_k = {x ∈ X_{k-1} | ∀ S ∈ ℰ \ ⋃_{r=1}^{k-1} W_r,
u_S(e_v(S, x)) ≤ t_k}`. -/
noncomputable def uEssentialIterSet (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (ℰ : Finset (Finset N)) : ℕ → Set (N → ℝ)
  | 0 => preimputations v
  | 1 => sublevelSet v u ℰ (lexiOptVal 𝒜 v u 1)
  | k + 2 =>
      {x ∈ lexiSet 𝒜 v u (k + 1) |
        ∀ S ∈ ℰ \ lexiCumFixed 𝒜 v u (k + 1), uExcess v u S x ≤ lexiOptVal 𝒜 v u (k + 2)}

@[simp]
theorem uEssentialIterSet_zero (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (ℰ : Finset (Finset N)) :
    uEssentialIterSet 𝒜 v u ℰ 0 = preimputations v := by
  rfl

@[simp]
theorem uEssentialIterSet_one (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (ℰ : Finset (Finset N)) :
    uEssentialIterSet 𝒜 v u ℰ 1 = sublevelSet v u ℰ (lexiOptVal 𝒜 v u 1) := by
  rfl

@[simp]
theorem uEssentialIterSet_succ_succ (𝒜 : Finset (Finset N)) (v : Finset N → ℝ)
    (u : Finset N → ℝ → ℝ) (ℰ : Finset (Finset N)) (k : ℕ) :
    uEssentialIterSet 𝒜 v u ℰ (k + 2) =
      {x ∈ lexiSet 𝒜 v u (k + 1) |
        ∀ S ∈ ℰ \ lexiCumFixed 𝒜 v u (k + 1), uExcess v u S x ≤ lexiOptVal 𝒜 v u (k + 2)} := by
  rfl

/-- Generalized Huberman iteration equality for any intermediate subsystem `𝒮` with
`ℰ_X^u ⊆ 𝒮 ⊆ 𝒜*` (covering `𝒮 = ℰ_X^u` for `\label{th:u-Huberman}` as well as supersets
`𝒮 = ℰ_{v₁}^u ∪ ℰ_{v₂}^u`). -/
theorem uHuberman_eq_iterSet_of_subset [Nonempty N] {𝒜 𝒮 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u)
    (hXsub : lexiSet 𝒜 v u 1 ⊆ X) (hℰsub : uEssentialCoalitionsOn 𝒜 v u X ⊆ 𝒮)
    (h𝒮sub : 𝒮 ⊆ nontrivialCoalitions 𝒜) (k : ℕ) :
    lexiSet 𝒜 v u k = uEssentialIterSet 𝒜 v u 𝒮 k := by
  let ℰ := uEssentialCoalitionsOn 𝒜 v u X
  rcases k with _ | _ | m
  · simp [lexiSet_zero]
  · rw [show (0 + 1 : ℕ) = 1 from rfl, uEssentialIterSet_one,
      lexiSet_one_eq_sublevelSet hu hbal]
    refine Set.Subset.antisymm (sublevelSet_antitone_coalitions v u h𝒮sub _) ?_
    exact (sublevelSet_t1_eq_on hu hbal hubal hXsub).symm ▸
      sublevelSet_antitone_coalitions v u hℰsub (lexiOptVal 𝒜 v u 1)
  · rw [show m + 1 + 1 = m + 2 from rfl, uEssentialIterSet_succ_succ]
    by_cases hrem : lexiRem 𝒜 v u (m + 1) = ∅
    · rw [lexiSet_succ_eq_of_empty_rem hrem]
      have hsub_cum : nontrivialCoalitions 𝒜 ⊆ lexiCumFixed 𝒜 v u (m + 1) := by
        intro S hS
        by_contra hnot
        have hmem : S ∈ lexiRem 𝒜 v u (m + 1) := mem_lexiRem_iff.mpr ⟨hS, hnot⟩
        rw [hrem] at hmem
        exact Finset.notMem_empty S hmem
      have hsdiff_empty : 𝒮 \ lexiCumFixed 𝒜 v u (m + 1) = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        exact h𝒮sub.trans hsub_cum
      ext x
      simp [hsdiff_empty]
    · have hremne : (lexiRem 𝒜 v u (m + 1)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hrem
      have hmin := hasMinMaxUExcess_lexiStep hu hbal (m + 1) hremne
      obtain ⟨hXeq, _, _⟩ := lexiSet_succ_eq_of_hasMinMax hremne hmin
      rw [hXeq]
      refine Set.Subset.antisymm ?_ ?_
      · rintro x ⟨hx, hle⟩
        refine ⟨hx, fun S hS ↦ ?_⟩
        obtain ⟨hS𝒮, hSnot⟩ := Finset.mem_sdiff.mp hS
        exact hle S (mem_lexiRem_iff.mpr ⟨h𝒮sub hS𝒮, hSnot⟩)
      · rintro y ⟨hy, hy_le⟩
        refine ⟨hy, fun S hSrem ↦ ?_⟩
        by_contra hgt
        rw [not_le] at hgt
        obtain ⟨hSA, hSnotCum⟩ := mem_lexiRem_iff.mp hSrem
        have hSnotEss : S ∉ ℰ := fun hmem ↦
          hgt.not_ge (hy_le S (Finset.mem_sdiff.mpr ⟨hℰsub hmem, hSnotCum⟩))
        have hy_one : y ∈ lexiSet 𝒜 v u 1 := lexiSet_antitone 𝒜 v u (Nat.le_add_left 1 m) hy
        have hyX : y ∈ X := hXsub hy_one
        have hyCore : y ∈ uCore 𝒜 v u :=
          lexiSet_one_subset_uCore_of_isUBalanced hu hbal hubal hy_one
        obtain ⟨ℬ, hℬ_feas, hℬ_ess, hℬ_sum⟩ := lemma_rest1_on hSA hSnotEss hyX
        have hS_diff : S ∈ nontrivialCoalitions 𝒜 \ lexiCumFixed 𝒜 v u (m + 2 - 1) := by
          rw [show m + 2 - 1 = m + 1 from rfl]
          exact Finset.mem_sdiff.mpr ⟨hSA, hSnotCum⟩
        obtain ⟨TStar, hTStar, hTStar_not⟩ :=
          lemma_rest2 hu hbal (by omega : 1 ≤ m + 2) hS_diff hℬ_feas
        rw [show m + 2 - 1 = m + 1 from rfl] at hTStar_not
        have hRest_nonpos : ∑ T ∈ ℬ.parts.erase TStar, uExcess v u T y ≤ 0 := by
          refine Finset.sum_nonpos fun T hT ↦ ?_
          have hTA : T ∈ nontrivialCoalitions 𝒜 :=
            (mem_feasiblePartitions_iff.mp hℬ_feas).2 T (Finset.mem_of_mem_erase hT)
          exact (mem_uCore_iff.mp hyCore).2 T hTA
        have hSum_le : ∑ T ∈ ℬ.parts, uExcess v u T y ≤ uExcess v u TStar y := by
          rw [← Finset.add_sum_erase ℬ.parts (fun T ↦ uExcess v u T y) hTStar]
          linarith
        have hTStar_le : uExcess v u TStar y ≤ lexiOptVal 𝒜 v u (m + 2) :=
          hy_le TStar (Finset.mem_sdiff.mpr ⟨hℰsub (hℬ_ess TStar hTStar), hTStar_not⟩)
        linarith

/-- **Generalized Huberman's Theorem (`\label{th:u-Huberman}`, parametric `X ⊇ X_1`)**: for a
`u`-balanced game `v` on `[Nonempty N]` with balanced `𝒜*` and `lexiSet 𝒜 v u 1 ⊆ X`,
`lexiSet 𝒜 v u k = uEssentialIterSet 𝒜 v u (uEssentialCoalitionsOn 𝒜 v u X) k` for all `k`. -/
theorem uHuberman_eq_iterSet_on [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u)
    (hXsub : lexiSet 𝒜 v u 1 ⊆ X) (k : ℕ) :
    lexiSet 𝒜 v u k = uEssentialIterSet 𝒜 v u (uEssentialCoalitionsOn 𝒜 v u X) k :=
  uHuberman_eq_iterSet_of_subset hu hbal hubal hXsub Finset.Subset.rfl
    (uEssentialCoalitionsOn_subset 𝒜 v u X) k

/-- Original **Generalized Huberman's Theorem (`\label{th:u-Huberman}`)** on `uEssentialCoalitions`:
under `[Nonempty N]`, balanced `𝒜*`, and `IsUBalanced 𝒜 v u`,
`lexiSet 𝒜 v u k = uEssentialIterSet 𝒜 v u (uEssentialCoalitions 𝒜 v u) k` for all `k`. -/
theorem uHuberman_eq_iterSet [Nonempty N] {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u) (k : ℕ) :
    lexiSet 𝒜 v u k = uEssentialIterSet 𝒜 v u (uEssentialCoalitions 𝒜 v u) k := by
  rw [← uEssentialCoalitionsOn_uCore]
  exact uHuberman_eq_iterSet_on hu hbal hubal
    (lexiSet_one_subset_uCore_of_isUBalanced hu hbal hubal) k

private lemma fixedCoalitionsAt_eq_inter_of_subset {𝒜 𝒜' : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} {Y : Set (N → ℝ)}
    (hsub : nontrivialCoalitions 𝒜' ⊆ nontrivialCoalitions 𝒜) :
    fixedCoalitionsAt 𝒜' v u Y = nontrivialCoalitions 𝒜' ∩ fixedCoalitionsAt 𝒜 v u Y := by
  ext S
  simp only [mem_fixedCoalitionsAt_iff, Finset.mem_inter]
  exact ⟨fun ⟨hS', hc⟩ ↦ ⟨hS', hsub hS', hc⟩, fun ⟨hS', _, hc⟩ ↦ ⟨hS', hc⟩⟩

private lemma isBalancedSystem_union {𝒮₁ 𝒮₂ : Finset (Finset N)}
    (h₁ : IsBalancedSystem 𝒮₁) (h₂ : IsBalancedSystem 𝒮₂) :
    IsBalancedSystem (𝒮₁ ∪ 𝒮₂) := by
  obtain ⟨lam, hlam⟩ := isBalancedSystem_iff.mp h₁
  obtain ⟨hlam_pos, hlam_sum⟩ := isBalancingWeights_iff.mp hlam
  obtain ⟨μ, hμ⟩ := isBalancedSystem_iff.mp h₂
  obtain ⟨hμ_pos, hμ_sum⟩ := isBalancingWeights_iff.mp hμ
  let w : Finset N → ℝ :=
    fun S ↦ (if S ∈ 𝒮₁ then lam S / 2 else 0) + (if S ∈ 𝒮₂ then μ S / 2 else 0)
  refine isBalancedSystem_iff.mpr ⟨w, isBalancingWeights_iff.mpr ⟨fun S hS ↦ ?_, ?_⟩⟩
  · dsimp only [w]
    rcases Finset.mem_union.mp hS with hS₁ | hS₂
    · have hp : 0 < lam S / 2 := half_pos (hlam_pos S hS₁)
      by_cases hS₂ : S ∈ 𝒮₂
      · have hp2 : 0 < μ S / 2 := half_pos (hμ_pos S hS₂)
        simp only [hS₁, hS₂, ↓reduceIte]
        linarith
      · simp only [hS₁, hS₂, ↓reduceIte, add_zero]
        exact hp
    · have hp2 : 0 < μ S / 2 := half_pos (hμ_pos S hS₂)
      by_cases hS₁ : S ∈ 𝒮₁
      · have hp : 0 < lam S / 2 := half_pos (hlam_pos S hS₁)
        simp only [hS₁, hS₂, ↓reduceIte]
        linarith
      · simp only [hS₁, hS₂, ↓reduceIte, zero_add]
        exact hp2
  · have h1 : ∑ S ∈ 𝒮₁ ∪ 𝒮₂, (if S ∈ 𝒮₁ then lam S / 2 else 0) • charVec S =
        (1 / 2 : ℝ) • charVec Finset.univ := by
      have hfilt : (𝒮₁ ∪ 𝒮₂).filter (· ∈ 𝒮₁) = 𝒮₁ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]
        exact fun h ↦ Or.inl h
      calc ∑ S ∈ 𝒮₁ ∪ 𝒮₂, (if S ∈ 𝒮₁ then lam S / 2 else 0) • charVec S
          = ∑ S ∈ 𝒮₁ ∪ 𝒮₂, (if S ∈ 𝒮₁ then (lam S / 2) • charVec S else 0) := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              split_ifs with h <;> simp
        _ = ∑ S ∈ (𝒮₁ ∪ 𝒮₂).filter (· ∈ 𝒮₁), (lam S / 2) • charVec S := by
              rw [Finset.sum_filter]
        _ = ∑ S ∈ 𝒮₁, ((1 / 2 : ℝ) * lam S) • charVec S := by
              rw [hfilt]
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              ring_nf
        _ = (1 / 2 : ℝ) • ∑ S ∈ 𝒮₁, lam S • charVec S := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun S _ ↦ (smul_smul _ _ _).symm
        _ = (1 / 2 : ℝ) • charVec Finset.univ := by rw [hlam_sum]
    have h2 : ∑ S ∈ 𝒮₁ ∪ 𝒮₂, (if S ∈ 𝒮₂ then μ S / 2 else 0) • charVec S =
        (1 / 2 : ℝ) • charVec Finset.univ := by
      have hfilt : (𝒮₁ ∪ 𝒮₂).filter (· ∈ 𝒮₂) = 𝒮₂ := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]
        exact fun h ↦ Or.inr h
      calc ∑ S ∈ 𝒮₁ ∪ 𝒮₂, (if S ∈ 𝒮₂ then μ S / 2 else 0) • charVec S
          = ∑ S ∈ 𝒮₁ ∪ 𝒮₂, (if S ∈ 𝒮₂ then (μ S / 2) • charVec S else 0) := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              split_ifs with h <;> simp
        _ = ∑ S ∈ (𝒮₁ ∪ 𝒮₂).filter (· ∈ 𝒮₂), (μ S / 2) • charVec S := by
              rw [Finset.sum_filter]
        _ = ∑ S ∈ 𝒮₂, ((1 / 2 : ℝ) * μ S) • charVec S := by
              rw [hfilt]
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              ring_nf
        _ = (1 / 2 : ℝ) • ∑ S ∈ 𝒮₂, μ S • charVec S := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun S _ ↦ (smul_smul _ _ _).symm
        _ = (1 / 2 : ℝ) • charVec Finset.univ := by rw [hμ_sum]
    calc ∑ S ∈ 𝒮₁ ∪ 𝒮₂, w S • charVec S
        = ∑ S ∈ 𝒮₁ ∪ 𝒮₂, ((if S ∈ 𝒮₁ then lam S / 2 else 0) • charVec S +
            (if S ∈ 𝒮₂ then μ S / 2 else 0) • charVec S) := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            dsimp only [w]
            rw [add_smul]
      _ = (∑ S ∈ 𝒮₁ ∪ 𝒮₂, (if S ∈ 𝒮₁ then lam S / 2 else 0) • charVec S) +
            ∑ S ∈ 𝒮₁ ∪ 𝒮₂, (if S ∈ 𝒮₂ then μ S / 2 else 0) • charVec S := Finset.sum_add_distrib
      _ = (1 / 2 : ℝ) • charVec Finset.univ + (1 / 2 : ℝ) • charVec Finset.univ := by rw [h1, h2]
      _ = charVec Finset.univ := by
            rw [← add_smul]
            norm_num

private lemma lexiSet_eq_of_essential_subset_aux [Nonempty N] {𝒜 𝒜' : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u)
    (hXsub : lexiSet 𝒜 v u 1 ⊆ X)
    (hℰsub : uEssentialCoalitionsOn 𝒜 v u X ⊆ nontrivialCoalitions 𝒜')
    (h𝒮sub : nontrivialCoalitions 𝒜' ⊆ nontrivialCoalitions 𝒜)
    (hbal' : IsBalancedSystem (nontrivialCoalitions 𝒜')) :
    ∀ k : ℕ,
      lexiSet 𝒜' v u k = lexiSet 𝒜 v u k ∧
        lexiCumFixed 𝒜' v u k = nontrivialCoalitions 𝒜' ∩ lexiCumFixed 𝒜 v u k := by
  let ℰ := uEssentialCoalitionsOn 𝒜 v u X
  let 𝒮 := nontrivialCoalitions 𝒜'
  have hu' : IsUtilityFn 𝒜' u := hu.of_nontrivial_subset h𝒮sub
  have h𝒜ne : (nontrivialCoalitions 𝒜).Nonempty := isBalancedSystem_nonempty hbal
  have h𝒜'ne : 𝒮.Nonempty := isBalancedSystem_nonempty hbal'
  intro k
  induction k with
  | zero =>
      simp [lexiSet_zero, lexiCumFixed_zero]
  | succ k ih =>
      rcases k with _ | m
      · have hrem0 : (lexiRem 𝒜 v u 0).Nonempty := by simpa [lexiRem_zero] using h𝒜ne
        have hrem0' : (lexiRem 𝒜' v u 0).Nonempty := by simpa [lexiRem_zero] using h𝒜'ne
        have hmin0 := hasMinMaxUExcess_lexiStep hu hbal 0 hrem0
        have hmin0' := hasMinMaxUExcess_lexiStep hu' hbal' 0 hrem0'
        obtain ⟨_, _, hWeq⟩ := lexiSet_succ_eq_of_hasMinMax hrem0 hmin0
        obtain ⟨_, _, hWeq'⟩ := lexiSet_succ_eq_of_hasMinMax hrem0' hmin0'
        obtain ⟨x₁, hx₁⟩ := lexiSet_nonempty (v := v) hu hbal 1
        obtain ⟨x₁', hx₁'⟩ := lexiSet_nonempty (v := v) hu' hbal' 1
        have hX₁_eq := lexiSet_one_eq_sublevelSet (v := v) hu hbal
        have hX₁'_eq := lexiSet_one_eq_sublevelSet (v := v) hu' hbal'
        obtain ⟨_, _, hmin'⟩ :=
          isOptimalMinMaxUExcess_iff.mp (exists_isOptimal_lexiStep hu' hbal' 0 hrem0').choose_spec
        have ht'_le : lexiOptVal 𝒜' v u 1 ≤ lexiOptVal 𝒜 v u 1 := by
          refine hmin' x₁ ((lexiSet_zero 𝒜' v u).symm ▸ lexiSet_subset_preimputations 𝒜 v u 1 hx₁)
            (lexiOptVal 𝒜 v u 1) fun S hS ↦ ?_
          rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜' v u 0), lexiRem_zero] at hS
          exact (mem_sublevelSet_iff.mp (hX₁_eq ▸ hx₁)).2 S (h𝒮sub hS)
        have ht_le : lexiOptVal 𝒜 v u 1 ≤ lexiOptVal 𝒜' v u 1 := by
          by_contra hlt
          rw [not_le] at hlt
          have hempty := (sublevelSet_eq_empty_of_lt_t1_on hu hbal hubal hXsub hlt).2
          have hx₁'_ℰ : x₁' ∈ sublevelSet v u ℰ (lexiOptVal 𝒜' v u 1) :=
            sublevelSet_antitone_coalitions v u hℰsub _ (hX₁'_eq ▸ hx₁')
          rw [hempty] at hx₁'_ℰ
          exact Set.notMem_empty x₁' hx₁'_ℰ
        have ht_eq : lexiOptVal 𝒜' v u 1 = lexiOptVal 𝒜 v u 1 := le_antisymm ht'_le ht_le
        have hX1 : lexiSet 𝒜' v u 1 = lexiSet 𝒜 v u 1 := by
          rw [hX₁'_eq, hX₁_eq, ht_eq]
          refine Set.Subset.antisymm ?_ (sublevelSet_antitone_coalitions v u h𝒮sub _)
          exact (sublevelSet_t1_eq_on hu hbal hubal hXsub).symm ▸
            sublevelSet_antitone_coalitions v u hℰsub (lexiOptVal 𝒜 v u 1)
        refine ⟨hX1, ?_⟩
        rw [lexiCumFixed_succ_eq_union, lexiCumFixed_succ_eq_union, lexiCumFixed_zero,
          lexiCumFixed_zero, Finset.empty_union, Finset.empty_union, hWeq, hWeq', hX1]
        exact fixedCoalitionsAt_eq_inter_of_subset h𝒮sub
      · rcases ih with ⟨hX_ih, hCum_ih⟩
        have hrem_eq : lexiRem 𝒜' v u (m + 1) = 𝒮 \ lexiCumFixed 𝒜 v u (m + 1) := by
          ext S
          simp only [mem_lexiRem_iff, Finset.mem_sdiff, hCum_ih, Finset.mem_inter]
          tauto
        have hrem_iff : (lexiRem 𝒜' v u (m + 1)).Nonempty ↔ (lexiRem 𝒜 v u (m + 1)).Nonempty := by
          constructor
          · rintro ⟨S, hS⟩
            rw [hrem_eq, Finset.mem_sdiff] at hS
            exact ⟨S, mem_lexiRem_iff.mpr ⟨h𝒮sub hS.1, hS.2⟩⟩
          · rintro ⟨S, hS⟩
            obtain ⟨hSA, hSnotCum⟩ := mem_lexiRem_iff.mp hS
            by_cases hS𝒮 : S ∈ 𝒮
            · exact ⟨S, hrem_eq.symm ▸ Finset.mem_sdiff.mpr ⟨hS𝒮, hSnotCum⟩⟩
            · have hSnotEss : S ∉ ℰ := fun h ↦ hS𝒮 (hℰsub h)
              obtain ⟨x, hx⟩ := lexiSet_nonempty hu hbal (m + 1)
              have hx_one : x ∈ lexiSet 𝒜 v u 1 := lexiSet_antitone 𝒜 v u (Nat.le_add_left 1 m) hx
              obtain ⟨ℬ, hℬ_feas, hℬ_ess, _⟩ := lemma_rest1_on hSA hSnotEss (hXsub hx_one)
              have hS_diff : S ∈ nontrivialCoalitions 𝒜 \ lexiCumFixed 𝒜 v u (m + 2 - 1) := by
                rw [show m + 2 - 1 = m + 1 from rfl]
                exact Finset.mem_sdiff.mpr ⟨hSA, hSnotCum⟩
              obtain ⟨TStar, hTStar, hTStar_not⟩ :=
                lemma_rest2 hu hbal (by omega : 1 ≤ m + 2) hS_diff hℬ_feas
              rw [show m + 2 - 1 = m + 1 from rfl] at hTStar_not
              exact ⟨TStar, hrem_eq.symm ▸
                Finset.mem_sdiff.mpr ⟨hℰsub (hℬ_ess TStar hTStar), hTStar_not⟩⟩
        by_cases hrem : lexiRem 𝒜 v u (m + 1) = ∅
        · have hrem' : lexiRem 𝒜' v u (m + 1) = ∅ := by
            rw [← Finset.not_nonempty_iff_eq_empty] at hrem ⊢
            exact fun h ↦ hrem (hrem_iff.mp h)
          have hX2 : lexiSet 𝒜' v u (m + 2) = lexiSet 𝒜 v u (m + 2) := by
            rw [lexiSet_succ_eq_of_empty_rem hrem', lexiSet_succ_eq_of_empty_rem hrem, hX_ih]
          refine ⟨hX2, ?_⟩
          have hCum1 : lexiCumFixed 𝒜' v u (m + 2) = lexiCumFixed 𝒜' v u (m + 1) := by
            rw [lexiCumFixed_succ_eq_union 𝒜' v u (m + 1), lexiFixed_succ_of_empty_rem hrem']
            exact Finset.union_eq_left.mpr (lexiFixed_subset_cum 𝒜' v u (m + 1))
          have hCum2 : lexiCumFixed 𝒜 v u (m + 2) = lexiCumFixed 𝒜 v u (m + 1) := by
            rw [lexiCumFixed_succ_eq_union 𝒜 v u (m + 1), lexiFixed_succ_of_empty_rem hrem]
            exact Finset.union_eq_left.mpr (lexiFixed_subset_cum 𝒜 v u (m + 1))
          rw [hCum1, hCum2, hCum_ih]
        · have hremne : (lexiRem 𝒜 v u (m + 1)).Nonempty :=
            Finset.nonempty_iff_ne_empty.mpr hrem
          have hremne' : (lexiRem 𝒜' v u (m + 1)).Nonempty := hrem_iff.mpr hremne
          have hmin := hasMinMaxUExcess_lexiStep hu hbal (m + 1) hremne
          have hmin' := hasMinMaxUExcess_lexiStep hu' hbal' (m + 1) hremne'
          obtain ⟨hXeq, _, hWeq⟩ := lexiSet_succ_eq_of_hasMinMax hremne hmin
          obtain ⟨hXeq', _, hWeq'⟩ := lexiSet_succ_eq_of_hasMinMax hremne' hmin'
          obtain ⟨x₀, hx₀⟩ := exists_isOptimal_lexiStep hu hbal (m + 1) hremne
          obtain ⟨hx₀_mem, hx₀_le, _⟩ := isOptimalMinMaxUExcess_iff.mp hx₀
          obtain ⟨x₀', hx₀'⟩ := exists_isOptimal_lexiStep hu' hbal' (m + 1) hremne'
          obtain ⟨hx₀'_mem, hx₀'_le, hx₀'_min⟩ := isOptimalMinMaxUExcess_iff.mp hx₀'
          have hopt'_le : lexiOptVal 𝒜' v u (m + 2) ≤ lexiOptVal 𝒜 v u (m + 2) := by
            refine hx₀'_min x₀ (hX_ih.symm ▸ hx₀_mem) (lexiOptVal 𝒜 v u (m + 2)) fun S hS ↦ ?_
            rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜' v u (m + 1)), hrem_eq,
              Finset.mem_sdiff] at hS
            have hSrem : S ∈ nontrivialCoalitions (lexiRem 𝒜 v u (m + 1)) := by
              rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜 v u (m + 1)), mem_lexiRem_iff]
              exact ⟨h𝒮sub hS.1, hS.2⟩
            exact hx₀_le S hSrem
          have hopt_le : lexiOptVal 𝒜 v u (m + 2) ≤ lexiOptVal 𝒜' v u (m + 2) := by
            have hx₀_min := (isOptimalMinMaxUExcess_iff.mp hx₀).2.2
            refine hx₀_min x₀' (hX_ih ▸ hx₀'_mem) (lexiOptVal 𝒜' v u (m + 2)) fun S hS ↦ ?_
            rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜 v u (m + 1)), mem_lexiRem_iff] at hS
            obtain ⟨hSA, hSnotCum⟩ := hS
            by_cases hS𝒮 : S ∈ 𝒮
            · have hSrem' : S ∈ nontrivialCoalitions (lexiRem 𝒜' v u (m + 1)) := by
                rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜' v u (m + 1)), hrem_eq]
                exact Finset.mem_sdiff.mpr ⟨hS𝒮, hSnotCum⟩
              exact hx₀'_le S hSrem'
            · have hSnotEss : S ∉ ℰ := fun h ↦ hS𝒮 (hℰsub h)
              have hx₀'_one : x₀' ∈ lexiSet 𝒜 v u 1 :=
                lexiSet_antitone 𝒜 v u (Nat.le_add_left 1 m) (hX_ih ▸ hx₀'_mem)
              have hx₀'_Core : x₀' ∈ uCore 𝒜 v u :=
                lexiSet_one_subset_uCore_of_isUBalanced hu hbal hubal hx₀'_one
              obtain ⟨ℬ, hℬ_feas, hℬ_ess, hℬ_sum⟩ :=
                lemma_rest1_on hSA hSnotEss (hXsub hx₀'_one)
              have hS_diff : S ∈ nontrivialCoalitions 𝒜 \ lexiCumFixed 𝒜 v u (m + 2 - 1) := by
                rw [show m + 2 - 1 = m + 1 from rfl]
                exact Finset.mem_sdiff.mpr ⟨hSA, hSnotCum⟩
              obtain ⟨TStar, hTStar, hTStar_not⟩ :=
                lemma_rest2 hu hbal (by omega : 1 ≤ m + 2) hS_diff hℬ_feas
              rw [show m + 2 - 1 = m + 1 from rfl] at hTStar_not
              have hRest_nonpos : ∑ T ∈ ℬ.parts.erase TStar, uExcess v u T x₀' ≤ 0 := by
                refine Finset.sum_nonpos fun T hT ↦ ?_
                have hTA : T ∈ nontrivialCoalitions 𝒜 :=
                  (mem_feasiblePartitions_iff.mp hℬ_feas).2 T (Finset.mem_of_mem_erase hT)
                exact (mem_uCore_iff.mp hx₀'_Core).2 T hTA
              have hSum_le : ∑ T ∈ ℬ.parts, uExcess v u T x₀' ≤ uExcess v u TStar x₀' := by
                rw [← Finset.add_sum_erase ℬ.parts (fun T ↦ uExcess v u T x₀') hTStar]
                linarith
              have hTStar_rem' : TStar ∈ nontrivialCoalitions (lexiRem 𝒜' v u (m + 1)) := by
                rw [nontrivialCoalitions_eq_self (lexiRem_subset 𝒜' v u (m + 1)), hrem_eq]
                exact Finset.mem_sdiff.mpr ⟨hℰsub (hℬ_ess TStar hTStar), hTStar_not⟩
              exact hℬ_sum.trans (hSum_le.trans (hx₀'_le TStar hTStar_rem'))
          have hopt_eq : lexiOptVal 𝒜' v u (m + 2) = lexiOptVal 𝒜 v u (m + 2) :=
            le_antisymm hopt'_le hopt_le
          have hX2 : lexiSet 𝒜' v u (m + 2) = lexiSet 𝒜 v u (m + 2) := by
            rw [hXeq', hX_ih, hrem_eq, hopt_eq,
              uHuberman_eq_iterSet_of_subset hu hbal hubal hXsub hℰsub h𝒮sub (m + 2),
              uEssentialIterSet_succ_succ]
          refine ⟨hX2, ?_⟩
          rw [lexiCumFixed_succ_eq_union 𝒜' v u (m + 1), lexiCumFixed_succ_eq_union 𝒜 v u (m + 1),
            hCum_ih, hWeq, hWeq', hX2, fixedCoalitionsAt_eq_inter_of_subset h𝒮sub,
            Finset.inter_union_distrib_left]

theorem lexiSet_uEssentialCoalitionsOn_eq [Nonempty N] {𝒜 𝒜' : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u)
    (hXsub : lexiSet 𝒜 v u 1 ⊆ X)
    (h𝒜' : nontrivialCoalitions 𝒜' = uEssentialCoalitionsOn 𝒜 v u X) (k : ℕ) :
    lexiSet 𝒜' v u k = lexiSet 𝒜 v u k :=
  (lexiSet_eq_of_essential_subset_aux hu hbal hubal hXsub (h𝒜' ▸ Finset.Subset.rfl)
    (h𝒜' ▸ uEssentialCoalitionsOn_subset 𝒜 v u X)
    (h𝒜' ▸ isBalancedSystem_uEssentialCoalitionsOn hu hbal hXsub) k).1

/-- Any balanced subsystem `𝒜'` with `ℰ_X^u ⊆ 𝒜'* ⊆ 𝒜*` (where `lexiSet 𝒜 v u 1 ⊆ X`) has the
exact same `u`-prenucleolus as `𝒜`. -/
theorem uPrenucleolus_eq_of_essential_subset [Nonempty N] {𝒜 𝒜' : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u)
    (hXsub : lexiSet 𝒜 v u 1 ⊆ X)
    (hℰsub : uEssentialCoalitionsOn 𝒜 v u X ⊆ nontrivialCoalitions 𝒜')
    (h𝒮sub : nontrivialCoalitions 𝒜' ⊆ nontrivialCoalitions 𝒜)
    (hbal' : IsBalancedSystem (nontrivialCoalitions 𝒜')) :
    uPrenucleolus 𝒜' v u = uPrenucleolus 𝒜 v u := by
  have hu' : IsUtilityFn 𝒜' u := hu.of_nontrivial_subset h𝒮sub
  let K : ℕ := (nontrivialCoalitions 𝒜).card
  have hK' : (nontrivialCoalitions 𝒜').card ≤ K := Finset.card_le_card h𝒮sub
  rw [uPrenucleolus_eq_lexiSet_of_stabilizes hu' hbal' (lexiRem_eq_empty_of_le_card hu' hbal' hK'),
    uPrenucleolus_eq_lexiSet_of_isBalancedSystem hu hbal]
  exact (lexiSet_eq_of_essential_subset_aux hu hbal hubal hXsub hℰsub h𝒮sub hbal' K).1

theorem uPrenucleolus_uEssentialCoalitionsOn_eq [Nonempty N] {𝒜 𝒜' : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} {X : Set (N → ℝ)} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u)
    (hXsub : lexiSet 𝒜 v u 1 ⊆ X)
    (h𝒜' : nontrivialCoalitions 𝒜' = uEssentialCoalitionsOn 𝒜 v u X) :
    uPrenucleolus 𝒜' v u = uPrenucleolus 𝒜 v u :=
  uPrenucleolus_eq_of_essential_subset hu hbal hubal hXsub (h𝒜' ▸ Finset.Subset.rfl)
    (h𝒜' ▸ uEssentialCoalitionsOn_subset 𝒜 v u X)
    (h𝒜' ▸ isBalancedSystem_uEssentialCoalitionsOn hu hbal hXsub)

/-- Restricting `𝒜` to `insert ∅ (insert Finset.univ (uEssentialCoalitions 𝒜 v u))` leaves
`uPrenucleolus` unchanged under `[Nonempty N]`, balanced `𝒜*`, and `IsUBalanced 𝒜 v u`. -/
theorem uPrenucleolus_uEssentialCoalitions_eq [Nonempty N] {𝒜 : Finset (Finset N)}
    {v : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜)) (hubal : IsUBalanced 𝒜 v u) :
    uPrenucleolus (insert ∅ (insert Finset.univ (uEssentialCoalitions 𝒜 v u))) v u =
      uPrenucleolus 𝒜 v u := by
  rw [← uEssentialCoalitionsOn_uCore]
  exact uPrenucleolus_uEssentialCoalitionsOn_eq hu hbal hubal
    (lexiSet_one_subset_uCore_of_isUBalanced hu hbal hubal)
    (nontrivialCoalitions_insert_empty_univ (uEssentialCoalitionsOn_subset 𝒜 v u (uCore 𝒜 v u)))

/-- Value-determination version of generalized Huberman: two `u`-balanced games `v₁, v₂` on
`𝒜` agreeing on `Finset.univ` and on `uEssentialCoalitions 𝒜 v₁ u ∪ uEssentialCoalitions 𝒜 v₂ u`
have identical `u`-prenucleoli. -/
theorem uPrenucleolus_eq_of_eqOn_uEssentialCoalitions [Nonempty N] {𝒜 : Finset (Finset N)}
    {v₁ v₂ : Finset N → ℝ} {u : Finset N → ℝ → ℝ} (hu : IsUtilityFn 𝒜 u)
    (hbal : IsBalancedSystem (nontrivialCoalitions 𝒜))
    (hubal₁ : IsUBalanced 𝒜 v₁ u) (hubal₂ : IsUBalanced 𝒜 v₂ u)
    (huniv : v₁ Finset.univ = v₂ Finset.univ)
    (heq : ∀ S ∈ uEssentialCoalitions 𝒜 v₁ u ∪ uEssentialCoalitions 𝒜 v₂ u, v₁ S = v₂ S) :
    uPrenucleolus 𝒜 v₁ u = uPrenucleolus 𝒜 v₂ u := by
  let 𝒮 := uEssentialCoalitions 𝒜 v₁ u ∪ uEssentialCoalitions 𝒜 v₂ u
  let 𝒜' : Finset (Finset N) := insert ∅ (insert Finset.univ 𝒮)
  have h𝒮sub : 𝒮 ⊆ nontrivialCoalitions 𝒜 :=
    Finset.union_subset (uEssentialCoalitions_subset 𝒜 v₁ u) (uEssentialCoalitions_subset 𝒜 v₂ u)
  have h𝒜'nt : nontrivialCoalitions 𝒜' = 𝒮 := nontrivialCoalitions_insert_empty_univ h𝒮sub
  have hbal' : IsBalancedSystem (nontrivialCoalitions 𝒜') := by
    rw [h𝒜'nt]
    exact isBalancedSystem_union (isBalancedSystem_uEssentialCoalitions hu hbal hubal₁)
      (isBalancedSystem_uEssentialCoalitions hu hbal hubal₂)
  have h1 := uPrenucleolus_eq_of_essential_subset hu hbal hubal₁
    (lexiSet_one_subset_uCore_of_isUBalanced hu hbal hubal₁)
    (by rw [uEssentialCoalitionsOn_uCore, h𝒜'nt]; exact Finset.subset_union_left)
    (h𝒜'nt ▸ h𝒮sub) hbal'
  have h2 := uPrenucleolus_eq_of_essential_subset hu hbal hubal₂
    (lexiSet_one_subset_uCore_of_isUBalanced hu hbal hubal₂)
    (by rw [uEssentialCoalitionsOn_uCore, h𝒜'nt]; exact Finset.subset_union_right)
    (h𝒜'nt ▸ h𝒮sub) hbal'
  have hpre : preimputations v₁ = preimputations v₂ := by
    ext x
    simp only [preimputations_def, Set.mem_ofPred_eq, huniv]
  have huVec : ∀ x : N → ℝ, uExcessVec 𝒜' v₁ u x = uExcessVec 𝒜' v₂ u x := by
    intro x
    funext k
    simp only [uExcessVec_def]
    congr 1
    ext S
    have hSmem : S.1 ∈ 𝒮 := by
      rw [← h𝒜'nt]
      exact S.2
    simp only [uExcess_apply, excess_apply, heq S.1 hSmem]
  have hmid : uPrenucleolus 𝒜' v₁ u = uPrenucleolus 𝒜' v₂ u := by
    ext x
    simp only [mem_uPrenucleolus_iff, hpre, huVec]
  rw [← h1, ← h2, hmid]

end GeneralizedHuberman

section ClassicalHuberman

variable {N : Type*} [Fintype N] [DecidableEq N]

omit [DecidableEq N] in
private lemma preimputations_subset_imputations_of_card_le_one (hcard : Fintype.card N ≤ 1)
    (v : Finset N → ℝ) :
    preimputations v ⊆ imputations (Finset.univ : Finset (Finset N)) v := by
  intro x hx
  rw [mem_imputations_iff]
  refine ⟨hx, fun i _ ↦ ?_⟩
  have huniv : ({i} : Finset N) = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro j
    have hij : j = i := Fintype.card_le_one_iff.mp hcard j i
    exact hij ▸ Finset.mem_singleton_self i
  rw [mem_preimputations_iff, coalitionSum_apply] at hx
  have hsum : ∑ j : N, x j = x i :=
    Finset.sum_eq_single i (fun j _ hj ↦ False.elim (hj (Fintype.card_le_one_iff.mp hcard j i)))
      (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
  rw [huniv]
  linarith

private lemma mem_uCore_of_lexLE_uCore {𝒜 : Finset (Finset N)} {v : Finset N → ℝ}
    {u : Finset N → ℝ → ℝ} {x y : N → ℝ} (hx : x ∈ preimputations v) (hy : y ∈ uCore 𝒜 v u)
    (hle : lexLE (uExcessVec 𝒜 v u x) (uExcessVec 𝒜 v u y)) :
    x ∈ uCore 𝒜 v u := by
  rw [mem_uCore_iff] at hy ⊢
  refine ⟨hx, fun S hS ↦ ?_⟩
  have hcard : 0 < (nontrivialCoalitions 𝒜).card := Finset.card_pos.mpr ⟨S, hS⟩
  have hy0 : ∀ k : Fin (nontrivialCoalitions 𝒜).card, uExcessVec 𝒜 v u y k ≤ 0 := by
    intro k
    by_contra hgt
    rw [not_le] at hgt
    have hk_in :
        k ∈ Finset.univ.filter fun j ↦ uExcessVec 𝒜 v u y k ≤ uExcessVec 𝒜 v u y j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
    have hpos_card :
        0 < ((nontrivialCoalitions 𝒜).filter
          fun T ↦ uExcessVec 𝒜 v u y k ≤ uExcess v u T y).card := by
      rw [← card_ge_uExcessVec]
      exact Finset.card_pos.mpr ⟨k, hk_in⟩
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos_card
    obtain ⟨hTA, hTle⟩ := Finset.mem_filter.mp hT
    linarith [hy.2 T hTA]
  let idx0 : Fin (nontrivialCoalitions 𝒜).card := ⟨0, hcard⟩
  have hx0 : uExcessVec 𝒜 v u x idx0 ≤ 0 := by
    rcases lexLE_iff.mp hle with heq | hlt
    · rw [heq]
      exact hy0 idx0
    · obtain ⟨j, hj_eq, hj_lt⟩ := lexLT_iff.mp hlt
      by_cases hj0 : j = idx0
      · subst hj0
        exact hj_lt.le.trans (hy0 idx0)
      · have h0lt : idx0 < j :=
          Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun hval ↦ hj0 (Fin.ext hval))
        rw [hj_eq idx0 h0lt]
        exact hy0 idx0
  by_contra hSpos
  rw [not_le] at hSpos
  have hS_pos_card :
      0 < (Finset.univ.filter fun k ↦ uExcess v u S x ≤ uExcessVec 𝒜 v u x k).card := by
    rw [card_ge_uExcessVec]
    exact Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, le_rfl⟩⟩
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hS_pos_card
  have hkle : uExcess v u S x ≤ uExcessVec 𝒜 v u x k := (Finset.mem_filter.mp hk).2
  have hk0 : uExcessVec 𝒜 v u x k ≤ uExcessVec 𝒜 v u x idx0 :=
    uExcessVec_antitone 𝒜 v u x (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
  linarith

private lemma nontrivialCoalitions_univ_eq_empty_of_card_le_one (hcard : Fintype.card N ≤ 1) :
    nontrivialCoalitions (Finset.univ : Finset (Finset N)) = ∅ := by
  ext S
  simp only [mem_nontrivialCoalitions_iff, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_and]
  intro hne huniv
  by_cases hN0 : IsEmpty N
  · exact hne (Finset.eq_empty_of_isEmpty S)
  · have : Nonempty N := not_isEmpty_iff.mp hN0
    have hc1 : Fintype.card N = 1 := le_antisymm hcard Fintype.card_pos
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hle : S.card ≤ 1 := (Finset.card_le_univ S).trans_eq hc1
    exact huniv (Finset.eq_univ_of_card S (by omega))

/-- For a classically balanced TU-game (`𝒜 = Finset.univ`, `IsUBalanced Finset.univ v idUtility`),
the classical prenucleolus and classical nucleolus coincide. -/
theorem prenucleolus_eq_nucleolus_of_balanced {v : Finset N → ℝ}
    (hubal : IsUBalanced (Finset.univ : Finset (Finset N)) v idUtility) :
    prenucleolus (Finset.univ : Finset (Finset N)) v =
      nucleolus (Finset.univ : Finset (Finset N)) v := by
  by_cases hcard : Fintype.card N ≤ 1
  · have himp : imputations (Finset.univ : Finset (Finset N)) v = preimputations v :=
      Set.Subset.antisymm (fun _ hx ↦ (mem_imputations_iff.mp hx).1)
        (preimputations_subset_imputations_of_card_le_one hcard v)
    rw [prenucleolus_def, nucleolus_def, himp, uPrenucleolus_def]
  · have h2 : 2 ≤ Fintype.card N := by omega
    have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y₀, hy₀⟩ :=
      (uCore_nonempty_iff_isUBalanced (idUtility_isUtilityFn (Finset.univ : Finset (Finset N)))).mpr
        hubal
    have hcore_imp : ∀ z ∈ uCore (Finset.univ : Finset (Finset N)) v idUtility,
        z ∈ imputations (Finset.univ : Finset (Finset N)) v := by
      intro z hz
      rw [mem_imputations_iff]
      refine ⟨(mem_uCore_iff.mp hz).1, fun i _ ↦ ?_⟩
      have hi_nt : ({i} : Finset N) ∈ nontrivialCoalitions (Finset.univ : Finset (Finset N)) := by
        rw [mem_nontrivialCoalitions_iff]
        refine ⟨Finset.mem_univ _, Finset.singleton_ne_empty i, fun huniv ↦ ?_⟩
        have hc1 : Fintype.card N = 1 := by
          rw [← Finset.card_univ, ← huniv, Finset.card_singleton]
        omega
      have hle := (mem_uCore_iff.mp hz).2 {i} hi_nt
      simpa [uExcess_apply, idUtility_apply, excess_apply, coalitionSum_singleton] using hle
    have hpre_imp : ∀ x ∈ prenucleolus (Finset.univ : Finset (Finset N)) v,
        x ∈ imputations (Finset.univ : Finset (Finset N)) v := by
      intro x hx
      rw [prenucleolus_def] at hx
      exact hcore_imp x (mem_uCore_of_lexLE_uCore (mem_uPrenucleolus_iff.mp hx).1 hy₀
        (by simpa [idUtility_def] using
          (mem_uPrenucleolus_iff.mp hx).2 y₀ (mem_uCore_iff.mp hy₀).1))
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      have hxp := hx
      rw [prenucleolus_def] at hxp
      rw [nucleolus_def]
      refine ⟨hpre_imp x hx, fun y hy ↦ ?_⟩
      exact (mem_uPrenucleolus_iff.mp hxp).2 y (mem_imputations_iff.mp hy).1
    · intro x hx
      rw [nucleolus_def] at hx
      rw [prenucleolus_def, ← idUtility_def, mem_uPrenucleolus_iff]
      refine ⟨(mem_imputations_iff.mp hx.1).1, fun z hz ↦ ?_⟩
      by_contra hnot
      have hzx : lexLE (uExcessVec (Finset.univ : Finset (Finset N)) v idUtility z)
          (uExcessVec (Finset.univ : Finset (Finset N)) v idUtility x) :=
        (lexLE_total _ _).resolve_left hnot
      have hxCore : x ∈ uCore (Finset.univ : Finset (Finset N)) v idUtility :=
        mem_uCore_of_lexLE_uCore (mem_imputations_iff.mp hx.1).1 hy₀
          (by simpa [idUtility_def] using hx.2 y₀ (hcore_imp y₀ hy₀))
      have hzCore : z ∈ uCore (Finset.univ : Finset (Finset N)) v idUtility :=
        mem_uCore_of_lexLE_uCore hz hxCore hzx
      exact hnot (by simpa [idUtility_def] using hx.2 z (hcore_imp z hzCore))

/-- **Huberman's Theorem (`\label{th:Huberman}`)** for the prenucleolus: for any balanced TU-game
`v`, restricting coalitions to `insert ∅ (insert Finset.univ (essentialCoalitions v))` yields
`prenucleolus` equal to `nucleolus Finset.univ v`. -/
theorem huberman_prenucleolus_eq {v : Finset N → ℝ}
    (hubal : IsUBalanced (Finset.univ : Finset (Finset N)) v idUtility) :
    prenucleolus (insert ∅ (insert Finset.univ (essentialCoalitions v))) v =
      nucleolus (Finset.univ : Finset (Finset N)) v := by
  rw [← prenucleolus_eq_nucleolus_of_balanced hubal]
  by_cases hcard : Fintype.card N ≤ 1
  · have hnt0 := nontrivialCoalitions_univ_eq_empty_of_card_le_one hcard
    have hess0 : essentialCoalitions v = ∅ := by
      ext S
      simp only [mem_essentialCoalitions_iff, isEssential_def, hnt0, Finset.notMem_empty,
        false_and]
    have h𝒜'0 : nontrivialCoalitions
        (insert ∅ (insert Finset.univ (essentialCoalitions v))) = ∅ := by
      rw [hess0]
      ext S
      simp only [mem_nontrivialCoalitions_iff, Finset.mem_insert, Finset.notMem_empty, or_false,
        iff_false, not_and]
      tauto
    ext x
    simp only [prenucleolus_def, mem_uPrenucleolus_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    have hvec1 : uExcessVec (insert ∅ (insert Finset.univ (essentialCoalitions v))) v
        (fun _ t ↦ t) x =
        uExcessVec (insert ∅ (insert Finset.univ (essentialCoalitions v))) v
          (fun _ t ↦ t) y := by
      funext k
      exact Fin.elim0 (k.cast (by rw [h𝒜'0, Finset.card_empty]))
    have hvec2 : uExcessVec (Finset.univ : Finset (Finset N)) v (fun _ t ↦ t) x =
        uExcessVec (Finset.univ : Finset (Finset N)) v (fun _ t ↦ t) y := by
      funext k
      exact Fin.elim0 (k.cast (by rw [hnt0, Finset.card_empty]))
    simp [hvec1, hvec2]
  · have h2 : 2 ≤ Fintype.card N := by omega
    have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
    have hbal := isBalancedSystem_univ_nontrivial h2
    have hcore := (uCore_nonempty_iff_isUBalanced
      (idUtility_isUtilityFn (Finset.univ : Finset (Finset N)))).mpr hubal
    rw [← uEssentialCoalitions_id_univ_eq_essentialCoalitions hcore, prenucleolus_def,
      prenucleolus_def, ← idUtility_def]
    exact uPrenucleolus_uEssentialCoalitions_eq
      (idUtility_isUtilityFn (Finset.univ : Finset (Finset N))) hbal hubal

/-- **Huberman's Theorem (`\label{th:Huberman}`)** for the nucleolus: for any balanced TU-game
`v`, `nucleolus (insert ∅ (insert Finset.univ (essentialCoalitions v))) v` equals
`nucleolus Finset.univ v`. -/
theorem huberman_nucleolus_eq {v : Finset N → ℝ}
    (hubal : IsUBalanced (Finset.univ : Finset (Finset N)) v idUtility) :
    nucleolus (insert ∅ (insert Finset.univ (essentialCoalitions v))) v =
      nucleolus (Finset.univ : Finset (Finset N)) v := by
  let 𝒜' : Finset (Finset N) := insert ∅ (insert Finset.univ (essentialCoalitions v))
  by_cases hcard : Fintype.card N ≤ 1
  · have himp1 : imputations 𝒜' v = preimputations v := by
      refine Set.Subset.antisymm (fun _ hx ↦ (mem_imputations_iff.mp hx).1) fun x hx ↦ ?_
      rw [mem_imputations_iff]
      refine ⟨hx, fun i _ ↦ ?_⟩
      exact (mem_imputations_iff.mp
        (preimputations_subset_imputations_of_card_le_one hcard v hx)).2 i (Finset.mem_univ _)
    have hpre : prenucleolus 𝒜' v = nucleolus (Finset.univ : Finset (Finset N)) v :=
      huberman_prenucleolus_eq hubal
    rw [← hpre, nucleolus_def, prenucleolus_def, himp1, uPrenucleolus_def]
  · have h2 : 2 ≤ Fintype.card N := by omega
    have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨y₀, hy₀⟩ :=
      (uCore_nonempty_iff_isUBalanced (idUtility_isUtilityFn (Finset.univ : Finset (Finset N)))).mpr
        hubal
    have hy₀' : y₀ ∈ uCore 𝒜' v idUtility := by
      rw [mem_uCore_iff] at hy₀ ⊢
      refine ⟨hy₀.1, fun S hS ↦ hy₀.2 S ?_⟩
      have hSnt : S ∈ essentialCoalitions v := by
        rcases mem_nontrivialCoalitions_iff.mp hS with ⟨hSmem, hne0, hne1⟩
        simp only [𝒜', Finset.mem_insert] at hSmem
        rcases hSmem with rfl | rfl | hmem
        · exact False.elim (hne0 rfl)
        · exact False.elim (hne1 rfl)
        · exact hmem
      exact ((isEssential_def v S).mp (mem_essentialCoalitions_iff.mp hSnt)).1
    have hcore_imp : ∀ z ∈ uCore 𝒜' v idUtility, z ∈ imputations 𝒜' v := by
      intro z hz
      rw [mem_imputations_iff]
      refine ⟨(mem_uCore_iff.mp hz).1, fun i hi ↦ ?_⟩
      have hi_nt : ({i} : Finset N) ∈ nontrivialCoalitions 𝒜' := by
        rw [mem_nontrivialCoalitions_iff]
        refine ⟨hi, Finset.singleton_ne_empty i, fun huniv ↦ ?_⟩
        have hc1 : Fintype.card N = 1 := by
          rw [← Finset.card_univ, ← huniv, Finset.card_singleton]
        omega
      simpa [uExcess_apply, idUtility_apply, excess_apply, coalitionSum_singleton] using
        (mem_uCore_iff.mp hz).2 {i} hi_nt
    have hpre_nuc : prenucleolus 𝒜' v = nucleolus 𝒜' v := by
      refine Set.Subset.antisymm ?_ ?_
      · intro x hx
        have hxp := hx
        rw [prenucleolus_def] at hxp
        rw [nucleolus_def]
        refine ⟨hcore_imp x (mem_uCore_of_lexLE_uCore (mem_uPrenucleolus_iff.mp hxp).1 hy₀'
          (by simpa [idUtility_def] using
            (mem_uPrenucleolus_iff.mp hxp).2 y₀ (mem_uCore_iff.mp hy₀').1)), fun y hy ↦ ?_⟩
        exact (mem_uPrenucleolus_iff.mp hxp).2 y (mem_imputations_iff.mp hy).1
      · intro x hx
        rw [nucleolus_def] at hx
        rw [prenucleolus_def, ← idUtility_def, mem_uPrenucleolus_iff]
        refine ⟨(mem_imputations_iff.mp hx.1).1, fun z hz ↦ ?_⟩
        by_contra hnot
        have hzx : lexLE (uExcessVec 𝒜' v idUtility z) (uExcessVec 𝒜' v idUtility x) :=
          (lexLE_total _ _).resolve_left hnot
        have hxCore := mem_uCore_of_lexLE_uCore (mem_imputations_iff.mp hx.1).1 hy₀'
          (by simpa [idUtility_def] using hx.2 y₀ (hcore_imp y₀ hy₀'))
        have hzCore := mem_uCore_of_lexLE_uCore hz hxCore hzx
        exact hnot (by simpa [idUtility_def] using hx.2 z (hcore_imp z hzCore))
    rw [← hpre_nuc]
    exact huberman_prenucleolus_eq hubal

/-- Classical value-determination form of **Huberman's Theorem (`\label{th:Huberman}`)**:
two balanced classical TU-games agreeing on `Finset.univ` and `essentialCoalitions v₁ ∪
essentialCoalitions v₂` have the same nucleolus. -/
theorem nucleolus_eq_of_eqOn_essentialCoalitions {v₁ v₂ : Finset N → ℝ}
    (hubal₁ : IsUBalanced (Finset.univ : Finset (Finset N)) v₁ idUtility)
    (hubal₂ : IsUBalanced (Finset.univ : Finset (Finset N)) v₂ idUtility)
    (huniv : v₁ Finset.univ = v₂ Finset.univ)
    (heq : ∀ S ∈ essentialCoalitions v₁ ∪ essentialCoalitions v₂, v₁ S = v₂ S) :
    nucleolus (Finset.univ : Finset (Finset N)) v₁ =
      nucleolus (Finset.univ : Finset (Finset N)) v₂ := by
  rw [← prenucleolus_eq_nucleolus_of_balanced hubal₁,
    ← prenucleolus_eq_nucleolus_of_balanced hubal₂]
  by_cases hcard : Fintype.card N ≤ 1
  · have hnt0 := nontrivialCoalitions_univ_eq_empty_of_card_le_one hcard
    have hpre : preimputations v₁ = preimputations v₂ := by
      ext x
      simp only [preimputations_def, Set.mem_ofPred_eq, huniv]
    ext x
    simp only [prenucleolus_def, mem_uPrenucleolus_iff, hpre]
    refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    have hvec (v' : Finset N → ℝ) (z : N → ℝ) :
        uExcessVec (Finset.univ : Finset (Finset N)) v' (fun _ t ↦ t) z = fun k ↦
          Fin.elim0 (k.cast (by rw [hnt0, Finset.card_empty])) := by
      funext k
      exact Fin.elim0 (k.cast (by rw [hnt0, Finset.card_empty]))
    simp [hvec]
  · have h2 : 2 ≤ Fintype.card N := by omega
    have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
    have hbal := isBalancedSystem_univ_nontrivial h2
    have hc1 := (uCore_nonempty_iff_isUBalanced
      (idUtility_isUtilityFn (Finset.univ : Finset (Finset N)))).mpr hubal₁
    have hc2 := (uCore_nonempty_iff_isUBalanced
      (idUtility_isUtilityFn (Finset.univ : Finset (Finset N)))).mpr hubal₂
    rw [prenucleolus_def, prenucleolus_def, ← idUtility_def]
    refine uPrenucleolus_eq_of_eqOn_uEssentialCoalitions
      (idUtility_isUtilityFn (Finset.univ : Finset (Finset N))) hbal hubal₁ hubal₂ huniv fun S _ ↦
      heq S ?_
    rwa [← uEssentialCoalitions_id_univ_eq_essentialCoalitions hc1,
      ← uEssentialCoalitions_id_univ_eq_essentialCoalitions hc2]

end ClassicalHuberman

section Section8Counterexample

/-- **Sharpness counterexample for Section 8** (`\label{lemma:convex}`, `\label{lemma:X1=X1'}`,
`\label{lemma:t<t_1:X1=X1'}`, `\label{prop:X1=Y1}`, `\label{th:u-Huberman}`): even when `𝒜` is
feasible, `v` is a TU-game, `u = idUtility`, and `v` is `u`-balanced (nonempty `uCore`), if
`𝒜*` is not a balanced coalition system then `uPrenucleolus 𝒜 v u = ∅`,
`HasMinMaxUExcess 𝒜 v u (preimputations v)` fails, and `lexiSet 𝒜 v u k = ∅` for all `k ≥ 1`. -/
theorem exists_counterexample_section8_unbalanced_nontrivialCoalitions :
    ∃ (𝒜 : Finset (Finset (Fin 2))) (v : Finset (Fin 2) → ℝ) (u : Finset (Fin 2) → ℝ → ℝ),
      IsFeasibleCoalitions 𝒜 ∧ IsTUGame v ∧ IsUtilityFn 𝒜 u ∧
        (uCore 𝒜 v u).Nonempty ∧ IsUBalanced 𝒜 v u ∧
        ¬ IsBalancedSystem (nontrivialCoalitions 𝒜) ∧
        ¬ HasMinMaxUExcess 𝒜 v u (preimputations v) ∧
        (∀ k : ℕ, 1 ≤ k → lexiSet 𝒜 v u k = ∅) ∧
        uPrenucleolus 𝒜 v u = ∅ := by
  let 𝒜 : Finset (Finset (Fin 2)) := {∅, {0}, Finset.univ}
  let v : Finset (Fin 2) → ℝ := fun _ ↦ 0
  let u : Finset (Fin 2) → ℝ → ℝ := idUtility
  have h𝒜nt : nontrivialCoalitions 𝒜 = {{0}} := by
    rw [nontrivialCoalitions_def]
    decide
  have h0mem : ({0} : Finset (Fin 2)) ∈ nontrivialCoalitions 𝒜 := by rw [h𝒜nt]; simp
  have hcore_ne : (uCore 𝒜 v u).Nonempty := by
    refine ⟨![1, -1], mem_uCore_iff.mpr ⟨?_, fun S hS ↦ ?_⟩⟩
    · rw [mem_preimputations_iff, coalitionSum_apply, Fin.sum_univ_two]
      simp [v]
    · rw [h𝒜nt, Finset.mem_singleton] at hS
      subst hS
      simp [uExcess_apply, excess_apply, u, v]
  have hubal : IsUBalanced 𝒜 v u := (uCore_nonempty_iff_isUBalanced (idUtility_isUtilityFn 𝒜)).mp
    hcore_ne
  refine ⟨𝒜, v, u, by rw [isFeasibleCoalitions_iff]; decide, by rw [isTUGame_iff],
    idUtility_isUtilityFn 𝒜, hcore_ne, hubal, ?_, ?_, ?_, ?_⟩
  · intro hbal
    obtain ⟨lam, hlam⟩ := isBalancedSystem_iff.mp hbal
    obtain ⟨_, hlam_sum⟩ := isBalancingWeights_iff.mp hlam
    have h1 := congrFun hlam_sum 1
    simp only [h𝒜nt, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, charVec_apply,
      Finset.mem_singleton, Fin.one_eq_zero_iff, Finset.mem_univ, ↓reduceIte] at h1
    norm_num at h1
  · intro hhas
    obtain ⟨x₀, t₀, hx₀⟩ := hasMinMaxUExcess_iff.mp hhas
    obtain ⟨_, _, hmin⟩ := isOptimalMinMaxUExcess_iff.mp hx₀
    have hle := hmin ![1 - t₀, t₀ - 1] (by
      rw [mem_preimputations_iff, coalitionSum_apply, Fin.sum_univ_two]
      simp [v]) (t₀ - 1) fun S hS ↦ by
        rw [h𝒜nt, Finset.mem_singleton] at hS
        subst hS
        simp only [uExcess_apply, excess_apply, u, idUtility_apply, coalitionSum_singleton, v]
        change 0 - (1 - t₀) ≤ t₀ - 1
        linarith
    linarith
  · intro k hk
    have hstep1 : lexiSet 𝒜 v u 1 = ∅ := by
      have hremne : (lexiRem 𝒜 v u 0).Nonempty := by
        rw [lexiRem_zero, h𝒜nt]
        exact ⟨{0}, Finset.mem_singleton_self _⟩
      have hno : ¬ HasMinMaxUExcess (lexiRem 𝒜 v u 0) v u (lexiSet 𝒜 v u 0) := by
        rw [lexiRem_zero, lexiSet_zero, hasMinMaxUExcess_iff]
        rintro ⟨x₀, t₀, hx₀⟩
        obtain ⟨_, _, hmin⟩ := isOptimalMinMaxUExcess_iff.mp hx₀
        have hle := hmin ![1 - t₀, t₀ - 1] (by
          rw [mem_preimputations_iff, coalitionSum_apply, Fin.sum_univ_two]
          simp [v]) (t₀ - 1) fun S hS ↦ by
            rw [nontrivialCoalitions_eq_self (Finset.Subset.rfl : nontrivialCoalitions 𝒜 ⊆ _),
              h𝒜nt, Finset.mem_singleton] at hS
            subst hS
            simp only [uExcess_apply, excess_apply, u, idUtility_apply, coalitionSum_singleton, v]
            change 0 - (1 - t₀) ≤ t₀ - 1
            linarith
        linarith
      exact lexiSet_succ_eq_empty_of_not_hasMinMax hremne hno
    exact Set.subset_empty_iff.mp ((lexiSet_antitone 𝒜 v u hk).trans_eq hstep1)
  · rw [Set.eq_empty_iff_forall_notMem]
    intro x hxpren
    have hbal := isBalancedSystem_of_uPrenucleolus_nonempty ⟨{0}, h0mem⟩
      (idUtility_isUtilityFn 𝒜) ⟨x, hxpren⟩
    obtain ⟨lam, hlam⟩ := isBalancedSystem_iff.mp hbal
    have h1 := congrFun (isBalancingWeights_iff.mp hlam).2 1
    simp only [h𝒜nt, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul, charVec_apply,
      Finset.mem_singleton, Fin.one_eq_zero_iff, Finset.mem_univ, ↓reduceIte] at h1
    norm_num at h1

end Section8Counterexample

end Papers.arxiv_2407_15372

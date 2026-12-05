module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02834.ConePartition
public import Papers.arxiv_2404_02834.GeneratingFunction

/-!
# Worked Examples (Sections 4–5) and Source Discrepancy Counterexamples

This module formalizes:
1. The Section 4 worked examples:
   - `Γ = [4, 4, 2, -3, -6, -1]` (`Hodge-arxiv.tex:578-597`): explicit values of `ceilVec` and
     `primApex` (`w_0, ..., w_9`).
   - `Γ = [5, -2, -2, -1]` (`Hodge-arxiv.tex:619-627`): explicit values of `primApex`
     (`w_0, ..., w_4`) and `omittedIndex` (`s(0), ..., s(4)`).
2. The Section 5 worked examples:
   - Dwork family `Γ = [s, -1, ..., -1]` (`Hodge-arxiv.tex:939-956`) for all `2 ≤ s`.
   - `Γ = [6, -3, -2, -1]` (`Hodge-arxiv.tex:958-980`).
   - `Γ = [5, 2, -6, -1]` (`Hodge-arxiv.tex:982-997`).
3. Compiling counterexamples on genuine `GammaVec` carriers witnessing the verified source
discrepancies
   logged in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2404_02834

public section

/-! ### 1. Section 4 Worked Examples -/

private theorem r_3111 : gammaVec3111.r = 1 := rfl
private theorem s_3111 : gammaVec3111.s = 3 := rfl
private theorem p_3111 : gammaVec3111.p = ![3] := rfl
private theorem q_3111 : gammaVec3111.q = ![1, 1, 1] := rfl

private theorem r_442361 : gammaVec442361.r = 3 := rfl
private theorem s_442361 : gammaVec442361.s = 3 := rfl
private theorem p_442361 : gammaVec442361.p = ![4, 4, 2] := rfl
private theorem q_442361 : gammaVec442361.q = ![3, 6, 1] := rfl

private theorem r_5221 : gammaVec5221.r = 1 := rfl
private theorem s_5221 : gammaVec5221.s = 3 := rfl
private theorem p_5221 : gammaVec5221.p = ![5] := rfl
private theorem q_5221 : gammaVec5221.q = ![2, 2, 1] := rfl

private theorem r_5261 : gammaVec5261.r = 2 := rfl
private theorem s_5261 : gammaVec5261.s = 2 := rfl
private theorem p_5261 : gammaVec5261.p = ![5, 2] := rfl
private theorem q_5261 : gammaVec5261.q = ![6, 1] := rfl

private theorem rat_floor_eq {q : ℚ} {n : ℤ} (h1 : (n : ℚ) ≤ q) (h2 : q < (n : ℚ) + 1) :
    ⌊q⌋ = n := Int.floor_eq_iff.mpr ⟨h1, h2⟩

private theorem rat_ceil_eq {q : ℚ} {n : ℤ} (h1 : (n : ℚ) - 1 < q) (h2 : q ≤ (n : ℚ)) :
    ⌈q⌉ = n := Int.ceil_eq_iff.mpr ⟨h1, h2⟩

private theorem rat_fract_eq {q : ℚ} {n : ℤ} (h1 : (n : ℚ) ≤ q) (h2 : q < (n : ℚ) + 1) :
    Int.fract q = q - n := by rw [Int.fract, rat_floor_eq h1 h2]

private theorem ceilVec_442361_eq (μ : ℚ) (v : Fin 5 → ℤ)
    (h0 : (⌈μ * 4⌉ + ⌈μ * 4⌉ + ⌈μ * 2⌉) - (⌊μ * 3⌋ + ⌊μ * 6⌋) = v 0)
    (h1 : ⌈μ * 4⌉ = v 1) (h2 : ⌈μ * 4⌉ = v 2)
    (h3 : -⌊μ * 3⌋ = v 3) (h4 : -⌊μ * 6⌋ = v 4) :
    ceilVec gammaVec442361 μ = v := by
  funext k
  rw [ceilVec_def]
  fin_cases k
  · change (∑ i : Fin 3, ⌈μ * (![4, 4, 2] i : ℚ)⌉) -
        (∑ j : Fin 2, ⌊μ * (![3, 6, 1] ⟨j.1, by omega⟩ : ℚ)⌋) = v 0
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h0
  · change ⌈μ * ((4 : ℕ) : ℚ)⌉ = v 1; simpa using h1
  · change ⌈μ * ((4 : ℕ) : ℚ)⌉ = v 2; simpa using h2
  · change -⌊μ * ((3 : ℕ) : ℚ)⌋ = v 3; simpa using h3
  · change -⌊μ * ((6 : ℕ) : ℚ)⌋ = v 4; simpa using h4

/-- Explicit ceiling vectors `u_b` for `Γ = [4, 4, 2, -3, -6, -1]` (`Hodge-arxiv.tex:578-592`). -/
theorem ceilVec_gammaVec442361_values :
    ceilVec gammaVec442361 (1 / 6) = ![2, 1, 1, 0, -1] ∧
    ceilVec gammaVec442361 (1 / 3) = ![2, 2, 2, -1, -2] ∧
    ceilVec gammaVec442361 (1 / 2) = ![1, 2, 2, -1, -3] ∧
    ceilVec gammaVec442361 (2 / 3) = ![2, 3, 3, -2, -4] ∧
    ceilVec gammaVec442361 (5 / 6) = ![3, 4, 4, -2, -5] ∧
    ceilVec gammaVec442361 1 = ![1, 4, 4, -3, -6] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ceilVec_442361_eq (1 / 6) ![2, 1, 1, 0, -1] ?_ ?_ ?_ ?_ ?_
    · rw [rat_ceil_eq (n := 1) (by norm_num) (by norm_num),
        rat_ceil_eq (n := 1) (by norm_num) (by norm_num),
        rat_floor_eq (n := 0) (by norm_num) (by norm_num),
        rat_floor_eq (n := 1) (by norm_num) (by norm_num)]; norm_num
    · exact rat_ceil_eq (n := 1) (by norm_num) (by norm_num)
    · exact rat_ceil_eq (n := 1) (by norm_num) (by norm_num)
    · rw [rat_floor_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_floor_eq (n := 1) (by norm_num) (by norm_num)]; norm_num
  · refine ceilVec_442361_eq (1 / 3) ![2, 2, 2, -1, -2] ?_ ?_ ?_ ?_ ?_
    · rw [rat_ceil_eq (n := 2) (by norm_num) (by norm_num),
        rat_ceil_eq (n := 1) (by norm_num) (by norm_num),
        rat_floor_eq (n := 1) (by norm_num) (by norm_num),
        rat_floor_eq (n := 2) (by norm_num) (by norm_num)]; norm_num
    · exact rat_ceil_eq (n := 2) (by norm_num) (by norm_num)
    · exact rat_ceil_eq (n := 2) (by norm_num) (by norm_num)
    · rw [rat_floor_eq (n := 1) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_floor_eq (n := 2) (by norm_num) (by norm_num)]; norm_num
  · refine ceilVec_442361_eq (1 / 2) ![1, 2, 2, -1, -3] ?_ ?_ ?_ ?_ ?_
    · rw [rat_ceil_eq (n := 2) (by norm_num) (by norm_num),
        rat_ceil_eq (n := 1) (by norm_num) (by norm_num),
        rat_floor_eq (n := 1) (by norm_num) (by norm_num),
        rat_floor_eq (n := 3) (by norm_num) (by norm_num)]; norm_num
    · exact rat_ceil_eq (n := 2) (by norm_num) (by norm_num)
    · exact rat_ceil_eq (n := 2) (by norm_num) (by norm_num)
    · rw [rat_floor_eq (n := 1) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_floor_eq (n := 3) (by norm_num) (by norm_num)]; norm_num
  · refine ceilVec_442361_eq (2 / 3) ![2, 3, 3, -2, -4] ?_ ?_ ?_ ?_ ?_
    · rw [rat_ceil_eq (n := 3) (by norm_num) (by norm_num),
        rat_ceil_eq (n := 2) (by norm_num) (by norm_num),
        rat_floor_eq (n := 2) (by norm_num) (by norm_num),
        rat_floor_eq (n := 4) (by norm_num) (by norm_num)]; norm_num
    · exact rat_ceil_eq (n := 3) (by norm_num) (by norm_num)
    · exact rat_ceil_eq (n := 3) (by norm_num) (by norm_num)
    · rw [rat_floor_eq (n := 2) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_floor_eq (n := 4) (by norm_num) (by norm_num)]; norm_num
  · refine ceilVec_442361_eq (5 / 6) ![3, 4, 4, -2, -5] ?_ ?_ ?_ ?_ ?_
    · rw [rat_ceil_eq (n := 4) (by norm_num) (by norm_num),
        rat_ceil_eq (n := 2) (by norm_num) (by norm_num),
        rat_floor_eq (n := 2) (by norm_num) (by norm_num),
        rat_floor_eq (n := 5) (by norm_num) (by norm_num)]; norm_num
    · exact rat_ceil_eq (n := 4) (by norm_num) (by norm_num)
    · exact rat_ceil_eq (n := 4) (by norm_num) (by norm_num)
    · rw [rat_floor_eq (n := 2) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_floor_eq (n := 5) (by norm_num) (by norm_num)]; norm_num
  · refine ceilVec_442361_eq 1 ![1, 4, 4, -3, -6] ?_ ?_ ?_ ?_ ?_
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

private theorem distinctBeta_442361 :
    distinctBeta gammaVec442361 = [1 / 6, 1 / 3, 1 / 2, 2 / 3, 5 / 6, 1] := by
  have h1 : (betaMultiset gammaVec442361.q).toFinset =
      {1 / 6, 1 / 3, 1 / 2, 2 / 3, 5 / 6, 1} := by
    ext x
    change x ∈ (betaMultiset (![3, 6, 1] : Fin 3 → ℕ)).toFinset ↔ _
    simp only [Multiset.mem_toFinset, betaMultiset_def, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, unitFractions_def,
      Multiset.mem_add, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ((⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · interval_cases k <;> norm_num
      · interval_cases k <;> norm_num
      · interval_cases k; norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl (Or.inr ⟨1, by omega, by norm_num⟩)
      · exact Or.inl (Or.inl ⟨1, by omega, by norm_num⟩)
      · exact Or.inl (Or.inr ⟨3, by omega, by norm_num⟩)
      · exact Or.inl (Or.inl ⟨2, by omega, by norm_num⟩)
      · exact Or.inl (Or.inr ⟨5, by omega, by norm_num⟩)
      · exact Or.inr ⟨1, by omega, by norm_num⟩
  rw [distinctBeta_def, h1]
  have hsorted : ([1 / 6, 1 / 3, 1 / 2, 2 / 3, 5 / 6, 1] : List ℚ).Pairwise (· ≤ ·) := by
    simp; norm_num
  have hnodup : ([1 / 6, 1 / 3, 1 / 2, 2 / 3, 5 / 6, 1] : List ℚ).Nodup := by
    simp; norm_num
  have hperm : List.Perm (({1 / 6, 1 / 3, 1 / 2, 2 / 3, 5 / 6, 1} : Finset ℚ).sort (· ≤ ·))
      [1 / 6, 1 / 3, 1 / 2, 2 / 3, 5 / 6, 1] := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodup]
    intro x; simp
  exact List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) hsorted hperm

private theorem betaHitList_442361 :
    betaHitList gammaVec442361 (1 / 6) = [⟨1, by decide⟩] ∧
    betaHitList gammaVec442361 (1 / 3) = [⟨0, by decide⟩, ⟨1, by decide⟩] ∧
    betaHitList gammaVec442361 (1 / 2) = [⟨1, by decide⟩] ∧
    betaHitList gammaVec442361 (2 / 3) = [⟨0, by decide⟩, ⟨1, by decide⟩] ∧
    betaHitList gammaVec442361 (5 / 6) = [⟨1, by decide⟩] ∧
    betaHitList gammaVec442361 1 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
  have hcheck : ∀ (b : ℚ) (l : List (Fin (gammaVec442361.s - 1))), l.Nodup → l.Pairwise (· ≤ ·) →
      (∀ j : Fin (gammaVec442361.s - 1),
        j ∈ l ↔ ∃ m : ℤ, b * (gammaVec442361.q ⟨j.1, by omega⟩ : ℚ) = m) →
      betaHitList gammaVec442361 b = l := fun b l hnd hs hmem ↦ by
    rw [betaHitList_def]
    have hperm : List.Perm ((betaHitSet gammaVec442361 b).sort (· ≤ ·)) l := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd]
      intro j; rw [Finset.mem_sort, mem_betaHitSet_iff]; exact (hmem j).symm
    exact List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) hs hperm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hcheck (1 / 6) [⟨1, by decide⟩] (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · change (⟨0, by decide⟩ : Fin 2) ∈ [⟨1, by decide⟩] ↔ ∃ m : ℤ, (1 / 6 : ℚ) * (3 : ℚ) = m
      refine ⟨by simp, fun ⟨m, hm⟩ ↦ ?_⟩
      have : (2 * m : ℚ) = 1 := by linarith
      have : (2 * m : ℤ) = 1 := by exact_mod_cast this
      omega
    · change (⟨1, by decide⟩ : Fin 2) ∈ [⟨1, by decide⟩] ↔ ∃ m : ℤ, (1 / 6 : ℚ) * (6 : ℚ) = m
      exact ⟨fun _ ↦ ⟨1, by norm_num⟩, fun _ ↦ by simp⟩
  · refine hcheck (1 / 3) [⟨0, by decide⟩, ⟨1, by decide⟩] (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · change (⟨0, by decide⟩ : Fin 2) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩] ↔
        ∃ m : ℤ, (1 / 3 : ℚ) * (3 : ℚ) = m
      exact ⟨fun _ ↦ ⟨1, by norm_num⟩, fun _ ↦ by simp⟩
    · change (⟨1, by decide⟩ : Fin 2) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩] ↔
        ∃ m : ℤ, (1 / 3 : ℚ) * (6 : ℚ) = m
      exact ⟨fun _ ↦ ⟨2, by norm_num⟩, fun _ ↦ by simp⟩
  · refine hcheck (1 / 2) [⟨1, by decide⟩] (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · change (⟨0, by decide⟩ : Fin 2) ∈ [⟨1, by decide⟩] ↔ ∃ m : ℤ, (1 / 2 : ℚ) * (3 : ℚ) = m
      refine ⟨by simp, fun ⟨m, hm⟩ ↦ ?_⟩
      have : (2 * m : ℚ) = 3 := by linarith
      have : (2 * m : ℤ) = 3 := by exact_mod_cast this
      omega
    · change (⟨1, by decide⟩ : Fin 2) ∈ [⟨1, by decide⟩] ↔ ∃ m : ℤ, (1 / 2 : ℚ) * (6 : ℚ) = m
      exact ⟨fun _ ↦ ⟨3, by norm_num⟩, fun _ ↦ by simp⟩
  · refine hcheck (2 / 3) [⟨0, by decide⟩, ⟨1, by decide⟩] (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · change (⟨0, by decide⟩ : Fin 2) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩] ↔
        ∃ m : ℤ, (2 / 3 : ℚ) * (3 : ℚ) = m
      exact ⟨fun _ ↦ ⟨2, by norm_num⟩, fun _ ↦ by simp⟩
    · change (⟨1, by decide⟩ : Fin 2) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩] ↔
        ∃ m : ℤ, (2 / 3 : ℚ) * (6 : ℚ) = m
      exact ⟨fun _ ↦ ⟨4, by norm_num⟩, fun _ ↦ by simp⟩
  · refine hcheck (5 / 6) [⟨1, by decide⟩] (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · change (⟨0, by decide⟩ : Fin 2) ∈ [⟨1, by decide⟩] ↔ ∃ m : ℤ, (5 / 6 : ℚ) * (3 : ℚ) = m
      refine ⟨by simp, fun ⟨m, hm⟩ ↦ ?_⟩
      have : (2 * m : ℚ) = 5 := by linarith
      have : (2 * m : ℤ) = 5 := by exact_mod_cast this
      omega
    · change (⟨1, by decide⟩ : Fin 2) ∈ [⟨1, by decide⟩] ↔ ∃ m : ℤ, (5 / 6 : ℚ) * (6 : ℚ) = m
      exact ⟨fun _ ↦ ⟨5, by norm_num⟩, fun _ ↦ by simp⟩
  · refine hcheck 1 [⟨0, by decide⟩, ⟨1, by decide⟩] (by decide) (by decide) fun j ↦ ?_
    fin_cases j
    · change (⟨0, by decide⟩ : Fin 2) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩] ↔
        ∃ m : ℤ, (1 : ℚ) * (3 : ℚ) = m
      exact ⟨fun _ ↦ ⟨3, by norm_num⟩, fun _ ↦ by simp⟩
    · change (⟨1, by decide⟩ : Fin 2) ∈ [⟨0, by decide⟩, ⟨1, by decide⟩] ↔
        ∃ m : ℤ, (1 : ℚ) * (6 : ℚ) = m
      exact ⟨fun _ ↦ ⟨6, by norm_num⟩, fun _ ↦ by simp⟩

/-- Explicit primitive apexes `w_0, ..., w_9` for `Γ = [4, 4, 2, -3, -6, -1]`
(`Hodge-arxiv.tex:578-592`). -/
theorem primApex_gammaVec442361_values :
    primApex gammaVec442361 ⟨0, by simp⟩ = ![0, 0, 0, 0, 0] ∧
    primApex gammaVec442361 ⟨1, by simp⟩ = ![2, 1, 1, 0, -1] ∧
    primApex gammaVec442361 ⟨2, by simp⟩ = ![3, 2, 2, 0, -2] ∧
    primApex gammaVec442361 ⟨3, by simp⟩ = ![2, 2, 2, -1, -2] ∧
    primApex gammaVec442361 ⟨4, by simp⟩ = ![1, 2, 2, -1, -3] ∧
    primApex gammaVec442361 ⟨5, by simp⟩ = ![3, 3, 3, -1, -4] ∧
    primApex gammaVec442361 ⟨6, by simp⟩ = ![2, 3, 3, -2, -4] ∧
    primApex gammaVec442361 ⟨7, by simp⟩ = ![3, 4, 4, -2, -5] ∧
    primApex gammaVec442361 ⟨8, by simp⟩ = ![2, 4, 4, -2, -6] ∧
    primApex gammaVec442361 ⟨9, by simp⟩ = ![1, 4, 4, -3, -6] := by
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := betaHitList_442361
  obtain ⟨hu1, hu2, hu3, hu4, hu5, hu6⟩ := ceilVec_gammaVec442361_values
  have hpairs : primPairList gammaVec442361 =
      [(1 / 6, 0), (1 / 3, 1), (1 / 3, 0), (1 / 2, 0), (2 / 3, 1), (2 / 3, 0),
        (5 / 6, 0), (1, 1), (1, 0)] := by
    rw [primPairList_def, distinctBeta_442361]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hb1, hb2, hb3, hb4, hb5, hb6]
    rfl
  have hv3 : vertexVec gammaVec442361 ⟨3, by decide⟩ = ![1, 0, 0, 1, 0] := by
    funext k; rw [vertexVec_mid_apply _ (by decide) (by decide)]; fin_cases k <;> decide
  have h0 : primApex gammaVec442361 ⟨0, by simp⟩ = ![0, 0, 0, 0, 0] := by
    rw [primApex_def]; funext k; fin_cases k <;> simp
  have h1 : primApex gammaVec442361 ⟨1, by simp⟩ = ![2, 1, 1, 0, -1] := by
    simp only [primApex_def, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, Nat.sub_self, hpairs,
      List.getElem_cons_zero, hitPrefixSum_def, List.take_zero, List.map_nil, List.sum_nil,
      add_zero]
    exact hu1
  have h2 : primApex gammaVec442361 ⟨2, by simp⟩ = ![3, 2, 2, 0, -2] := by
    simp only [primApex_def, show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, hb2, List.take_succ_cons,
      List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    funext k
    change ceilVec gammaVec442361 (1 / 3) k + vertexVec gammaVec442361 ⟨3, by decide⟩ k = _
    rw [congrFun hu2 k, congrFun hv3 k]
    fin_cases k <;> decide
  have h3 : primApex gammaVec442361 ⟨3, by simp⟩ = ![2, 2, 2, -1, -2] := by
    simp only [primApex_def, show (3 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, List.take_zero,
      List.map_nil, List.sum_nil, add_zero]
    exact hu2
  have h4 : primApex gammaVec442361 ⟨4, by simp⟩ = ![1, 2, 2, -1, -3] := by
    simp only [primApex_def, show (4 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, List.take_zero,
      List.map_nil, List.sum_nil, add_zero]
    exact hu3
  have h5 : primApex gammaVec442361 ⟨5, by simp⟩ = ![3, 3, 3, -1, -4] := by
    simp only [primApex_def, show (5 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, hb4, List.take_succ_cons,
      List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    funext k
    change ceilVec gammaVec442361 (2 / 3) k + vertexVec gammaVec442361 ⟨3, by decide⟩ k = _
    rw [congrFun hu4 k, congrFun hv3 k]
    fin_cases k <;> decide
  have h6 : primApex gammaVec442361 ⟨6, by simp⟩ = ![2, 3, 3, -2, -4] := by
    simp only [primApex_def, show (6 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, List.take_zero,
      List.map_nil, List.sum_nil, add_zero]
    exact hu4
  have h7 : primApex gammaVec442361 ⟨7, by simp⟩ = ![3, 4, 4, -2, -5] := by
    simp only [primApex_def, show (7 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, List.take_zero,
      List.map_nil, List.sum_nil, add_zero]
    exact hu5
  have h8 : primApex gammaVec442361 ⟨8, by simp⟩ = ![2, 4, 4, -2, -6] := by
    simp only [primApex_def, show (8 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, hb6, List.take_succ_cons,
      List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    funext k
    change ceilVec gammaVec442361 1 k + vertexVec gammaVec442361 ⟨3, by decide⟩ k = _
    rw [congrFun hu6 k, congrFun hv3 k]
    fin_cases k <;> decide
  have h9 : primApex gammaVec442361 ⟨9, by simp⟩ = ![1, 4, 4, -3, -6] := by
    simp only [primApex_def, show (9 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, List.take_zero,
      List.map_nil, List.sum_nil, add_zero]
    exact hu6
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem distinctBeta_5221 :
    distinctBeta gammaVec5221 = [1 / 2, 1] := by
  have h1 : (betaMultiset gammaVec5221.q).toFinset = {1 / 2, 1} := by
    ext x
    change x ∈ (betaMultiset (![2, 2, 1] : Fin 3 → ℕ)).toFinset ↔ _
    simp only [Multiset.mem_toFinset, betaMultiset_def, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, unitFractions_def,
      Multiset.mem_add, Multiset.mem_map, Finset.mem_val, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ((⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
      · interval_cases k <;> norm_num
      · interval_cases k <;> norm_num
      · interval_cases k; norm_num
    · rintro (rfl | rfl)
      · exact Or.inl (Or.inl ⟨1, by omega, by norm_num⟩)
      · exact Or.inr ⟨1, by omega, by norm_num⟩
  rw [distinctBeta_def, h1]
  have hnd : ([1 / 2, 1] : List ℚ).Nodup := by simp
  have hperm : List.Perm (({1 / 2, 1} : Finset ℚ).sort (· ≤ ·)) [1 / 2, 1] := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd]
    intro x; simp
  exact List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (by simp; norm_num) hperm

private theorem betaHitList_5221 :
    betaHitList gammaVec5221 (1 / 2) = [⟨0, by decide⟩, ⟨1, by decide⟩] ∧
    betaHitList gammaVec5221 1 = [⟨0, by decide⟩, ⟨1, by decide⟩] := by
  have hcheck : ∀ b : ℚ,
      (∀ j : Fin (gammaVec5221.s - 1),
        ∃ m : ℤ, b * (gammaVec5221.q ⟨j.1, by omega⟩ : ℚ) = m) →
      betaHitList gammaVec5221 b = [⟨0, by decide⟩, ⟨1, by decide⟩] := fun b hm ↦ by
    rw [betaHitList_def]
    have hperm : List.Perm ((betaHitSet gammaVec5221 b).sort (· ≤ ·))
        [⟨0, by decide⟩, ⟨1, by decide⟩] := by
      rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (by decide)]
      intro j; rw [Finset.mem_sort, mem_betaHitSet_iff]
      have hmem : j ∈ ([⟨0, by decide⟩, ⟨1, by decide⟩] : List (Fin (gammaVec5221.s - 1))) := by
        fin_cases j <;> simp
      exact ⟨fun _ ↦ hmem, fun _ ↦ hm j⟩
    exact List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (by decide) hperm
  refine ⟨hcheck (1 / 2) fun j ↦ ?_, hcheck 1 fun j ↦ ?_⟩
  · fin_cases j <;> exact ⟨1, by change (1 / 2 : ℚ) * (2 : ℚ) = 1; norm_num⟩
  · fin_cases j <;> exact ⟨2, by change (1 : ℚ) * (2 : ℚ) = 2; norm_num⟩

private theorem ceilVec_5221_half : ceilVec gammaVec5221 (1 / 2) = ![1, -1, -1] := by
  funext k; rw [ceilVec_def]; fin_cases k
  · change (∑ i : Fin 1, ⌈(1 / 2 : ℚ) * (![5] i : ℚ)⌉) -
        (∑ j : Fin 2, ⌊(1 / 2 : ℚ) * (![2, 2, 1] ⟨j.1, by omega⟩ : ℚ)⌋) = 1
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero]
    rw [rat_ceil_eq (n := 3) (by norm_num) (by norm_num),
      rat_floor_eq (n := 1) (by norm_num) (by norm_num)]
    norm_num
  · change -⌊(1 / 2 : ℚ) * (2 : ℚ)⌋ = -1
    rw [rat_floor_eq (n := 1) (by norm_num) (by norm_num)]
  · change -⌊(1 / 2 : ℚ) * (2 : ℚ)⌋ = -1
    rw [rat_floor_eq (n := 1) (by norm_num) (by norm_num)]

/-- Explicit primitive apexes `w_0, ..., w_4` and omitted indices `s(0), ..., s(4)` for
`Γ = [5, -2, -2, -1]` (`Hodge-arxiv.tex:619-627`). -/
theorem primApex_and_omittedIndex_gammaVec5221 :
    (primApex gammaVec5221 ⟨0, by simp⟩ = ![0, 0, 0] ∧
     primApex gammaVec5221 ⟨1, by simp⟩ = ![2, 0, -1] ∧
     primApex gammaVec5221 ⟨2, by simp⟩ = ![1, -1, -1] ∧
     primApex gammaVec5221 ⟨3, by simp⟩ = ![2, -1, -2] ∧
     primApex gammaVec5221 ⟨4, by simp⟩ = ![1, -2, -2]) ∧
    (omittedIndex gammaVec5221 ⟨0, by simp⟩ = ⟨3, by simp⟩ ∧
     omittedIndex gammaVec5221 ⟨1, by simp⟩ = ⟨2, by simp⟩ ∧
     omittedIndex gammaVec5221 ⟨2, by simp⟩ = ⟨1, by simp⟩ ∧
     omittedIndex gammaVec5221 ⟨3, by simp⟩ = ⟨2, by simp⟩ ∧
     omittedIndex gammaVec5221 ⟨4, by simp⟩ = ⟨1, by simp⟩) := by
  obtain ⟨hb1, hb2⟩ := betaHitList_5221
  have hpairs : primPairList gammaVec5221 = [(1 / 2, 1), (1 / 2, 0), (1, 1), (1, 0)] := by
    rw [primPairList_def, distinctBeta_5221]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hb1, hb2]
    rfl
  have hu1 := ceilVec_5221_half
  have hu2 : ceilVec gammaVec5221 1 = ![1, -2, -2] := by
    rw [ceilVec_one]; funext k; rw [vertexVec_last_apply]
    fin_cases k <;> decide
  have hv1 : vertexVec gammaVec5221 ⟨1, by decide⟩ = ![1, 1, 0] := by
    funext k; rw [vertexVec_mid_apply _ (by decide) (by decide)]; fin_cases k <;> decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [primApex_def]; funext k; fin_cases k <;> simp
  · simp only [primApex_def, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, Nat.sub_self, hpairs,
      List.getElem_cons_zero, hitPrefixSum_def, hb1, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    funext k
    change ceilVec gammaVec5221 (1 / 2) k + vertexVec gammaVec5221 ⟨1, by decide⟩ k = _
    rw [congrFun hu1 k, congrFun hv1 k]
    fin_cases k <;> decide
  · simp only [primApex_def, show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, List.take_zero,
      List.map_nil, List.sum_nil, add_zero]
    exact hu1
  · simp only [primApex_def, show (3 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, hb2, List.take_succ_cons,
      List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    funext k
    change ceilVec gammaVec5221 1 k + vertexVec gammaVec5221 ⟨1, by decide⟩ k = _
    rw [congrFun hu2 k, congrFun hv1 k]
    fin_cases k <;> decide
  · simp only [primApex_def, show (4 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hitPrefixSum_def, List.take_zero,
      List.map_nil, List.sum_nil, add_zero]
    exact hu2
  · simp [omittedIndex_def]
  · simp only [omittedIndex_def, show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte, Nat.sub_self, hpairs,
      List.getElem_cons_zero, hb1]; rfl
  · simp only [omittedIndex_def, show (2 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hb1]; rfl
  · simp only [omittedIndex_def, show (3 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hb2]; rfl
  · simp only [omittedIndex_def, show (4 : ℕ) ≠ 0 by decide, ↓reduceDIte, hpairs,
      List.getElem_cons_succ, List.getElem_cons_zero, hb2]; rfl

/-! ### 2. Section 5 Worked Examples -/

/-- Section 5 Example 1 (Dwork family `Γ = [s, -1, ..., -1]`, `Hodge-arxiv.tex:939-956`):
`f(x; S_-) = 1 + x + ... + x^{s-1}`. -/
theorem subconePoly_gammaVecDwork_SMinus (s : ℕ) (hs : 2 ≤ s) :
    subconePoly (gammaVecDwork s hs) (indexSMinus (gammaVecDwork s hs)) =
      ∑ c ∈ Finset.range s, (Polynomial.X : Polynomial ℤ) ^ c := by
  have hd : subconeDenom (gammaVecDwork s hs) (indexSMinus (gammaVecDwork s hs)) = s := by
    rw [subconeDenom_def]
    have hdiff : (Finset.univ : Finset (Fin ((gammaVecDwork s hs).dim + 1))) \
        indexSMinus (gammaVecDwork s hs) = {0} := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_indexSMinus_iff,
        r_gammaVecDwork, not_le, Nat.lt_one_iff, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
    rw [hdiff, Finset.gcd_singleton]
    simp [coeffWeight_def, r_gammaVecDwork, p_gammaVecDwork]
  rw [subconePoly_def, hd]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hcs : c < s := Finset.mem_range.mp hc
  have hfw : fracWeightInt (gammaVecDwork s hs).p (gammaVecDwork s hs).q ((c : ℚ) / (s : ℚ)) =
      (c : ℤ) := by
    have hq : (fracWeightInt (gammaVecDwork s hs).p (gammaVecDwork s hs).q ((c : ℚ) / (s : ℚ)) :
        ℚ) = (c : ℚ) := by
      rw [← fracWeight_eq_fracWeightInt (gammaVecDwork s hs).h_sum, fracWeight_def]
      have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hp : ∀ i : Fin (gammaVecDwork s hs).r,
          Int.fract (-(↑((gammaVecDwork s hs).p i) : ℚ) * ((c : ℚ) / (s : ℚ))) = 0 := by
        intro i
        have hpi : (gammaVecDwork s hs).p i = s := congrFun (p_gammaVecDwork s hs) i
        rw [hpi]
        have hmul : -(s : ℚ) * ((c : ℚ) / (s : ℚ)) = ((-(c : ℤ) : ℤ) : ℚ) := by
          rw [neg_mul, mul_div_cancel₀ _ hs0]; push_cast; ring
        rw [hmul, Int.fract_intCast]
      have hq' : ∀ j : Fin (gammaVecDwork s hs).s,
          Int.fract ((↑((gammaVecDwork s hs).q j) : ℚ) * ((c : ℚ) / (s : ℚ))) =
            (c : ℚ) / (s : ℚ) := by
        intro j
        have hqj : (gammaVecDwork s hs).q j = 1 := congrFun (q_gammaVecDwork s hs) j
        rw [hqj, Nat.cast_one, one_mul]
        exact Int.fract_eq_self.mpr ⟨div_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg s),
          (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_lt.mpr hcs)⟩
      rw [Finset.sum_eq_zero (fun i _ ↦ hp i), zero_add,
        Finset.sum_congr rfl (fun j _ ↦ hq' j), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, s_gammaVecDwork, mul_div_cancel₀ _ hs0]
    exact_mod_cast hq
  rw [hfw, Int.toNat_natCast]

/-- Section 5 Example 1 (Dwork family): `hodgePoly (gammaVecDwork s hs) = ∑_{c < s} X^c`. -/
theorem hodgePoly_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) :
    hodgePoly (gammaVecDwork s hs) =
      ∑ c ∈ Finset.range s, (Polynomial.X : Polynomial ℤ) ^ c := by
  rw [hodgePoly_def, r_gammaVecDwork]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
    Finset.powersetCard_zero, Finset.empty_union, mul_one]
  exact subconePoly_gammaVecDwork_SMinus s hs

/-- Section 5 Example 1 (Dwork family): `H_Δ(k) = 1` for `k < s` and `0` for `k ≥ s`. -/
theorem hodgeMult_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) (k : ℕ) :
    hodgeMult (gammaVecDwork s hs) k = if k < s then 1 else 0 := by
  rw [← coeff_hodgePoly_eq_hodgeMult, hodgePoly_gammaVecDwork,
    ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  by_cases hk : k < s
  · rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [Ne.symm hb])
      (fun h ↦ absurd (Finset.mem_range.mpr hk) h)]
    simp [hk]
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      have := Finset.mem_range.mp hb; simp [show k ≠ b by omega]]
    simp [hk]

private theorem fracWeightInt_6321 (c : ℕ) (hc : c < 6) :
    fracWeightInt gammaVec6321.p gammaVec6321.q ((c : ℚ) / 6) =
      if c = 0 then 0 else if c = 5 then 2 else 1 := by
  have hq : (fracWeightInt gammaVec6321.p gammaVec6321.q ((c : ℚ) / 6) : ℚ) =
      ((if c = 0 then 0 else if c = 5 then 2 else 1 : ℤ) : ℚ) := by
    rw [← fracWeight_eq_fracWeightInt gammaVec6321.h_sum, fracWeight_def]
    change (∑ i : Fin 1, Int.fract (-(↑((![6] : Fin 1 → ℕ) i) : ℚ) * ((c : ℚ) / 6))) +
      (∑ j : Fin 3, Int.fract ((↑((![3, 2, 1] : Fin 3 → ℕ) j) : ℚ) * ((c : ℚ) / 6))) = _
    rw [Fin.sum_univ_one, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Nat.cast_ofNat, Nat.cast_one]
    interval_cases c
    · rw [rat_fract_eq (n := 0) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -2) (by norm_num) (by norm_num),
        rat_fract_eq (n := 1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -3) (by norm_num) (by norm_num),
        rat_fract_eq (n := 1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -4) (by norm_num) (by norm_num),
        rat_fract_eq (n := 2) (by norm_num) (by norm_num),
        rat_fract_eq (n := 1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -5) (by norm_num) (by norm_num),
        rat_fract_eq (n := 2) (by norm_num) (by norm_num),
        rat_fract_eq (n := 1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
  exact_mod_cast hq

/-- Section 5 Example 2 (`Γ = [6, -3, -2, -1]`, `Hodge-arxiv.tex:958-980`):
`f(x; S_-) = 1 + 4x + x^2`. -/
theorem subconePoly_gammaVec6321_SMinus :
    subconePoly gammaVec6321 (indexSMinus gammaVec6321) =
      1 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
  have hd : subconeDenom gammaVec6321 (indexSMinus gammaVec6321) = 6 := by
    rw [subconeDenom_def]
    have hdiff : (Finset.univ : Finset (Fin (gammaVec6321.dim + 1))) \
        indexSMinus gammaVec6321 = {0} := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_indexSMinus_iff,
        r_gammaVec6321, not_le, Nat.lt_one_iff, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
    rw [hdiff, Finset.gcd_singleton]
    simp [coeffWeight_def, r_gammaVec6321, p_gammaVec6321]
  rw [subconePoly_def, hd, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 := fracWeightInt_6321 0 (by decide)
  have h1 := fracWeightInt_6321 1 (by decide)
  have h2 := fracWeightInt_6321 2 (by decide)
  have h3 := fracWeightInt_6321 3 (by decide)
  have h4 := fracWeightInt_6321 4 (by decide)
  have h5 := fracWeightInt_6321 5 (by decide)
  norm_num at h0 h1 h2 h3 h4 h5 ⊢
  rw [h0, h1, h2, h3, h4, h5]
  norm_num; ring

/-- Section 5 Example 2 (`Γ = [6, -3, -2, -1]`): `hodgePoly = 1 + 4x + x^2`. -/
theorem hodgePoly_gammaVec6321 :
    hodgePoly gammaVec6321 = 1 + 4 * Polynomial.X + Polynomial.X ^ 2 := by
  rw [hodgePoly_def, r_gammaVec6321]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul,
    Finset.powersetCard_zero, Finset.empty_union, mul_one]
  exact subconePoly_gammaVec6321_SMinus

/-- Section 5 Example 2 (`Γ = [6, -3, -2, -1]`): Hodge multiplicities `1, 4, 1, 0, ...`. -/
theorem hodgeMult_gammaVec6321 :
    hodgeMult gammaVec6321 0 = 1 ∧ hodgeMult gammaVec6321 1 = 4 ∧
    hodgeMult gammaVec6321 2 = 1 ∧ ∀ k, 3 ≤ k → hodgeMult gammaVec6321 k = 0 := by
  refine ⟨?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [← coeff_hodgePoly_eq_hodgeMult, hodgePoly_gammaVec6321]; simp
  · rw [← coeff_hodgePoly_eq_hodgeMult, hodgePoly_gammaVec6321]
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow]
  · rw [← coeff_hodgePoly_eq_hodgeMult, hodgePoly_gammaVec6321]
    simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  · exact hodgeMult_eq_zero_of_dim_le gammaVec6321 hk

private theorem fracWeightInt_5261 (c : ℕ) (hc : c < 6) :
    fracWeightInt gammaVec5261.p gammaVec5261.q ((c : ℚ) / 6) =
      if c = 0 then 0 else if c = 1 ∨ c = 2 ∨ c = 3 then 1 else 2 := by
  have hq : (fracWeightInt gammaVec5261.p gammaVec5261.q ((c : ℚ) / 6) : ℚ) =
      ((if c = 0 then 0 else if c = 1 ∨ c = 2 ∨ c = 3 then 1 else 2 : ℤ) : ℚ) := by
    rw [← fracWeight_eq_fracWeightInt gammaVec5261.h_sum, fracWeight_def]
    change (∑ i : Fin 2, Int.fract (-(↑((![5, 2] : Fin 2 → ℕ) i) : ℚ) * ((c : ℚ) / 6))) +
      (∑ j : Fin 2, Int.fract ((↑((![6, 1] : Fin 2 → ℕ) j) : ℚ) * ((c : ℚ) / 6))) = _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_one]
    interval_cases c
    · rw [rat_fract_eq (n := 0) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -1) (by norm_num) (by norm_num),
        rat_fract_eq (n := -1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -2) (by norm_num) (by norm_num),
        rat_fract_eq (n := -1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 2) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -3) (by norm_num) (by norm_num),
        rat_fract_eq (n := -1) (by norm_num) (by norm_num),
        rat_fract_eq (n := 3) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -4) (by norm_num) (by norm_num),
        rat_fract_eq (n := -2) (by norm_num) (by norm_num),
        rat_fract_eq (n := 4) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
    · rw [rat_fract_eq (n := -5) (by norm_num) (by norm_num),
        rat_fract_eq (n := -2) (by norm_num) (by norm_num),
        rat_fract_eq (n := 5) (by norm_num) (by norm_num),
        rat_fract_eq (n := 0) (by norm_num) (by norm_num)]; norm_num
  exact_mod_cast hq

/-- Section 5 Example 3 (`Γ = [5, 2, -6, -1]`, `Hodge-arxiv.tex:982-997`): subcone polynomials
and `hodgePoly = 1 + 4x + 2x^2`. (0-based indices `{0, 1, 2}`, `{0, 1}`, `{0, 1, 3}` match the
paper's 1-based `{1, 2, 3}`, `{1, 2}`, `{1, 2, 4}`.) -/
theorem example5261_subconePoly_and_hodgePoly :
    subconePoly gammaVec5261 ({0, 1, 2} : Finset (Fin (gammaVec5261.dim + 1))) = 1 ∧
    subconePoly gammaVec5261 ({0, 1} : Finset (Fin (gammaVec5261.dim + 1))) = 1 ∧
    subconePoly gammaVec5261 ({0, 1, 3} : Finset (Fin (gammaVec5261.dim + 1))) =
      1 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2 ∧
    hodgePoly gammaVec5261 = 1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  have h012 : subconePoly gammaVec5261 ({0, 1, 2} : Finset (Fin (gammaVec5261.dim + 1))) = 1 :=
    subconePoly_eq_one_of_notMem_last gammaVec5261 (by decide)
  have h01 : subconePoly gammaVec5261 ({0, 1} : Finset (Fin (gammaVec5261.dim + 1))) = 1 :=
    subconePoly_eq_one_of_notMem_last gammaVec5261 (by decide)
  have hd013 : subconeDenom gammaVec5261 ({0, 1, 3} : Finset (Fin (gammaVec5261.dim + 1))) = 6 := by
    rw [subconeDenom_def]
    have hdiff : (Finset.univ : Finset (Fin (gammaVec5261.dim + 1))) \
        ({0, 1, 3} : Finset (Fin (gammaVec5261.dim + 1))) = {2} := by decide
    rw [hdiff, Finset.gcd_singleton]
    simp [coeffWeight_def, r_5261, q_5261]
    rfl
  have h013 : subconePoly gammaVec5261 ({0, 1, 3} : Finset (Fin (gammaVec5261.dim + 1))) =
      1 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
    rw [subconePoly_def, hd013, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 := fracWeightInt_5261 0 (by decide)
    have h1 := fracWeightInt_5261 1 (by decide)
    have h2 := fracWeightInt_5261 2 (by decide)
    have h3 := fracWeightInt_5261 3 (by decide)
    have h4 := fracWeightInt_5261 4 (by decide)
    have h5 := fracWeightInt_5261 5 (by decide)
    norm_num at h0 h1 h2 h3 h4 h5 ⊢
    rw [h0, h1, h2, h3, h4, h5]
    norm_num; ring
  have hf : hodgePoly gammaVec5261 = 1 + 4 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
    rw [hodgePoly_eq_SMinus]
    have hs : gammaVec5261.s = 2 := rfl
    have hSp : indexSPlus gammaVec5261 = ({0, 1} : Finset (Fin (gammaVec5261.dim + 1))) := by
      ext i; rw [mem_indexSPlus_iff]; fin_cases i <;> decide
    have hSm : indexSMinus gammaVec5261 = ({2, 3} : Finset (Fin (gammaVec5261.dim + 1))) := by
      ext i; rw [mem_indexSMinus_iff]; fin_cases i <;> decide
    have hp1 : ({2, 3} : Finset (Fin (gammaVec5261.dim + 1))).powersetCard 1 = {{2}, {3}} := by
      decide
    rw [hs, hSp, hSm, Finset.sum_range_succ, Finset.sum_range_one, Finset.powersetCard_zero, hp1]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one, Finset.sum_singleton, Finset.union_empty,
      show 2 - 1 - 0 = 1 by decide, pow_one,
      Finset.sum_pair (by decide : ({2} : Finset (Fin (gammaVec5261.dim + 1))) ≠ {3})]
    have hu2 : ({0, 1} : Finset (Fin (gammaVec5261.dim + 1))) ∪ {2} = {0, 1, 2} := by decide
    have hu3 : ({0, 1} : Finset (Fin (gammaVec5261.dim + 1))) ∪ {3} = {0, 1, 3} := by decide
    rw [hu2, hu3, h01, h012, h013]; ring
  exact ⟨h012, h01, h013, hf⟩

/-! ### 3. Compiling Counterexamples for Verified Source Discrepancies -/

/-- Erratum 1 (`Hodge-arxiv.tex:517`): `u_1 = e_n` has depth `-(L - 1)`, never `-L`;
concretely on `Γ = [3, -1, -1, -1]`, `depth (ceilVec gammaVec3111 1) = -2 ≠ -3`. -/
theorem counterexample_depth_ceilVec_one (γ : GammaVec) :
    depth (ceilVec γ 1) ≠ -(γ.natLength : ℤ) ∧
    depth (ceilVec gammaVec3111 1) = -2 ∧ -(gammaVec3111.natLength : ℤ) = -3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [depth_ceilVec_one]; omega
  · rw [depth_ceilVec_one, natLength_gammaVec3111]; norm_num
  · rw [natLength_gammaVec3111]; norm_num

/-- Erratum 2 (`Hodge-arxiv.tex:543`, `lem:1`): using the printed index `e_{r+j}`
(for `j ∈ S_i`) instead of `e_{r-1+j}` fails on `Γ = [5, -2, -2, -1]` at `b = 1/2`, since
`u_{1/2} + e_2 + e_3 ∉ H` (whereas `u_{1/2} + e_1 + e_2 ∈ H`). -/
theorem counterexample_lem1_part3_index_shift :
    ceilVec gammaVec5221 (1 / 2) + vertexVec gammaVec5221 ⟨2, by decide⟩ +
      vertexVec gammaVec5221 ⟨3, by decide⟩ ∉ subconeH gammaVec5221 ∧
    ceilVec gammaVec5221 (1 / 2) + vertexVec gammaVec5221 ⟨1, by decide⟩ +
      vertexVec gammaVec5221 ⟨2, by decide⟩ ∈ subconeH gammaVec5221 := by
  have hu := ceilVec_5221_half
  constructor
  · intro hmem
    have h1 := ((mem_subconeH_iff gammaVec5221 _).mp hmem).1 ⟨1, by decide⟩ (by decide)
    have hval : (ceilVec gammaVec5221 (1 / 2) + vertexVec gammaVec5221 ⟨2, by decide⟩ +
        vertexVec gammaVec5221 ⟨3, by decide⟩) ⟨1, by decide⟩ = -3 := by
      change ceilVec gammaVec5221 (1 / 2) ⟨1, by decide⟩ +
        vertexVec gammaVec5221 ⟨2, by decide⟩ ⟨1, by decide⟩ +
        vertexVec gammaVec5221 (Fin.last gammaVec5221.dim) ⟨1, by decide⟩ = -3
      rw [congrFun hu ⟨1, by decide⟩,
        vertexVec_mid_apply gammaVec5221 (by decide) (by decide),
        vertexVec_last_apply]
      decide
    omega
  · rw [mem_subconeH_iff]
    have hsum : ceilVec gammaVec5221 (1 / 2) + vertexVec gammaVec5221 ⟨1, by decide⟩ +
        vertexVec gammaVec5221 ⟨2, by decide⟩ = ![3, 0, 0] := by
      funext k
      change ceilVec gammaVec5221 (1 / 2) k + vertexVec gammaVec5221 ⟨1, by decide⟩ k +
        vertexVec gammaVec5221 ⟨2, by decide⟩ k = _
      rw [congrFun hu k,
        vertexVec_mid_apply gammaVec5221 (by decide) (by decide),
        vertexVec_mid_apply gammaVec5221 (by decide) (by decide)]
      fin_cases k <;> decide
    rw [hsum]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · fin_cases k
      · exact absurd rfl hk
      · simp
      · simp
    · change (∑ k : Fin 3, if k.1 = 0 then (0 : ℤ) else (![3, 0, 0] : Fin 3 → ℤ) k) ≤ 3
      rw [Fin.sum_univ_three]; simp

/-- Erratum 3 (`Hodge-arxiv.tex:562`): `n_{1, β} = s ≠ s - 1 = |S_1|` for every `γ : GammaVec`
(concretely `3 ≠ 2` on `Γ = [3, -1, -1, -1]`). -/
theorem counterexample_count_beta_ne_card_betaHitSet_one (γ : GammaVec) :
    (betaMultiset γ.q).count 1 ≠ (betaHitSet γ 1).card ∧
    (betaMultiset gammaVec3111.q).count 1 = 3 ∧
    (betaHitSet gammaVec3111 1).card = 2 := by
  have hcnt : ∀ δ : GammaVec, (betaMultiset δ.q).count 1 = δ.s := fun δ ↦ by
    rw [betaMultiset_def, Multiset.count_sum']
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin δ.s)),
        (unitFractions (δ.q j)).count 1 = 1 := fun j _ ↦ by
      simp [count_unitFractions_eq_ite, one_mem_unitFractions_iff.mpr (δ.hq_pos j)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  refine ⟨?_, hcnt gammaVec3111, ?_⟩
  · rw [hcnt γ, card_betaHitSet_one]; have := γ.hs; omega
  · rw [card_betaHitSet_one]; rfl

/-- Erratum 4 (`Hodge-arxiv.tex:571-576`, `prop:wt-Phi`): no primitive apex has depth `-L`, and
dropping `w_0` (taking `1 ≤ k ≤ L - 1`) yields a multiset of cardinality `L - 1 ≠ L` omitting
`0 ∈ HT(HD)`. -/
theorem counterexample_prop_wt_Phi_index_range (γ : GammaVec) :
    (¬ ∃ k : Fin γ.natLength, depth (primApex γ k) = -(γ.natLength : ℤ)) ∧
    (((Finset.univ.filter fun k : Fin γ.natLength ↦ 0 < k.1).val.map
      fun k ↦ weight (primApex γ k)).card ≠ (zigZagHodgeMultiset γ.p γ.q).card) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk⟩
    rw [depth_primApex] at hk
    have := k.isLt; omega
  · rw [Multiset.card_map, ← Finset.card_def, card_zigZagHodgeMultiset]
    have hfilt : (Finset.univ.filter fun k : Fin γ.natLength ↦ 0 < k.1).card =
        γ.natLength - 1 := by
      have hcompl : (Finset.univ.filter fun k : Fin γ.natLength ↦ ¬ (0 < k.1)) =
          {⟨0, γ.natLength_pos⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero,
          Finset.mem_singleton, Fin.ext_iff]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ :
        Finset (Fin γ.natLength))) (p := fun k : Fin γ.natLength ↦ 0 < k.1)
      rw [hcompl, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [hfilt, ← γ.natLength_eq_sum_q]
    have := γ.natLength_pos; omega

/-- Erratum 5 (`Hodge-arxiv.tex:587`): the printed table entry `u_{5/6} = [3, 3, 3, -2, -4]`
for `Γ = [4, 4, 2, -3, -6, -1]` is incorrect; the true value is `[3, 4, 4, -2, -5]`. -/
theorem counterexample_table442361_five_sixths :
    ceilVec gammaVec442361 (5 / 6) ≠ ![3, 3, 3, -2, -4] ∧
    ceilVec gammaVec442361 (5 / 6) = ![3, 4, 4, -2, -5] := by
  have hu := ceilVec_gammaVec442361_values.2.2.2.2.1
  refine ⟨?_, hu⟩
  intro h; rw [hu] at h
  have h1 := congrFun h ⟨1, by decide⟩
  simp at h1

/-- Erratum 6 (`Hodge-arxiv.tex:601-607`, `prop:partition`): for every `γ : GammaVec`, no family
of `L + 1` translated simplicial cones `w_i + C({e_j | j ≠ s(i)}, ℤ_{≥0})` with `w_i ∈ G` can
disjointly partition `G = conePoints γ`. -/
theorem counterexample_no_simplicial_partition_natLength_add_one (γ : GammaVec) :
    ¬ ∃ (w : Fin (γ.natLength + 1) → Fin γ.dim → ℤ)
        (s : Fin (γ.natLength + 1) → Fin (γ.dim + 1)),
        (∀ i, w i ∈ conePoints γ) ∧
        (∀ v ∈ conePoints γ, ∃! i, ∃ u ∈ simplicialCone γ (s i), v = w i + u) := by
  rintro ⟨w, s, hw_mem, hpart⟩
  have hsum_w : ∑ m ∈ Finset.range γ.dim, hodgeMult γ m = ((γ.natLength + 1 : ℕ) : ℤ) := by
    have hlt : ∀ i : Fin (γ.natLength + 1), (weight (w i)).toNat < γ.dim := by
      intro i
      by_contra hge; push Not at hge
      have h0 : hodgeMult γ (weight (w i)).toNat = 0 := hodgeMult_eq_zero_of_dim_le γ hge
      rw [hodgeMult_eq_card_of_simplicial_partition γ w s hw_mem hpart] at h0
      have hi_mem : i ∈ Finset.univ.filter fun j : Fin (γ.natLength + 1) ↦
          weight (w j) = ((weight (w i)).toNat : ℤ) := by
        simp [Int.toNat_of_nonneg (weight_nonneg_of_mem_conePoints γ (hw_mem i))]
      have hpos : 0 < (Finset.univ.filter fun j : Fin (γ.natLength + 1) ↦
          weight (w j) = ((weight (w i)).toNat : ℤ)).card := Finset.card_pos.mpr ⟨i, hi_mem⟩
      omega
    have hrew : ∀ m ∈ Finset.range γ.dim, hodgeMult γ m =
        ((Finset.univ.filter fun i : Fin (γ.natLength + 1) ↦
          (weight (w i)).toNat = m).card : ℤ) := fun m _ ↦ by
      rw [hodgeMult_eq_card_of_simplicial_partition γ w s hw_mem hpart]
      congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 := weight_nonneg_of_mem_conePoints γ (hw_mem i); omega
    rw [Finset.sum_congr rfl hrew, ← Nat.cast_sum,
      Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_true_of_mem (fun i _ ↦ Finset.mem_range.mpr (hlt i)),
      Finset.card_univ, Fintype.card_fin]
  have hsum_true : ∑ m ∈ Finset.range γ.dim, hodgeMult γ m = (γ.natLength : ℤ) := by
    have hrew : ∀ m ∈ Finset.range γ.dim, hodgeMult γ m =
        ((Finset.univ.filter fun k : Fin γ.natLength ↦
          (weight (primApex γ k)).toNat = m).card : ℤ) := fun m _ ↦ by
      rw [hodgeMult_eq_card_primApex]
      congr 2; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 := weight_nonneg_of_mem_conePoints γ (primApex_mem_conePoints γ k); omega
    have hlt : ∀ k : Fin γ.natLength, (weight (primApex γ k)).toNat < γ.dim := by
      intro k
      by_contra hge; push Not at hge
      have h0 : hodgeMult γ (weight (primApex γ k)).toNat = 0 := hodgeMult_eq_zero_of_dim_le γ hge
      rw [hodgeMult_eq_card_primApex] at h0
      have hk_mem : k ∈ Finset.univ.filter fun j : Fin γ.natLength ↦
          weight (primApex γ j) = ((weight (primApex γ k)).toNat : ℤ) := by
        simp [Int.toNat_of_nonneg (weight_nonneg_of_mem_conePoints γ (primApex_mem_conePoints γ k))]
      have hpos : 0 < (Finset.univ.filter fun j : Fin γ.natLength ↦
          weight (primApex γ j) = ((weight (primApex γ k)).toNat : ℤ)).card :=
        Finset.card_pos.mpr ⟨k, hk_mem⟩
      omega
    rw [Finset.sum_congr rfl hrew, ← Nat.cast_sum,
      Finset.sum_card_fiberwise_eq_card_filter,
      Finset.filter_true_of_mem (fun k _ ↦ Finset.mem_range.mpr (hlt k)),
      Finset.card_univ, Fintype.card_fin]
  omega

/-- Erratum 7 (`Hodge-arxiv.tex:668`, `eq: relation`): omitting the `p_r e_0` term makes the
linear relation false on `Γ = [3, -1, -1, -1]`, where `0 ≠ e_1 + e_2 + e_3` while
`3 e_0 = e_1 + e_2 + e_3`. -/
theorem counterexample_eq_relation_missing_e0 :
    (0 : Fin 3 → ℤ) ≠
      vertexVec gammaVec3111 ⟨1, by decide⟩ + vertexVec gammaVec3111 ⟨2, by decide⟩ +
        vertexVec gammaVec3111 ⟨3, by decide⟩ ∧
    3 • vertexVec gammaVec3111 ⟨0, by decide⟩ =
      vertexVec gammaVec3111 ⟨1, by decide⟩ + vertexVec gammaVec3111 ⟨2, by decide⟩ +
        vertexVec gammaVec3111 ⟨3, by decide⟩ := by
  have hv0 : vertexVec gammaVec3111 ⟨0, by decide⟩ = ![1, 0, 0] := by
    funext k
    change vertexVec gammaVec3111 0 k = _
    rw [vertexVec_zero_apply]
    fin_cases k <;> decide
  have hv1 : vertexVec gammaVec3111 ⟨1, by decide⟩ = ![1, 1, 0] := by
    funext k; rw [vertexVec_mid_apply _ (by decide) (by decide)]; fin_cases k <;> decide
  have hv2 : vertexVec gammaVec3111 ⟨2, by decide⟩ = ![1, 0, 1] := by
    funext k; rw [vertexVec_mid_apply _ (by decide) (by decide)]; fin_cases k <;> decide
  have hv3 : vertexVec gammaVec3111 ⟨3, by decide⟩ = ![1, -1, -1] := by
    funext k
    change vertexVec gammaVec3111 (Fin.last gammaVec3111.dim) k = _
    rw [vertexVec_last_apply]
    fin_cases k <;> decide
  rw [hv0, hv1, hv2, hv3]
  constructor
  · intro h; have h0 := congrFun h ⟨0, by decide⟩
    change (0 : ℤ) = 1 + 1 + 1 at h0; omega
  · funext k; fin_cases k <;> decide

/-- Erratum 8 (`Hodge-arxiv.tex:1043`, middle line of `eq: Hodge polynomial 1`):
`∑_{j=1}^{m} C(m, j) (X - 1)^j` equals `X^m - 1`, not `1 + X + ... + X^{m-1}` (which requires
`(X - 1)^{j - 1}`); concretely at `m = 2`. -/
theorem counterexample_hodgePoly1_exponent :
    (∑ j ∈ Finset.Icc 1 2, (Nat.choose 2 j : Polynomial ℤ) * (Polynomial.X - 1) ^ j) ≠
      1 + Polynomial.X ∧
    (∑ j ∈ Finset.Icc 1 2, (Nat.choose 2 j : Polynomial ℤ) * (Polynomial.X - 1) ^ (j - 1)) =
      1 + Polynomial.X := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  constructor
  · intro h
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.eval 0) h
    norm_num [Nat.choose] at hc
  · norm_num [Nat.choose]; ring

end

end Papers.arxiv_2404_02834

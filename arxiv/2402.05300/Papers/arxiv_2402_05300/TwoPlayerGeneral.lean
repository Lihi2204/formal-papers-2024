module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mevan Wijewardena, Michael. J Neely,
   "Multi-Player Resource-Sharing Games with Fair Reward Allocation", arXiv:2402.05300 (v4),
   https://arxiv.org/abs/2402.05300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05300.TwoPlayerReduction

/-!
# Global Two-Player General-$r$ Maximin Optimality and Witness (Section III-C)

Formalization of the full two-player general-$r$ maximin optimality theorem combining
Lemma 13 (`TwoPlayerReduction`) with Theorem 3 (`TwoPlayerDominanceCases`), together with
concrete intended-domain witnesses satisfying all standing assumptions (**A1** and **A2**), in
Mevan Wijewardena and Michael J. Neely, *Multi-Player Resource-Sharing Games with Fair Reward
Allocation* (`arXiv:2402.05300v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_05300.isMaxOn_twoPlayer_of_isMaxOn_candidateSet`:
  any $\mathcal{A}$-maximizer of $z$ globally maximizes $f^{\mathrm{worst}}$ on $\mathcal{I}$ and
  attains $f^{\mathrm{maximin}}$.
- `Papers.arxiv_2402_05300.exists_candidateSet_isMaxOn_worstCaseUtility`:
  existence of an optimal candidate strategy $\vec{p}^* \in \mathcal{A}$ maximizing
  $f^{\mathrm{worst}}$ over the hypersimplex $\mathcal{I}$ for $m = 2$, general $r$.
- `Papers.arxiv_2402_05300.twoPlayer_general_witness`:
  concrete $n = 4, m = 2, r = 2$ domain witness with $E = (10, 6, 4, 2)$ satisfying **A1** and
  **A2**, verifying $\vec{p}^* = (1, 2/5, 3/5, 0) \in \mathcal{A}$ and
  $f^{\mathrm{maximin}} = 43/5$.

## Source correspondence

- Section III-C, combining Lemma 13 and Theorem 3, `main.tex:1136-1282`.

## Source notes

None.
-/

public section

open Set

namespace Papers.arxiv_2402_05300

private theorem maximinUtility_eq_of_isMaxOn_gen {n m r : ℕ} {E : Fin n → ℝ}
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ hypersimplex n (r : ℝ))
    (hmax : IsMaxOn (worstCaseUtility m r E) (hypersimplex n (r : ℝ)) pStar) :
    maximinUtility m r E = worstCaseUtility m r E pStar :=
  le_antisymm (by
    rw [maximinUtility_def]
    refine csSup_le ⟨_, Set.mem_image_of_mem _ hpStar⟩ fun _ ⟨_, hq, h⟩ ↦ h ▸ hmax hq)
    (worstCaseUtility_le_maximinUtility E hpStar)

private theorem candP1Coord_eq' {n r : ℕ} {E : Fin n → ℝ} {a b c : ℕ}
    (hb : min (tripletH r E a c) c = b) (k : ℕ) :
    candP1Coord r E a c k = if 1 ≤ k ∧ k ≤ a then 1 else if a + 1 ≤ k ∧ k ≤ b then
      tripletDelta r a b c / (resReward E k * partialInvSum E (a + 1) b) else
      if b + 1 ≤ k ∧ k ≤ c then 1 else 0 := by subst hb; rfl

/-! ### Full Two-Player General-$r$ (P2) Maximin Optimality Theorem -/

/-- Any candidate $\vec{p}^* \in \mathcal{A}$ maximizing `twoPlayerLP1Obj r E` over
$\mathcal{A}$ globally maximizes `worstCaseUtility 2 r E` over the hypersimplex $\mathcal{I}$
and achieves `maximinUtility 2 r E`. -/
theorem isMaxOn_twoPlayer_of_isMaxOn_candidateSet {n r : ℕ} (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    {E : Fin n → ℝ} (hE : IsPosReward E) (hAnti : Antitone E) (hA1 : SatisfiesA1 E)
    (hA2 : SatisfiesA2 r E) {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ candidateSet r E)
    (hCandMax : IsMaxOn (twoPlayerLP1Obj r E) (candidateSet r E) pStar) :
    pStar ∈ hypersimplex n (r : ℝ) ∧
      IsMaxOn (worstCaseUtility 2 r E) (hypersimplex n (r : ℝ)) pStar ∧
      maximinUtility 2 r E = worstCaseUtility 2 r E pStar ∧
      worstCaseUtility 2 r E pStar = twoPlayerLP1Obj r E pStar := by
  have hr_le : r ≤ n := by omega
  obtain ⟨γStar, hfeas1, hLP1_max⟩ :=
    exists_isMaxOn_twoPlayerLP1FeasibleSet_of_mem_candidateSet hr hrn hE hAnti hA1 hA2 hpStar
      hCandMax
  have hfeasP : (pStar, γStar) ∈ twoPlayerLPFeasibleSet (prefixFinset n r) E := by
    rwa [twoPlayerLPFeasibleSet_prefixFinset_eq hr_le]
  have hpStar_worst : worstCaseUtility 2 r E pStar = twoPlayerLP1Obj r E pStar := by
    rw [← twoPlayerLPObj_prefixFinset_eq]
    exact (twoPlayerLPObj_eq_worstCaseUtility_of_mem_feasibleSet hr_le
      (card_prefixFinset hr_le) hfeasP).symm
  have hmax : IsMaxOn (worstCaseUtility 2 r E) (hypersimplex n (r : ℝ)) pStar := by
    intro p hp
    obtain ⟨S, γ, hS_card, hp_feas, hp_obj⟩ :=
      exists_mem_twoPlayerLPFeasibleSet_of_mem_hypersimplex hr_le E hp
    obtain ⟨p1, γ1, hp1_feas, hle1⟩ :=
      exists_twoPlayerLP1_ge_twoPlayerLP hr_le hE hAnti hS_card hp_feas
    have hle2 : twoPlayerLP1Obj r E p1 ≤ twoPlayerLP1Obj r E pStar := hLP1_max hp1_feas
    change worstCaseUtility 2 r E p ≤ worstCaseUtility 2 r E pStar
    linarith
  have hpStar_mem : pStar ∈ hypersimplex n (r : ℝ) :=
    candidateSet_subset_hypersimplex hr_le hE hAnti hpStar
  exact ⟨hpStar_mem, hmax, maximinUtility_eq_of_isMaxOn_gen hpStar_mem hmax, hpStar_worst⟩

/-- **Full Two-Player General-$r$ (P2) Optimality Theorem**: Under $1 \le r$, $r + 1 \le n$,
positive nonincreasing rewards $E$, and Assumptions **A1** and **A2**, there exists a finite
candidate strategy $\vec{p}^* \in \mathcal{A}$ that maximizes $f^{\mathrm{worst}}$ over the
$(n, r)$-hypersimplex $\mathcal{I}$ and attains $f^{\mathrm{maximin}}$. -/
theorem exists_candidateSet_isMaxOn_worstCaseUtility {n r : ℕ} (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    {E : Fin n → ℝ} (hE : IsPosReward E) (hAnti : Antitone E) (hA1 : SatisfiesA1 E)
    (hA2 : SatisfiesA2 r E) :
    ∃ pStar ∈ candidateSet r E, pStar ∈ hypersimplex n (r : ℝ) ∧
      IsMaxOn (worstCaseUtility 2 r E) (hypersimplex n (r : ℝ)) pStar ∧
      maximinUtility 2 r E = worstCaseUtility 2 r E pStar ∧
      worstCaseUtility 2 r E pStar = twoPlayerLP1Obj r E pStar := by
  obtain ⟨pStar, hpStar, _, hCandMax, _, _⟩ :=
    exists_candidateSet_isMaxOn_twoPlayerLP1FeasibleSet hr hrn hE hAnti hA1 hA2
  obtain ⟨h1, h2, h3, h4⟩ :=
    isMaxOn_twoPlayer_of_isMaxOn_candidateSet hr hrn hE hAnti hA1 hA2 hpStar hCandMax
  exact ⟨pStar, hpStar, h1, h2, h3, h4⟩

/-! ### Concrete Intended-Domain Witness ($m = 2$, $r = 2$) -/

/-- Concrete intended-domain witness for $n = 4, m = 2, r = 2$ with rewards $E = (10, 6, 4, 2)$:
jointly verifies `IsPosReward E`, `Antitone E`, `SatisfiesA1 E`, and `SatisfiesA2 2 E`, evaluates
`candP1 2 E 1 3 = !₂[1, 2 / 5, 3 / 5, 0]`, confirms optimality over $\mathcal{A}$ and
$\mathcal{I}$, and proves $f^{\mathrm{maximin}} = 43 / 5$. -/
theorem twoPlayer_general_witness :
    let E : Fin 4 → ℝ := ![10, 6, 4, 2]
    let pStar : EuclideanSpace ℝ (Fin 4) := candP1 2 E 1 3
    IsPosReward E ∧ Antitone E ∧ SatisfiesA1 E ∧ SatisfiesA2 2 E ∧
      pStar = !₂[1, 2 / 5, 3 / 5, 0] ∧ pStar ∈ candidateSet 2 E ∧
      IsMaxOn (worstCaseUtility 2 2 E) (hypersimplex 4 2) pStar ∧
      maximinUtility 2 2 E = 43 / 5 := by
  dsimp only; set E : Fin 4 → ℝ := ![10, 6, 4, 2]
  have hE : IsPosReward E := fun k ↦ by fin_cases k <;> norm_num [E]
  have hAnti : Antitone E := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp [E] at hjk ⊢ <;> norm_num
  have hA1 : SatisfiesA1 E := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp [E] at hjk ⊢
  have hE1 : resReward E 1 = 10 := by rw [resReward_def]; norm_num [E]
  have hE2 : resReward E 2 = 6 := by rw [resReward_def]; norm_num [E]
  have hE3 : resReward E 3 = 4 := by rw [resReward_def]; norm_num [E]
  have hE4 : resReward E 4 = 2 := by rw [resReward_def]; norm_num [E]
  have hS13 : partialInvSum E 1 3 = 31 / 60 := by
    rw [partialInvSum_eq_sum_Icc, Finset.sum_Icc_succ_top (by decide),
      Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton, hE1, hE2, hE3]
    norm_num
  have hS23 : partialInvSum E 2 3 = 5 / 12 := by
    rw [partialInvSum_eq_sum_Icc, Finset.sum_Icc_succ_top (by decide),
      Finset.Icc_self, Finset.sum_singleton, hE2, hE3]
    norm_num
  have hS14 : partialInvSum E 1 4 = 61 / 60 := by
    rw [partialInvSum_eq_sum_Icc, Finset.sum_Icc_succ_top (by decide),
      ← partialInvSum_eq_sum_Icc, hS13, hE4]
    norm_num
  have hS24 : partialInvSum E 2 4 = 11 / 12 := by
    rw [partialInvSum_eq_sum_Icc, Finset.sum_Icc_succ_top (by decide),
      ← partialInvSum_eq_sum_Icc, hS23, hE4]
    norm_num
  have hA2 : SatisfiesA2 2 E := by
    intro a ha b hb m hm
    rw [Finset.mem_Icc] at ha hb
    obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
    · obtain rfl | rfl : b = 3 ∨ b = 4 := by omega
      · rw [hE3, hS13] at hm
        rcases le_or_gt m 2 with hm2 | hm3
        · have : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
          linarith
        · have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
          linarith
      · rw [hE4, hS14] at hm
        rcases le_or_gt m 2 with hm2 | hm3
        · have : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
          linarith
        · have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
          linarith
    · obtain rfl | rfl : b = 3 ∨ b = 4 := by omega
      · rw [hE3, hS23] at hm
        rcases le_or_gt m 1 with hm1 | hm2
        · have : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
          linarith
        · have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          linarith
      · rw [hE4, hS24] at hm
        rcases le_or_gt m 1 with hm1 | hm2
        · have : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
          linarith
        · have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          linarith
  have hg033 : IsGoodTriplet 2 E 0 3 3 := by
    rw [isGoodTriplet_def, tripletDelta_def, hE3, zero_add, hS13]; norm_num
  have hg044 : IsGoodTriplet 2 E 0 4 4 := by
    rw [isGoodTriplet_def, tripletDelta_def, hE4, zero_add, hS14]; norm_num
  have hg133 : IsGoodTriplet 2 E 1 3 3 := by
    rw [isGoodTriplet_def, tripletDelta_def, hE3, hS23]; norm_num
  have hg144 : IsGoodTriplet 2 E 1 4 4 := by
    rw [isGoodTriplet_def, tripletDelta_def, hE4, hS24]; norm_num
  have hg034 : IsGoodTriplet 2 E 0 3 4 := by simpa using hg033.add_one_right
  have hg134 : IsGoodTriplet 2 E 1 3 4 := by simpa using hg133.add_one_right
  have hb043 : IsBadTriplet 2 E 0 4 3 := by
    rw [isBadTriplet_def, tripletDelta_def, hE4, zero_add, hS14]; norm_num
  have hb143 : IsBadTriplet 2 E 1 4 3 := by
    rw [isBadTriplet_def, tripletDelta_def, hE4, hS24]; norm_num
  have hH03 : tripletH 2 E 0 3 = 3 :=
    (tripletH_eq_iff hE hAnti (by decide) (by decide) (by decide)).mpr ⟨hg033, hb043⟩
  have hH04 : tripletH 2 E 0 4 = 4 :=
    (tripletH_eq_n_iff hE hAnti (by decide) (by decide)).mpr fun b hb ↦ by
      rw [Finset.mem_Icc] at hb; obtain rfl | rfl : b = 3 ∨ b = 4 := by omega
      · exact hg044.mono_mid hE hAnti (by decide) (by decide) (by decide) (by decide)
      · exact hg044
  have hH13 : tripletH 2 E 1 3 = 3 :=
    (tripletH_eq_iff hE hAnti (by decide) (by decide) (by decide)).mpr ⟨hg133, hb143⟩
  have hH14 : tripletH 2 E 1 4 = 4 :=
    (tripletH_eq_n_iff hE hAnti (by decide) (by decide)).mpr fun b hb ↦ by
      rw [Finset.mem_Icc] at hb; obtain rfl | rfl : b = 3 ∨ b = 4 := by omega
      · exact hg144.mono_mid hE hAnti (by decide) (by decide) (by decide) (by decide)
      · exact hg144
  have hmem13 : (1, 3) ∈ setX1 2 E := (mem_setX1_iff 2 E 1 3).mpr ⟨by decide, by decide, by omega⟩
  have hpStar_eq : candP1 2 E 1 3 = !₂[1, 2 / 5, 3 / 5, 0] := by
    ext k
    rw [candP1_apply, candP1Coord_eq' (show min (tripletH 2 E 1 3) 3 = 3 by rw [hH13]; rfl)]
    fin_cases k
    · simp
    · simp [hE2, tripletDelta_def, hS23]; norm_num
    · simp [hE3, tripletDelta_def, hS23]; norm_num
    · simp
  have hz13 : twoPlayerLP1Obj 2 E (candP1 2 E 1 3) = 43 / 5 := by
    rw [hpStar_eq, twoPlayerLP1Obj_def, Fin.sum_univ_four, Finset.sum_filter, Fin.sum_univ_four]
    norm_num [E]
  have hz0 : twoPlayerLP1Obj 2 E (candP0 4 2) = 8 := by
    rw [twoPlayerLP1Obj_candP0 (by decide) E, Finset.sum_Icc_succ_top (by decide),
      Finset.Icc_self, Finset.sum_singleton, hE1, hE2]; norm_num
  have hz03 : twoPlayerLP1Obj 2 E (candP1 2 E 0 3) = 240 / 31 := by
    rw [twoPlayerLP1Obj_candP1_eq hE (b := 3) (by rw [hH03]; decide) (by decide) (by decide)
      (by decide), Finset.Icc_eq_empty (by decide), Finset.Icc_eq_empty (by decide),
      Finset.sum_empty, Finset.sum_empty, zero_add, add_zero, tripletTheta_def, tripletDelta_def,
      hS13]
    norm_num
  have hz04 : twoPlayerLP1Obj 2 E (candP1 2 E 0 4) = 360 / 61 := by
    rw [twoPlayerLP1Obj_candP1_eq hE (b := 4) (by rw [hH04]; decide) (by decide) (by decide)
      (by decide), Finset.Icc_eq_empty (by decide), Finset.Icc_eq_empty (by decide),
      Finset.sum_empty, Finset.sum_empty, zero_add, add_zero, tripletTheta_def, tripletDelta_def,
      hS14]
    norm_num
  have hz14 : twoPlayerLP1Obj 2 E (candP1 2 E 1 4) = 85 / 11 := by
    rw [twoPlayerLP1Obj_candP1_eq hE (b := 4) (by rw [hH14]; decide) (by decide) (by decide)
      (by decide), Finset.Icc_self, Finset.Icc_eq_empty (by decide),
      Finset.sum_singleton, Finset.sum_empty, add_zero, hE1, tripletTheta_def, tripletDelta_def,
      hS24]
    norm_num
  have hX2_empty : setX2 2 E = ∅ := by
    ext ⟨a, b⟩; simp only [mem_setX2_iff, Finset.mem_Icc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ha, ⟨hb1, hb4⟩, hbc, _⟩
    have ha_cases : a = 0 ∨ a = 1 := by omega
    have hb_cases : b = 3 ∨ b = 4 := by omega
    rcases ha_cases with rfl | rfl <;> rcases hb_cases with rfl | rfl
    · have : tripletE 2 E 0 3 = 3 :=
        tripletE_eq_r_add_one_iff.mpr fun c hc ↦ by
          rw [Finset.mem_Icc] at hc; obtain rfl | rfl : c = 3 ∨ c = 4 := by omega
          · exact hg033
          · exact hg034
      omega
    · have := tripletE_le_of_isGoodTriplet (by decide) hg044; omega
    · have : tripletE 2 E 1 3 = 3 :=
        tripletE_eq_r_add_one_iff.mpr fun c hc ↦ by
          rw [Finset.mem_Icc] at hc; obtain rfl | rfl : c = 3 ∨ c = 4 := by omega
          · exact hg133
          · exact hg134
      omega
    · have := tripletE_le_of_isGoodTriplet (by decide) hg144; omega
  have hX3_empty : setX3 2 E = ∅ := by
    ext ⟨b, c⟩; simp only [mem_setX3_iff, Finset.mem_Icc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hb1, hb4⟩, ⟨hc1, hc4⟩, hbc, hg0, _⟩
    have hb_cases : b = 3 ∨ b = 4 := by omega
    have hc_cases : c = 3 ∨ c = 4 := by omega
    rcases hb_cases with rfl | rfl <;> rcases hc_cases with rfl | rfl
    · have := tripletG_le_of_isGoodTriplet hE hAnti (by decide) (by decide) hg033; omega
    · have := tripletG_le_of_isGoodTriplet hE hAnti (by decide) (by decide) hg034; omega
    · omega
    · have := tripletG_le_of_isGoodTriplet hE hAnti (by decide) (by decide) hg044; omega
  have hCandMax : IsMaxOn (twoPlayerLP1Obj 2 E) (candidateSet 2 E) (candP1 2 E 1 3) := by
    rintro q (((rfl | ⟨⟨a, c⟩, hac, rfl⟩) | ⟨⟨a, b⟩, hab, rfl⟩) | ⟨⟨b, c⟩, hbc, rfl⟩)
    · change twoPlayerLP1Obj 2 E (candP0 4 2) ≤ twoPlayerLP1Obj 2 E (candP1 2 E 1 3)
      linarith
    · obtain ⟨ha, hcIcc, _⟩ := (mem_setX1_iff 2 E a c).mp hac
      rw [Finset.mem_Icc] at hcIcc
      have ha_c : a = 0 ∨ a = 1 := by omega
      have hc_c : c = 3 ∨ c = 4 := by omega
      change twoPlayerLP1Obj 2 E (candP1 2 E a c) ≤ twoPlayerLP1Obj 2 E (candP1 2 E 1 3)
      rcases ha_c with rfl | rfl <;> rcases hc_c with rfl | rfl <;> linarith
    · exfalso; exact absurd hab (by rw [hX2_empty]; exact Set.notMem_empty _)
    · exfalso; exact absurd hbc (by rw [hX3_empty]; exact Set.notMem_empty _)
  obtain ⟨_, hmax, hmax_eq, hworst_eq⟩ := isMaxOn_twoPlayer_of_isMaxOn_candidateSet
    (by decide) (by decide) hE hAnti hA1 hA2 (candP1_mem_candidateSet hmem13) hCandMax
  exact ⟨hE, hAnti, hA1, hA2, hpStar_eq, candP1_mem_candidateSet hmem13, hmax,
    by linarith [hmax_eq, hworst_eq, hz13]⟩

/-- Concrete intended-domain witness ($n = 4, r = 2$, $E = (10, 6, 3, 5/2)$) jointly satisfying
`IsPosReward E`, `Antitone E`, `SatisfiesA1 E`, and `SatisfiesA2 2 E`, and demonstrating that
all three candidate index sets $\mathcal{X}_1, \mathcal{X}_2, \mathcal{X}_3$ (and hence
$\vec{p}^{1,a,c}, \vec{p}^{2,a,b}, \vec{p}^{3,b,c}, \vec{p}^0 \in \mathcal{A}$) are
simultaneously non-empty. -/
theorem twoPlayer_all_candidates_nonempty_witness :
    let E : Fin 4 → ℝ := ![10, 6, 3, 5 / 2]
    IsPosReward E ∧ Antitone E ∧ SatisfiesA1 E ∧ SatisfiesA2 2 E ∧
      (1, 3) ∈ setX1 2 E ∧ (0, 3) ∈ setX2 2 E ∧ (3, 3) ∈ setX3 2 E ∧
      candP1 2 E 1 3 ∈ candidateSet 2 E ∧ candP2 2 E 0 3 ∈ candidateSet 2 E ∧
      candP3 2 E 3 3 ∈ candidateSet 2 E := by
  dsimp only; set E : Fin 4 → ℝ := ![10, 6, 3, 5 / 2]
  have hE : IsPosReward E := fun k ↦ by fin_cases k <;> norm_num [E]
  have hAnti : Antitone E := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp [E] at hjk ⊢ <;> norm_num
  have hA1 : SatisfiesA1 E := fun j k hjk ↦ by
    fin_cases j <;> fin_cases k <;> simp [E] at hjk ⊢ <;> norm_num at hjk
  have hE1 : resReward E 1 = 10 := by rw [resReward_def]; norm_num [E]
  have hE2 : resReward E 2 = 6 := by rw [resReward_def]; norm_num [E]
  have hE3 : resReward E 3 = 3 := by rw [resReward_def]; norm_num [E]
  have hE4 : resReward E 4 = 5 / 2 := by rw [resReward_def]; norm_num [E]
  have hS13 : partialInvSum E 1 3 = 3 / 5 := by
    rw [partialInvSum_eq_sum_Icc, Finset.sum_Icc_succ_top (by decide),
      Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton, hE1, hE2, hE3]
    norm_num
  have hS23 : partialInvSum E 2 3 = 1 / 2 := by
    rw [partialInvSum_eq_sum_Icc, Finset.sum_Icc_succ_top (by decide),
      Finset.Icc_self, Finset.sum_singleton, hE2, hE3]
    norm_num
  have hS14 : partialInvSum E 1 4 = 1 := by
    rw [partialInvSum_eq_sum_Icc, Finset.sum_Icc_succ_top (by decide),
      ← partialInvSum_eq_sum_Icc, hS13, hE4]
    norm_num
  have hS24 : partialInvSum E 2 4 = 9 / 10 := by
    rw [partialInvSum_eq_sum_Icc, Finset.sum_Icc_succ_top (by decide),
      ← partialInvSum_eq_sum_Icc, hS23, hE4]
    norm_num
  have hA2 : SatisfiesA2 2 E := by
    intro a ha b hb m hm
    rw [Finset.mem_Icc] at ha hb
    obtain rfl | rfl : a = 1 ∨ a = 2 := by omega
    · obtain rfl | rfl : b = 3 ∨ b = 4 := by omega
      · rw [hE3, hS13] at hm
        rcases le_or_gt m 1 with hm1 | hm2
        · have : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
          linarith
        · have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          linarith
      · rw [hE4, hS14] at hm
        rcases le_or_gt m 2 with hm2 | hm3
        · have : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
          linarith
        · have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
          linarith
    · obtain rfl | rfl : b = 3 ∨ b = 4 := by omega
      · rw [hE3, hS23] at hm
        rcases le_or_gt m 1 with hm1 | hm2
        · have : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
          linarith
        · have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
          linarith
      · rw [hE4, hS24] at hm
        rcases le_or_gt m 2 with hm2 | hm3
        · have : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
          linarith
        · have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
          linarith
  have hg133 : IsGoodTriplet 2 E 1 3 3 := by
    rw [isGoodTriplet_def, tripletDelta_def, hE3, hS23]; norm_num
  have hb033 : IsBadTriplet 2 E 0 3 3 := by
    rw [isBadTriplet_def, tripletDelta_def, hE3, zero_add, hS13]; norm_num
  have hg034 : IsGoodTriplet 2 E 0 3 4 := by
    rw [isGoodTriplet_def, tripletDelta_def, hE3, zero_add, hS13]; norm_num
  have hmem1 : (1, 3) ∈ setX1 2 E := by
    have hH : 3 ≤ tripletH 2 E 1 3 :=
      le_tripletH_of_isGoodTriplet hE hAnti (by decide) (by decide) (by decide) hg133
    exact (mem_setX1_iff 2 E 1 3).mpr ⟨by decide, by decide, by omega⟩
  have hmem2 : (0, 3) ∈ setX2 2 E := by
    have hE03 : tripletE 2 E 0 3 = 4 :=
      (tripletE_eq_iff (by decide) (by decide)).mpr ⟨hg034, hb033⟩
    exact (mem_setX2_iff 2 E 0 3).mpr ⟨by decide, by decide, by omega, by omega⟩
  have hmem3 : (3, 3) ∈ setX3 2 E := by
    have hG33 : tripletG 2 E 3 3 = 1 :=
      (tripletG_eq_iff hE hAnti (by decide) (by decide) (by decide) (by decide)).mpr ⟨hg133, hb033⟩
    exact (mem_setX3_iff 2 E 3 3).mpr ⟨by decide, by decide, le_rfl, by omega, by omega⟩
  exact ⟨hE, hAnti, hA1, hA2, hmem1, hmem2, hmem3,
    candP1_mem_candidateSet hmem1, candP2_mem_candidateSet hmem2, candP3_mem_candidateSet hmem3⟩

/-- **Theorem 3** (`\label{lemma:a0b0explicit_1}`, `main.tex:1206-1282`, unified statement of Parts
1(a--c), 2(a--d), and 3): under $1 \le r < r + 1 \le n$, $E_1 \ge \dots \ge E_n > 0$, **A1**, and
**A2**:
1. Every candidate $\vec{p}^{1,a,c}$ (`(a, c) ∈ setX1 r E`), $\vec{p}^{2,a,b}$
   (`(a, b) ∈ setX2 r E`), and $\vec{p}^{3,b,c}$ (`(b, c) ∈ setX3 r E`) lies in $\mathcal{I}$.
2. Paired with $\gamma = (r - a + b - c)/S_{a+1,b}$ (for $\mathcal{X}_1$), $\gamma = E_b$ (for
   $\mathcal{X}_2$ and $\mathcal{X}_3$), and $\gamma = E_{r+1}$ (for $\vec{p}^0$), each candidate is
   feasible for $(\text{P-}1,2,\dots,r)$.
3. An optimal solution to $(\text{P-}1,2,\dots,r)$ is attained in the finite candidate set
   $\mathcal{A} = \{\vec{p}^0\} \cup \{\vec{p}^{1,a,c}\} \cup \{\vec{p}^{2,a,b}\} \cup
   \{\vec{p}^{3,b,c}\}$ together with a witness $\gamma^*$ feasible for $(\text{P-}1,2,\dots,r)$
   and maximizing `twoPlayerLP1Obj r E` over all feasible pairs and over $\mathcal{A}$. -/
theorem theorem4_twoPlayerExplicitSolution {n r : ℕ} (hr : 1 ≤ r) (hrn : r + 1 ≤ n)
    {E : Fin n → ℝ} (hE : IsPosReward E) (hAnti : Antitone E)
    (hA1 : SatisfiesA1 E) (hA2 : SatisfiesA2 r E) :
    ((∀ a c, (a, c) ∈ setX1 r E → candP1 r E a c ∈ hypersimplex n (r : ℝ)) ∧
     (∀ a b, (a, b) ∈ setX2 r E → candP2 r E a b ∈ hypersimplex n (r : ℝ)) ∧
     (∀ b c, (b, c) ∈ setX3 r E → candP3 r E b c ∈ hypersimplex n (r : ℝ))) ∧
    ((∀ a c, (a, c) ∈ setX1 r E →
        (candP1 r E a c, tripletDelta r a (min (tripletH r E a c) c) c /
          partialInvSum E (a + 1) (min (tripletH r E a c) c)) ∈ twoPlayerLP1FeasibleSet r E) ∧
     (∀ a b, (a, b) ∈ setX2 r E →
        (candP2 r E a b, resReward E b) ∈ twoPlayerLP1FeasibleSet r E) ∧
     (∀ b c, (b, c) ∈ setX3 r E →
        (candP3 r E b c, resReward E b) ∈ twoPlayerLP1FeasibleSet r E) ∧
     (candP0 n r, resReward E (r + 1)) ∈ twoPlayerLP1FeasibleSet r E) ∧
    (∃ pStar ∈ candidateSet r E, ∃ γStar : ℝ,
      (pStar, γStar) ∈ twoPlayerLP1FeasibleSet r E ∧
      IsMaxOn (twoPlayerLP1Obj r E) (candidateSet r E) pStar ∧
      (∀ p γ, (p, γ) ∈ twoPlayerLP1FeasibleSet r E →
        twoPlayerLP1Obj r E p ≤ twoPlayerLP1Obj r E pStar)) := by
  obtain ⟨pStar, hpStar, γStar, hCandMax, hfeas1, hLP1_max⟩ :=
    exists_candidateSet_isMaxOn_twoPlayerLP1FeasibleSet hr hrn hE hAnti hA1 hA2
  exact ⟨⟨fun a c hac ↦ candP1_mem_hypersimplex hE hAnti hac,
      fun a b hab ↦ candP2_mem_hypersimplex hE hAnti hab,
      fun b c hbc ↦ candP3_mem_hypersimplex hE hAnti hbc⟩,
    ⟨fun a c hac ↦ candP1_mem_twoPlayerLP1FeasibleSet hE hAnti hac,
      fun a b hab ↦ candP2_mem_twoPlayerLP1FeasibleSet hE hAnti hab,
      fun b c hbc ↦ candP3_mem_twoPlayerLP1FeasibleSet hE hAnti hbc,
      candP0_mem_twoPlayerLP1FeasibleSet hrn hE hAnti⟩,
    ⟨pStar, hpStar, γStar, hfeas1, hCandMax, fun p γ hp ↦ hLP1_max hp⟩⟩

end Papers.arxiv_2402_05300

end

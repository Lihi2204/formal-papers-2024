module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, Stéphane Mussard, Paola
   Ravelojaona, "Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
   Technologies", arXiv:2408.08130, https://arxiv.org/abs/2408.08130. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08130.DiscreteTropical

/-!
# Subsection 5.5 Numerical Table Verification and Additional Errata Witnesses

Complete formal verification of the 7-firm benchmark in Subsection 5.5 (Tables 1 and 2) across
Max-Plus/Min-Plus tropical VRS and CRS technologies, FDH, Convex DEA VRS, and Quantized CRS/VRS
models for every $\alpha \neq 0$, together with three additional source discrepancy witnesses (§3.3,
§4.1, and §4.2), in Lean under standard Lean axioms.

## Main declarations

- `table2_tropVRSTechMax_all`, `table2_tropVRSTechMin_all`, `table2_tropCRSTechMax_all`,
  `table2_tropCRSTechMin_all`: exact efficiency scores and CRS input-output distance equalities for
  all 7 firms under Max-Plus ($\alpha = +\infty$) and Min-Plus ($\alpha = -\infty$) VRS and CRS.
- `table2_fdhTech_output_all`, `table2_fdhTech_input_all`: exact output scores and identically zero
  input scores for all 7 firms under FDH.
- `table2_deaVRSTech_output_all`: exact Convex DEA VRS output translation scores for all 7 firms
  (including the exact rational value $5/7$ for Firm 2).
- `table2_quantizedCRSTech_all`: exact output and input scores for all 7 firms under Quantized CRS
  for every $\alpha \neq 0$.
- `table2_quantizedVRSTech_exact_firms`, `table2_quantizedVRSTech_firm2_bounds`: exact scores for
  Firms 1, 3, 4, 5, 6, 7 and strict bounds $(0, 1)$ for Firm 2 under Quantized VRS for all
  $\alpha \neq 0$.
- `counterexample_sigma_simplex_limits`, `counterexample_lp_missing_log`,
  `counterexample_distance_neg_alpha`, `counterexample_quantized_vrs_input_cap`: witnesses for the
  limiting $\sigma_\alpha$-simplex definitions (§3.3), the §4.2 LP objective formula, the
  $\alpha > 0$ requirement in §4.1, and the $\mathbb{R}_+^m$ input cap in Corollary 4.2.2(a) when
  $A \subset \mathbb{R}^d$ has negative input entries.

## Source correspondence

- §5.5 (Tables 1–2, tropical, FDH, Convex VRS, and quantized VRS/CRS scores):
  `table2_tropVRSTechMax_all`, `table2_tropVRSTechMin_all`, `table2_tropCRSTechMax_all`,
  `table2_tropCRSTechMin_all`, `table2_fdhTech_output_all`, `table2_fdhTech_input_all`,
  `table2_deaVRSTech_output_all`, `table2_quantizedCRSTech_all`,
  `table2_quantizedVRSTech_exact_firms`, `table2_quantizedVRSTech_firm2_bounds`.
- §3.3 (limiting $\sigma_\alpha$-simplexes): `counterexample_sigma_simplex_limits`.
- §4.1 (Farrell distance reduction for $\alpha < 0$): `counterexample_distance_neg_alpha`.
- §4.2 (VRS input cap on $A \subset \mathbb{R}^d$ & LP objective for $\mathbb{D}_{\mathrm{in}}$):
  `counterexample_quantized_vrs_input_cap`, `counterexample_lp_missing_log`.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2408_08130

section Table1Inequalities

private lemma fin7_cases_or (k : Fin 7) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
  fin_cases k <;> simp

private lemma fin2_cases_or (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma table1_y_le_x0_add_two (k : Fin 7) :
    (natDataCast table1Data k).2 0 ≤ (natDataCast table1Data k).1 0 + 2 := by
  fin_cases k <;> simp <;> norm_num

private lemma table1_y_le_x1_add_one (k : Fin 7) :
    (natDataCast table1Data k).2 0 ≤ (natDataCast table1Data k).1 1 + 1 := by
  fin_cases k <;> simp <;> norm_num

private lemma table1_y_lt_x1_add_one {k : Fin 7} (hk : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4) :
    (natDataCast table1Data k).2 0 < (natDataCast table1Data k).1 1 + 1 := by
  rcases hk with rfl | rfl | rfl | rfl <;> simp <;> norm_num

private lemma table1_y_le_three_x0 (k : Fin 7) :
    (natDataCast table1Data k).2 0 ≤ 3 * (natDataCast table1Data k).1 0 := by
  fin_cases k <;> simp <;> norm_num

private lemma table1_dea_dual (k : Fin 7) :
    (natDataCast table1Data k).2 0 ≤
      (3 / 7 : ℝ) * (natDataCast table1Data k).1 0 +
        (5 / 7 : ℝ) * (natDataCast table1Data k).1 1 + 3 / 7 := by
  fin_cases k <;> simp <;> norm_num

private lemma table1_one_le_x (k : Fin 7) (i : Fin 2) :
    1 ≤ (natDataCast table1Data k).1 i := by
  fin_cases k <;> fin_cases i <;> simp

private lemma table1_one_le_ciInf_x (k : Fin 7) :
    1 ≤ ⨅ i : Fin 2, (natDataCast table1Data k).1 i :=
  le_ciInf fun i ↦ table1_one_le_x k i

private lemma table1_trop_upper_val (k : Fin 7) :
    min ((natDataCast table1Data k).1 0 - (natDataCast table1Data k).2 0 + 2)
        ((natDataCast table1Data k).1 1 - (natDataCast table1Data k).2 0 + 1) =
      if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
  fin_cases k <;> simp <;> norm_num

private lemma tropBetaConj_table1 (k₁ k₂ : Fin 7) :
    tropBetaConj (natDataCast table1Data) k₁ k₂ =
      (natDataCast table1Data k₂).2 0 - (natDataCast table1Data k₁).2 0 := by
  rw [tropBetaConj_def, ciInf_unique]; rfl

end Table1Inequalities

section TropicalTable2

private lemma tropCRSMaxVal_table1_eq (k : Fin 7) :
    tropCRSMaxVal (natDataCast table1Data) k = if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
  have hle_top : tropCRSMaxVal (natDataCast table1Data) k ≤
      if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
    rw [← table1_trop_upper_val k, tropCRSMaxVal_def, ciInf_unique, Fin.default_eq_zero]
    refine ciSup_le fun j ↦ le_min ?_ ?_
    · have hb : tropBeta (natDataCast table1Data) k j ≤
          (natDataCast table1Data k).1 0 - (natDataCast table1Data j).1 0 :=
        ciInf_le (Set.finite_range _).bddBelow 0
      linarith [table1_y_le_x0_add_two j]
    · have hb : tropBeta (natDataCast table1Data) k j ≤
          (natDataCast table1Data k).1 1 - (natDataCast table1Data j).1 1 :=
        ciInf_le (Set.finite_range _).bddBelow 1
      linarith [table1_y_le_x1_add_one j]
  refine le_antisymm hle_top ?_
  fin_cases k
  · rw [tropCRSMaxVal_def, ciInf_unique, Fin.default_eq_zero]
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 3)
    rw [tropBeta_def]
    have hge : 0 ≤ ⨅ i : Fin 2, (natDataCast table1Data 0).1 i - (natDataCast table1Data 3).1 i :=
      le_ciInf fun i ↦ by fin_cases i <;> simp
    simp at hge ⊢; linarith
  · rw [tropCRSMaxVal_def, ciInf_unique, Fin.default_eq_zero]
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 6)
    rw [tropBeta_def]
    have hge : -2 ≤ ⨅ i : Fin 2, (natDataCast table1Data 1).1 i - (natDataCast table1Data 6).1 i :=
      le_ciInf fun i ↦ by fin_cases i <;> simp <;> norm_num
    simp at hge ⊢; linarith
  · simpa using zero_le_tropCRSMaxVal (by decide) (le_refl 1) (natDataCast table1Data) 2
  · simpa using zero_le_tropCRSMaxVal (by decide) (le_refl 1) (natDataCast table1Data) 3
  · rw [tropCRSMaxVal_def, ciInf_unique, Fin.default_eq_zero]
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 3)
    rw [tropBeta_def]
    have hge : 0 ≤ ⨅ i : Fin 2, (natDataCast table1Data 4).1 i - (natDataCast table1Data 3).1 i :=
      le_ciInf fun i ↦ by fin_cases i <;> simp; norm_num
    simp at hge ⊢; linarith
  · simpa using zero_le_tropCRSMaxVal (by decide) (le_refl 1) (natDataCast table1Data) 5
  · simpa using zero_le_tropCRSMaxVal (by decide) (le_refl 1) (natDataCast table1Data) 6

private lemma tropCRSMinVal_table1_eq (k : Fin 7) :
    tropCRSMinVal (natDataCast table1Data) k = if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
  have hle_top : tropCRSMinVal (natDataCast table1Data) k ≤
      if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
    rw [← table1_trop_upper_val k, tropCRSMinVal_def]
    refine le_min ?_ ?_
    · refine (ciInf_le (Set.finite_range _).bddBelow 0).trans (ciSup_le fun j ↦ ?_)
      rw [tropBetaConj_table1]; linarith [table1_y_le_x0_add_two j]
    · refine (ciInf_le (Set.finite_range _).bddBelow 1).trans (ciSup_le fun j ↦ ?_)
      rw [tropBetaConj_table1]; linarith [table1_y_le_x1_add_one j]
  refine le_antisymm hle_top ?_
  fin_cases k
  · rw [tropCRSMinVal_def]; refine le_ciInf fun i ↦ ?_
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 3)
    rw [tropBetaConj_table1]
    fin_cases i <;> simp <;> norm_num
  · rw [tropCRSMinVal_def]; refine le_ciInf fun i ↦ ?_
    fin_cases i
    · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 3)
      rw [tropBetaConj_table1]; simp; norm_num
    · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 2)
      rw [tropBetaConj_table1]; simp; norm_num
  · simpa using zero_le_tropCRSMinVal (by decide) (le_refl 1) (natDataCast table1Data) 2
  · simpa using zero_le_tropCRSMinVal (by decide) (le_refl 1) (natDataCast table1Data) 3
  · rw [tropCRSMinVal_def]; refine le_ciInf fun i ↦ ?_
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 3)
    rw [tropBetaConj_table1]
    fin_cases i <;> simp <;> norm_num
  · simpa using zero_le_tropCRSMinVal (by decide) (le_refl 1) (natDataCast table1Data) 5
  · simpa using zero_le_tropCRSMinVal (by decide) (le_refl 1) (natDataCast table1Data) 6

/-- Verification of Table 2 efficiency scores for all 7 firms under Max-Plus CRS
($\alpha = +\infty$), including input-output distance equality. -/
theorem table2_tropCRSTechMax_all (k : Fin 7) :
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMax (natDataCast table1Data)) = (if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0) ∧
    transInput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMax (natDataCast table1Data)) =
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMax (natDataCast table1Data)) := by
  have hout : transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMax (natDataCast table1Data)) = if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
    rw [transOutput_tropCRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) k,
      tropCRSMaxVal_table1_eq k]
    split_ifs <;> simp
  have hcap : tropCRSMaxVal (natDataCast table1Data) k ≤
      ⨅ i : Fin 2, (natDataCast table1Data k).1 i := by
    rw [tropCRSMaxVal_table1_eq k]
    refine le_trans ?_ (table1_one_le_ciInf_x k)
    split_ifs <;> norm_num
  have hin : transInput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMax (natDataCast table1Data)) =
      transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
        (tropCRSTechMax (natDataCast table1Data)) := by
    rw [transInput_tropCRSTechMax_eq_of_le (by decide) (le_refl 1)
      (natDataCast_nonneg table1Data) k hcap,
      transOutput_tropCRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) k]
  exact ⟨hout, hin⟩

/-- Verification of Table 2 efficiency scores for all 7 firms under Min-Plus CRS
($\alpha = -\infty$), including input-output distance equality. -/
theorem table2_tropCRSTechMin_all (k : Fin 7) :
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMin (natDataCast table1Data)) = (if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0) ∧
    transInput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMin (natDataCast table1Data)) =
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMin (natDataCast table1Data)) := by
  have hout : transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMin (natDataCast table1Data)) = if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
    rw [transOutput_tropCRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) k,
      tropCRSMinVal_table1_eq k]
    split_ifs <;> simp
  have hcap : tropCRSMinVal (natDataCast table1Data) k ≤
      ⨅ i : Fin 2, (natDataCast table1Data k).1 i := by
    rw [tropCRSMinVal_table1_eq k]
    refine le_trans ?_ (table1_one_le_ciInf_x k)
    split_ifs <;> norm_num
  have hin : transInput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropCRSTechMin (natDataCast table1Data)) =
      transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
        (tropCRSTechMin (natDataCast table1Data)) := by
    rw [transInput_tropCRSTechMin_eq_of_le (by decide) (le_refl 1)
      (natDataCast_nonneg table1Data) k hcap,
      transOutput_tropCRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) k]
  exact ⟨hout, hin⟩

private lemma tropVRSMaxOutputVal_table1_0 :
    1 ≤ tropVRSMaxOutputVal (natDataCast table1Data) 0 := by
  rw [tropVRSMaxOutputVal_def, ciInf_unique, Fin.default_eq_zero]
  have h0 : 0 ≤ tropBeta (natDataCast table1Data) 0 3 := by
    rw [tropBeta_def]
    exact le_ciInf fun i ↦ by fin_cases i <;> simp
  have hk := le_ciSup (Set.finite_range fun j : Fin 7 ↦
    -(natDataCast table1Data 0).2 0 + (natDataCast table1Data j).2 0 +
      min (tropBeta (natDataCast table1Data) 0 j) 0).bddAbove 3
  rw [min_eq_right h0] at hk
  simp at hk ⊢; linarith

private lemma tropVRSMaxOutputVal_table1_4 :
    1 ≤ tropVRSMaxOutputVal (natDataCast table1Data) 4 := by
  rw [tropVRSMaxOutputVal_def, ciInf_unique, Fin.default_eq_zero]
  have h0 : 0 ≤ tropBeta (natDataCast table1Data) 4 3 := by
    rw [tropBeta_def]
    exact le_ciInf fun i ↦ by fin_cases i <;> simp; norm_num
  have hk := le_ciSup (Set.finite_range fun j : Fin 7 ↦
    -(natDataCast table1Data 4).2 0 + (natDataCast table1Data j).2 0 +
      min (tropBeta (natDataCast table1Data) 4 j) 0).bddAbove 3
  rw [min_eq_right h0] at hk
  simp at hk ⊢; linarith

/-- Verification of Table 2 efficiency scores for all 7 firms under Max-Plus VRS
($\alpha = +\infty$). -/
theorem table2_tropVRSTechMax_all (k : Fin 7) :
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropVRSTechMax (natDataCast table1Data)) = if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
  have hle : transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropVRSTechMax (natDataCast table1Data)) ≤ if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 :=
    (transOutput_mono_tech _ _ (tropVRSTechMax_subset_tropCRSTechMax _)).trans_eq
      (table2_tropCRSTechMax_all k).1
  have hge : (if k = 0 ∨ k = 1 ∨ k = 4 then (1 : EReal) else 0) ≤
      transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
        (tropVRSTechMax (natDataCast table1Data)) := by
    rcases fin7_cases_or k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [transOutput_tropVRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 0]
      simpa using EReal.coe_le_coe_iff.mpr tropVRSMaxOutputVal_table1_0
    · simpa using (table2_firm2_output_scores.1).symm.le
    · rw [transOutput_tropVRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 2]
      simpa using EReal.coe_le_coe_iff.mpr
        (zero_le_tropVRSMaxOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 2)
    · rw [transOutput_tropVRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 3]
      simpa using EReal.coe_le_coe_iff.mpr
        (zero_le_tropVRSMaxOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 3)
    · rw [transOutput_tropVRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 4]
      simpa using EReal.coe_le_coe_iff.mpr tropVRSMaxOutputVal_table1_4
    · rw [transOutput_tropVRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 5]
      simpa using EReal.coe_le_coe_iff.mpr
        (zero_le_tropVRSMaxOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 5)
    · rw [transOutput_tropVRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 6]
      simpa using EReal.coe_le_coe_iff.mpr
        (zero_le_tropVRSMaxOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 6)
  exact le_antisymm hle hge

private lemma tropVRSMinOutputVal_table1_0 :
    1 ≤ tropVRSMinOutputVal (natDataCast table1Data) 0 := by
  rw [tropVRSMinOutputVal_def]; refine le_min (le_ciInf fun i ↦ ?_) ?_
  · have hk3 : (natDataCast table1Data 3).1 i ≤ (natDataCast table1Data 0).1 i := by
      fin_cases i <;> simp
    have : Nonempty {j : Fin 7 //
        (natDataCast table1Data j).1 i ≤ (natDataCast table1Data 0).1 i} := ⟨⟨3, hk3⟩⟩
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove ⟨3, hk3⟩)
    rw [tropBetaConj_table1]; fin_cases i <;> simp <;> norm_num
  · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 3)
    rw [tropBetaConj_table1]; simp; norm_num

private lemma tropVRSMinOutputVal_table1_4 :
    1 ≤ tropVRSMinOutputVal (natDataCast table1Data) 4 := by
  rw [tropVRSMinOutputVal_def]; refine le_min (le_ciInf fun i ↦ ?_) ?_
  · have hk3 : (natDataCast table1Data 3).1 i ≤ (natDataCast table1Data 4).1 i := by
      fin_cases i <;> simp; norm_num
    have : Nonempty {j : Fin 7 //
        (natDataCast table1Data j).1 i ≤ (natDataCast table1Data 4).1 i} := ⟨⟨3, hk3⟩⟩
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove ⟨3, hk3⟩)
    rw [tropBetaConj_table1]; fin_cases i <;> simp <;> norm_num
  · refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove 3)
    rw [tropBetaConj_table1]; simp; norm_num

/-- Verification of Table 2 efficiency scores for all 7 firms under Min-Plus VRS
($\alpha = -\infty$). -/
theorem table2_tropVRSTechMin_all (k : Fin 7) :
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropVRSTechMin (natDataCast table1Data)) = if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
  have hle : transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (tropVRSTechMin (natDataCast table1Data)) ≤ if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 :=
    (transOutput_mono_tech _ _ (tropVRSTechMin_subset_tropCRSTechMin _)).trans_eq
      (table2_tropCRSTechMin_all k).1
  have hge : (if k = 0 ∨ k = 1 ∨ k = 4 then (1 : EReal) else 0) ≤
      transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
        (tropVRSTechMin (natDataCast table1Data)) := by
    rcases fin7_cases_or k with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [transOutput_tropVRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 0]
      simpa using EReal.coe_le_coe_iff.mpr tropVRSMinOutputVal_table1_0
    · simpa using (table2_firm2_output_scores.2.1).symm.le
    · rw [transOutput_tropVRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 2]
      simpa using EReal.coe_le_coe_iff.mpr
        (zero_le_tropVRSMinOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 2)
    · rw [transOutput_tropVRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 3]
      simpa using EReal.coe_le_coe_iff.mpr
        (zero_le_tropVRSMinOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 3)
    · rw [transOutput_tropVRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 4]
      simpa using EReal.coe_le_coe_iff.mpr tropVRSMinOutputVal_table1_4
    · rw [transOutput_tropVRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 5]
      simpa using EReal.coe_le_coe_iff.mpr
        (zero_le_tropVRSMinOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 5)
    · rw [transOutput_tropVRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 6]
      simpa using EReal.coe_le_coe_iff.mpr
        (zero_le_tropVRSMinOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 6)
  exact le_antisymm hle hge

end TropicalTable2

section FDHAndDEATable2

/-- Verification of Table 2 output efficiency scores for all 7 firms under FDH. -/
theorem table2_fdhTech_output_all (k : Fin 7) :
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (fdhTech (natDataCast table1Data)) = if k = 0 ∨ k = 4 then 1 else 0 := by
  rw [transOutput_fdhTech_eq (le_refl 1) (natDataCast_nonneg table1Data) k]
  have hmem0 : (0 : ℝ) ≤ fdhOutputVal (natDataCast table1Data) k := by
    have : Nonempty {j : Fin 7 //
        ∀ i, (natDataCast table1Data j).1 i ≤ (natDataCast table1Data k).1 i} :=
      ⟨⟨k, fun _ ↦ le_rfl⟩⟩
    have h := le_ciSup (Set.finite_range fun j : {j : Fin 7 //
        ∀ i, (natDataCast table1Data j).1 i ≤ (natDataCast table1Data k).1 i} ↦
      ⨅ j' : Fin 1, (natDataCast table1Data j.1).2 j' -
        (natDataCast table1Data k).2 j').bddAbove ⟨k, fun _ ↦ le_rfl⟩
    simpa [fdhOutputVal_def] using h
  have hval : fdhOutputVal (natDataCast table1Data) k = if k = 0 ∨ k = 4 then 1 else 0 := by
    rcases fin7_cases_or k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [fdhOutputVal_def]
    · have : Nonempty {j : Fin 7 //
          ∀ i, (natDataCast table1Data j).1 i ≤ (natDataCast table1Data 0).1 i} :=
        ⟨⟨0, fun _ ↦ le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun ⟨j, hj⟩ ↦ ?_) ?_
      · rw [ciInf_unique, Fin.default_eq_zero]
        have hj0 := hj 0
        fin_cases j <;> simp at hj0 ⊢; linarith
      · have hj3 : ∀ i, (natDataCast table1Data 3).1 i ≤ (natDataCast table1Data 0).1 i :=
          fun i ↦ by fin_cases i <;> simp
        refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove ⟨3, hj3⟩)
        rw [ciInf_unique, Fin.default_eq_zero]; simp; norm_num
    · have : Nonempty {j : Fin 7 //
          ∀ i, (natDataCast table1Data j).1 i ≤ (natDataCast table1Data 1).1 i} :=
        ⟨⟨1, fun _ ↦ le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun ⟨j, hj⟩ ↦ ?_) (by simpa [fdhOutputVal_def] using hmem0)
      rw [ciInf_unique, Fin.default_eq_zero]
      have hj0 := hj 0; have hj1 := hj 1
      fin_cases j <;> simp at hj0 hj1 ⊢ <;> linarith
    · have : Nonempty {j : Fin 7 //
          ∀ i, (natDataCast table1Data j).1 i ≤ (natDataCast table1Data 2).1 i} :=
        ⟨⟨2, fun _ ↦ le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun ⟨j, hj⟩ ↦ ?_) (by simpa [fdhOutputVal_def] using hmem0)
      rw [ciInf_unique, Fin.default_eq_zero]
      have hj1 := hj 1
      fin_cases j <;> simp at hj1 ⊢
    · have : Nonempty {j : Fin 7 //
          ∀ i, (natDataCast table1Data j).1 i ≤ (natDataCast table1Data 3).1 i} :=
        ⟨⟨3, fun _ ↦ le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun ⟨j, hj⟩ ↦ ?_) (by simpa [fdhOutputVal_def] using hmem0)
      rw [ciInf_unique, Fin.default_eq_zero]
      have hj0 := hj 0
      fin_cases j <;> simp at hj0 ⊢ <;> linarith
    · have : Nonempty {j : Fin 7 //
          ∀ i, (natDataCast table1Data j).1 i ≤ (natDataCast table1Data 4).1 i} :=
        ⟨⟨4, fun _ ↦ le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun ⟨j, hj⟩ ↦ ?_) ?_
      · rw [ciInf_unique, Fin.default_eq_zero]
        have hj0 := hj 0
        fin_cases j <;> simp at hj0 ⊢; linarith
      · have hj3 : ∀ i, (natDataCast table1Data 3).1 i ≤ (natDataCast table1Data 4).1 i :=
          fun i ↦ by fin_cases i <;> simp; norm_num
        refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove ⟨3, hj3⟩)
        rw [ciInf_unique, Fin.default_eq_zero]; simp; norm_num
    · have : Nonempty {j : Fin 7 //
          ∀ i, (natDataCast table1Data j).1 i ≤ (natDataCast table1Data 5).1 i} :=
        ⟨⟨5, fun _ ↦ le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun ⟨j, hj⟩ ↦ ?_) (by simpa [fdhOutputVal_def] using hmem0)
      rw [ciInf_unique, Fin.default_eq_zero]
      have hj1 := hj 1
      fin_cases j <;> simp at hj1 ⊢ <;> linarith
    · have : Nonempty {j : Fin 7 //
          ∀ i, (natDataCast table1Data j).1 i ≤ (natDataCast table1Data 6).1 i} :=
        ⟨⟨6, fun _ ↦ le_rfl⟩⟩
      refine le_antisymm (ciSup_le fun ⟨j, hj⟩ ↦ ?_) (by simpa [fdhOutputVal_def] using hmem0)
      rw [ciInf_unique, Fin.default_eq_zero]
      fin_cases j <;> simp <;> norm_num
  rw [hval]; split_ifs <;> simp

/-- Verification of all 7 firms having zero FDH input translation distance (§5.5). -/
theorem table2_fdhTech_input_all (k : Fin 7) :
    transInput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (fdhTech (natDataCast table1Data)) = 0 := by
  rw [transInput_fdhTech_eq (by decide) (natDataCast_nonneg table1Data) k]
  have : Nonempty {j : Fin 7 //
      ∀ j', (natDataCast table1Data k).2 j' ≤ (natDataCast table1Data j).2 j'} :=
    ⟨⟨k, fun _ ↦ le_rfl⟩⟩
  have hmem0 : (0 : ℝ) ≤ fdhInputVal (natDataCast table1Data) k := by
    have h := le_ciSup (Set.finite_range fun j : {j : Fin 7 //
        ∀ j', (natDataCast table1Data k).2 j' ≤ (natDataCast table1Data j).2 j'} ↦
      ⨅ i : Fin 2, (natDataCast table1Data k).1 i -
        (natDataCast table1Data j.1).1 i).bddAbove ⟨k, fun _ ↦ le_rfl⟩
    simpa [fdhInputVal_def] using h
  have hle0 : fdhInputVal (natDataCast table1Data) k ≤ 0 := by
    fin_cases k <;> rw [fdhInputVal_def] <;> refine ciSup_le fun ⟨j, hj⟩ ↦ ?_
    · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by
        have hx := table1_one_le_x j 0; simp at hx ⊢; linarith)
    · fin_cases j
      · exact (ciInf_le (Set.finite_range _).bddBelow 1).trans (by simp; norm_num)
      · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by simp)
      · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by simp)
      · exact (ciInf_le (Set.finite_range _).bddBelow 1).trans (by simp; norm_num)
      · exact (ciInf_le (Set.finite_range _).bddBelow 1).trans (by simp; norm_num)
      · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by simp; norm_num)
      · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by simp; norm_num)
    · exact (ciInf_le (Set.finite_range _).bddBelow 1).trans (by
        have hx := table1_one_le_x j 1; simp at hx ⊢; linarith)
    · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by
        have hx := table1_one_le_x j 0; simp at hx ⊢; linarith)
    · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by
        have hx := table1_one_le_x j 0; simp at hx ⊢; linarith)
    · have hj0 := hj 0
      fin_cases j
      · simp at hj0; linarith
      · simp at hj0; linarith
      · simp at hj0; linarith
      · exact (ciInf_le (Set.finite_range _).bddBelow 1).trans (by simp; norm_num)
      · simp at hj0; linarith
      · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by simp)
      · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by simp; norm_num)
    · have hj0 := hj 0
      fin_cases j
      · simp at hj0; linarith
      · simp at hj0; linarith
      · simp at hj0; linarith
      · simp at hj0; linarith
      · simp at hj0; linarith
      · simp at hj0; linarith
      · exact (ciInf_le (Set.finite_range _).bddBelow 0).trans (by simp)
  rw [le_antisymm hle0 hmem0]; norm_cast

private lemma sum_fin7 (f : Fin 7 → ℝ) :
    ∑ k : Fin 7, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have huniv : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  rw [huniv]
  simp only [Finset.mem_insert, Fin.isValue, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

/-- Verification of Convex DEA VRS output translation scores for all 7 firms on Table 1 data
(including the exact value `5 / 7` for Firm 2). -/
theorem table2_deaVRSTech_output_all (k : Fin 7) :
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (deaVRSTech (natDataCast table1Data)) =
      if k = 0 ∨ k = 4 then 1 else if k = 1 then ((5 / 7 : ℝ) : EReal) else 0 := by
  have hmem_self : natDataCast table1Data k ∈ deaVRSTech (natDataCast table1Data) :=
    range_subset_deaVRSTech (natDataCast table1Data) (natDataCast_nonneg table1Data) ⟨k, rfl⟩
  have hnonneg : (0 : EReal) ≤ transOutput (natDataCast table1Data k).1
      (natDataCast table1Data k).2 (deaVRSTech (natDataCast table1Data)) :=
    transOutput_nonneg_of_mem hmem_self
  have hle_three_x0 : ∀ {k₀ : Fin 7} {delta : ℝ},
      ((natDataCast table1Data k₀).1, (fun j ↦ (natDataCast table1Data k₀).2 j + delta)) ∈
        deaVRSTech (natDataCast table1Data) →
      delta ≤ 3 * (natDataCast table1Data k₀).1 0 - (natDataCast table1Data k₀).2 0 := by
    intro k₀ delta hmem
    obtain ⟨_, _, t, ht, _, hle, hge⟩ := mem_deaVRSTech_iff.mp hmem
    have hy0 : (natDataCast table1Data k₀).2 0 + delta ≤
        ∑ j, t j * (natDataCast table1Data j).2 0 := hge 0
    have hsum_le : ∑ j : Fin 7, t j * (natDataCast table1Data j).2 0 ≤
        ∑ j : Fin 7, t j * (3 * (natDataCast table1Data j).1 0) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (table1_y_le_three_x0 j) (ht j)
    have hfac : ∑ j : Fin 7, t j * (3 * (natDataCast table1Data j).1 0) =
        3 * ∑ j : Fin 7, t j * (natDataCast table1Data j).1 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hle 0]
  have hle_x1_add1 : ∀ {k₀ : Fin 7} {delta : ℝ},
      ((natDataCast table1Data k₀).1, (fun j ↦ (natDataCast table1Data k₀).2 j + delta)) ∈
        deaVRSTech (natDataCast table1Data) →
      delta ≤ (natDataCast table1Data k₀).1 1 + 1 - (natDataCast table1Data k₀).2 0 := by
    intro k₀ delta hmem
    obtain ⟨_, _, t, ht, hs1, hle, hge⟩ := mem_deaVRSTech_iff.mp hmem
    have hy0 : (natDataCast table1Data k₀).2 0 + delta ≤
        ∑ j, t j * (natDataCast table1Data j).2 0 := hge 0
    have hsum_le : ∑ j : Fin 7, t j * (natDataCast table1Data j).2 0 ≤
        ∑ j : Fin 7, t j * ((natDataCast table1Data j).1 1 + 1) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (table1_y_le_x1_add_one j) (ht j)
    have hfac : ∑ j : Fin 7, t j * ((natDataCast table1Data j).1 1 + 1) =
        (∑ j : Fin 7, t j * (natDataCast table1Data j).1 1) + ∑ j : Fin 7, t j := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib]
    linarith [hle 1]
  fin_cases k
  · refine le_antisymm (sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_)
      (le_transOutput_of_mem ?_)
    · have h := hle_three_x0 hmem; simp at h; linarith
    · refine mem_deaVRSTech_iff.mpr ⟨(natDataCast_nonneg table1Data 0).1,
        fun j ↦ by fin_cases j; simp; norm_num,
        fun j ↦ if j = 3 then 1 else 0,
        fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp,
        fun i ↦ by fin_cases i <;> simp,
        fun j ↦ by fin_cases j; simp; norm_num⟩
  · refine le_antisymm (sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_)
      (le_transOutput_of_mem ?_)
    · obtain ⟨_, _, t, ht, hs1, hle, hge⟩ := mem_deaVRSTech_iff.mp hmem
      have hy0 : (2 : ℝ) + delta ≤ ∑ j, t j * (natDataCast table1Data j).2 0 := by
        simpa using hge 0
      have hsum_le : ∑ j : Fin 7, t j * (natDataCast table1Data j).2 0 ≤
          ∑ j : Fin 7, t j * ((3 / 7 : ℝ) * (natDataCast table1Data j).1 0 +
            (5 / 7 : ℝ) * (natDataCast table1Data j).1 1 + 3 / 7) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (table1_dea_dual j) (ht j)
      have hfac : ∑ j : Fin 7, t j * ((3 / 7 : ℝ) * (natDataCast table1Data j).1 0 +
            (5 / 7 : ℝ) * (natDataCast table1Data j).1 1 + 3 / 7) =
          (3 / 7 : ℝ) * (∑ j : Fin 7, t j * (natDataCast table1Data j).1 0) +
          (5 / 7 : ℝ) * (∑ j : Fin 7, t j * (natDataCast table1Data j).1 1) +
          (3 / 7 : ℝ) * (∑ j : Fin 7, t j) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hx0 : ∑ j, t j * (natDataCast table1Data j).1 0 ≤ 2 := by
        simpa using hle 0
      have hx1 : ∑ j, t j * (natDataCast table1Data j).1 1 ≤ 2 := by
        simpa using hle 1
      linarith
    · refine mem_deaVRSTech_iff.mpr ⟨(natDataCast_nonneg table1Data 1).1,
        fun j ↦ by fin_cases j; simp; norm_num,
        ![0, 0, 4 / 7, 2 / 7, 0, 0, 1 / 7],
        fun j ↦ by fin_cases j <;> norm_num, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp [sum_fin7]; norm_num
      · fin_cases i <;> simp [sum_fin7] <;> norm_num
      · fin_cases j; simp [sum_fin7]; norm_num
  · refine le_antisymm (sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_)
      (by simpa using hnonneg)
    have h := hle_x1_add1 hmem; simp at h; linarith
  · refine le_antisymm (sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_)
      (by simpa using hnonneg)
    have h := hle_three_x0 hmem; simp at h; linarith
  · refine le_antisymm (sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_)
      (le_transOutput_of_mem ?_)
    · have h := hle_three_x0 hmem; simp at h; linarith
    · refine mem_deaVRSTech_iff.mpr ⟨(natDataCast_nonneg table1Data 4).1,
        fun j ↦ by fin_cases j; simp; norm_num,
        fun j ↦ if j = 3 then 1 else 0,
        fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp,
        fun i ↦ by fin_cases i <;> simp; norm_num,
        fun j ↦ by fin_cases j; simp; norm_num⟩
  · refine le_antisymm (sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_)
      (by simpa using hnonneg)
    have h := hle_x1_add1 hmem; simp at h; linarith
  · refine le_antisymm (sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_)
      (by simpa using hnonneg)
    have h := hle_x1_add1 hmem; simp at h; linarith

end FDHAndDEATable2

section QuantizedTable2

private lemma quantizedCRSTech_coord_bound {l m n : ℕ} {α : ℝ} (hα : α ≠ 0)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ quantizedCRSTech α A) (i : Fin m) (j : Fin n) {c : ℝ}
    (hA : ∀ k, (A k).2 j ≤ (A k).1 i + c) : p.2 j ≤ p.1 i + c := by
  obtain ⟨_, _, s, hs0, hspos, hle, hge⟩ := mem_quantizedCRSTech_iff.mp hp
  have hSx := sum_mul_exp_pos hs0 hspos (fun k ↦ α * (A k).1 i)
  have hSy := sum_mul_exp_pos hs0 hspos (fun k ↦ α * (A k).2 j)
  have hxi := hle i
  have hyj := hge j
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have h1 : Real.exp (α * p.1 i) ≤ ∑ k, s k * Real.exp (α * (A k).1 i) := by
      have h' : α * p.1 i ≤ Real.log (∑ k, s k * Real.exp (α * (A k).1 i)) := by
        rw [one_div_mul_eq_div, div_le_iff_of_neg hneg] at hxi; linarith
      exact (Real.exp_le_exp.mpr h').trans_eq (Real.exp_log hSx)
    have h2 : ∑ k, s k * Real.exp (α * (A k).2 j) ≤ Real.exp (α * p.2 j) := by
      have h' : Real.log (∑ k, s k * Real.exp (α * (A k).2 j)) ≤ α * p.2 j := by
        rw [one_div_mul_eq_div, le_div_iff_of_neg hneg] at hyj; linarith
      exact (Real.exp_log hSy).symm.trans_le (Real.exp_le_exp.mpr h')
    have hsum : Real.exp (α * c) * ∑ k, s k * Real.exp (α * (A k).1 i) ≤
        ∑ k, s k * Real.exp (α * (A k).2 j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hmul : s k * (Real.exp (α * c) * Real.exp (α * (A k).1 i)) ≤
          s k * Real.exp (α * (A k).2 j) :=
        mul_le_mul_of_nonneg_left (by
          rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
          exact mul_le_mul_of_nonpos_left (by linarith [hA k]) hneg.le) (hs0 k)
      linarith
    have hexp : Real.exp (α * (p.1 i + c)) ≤ Real.exp (α * p.2 j) := by
      calc Real.exp (α * (p.1 i + c)) = Real.exp (α * c) * Real.exp (α * p.1 i) := by
            rw [mul_add, Real.exp_add, mul_comm]
        _ ≤ Real.exp (α * c) * ∑ k, s k * Real.exp (α * (A k).1 i) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ ≤ Real.exp (α * p.2 j) := hsum.trans h2
    have hmul := Real.exp_le_exp.mp hexp
    nlinarith
  · have h1 : ∑ k, s k * Real.exp (α * (A k).1 i) ≤ Real.exp (α * p.1 i) := by
      have h' : Real.log (∑ k, s k * Real.exp (α * (A k).1 i)) ≤ α * p.1 i := by
        rw [one_div_mul_eq_div, div_le_iff₀ hpos] at hxi; linarith
      exact (Real.exp_log hSx).symm.trans_le (Real.exp_le_exp.mpr h')
    have h2 : Real.exp (α * p.2 j) ≤ ∑ k, s k * Real.exp (α * (A k).2 j) := by
      have h' : α * p.2 j ≤ Real.log (∑ k, s k * Real.exp (α * (A k).2 j)) := by
        rw [one_div_mul_eq_div, le_div_iff₀ hpos] at hyj; linarith
      exact (Real.exp_le_exp.mpr h').trans_eq (Real.exp_log hSy)
    have hsum : ∑ k, s k * Real.exp (α * (A k).2 j) ≤
        Real.exp (α * c) * ∑ k, s k * Real.exp (α * (A k).1 i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hmul : s k * Real.exp (α * (A k).2 j) ≤
          s k * (Real.exp (α * c) * Real.exp (α * (A k).1 i)) :=
        mul_le_mul_of_nonneg_left (by
          rw [← Real.exp_add, ← mul_add, Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left (by linarith [hA k]) hpos.le) (hs0 k)
      linarith
    have hexp : Real.exp (α * p.2 j) ≤ Real.exp (α * (p.1 i + c)) := by
      calc Real.exp (α * p.2 j) ≤ Real.exp (α * c) * ∑ k, s k * Real.exp (α * (A k).1 i) :=
            h2.trans hsum
        _ ≤ Real.exp (α * c) * Real.exp (α * p.1 i) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (α * (p.1 i + c)) := by rw [mul_add, Real.exp_add, mul_comm]
    exact le_of_mul_le_mul_left (Real.exp_le_exp.mp hexp) hpos

private lemma mem_quantizedVRSTech_self {l m n : ℕ} (α : ℝ) (hα : α ≠ 0)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    A kbar ∈ quantizedVRSTech α A := by
  classical
  refine mem_quantizedVRSTech_iff.mpr ⟨(hA kbar).1, (hA kbar).2,
    fun k ↦ if k = kbar then 1 else 0,
    fun k ↦ by dsimp only; split_ifs <;> norm_num, by simp, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [one_div, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Real.log_exp]
    rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]
  · simp only [one_div, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Real.log_exp]
    rw [← mul_assoc, inv_mul_cancel₀ hα, one_mul]

private lemma quantizedCRSTech_table1_upper {α : ℝ} (hα : α ≠ 0) (k : Fin 7) :
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (quantizedCRSTech α (natDataCast table1Data)) ≤
        (if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0) ∧
    transInput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (quantizedCRSTech α (natDataCast table1Data)) ≤
        (if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0) := by
  have h1 : ∀ {delta : ℝ},
      ((natDataCast table1Data k).1, (fun j ↦ (natDataCast table1Data k).2 j + delta)) ∈
        quantizedCRSTech α (natDataCast table1Data) →
      delta ≤ if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
    intro delta hmem
    have hb0 := quantizedCRSTech_coord_bound hα hmem 0 0 table1_y_le_x0_add_two
    have hb1 := quantizedCRSTech_coord_bound hα hmem 1 0 table1_y_le_x1_add_one
    dsimp only at hb0 hb1
    fin_cases k <;> simp at hb0 hb1 ⊢ <;> linarith
  have h2 : ∀ {delta : ℝ},
      ((fun i ↦ (natDataCast table1Data k).1 i - delta), (natDataCast table1Data k).2) ∈
        quantizedCRSTech α (natDataCast table1Data) →
      delta ≤ if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0 := by
    intro delta hmem
    have hb0 := quantizedCRSTech_coord_bound hα hmem 0 0 table1_y_le_x0_add_two
    have hb1 := quantizedCRSTech_coord_bound hα hmem 1 0 table1_y_le_x1_add_one
    dsimp only at hb0 hb1
    fin_cases k <;> simp at hb0 hb1 ⊢ <;> linarith
  refine ⟨sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ ?_, sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ ?_⟩
  · have := EReal.coe_le_coe_iff.mpr (h1 hmem); split_ifs at this ⊢ <;> simpa using this
  · have := EReal.coe_le_coe_iff.mpr (h2 hmem); split_ifs at this ⊢ <;> simpa using this

private lemma one_div_mul_log_exp_mul_eq {α u v w : ℝ} (hα : α ≠ 0) (h : u + v = α * w) :
    (1 / α) * Real.log (Real.exp u * Real.exp v) = w := by
  rw [← Real.exp_add, h, Real.log_exp, one_div, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]

/-- Verification of Table 2 efficiency scores and input-output distance equality for all 7 firms
under Quantized CRS for every $\alpha \neq 0$. -/
theorem table2_quantizedCRSTech_all {α : ℝ} (hα : α ≠ 0) (k : Fin 7) :
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (quantizedCRSTech α (natDataCast table1Data)) = (if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0) ∧
    transInput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (quantizedCRSTech α (natDataCast table1Data)) =
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (quantizedCRSTech α (natDataCast table1Data)) := by
  obtain ⟨hout_le, hin_le⟩ := quantizedCRSTech_table1_upper hα k
  have hself : natDataCast table1Data k ∈ quantizedCRSTech α (natDataCast table1Data) :=
    quantizedVRSTech_subset_quantizedCRSTech α _
      (mem_quantizedVRSTech_self α hα (natDataCast_nonneg table1Data) k)
  have hout_ge : (if k = 0 ∨ k = 1 ∨ k = 4 then (1 : EReal) else 0) ≤
      transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
        (quantizedCRSTech α (natDataCast table1Data)) := by
    fin_cases k
    · refine le_transOutput_of_mem (quantizedVRSTech_subset_quantizedCRSTech α _ ?_)
      refine mem_quantizedVRSTech_iff.mpr ⟨(natDataCast_nonneg table1Data 0).1,
        fun j ↦ by fin_cases j; simp; norm_num,
        fun j ↦ if j = 3 then 1 else 0,
        fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Real.log_exp]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
        fin_cases i <;> simp
      · fin_cases j
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Real.log_exp]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
        simp; norm_num
    · refine le_transOutput_of_mem (mem_quantizedCRSTech_iff.mpr ?_)
      refine ⟨(natDataCast_nonneg table1Data 1).1,
        fun j ↦ by fin_cases j; simp; norm_num,
        fun j ↦ if j = 6 then Real.exp (-2 * α) else 0,
        fun j ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl],
        ⟨6, by simp [Real.exp_pos]⟩, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [one_div_mul_log_exp_mul_eq hα (w := 2) (by
          fin_cases i <;> simp <;> ring)]
        fin_cases i <;> simp
      · fin_cases j
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [one_div_mul_log_exp_mul_eq hα (w := 3) (by simp; ring)]
        simp; norm_num
    · simpa using transOutput_nonneg_of_mem hself
    · simpa using transOutput_nonneg_of_mem hself
    · refine le_transOutput_of_mem (quantizedVRSTech_subset_quantizedCRSTech α _ ?_)
      refine mem_quantizedVRSTech_iff.mpr ⟨(natDataCast_nonneg table1Data 4).1,
        fun j ↦ by fin_cases j; simp; norm_num,
        fun j ↦ if j = 3 then 1 else 0,
        fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Real.log_exp]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
        fin_cases i <;> simp; norm_num
      · fin_cases j
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Real.log_exp]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
        simp; norm_num
    · simpa using transOutput_nonneg_of_mem hself
    · simpa using transOutput_nonneg_of_mem hself
  have hin_ge : (if k = 0 ∨ k = 1 ∨ k = 4 then (1 : EReal) else 0) ≤
      transInput (natDataCast table1Data k).1 (natDataCast table1Data k).2
        (quantizedCRSTech α (natDataCast table1Data)) := by
    fin_cases k
    · refine le_transInput_of_mem (mem_quantizedCRSTech_iff.mpr ?_)
      refine ⟨fun i ↦ by fin_cases i <;> simp,
        (natDataCast_nonneg table1Data 0).2,
        fun j ↦ if j = 3 then Real.exp (-1 * α) else 0,
        fun j ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl],
        ⟨3, by simp [Real.exp_pos]⟩, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        fin_cases i
        · rw [one_div_mul_log_exp_mul_eq hα (w := 0) (by simp)]
          simp
        · rw [one_div_mul_log_exp_mul_eq hα (w := 2) (by simp; ring)]
          simp; norm_num
      · fin_cases j
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [one_div_mul_log_exp_mul_eq hα (w := 2) (by simp; ring)]
        simp
    · refine le_transInput_of_mem (mem_quantizedCRSTech_iff.mpr ?_)
      refine ⟨fun i ↦ by fin_cases i <;> simp,
        (natDataCast_nonneg table1Data 1).2,
        fun j ↦ if j = 6 then Real.exp (-3 * α) else 0,
        fun j ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl],
        ⟨6, by simp [Real.exp_pos]⟩, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [one_div_mul_log_exp_mul_eq hα (w := 1) (by
          fin_cases i <;> simp <;> ring)]
        fin_cases i <;> simp <;> norm_num
      · fin_cases j
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [one_div_mul_log_exp_mul_eq hα (w := 2) (by simp; ring)]
        simp
    · simpa using transInput_nonneg_of_mem hself
    · simpa using transInput_nonneg_of_mem hself
    · refine le_transInput_of_mem (mem_quantizedCRSTech_iff.mpr ?_)
      refine ⟨fun i ↦ by fin_cases i <;> simp,
        (natDataCast_nonneg table1Data 4).2,
        fun j ↦ if j = 3 then Real.exp (-1 * α) else 0,
        fun j ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl],
        ⟨3, by simp [Real.exp_pos]⟩, fun i ↦ ?_, fun j ↦ ?_⟩
      · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        fin_cases i
        · rw [one_div_mul_log_exp_mul_eq hα (w := 0) (by simp)]
          simp
        · rw [one_div_mul_log_exp_mul_eq hα (w := 2) (by simp; ring)]
          simp; norm_num
      · fin_cases j
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [one_div_mul_log_exp_mul_eq hα (w := 2) (by simp; ring)]
        simp
    · simpa using transInput_nonneg_of_mem hself
    · simpa using transInput_nonneg_of_mem hself
  have hout := le_antisymm hout_le hout_ge
  have hin := le_antisymm hin_le hin_ge
  exact ⟨hout, hin.trans hout.symm⟩

/-- Verification of exact Quantized VRS efficiency scores for Firms 1, 3, 4, 5, 6, 7 across all
$\alpha \neq 0$. -/
theorem table2_quantizedVRSTech_exact_firms {α : ℝ} (hα : α ≠ 0) (k : Fin 7) (hk : k ≠ 1) :
    transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (quantizedVRSTech α (natDataCast table1Data)) = if k = 0 ∨ k = 4 then 1 else 0 := by
  have hle : transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
      (quantizedVRSTech α (natDataCast table1Data)) ≤ if k = 0 ∨ k = 4 then 1 else 0 := by
    have hm := (transOutput_mono_tech _ _ (quantizedVRSTech_subset_quantizedCRSTech α _)).trans_eq
      (table2_quantizedCRSTech_all hα k).1
    simpa [hk] using hm
  have hself := mem_quantizedVRSTech_self α hα (natDataCast_nonneg table1Data) k
  have hge : (if k = 0 ∨ k = 4 then (1 : EReal) else 0) ≤
      transOutput (natDataCast table1Data k).1 (natDataCast table1Data k).2
        (quantizedVRSTech α (natDataCast table1Data)) := by
    fin_cases k
    · refine le_transOutput_of_mem (mem_quantizedVRSTech_iff.mpr
        ⟨(natDataCast_nonneg table1Data 0).1, fun j ↦ by fin_cases j; simp; norm_num,
        fun j ↦ if j = 3 then 1 else 0,
        fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp, fun i ↦ ?_, fun j ↦ ?_⟩)
      · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Real.log_exp]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
        fin_cases i <;> simp
      · fin_cases j
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Real.log_exp]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
        simp; norm_num
    · exact absurd rfl hk
    · simpa using transOutput_nonneg_of_mem hself
    · simpa using transOutput_nonneg_of_mem hself
    · refine le_transOutput_of_mem (mem_quantizedVRSTech_iff.mpr
        ⟨(natDataCast_nonneg table1Data 4).1, fun j ↦ by fin_cases j; simp; norm_num,
        fun j ↦ if j = 3 then 1 else 0,
        fun j ↦ by dsimp only; split_ifs <;> norm_num, by simp, fun i ↦ ?_, fun j ↦ ?_⟩)
      · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Real.log_exp]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
        fin_cases i <;> simp; norm_num
      · fin_cases j
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Real.log_exp]
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hα, one_mul]
        simp; norm_num
    · simpa using transOutput_nonneg_of_mem hself
    · simpa using transOutput_nonneg_of_mem hself
  exact le_antisymm hle hge

private lemma firm2_not_mem_quantizedVRSTech {α : ℝ} (hα : α ≠ 0) :
    ((![2, 2], ![3]) : (Fin 2 → ℝ) × (Fin 1 → ℝ)) ∉
      quantizedVRSTech α (natDataCast table1Data) := by
  rintro ⟨_, _, s, hs0, hs1, hle, hge⟩
  have hspos := exists_pos_of_sum_eq_one hs0 hs1
  have hSx0 := sum_mul_exp_pos hs0 hspos (fun k ↦ α * (natDataCast table1Data k).1 0)
  have hSx1 := sum_mul_exp_pos hs0 hspos (fun k ↦ α * (natDataCast table1Data k).1 1)
  have hSy := sum_mul_exp_pos hs0 hspos (fun k ↦ α * (natDataCast table1Data k).2 0)
  have hi0 := hle 0
  have hi1 := hle 1
  have hj0 := hge 0
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hi0 hi1 hj0
  have hvanish : ∀ k, k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4 → s k = 0 := by
    intro k hk
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have h1 : Real.exp (2 * α) ≤ ∑ j, s j * Real.exp (α * (natDataCast table1Data j).1 1) := by
        have h' : 2 * α ≤ Real.log (∑ j, s j * Real.exp (α * (natDataCast table1Data j).1 1)) := by
          rw [one_div_mul_eq_div, div_le_iff_of_neg hneg] at hi1; linarith
        exact (Real.exp_le_exp.mpr h').trans_eq (Real.exp_log hSx1)
      have h2 : ∑ j, s j * Real.exp (α * (natDataCast table1Data j).2 0) ≤ Real.exp (3 * α) := by
        have h' : Real.log (∑ j, s j * Real.exp (α * (natDataCast table1Data j).2 0)) ≤ 3 * α := by
          rw [one_div_mul_eq_div, le_div_iff_of_neg hneg] at hj0; linarith
        exact (Real.exp_log hSy).symm.trans_le (Real.exp_le_exp.mpr h')
      have hmul1 : Real.exp (3 * α) ≤
          ∑ j, s j * Real.exp (α * ((natDataCast table1Data j).1 1 + 1)) := by
        calc Real.exp (3 * α) = Real.exp α * Real.exp (2 * α) := by rw [← Real.exp_add]; ring_nf
          _ ≤ Real.exp α * ∑ j, s j * Real.exp (α * (natDataCast table1Data j).1 1) :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = ∑ j, s j * Real.exp (α * ((natDataCast table1Data j).1 1 + 1)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_left_comm, ← Real.exp_add, mul_add, mul_one, add_comm]
      have hdiff_le : ∑ j : Fin 7, s j * (Real.exp (α * (natDataCast table1Data j).2 0) -
          Real.exp (α * ((natDataCast table1Data j).1 1 + 1))) ≤ 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos]; exact h2.trans hmul1
      have hdiff_nn : ∀ j ∈ Finset.univ, 0 ≤ s j * (Real.exp (α * (natDataCast table1Data j).2 0) -
          Real.exp (α * ((natDataCast table1Data j).1 1 + 1))) := fun j _ ↦
        mul_nonneg (hs0 j) (sub_nonneg.mpr (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (table1_y_le_x1_add_one j) hneg.le)))
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp
        (le_antisymm hdiff_le (Finset.sum_nonneg hdiff_nn)) k (Finset.mem_univ k)
      have hlt : Real.exp (α * ((natDataCast table1Data k).1 1 + 1)) <
          Real.exp (α * (natDataCast table1Data k).2 0) :=
        Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left (table1_y_lt_x1_add_one hk) hneg)
      exact (mul_eq_zero.mp hterm).resolve_right (sub_pos.mpr hlt).ne'
    · have h1 : ∑ j, s j * Real.exp (α * (natDataCast table1Data j).1 1) ≤ Real.exp (2 * α) := by
        have h' : Real.log (∑ j, s j * Real.exp (α * (natDataCast table1Data j).1 1)) ≤ 2 * α := by
          rw [one_div_mul_eq_div, div_le_iff₀ hpos] at hi1; linarith
        exact (Real.exp_log hSx1).symm.trans_le (Real.exp_le_exp.mpr h')
      have h2 : Real.exp (3 * α) ≤ ∑ j, s j * Real.exp (α * (natDataCast table1Data j).2 0) := by
        have h' : 3 * α ≤ Real.log (∑ j, s j * Real.exp (α * (natDataCast table1Data j).2 0)) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hpos] at hj0; linarith
        exact (Real.exp_le_exp.mpr h').trans_eq (Real.exp_log hSy)
      have hmul1 : ∑ j, s j * Real.exp (α * ((natDataCast table1Data j).1 1 + 1)) ≤
          Real.exp (3 * α) := by
        calc ∑ j, s j * Real.exp (α * ((natDataCast table1Data j).1 1 + 1)) =
              Real.exp α * ∑ j, s j * Real.exp (α * (natDataCast table1Data j).1 1) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_left_comm, ← Real.exp_add, mul_add, mul_one, add_comm]
          _ ≤ Real.exp α * Real.exp (2 * α) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ = Real.exp (3 * α) := by rw [← Real.exp_add]; ring_nf
      have hdiff_le : ∑ j : Fin 7, s j * (Real.exp (α * ((natDataCast table1Data j).1 1 + 1)) -
          Real.exp (α * (natDataCast table1Data j).2 0)) ≤ 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, sub_nonpos]; exact hmul1.trans h2
      have hdiff_nn : ∀ j ∈ Finset.univ, 0 ≤ s j *
          (Real.exp (α * ((natDataCast table1Data j).1 1 + 1)) -
            Real.exp (α * (natDataCast table1Data j).2 0)) := fun j _ ↦
        mul_nonneg (hs0 j) (sub_nonneg.mpr (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (table1_y_le_x1_add_one j) hpos.le)))
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp
        (le_antisymm hdiff_le (Finset.sum_nonneg hdiff_nn)) k (Finset.mem_univ k)
      have hlt : Real.exp (α * (natDataCast table1Data k).2 0) <
          Real.exp (α * ((natDataCast table1Data k).1 1 + 1)) :=
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (table1_y_lt_x1_add_one hk) hpos)
      exact (mul_eq_zero.mp hterm).resolve_right (sub_pos.mpr hlt).ne'
  have hs0' : s 0 = 0 := hvanish 0 (Or.inl rfl)
  have hs1' : s 1 = 0 := hvanish 1 (Or.inr (Or.inl rfl))
  have hs3' : s 3 = 0 := hvanish 3 (Or.inr (Or.inr (Or.inl rfl)))
  have hs4' : s 4 = 0 := hvanish 4 (Or.inr (Or.inr (Or.inr rfl)))
  have hsum256 : s 2 + s 5 + s 6 = 1 := by
    rw [sum_fin7] at hs1; linarith
  have hSx0_eq : ∑ j, s j * Real.exp (α * (natDataCast table1Data j).1 0) =
      s 2 * Real.exp (α * 2) + s 5 * Real.exp (α * 3) + s 6 * Real.exp (α * 4) := by
    rw [sum_fin7]; simp [hs0', hs1', hs3', hs4']
  have h56 : s 5 = 0 ∧ s 6 = 0 := by
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have h1 : Real.exp (α * 2) ≤ s 2 * Real.exp (α * 2) + s 5 * Real.exp (α * 3) +
          s 6 * Real.exp (α * 4) := by
        rw [← hSx0_eq]
        have h' : α * 2 ≤ Real.log (∑ j, s j * Real.exp (α * (natDataCast table1Data j).1 0)) := by
          rw [one_div_mul_eq_div, div_le_iff_of_neg hneg] at hi0; linarith
        exact (Real.exp_le_exp.mpr h').trans_eq (Real.exp_log hSx0)
      have hsum : s 5 * (Real.exp (α * 2) - Real.exp (α * 3)) +
          s 6 * (Real.exp (α * 2) - Real.exp (α * 4)) ≤ 0 := by
        have hbase : (s 2 + s 5 + s 6) * Real.exp (α * 2) ≤
            s 2 * Real.exp (α * 2) + s 5 * Real.exp (α * 3) + s 6 * Real.exp (α * 4) := by
          simpa [hsum256] using h1
        linarith
      have d3 : 0 < Real.exp (α * 2) - Real.exp (α * 3) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
      have d4 : 0 < Real.exp (α * 2) - Real.exp (α * 4) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
      have h5 : s 5 * (Real.exp (α * 2) - Real.exp (α * 3)) = 0 := by nlinarith [hs0 5, hs0 6]
      have h6 : s 6 * (Real.exp (α * 2) - Real.exp (α * 4)) = 0 := by nlinarith [hs0 5, hs0 6]
      exact ⟨(mul_eq_zero.mp h5).resolve_right d3.ne', (mul_eq_zero.mp h6).resolve_right d4.ne'⟩
    · have h1 : s 2 * Real.exp (α * 2) + s 5 * Real.exp (α * 3) +
          s 6 * Real.exp (α * 4) ≤ Real.exp (α * 2) := by
        rw [← hSx0_eq]
        have h' : Real.log (∑ j, s j * Real.exp (α * (natDataCast table1Data j).1 0)) ≤ α * 2 := by
          rw [one_div_mul_eq_div, div_le_iff₀ hpos] at hi0; linarith
        exact (Real.exp_log hSx0).symm.trans_le (Real.exp_le_exp.mpr h')
      have hsum : s 5 * (Real.exp (α * 3) - Real.exp (α * 2)) +
          s 6 * (Real.exp (α * 4) - Real.exp (α * 2)) ≤ 0 := by
        have hbase : s 2 * Real.exp (α * 2) + s 5 * Real.exp (α * 3) + s 6 * Real.exp (α * 4) ≤
            (s 2 + s 5 + s 6) * Real.exp (α * 2) := by
          simpa [hsum256] using h1
        linarith
      have d3 : 0 < Real.exp (α * 3) - Real.exp (α * 2) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
      have d4 : 0 < Real.exp (α * 4) - Real.exp (α * 2) :=
        sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
      have h5 : s 5 * (Real.exp (α * 3) - Real.exp (α * 2)) = 0 := by nlinarith [hs0 5, hs0 6]
      have h6 : s 6 * (Real.exp (α * 4) - Real.exp (α * 2)) = 0 := by nlinarith [hs0 5, hs0 6]
      exact ⟨(mul_eq_zero.mp h5).resolve_right d3.ne', (mul_eq_zero.mp h6).resolve_right d4.ne'⟩
  have hs2' : s 2 = 1 := by linarith [h56.1, h56.2]
  have hSy_eq : ∑ j, s j * Real.exp (α * (natDataCast table1Data j).2 0) = Real.exp (α * 2) := by
    rw [sum_fin7]; simp [hs0', hs1', hs2', hs3', hs4', h56.1, h56.2]
  rw [hSy_eq, Real.log_exp] at hj0
  have h2 : (1 / α) * (α * 2) = 2 := by field_simp [hα]
  linarith

/-- Verification of strict bounds `(0, 1)` on Firm 2's Quantized VRS efficiency score across all
$\alpha \neq 0$. -/
theorem table2_quantizedVRSTech_firm2_bounds {α : ℝ} (hα : α ≠ 0) :
    (0 : EReal) < transOutput (natDataCast table1Data 1).1 (natDataCast table1Data 1).2
      (quantizedVRSTech α (natDataCast table1Data)) ∧
    transOutput (natDataCast table1Data 1).1 (natDataCast table1Data 1).2
      (quantizedVRSTech α (natDataCast table1Data)) < 1 := by
  have hle1 : transOutput (natDataCast table1Data 1).1 (natDataCast table1Data 1).2
      (quantizedVRSTech α (natDataCast table1Data)) ≤ 1 := by
    have hm := (transOutput_mono_tech _ _ (quantizedVRSTech_subset_quantizedCRSTech α _)).trans_eq
      (table2_quantizedCRSTech_all hα 1).1
    simpa using hm
  have hlt1 : transOutput (natDataCast table1Data 1).1 (natDataCast table1Data 1).2
      (quantizedVRSTech α (natDataCast table1Data)) < 1 := by
    refine lt_of_le_of_ne hle1 fun heq ↦ ?_
    have : IsProductionTech (quantizedVRSTech α (natDataCast table1Data)) :=
      isProductionTech_quantizedVRSTech hα (natDataCast table1Data)
    have hself := mem_quantizedVRSTech_self α hα (natDataCast_nonneg table1Data) 1
    have hatt := (transOutput_attained_of_mem (le_refl 1) hself).2.2
    change ((natDataCast table1Data 1).1,
        (fun j ↦ (natDataCast table1Data 1).2 j +
          (transOutput (natDataCast table1Data 1).1 (natDataCast table1Data 1).2
            (quantizedVRSTech α (natDataCast table1Data))).toReal)) ∈
      quantizedVRSTech α (natDataCast table1Data) at hatt
    rw [heq] at hatt
    have hatt' : ((![2, 2], ![3]) : (Fin 2 → ℝ) × (Fin 1 → ℝ)) ∈
        quantizedVRSTech α (natDataCast table1Data) := by
      convert hatt using 2
      · ext i; fin_cases i <;> simp
      · ext j; fin_cases j; simp; norm_num
    exact firm2_not_mem_quantizedVRSTech hα hatt'
  have hpos : (0 : EReal) < transOutput (natDataCast table1Data 1).1 (natDataCast table1Data 1).2
      (quantizedVRSTech α (natDataCast table1Data)) := by
    let e1 := Real.exp α
    let e2 := Real.exp (2 * α)
    let e3 := Real.exp (3 * α)
    have hdenom_ne : e3 - e1 ≠ 0 := by
      intro h
      have hlt : α ≠ 3 * α := fun h' ↦ hα (by linarith)
      exact hlt (Real.exp_injective (sub_eq_zero.mp h)).symm
    let s2 : ℝ := (e3 - e2) / (e3 - e1)
    let s3 : ℝ := (e2 - e1) / (e3 - e1)
    have hs_pos : 0 < s2 ∧ 0 < s3 := by
      rcases lt_or_gt_of_ne hα with hneg | hpos'
      · have h32 : e3 < e2 := Real.exp_lt_exp.mpr (by linarith)
        have h21 : e2 < e1 := Real.exp_lt_exp.mpr (by linarith)
        have h31 : e3 < e1 := h32.trans h21
        exact ⟨div_pos_of_neg_of_neg (sub_neg.mpr h32) (sub_neg.mpr h31),
          div_pos_of_neg_of_neg (sub_neg.mpr h21) (sub_neg.mpr h31)⟩
      · have h12 : e1 < e2 := Real.exp_lt_exp.mpr (by linarith)
        have h23 : e2 < e3 := Real.exp_lt_exp.mpr (by linarith)
        have h13 : e1 < e3 := h12.trans h23
        exact ⟨div_pos (sub_pos.mpr h23) (sub_pos.mpr h13),
          div_pos (sub_pos.mpr h12) (sub_pos.mpr h13)⟩
    have hs_sum : s2 + s3 = 1 := by
      dsimp only [s2, s3]; rw [← add_div]; field_simp [hdenom_ne]; ring
    let Sy : ℝ := s2 * e2 + s3 * e3
    have hSy_pos : 0 < Sy := add_pos (mul_pos hs_pos.1 (Real.exp_pos _))
      (mul_pos hs_pos.2 (Real.exp_pos _))
    let delta : ℝ := (1 / α) * Real.log Sy - 2
    have hdelta_pos : 0 < delta := by
      rcases lt_or_gt_of_ne hα with hneg | hpos'
      · have h32 : e3 < e2 := Real.exp_lt_exp.mpr (by linarith)
        have hSy_lt : Sy < e2 := by
          calc Sy = s2 * e2 + s3 * e3 := rfl
            _ < s2 * e2 + s3 * e2 := by linarith [mul_lt_mul_of_pos_left h32 hs_pos.2]
            _ = e2 := by rw [← add_mul, hs_sum, one_mul]
        have hlog : Real.log Sy < 2 * α := by
          simpa [e2, Real.log_exp] using Real.log_lt_log hSy_pos hSy_lt
        have hgt : 2 < (1 / α) * Real.log Sy := by
          rw [one_div_mul_eq_div, lt_div_iff_of_neg hneg]; linarith
        linarith
      · have h23 : e2 < e3 := Real.exp_lt_exp.mpr (by linarith)
        have he2_lt : e2 < Sy := by
          calc e2 = s2 * e2 + s3 * e2 := by rw [← add_mul, hs_sum, one_mul]
            _ < s2 * e2 + s3 * e3 := by linarith [mul_lt_mul_of_pos_left h23 hs_pos.2]
        have hlog : 2 * α < Real.log Sy := by
          simpa [e2, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) he2_lt
        have hgt : 2 < (1 / α) * Real.log Sy := by
          rw [one_div_mul_eq_div, lt_div_iff₀ hpos']; linarith
        linarith
    let s : Fin 7 → ℝ := fun k ↦ if k = 2 then s2 else if k = 3 then s3 else 0
    have hsum_s : ∀ f : Fin 7 → ℝ, ∑ k : Fin 7, s k * f k = s2 * f 2 + s3 * f 3 := by
      intro f; rw [sum_fin7]; simp [s]
    have hmem : ((natDataCast table1Data 1).1,
        (fun j ↦ (natDataCast table1Data 1).2 j + delta)) ∈
        quantizedVRSTech α (natDataCast table1Data) := by
      refine mem_quantizedVRSTech_iff.mpr ⟨(natDataCast_nonneg table1Data 1).1,
        fun j ↦ by fin_cases j; simp; linarith, s,
        fun k ↦ by dsimp only [s]; split_ifs <;> linarith [hs_pos.1, hs_pos.2], ?_,
        fun i ↦ ?_, fun j ↦ ?_⟩
      · simp [sum_fin7, s, hs_sum]
      · rw [hsum_s]
        rcases fin2_cases_or i with rfl | rfl
        · have hS0_eq : s2 * Real.exp (α * (natDataCast table1Data 2).1 0) +
              s3 * Real.exp (α * (natDataCast table1Data 3).1 0) = s2 * e2 + s3 * e1 := by
            simp [e1, e2, mul_comm α 2]
          rw [hS0_eq]
          have hS0_pos : 0 < s2 * e2 + s3 * e1 :=
            add_pos (mul_pos hs_pos.1 (Real.exp_pos _)) (mul_pos hs_pos.2 (Real.exp_pos _))
          have hle2 : (1 / α) * Real.log (s2 * e2 + s3 * e1) ≤ 2 := by
            rcases lt_or_gt_of_ne hα with hneg | hpos'
            · have h21 : e2 ≤ e1 := Real.exp_le_exp.mpr (by linarith)
              have hge2 : e2 ≤ s2 * e2 + s3 * e1 := calc
                e2 = s2 * e2 + s3 * e2 := by rw [← add_mul, hs_sum, one_mul]
                _ ≤ s2 * e2 + s3 * e1 := by linarith [mul_le_mul_of_nonneg_left h21 hs_pos.2.le]
              have hlog : 2 * α ≤ Real.log (s2 * e2 + s3 * e1) := by
                simpa [e2, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hge2
              rw [one_div_mul_eq_div, div_le_iff_of_neg hneg]; linarith
            · have h12 : e1 ≤ e2 := Real.exp_le_exp.mpr (by linarith)
              have hle2' : s2 * e2 + s3 * e1 ≤ e2 := calc
                s2 * e2 + s3 * e1 ≤ s2 * e2 + s3 * e2 := by
                  linarith [mul_le_mul_of_nonneg_left h12 hs_pos.2.le]
                _ = e2 := by rw [← add_mul, hs_sum, one_mul]
              have hlog : Real.log (s2 * e2 + s3 * e1) ≤ 2 * α := by
                simpa [e2, Real.log_exp] using Real.log_le_log hS0_pos hle2'
              rw [one_div_mul_eq_div, div_le_iff₀ hpos']; linarith
          simpa using hle2
        · have hS1_eq : s2 * Real.exp (α * (natDataCast table1Data 2).1 1) +
              s3 * Real.exp (α * (natDataCast table1Data 3).1 1) = s2 * e1 + s3 * e3 := by
            simp [e1, e3, mul_comm α 3]
          have h_exact : s2 * e1 + s3 * e3 = e2 := by
            dsimp only [s2, s3]
            field_simp [hdenom_ne]
            have he2_sq : e2 * e2 = e1 * e3 := by
              dsimp only [e1, e2, e3]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            linarith [he2_sq]
          rw [hS1_eq, h_exact]; dsimp only [e2]; rw [Real.log_exp]
          have h' : (1 / α) * (2 * α) = 2 := by field_simp [hα]
          rw [h']; simp
      · obtain rfl := Subsingleton.elim j 0
        rw [hsum_s]
        have hSy_eq : s2 * Real.exp (α * (natDataCast table1Data 2).2 0) +
            s3 * Real.exp (α * (natDataCast table1Data 3).2 0) = Sy := by
          simp [Sy, e2, e3, mul_comm α 2, mul_comm α 3]
        rw [hSy_eq]; simp [delta]
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hdelta_pos) (le_transOutput_of_mem hmem)
  exact ⟨hpos, hlt1⟩

end QuantizedTable2

section AdditionalErrataWitnesses

/-- Witness showing that the limiting $\sigma_\alpha$-simplex formulas stated in §3.3 collapse to
$\{0\}$ (Max-Plus case, $t_k \ge 0$ with $\max_k t_k = 0$) and $\emptyset$ (Min-Plus case,
$t_k \ge 1$ with $\min_k t_k = 0$). -/
theorem counterexample_sigma_simplex_limits :
    ({t : Fin 2 → ℝ | (∀ k, 0 ≤ t k) ∧ max (t 0) (t 1) = 0} = {0}) ∧
    ({t : Fin 2 → ℝ | (∀ k, 1 ≤ t k) ∧ min (t 0) (t 1) = 0} = ∅) := by
  refine ⟨?_, ?_⟩
  · ext t; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht0, hmax⟩
      ext k; fin_cases k
      · exact le_antisymm ((le_max_left (t 0) (t 1)).trans_eq hmax) (ht0 0)
      · exact le_antisymm ((le_max_right (t 0) (t 1)).trans_eq hmax) (ht0 1)
    · rintro rfl; exact ⟨fun _ ↦ le_rfl, by simp⟩
  · ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ht1, hmin⟩
    have : (1 : ℝ) ≤ min (t 0) (t 1) := le_min (ht1 0) (ht1 1)
    linarith

/-- Witness confirming that the §4.2 linear program gives $\min \lambda = 1$ rather than
$\mathbb{D}_{\mathrm{in}} = 0$ (requiring $-\frac{1}{\alpha}\ln(\min \lambda)$) on `outSignData`
at $\alpha = 1$. -/
theorem counterexample_lp_missing_log :
    transInput (outSignData 0).1 (outSignData 0).2 (quantizedVRSTech 1 outSignData) = 0 ∧
    sInf {lam : ℝ | 0 ≤ lam ∧ ∃ s : Fin 2 → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
      (∀ i, ∑ k, s k * Real.exp (1 * (outSignData k).1 i) ≤
        lam * Real.exp (1 * (outSignData 0).1 i)) ∧
      (∀ j, Real.exp (1 * (outSignData 0).2 j) ≤
        ∑ k, s k * Real.exp (1 * (outSignData k).2 j))} = 1 := by
  have hmem0 : outSignData 0 ∈ quantizedVRSTech 1 outSignData := by
    refine mem_quantizedVRSTech_iff.mpr ⟨fun i ↦ by fin_cases i; simp,
      fun j ↦ by fin_cases j; simp, fun k ↦ if k = 0 then 1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> norm_num, by simp,
      fun i ↦ by fin_cases i; simp,
      fun j ↦ by fin_cases j; simp⟩
  have hin0 : transInput (outSignData 0).1 (outSignData 0).2
      (quantizedVRSTech 1 outSignData) = 0 := by
    refine le_antisymm ?_ (transInput_nonneg_of_mem hmem0)
    refine sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_
    obtain ⟨_, _, s, hs0, hs1, hle, _⟩ := mem_quantizedVRSTech_iff.mp hmem
    have hi := hle 0
    have hsum : ∑ k : Fin 2, s k * Real.exp (1 * (outSignData k).1 0) = Real.exp 1 := by
      simp only [Fin.sum_univ_two, outSignData_zero, outSignData_one, Matrix.cons_val_zero,
        mul_one]
      have hs : s 0 + s 1 = 1 := by simpa [Fin.sum_univ_two] using hs1
      rw [← add_mul, hs, one_mul]
    rw [hsum, Real.log_exp] at hi
    simp only [outSignData_zero, Matrix.cons_val_zero] at hi
    linarith
  have hmem_one : (1 : ℝ) ∈ {lam : ℝ | 0 ≤ lam ∧ ∃ s : Fin 2 → ℝ,
      (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
      (∀ i, ∑ k, s k * Real.exp (1 * (outSignData k).1 i) ≤
        lam * Real.exp (1 * (outSignData 0).1 i)) ∧
      (∀ j, Real.exp (1 * (outSignData 0).2 j) ≤
        ∑ k, s k * Real.exp (1 * (outSignData k).2 j))} :=
    ⟨zero_le_one, fun k ↦ if k = 0 then 1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> norm_num, by simp,
      fun i ↦ by fin_cases i; simp,
      fun j ↦ by fin_cases j; simp⟩
  have hlp : sInf {lam : ℝ | 0 ≤ lam ∧ ∃ s : Fin 2 → ℝ, (∀ k, 0 ≤ s k) ∧ (∑ k, s k = 1) ∧
      (∀ i, ∑ k, s k * Real.exp (1 * (outSignData k).1 i) ≤
        lam * Real.exp (1 * (outSignData 0).1 i)) ∧
      (∀ j, Real.exp (1 * (outSignData 0).2 j) ≤
        ∑ k, s k * Real.exp (1 * (outSignData k).2 j))} = 1 := by
    refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hmem_one)
      (le_csInf ⟨1, hmem_one⟩ fun lam ⟨_, s, _, hs1, hle, _⟩ ↦ ?_)
    have hi := hle 0
    have hs : s 0 + s 1 = 1 := by simpa [Fin.sum_univ_two] using hs1
    simp only [Fin.sum_univ_two, outSignData_zero, outSignData_one, Matrix.cons_val_zero,
      mul_one] at hi
    rw [← add_mul, hs, one_mul] at hi
    exact le_of_mul_le_mul_right (by simpa using hi) (Real.exp_pos 1)
  exact ⟨hin0, hlp⟩

/-- Counterexample showing Proposition `Distance` (§4.1) requires $\alpha > 0$: on the genuine
production technology `fdhTech outSignData` (`IsProductionTech`) at $\alpha = -1 < 0$ and the
feasible unit `(![1], ![1])`,
(i) $\mathbb{D}_{\mathrm{in}} = 0 \neq -\infty = -\frac{1}{\alpha}\ln E_{\mathrm{in}}$ and
(ii) $\mathbb{D}_{\mathrm{out}} = 1 \neq -1 = \frac{1}{\alpha}\ln E_{\mathrm{out}}$. -/
theorem counterexample_distance_neg_alpha :
    IsProductionTech (fdhTech outSignData) ∧
    (![1], ![1]) ∈ fdhTech outSignData ∧
    transInput (![1]) (![1]) (fdhTech outSignData) = 0 ∧
    -(((1 / (-1 : ℝ) : ℝ) : EReal)) * erealLog (farrellInput (sigmaMap (-1) ![1])
      (sigmaMap (-1) ![1]) (expTech (-1) (fdhTech outSignData))) = ⊥ ∧
    transOutput (![1]) (![1]) (fdhTech outSignData) = 1 ∧
    (((1 / (-1 : ℝ) : ℝ) : EReal)) * erealLog (farrellOutput (sigmaMap (-1) ![1])
      (sigmaMap (-1) ![1]) (expTech (-1) (fdhTech outSignData))) = -1 := by
  have hT : IsProductionTech (fdhTech outSignData) := inferInstance
  have hmem0 : ((![1], ![1]) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈ fdhTech outSignData :=
    mem_fdhTech_iff.mpr ⟨fun i ↦ by fin_cases i; norm_num,
      fun j ↦ by fin_cases j; norm_num, 0,
      fun i ↦ by fin_cases i; simp, fun j ↦ by fin_cases j; simp⟩
  have hin0 : transInput (![1]) (![1]) (fdhTech outSignData) = 0 := by
    refine le_antisymm ?_ (transInput_nonneg_of_mem hmem0)
    refine sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_
    obtain ⟨_, _, k, hle, _⟩ := mem_fdhTech_iff.mp hmem
    have h0 := hle 0
    fin_cases k <;> simp at h0 <;> linarith
  have hFin0 : farrellInput (sigmaMap (-1) ![1]) (sigmaMap (-1) ![1])
      (expTech (-1) (fdhTech outSignData)) = 0 := by
    set F := farrellInput (sigmaMap (-1) ![1]) (sigmaMap (-1) ![1])
      (expTech (-1) (fdhTech outSignData))
    by_contra hF0
    let r : ℝ := if F = ⊤ then 1 else F.toReal / 2
    have hr_pos : 0 < r := by
      by_cases htop : F = ⊤
      · simp [r, htop]
      · simp only [r, htop, ↓reduceIte]
        exact half_pos (ENNReal.toReal_pos hF0 htop)
    have hr_lt : ENNReal.ofReal r < F := by
      by_cases htop : F = ⊤
      · simp [r, htop]
      · simp only [r, htop, ↓reduceIte]
        have hFpos : 0 < F.toReal := ENNReal.toReal_pos hF0 htop
        exact ((ENNReal.ofReal_lt_ofReal_iff hFpos).mpr (half_lt_self hFpos)).trans_eq
          (ENNReal.ofReal_toReal htop)
    let u : ℝ := max 1 (1 - Real.log r + 1)
    have hu1 : 1 ≤ u := le_max_left _ _
    have hu_mem : ((![u], ![1]) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈ fdhTech outSignData :=
      mem_fdhTech_iff.mpr ⟨fun i ↦ by obtain rfl := Subsingleton.elim i 0; simp; linarith,
        fun j ↦ by obtain rfl := Subsingleton.elim j 0; simp, 0,
        fun i ↦ by obtain rfl := Subsingleton.elim i 0; simp [hu1],
        fun j ↦ by obtain rfl := Subsingleton.elim j 0; simp⟩
    let lam : ℝ := Real.exp (1 - u)
    have hlam_pos : 0 < lam := Real.exp_pos _
    have hlam_lt : lam < r := by
      have hlog_lt : 1 - u < Real.log r := by linarith [le_max_right (1 : ℝ) (1 - Real.log r + 1)]
      exact (Real.exp_lt_exp.mpr hlog_lt).trans_eq (Real.exp_log hr_pos)
    have hmem_exp : ((fun i ↦ lam * sigmaMap (-1) ![1] i), sigmaMap (-1) ![1]) ∈
        expTech (-1) (fdhTech outSignData) := by
      refine (mem_expTech_iff).mpr ⟨(![u], ![1]), hu_mem, ?_⟩
      ext i
      · obtain rfl := Subsingleton.elim i 0
        simp only [sigmaProdMap_fst, sigmaMap_apply, Matrix.cons_val_zero, neg_mul, one_mul, lam]
        rw [← Real.exp_add]; congr 1; ring
      · obtain rfl := Subsingleton.elim i 0
        simp [sigmaProdMap_snd]
    have hleF := farrellInput_le_of_mem hlam_pos.le hmem_exp
    exact (hleF.trans_lt (ENNReal.ofReal_lt_ofReal_iff hr_pos |>.mpr hlam_lt)).not_ge hr_lt.le
  have hin_rhs : -(((1 / (-1 : ℝ) : ℝ) : EReal)) * erealLog (farrellInput (sigmaMap (-1) ![1])
      (sigmaMap (-1) ![1]) (expTech (-1) (fdhTech outSignData))) = ⊥ := by
    rw [hFin0, erealLog_zero]; norm_num
  have hout1 : transOutput (![1]) (![1]) (fdhTech outSignData) = 1 := by
    refine le_antisymm ?_ (le_transOutput_of_mem ?_)
    · refine sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_
      obtain ⟨_, _, k, _, hge⟩ := mem_fdhTech_iff.mp hmem
      have h0 := hge 0
      fin_cases k <;> simp at h0 <;> linarith
    · refine mem_fdhTech_iff.mpr ⟨fun i ↦ by fin_cases i; norm_num,
        fun j ↦ by fin_cases j; norm_num, 1,
        fun i ↦ by fin_cases i; simp, fun j ↦ by fin_cases j; simp; norm_num⟩
  have hFout_eq : farrellOutput (sigmaMap (-1) ![1]) (sigmaMap (-1) ![1])
      (expTech (-1) (fdhTech outSignData)) = ENNReal.ofReal (Real.exp 1) := by
    refine le_antisymm ?_ ?_
    · refine sSup_le fun _ ⟨theta, htheta, hr, hmem⟩ ↦ hr ▸ ?_
      obtain ⟨⟨u, v⟩, huv, heq⟩ := hmem
      have hv0 : 0 ≤ v 0 := (mem_fdhTech_iff.mp huv).2.1 0
      have heq0 := congr_fun (congrArg Prod.snd heq) 0
      simp only [sigmaProdMap_snd, sigmaMap_apply, Matrix.cons_val_zero, neg_mul, one_mul] at heq0
      have hle1 : theta * Real.exp (-1) ≤ 1 := by
        rw [← heq0, Real.exp_le_one_iff]; linarith
      have hle_e : theta ≤ Real.exp 1 := by
        have hpos := Real.exp_pos (1 : ℝ)
        calc theta = theta * Real.exp (-1) * Real.exp 1 := by
              rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ 1 * Real.exp 1 := mul_le_mul_of_nonneg_right hle1 hpos.le
          _ = Real.exp 1 := one_mul _
      exact ENNReal.ofReal_le_ofReal hle_e
    · refine le_farrellOutput_of_mem (Real.exp_pos 1).le ?_
      refine mem_expTech_iff.mpr ⟨(![1], ![0]), mem_fdhTech_iff.mpr
        ⟨fun i ↦ by fin_cases i; norm_num, fun j ↦ by fin_cases j; norm_num, 0,
        fun i ↦ by fin_cases i; simp, fun j ↦ by fin_cases j; simp⟩, ?_⟩
      ext i
      · obtain rfl := Subsingleton.elim i 0
        simp [sigmaProdMap_fst]
      · obtain rfl := Subsingleton.elim i 0
        simp only [sigmaProdMap_snd, sigmaMap_apply, Matrix.cons_val_zero, mul_zero, Real.exp_zero,
          neg_mul, one_mul]
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hout_rhs : (((1 / (-1 : ℝ) : ℝ) : EReal)) * erealLog (farrellOutput (sigmaMap (-1) ![1])
      (sigmaMap (-1) ![1]) (expTech (-1) (fdhTech outSignData))) = -1 := by
    rw [hFout_eq, erealLog_ofReal (Real.exp_pos 1), Real.log_exp]; norm_num
  exact ⟨hT, hmem0, hin0, hin_rhs, hout1, hout_rhs⟩

/-- Two-unit dataset $A = \{(-2, 1), (0, 1)\} \subset \mathbb{R}^{1+1}$ with a negative input
observation, witnessing the $\inf_i x_i$ nonnegativity cap in Corollary 4.2.2(a). -/
def vrsInputCapData : Fin 2 → (Fin 1 → ℝ) × (Fin 1 → ℝ)
  | 0 => (![-2], ![1])
  | 1 => (![0], ![1])

@[simp] private lemma vrsInputCapData_zero : vrsInputCapData 0 = (![-2], ![1]) := rfl
@[simp] private lemma vrsInputCapData_one : vrsInputCapData 1 = (![0], ![1]) := rfl

/-- Counterexample showing Corollary 4.2.2(a) on $A \subset \mathbb{R}^d$ requires the
$\inf_i x_i$ input nonnegativity cap (`transInput_quantizedVRSTech_eq_min_farrellInput`) when $A$
contains negative inputs: on `vrsInputCapData` at $\alpha = 1$ and $(x, y) = (0, 1) \in
T_{\mathbb{Q}_1, V}(A)$, $\mathbb{D}_{\mathrm{in}}(0, 1, T_{\mathbb{Q}_1, V}(A)) = 0$ whereas
$-\frac{1}{1}\ln E_{\mathrm{in}}(\sigma_1(0), \sigma_1(1), T_V(\mathbf{e}^A)) = 2 \neq 0$. -/
theorem counterexample_quantized_vrs_input_cap :
    (![0], ![1]) ∈ quantizedVRSTech 1 vrsInputCapData ∧
    transInput (![0]) (![1]) (quantizedVRSTech 1 vrsInputCapData) = 0 ∧
    -(1 / (1 : ℝ)) * Real.log (farrellInput (sigmaMap 1 ![0]) (sigmaMap 1 ![1])
      (deaVRSTech (sigmaProdMap 1 ∘ vrsInputCapData))).toReal = 2 := by
  have hmem : ((![0], ![1]) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈ quantizedVRSTech 1 vrsInputCapData := by
    refine mem_quantizedVRSTech_iff.mpr ⟨fun i ↦ by obtain rfl := Subsingleton.elim i 0; simp,
      fun j ↦ by obtain rfl := Subsingleton.elim j 0; simp, fun k ↦ if k = 1 then 1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> norm_num,
      by simp,
      fun i ↦ by obtain rfl := Subsingleton.elim i 0; simp,
      fun j ↦ by obtain rfl := Subsingleton.elim j 0; simp⟩
  have hin0 : transInput (![0]) (![1]) (quantizedVRSTech 1 vrsInputCapData) = 0 := by
    refine le_antisymm ?_ (transInput_nonneg_of_mem hmem)
    refine sSup_le fun _ ⟨delta, hx, hmem_d⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_
    have hnn := (mem_quantizedVRSTech_iff.mp hmem_d).1 0
    simp only [Matrix.cons_val_zero] at hnn
    linarith
  have hF_eq : farrellInput (sigmaMap 1 ![0]) (sigmaMap 1 ![1])
      (deaVRSTech (sigmaProdMap 1 ∘ vrsInputCapData)) = ENNReal.ofReal (Real.exp (-2)) := by
    refine le_antisymm ?_ ?_
    · refine farrellInput_le_of_mem (Real.exp_pos (-2)).le ?_
      refine ⟨fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le,
        fun _ ↦ (Real.exp_pos _).le,
        fun k ↦ if k = 0 then 1 else 0,
        fun k ↦ by dsimp only; split_ifs <;> norm_num,
        by simp,
        fun i ↦ by obtain rfl := Subsingleton.elim i 0; simp [sigmaProdMap_fst],
        fun j ↦ by obtain rfl := Subsingleton.elim j 0; simp [sigmaProdMap_snd]⟩
    · refine le_sInf fun _ ⟨lam, hlam, hr, hm_dea⟩ ↦ hr ▸ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨_, _, s, hs0, hs1, hle, _⟩ := hm_dea
      have hi := hle 0
      have hs : s 0 + s 1 = 1 := by simpa [Fin.sum_univ_two] using hs1
      simp only [Fin.sum_univ_two, Function.comp_apply, vrsInputCapData_zero, vrsInputCapData_one,
        sigmaProdMap_fst, sigmaMap_apply, Matrix.cons_val_zero, one_mul, mul_zero,
        Real.exp_zero, mul_one] at hi
      have hexp_le : Real.exp (-2) ≤ (1 : ℝ) := Real.exp_le_one_iff.mpr (by norm_num)
      calc Real.exp (-2) = (s 0 + s 1) * Real.exp (-2) := by rw [hs, one_mul]
        _ = s 0 * Real.exp (-2) + s 1 * Real.exp (-2) := add_mul _ _ _
        _ ≤ s 0 * Real.exp (-2) + s 1 := by linarith [mul_le_of_le_one_right (hs0 1) hexp_le]
        _ ≤ lam := hi
  have hrhs : -(1 / (1 : ℝ)) * Real.log (farrellInput (sigmaMap 1 ![0]) (sigmaMap 1 ![1])
      (deaVRSTech (sigmaProdMap 1 ∘ vrsInputCapData))).toReal = 2 := by
    rw [hF_eq, ENNReal.toReal_ofReal (Real.exp_pos (-2)).le, Real.log_exp]
    norm_num
  exact ⟨hmem, hin0, hrhs⟩

end AdditionalErrataWitnesses

end Papers.arxiv_2408_08130

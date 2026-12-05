module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case3Alpha
public import Papers.arxiv_2412_17668.Case3GammaF

/-!
# Master Case 3 Dispatch

Combines all nine Case 3 subcases (`3-new`, `3\pi`, `3\delta`, `3\alpha F`, `3\beta F`,
`3\gamma F`, `3\gamma`, `3\beta`, `3\alpha`) of Alice's winning $4$-coloring strategy on
$P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3) into a single transition theorem
`step_case3`.

## Main declarations

- `step_case3`: master Case 3 transition theorem for any Bob move in an empty column outside all
  blocks and outside Case 1 special-configuration triggers

## Source correspondence

Corresponds to Case 3 (`3-new`, `3\pi`, `3\delta`, `3\alpha F`, `3\beta F`, `3\gamma F`,
`3\gamma`, `3\beta`, `3\alpha`) in `arXiv:2412.17668v1`, Section 3 (`Graph coloring game in
P_4 \times P_n`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-- **Case 3** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in an empty column
outside all blocks and outside Case 1 special-configuration triggers; Alice restores
`ValidGridState` by dispatching across Cases $3$-new, $3\pi$, $3\delta$, $3\alpha F$, $3\beta F$,
$3\gamma F$, $3\gamma$, $3\beta$, and $3\alpha$. -/
theorem step_case3 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hvB_pos : 0 < vB.2.val := by
    by_contra h0
    have hz : vB.2 = ⟨0, Nat.zero_lt_of_lt vB.2.isLt⟩ := Fin.ext (by dsimp; omega)
    exact h.not_colEmpty_zero (Nat.zero_lt_of_lt vB.2.isLt) (by simpa [hz] using hB_emp)
  by_cases hemL : ColEmpty c ((vB.2 : ℤ) - 1)
  · by_cases hemR : ColEmpty c ((vB.2 : ℤ) + 1)
    · -- Case 3-new: both adjacent columns empty
      exact step_case3_new h hB hnb hnoSpec hemL hemR
    · -- Only right neighbor `j2 = vB.2 + 1` is nonempty (free left border facing left)
      have hvB_lt : vB.2.val + 1 < n := by
        by_contra hge; exact hemR (colEmpty_of_ge c (by omega))
      let j2 : Fin n := ⟨vB.2.val + 1, hvB_lt⟩
      have hstep : (j2 : ℤ) + stepDir false = (vB.2 : ℤ) := by
        simp only [stepDir_false, j2]; omega
      have hj2_ne : ¬ ColEmpty c j2 := by
        simpa [j2, Nat.cast_add, Nat.cast_one] using hemR
      have hem_next : ColEmpty c ((vB.2 : ℤ) + stepDir false) := by
        simpa [stepDir_false, ← sub_eq_add_neg] using hemL
      have hfree : IsFreeBorder c j2 false :=
        ⟨by simp [j2], by simp [j2], by simp [j2]; omega, by simp [j2]; omega,
          by rwa [hstep], by rw [show (j2 : ℤ) + 2 * stepDir false = (vB.2 : ℤ) - 1 by
            simp [j2]; omega]; exact hemL⟩
      rcases h.hasValidBorderConfig_of_adj_empty hj2_ne hB_emp hnb hstep with
        halpha | hbeta | hgam | hdel | hpi
      · exact step_case3_alphaF h hB hnb hnoSpec hstep hem_next halpha
      · exact step_case3_betaF h hB hnb hnoSpec hstep hem_next hbeta
      · exact step_case3_gammaF h hB hnb hnoSpec hstep hfree hgam
      · exact step_case3_delta h hB hnb hnoSpec hstep hdel
      · exact step_case3_pi h hB hnb hnoSpec hstep hpi
  · by_cases hemR : ColEmpty c ((vB.2 : ℤ) + 1)
    · -- Only left neighbor `j = vB.2 - 1` is nonempty (free right border facing right)
      have hvB_lt : vB.2.val + 1 < n := by
        by_contra hge; exact hnb (Or.inr ⟨by omega, hvB_pos, hemL⟩)
      let j : Fin n := ⟨vB.2.val - 1, by omega⟩
      have hstep : (j : ℤ) + stepDir true = (vB.2 : ℤ) := by
        simp only [stepDir_true, j]; omega
      have hj_ne : ¬ ColEmpty c j := by
        rwa [show (j : ℤ) = (vB.2 : ℤ) - 1 by simp [j]; omega]
      have hem_next : ColEmpty c ((vB.2 : ℤ) + stepDir true) := by
        simpa [stepDir_true] using hemR
      have hfree : IsFreeBorder c j true :=
        ⟨by simp [j]; omega, by simp [j]; omega, by simp [j]; omega, by simp [j]; omega,
          by rwa [hstep], by rw [show (j : ℤ) + 2 * stepDir true = (vB.2 : ℤ) + 1 by
            simp [j]; omega]; exact hemR⟩
      rcases h.hasValidBorderConfig_of_adj_empty hj_ne hB_emp hnb hstep with
        halpha | hbeta | hgam | hdel | hpi
      · exact step_case3_alphaF h hB hnb hnoSpec hstep hem_next halpha
      · exact step_case3_betaF h hB hnb hnoSpec hstep hem_next hbeta
      · exact step_case3_gammaF h hB hnb hnoSpec hstep hfree hgam
      · exact step_case3_delta h hB hnb hnoSpec hstep hdel
      · exact step_case3_pi h hB hnb hnoSpec hstep hpi
    · -- Both adjacent columns `j = vB.2 - 1` and `j2 = vB.2 + 1` are nonempty (merging two blocks)
      have hvB_lt : vB.2.val + 1 < n := by
        by_contra hge; exact hemR (colEmpty_of_ge c (by omega))
      let j : Fin n := ⟨vB.2.val - 1, by omega⟩
      let j2 : Fin n := ⟨vB.2.val + 1, hvB_lt⟩
      have hstepL : (j : ℤ) + stepDir true = (vB.2 : ℤ) := by simp only [stepDir_true, j]; omega
      have hstepR : (j2 : ℤ) + stepDir false = (vB.2 : ℤ) := by
        simp only [stepDir_false, j2]; omega
      have hj_ne : ¬ ColEmpty c j := by
        rwa [show (j : ℤ) = (vB.2 : ℤ) - 1 by simp [j]; omega]
      have hj2_ne : ¬ ColEmpty c j2 := by simpa [j2, Nat.cast_add, Nat.cast_one] using hemR
      have hbcL := h.hasValidBorderConfig_of_adj_empty hj_ne hB_emp hnb hstepL
      have hbcR := h.hasValidBorderConfig_of_adj_empty hj2_ne hB_emp hnb hstepR
      by_cases hpiL : IsPiBorder c j true
      · exact step_case3_pi h hB hnb hnoSpec hstepL hpiL
      by_cases hpiR : IsPiBorder c j2 false
      · exact step_case3_pi h hB hnb hnoSpec hstepR hpiR
      by_cases hdelL : IsDeltaBorder c j true
      · exact step_case3_delta h hB hnb hnoSpec hstepL hdelL
      by_cases hdelR : IsDeltaBorder c j2 false
      · exact step_case3_delta h hB hnb hnoSpec hstepR hdelR
      by_cases hgamL : IsGammaBorder c docs j true
      · exact step_case3_gamma h hB hnb hnoSpec hstepL (by simpa [stepDir_true] using hemR) hgamL
      by_cases hgamR : IsGammaBorder c docs j2 false
      · exact step_case3_gamma h hB hnb hnoSpec hstepR
          (by simpa [stepDir_false, ← sub_eq_add_neg] using hemL) hgamR
      have hL_ab : IsAlphaBorder c docs j ∨ IsBetaBorder c j true := by
        rcases hbcL with ha | hb | hg | hd | hp
        · exact Or.inl ha
        · exact Or.inr hb
        · exact False.elim (hgamL hg)
        · exact False.elim (hdelL hd)
        · exact False.elim (hpiL hp)
      have hR_ab : IsAlphaBorder c docs j2 ∨ IsBetaBorder c j2 false := by
        rcases hbcR with ha | hb | hg | hd | hp
        · exact Or.inl ha
        · exact Or.inr hb
        · exact False.elim (hgamR hg)
        · exact False.elim (hdelR hd)
        · exact False.elim (hpiR hp)
      by_cases hbetaL : IsBetaBorder c j true
      · exact step_case3_beta (j := j) (j2 := j2) h hB hnb hnoSpec hstepL
          (by simp only [stepDir_true, j2]; omega) hbetaL hR_ab
      by_cases hbetaR : IsBetaBorder c j2 false
      · exact step_case3_beta (j := j2) (j2 := j) h hB hnb hnoSpec hstepR
          (by simp only [stepDir_false, j]; omega) hbetaR (by simpa using hL_ab)
      exact step_case3_alpha h hB hnb hnoSpec (by simpa [stepDir_true] using hstepL)
        (by simp only [j2]; omega) (hL_ab.resolve_right hbetaL) (hR_ab.resolve_right hbetaR)
        hbetaR hgamR hdelR hpiR

end Papers.arxiv_2412_17668

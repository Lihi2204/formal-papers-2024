module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.KappaTwoExamples

/-!
# Boundary Reductions for $\kappa = 3$ with $p_{-1} = 0$ or $p_1 = 0$

This module formalizes the reduction corollaries following `Theorem~\ref{thm:kappa=2}` in
`arXiv:2406.00831v1` (§4): when $\kappa = 3$ and $p_{-1} = 0$, the game at $(2, 2)$ reduces to
the $\kappa = 2$ game at $(1, 1)$, yielding explicit conditions under which $d_{i,j} > 0$ for all
$i, j \in \{1, 2\}$ across Binomial, Poisson, Negative Binomial, and two-point $\{0, d\}$
offspring distributions (together with the symmetric $p_1 = 0$ reduction at $(1, 1)$).

## Main declarations

- `Papers.arxiv_2406_00831.kappa3_pm1_zero_drawProb_22_eq`
- `Papers.arxiv_2406_00831.kappa3_p1_zero_drawProb_11_eq`
- `Papers.arxiv_2406_00831.kappa3_pm1_zero_binomial_pos`
- `Papers.arxiv_2406_00831.kappa3_pm1_zero_poisson_pos`
- `Papers.arxiv_2406_00831.kappa3_pm1_zero_negBinomial_pos`
- `Papers.arxiv_2406_00831.kappa3_pm1_zero_zeroD_pos`

## Source correspondence

- `arXiv:2406.00831v1` §4 (`p_{-1} = 0` corollaries and `p_1 = 0` remark after
  `Theorem~\ref{thm:kappa=2}`).

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Exact reduction identities for `p_{-1} = 0` and `p_1 = 0` -/

section BoundaryReductions

private lemma kappa3_pm1_zero_fin_eq (χ : Measure ℕ) [IsProbabilityMeasure χ] {p0 p1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1) :
    ∀ n : ℕ,
      winFinProb χ 0 p0 p1 3 n 2 2 = winFinProb χ 0 p0 p1 2 n 1 1 ∧
        lossFinProb χ 0 p0 p1 3 n 2 2 = lossFinProb χ 0 p0 p1 2 n 1 1 := by
  have hsum' : (0 : ℝ) + p0 + p1 = 1 := by linarith
  intro n
  induction n with
  | zero =>
    exact ⟨(winFinProb_zero χ (by omega) (by omega) (by omega) (by omega)).trans
        (winFinProb_zero χ (by omega) (by omega) (by omega) (by omega)).symm,
      (lossFinProb_zero χ (by omega) (by omega) (by omega) (by omega)).trans
        (lossFinProb_zero χ (by omega) (by omega) (by omega) (by omega)).symm⟩
  | succ m ih =>
    have hL3 : lossFinProb χ 0 p0 p1 3 m 2 3 = 1 :=
      lossFinProb_of_loss_boundary χ le_rfl hp0 hp1 hsum' 3 m (by omega) (Or.inr le_rfl)
    have hL2 : lossFinProb χ 0 p0 p1 2 m 1 2 = 1 :=
      lossFinProb_of_loss_boundary χ le_rfl hp0 hp1 hsum' 2 m (by omega) (Or.inr le_rfl)
    have hW3 : winFinProb χ 0 p0 p1 3 m 2 3 = 0 :=
      winFinProb_of_loss_boundary χ 3 m (by omega) (Or.inr le_rfl)
    have hW2 : winFinProb χ 0 p0 p1 2 m 1 2 = 0 :=
      winFinProb_of_loss_boundary χ 2 m (by omega) (Or.inr le_rfl)
    have hw : winFinProb χ 0 p0 p1 3 (m + 1) 2 2 = winFinProb χ 0 p0 p1 2 (m + 1) 1 1 := by
      rw [winFinProb_succ χ le_rfl hp0 hp1 hsum' (by omega) (by omega) (by omega) (by omega),
        winFinProb_succ χ le_rfl hp0 hp1 hsum' (by omega) (by omega) (by omega) (by omega),
        hL3, hL2, ih.2]
      simp
    have hl : lossFinProb χ 0 p0 p1 3 (m + 1) 2 2 = lossFinProb χ 0 p0 p1 2 (m + 1) 1 1 := by
      rw [lossFinProb_succ χ le_rfl hp0 hp1 hsum' (by omega) (by omega) (by omega) (by omega),
        lossFinProb_succ χ le_rfl hp0 hp1 hsum' (by omega) (by omega) (by omega) (by omega),
        hW3, hW2, ih.1]
      simp
    exact ⟨hw, hl⟩

/-- When $\kappa = 3$ and $p_{-1} = 0$, the draw probability $d_{2,2}$ coincides with $d_{1,1}$
for $\kappa = 2$. -/
theorem kappa3_pm1_zero_drawProb_22_eq (χ : Measure ℕ) [IsProbabilityMeasure χ] {p0 p1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1) :
    drawProb χ 0 p0 p1 3 2 2 = drawProb χ 0 p0 p1 2 1 1 := by
  have hsum' : (0 : ℝ) + p0 + p1 = 1 := by linarith
  have hw_eq : winProb χ 0 p0 p1 3 2 2 = winProb χ 0 p0 p1 2 1 1 :=
    tendsto_nhds_unique (tendsto_winFinProb_winProb χ le_rfl hp0 hp1 hsum' 3 2 2)
      ((tendsto_winFinProb_winProb χ le_rfl hp0 hp1 hsum' 2 1 1).congr fun n ↦
        (kappa3_pm1_zero_fin_eq χ hp0 hp1 hsum n).1.symm)
  have hl_eq : lossProb χ 0 p0 p1 3 2 2 = lossProb χ 0 p0 p1 2 1 1 :=
    tendsto_nhds_unique (tendsto_lossFinProb_lossProb χ le_rfl hp0 hp1 hsum' 3 2 2)
      ((tendsto_lossFinProb_lossProb χ le_rfl hp0 hp1 hsum' 2 1 1).congr fun n ↦
        (kappa3_pm1_zero_fin_eq χ hp0 hp1 hsum n).2.symm)
  rw [drawProb_eq_one_sub χ le_rfl hp0 hp1 hsum',
    drawProb_eq_one_sub χ le_rfl hp0 hp1 hsum', hw_eq, hl_eq]

private lemma kappa3_p1_zero_fin_eq (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hsum : pm1 + p0 = 1) :
    ∀ n : ℕ,
      winFinProb χ pm1 p0 0 3 n 1 1 = winFinProb χ pm1 p0 0 2 n 1 1 ∧
        lossFinProb χ pm1 p0 0 3 n 1 1 = lossFinProb χ pm1 p0 0 2 n 1 1 := by
  have hsum' : pm1 + p0 + (0 : ℝ) = 1 := by linarith
  intro n
  induction n with
  | zero =>
    exact ⟨(winFinProb_zero χ (by omega) (by omega) (by omega) (by omega)).trans
        (winFinProb_zero χ (by omega) (by omega) (by omega) (by omega)).symm,
      (lossFinProb_zero χ (by omega) (by omega) (by omega) (by omega)).trans
        (lossFinProb_zero χ (by omega) (by omega) (by omega) (by omega)).symm⟩
  | succ m ih =>
    have hL3 : lossFinProb χ pm1 p0 0 3 m 1 0 = 0 :=
      lossFinProb_of_win_boundary χ 3 m (Or.inr rfl)
    have hL2 : lossFinProb χ pm1 p0 0 2 m 1 0 = 0 :=
      lossFinProb_of_win_boundary χ 2 m (Or.inr rfl)
    have hW3 : winFinProb χ pm1 p0 0 3 m 1 0 = 1 :=
      winFinProb_of_win_boundary χ hpm1 hp0 le_rfl hsum' 3 m (Or.inr rfl)
    have hW2 : winFinProb χ pm1 p0 0 2 m 1 0 = 1 :=
      winFinProb_of_win_boundary χ hpm1 hp0 le_rfl hsum' 2 m (Or.inr rfl)
    have hw : winFinProb χ pm1 p0 0 3 (m + 1) 1 1 = winFinProb χ pm1 p0 0 2 (m + 1) 1 1 := by
      rw [winFinProb_succ χ hpm1 hp0 le_rfl hsum' (by omega) (by omega) (by omega) (by omega),
        winFinProb_succ χ hpm1 hp0 le_rfl hsum' (by omega) (by omega) (by omega) (by omega),
        hL3, hL2, ih.2]
      simp
    have hl : lossFinProb χ pm1 p0 0 3 (m + 1) 1 1 = lossFinProb χ pm1 p0 0 2 (m + 1) 1 1 := by
      rw [lossFinProb_succ χ hpm1 hp0 le_rfl hsum' (by omega) (by omega) (by omega) (by omega),
        lossFinProb_succ χ hpm1 hp0 le_rfl hsum' (by omega) (by omega) (by omega) (by omega),
        hW3, hW2, ih.1]
      simp
    exact ⟨hw, hl⟩

/-- Symmetric boundary reduction remarked in `arXiv:2406.00831v1` §4: when $\kappa = 3$ and
$p_1 = 0$, the draw probability $d_{1,1}$ coincides with $d_{1,1}$ for $\kappa = 2$. -/
theorem kappa3_p1_zero_drawProb_11_eq (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 : ℝ}
    (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hsum : pm1 + p0 = 1) :
    drawProb χ pm1 p0 0 3 1 1 = drawProb χ pm1 p0 0 2 1 1 := by
  have hsum' : pm1 + p0 + (0 : ℝ) = 1 := by linarith
  have hw_eq : winProb χ pm1 p0 0 3 1 1 = winProb χ pm1 p0 0 2 1 1 :=
    tendsto_nhds_unique (tendsto_winFinProb_winProb χ hpm1 hp0 le_rfl hsum' 3 1 1)
      ((tendsto_winFinProb_winProb χ hpm1 hp0 le_rfl hsum' 2 1 1).congr fun n ↦
        (kappa3_p1_zero_fin_eq χ hpm1 hp0 hsum n).1.symm)
  have hl_eq : lossProb χ pm1 p0 0 3 1 1 = lossProb χ pm1 p0 0 2 1 1 :=
    tendsto_nhds_unique (tendsto_lossFinProb_lossProb χ hpm1 hp0 le_rfl hsum' 3 1 1)
      ((tendsto_lossFinProb_lossProb χ hpm1 hp0 le_rfl hsum' 2 1 1).congr fun n ↦
        (kappa3_p1_zero_fin_eq χ hpm1 hp0 hsum n).2.symm)
  rw [drawProb_eq_one_sub χ hpm1 hp0 le_rfl hsum',
    drawProb_eq_one_sub χ hpm1 hp0 le_rfl hsum', hw_eq, hl_eq]

private lemma kappa3_drawProb_eq_kappa2_of_p0_eq_one (χ : Measure ℕ) [IsProbabilityMeasure χ] :
    ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 →
      drawProb χ 0 1 0 3 i j = drawProb χ 0 1 0 2 1 1 := by
  have hfin : ∀ n i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 →
      winFinProb χ 0 1 0 3 n i j = winFinProb χ 0 1 0 2 n 1 1 ∧
        lossFinProb χ 0 1 0 3 n i j = lossFinProb χ 0 1 0 2 n 1 1 := by
    intro n
    induction n with
    | zero =>
      intro i j hi1 hi3 hj1 hj3
      exact ⟨(winFinProb_zero χ hi1 hi3 hj1 hj3).trans
          (winFinProb_zero χ le_rfl (by omega) le_rfl (by omega)).symm,
        (lossFinProb_zero χ hi1 hi3 hj1 hj3).trans
          (lossFinProb_zero χ le_rfl (by omega) le_rfl (by omega)).symm⟩
    | succ m ih =>
      intro i j hi1 hi3 hj1 hj3
      have hsum' : (0 : ℝ) + 1 + 0 = 1 := by norm_num
      have hsub := ih j i hj1 hj3 hi1 hi3
      have hw : winFinProb χ 0 1 0 3 (m + 1) i j = winFinProb χ 0 1 0 2 (m + 1) 1 1 := by
        rw [winFinProb_succ χ le_rfl zero_le_one le_rfl hsum' hi1 hi3 hj1 hj3,
          winFinProb_succ χ le_rfl zero_le_one le_rfl hsum' le_rfl (by omega) le_rfl (by omega),
          hsub.2]
        simp
      have hl : lossFinProb χ 0 1 0 3 (m + 1) i j = lossFinProb χ 0 1 0 2 (m + 1) 1 1 := by
        rw [lossFinProb_succ χ le_rfl zero_le_one le_rfl hsum' hi1 hi3 hj1 hj3,
          lossFinProb_succ χ le_rfl zero_le_one le_rfl hsum' le_rfl (by omega) le_rfl (by omega),
          hsub.1]
        simp
      exact ⟨hw, hl⟩
  intro i j hi1 hi3 hj1 hj3
  have hw_eq : winProb χ 0 1 0 3 i j = winProb χ 0 1 0 2 1 1 :=
    tendsto_nhds_unique (tendsto_winFinProb_winProb χ le_rfl zero_le_one le_rfl (by norm_num) 3 i j)
      ((tendsto_winFinProb_winProb χ le_rfl zero_le_one le_rfl (by norm_num) 2 1 1).congr fun n ↦
        (hfin n i j hi1 hi3 hj1 hj3).1.symm)
  have hl_eq : lossProb χ 0 1 0 3 i j = lossProb χ 0 1 0 2 1 1 :=
    tendsto_nhds_unique (tendsto_lossFinProb_lossProb χ le_rfl zero_le_one le_rfl (by norm_num)
        3 i j)
      ((tendsto_lossFinProb_lossProb χ le_rfl zero_le_one le_rfl (by norm_num) 2 1 1).congr fun n ↦
        (hfin n i j hi1 hi3 hj1 hj3).2.symm)
  rw [drawProb_eq_one_sub χ le_rfl zero_le_one le_rfl (by norm_num),
    drawProb_eq_one_sub χ le_rfl zero_le_one le_rfl (by norm_num), hw_eq, hl_eq]

private lemma kappa3_pm1_zero_propagate_pos (χ : Measure ℕ) [IsProbabilityMeasure χ]
    (hstrict : StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {p0 p1 : ℝ} (hp0 : 0 < p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1)
    (hd22 : drawProb χ 0 p0 p1 2 1 1 ≠ 0) :
    ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 → 0 < drawProb χ 0 p0 p1 3 i j := by
  have hpos_of_ne : ∀ a b, drawProb χ 0 p0 p1 3 a b ≠ 0 → 0 < drawProb χ 0 p0 p1 3 a b :=
    fun a b hne ↦ lt_of_le_of_ne (drawProb_nonneg χ 0 p0 p1 3 a b) hne.symm
  rcases hp1.eq_or_lt with rfl | hp1_pos
  · have : p0 = 1 := by linarith
    subst this
    intro i j hi1 hi3 hj1 hj3
    rw [kappa3_drawProb_eq_kappa2_of_p0_eq_one χ i j hi1 hi3 hj1 hj3]
    exact lt_of_le_of_ne (drawProb_nonneg χ 0 1 0 2 1 1) hd22.symm
  · have h22 : drawProb χ 0 p0 p1 3 2 2 ≠ 0 := by
      rwa [kappa3_pm1_zero_drawProb_22_eq χ hp0.le hp1_pos.le hsum]
    have hthm2 := thm_2_part2 χ le_rfl hp0.le hp1_pos.le (by linarith) hstrict 3 rfl hp0 hp1_pos
    have h21 : drawProb χ 0 p0 p1 3 2 1 ≠ 0 :=
      fun h0 ↦ h22 (hthm2.2.2.1 1 le_rfl (by omega) h0)
    have h12 : drawProb χ 0 p0 p1 3 1 2 ≠ 0 :=
      fun h0 ↦ h22 (hthm2.2.2.2 1 le_rfl (by omega) h0)
    have h11 : drawProb χ 0 p0 p1 3 1 1 ≠ 0 :=
      fun h0 ↦ h21 (hthm2.2.1 1 1 le_rfl (by omega) le_rfl (by omega) h0).1
    intro i j hi1 hi3 hj1 hj3
    interval_cases i <;> interval_cases j
    · exact hpos_of_ne 1 1 h11
    · exact hpos_of_ne 1 2 h12
    · exact hpos_of_ne 2 1 h21
    · exact hpos_of_ne 2 2 h22

end BoundaryReductions

/-! ### 2. `κ = 3, p_{-1} = 0` positivity corollaries after `Theorem~\ref{thm:kappa=2}` -/

section KappaThreePm1ZeroCorollaries

private lemma pos_of_lt_one_sub_mul_mul {p0 p1 a b c : ℝ} (hp0 : 0 ≤ p0)
    (hsum : p0 + p1 = 1) (hc : 0 < c) (hfail : c < (1 - p1) * a * b) : 0 < p0 := by
  by_contra hle
  have h0 : p0 = 0 := le_antisymm (not_lt.mp hle) hp0
  have hp1_eq : p1 = 1 := by linarith
  rw [hp1_eq, sub_self, zero_mul, zero_mul] at hfail
  linarith

/-- **`κ = 3, p_{-1} = 0` Binomial corollary**: for $d \ge 2$, $0 < \pi \le 1$, and
$(1 - p_1)\pi(1 - \pi p_1)^{d - 1} > (d + 1)^{d - 1} d^{-d}$, we have $d_{i,j} > 0$ for all
$i, j \in \{1, 2\}$. -/
theorem kappa3_pm1_zero_binomial_pos {p0 p1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1)
    {d : ℕ} (hd : 2 ≤ d) {π : unitInterval} (hπ : 0 < (π : ℝ))
    (hfail : ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d <
      (1 - p1) * (π : ℝ) * (1 - (π : ℝ) * p1) ^ (d - 1)) :
    ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 →
      0 < drawProb (ProbabilityTheory.binomial d π) 0 p0 p1 3 i j := by
  have hp0_pos := pos_of_lt_one_sub_mul_mul hp0 hsum (by positivity) hfail
  have hd22 : drawProb (ProbabilityTheory.binomial d π) 0 p0 p1 2 1 1 ≠ 0 := by
    rw [ne_eq, thm_kappa2_binomial le_rfl hp0 hp1 (by linarith) hd hπ]
    simpa [sub_zero] using hfail
  have hstrict : StrictMonoOn
      (TauCeti.Probability.pgf id (ProbabilityTheory.binomial d π)) (Icc (0 : ℝ) 1) := by
    rw [strictMonoOn_pgf_Icc_iff, ProbabilityTheory.binomial_real_zero]
    rcases lt_or_eq_of_le π.2.2 with hπlt | hπeq
    · exact pow_lt_one₀ (sub_nonneg.mpr π.2.2) (by linarith) (by omega)
    · rw [hπeq, sub_self, zero_pow (by omega)]; norm_num
  exact kappa3_pm1_zero_propagate_pos _ hstrict hp0_pos hp1 hsum hd22

/-- **`κ = 3, p_{-1} = 0` Poisson corollary**: for $\lambda > 0$ and
$(1 - p_1)\lambda e^{-\lambda p_1} > e$, we have $d_{i,j} > 0$ for all $i, j \in \{1, 2\}$. -/
theorem kappa3_pm1_zero_poisson_pos {p0 p1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1)
    {lam : ℝ≥0} (hlam : 0 < lam)
    (hfail : Real.exp 1 < (1 - p1) * (lam : ℝ) * Real.exp (-((lam : ℝ) * p1))) :
    ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 →
      0 < drawProb (ProbabilityTheory.poissonMeasure lam) 0 p0 p1 3 i j := by
  have hp0_pos := pos_of_lt_one_sub_mul_mul hp0 hsum (Real.exp_pos 1) hfail
  have hd22 : drawProb (ProbabilityTheory.poissonMeasure lam) 0 p0 p1 2 1 1 ≠ 0 := by
    rw [ne_eq, thm_kappa2_poisson le_rfl hp0 hp1 (by linarith) hlam]
    simpa [sub_zero] using hfail
  have hstrict : StrictMonoOn
      (TauCeti.Probability.pgf id (ProbabilityTheory.poissonMeasure lam)) (Icc (0 : ℝ) 1) := by
    rw [strictMonoOn_pgf_Icc_iff, TauCeti.Probability.poissonMeasure_real_singleton_zero]
    exact Real.exp_lt_one_iff.mpr (by exact_mod_cast neg_lt_zero.mpr hlam)
  exact kappa3_pm1_zero_propagate_pos _ hstrict hp0_pos hp1 hsum hd22

/-- **`κ = 3, p_{-1} = 0` Negative Binomial corollary**: for $r \ge 1$, $0 < \pi \le 1$, and
$(r - 1)^{r + 1}(1 - \pi)(1 - p_1)\pi^r > (p_1 + \pi - p_1 \pi)^{r + 1} r^r$, we have
$d_{i,j} > 0$ for all $i, j \in \{1, 2\}$. -/
theorem kappa3_pm1_zero_negBinomial_pos {p0 p1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1)
    {r : ℕ} (hr : 1 ≤ r) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π ≤ 1)
    (hfail : (p1 + π - p1 * π) ^ (r + 1) * (r : ℝ) ^ r <
      ((r : ℝ) - 1) ^ (r + 1) * (1 - π) * (1 - p1) * π ^ r) :
    ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 →
      0 < drawProb (TauCeti.Probability.negativeBinomialMeasure r π) 0 p0 p1 3 i j := by
  have hrR : (0 : ℝ) ≤ r := by exact_mod_cast (Nat.zero_le r)
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r π) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hrR hπ0 hπ1
  have hp0_pos : 0 < p0 := by
    by_contra hle
    have : p0 = 0 := le_antisymm (not_lt.mp hle) hp0
    have hp1_eq : p1 = 1 := by linarith
    rw [hp1_eq, sub_self, mul_zero, zero_mul] at hfail
    have hrhs : (0 : ℝ) < (1 + π - 1 * π) ^ (r + 1) * (r : ℝ) ^ r := by
      rw [show 1 + π - 1 * π = 1 by ring]; positivity
    linarith
  have hπlt1 : π < 1 := by
    by_contra hge
    have hπeq : π = 1 := le_antisymm hπ1 (not_lt.mp hge)
    rw [hπeq, sub_self, mul_zero, zero_mul, zero_mul] at hfail
    have hrhs : (0 : ℝ) < (p1 + 1 - p1 * 1) ^ (r + 1) * (r : ℝ) ^ r := by
      rw [show p1 + 1 - p1 * 1 = 1 by ring]; positivity
    linarith
  have hd22 :
      drawProb (TauCeti.Probability.negativeBinomialMeasure r π) 0 p0 p1 2 1 1 ≠ 0 := by
    rw [ne_eq, thm_kappa2_negBinomial le_rfl hp0 hp1 (by linarith) hr hπ0 hπ1]
    simpa [sub_zero] using hfail
  have hstrict : StrictMonoOn
      (TauCeti.Probability.pgf id (TauCeti.Probability.negativeBinomialMeasure r π))
      (Icc (0 : ℝ) 1) := by
    rw [strictMonoOn_pgf_Icc_iff,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton_zero hrR hπ0 hπ1,
      Real.rpow_natCast]
    exact pow_lt_one₀ hπ0.le hπlt1 (by omega)
  exact kappa3_pm1_zero_propagate_pos _ hstrict hp0_pos hp1 hsum hd22

/-- **`κ = 3, p_{-1} = 0` two-point $\{0, d\}$ corollary**: for $d \ge 2$, $0 < \pi < 1$, and
$(1 - p_1) \pi^d (1 - p_1)^{d - 1} > (d + 1)^{d - 1} d^{-d}$, we have $d_{i,j} > 0$ for all
$i, j \in \{1, 2\}$. -/
theorem kappa3_pm1_zero_zeroD_pos {p0 p1 : ℝ}
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : p0 + p1 = 1)
    {d : ℕ} (hd : 2 ≤ d) {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (hfail : ((d : ℝ) + 1) ^ (d - 1) / (d : ℝ) ^ d <
      (1 - p1) * π ^ d * (1 - p1) ^ (d - 1)) :
    ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 →
      0 < drawProb (twoPointOffspringMeasure π d) 0 p0 p1 3 i j := by
  have : IsProbabilityMeasure (twoPointOffspringMeasure π d) :=
    isProbabilityMeasure_twoPointOffspringMeasure hπ0.le hπ1.le d
  have hp0_pos := pos_of_lt_one_sub_mul_mul hp0 hsum (by positivity) hfail
  have hd22 : drawProb (twoPointOffspringMeasure π d) 0 p0 p1 2 1 1 ≠ 0 := by
    rw [ne_eq, thm_kappa2_zeroD le_rfl hp0 hp1 (by linarith) hd hπ0 hπ1]
    have hlhs : (1 - 0 - p1) * π * (π * (1 - p1) + 0 * (1 - π)) ^ (d - 1) =
        (1 - p1) * π ^ d * (1 - p1) ^ (d - 1) := by
      have hm : d = (d - 1) + 1 := by omega
      conv_rhs => arg 1; arg 2; rw [hm]; exact pow_succ π (d - 1)
      rw [sub_zero, zero_mul, add_zero, mul_pow]
      ring
    linarith
  exact kappa3_pm1_zero_propagate_pos _
    (strictMonoOn_pgf_twoPointOffspringMeasure hπ0 hπ1.le (by omega)) hp0_pos hp1 hsum hd22

end KappaThreePm1ZeroCorollaries

end Papers.arxiv_2406_00831

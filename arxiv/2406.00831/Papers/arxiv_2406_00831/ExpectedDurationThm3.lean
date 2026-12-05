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

public import Papers.arxiv_2406_00831.ExpectedDurationBase

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Finite Expected Game Duration (`Theorem~\ref{thm:3}` and `Remark~\ref{rem:thm_3}`)

This module completes the proof of `Theorem~\ref{thm:3}` and `Remark~\ref{rem:thm_3}` of
`arXiv:2406.00831v1`, establishing two-step MVT contraction with the Perron eigenvector of
`cMatrix`, geometric decay of $w_{i,j} - w_{i,j}^{(n)}$ and $\ell_{i,j} - \ell_{i,j}^{(n)}$, and
finiteness of `expectedGameDuration` whenever `\eqref{thm:3:eq}` holds on all interior states.

## Main declarations

- `Papers.arxiv_2406_00831.thm_3` (`Theorem~\ref{thm:3}`),
  `Papers.arxiv_2406_00831.rem_thm_3` (`Remark~\ref{rem:thm_3}`)
- `Papers.arxiv_2406_00831.diracOne_expectedGameDuration_lt_top`: non-vacuity witness for
  $\kappa = 2$, $\chi = \delta_1$, and $p_{-1} = p_0 = p_1 = 1/3$.

## Source correspondence

- `arXiv:2406.00831v1` §4 (`Theorem~\ref{thm:3}`, `Remark~\ref{rem:thm_3}`): `thm_3`, `rem_thm_3`.
- `arXiv:2406.00831v1` §6.5 (`\eqref{intermediate_7}`–`\eqref{intermediate_12}`): two-step MVT
  contraction and geometric summability.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Two-step MVT bounds and geometric contraction -/

section GeometricContraction

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 < pm1) (hp0 : 0 < p0) (hp1 : 0 < p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

omit hpm1 hp0 hp1 hsum in
private lemma weighted_step_sum_eq {κ s : ℕ} (hs0 : 1 ≤ s) (hsκ : s < κ)
    {f : ℕ → ℝ} (hf0 : f 0 = 0) (hfκ : f κ = 0) :
    pm1 * f (s - 1) + p0 * f s + p1 * f (s + 1) =
      ∑ k : Fin (κ - 1), stepTransitionProb pm1 p0 p1 (k.1 + 1) s * f (k.1 + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦ stepTransitionProb pm1 p0 p1 (m + 1) s * f (m + 1))]
  have hsplit : ∀ m : ℕ, stepTransitionProb pm1 p0 p1 (m + 1) s * f (m + 1) =
      (if m + 1 = s + 1 then p1 * f (s + 1) else 0) +
      (if m + 1 = s then p0 * f s else 0) +
      (if s = m + 1 + 1 then pm1 * f (s - 1) else 0) := by
    intro m
    rw [stepTransitionProb_def]
    by_cases h1 : m + 1 = s + 1
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), h1]
      ring
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : m + 1 = s
      · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (by omega), h2]; ring
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : s = m + 1 + 1
        · rw [ite_eq_left h3, ite_eq_left h3, show m + 1 = s - 1 by omega]; ring
        · rw [ite_eq_right h3, ite_eq_right h3]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ m ∈ Finset.range (κ - 1), if m + 1 = s + 1 then p1 * f (s + 1) else 0) =
      p1 * f (s + 1) := by
    have heq : (∑ m ∈ Finset.range (κ - 1), if m + 1 = s + 1 then p1 * f (s + 1) else 0) =
        ∑ m ∈ Finset.range (κ - 1), if m = s then p1 * f (s + 1) else 0 :=
      Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> first | rfl | omega
    rw [heq, Finset.sum_ite_eq']
    by_cases hsk : s < κ - 1
    · rw [ite_eq_left (Finset.mem_range.mpr hsk)]
    · rw [ite_eq_right (by simp; omega), show s + 1 = κ by omega, hfκ, mul_zero]
  have h2 : (∑ m ∈ Finset.range (κ - 1), if m + 1 = s then p0 * f s else 0) = p0 * f s := by
    have heq : (∑ m ∈ Finset.range (κ - 1), if m + 1 = s then p0 * f s else 0) =
        ∑ m ∈ Finset.range (κ - 1), if m = s - 1 then p0 * f s else 0 :=
      Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> first | rfl | omega
    rw [heq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
  have h3 : (∑ m ∈ Finset.range (κ - 1), if s = m + 1 + 1 then pm1 * f (s - 1) else 0) =
      pm1 * f (s - 1) := by
    by_cases hs2 : 2 ≤ s
    · have heq : (∑ m ∈ Finset.range (κ - 1), if s = m + 1 + 1 then pm1 * f (s - 1) else 0) =
          ∑ m ∈ Finset.range (κ - 1), if m = s - 2 then pm1 * f (s - 1) else 0 :=
        Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> first | rfl | omega
      rw [heq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    · have hs1 : s = 1 := by omega
      subst hs1
      simp [hf0]
  rw [h1, h2, h3]; ring

private lemma loss_diff_le_deriv_alphaCap (h0 : χ.real {0} < 1) {κ n i j : ℕ}
    (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    lossProb χ pm1 p0 p1 κ i j - lossFinProb χ pm1 p0 p1 κ (n + 1) i j ≤
      deriv (TauCeti.Probability.pgf id χ) (alphaCap χ pm1 p0 p1 κ i j) *
        ∑ k : Fin (κ - 1), stepTransitionProb pm1 p0 p1 (k.1 + 1) i *
          (winProb χ pm1 p0 p1 κ j (k.1 + 1) - winFinProb χ pm1 p0 p1 κ n j (k.1 + 1)) := by
  have ha_mem := alphaCap_mem_Ioo χ hpm1 hp0 hp1 hsum h0 hi0 hiκ hj0 hjκ
  have haf_nonneg : 0 ≤ alphaCapFin χ pm1 p0 p1 κ n i j := by
    rw [alphaCapFin_def]
    exact add_nonneg (add_nonneg (mul_nonneg hpm1.le (winFinProb_nonneg _ _ _ _ _ _ _ _))
      (mul_nonneg hp0.le (winFinProb_nonneg _ _ _ _ _ _ _ _)))
      (mul_nonneg hp1.le (winFinProb_nonneg _ _ _ _ _ _ _ _))
  have haf_le : alphaCapFin χ pm1 p0 p1 κ n i j ≤ alphaCap χ pm1 p0 p1 κ i j := by
    rw [alphaCapFin_def, alphaCap_def]
    have h1 := winFinProb_le_winProb χ hpm1.le hp0.le hp1.le hsum κ n j (i - 1)
    have h2 := winFinProb_le_winProb χ hpm1.le hp0.le hp1.le hsum κ n j i
    have h3 := winFinProb_le_winProb χ hpm1.le hp0.le hp1.le hsum κ n j (i + 1)
    nlinarith
  have hmvt := pgf_sub_le_deriv_right χ ⟨haf_nonneg, lt_of_le_of_lt haf_le ha_mem.2⟩
    ⟨ha_mem.1.le, ha_mem.2⟩ haf_le
  rw [lossProb_eq χ hpm1.le hp0.le hp1.le hsum hi0 hiκ hj0 hjκ,
    lossFinProb_succ χ hpm1.le hp0.le hp1.le hsum hi0 hiκ hj0 hjκ]
  have ha_eq : alphaCap χ pm1 p0 p1 κ i j =
      p1 * winProb χ pm1 p0 p1 κ j (i + 1) + p0 * winProb χ pm1 p0 p1 κ j i +
        pm1 * winProb χ pm1 p0 p1 κ j (i - 1) := by rw [alphaCap_def]; ring
  have haf_eq : alphaCapFin χ pm1 p0 p1 κ n i j =
      p1 * winFinProb χ pm1 p0 p1 κ n j (i + 1) + p0 * winFinProb χ pm1 p0 p1 κ n j i +
        pm1 * winFinProb χ pm1 p0 p1 κ n j (i - 1) := by rw [alphaCapFin_def]; ring
  rw [← ha_eq, ← haf_eq]
  refine hmvt.trans_eq ?_
  congr 1
  have hdiff : alphaCap χ pm1 p0 p1 κ i j - alphaCapFin χ pm1 p0 p1 κ n i j =
      pm1 * (winProb χ pm1 p0 p1 κ j (i - 1) - winFinProb χ pm1 p0 p1 κ n j (i - 1)) +
      p0 * (winProb χ pm1 p0 p1 κ j i - winFinProb χ pm1 p0 p1 κ n j i) +
      p1 * (winProb χ pm1 p0 p1 κ j (i + 1) - winFinProb χ pm1 p0 p1 κ n j (i + 1)) := by
    rw [alphaCap_def, alphaCapFin_def]; ring
  rw [hdiff]
  refine weighted_step_sum_eq (κ := κ) (s := i)
    (f := fun m ↦ winProb χ pm1 p0 p1 κ j m - winFinProb χ pm1 p0 p1 κ n j m) hi0 hiκ ?_ ?_
  · rw [winProb_of_win_boundary χ hpm1.le hp0.le hp1.le hsum κ (Or.inr rfl),
      winFinProb_of_win_boundary χ hpm1.le hp0.le hp1.le hsum κ n (Or.inr rfl), sub_self]
  · rw [winProb_of_loss_boundary χ hpm1.le hp0.le hp1.le hsum κ (by omega) (Or.inr le_rfl),
      winFinProb_of_loss_boundary χ κ n (by omega) (Or.inr le_rfl),
      sub_self]

private lemma win_diff_le_deriv_betaCapFin (h0 : χ.real {0} < 1) {κ n i j : ℕ}
    (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ)
    (hbf_lt : betaCapFin χ pm1 p0 p1 κ n i j < 1) :
    winProb χ pm1 p0 p1 κ i j - winFinProb χ pm1 p0 p1 κ (n + 1) i j ≤
      deriv (TauCeti.Probability.pgf id χ) (betaCapFin χ pm1 p0 p1 κ n i j) *
        ∑ k : Fin (κ - 1), stepTransitionProb pm1 p0 p1 (k.1 + 1) i *
          (lossProb χ pm1 p0 p1 κ j (k.1 + 1) - lossFinProb χ pm1 p0 p1 κ n j (k.1 + 1)) := by
  have hb_mem := betaCap_mem_Ioo χ hpm1 hp0 hp1 hsum h0 hi0 hiκ hj0 hjκ
  have hb_le : betaCap χ pm1 p0 p1 κ i j ≤ betaCapFin χ pm1 p0 p1 κ n i j := by
    rw [betaCap_def, betaCapFin_def]
    have h1 := lossFinProb_le_lossProb χ hpm1.le hp0.le hp1.le hsum κ n j (i - 1)
    have h2 := lossFinProb_le_lossProb χ hpm1.le hp0.le hp1.le hsum κ n j i
    have h3 := lossFinProb_le_lossProb χ hpm1.le hp0.le hp1.le hsum κ n j (i + 1)
    nlinarith
  have hmvt := pgf_sub_le_deriv_right χ ⟨hb_mem.1.le, hb_mem.2⟩
    ⟨le_trans hb_mem.1.le hb_le, hbf_lt⟩ hb_le
  rw [winProb_eq_one_sub_pgf χ hpm1.le hp0.le hp1.le hsum hi0 hiκ hj0 hjκ,
    winFinProb_succ χ hpm1.le hp0.le hp1.le hsum hi0 hiκ hj0 hjκ]
  have hb_eq : betaCap χ pm1 p0 p1 κ i j =
      p1 * (1 - lossProb χ pm1 p0 p1 κ j (i + 1)) +
      p0 * (1 - lossProb χ pm1 p0 p1 κ j i) +
      pm1 * (1 - lossProb χ pm1 p0 p1 κ j (i - 1)) := by rw [betaCap_def]; ring
  have hbf_eq : betaCapFin χ pm1 p0 p1 κ n i j =
      1 - p1 * lossFinProb χ pm1 p0 p1 κ n j (i + 1) -
      p0 * lossFinProb χ pm1 p0 p1 κ n j i -
      pm1 * lossFinProb χ pm1 p0 p1 κ n j (i - 1) := by rw [betaCapFin_def]; linarith
  have hsub_eq :
      (1 - TauCeti.Probability.pgf id χ (betaCap χ pm1 p0 p1 κ i j)) -
      (1 - TauCeti.Probability.pgf id χ (betaCapFin χ pm1 p0 p1 κ n i j)) =
      TauCeti.Probability.pgf id χ (betaCapFin χ pm1 p0 p1 κ n i j) -
      TauCeti.Probability.pgf id χ (betaCap χ pm1 p0 p1 κ i j) := by ring
  rw [← hb_eq, ← hbf_eq, hsub_eq]
  refine hmvt.trans_eq ?_
  congr 1
  have hdiff : betaCapFin χ pm1 p0 p1 κ n i j - betaCap χ pm1 p0 p1 κ i j =
      pm1 * (lossProb χ pm1 p0 p1 κ j (i - 1) - lossFinProb χ pm1 p0 p1 κ n j (i - 1)) +
      p0 * (lossProb χ pm1 p0 p1 κ j i - lossFinProb χ pm1 p0 p1 κ n j i) +
      p1 * (lossProb χ pm1 p0 p1 κ j (i + 1) - lossFinProb χ pm1 p0 p1 κ n j (i + 1)) := by
    rw [betaCap_def, betaCapFin_def]; ring
  rw [hdiff]
  refine weighted_step_sum_eq (κ := κ) (s := i)
    (f := fun m ↦ lossProb χ pm1 p0 p1 κ j m - lossFinProb χ pm1 p0 p1 κ n j m) hi0 hiκ ?_ ?_
  · rw [lossProb_of_win_boundary χ hpm1.le hp0.le hp1.le hsum κ (Or.inr rfl),
      lossFinProb_of_win_boundary χ κ n (Or.inr rfl), sub_self]
  · rw [lossProb_of_loss_boundary χ hpm1.le hp0.le hp1.le hsum κ (by omega) (Or.inr le_rfl),
      lossFinProb_of_loss_boundary χ hpm1.le hp0.le hp1.le hsum κ n (by omega) (Or.inr le_rfl),
      sub_self]

private lemma tendsto_betaCapFin (κ i j : ℕ) :
    Tendsto (fun n ↦ betaCapFin χ pm1 p0 p1 κ n i j) atTop
      (𝓝 (betaCap χ pm1 p0 p1 κ i j)) := by
  simp only [betaCapFin_def, betaCap_def]
  exact ((tendsto_const_nhds.mul (tendsto_const_nhds.sub
    (tendsto_lossFinProb_lossProb χ hpm1.le hp0.le hp1.le hsum κ j (i - 1)))).add
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_lossFinProb_lossProb χ hpm1.le hp0.le hp1.le hsum κ j i)))).add
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_lossFinProb_lossProb χ hpm1.le hp0.le hp1.le hsum κ j (i + 1))))

omit hpm1 hp0 hp1 hsum in
private lemma summable_of_even_odd_shift {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (N₀ : ℕ)
    (heven : Summable (fun k ↦ f (N₀ + 2 * k)))
    (hodd : Summable (fun k ↦ f (N₀ + 1 + 2 * k))) :
    Summable f := by
  rw [← summable_nat_add_iff N₀]
  let g : ℕ → ℝ := fun m ↦ f (m + N₀)
  have h2 : ∀ M : ℕ, ∑ m ∈ Finset.range (2 * M), g m =
      ∑ k ∈ Finset.range M, (g (2 * k) + g (2 * k + 1)) := by
    intro M
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have he_g : Summable (fun k ↦ g (2 * k)) := by
    simpa only [g, Nat.add_comm] using heven
  have ho_g : Summable (fun k ↦ g (2 * k + 1)) := by
    have heq : (fun k ↦ g (2 * k + 1)) = (fun k ↦ f (N₀ + 1 + 2 * k)) := by
      ext k; simp only [g]; congr 1; omega
    rw [heq]; exact hodd
  have hsum_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, g m ≤
      ∑' k : ℕ, (g (2 * k) + g (2 * k + 1)) := fun N ↦ by
    have h1 : ∑ m ∈ Finset.range N, g m ≤ ∑ m ∈ Finset.range (2 * N), g m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun m _ _ ↦ hf (m + N₀)
    have h3 := (he_g.add ho_g).sum_le_tsum (Finset.range N)
      (fun k _ ↦ add_nonneg (hf _) (hf _))
    exact h1.trans ((h2 N).le.trans h3)
  exact summable_of_sum_range_le (fun m ↦ hf (m + N₀)) hsum_le

private lemma thm_3_pos_core (h0 : χ.real {0} < 1) {κ : ℕ} (hκ : 2 ≤ κ)
    (hd : ∀ i' j', 1 ≤ i' → i' < κ → 1 ≤ j' → j' < κ → drawProb χ pm1 p0 p1 κ i' j' = 0)
    (hC : ∀ i' j', 1 ≤ i' → i' < κ → 1 ≤ j' → j' < κ →
      ∑ s ∈ Finset.Ico 1 κ, ∑ t ∈ Finset.Ico 1 κ, cEntry χ pm1 p0 p1 κ i' j' s t < 1) :
    ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → expectedGameDuration χ pm1 p0 p1 κ i j < ⊤ := by
  let _ : Nonempty (Fin (κ - 1) × Fin (κ - 1)) := ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩⟩
  let C := cMatrix χ pm1 p0 p1 κ
  have hIrr := cMatrix_isIrreducible χ hpm1 hp0 hp1 hsum h0 hκ
  have hper_lt : C.perronRoot < 1 := perronRoot_cMatrix_lt_one χ hpm1 hp0 hp1 hsum h0 hκ hC
  obtain ⟨r, hr_pos, γ, hγ_pos, hCγ⟩ := hIrr.exists_mulVec_eq_smul
  have hr_eq : r = C.perronRoot :=
    (Matrix.perronRoot_eq_of_isIrreducible_mulVec hIrr hr_pos.le hγ_pos hCγ).symm
  have hr_lt : r < 1 := hr_eq ▸ hper_lt
  let ε : ℝ := (1 - r) / (2 * r)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hr_lt) (mul_pos two_pos hr_pos)
  let q : ℝ := (1 + ε) * r
  have hq_nonneg : 0 ≤ q := mul_nonneg (by linarith) hr_pos.le
  have hq_lt : q < 1 := by
    have hq_eq : q = (1 + r) / 2 := by dsimp [q, ε]; field_simp [hr_pos.ne']; ring
    linarith
  have hev_a : ∀ b : Fin (κ - 1) × Fin (κ - 1), ∀ᶠ n in atTop,
      betaCapFin χ pm1 p0 p1 κ n (b.1.1 + 1) (b.2.1 + 1) < 1 ∧
      deriv (TauCeti.Probability.pgf id χ)
        (betaCapFin χ pm1 p0 p1 κ n (b.1.1 + 1) (b.2.1 + 1)) ≤
        (1 + ε) * deriv (TauCeti.Probability.pgf id χ)
          (betaCap χ pm1 p0 p1 κ (b.1.1 + 1) (b.2.1 + 1)) := by
    intro b
    let s := b.1.1 + 1
    let t := b.2.1 + 1
    have hsκ : s < κ := by dsimp [s]; have := b.1.isLt; omega
    have htκ : t < κ := by dsimp [t]; have := b.2.isLt; omega
    have hb_mem := betaCap_mem_Ioo χ hpm1 hp0 hp1 hsum h0 (Nat.succ_pos _) hsκ
      (Nat.succ_pos _) htκ
    have htend := tendsto_betaCapFin χ hpm1 hp0 hp1 hsum κ s t
    have h1 : ∀ᶠ n in atTop, betaCapFin χ pm1 p0 p1 κ n s t < 1 :=
      htend.eventually (Iio_mem_nhds hb_mem.2)
    have hcont_at : ContinuousAt (deriv (TauCeti.Probability.pgf id χ))
        (betaCap χ pm1 p0 p1 κ s t) :=
      (continuousOn_deriv_pgf χ).continuousAt (Ioo_mem_nhds
        (by linarith [hb_mem.1]) hb_mem.2)
    have hderiv_pos : 0 < deriv (TauCeti.Probability.pgf id χ) (betaCap χ pm1 p0 p1 κ s t) :=
      deriv_pgf_pos_of_mem_Ioo χ h0 hb_mem
    have h2 : ∀ᶠ n in atTop,
        deriv (TauCeti.Probability.pgf id χ) (betaCapFin χ pm1 p0 p1 κ n s t) ≤
          (1 + ε) * deriv (TauCeti.Probability.pgf id χ) (betaCap χ pm1 p0 p1 κ s t) :=
      ((hcont_at.tendsto.comp htend).eventually (Iic_mem_nhds (by nlinarith)))
    exact h1.and h2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (eventually_all.mpr hev_a))
  let Δw : ℕ → ℕ → ℕ → ℝ := fun n i j ↦
    winProb χ pm1 p0 p1 κ i j - winFinProb χ pm1 p0 p1 κ n i j
  let Δl : ℕ → ℕ → ℕ → ℝ := fun n i j ↦
    lossProb χ pm1 p0 p1 κ i j - lossFinProb χ pm1 p0 p1 κ n i j
  have hΔw_nn : ∀ n i j, 0 ≤ Δw n i j := fun n i j ↦
    sub_nonneg.mpr (winFinProb_le_winProb χ hpm1.le hp0.le hp1.le hsum κ n i j)
  have hΔl_nn : ∀ n i j, 0 ≤ Δl n i j := fun n i j ↦
    sub_nonneg.mpr (lossFinProb_le_lossProb χ hpm1.le hp0.le hp1.le hsum κ n i j)
  have htwo : ∀ n, N₀ ≤ n → ∀ b : Fin (κ - 1) × Fin (κ - 1),
      Δw (n + 1) (b.1.1 + 1) (b.2.1 + 1) ≤
        (1 + ε) * ∑ a : Fin (κ - 1) × Fin (κ - 1),
          C a b * Δw (n - 1) (a.1.1 + 1) (a.2.1 + 1) := by
    intro n hn b
    let s := b.1.1 + 1
    let t := b.2.1 + 1
    have hsκ : s < κ := by dsimp [s]; have := b.1.isLt; omega
    have htκ : t < κ := by dsimp [t]; have := b.2.isLt; omega
    have hn1 : 1 ≤ n := (hN₀ n hn).1
    have hbf := ((hN₀ n hn).2 b).1
    have hdb := ((hN₀ n hn).2 b).2
    have hw_bd := win_diff_le_deriv_betaCapFin χ hpm1 hp0 hp1 hsum h0
      (Nat.succ_pos _) hsκ (Nat.succ_pos _) htκ hbf
    have hsum_dl_nn : 0 ≤ ∑ k : Fin (κ - 1), stepTransitionProb pm1 p0 p1 (k.1 + 1) s *
        Δl n t (k.1 + 1) := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (stepTransitionProb_nonneg hpm1.le hp0.le hp1.le _ _) (hΔl_nn n t _)
    have hw_bd' : Δw (n + 1) s t ≤
        (1 + ε) * deriv (TauCeti.Probability.pgf id χ) (betaCap χ pm1 p0 p1 κ s t) *
          ∑ k : Fin (κ - 1), stepTransitionProb pm1 p0 p1 (k.1 + 1) s * Δl n t (k.1 + 1) :=
      hw_bd.trans (mul_le_mul_of_nonneg_right hdb hsum_dl_nn)
    have hdl_bd : ∀ k : Fin (κ - 1), Δl n t (k.1 + 1) ≤
        deriv (TauCeti.Probability.pgf id χ) (alphaCap χ pm1 p0 p1 κ t (k.1 + 1)) *
          ∑ m : Fin (κ - 1), stepTransitionProb pm1 p0 p1 (m.1 + 1) t *
            Δw (n - 1) (k.1 + 1) (m.1 + 1) := by
      intro k
      have hkκ : k.1 + 1 < κ := by have := k.isLt; omega
      have hsucc : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
      simpa only [Δl, Δw, hsucc] using loss_diff_le_deriv_alphaCap χ hpm1 hp0 hp1 hsum h0
        (n := n - 1) (Nat.succ_pos _) htκ (Nat.succ_pos _) hkκ
    have hdb_nn : 0 ≤ (1 + ε) * deriv (TauCeti.Probability.pgf id χ)
        (betaCap χ pm1 p0 p1 κ s t) :=
      mul_nonneg (by linarith) (deriv_pgf_nonneg_of_mem_Ico χ
        (let hb := betaCap_mem_Ioo χ hpm1 hp0 hp1 hsum h0 (Nat.succ_pos _) hsκ
          (Nat.succ_pos _) htκ; ⟨hb.1.le, hb.2⟩))
    have hcomb := hw_bd'.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hdl_bd k)
        (stepTransitionProb_nonneg hpm1.le hp0.le hp1.le _ _)) hdb_nn)
    refine hcomb.trans_eq ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [C]
    rw [cMatrix_apply, cEntry_eq_mul]
    ring
  let φ : ℕ → ℝ := fun n ↦ ∑ a : Fin (κ - 1) × Fin (κ - 1), γ a * Δw n (a.1.1 + 1) (a.2.1 + 1)
  have hφ_nn : ∀ n, 0 ≤ φ n := fun n ↦ Finset.sum_nonneg fun a _ ↦
    mul_nonneg (hγ_pos a).le (hΔw_nn n _ _)
  have hφ_step : ∀ n, N₀ ≤ n → φ (n + 1) ≤ q * φ (n - 1) := by
    intro n hn
    calc φ (n + 1)
        ≤ ∑ b, γ b * ((1 + ε) * ∑ a, C a b * Δw (n - 1) (a.1.1 + 1) (a.2.1 + 1)) :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (htwo n hn b) (hγ_pos b).le
      _ = (1 + ε) * ∑ a, (∑ b, C a b * γ b) * Δw (n - 1) (a.1.1 + 1) (a.2.1 + 1) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = q * φ (n - 1) := by
          have hrow_eq : ∀ a, (∑ b, C a b * γ b) = r * γ a := fun a ↦ by
            dsimp only [C]
            simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using congrFun hCγ a
          simp_rw [hrow_eq]
          dsimp [φ, q]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hφ_geom : ∀ m, N₀ ≤ m → ∀ k : ℕ, φ (m + 2 * k) ≤ q ^ k * φ m := by
    intro m hm k; induction k with
    | zero => simp
    | succ k ih =>
      have hn : N₀ ≤ m + 2 * k + 1 := by omega
      have hst := hφ_step (m + 2 * k + 1) hn
      rw [show m + 2 * (k + 1) = (m + 2 * k + 1) + 1 by omega]
      rw [show (m + 2 * k + 1) - 1 = m + 2 * k by omega] at hst
      exact hst.trans ((mul_le_mul_of_nonneg_left ih hq_nonneg).trans_eq (by rw [pow_succ']; ring))
  have hφ_sum : Summable φ := by
    refine summable_of_even_odd_shift hφ_nn N₀ ?_ ?_
    · exact Summable.of_nonneg_of_le (fun k ↦ hφ_nn _) (fun k ↦ hφ_geom N₀ le_rfl k)
        ((summable_geometric_of_lt_one hq_nonneg hq_lt).mul_right (φ N₀))
    · exact Summable.of_nonneg_of_le (fun k ↦ hφ_nn _) (fun k ↦ hφ_geom (N₀ + 1) (by omega) k)
        ((summable_geometric_of_lt_one hq_nonneg hq_lt).mul_right (φ (N₀ + 1)))
  have hw_sum : ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → Summable (fun n ↦ Δw n i j) := by
    intro i j hi0 hiκ hj0 hjκ
    let a : Fin (κ - 1) × Fin (κ - 1) := ⟨⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩⟩
    have ha_i : a.1.1 + 1 = i := by dsimp [a]; omega
    have ha_j : a.2.1 + 1 = j := by dsimp [a]; omega
    have hle_φ : ∀ n, γ a * Δw n i j ≤ φ n := fun n ↦ by
      rw [← ha_i, ← ha_j]
      exact Finset.single_le_sum
        (fun b _ ↦ mul_nonneg (hγ_pos b).le (hΔw_nn n (b.1.1 + 1) (b.2.1 + 1)))
        (Finset.mem_univ a)
    have hγ_sum : Summable (fun n ↦ γ a * Δw n i j) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hγ_pos a).le (hΔw_nn n i j)) hle_φ hφ_sum
    simpa only [inv_mul_cancel_left₀ (hγ_pos a).ne'] using hγ_sum.mul_left (γ a)⁻¹
  have hl_sum : ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → Summable (fun n ↦ Δl n i j) := by
    intro i j hi0 hiκ hj0 hjκ
    rw [← summable_nat_add_iff 1]
    have hbd_sum : Summable (fun n : ℕ ↦
        deriv (TauCeti.Probability.pgf id χ) (alphaCap χ pm1 p0 p1 κ i j) *
          ∑ k : Fin (κ - 1), stepTransitionProb pm1 p0 p1 (k.1 + 1) i *
            Δw n j (k.1 + 1)) :=
      (summable_sum fun k _ ↦ (hw_sum j (k.1 + 1) hj0 hjκ (Nat.succ_pos _)
        (by have := k.isLt; omega)).mul_left (stepTransitionProb pm1 p0 p1 (k.1 + 1) i)).mul_left _
    exact Summable.of_nonneg_of_le (fun n ↦ hΔl_nn (n + 1) i j)
      (fun n ↦ loss_diff_le_deriv_alphaCap χ hpm1 hp0 hp1 hsum h0 hi0 hiκ hj0 hjκ) hbd_sum
  intro i j hi0 hiκ hj0 hjκ
  have hd_sum : Summable (fun n ↦ drawFinProb χ pm1 p0 p1 κ n i j) := by
    have heq : (fun n ↦ drawFinProb χ pm1 p0 p1 κ n i j) =
        (fun n ↦ Δw n i j + Δl n i j) := by
      ext n
      rw [drawFinProb_eq_one_sub χ hpm1.le hp0.le hp1.le hsum]
      have h1 := winProb_add_lossProb_add_drawProb_eq_one χ hpm1.le hp0.le hp1.le hsum κ i j
      rw [hd i j hi0 hiκ hj0 hjκ, add_zero] at h1
      dsimp [Δw, Δl]
      linarith
    rw [heq]
    exact (hw_sum i j hi0 hiκ hj0 hjκ).add (hl_sum i j hi0 hiκ hj0 hjκ)
  have hlayer := expectedGameDuration_le_tsum_drawFinProb χ hpm1.le hp0.le hp1.le hsum κ i j
    (hd i j hi0 hiκ hj0 hjκ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ drawFinProb_nonneg _ _ _ _ _ _ _ _) hd_sum]
    at hlayer
  exact lt_of_le_of_lt hlayer ENNReal.ofReal_lt_top

end GeometricContraction

/-! ### 2. `Theorem~\ref{thm:3}`, `Remark~\ref{rem:thm_3}`, and non-vacuity witness -/

section MainResults

/-- **`Theorem~\ref{thm:3}`** of `arXiv:2406.00831v1`: assuming $p_{-1}, p_0, p_1 > 0$,
$d_{i',j'} = 0$ for all $i', j' \in \{1, \dots, \kappa - 1\}$, and
$$\sum_{s,t \in \{1, \dots, \kappa - 1\}} C_{(s,t)}^{(i',j')} < 1$$
for all $i', j' \in \{1, \dots, \kappa - 1\}$, the expected game duration
$\mathbb{E}[\mathcal{T}_{i,j}]$ is finite for every $i, j \in \{1, \dots, \kappa - 1\}$. -/
theorem thm_3 (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 < pm1) (hp0 : 0 < p0) (hp1 : 0 < p1) (hsum : pm1 + p0 + p1 = 1) (κ : ℕ)
    (hd : ∀ i' j', 1 ≤ i' → i' < κ → 1 ≤ j' → j' < κ → drawProb χ pm1 p0 p1 κ i' j' = 0)
    (hC : ∀ i' j', 1 ≤ i' → i' < κ → 1 ≤ j' → j' < κ →
      ∑ s ∈ Finset.Ico 1 κ, ∑ t ∈ Finset.Ico 1 κ, cEntry χ pm1 p0 p1 κ i' j' s t < 1) :
    ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → expectedGameDuration χ pm1 p0 p1 κ i j < ⊤ := by
  by_cases hκ : 2 ≤ κ
  · by_cases hχ : χ.real {0} = 1
    · intro i j _ _ _ _
      rw [expectedGameDuration_eq_zero_of_measureReal_zero_eq_one χ hpm1.le hp0.le hp1.le hsum hχ]
      exact ENNReal.zero_lt_top
    · have h0 : χ.real {0} < 1 := lt_of_le_of_ne measureReal_le_one hχ
      exact thm_3_pos_core χ hpm1 hp0 hp1 hsum h0 hκ hd hC
  · intro i j hi0 hiκ hj0 hjκ
    omega

/-- **`Remark~\ref{rem:thm_3}`** of `arXiv:2406.00831v1`: when $p_{-1}, p_0, p_1 > 0$, assuming
$d_{i_0, j_0} = 0$ for a single interior pair $(i_0, j_0) \in \{1, \dots, \kappa - 1\}^2$ together
with `\eqref{thm:3:eq}` for all interior pairs suffices to conclude
$\mathbb{E}[\mathcal{T}_{i,j}] < \infty$ for every $i, j \in \{1, \dots, \kappa - 1\}$. -/
theorem rem_thm_3 (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
    (hpm1 : 0 < pm1) (hp0 : 0 < p0) (hp1 : 0 < p1) (hsum : pm1 + p0 + p1 = 1) (κ : ℕ)
    (i₀ j₀ : ℕ) (hi₀0 : 1 ≤ i₀) (hi₀κ : i₀ < κ) (hj₀0 : 1 ≤ j₀) (hj₀κ : j₀ < κ)
    (hd₀ : drawProb χ pm1 p0 p1 κ i₀ j₀ = 0)
    (hC : ∀ i' j', 1 ≤ i' → i' < κ → 1 ≤ j' → j' < κ →
      ∑ s ∈ Finset.Ico 1 κ, ∑ t ∈ Finset.Ico 1 κ, cEntry χ pm1 p0 p1 κ i' j' s t < 1) :
    ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → expectedGameDuration χ pm1 p0 p1 κ i j < ⊤ := by
  by_cases hχ : χ.real {0} = 1
  · intro i j _ _ _ _
    rw [expectedGameDuration_eq_zero_of_measureReal_zero_eq_one χ hpm1.le hp0.le hp1.le hsum hχ]
    exact ENNReal.zero_lt_top
  · have h0 : χ.real {0} < 1 := lt_of_le_of_ne measureReal_le_one hχ
    have hG : StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1) :=
      (strictMonoOn_pgf_Icc_iff χ).mpr h0
    have hd_all : ∀ i' j', 1 ≤ i' → i' < κ → 1 ≤ j' → j' < κ →
        drawProb χ pm1 p0 p1 κ i' j' = 0 := by
      rcases thm_2_part1 χ hpm1.le hp0.le hp1.le hsum hG κ hpm1 hp0 hp1 with hzero | hpos
      · exact hzero
      · exact False.elim ((hpos i₀ j₀ hi₀0 hi₀κ hj₀0 hj₀κ).ne' hd₀)
    exact thm_3 χ hpm1 hp0 hp1 hsum κ hd_all hC

/-- Intended-domain non-vacuity witness for `Theorem~\ref{thm:3}`: for $\kappa = 2$,
$\chi = \delta_1$, and $p_{-1} = p_0 = p_1 = 1/3$, we have $d_{1,1} = 0$,
$C_{(1,1)}^{(1,1)} = 1/9 < 1$, and `expectedGameDuration < ⊤`. -/
theorem diracOne_expectedGameDuration_lt_top :
    let χ : Measure ℕ := Measure.dirac 1
    let pm1 : ℝ := 1 / 3
    let p0 : ℝ := 1 / 3
    let p1 : ℝ := 1 / 3
    drawProb χ pm1 p0 p1 2 1 1 = 0 ∧
      cEntry χ pm1 p0 p1 2 1 1 1 1 = 1 / 9 ∧
      expectedGameDuration χ pm1 p0 p1 2 1 1 < ⊤ := by
  intro χ pm1 p0 p1
  have hpm1 : (0 : ℝ) < pm1 := by norm_num [pm1]
  have hp0 : (0 : ℝ) < p0 := by norm_num [p0]
  have hp1 : (0 : ℝ) < p1 := by norm_num [p1]
  have hsum : pm1 + p0 + p1 = 1 := by norm_num [pm1, p0, p1]
  have hpgf : TauCeti.Probability.pgf id χ = fun x : ℝ ↦ x := by
    ext x
    rw [TauCeti.Probability.pgf_def]
    simp [χ]
  have hderiv : ∀ x : ℝ, deriv (TauCeti.Probability.pgf id χ) x = 1 := fun x ↦ by
    rw [hpgf, deriv_id'']
  have hw0 : winProb χ pm1 p0 p1 2 1 0 = 1 :=
    winProb_of_win_boundary χ hpm1.le hp0.le hp1.le hsum 2 (Or.inr rfl)
  have hl0 : lossProb χ pm1 p0 p1 2 1 0 = 0 :=
    lossProb_of_win_boundary χ hpm1.le hp0.le hp1.le hsum 2 (Or.inr rfl)
  have hw2 : winProb χ pm1 p0 p1 2 1 2 = 0 :=
    winProb_of_loss_boundary χ hpm1.le hp0.le hp1.le hsum 2 (by omega) (Or.inr le_rfl)
  have hl2 : lossProb χ pm1 p0 p1 2 1 2 = 1 :=
    lossProb_of_loss_boundary χ hpm1.le hp0.le hp1.le hsum 2 (by omega) (Or.inr le_rfl)
  have hl11_eq := lossProb_eq χ hpm1.le hp0.le hp1.le hsum
    (κ := 2) (i := 1) (j := 1) le_rfl (by omega) le_rfl (by omega)
  have hw11_eq := winProb_eq χ hpm1.le hp0.le hp1.le hsum
    (κ := 2) (i := 1) (j := 1) le_rfl (by omega) le_rfl (by omega)
  rw [hpgf, hw0, hw2] at hl11_eq
  rw [hpgf, hl0, hl2] at hw11_eq
  have hl_val : lossProb χ pm1 p0 p1 2 1 1 = 1 / 2 := by
    dsimp only [pm1, p0, p1] at hl11_eq hw11_eq; linarith
  have hw_val : winProb χ pm1 p0 p1 2 1 1 = 1 / 2 := by
    dsimp only [pm1, p0, p1] at hl11_eq hw11_eq; linarith
  have hd_val : drawProb χ pm1 p0 p1 2 1 1 = 0 := by
    rw [drawProb_eq_one_sub χ hpm1.le hp0.le hp1.le hsum, hw_val, hl_val]; norm_num
  have hc_val : cEntry χ pm1 p0 p1 2 1 1 1 1 = 1 / 9 := by
    rw [cEntry_eq_mul, hderiv, hderiv, stepTransitionProb_def]
    norm_num [pm1, p0, p1]
  have hd_all : ∀ i' j', 1 ≤ i' → i' < 2 → 1 ≤ j' → j' < 2 →
      drawProb χ pm1 p0 p1 2 i' j' = 0 := by
    intro i' j' hi0 hiκ hj0 hjκ
    have : i' = 1 := by omega
    have : j' = 1 := by omega
    subst this; subst ‹i' = 1›; exact hd_val
  have hC_all : ∀ i' j', 1 ≤ i' → i' < 2 → 1 ≤ j' → j' < 2 →
      ∑ s ∈ Finset.Ico 1 2, ∑ t ∈ Finset.Ico 1 2, cEntry χ pm1 p0 p1 2 i' j' s t < 1 := by
    intro i' j' hi0 hiκ hj0 hjκ
    have : i' = 1 := by omega
    have : j' = 1 := by omega
    subst this; subst ‹i' = 1›
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, hc_val]
    norm_num
  exact ⟨hd_val, hc_val, thm_3 χ hpm1 hp0 hp1 hsum 2 hd_all hC_all 1 1 le_rfl (by omega)
    le_rfl (by omega)⟩

end MainResults

end Papers.arxiv_2406_00831

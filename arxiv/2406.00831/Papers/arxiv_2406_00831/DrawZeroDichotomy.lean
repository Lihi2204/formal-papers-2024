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

public import Papers.arxiv_2406_00831.GameRecurrences

/-!
# Dichotomy and Zero-Propagation for Draw Probabilities (`Theorem~\ref{thm:2}`)

This module formalizes `Theorem~\ref{thm:2}` of `arXiv:2406.00831v1`, characterizing how
$d_{i,j} = 0$ propagates across $(i,j) \in \{1, \dots, \kappa - 1\}^2$ when the offspring PGF
$G$ is strictly increasing on $[0, 1]$:

1. $p_{-1}, p_0, p_1 > 0$ (`\eqref{draw_1}`): either $d_{i,j} = 0$ for all $(i,j)$, or
   $d_{i,j} > 0$ for all $(i,j)$.
2. $p_{-1} = 0 < p_0, p_1$ (`\eqref{draw_2}`): symmetry $d_{i,j} = 0 \iff d_{j,i} = 0$ and upward
   zero-propagation.
3. $p_1 = 0 < p_{-1}, p_0$ (`\eqref{draw_3}`): symmetry $d_{i,j} = 0 \iff d_{j,i} = 0$ and
   downward zero-propagation.
4. $p_0 = 0 < p_{-1}, p_1$ (`\eqref{draw_4}`): $d_{i_1, j_1} = 0 \iff d_{i_2, j_2} = 0$ whenever
   $(i_1 - i_2) + (j_1 - j_2)$ is even.

## Main declarations

- `Papers.arxiv_2406_00831.drawProb_of_boundary`: boundary vanishing $d_{i,j} = 0$.
- `Papers.arxiv_2406_00831.drawProb_eq_zero_iff_weighted_sum`: weighted draw-zero criterion.
- `Papers.arxiv_2406_00831.thm_2_part1`–`Papers.arxiv_2406_00831.thm_2_part4` and
  `Papers.arxiv_2406_00831.thm_2` (`Theorem~\ref{thm:2}`).
- `Papers.arxiv_2406_00831.strictMonoOn_pgf_Icc_dirac_two`: non-vacuity for $\chi = \delta_2$.

## Source correspondence

- `arXiv:2406.00831v1` §4 (`Theorem~\ref{thm:2}`): `thm_2_part1`–`thm_2_part4`, `thm_2`.
- `arXiv:2406.00831v1` §6.4 (`\eqref{draw_0_equiv_cond_1}`–`\eqref{p_{0}_draw_eq_1}`):
  `drawProb_eq_zero_iff_weighted_sum` and regime proofs.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Boundary vanishing and the weighted-sum criterion for `d_{i,j} = 0` -/

section DrawZeroCriterion

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)

include hpm1 hp0 hp1 hsum

/-- On immediate-win or immediate-loss boundary states (`i = 0 ∨ κ ≤ i ∨ j = 0 ∨ κ ≤ j`),
the draw probability $d_{i,j}$ vanishes. -/
theorem drawProb_of_boundary (κ : ℕ) {i j : ℕ} (h : i = 0 ∨ κ ≤ i ∨ j = 0 ∨ κ ≤ j) :
    drawProb χ pm1 p0 p1 κ i j = 0 := by
  rw [drawProb_eq_one_sub χ hpm1 hp0 hp1 hsum]
  by_cases hwin : κ ≤ i ∨ j = 0
  · rw [winProb_of_win_boundary χ hpm1 hp0 hp1 hsum κ hwin,
      lossProb_of_win_boundary χ hpm1 hp0 hp1 hsum κ hwin]; ring
  · have hloss : i = 0 ∨ κ ≤ j := by
      rcases h with rfl | hi | rfl | hj
      · exact Or.inl rfl
      · exact False.elim (hwin (Or.inl hi))
      · exact False.elim (hwin (Or.inr rfl))
      · exact Or.inr hj
    rw [winProb_of_loss_boundary χ hpm1 hp0 hp1 hsum κ hwin hloss,
      lossProb_of_loss_boundary χ hpm1 hp0 hp1 hsum κ hwin hloss]; ring

/-- Weighted-sum characterization (`\eqref{draw_0_equiv_cond_1}`, `\eqref{draw_0_equiv_cond_14}`):
when $G$ is strictly increasing on $[0, 1]$ and $1 \le i, j < \kappa$,
$$d_{i,j} = 0 \iff p_1 d_{j, i+1} + p_0 d_{j, i} + p_{-1} d_{j, i-1} = 0.$$ -/
theorem drawProb_eq_zero_iff_weighted_sum
    (hG : StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))
    {κ i j : ℕ} (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    drawProb χ pm1 p0 p1 κ i j = 0 ↔
      p1 * drawProb χ pm1 p0 p1 κ j (i + 1) + p0 * drawProb χ pm1 p0 p1 κ j i +
        pm1 * drawProb χ pm1 p0 p1 κ j (i - 1) = 0 := by
  let a : ℝ := p1 * winProb χ pm1 p0 p1 κ j (i + 1) + p0 * winProb χ pm1 p0 p1 κ j i +
    pm1 * winProb χ pm1 p0 p1 κ j (i - 1)
  let b : ℝ := p1 * (1 - lossProb χ pm1 p0 p1 κ j (i + 1)) +
    p0 * (1 - lossProb χ pm1 p0 p1 κ j i) + pm1 * (1 - lossProb χ pm1 p0 p1 κ j (i - 1))
  have hw := fun k ↦ And.intro (winProb_nonneg χ pm1 p0 p1 κ j k)
    (winProb_le_one χ hpm1 hp0 hp1 hsum κ j k)
  have hl := fun k ↦ And.intro (lossProb_nonneg χ pm1 p0 p1 κ j k)
    (lossProb_le_one χ hpm1 hp0 hp1 hsum κ j k)
  have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [a]; nlinarith [(hw (i + 1)).1, (hw i).1, (hw (i - 1)).1],
      by dsimp [a]; nlinarith [(hw (i + 1)).2, (hw i).2, (hw (i - 1)).2]⟩
  have hb_mem : b ∈ Icc (0 : ℝ) 1 :=
    ⟨by dsimp [b]; nlinarith [(hl (i + 1)).2, (hl i).2, (hl (i - 1)).2],
      by dsimp [b]; nlinarith [(hl (i + 1)).1, (hl i).1, (hl (i - 1)).1]⟩
  have hdiff : b - a =
      p1 * drawProb χ pm1 p0 p1 κ j (i + 1) + p0 * drawProb χ pm1 p0 p1 κ j i +
        pm1 * drawProb χ pm1 p0 p1 κ j (i - 1) := by
    dsimp [a, b]
    rw [drawProb_eq_one_sub χ hpm1 hp0 hp1 hsum κ j (i + 1),
      drawProb_eq_one_sub χ hpm1 hp0 hp1 hsum κ j i,
      drawProb_eq_one_sub χ hpm1 hp0 hp1 hsum κ j (i - 1)]; ring
  rw [drawProb_eq_zero_iff χ hpm1 hp0 hp1 hsum κ i j,
    lossProb_eq χ hpm1 hp0 hp1 hsum hi0 hiκ hj0 hjκ,
    winProb_eq_one_sub_pgf χ hpm1 hp0 hp1 hsum hi0 hiκ hj0 hjκ]
  change TauCeti.Probability.pgf id χ a = 1 - (1 - TauCeti.Probability.pgf id χ b) ↔ _
  rw [sub_sub_cancel]
  exact ⟨fun h ↦ by have := hG.injOn ha_mem hb_mem h; linarith [hdiff],
    fun h ↦ by rw [show a = b by linarith [hdiff]]⟩

end DrawZeroCriterion

private lemma two_nonneg_weighted_sum_eq_zero {p q d₁ d₂ : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) : p * d₁ + q * d₂ = 0 ↔ d₁ = 0 ∧ d₂ = 0 := by
  constructor
  · intro h
    have h1 : p * d₁ = 0 := by linarith [mul_nonneg hp.le hd₁, mul_nonneg hq.le hd₂]
    have h2 : q * d₂ = 0 := by linarith [mul_nonneg hp.le hd₁, mul_nonneg hq.le hd₂]
    exact ⟨(mul_eq_zero.mp h1).resolve_left hp.ne', (mul_eq_zero.mp h2).resolve_left hq.ne'⟩
  · rintro ⟨rfl, rfl⟩; ring

private lemma three_nonneg_weighted_sum_eq_zero {p q r d₁ d₂ d₃ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hd₃ : 0 ≤ d₃) :
    p * d₁ + q * d₂ + r * d₃ = 0 ↔ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 := by
  constructor
  · intro h
    have hp1 := mul_nonneg hp.le hd₁; have hq2 := mul_nonneg hq.le hd₂
    have hr3 := mul_nonneg hr.le hd₃
    exact ⟨(mul_eq_zero.mp (by linarith)).resolve_left hp.ne',
      (mul_eq_zero.mp (by linarith)).resolve_left hq.ne',
      (mul_eq_zero.mp (by linarith)).resolve_left hr.ne'⟩
  · rintro ⟨rfl, rfl, rfl⟩; ring

private lemma drawProb_p0_zero_ind_step {P P' Q₁ Q₂ : Prop} {a b : ℕ}
    (hstep : P ↔ P') (hab : b = a + 2) (ih : (Even a → (P' ↔ Q₁)) ∧ (¬ Even a → (P' ↔ Q₂))) :
    (Even b → (P ↔ Q₁)) ∧ (¬ Even b → (P ↔ Q₂)) := by
  have hev : Even a ↔ Even b := by subst hab; simp [Nat.even_add]
  exact ⟨fun h ↦ hstep.trans (ih.1 (hev.mpr h)),
    fun h ↦ hstep.trans (ih.2 (fun h' ↦ h (hev.mp h')))⟩

/-! ### 2. Part (i): strictly positive edge-weight probabilities (`\eqref{draw_1}`) -/

section Theorem2Regimes

variable (χ : Measure ℕ) [IsProbabilityMeasure χ] {pm1 p0 p1 : ℝ}
  (hpm1 : 0 ≤ pm1) (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hsum : pm1 + p0 + p1 = 1)
  (hG : StrictMonoOn (TauCeti.Probability.pgf id χ) (Icc (0 : ℝ) 1))

include hpm1 hp0 hp1 hsum hG

private lemma drawProb_eq_zero_iff_three (hpm1_pos : 0 < pm1) (hp0_pos : 0 < p0)
    (hp1_pos : 0 < p1) (κ i j : ℕ) (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    drawProb χ pm1 p0 p1 κ i j = 0 ↔
      drawProb χ pm1 p0 p1 κ j (i + 1) = 0 ∧ drawProb χ pm1 p0 p1 κ j i = 0 ∧
        drawProb χ pm1 p0 p1 κ j (i - 1) = 0 := by
  rw [drawProb_eq_zero_iff_weighted_sum χ hpm1 hp0 hp1 hsum hG hi0 hiκ hj0 hjκ]
  exact three_nonneg_weighted_sum_eq_zero hp1_pos hp0_pos hpm1_pos
    (drawProb_nonneg _ _ _ _ _ _ _) (drawProb_nonneg _ _ _ _ _ _ _)
    (drawProb_nonneg _ _ _ _ _ _ _)

private lemma drawProb_symm_of_pos (hpm1_pos : 0 < pm1) (hp0_pos : 0 < p0) (hp1_pos : 0 < p1)
    (κ i j : ℕ) (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ j i = 0 := by
  have h3 := drawProb_eq_zero_iff_three χ hpm1 hp0 hp1 hsum hG hpm1_pos hp0_pos hp1_pos κ
  exact ⟨fun h ↦ (h3 i j hi0 hiκ hj0 hjκ |>.mp h).2.1,
    fun h ↦ (h3 j i hj0 hjκ hi0 hiκ |>.mp h).2.1⟩

private lemma drawProb_succ_left_of_pos (hpm1_pos : 0 < pm1) (hp0_pos : 0 < p0) (hp1_pos : 0 < p1)
    (κ i j : ℕ) (hi0 : 1 ≤ i) (hiκ : i + 1 < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ (i + 1) j = 0 := by
  have h3 := drawProb_eq_zero_iff_three χ hpm1 hp0 hp1 hsum hG hpm1_pos hp0_pos hp1_pos κ
  have hsym := drawProb_symm_of_pos χ hpm1 hp0 hp1 hsum hG hpm1_pos hp0_pos hp1_pos κ
  constructor
  · intro h
    exact (hsym j (i + 1) hj0 hjκ (by omega) hiκ).mp (h3 i j hi0 (by omega) hj0 hjκ |>.mp h).1
  · intro h
    have h1 := (h3 (i + 1) j (by omega) hiκ hj0 hjκ |>.mp h).2.2
    rw [Nat.add_sub_cancel] at h1
    exact (hsym j i hj0 hjκ hi0 (by omega)).mp h1

/-- **`Theorem~\ref{thm:2}` part `\eqref{draw_1}`**: when $p_{-1}, p_0, p_1 > 0$ and $G$ is
strictly increasing on $[0, 1]$, either $d_{i,j} = 0$ for all interior pairs $(i,j)$, or else
$d_{i,j} > 0$ for all interior pairs $(i,j)$. -/
theorem thm_2_part1 (κ : ℕ) (hpm1_pos : 0 < pm1) (hp0_pos : 0 < p0) (hp1_pos : 0 < p1) :
    (∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → drawProb χ pm1 p0 p1 κ i j = 0) ∨
      (∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → 0 < drawProb χ pm1 p0 p1 κ i j) := by
  have hsucc := drawProb_succ_left_of_pos χ hpm1 hp0 hp1 hsum hG hpm1_pos hp0_pos hp1_pos κ
  have hsym := drawProb_symm_of_pos χ hpm1 hp0 hp1 hsum hG hpm1_pos hp0_pos hp1_pos κ
  have hstep : ∀ m j, 1 ≤ m → m < κ → 1 ≤ j → j < κ →
      (drawProb χ pm1 p0 p1 κ m j = 0 ↔ drawProb χ pm1 p0 p1 κ 1 j = 0) := by
    intro m j; induction m with
    | zero => intro hm0; omega
    | succ m ih =>
      intro hm0 hmκ hj0 hjκ
      rcases eq_or_lt_of_le hm0 with h1 | h2
      · have : m = 0 := by omega
        subst this; exact Iff.rfl
      · exact (hsucc m j (by omega) hmκ hj0 hjκ).symm.trans (ih (by omega) (by omega) hj0 hjκ)
  have hequiv : ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ →
      (drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ 1 1 = 0) :=
    fun i j hi0 hiκ hj0 hjκ ↦ (hstep i j hi0 hiκ hj0 hjκ).trans
      ((hsym 1 j le_rfl (by omega) hj0 hjκ).trans (hstep j 1 hj0 hjκ le_rfl (by omega)))
  by_cases h11 : drawProb χ pm1 p0 p1 κ 1 1 = 0
  · exact Or.inl fun i j hi0 hiκ hj0 hjκ ↦ (hequiv i j hi0 hiκ hj0 hjκ).mpr h11
  · exact Or.inr fun i j hi0 hiκ hj0 hjκ ↦ lt_of_le_of_ne (drawProb_nonneg χ pm1 p0 p1 κ i j)
      (fun h0 ↦ h11 ((hequiv i j hi0 hiκ hj0 hjκ).mp h0.symm))

/-! ### 3. Parts (ii) and (iii): one boundary edge-weight probability vanishes -/

private lemma drawProb_eq_zero_iff_two_of_pm1_zero (hpm1_zero : pm1 = 0) (hp0_pos : 0 < p0)
    (hp1_pos : 0 < p1) (κ i j : ℕ) (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    drawProb χ pm1 p0 p1 κ i j = 0 ↔
      drawProb χ pm1 p0 p1 κ j (i + 1) = 0 ∧ drawProb χ pm1 p0 p1 κ j i = 0 := by
  rw [drawProb_eq_zero_iff_weighted_sum χ hpm1 hp0 hp1 hsum hG hi0 hiκ hj0 hjκ]
  simp only [hpm1_zero, zero_mul, add_zero]
  exact two_nonneg_weighted_sum_eq_zero hp1_pos hp0_pos
    (drawProb_nonneg _ _ _ _ _ _ _) (drawProb_nonneg _ _ _ _ _ _ _)

/-- **`Theorem~\ref{thm:2}` part `\eqref{draw_2}`**: when $p_{-1} = 0$ and $p_0, p_1 > 0$,
$d_{i,j} = 0 \iff d_{j,i} = 0$ on $\{1, \dots, \kappa - 1\}^2$, draw-zero propagates to
$(i+1, j)$ and $(i, j+1)$ in the interior, and along the $\kappa - 1$ boundaries. -/
theorem thm_2_part2 (κ : ℕ) (hpm1_zero : pm1 = 0) (hp0_pos : 0 < p0) (hp1_pos : 0 < p1) :
    (∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ →
      (drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ j i = 0)) ∧
    (∀ i j, 1 ≤ i → i + 1 < κ → 1 ≤ j → j + 1 < κ →
      drawProb χ pm1 p0 p1 κ i j = 0 →
        drawProb χ pm1 p0 p1 κ (i + 1) j = 0 ∧ drawProb χ pm1 p0 p1 κ i (j + 1) = 0) ∧
    (∀ j, 1 ≤ j → j + 1 < κ →
      drawProb χ pm1 p0 p1 κ (κ - 1) j = 0 → drawProb χ pm1 p0 p1 κ (κ - 1) (j + 1) = 0) ∧
    (∀ i, 1 ≤ i → i + 1 < κ →
      drawProb χ pm1 p0 p1 κ i (κ - 1) = 0 → drawProb χ pm1 p0 p1 κ (i + 1) (κ - 1) = 0) := by
  have hrec := drawProb_eq_zero_iff_two_of_pm1_zero χ hpm1 hp0 hp1 hsum hG
    hpm1_zero hp0_pos hp1_pos κ
  have hsymm : ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ →
      (drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ j i = 0) :=
    fun i j hi0 hiκ hj0 hjκ ↦ ⟨fun h ↦ ((hrec i j hi0 hiκ hj0 hjκ).mp h).2,
      fun h ↦ ((hrec j i hj0 hjκ hi0 hiκ).mp h).2⟩
  refine ⟨hsymm, ?_, ?_, ?_⟩
  · intro i j hi0 hiκ hj0 hjκ h
    have h1 := (hrec i j hi0 (by omega) hj0 (by omega)).mp h
    exact ⟨(hsymm j (i + 1) hj0 (by omega) (by omega) hiκ).mp h1.1,
      ((hrec j i hj0 (by omega) hi0 (by omega)).mp h1.2).1⟩
  · intro j hj0 hjκ h
    exact ((hrec j (κ - 1) hj0 (by omega) (by omega) (by omega)).mp
      ((hsymm (κ - 1) j (by omega) (by omega) hj0 (by omega)).mp h)).1
  · intro i hi0 hiκ h
    exact (hsymm (κ - 1) (i + 1) (by omega) (by omega) (by omega) hiκ).mp
      ((hrec i (κ - 1) hi0 (by omega) (by omega) (by omega)).mp h).1

private lemma drawProb_eq_zero_iff_two_of_p1_zero (hp1_zero : p1 = 0) (hpm1_pos : 0 < pm1)
    (hp0_pos : 0 < p0) (κ i j : ℕ) (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    drawProb χ pm1 p0 p1 κ i j = 0 ↔
      drawProb χ pm1 p0 p1 κ j i = 0 ∧ drawProb χ pm1 p0 p1 κ j (i - 1) = 0 := by
  rw [drawProb_eq_zero_iff_weighted_sum χ hpm1 hp0 hp1 hsum hG hi0 hiκ hj0 hjκ]
  simp only [hp1_zero, zero_mul, zero_add]
  exact two_nonneg_weighted_sum_eq_zero hp0_pos hpm1_pos
    (drawProb_nonneg _ _ _ _ _ _ _) (drawProb_nonneg _ _ _ _ _ _ _)

/-- **`Theorem~\ref{thm:2}` part `\eqref{draw_3}`**: when $p_1 = 0$ and $p_{-1}, p_0 > 0$,
$d_{i,j} = 0 \iff d_{j,i} = 0$ on $\{1, \dots, \kappa - 1\}^2$, draw-zero propagates to
$(i-1, j)$ and $(i, j-1)$ in the interior, and along the $1$-boundaries. -/
theorem thm_2_part3 (κ : ℕ) (hp1_zero : p1 = 0) (hpm1_pos : 0 < pm1) (hp0_pos : 0 < p0) :
    (∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ →
      (drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ j i = 0)) ∧
    (∀ i j, 2 ≤ i → i < κ → 2 ≤ j → j < κ →
      drawProb χ pm1 p0 p1 κ i j = 0 →
        drawProb χ pm1 p0 p1 κ (i - 1) j = 0 ∧ drawProb χ pm1 p0 p1 κ i (j - 1) = 0) ∧
    (∀ j, 2 ≤ j → j < κ →
      drawProb χ pm1 p0 p1 κ 1 j = 0 → drawProb χ pm1 p0 p1 κ 1 (j - 1) = 0) ∧
    (∀ i, 2 ≤ i → i < κ →
      drawProb χ pm1 p0 p1 κ i 1 = 0 → drawProb χ pm1 p0 p1 κ (i - 1) 1 = 0) := by
  have hrec := drawProb_eq_zero_iff_two_of_p1_zero χ hpm1 hp0 hp1 hsum hG
    hp1_zero hpm1_pos hp0_pos κ
  have hsymm : ∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ →
      (drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ j i = 0) :=
    fun i j hi0 hiκ hj0 hjκ ↦ ⟨fun h ↦ ((hrec i j hi0 hiκ hj0 hjκ).mp h).1,
      fun h ↦ ((hrec j i hj0 hjκ hi0 hiκ).mp h).1⟩
  refine ⟨hsymm, ?_, ?_, ?_⟩
  · intro i j hi2 hiκ hj2 hjκ h
    have h1 := (hrec i j (by omega) hiκ (by omega) hjκ).mp h
    exact ⟨(hsymm j (i - 1) (by omega) hjκ (by omega) (by omega)).mp h1.2,
      ((hrec j i (by omega) hjκ (by omega) hiκ).mp h1.1).2⟩
  · intro j hj2 hjκ h
    exact ((hrec j 1 (by omega) hjκ le_rfl (by omega)).mp
      ((hsymm 1 j le_rfl (by omega) (by omega) hjκ).mp h)).2
  · intro i hi2 hiκ h
    exact (hsymm 1 (i - 1) le_rfl (by omega) (by omega) (by omega)).mp
      ((hrec i 1 (by omega) hiκ le_rfl (by omega)).mp h).2

/-! ### 4. Part (iv): vanishing zero-step probability (`\eqref{draw_4}`) -/

private lemma drawProb_eq_zero_iff_two_of_p0_zero (hp0_zero : p0 = 0) (hpm1_pos : 0 < pm1)
    (hp1_pos : 0 < p1) (κ i j : ℕ) (hi0 : 1 ≤ i) (hiκ : i < κ) (hj0 : 1 ≤ j) (hjκ : j < κ) :
    drawProb χ pm1 p0 p1 κ i j = 0 ↔
      drawProb χ pm1 p0 p1 κ j (i + 1) = 0 ∧ drawProb χ pm1 p0 p1 κ j (i - 1) = 0 := by
  rw [drawProb_eq_zero_iff_weighted_sum χ hpm1 hp0 hp1 hsum hG hi0 hiκ hj0 hjκ]
  simp only [hp0_zero, zero_mul, add_zero]
  exact two_nonneg_weighted_sum_eq_zero hp1_pos hpm1_pos
    (drawProb_nonneg _ _ _ _ _ _ _) (drawProb_nonneg _ _ _ _ _ _ _)

private lemma drawProb_eq_zero_iff_succ_succ (hp0_zero : p0 = 0) (hpm1_pos : 0 < pm1)
    (hp1_pos : 0 < p1) (κ i j : ℕ)
    (hi0 : 1 ≤ i) (hiκ : i + 1 < κ) (hj0 : 1 ≤ j) (hjκ : j + 1 < κ) :
    drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ (i + 1) (j + 1) = 0 := by
  have hrec := drawProb_eq_zero_iff_two_of_p0_zero χ hpm1 hp0 hp1 hsum hG
    hp0_zero hpm1_pos hp1_pos κ
  constructor
  · intro h
    exact ((hrec j (i + 1) hj0 (by omega) (by omega) hiκ).mp
      ((hrec i j hi0 (by omega) hj0 (by omega)).mp h).1).1
  · intro h
    have h1 := ((hrec (i + 1) (j + 1) (by omega) hiκ (by omega) hjκ).mp h).2
    rw [Nat.add_sub_cancel] at h1
    have h2 := ((hrec (j + 1) i (by omega) hjκ hi0 (by omega)).mp h1).2
    rwa [Nat.add_sub_cancel] at h2

private lemma drawProb_eq_zero_iff_swap_step (hp0_zero : p0 = 0) (hpm1_pos : 0 < pm1)
    (hp1_pos : 0 < p1) (κ i j : ℕ)
    (hi0 : 1 ≤ i) (hiκ : i + 1 < κ) (hj0 : 1 ≤ j) (hjκ : j + 1 < κ) :
    drawProb χ pm1 p0 p1 κ (i + 1) j = 0 ↔ drawProb χ pm1 p0 p1 κ i (j + 1) = 0 := by
  have hrec := drawProb_eq_zero_iff_two_of_p0_zero χ hpm1 hp0 hp1 hsum hG
    hp0_zero hpm1_pos hp1_pos κ
  constructor
  · intro h
    have h1 := ((hrec (i + 1) j (by omega) hiκ hj0 (by omega)).mp h).2
    rw [Nat.add_sub_cancel] at h1
    exact ((hrec j i hj0 (by omega) hi0 (by omega)).mp h1).1
  · intro h
    have h1 := ((hrec i (j + 1) hi0 (by omega) (by omega) hjκ).mp h).1
    have h2 := ((hrec (j + 1) (i + 1) (by omega) hjκ (by omega) hiκ).mp h1).2
    rwa [Nat.add_sub_cancel] at h2

private lemma drawProb_p0_zero_equiv_base (κ : ℕ) (hp0_zero : p0 = 0) (hpm1_pos : 0 < pm1)
    (hp1_pos : 0 < p1) :
    ∀ n i j : ℕ, i + j = n → 1 ≤ i → i < κ → 1 ≤ j → j < κ →
      (Even (i + j) → (drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ 1 1 = 0)) ∧
      (¬ Even (i + j) → (drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ 1 2 = 0)) := by
  have hdiag := drawProb_eq_zero_iff_succ_succ χ hpm1 hp0 hp1 hsum hG hp0_zero hpm1_pos hp1_pos κ
  have hswap := drawProb_eq_zero_iff_swap_step χ hpm1 hp0 hp1 hsum hG hp0_zero hpm1_pos hp1_pos κ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i j hsum_ij hi0 hiκ hj0 hjκ
    by_cases h22 : 2 ≤ i ∧ 2 ≤ j
    · have hstep := hdiag (i - 1) (j - 1) (by omega) (by omega) (by omega) (by omega)
      rw [show (i - 1) + 1 = i by omega, show (j - 1) + 1 = j by omega] at hstep
      exact drawProb_p0_zero_ind_step hstep.symm (by omega)
        (ih _ (by omega) (i - 1) (j - 1) rfl (by omega) (by omega) (by omega) (by omega))
    · rcases eq_or_lt_of_le hi0 with rfl | hi2
      · rcases eq_or_lt_of_le hj0 with rfl | hj2
        · exact ⟨fun _ ↦ Iff.rfl, fun h ↦ False.elim (h ⟨1, rfl⟩)⟩
        · rcases eq_or_lt_of_le (by omega : 2 ≤ j) with rfl | hj3
          · exact ⟨fun h ↦ False.elim ((by decide : ¬ Even (1 + 2)) h), fun _ ↦ Iff.rfl⟩
          · have hs := hswap 1 (j - 1) le_rfl (by omega) (by omega) (by omega)
            rw [show (j - 1) + 1 = j by omega] at hs
            have hd := hdiag 1 (j - 2) le_rfl (by omega) (by omega) (by omega)
            rw [show (j - 2) + 1 = j - 1 by omega] at hd
            exact drawProb_p0_zero_ind_step (hs.symm.trans hd.symm) (by omega)
              (ih _ (by omega) 1 (j - 2) rfl le_rfl (by omega) (by omega) (by omega))
      · have hj1 : j = 1 := by omega
        subst hj1
        rcases eq_or_lt_of_le (by omega : 2 ≤ i) with rfl | hi3
        · exact ⟨fun h ↦ False.elim ((by decide : ¬ Even (2 + 1)) h),
            fun _ ↦ hswap 1 1 le_rfl (by omega) le_rfl (by omega)⟩
        · have hs := hswap (i - 1) 1 (by omega) (by omega) le_rfl (by omega)
          rw [show (i - 1) + 1 = i by omega] at hs
          have hd := hdiag (i - 2) 1 (by omega) (by omega) le_rfl (by omega)
          rw [show (i - 2) + 1 = i - 1 by omega] at hd
          exact drawProb_p0_zero_ind_step (hs.trans hd.symm) (by omega)
            (ih _ (by omega) (i - 2) 1 rfl (by omega) (by omega) le_rfl (by omega))

/-- **`Theorem~\ref{thm:2}` part `\eqref{draw_4}`**: when $p_0 = 0$ and $p_{-1}, p_1 > 0$,
$d_{i_1, j_1} = 0 \iff d_{i_2, j_2} = 0$ whenever $(i_1 - i_2) + (j_1 - j_2)$ is even. -/
theorem thm_2_part4 (κ : ℕ) (hp0_zero : p0 = 0) (hpm1_pos : 0 < pm1) (hp1_pos : 0 < p1) :
    ∀ i₁ j₁ i₂ j₂, 1 ≤ i₁ → i₁ < κ → 1 ≤ j₁ → j₁ < κ →
      1 ≤ i₂ → i₂ < κ → 1 ≤ j₂ → j₂ < κ →
      Even ((i₁ : ℤ) - (i₂ : ℤ) + ((j₁ : ℤ) - (j₂ : ℤ))) →
      (drawProb χ pm1 p0 p1 κ i₁ j₁ = 0 ↔ drawProb χ pm1 p0 p1 κ i₂ j₂ = 0) := by
  intro i₁ j₁ i₂ j₂ hi₁0 hi₁κ hj₁0 hj₁κ hi₂0 hi₂κ hj₂0 hj₂κ heven_diff
  have heq_sub : (i₁ : ℤ) - (i₂ : ℤ) + ((j₁ : ℤ) - (j₂ : ℤ)) =
      ((i₁ + j₁ : ℕ) : ℤ) - ((i₂ + j₂ : ℕ) : ℤ) := by push_cast; ring
  rw [heq_sub, Int.even_sub] at heven_diff
  norm_cast at heven_diff
  have hbase := drawProb_p0_zero_equiv_base χ hpm1 hp0 hp1 hsum hG κ hp0_zero hpm1_pos hp1_pos
  have h1 := hbase (i₁ + j₁) i₁ j₁ rfl hi₁0 hi₁κ hj₁0 hj₁κ
  have h2 := hbase (i₂ + j₂) i₂ j₂ rfl hi₂0 hi₂κ hj₂0 hj₂κ
  by_cases hev : Even (i₁ + j₁)
  · exact (h1.1 hev).trans (h2.1 (heven_diff.mp hev)).symm
  · exact (h1.2 hev).trans (h2.2 (fun h ↦ hev (heven_diff.mpr h))).symm

/-! ### 5. Complete `Theorem~\ref{thm:2}` and non-vacuity benchmark -/

/-- **`Theorem~\ref{thm:2}`** of `arXiv:2406.00831v1`: complete four-regime dichotomy and
propagation characterization for $d_{i,j} = 0$ when $G$ is strictly increasing on $[0, 1]$. -/
theorem thm_2 (κ : ℕ) :
    (0 < pm1 → 0 < p0 → 0 < p1 →
      (∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → drawProb χ pm1 p0 p1 κ i j = 0) ∨
      (∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ → 0 < drawProb χ pm1 p0 p1 κ i j)) ∧
    (pm1 = 0 → 0 < p0 → 0 < p1 →
      (∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ →
        (drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ j i = 0)) ∧
      (∀ i j, 1 ≤ i → i + 1 < κ → 1 ≤ j → j + 1 < κ →
        drawProb χ pm1 p0 p1 κ i j = 0 →
          drawProb χ pm1 p0 p1 κ (i + 1) j = 0 ∧ drawProb χ pm1 p0 p1 κ i (j + 1) = 0) ∧
      (∀ j, 1 ≤ j → j + 1 < κ →
        drawProb χ pm1 p0 p1 κ (κ - 1) j = 0 → drawProb χ pm1 p0 p1 κ (κ - 1) (j + 1) = 0) ∧
      (∀ i, 1 ≤ i → i + 1 < κ →
        drawProb χ pm1 p0 p1 κ i (κ - 1) = 0 → drawProb χ pm1 p0 p1 κ (i + 1) (κ - 1) = 0)) ∧
    (p1 = 0 → 0 < pm1 → 0 < p0 →
      (∀ i j, 1 ≤ i → i < κ → 1 ≤ j → j < κ →
        (drawProb χ pm1 p0 p1 κ i j = 0 ↔ drawProb χ pm1 p0 p1 κ j i = 0)) ∧
      (∀ i j, 2 ≤ i → i < κ → 2 ≤ j → j < κ →
        drawProb χ pm1 p0 p1 κ i j = 0 →
          drawProb χ pm1 p0 p1 κ (i - 1) j = 0 ∧ drawProb χ pm1 p0 p1 κ i (j - 1) = 0) ∧
      (∀ j, 2 ≤ j → j < κ →
        drawProb χ pm1 p0 p1 κ 1 j = 0 → drawProb χ pm1 p0 p1 κ 1 (j - 1) = 0) ∧
      (∀ i, 2 ≤ i → i < κ →
        drawProb χ pm1 p0 p1 κ i 1 = 0 → drawProb χ pm1 p0 p1 κ (i - 1) 1 = 0)) ∧
    (p0 = 0 → 0 < pm1 → 0 < p1 →
      ∀ i₁ j₁ i₂ j₂, 1 ≤ i₁ → i₁ < κ → 1 ≤ j₁ → j₁ < κ →
        1 ≤ i₂ → i₂ < κ → 1 ≤ j₂ → j₂ < κ →
        Even ((i₁ : ℤ) - (i₂ : ℤ) + ((j₁ : ℤ) - (j₂ : ℤ))) →
        (drawProb χ pm1 p0 p1 κ i₁ j₁ = 0 ↔ drawProb χ pm1 p0 p1 κ i₂ j₂ = 0)) :=
  ⟨thm_2_part1 χ hpm1 hp0 hp1 hsum hG κ, thm_2_part2 χ hpm1 hp0 hp1 hsum hG κ,
    thm_2_part3 χ hpm1 hp0 hp1 hsum hG κ, thm_2_part4 χ hpm1 hp0 hp1 hsum hG κ⟩

end Theorem2Regimes

/-- Non-vacuity benchmark: the $2$-regular offspring distribution $\chi = \delta_2$ satisfies the
strict monotonicity hypothesis `StrictMonoOn (pgf id χ) (Icc 0 1)` of `Theorem~\ref{thm:2}`. -/
theorem strictMonoOn_pgf_Icc_dirac_two :
    StrictMonoOn (TauCeti.Probability.pgf id (Measure.dirac (2 : ℕ))) (Icc (0 : ℝ) 1) := by
  rw [strictMonoOn_pgf_Icc_iff]
  have h0 : (Measure.dirac (2 : ℕ)) ({0} : Set ℕ) = 0 := by
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]; simp
  simp [Measure.real, h0]

end Papers.arxiv_2406_00831

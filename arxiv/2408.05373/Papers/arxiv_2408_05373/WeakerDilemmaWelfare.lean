module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: The Anh Han, Manh Hong Duong, and Matjaz Perc,
"Evolutionary mechanisms that promote cooperation may not promote social welfare",
arXiv:2408.05373 (v2), https://arxiv.org/abs/2408.05373 (J. R. Soc. Interface 21, 20240547, 2024,
DOI 10.1098/rsif.2024.0547). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
equations, and analytical results translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2408_05373.InstitutionalIncentives

/-!
# Weaker-Dilemma Social Welfare Monotonicity under Dilemma-Strength Scaling

This module formalizes the dilemma-strength analysis from Section 2.1 (line 201), Section 3.2
(line 364), and Supporting Information Figure S5 (line 523) of Han, Duong, and Perc
(`arXiv:2408.05373v2`) for the scaled Prisoner's Dilemma `scaledPDPayoffMatrix R P`
($T - R = P - S = 1$, varying $R - P$):

- **Exact scaled-PD welfare identities** (`matrixStateTotalPayoff_scaledPD`,
  `socialWelfare_scaledPD_eq`, `instRewardNetWelfare_scaledPD_eq`,
  `instPunishNetWelfare_scaledPD_eq`): under $S = P - 1$ and $T = R + 1$, off-diagonal payoffs sum
  to $R + P$, yielding $SW_{\mathrm{PD}}(p) = P + (R - P) f_C(p)$ identically for all $N \ge 2$.
- **Finite-population fitness gap and cooperation anti-monotonicity**
  (`pairwiseFitness_scaledPD_diff`, `instRewardCoopFreq_scaledPD_shift_delta`,
  `instRewardCoopFreq_scaledPD_eq_of_sub_eq`, `instRewardCoopFreq_scaledPD_strictAnti`): on
  interior states, $f_C(\mathbf{n}) - f_D(\mathbf{n}) = -((R - P) + N) / (N - 1)$, so equilibrium
  cooperation depends solely on $R - P$ and strictly decreases as $R - P$ increases when
  $\beta > 0$ and $\mu < 1$.
- **Weak-selection and neutral-drift weaker-dilemma monotonicity**
  (`instRewardNetWelfare_lt_of_scaledPD_lt`, `instPunishNetWelfare_lt_of_scaledPD_lt`,
  `instRewardNetWelfare_lt_of_scaledPD_zero_beta`, `instPunishNetWelfare_lt_of_scaledPD_zero_beta`,
  `instRewardNetWelfare_lt_of_scaledPD_figS5`, `instPunishNetWelfare_lt_of_scaledPD_figS5`):
  for weak selection $0 \le \beta$ (covering the exact Figure S5 parameters) and at neutral drift
  $\beta = 0$, strictly increasing $R - P$ (via $R_1 < R_2$ at fixed $P$) strictly increases both
  `instRewardNetWelfare` and `instPunishNetWelfare`.
- **Asymptotic weaker-dilemma divergence and strong-selection boundary**
  (`tendsto_instRewardNetWelfare_scaledPD_atTop`, `tendsto_instPunishNetWelfare_scaledPD_atTop`,
  `not_global_mono_scaledPD_strong_selection_witness`): both net welfares diverge to $+\infty$ as
  $R \to +\infty$ for all $\beta \in \mathbb{R}$, whereas at strong selection
  $\beta = 8 \log 2$ ($N = 2, \mu = 1/1000, \delta = 3/2, a = b = 2$) increasing $R$ from $1/2$
  to $1$ strictly decreases both net welfares.

## Source correspondence

Anchored to `revised1_-_clean.tex` (`arXiv:2408.05373v2`), Section 2.1 (line 201), Section 3.2
(line 364), and Supporting Information Figure S5 (line 523).
-/

public section

namespace Papers.arxiv_2408_05373

open scoped BigOperators
open Filter Finset ProbabilityTheory

section ScaledPDIdentities

private lemma one_le_real_of_nat' {N : ℕ} (hN : 1 ≤ N) : (0 : ℝ) < (N : ℝ) := by
  have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma two_le_real_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma pop_two_cast_sub_one (k : ℕ) :
    ((k : ℝ) * (((k - 1 : ℕ) : ℝ))) = (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel]; push_cast; ring

/-- Exact statewise total PD payoff under `scaledPDPayoffMatrix R P` (`S = P - 1`, `T = R + 1`):
`matrixStateTotalPayoff (scaledPDPayoffMatrix R P) n = n₀ * R + n₁ * P` for every `2 ≤ N`. -/
theorem matrixStateTotalPayoff_scaledPD {N : ℕ} (hN : 2 ≤ N) (R P : ℝ)
    (n : PopulationState 2 N) :
    matrixStateTotalPayoff (scaledPDPayoffMatrix R P) n =
      ((n.1 0 : ℕ) : ℝ) * R + ((n.1 1 : ℕ) : ℝ) * P := by
  have hN1 := two_le_real_sub_one_pos hN
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hsum : ((n.1 0 : ℕ) : ℝ) + ((n.1 1 : ℕ) : ℝ) = (N : ℝ) := by
    have h := n.2
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  simp only [matrixStateTotalPayoff_def, stateTotalPayoff_def, Fin.sum_univ_two,
    pairwiseFitness_def, scaledPDPayoffMatrix_apply, pdPayoffMatrix_apply, ↓reduceIte,
    (by decide : (1 : Fin 2) ≠ 0), herase0, herase1, Finset.sum_singleton]
  rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hN1.ne']
  have h0 : ((n.1 0 : ℕ) : ℝ) * ((((n.1 0 : ℕ) - 1 : ℕ) : ℝ) * R +
      ((n.1 1 : ℕ) : ℝ) * (P - 1)) =
      ((n.1 0 : ℕ) : ℝ) * (((n.1 0 : ℕ) : ℝ) - 1) * R +
      ((n.1 0 : ℕ) : ℝ) * ((n.1 1 : ℕ) : ℝ) * (P - 1) := by
    rw [mul_add, ← mul_assoc, pop_two_cast_sub_one]; ring
  have h1 : ((n.1 1 : ℕ) : ℝ) * ((((n.1 1 : ℕ) - 1 : ℕ) : ℝ) * P +
      ((n.1 0 : ℕ) : ℝ) * (R + 1)) =
      ((n.1 1 : ℕ) : ℝ) * (((n.1 1 : ℕ) : ℝ) - 1) * P +
      ((n.1 1 : ℕ) : ℝ) * ((n.1 0 : ℕ) : ℝ) * (R + 1) := by
    rw [mul_add, ← mul_assoc, pop_two_cast_sub_one]; ring
  rw [h0, h1]
  linear_combination (((n.1 0 : ℕ) : ℝ) * R + ((n.1 1 : ℕ) : ℝ) * P) * hsum

/-- Exact baseline PD social welfare under `scaledPDPayoffMatrix R P`:
`socialWelfare (matrixStateTotalPayoff (scaledPDPayoffMatrix R P)) p = P + (R - P) * f_C`. -/
theorem socialWelfare_scaledPD_eq {N : ℕ} (hN : 2 ≤ N) (R P : ℝ)
    {p : PopulationState 2 N → ℝ} (hp : IsProbDist p) :
    socialWelfare (matrixStateTotalPayoff (scaledPDPayoffMatrix R P)) p =
      P + (R - P) * strategyFreq p 0 := by
  have hNpos := one_le_real_of_nat' (by omega : 1 ≤ N)
  have hsum := sum_strategyFreq_eq_one (by omega : 1 ≤ N) hp
  rw [Fin.sum_univ_two] at hsum
  have hsw : socialWelfare (matrixStateTotalPayoff (scaledPDPayoffMatrix R P)) p =
      R * strategyFreq p 0 + P * strategyFreq p 1 := by
    simp only [socialWelfare_def, strategyFreq_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [matrixStateTotalPayoff_scaledPD hN R P n]
    field_simp [hNpos.ne']
  rw [hsw, show strategyFreq p 1 = 1 - strategyFreq p 0 by linarith]
  ring

/-- Closed-form institutional reward net social welfare under `scaledPDPayoffMatrix R P`. -/
theorem instRewardNetWelfare_scaledPD_eq {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R P δ a : ℝ) :
    instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ a =
      P + (R - P + δ * (1 - 1 / a)) *
        instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ := by
  rw [instRewardNetWelfare_eq]
  have hp := stationaryDist_isProbDist (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1 β
    (instRewardFitness R (P - 1) (R + 1) P δ)
  have hsw := socialWelfare_scaledPD_eq hN R P hp
  rw [scaledPDPayoffMatrix_def] at hsw
  rw [hsw, ← instRewardCoopFreq_def]
  ring

/-- Closed-form institutional punishment net social welfare under `scaledPDPayoffMatrix R P`. -/
theorem instPunishNetWelfare_scaledPD_eq {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R P δ b : ℝ) :
    instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ b =
      P - δ * (1 + 1 / b) + (R - P + δ * (1 + 1 / b)) *
        instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ := by
  rw [instPunishNetWelfare_eq, ← instRewardStationaryDist_eq_instPunishStationaryDist,
    ← instRewardCoopFreq_eq_instPunishCoopFreq]
  have hp := stationaryDist_isProbDist (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1 β
    (instRewardFitness R (P - 1) (R + 1) P δ)
  have hsw := socialWelfare_scaledPD_eq hN R P hp
  rw [scaledPDPayoffMatrix_def] at hsw
  rw [hsw, ← instRewardCoopFreq_def]
  ring

/-- On every interior state (`1 ≤ n₀` and `1 ≤ n₁`), the cooperator-minus-defector pairwise
fitness gap in `scaledPDPayoffMatrix R P` equals `-((R - P + N) / (N - 1))`. -/
theorem pairwiseFitness_scaledPD_diff {N : ℕ} (hN : 2 ≤ N) (R P : ℝ) (n : PopulationState 2 N)
    (h0 : 1 ≤ (n.1 0 : ℕ)) (h1 : 1 ≤ (n.1 1 : ℕ)) :
    pairwiseFitness (scaledPDPayoffMatrix R P) n 0 -
      pairwiseFitness (scaledPDPayoffMatrix R P) n 1 =
      -(((R - P) + (N : ℝ)) / ((N : ℝ) - 1)) := by
  have hN1 := two_le_real_sub_one_pos hN
  have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have hsum : ((n.1 0 : ℕ) : ℝ) + ((n.1 1 : ℕ) : ℝ) = (N : ℝ) := by
    have h := n.2
    rw [Fin.sum_univ_two] at h
    exact_mod_cast h
  simp only [pairwiseFitness_def, scaledPDPayoffMatrix_apply, pdPayoffMatrix_apply, ↓reduceIte,
    (by decide : (1 : Fin 2) ≠ 0), herase0, herase1, Finset.sum_singleton]
  rw [Nat.cast_sub h0, Nat.cast_sub h1, Nat.cast_one]
  field_simp [hN1.ne']
  linear_combination -hsum

/-- Changing `(R, P)` in `scaledPDPayoffMatrix` is equivalent for equilibrium cooperation to
shifting the institutional incentive impact `δ` by `-((R₂ - P₂) - (R₁ - P₁)) / (N - 1)`. -/
theorem instRewardCoopFreq_scaledPD_shift_delta {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β R₁ P₁ R₂ P₂ δ : ℝ) :
    instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₂ (P₂ - 1) (R₂ + 1) P₂ δ =
      instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₁ (P₁ - 1) (R₁ + 1) P₁
        (δ - ((R₂ - P₂) - (R₁ - P₁)) / ((N : ℝ) - 1)) := by
  have hN1 := two_le_real_sub_one_pos hN
  have hstat :
      stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β
          (instRewardFitness R₂ (P₂ - 1) (R₂ + 1) P₂ δ) =
        stationaryDist (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β
          (instRewardFitness R₁ (P₁ - 1) (R₁ + 1) P₁
            (δ - ((R₂ - P₂) - (R₁ - P₁)) / ((N : ℝ) - 1))) := by
    apply stationaryDist_congr_fitness_diff (by omega) (by omega : 1 ≤ N) hμ0 hμ1 β
    intro n i j hij hi hj
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change instRewardFitness R₂ (P₂ - 1) (R₂ + 1) P₂ δ n 0 -
          instRewardFitness R₂ (P₂ - 1) (R₂ + 1) P₂ δ n 1 =
        instRewardFitness R₁ (P₁ - 1) (R₁ + 1) P₁
          (δ - ((R₂ - P₂) - (R₁ - P₁)) / ((N : ℝ) - 1)) n 0 -
        instRewardFitness R₁ (P₁ - 1) (R₁ + 1) P₁
          (δ - ((R₂ - P₂) - (R₁ - P₁)) / ((N : ℝ) - 1)) n 1
      simp only [instRewardFitness_zero, instRewardFitness_one]
      have hd1 := pairwiseFitness_scaledPD_diff hN R₁ P₁ n hi hj
      have hd2 := pairwiseFitness_scaledPD_diff hN R₂ P₂ n hi hj
      rw [scaledPDPayoffMatrix_def] at hd1 hd2
      rw [add_sub_right_comm, hd2]
      rw [add_sub_right_comm, hd1]
      field_simp [hN1.ne']
      ring
    · change instRewardFitness R₂ (P₂ - 1) (R₂ + 1) P₂ δ n 1 -
          instRewardFitness R₂ (P₂ - 1) (R₂ + 1) P₂ δ n 0 =
        instRewardFitness R₁ (P₁ - 1) (R₁ + 1) P₁
          (δ - ((R₂ - P₂) - (R₁ - P₁)) / ((N : ℝ) - 1)) n 1 -
        instRewardFitness R₁ (P₁ - 1) (R₁ + 1) P₁
          (δ - ((R₂ - P₂) - (R₁ - P₁)) / ((N : ℝ) - 1)) n 0
      simp only [instRewardFitness_one, instRewardFitness_zero]
      have hd1 := pairwiseFitness_scaledPD_diff hN R₁ P₁ n hj hi
      have hd2 := pairwiseFitness_scaledPD_diff hN R₂ P₂ n hj hi
      rw [scaledPDPayoffMatrix_def] at hd1 hd2
      have h1' : pairwiseFitness (pdPayoffMatrix R₁ (P₁ - 1) (R₁ + 1) P₁) n 1 -
          pairwiseFitness (pdPayoffMatrix R₁ (P₁ - 1) (R₁ + 1) P₁) n 0 =
          ((R₁ - P₁) + (N : ℝ)) / ((N : ℝ) - 1) := by linarith
      have h2' : pairwiseFitness (pdPayoffMatrix R₂ (P₂ - 1) (R₂ + 1) P₂) n 1 -
          pairwiseFitness (pdPayoffMatrix R₂ (P₂ - 1) (R₂ + 1) P₂) n 0 =
          ((R₂ - P₂) + (N : ℝ)) / ((N : ℝ) - 1) := by linarith
      rw [← sub_sub, h2', ← sub_sub, h1']
      field_simp [hN1.ne']
      ring
    · exact absurd rfl hij
  rw [instRewardCoopFreq_def, instRewardCoopFreq_def, hstat]

/-- Under `scaledPDPayoffMatrix`, equilibrium cooperation depends solely on the dilemma-strength
parameter `R - P`. -/
theorem instRewardCoopFreq_scaledPD_eq_of_sub_eq {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) {R₁ P₁ R₂ P₂ : ℝ} (hgap : R₁ - P₁ = R₂ - P₂) (δ : ℝ) :
    instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₂ (P₂ - 1) (R₂ + 1) P₂ δ =
      instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₁ (P₁ - 1) (R₁ + 1) P₁ δ := by
  rw [instRewardCoopFreq_scaledPD_shift_delta hN hμ0 hμ1 β R₁ P₁ R₂ P₂ δ, hgap]
  simp

/-- **Finite-population cooperation effect of weaker dilemmas**: for `2 ≤ N`, `0 < μ < 1`, and
`0 < β`, increasing `R - P` in `scaledPDPayoffMatrix` strictly *reduces* equilibrium cooperation
frequency because the interior fitness gap `-((R - P) + N) / (N - 1)` becomes more negative. -/
theorem instRewardCoopFreq_scaledPD_strictAnti {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ < 1) {β : ℝ} (hβ : 0 < β) {R₁ P₁ R₂ P₂ : ℝ} (hgap : R₁ - P₁ < R₂ - P₂)
    (δ : ℝ) :
    instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1.le β R₂ (P₂ - 1) (R₂ + 1) P₂ δ <
      instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1.le β R₁ (P₁ - 1) (R₁ + 1) P₁ δ := by
  have hN1 := two_le_real_sub_one_pos hN
  rw [instRewardCoopFreq_scaledPD_shift_delta hN hμ0 hμ1.le β R₁ P₁ R₂ P₂ δ]
  refine strictMono_instRewardCoopFreq_delta hN hμ0 hμ1 hβ R₁ (P₁ - 1) (R₁ + 1) P₁ ?_
  have hpos : 0 < ((R₂ - P₂) - (R₁ - P₁)) / ((N : ℝ) - 1) := div_pos (by linarith) hN1
  linarith

end ScaledPDIdentities

section WeakerDilemmaMonotonicity

private lemma fermiProb_add_nonneg_le_self {x s : ℝ} (hs : 0 ≤ s) :
    (1 + Real.exp (x + s))⁻¹ ≤ (1 + Real.exp x)⁻¹ := by
  have h1 : 0 < 1 + Real.exp x := by positivity
  rw [inv_le_inv₀ (by positivity) h1]
  linarith [Real.exp_le_exp.mpr (show x ≤ x + s by linarith)]

private lemma exp_neg_mul_fermiProb_le_add {x s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-s) * (1 + Real.exp x)⁻¹ ≤ (1 + Real.exp (x + s))⁻¹ := by
  have hexp_ge : 1 ≤ Real.exp s := Real.one_le_exp hs
  rw [Real.exp_neg, ← mul_inv]
  have hpos1 : 0 < 1 + Real.exp (x + s) := by positivity
  have hpos2 : 0 < Real.exp s * (1 + Real.exp x) := by positivity
  rw [inv_le_inv₀ hpos2 hpos1, mul_add, mul_one, ← Real.exp_add, add_comm s x]
  linarith

private lemma fermiProb_sub_nonneg_ge_self {x s : ℝ} (hs : 0 ≤ s) :
    (1 + Real.exp x)⁻¹ ≤ (1 + Real.exp (x - s))⁻¹ := by
  have hpos : 0 < 1 + Real.exp (x - s) := by positivity
  rw [inv_le_inv₀ (by positivity) hpos]
  linarith [Real.exp_le_exp.mpr (show x - s ≤ x by linarith)]

private lemma fermiProb_sub_nonneg_le_exp_mul {x s : ℝ} (hs : 0 ≤ s) :
    (1 + Real.exp (x - s))⁻¹ ≤ Real.exp s * (1 + Real.exp x)⁻¹ := by
  have hexp_ge : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hpos1 : 0 < 1 + Real.exp (x - s) := by positivity
  have hpos2 : 0 < 1 + Real.exp x := by positivity
  calc
    (1 + Real.exp (x - s))⁻¹
      = Real.exp s * ((1 + Real.exp (x - s))⁻¹ * (Real.exp s)⁻¹) := by
          have hne := (Real.exp_pos s).ne'
          field_simp [hne]
    _ = Real.exp s * ((1 + Real.exp (x - s)) * Real.exp s)⁻¹ := by rw [mul_inv]
    _ ≤ Real.exp s * (1 + Real.exp x)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos s).le
          rw [inv_le_inv₀ (by positivity) hpos2, add_mul, one_mul, ← Real.exp_add,
            show x - s + s = x by ring]
          linarith

private lemma instRewardFitness_scaledPD_one_sub_zero {N : ℕ} (hN : 2 ≤ N) (R P δ : ℝ)
    (n : PopulationState 2 N) (h0 : 1 ≤ (n.1 0 : ℕ)) (h1 : 1 ≤ (n.1 1 : ℕ)) :
    instRewardFitness R (P - 1) (R + 1) P δ n 1 -
      instRewardFitness R (P - 1) (R + 1) P δ n 0 =
      ((R - P) + (N : ℝ)) / ((N : ℝ) - 1) - δ := by
  simp only [instRewardFitness_one, instRewardFitness_zero]
  have hd := pairwiseFitness_scaledPD_diff hN R P n h0 h1
  rw [scaledPDPayoffMatrix_def] at hd
  linarith

private lemma prod_le_prod_nonneg' {ι : Type*} (s : Finset ι) (g₁ g₂ : ι → ℝ)
    (hg₁ : ∀ i ∈ s, 0 ≤ g₁ i) (hg₁₂ : ∀ i ∈ s, g₁ i ≤ g₂ i) :
    ∏ i ∈ s, g₁ i ≤ ∏ i ∈ s, g₂ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hg₁₂ a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hg₁ i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg₁₂ i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hg₁ i (Finset.mem_insert_of_mem hi))
      ((hg₁ a (Finset.mem_insert_self a s)).trans (hg₁₂ a (Finset.mem_insert_self a s)))

/-- Exponential lower bound on equilibrium cooperation frequency as dilemma strength weakens
(`R₁ ≤ R₂` at fixed `P` under `0 ≤ β`):
`Real.exp (-2 * N * β * (R₂ - R₁) / (N - 1)) * f_C(R₁) ≤ f_C(R₂)`. -/
theorem instRewardCoopFreq_scaledPD_exp_lower_bound {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {β : ℝ} (hβ : 0 ≤ β) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) (P δ : ℝ) :
    Real.exp (-2 * (N : ℝ) * β * (R₂ - R₁) / ((N : ℝ) - 1)) *
        instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₁ (P - 1) (R₁ + 1) P δ ≤
      instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₂ (P - 1) (R₂ + 1) P δ := by
  have hNpos := one_le_real_of_nat' (by omega : 1 ≤ N)
  have hN1 := two_le_real_sub_one_pos hN
  let f1 := instRewardFitness (N := N) R₁ (P - 1) (R₁ + 1) P δ
  let f2 := instRewardFitness (N := N) R₂ (P - 1) (R₂ + 1) P δ
  let s : ℝ := β * (R₂ - R₁) / ((N : ℝ) - 1)
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hβ (sub_nonneg.mpr hR)) hN1.le
  have hexp_s_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hbirth (j : ℕ) (hj : j < N) :
      Real.exp (-s) * twoStrategyBirthRate μ β f1 j hj ≤ twoStrategyBirthRate μ β f2 j hj ∧
        twoStrategyBirthRate μ β f2 j hj ≤ twoStrategyBirthRate μ β f1 j hj := by
    simp only [twoStrategyBirthRate_def, stepTransitionProb_def, coopState_one, coopState_zero,
      Nat.cast_ofNat]
    have hcoeff_nonneg : 0 ≤ (((N - j : ℕ) : ℝ) / (N : ℝ)) :=
      div_nonneg (Nat.cast_nonneg _) hNpos.le
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, add_zero]
      constructor
      · calc
          Real.exp (-s) * ((((N - 0 : ℕ) : ℝ) / (N : ℝ)) * (μ / (2 - 1)))
            = (((N - 0 : ℕ) : ℝ) / (N : ℝ)) * (Real.exp (-s) * (μ / (2 - 1))) := by ring
          _ ≤ (((N - 0 : ℕ) : ℝ) / (N : ℝ)) * (1 * (μ / (2 - 1))) := by
              refine mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
              exact mul_le_mul_of_nonneg_right hexp_s_le (div_nonneg hμ0.le (by norm_num))
          _ = (((N - 0 : ℕ) : ℝ) / (N : ℝ)) * (μ / (2 - 1)) := by ring
      · exact le_rfl
    · have h0 : 1 ≤ ((coopState N j (by omega)).1 0 : ℕ) := by simp; omega
      have h1 : 1 ≤ ((coopState N j (by omega)).1 1 : ℕ) := by simp; omega
      have hdiff1 := instRewardFitness_scaledPD_one_sub_zero hN R₁ P δ (coopState N j (by omega))
        h0 h1
      have hdiff2 := instRewardFitness_scaledPD_one_sub_zero hN R₂ P δ (coopState N j (by omega))
        h0 h1
      have harg : β * (f2 (coopState N j (by omega)) 1 - f2 (coopState N j (by omega)) 0) =
          β * (f1 (coopState N j (by omega)) 1 - f1 (coopState N j (by omega)) 0) + s := by
        dsimp only [f1, f2, s]
        rw [hdiff1, hdiff2]
        field_simp [hN1.ne']
        ring
      have hfermi1 : Real.exp (-s) *
            fermiProb β (f1 (coopState N j (by omega)) 1) (f1 (coopState N j (by omega)) 0) ≤
          fermiProb β (f2 (coopState N j (by omega)) 1) (f2 (coopState N j (by omega)) 0) := by
        rw [fermiProb_def, fermiProb_def, harg]
        exact exp_neg_mul_fermiProb_le_add hs
      have hfermi2 :
          fermiProb β (f2 (coopState N j (by omega)) 1) (f2 (coopState N j (by omega)) 0) ≤
            fermiProb β (f1 (coopState N j (by omega)) 1) (f1 (coopState N j (by omega)) 0) := by
        rw [fermiProb_def, fermiProb_def, harg]
        exact fermiProb_add_nonneg_le_self hs
      have hwt : 0 ≤ (1 - μ) * ((j : ℝ) / (N : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hμ1) (div_nonneg (Nat.cast_nonneg _) hNpos.le)
      constructor
      · rw [← mul_assoc, mul_comm (Real.exp (-s)) _, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
        rw [mul_add]
        refine add_le_add ?_ ?_
        · simpa [one_mul] using mul_le_of_le_one_left (div_nonneg hμ0.le (by norm_num)) hexp_s_le
        · rw [← mul_assoc, mul_comm (Real.exp (-s)) _, mul_assoc]
          exact mul_le_mul_of_nonneg_left hfermi1 hwt
      · gcongr
  have hdeath (j : ℕ) (hj : j < N) :
      twoStrategyDeathRate μ β f1 j hj ≤ twoStrategyDeathRate μ β f2 j hj ∧
        twoStrategyDeathRate μ β f2 j hj ≤ Real.exp s * twoStrategyDeathRate μ β f1 j hj := by
    simp only [twoStrategyDeathRate_def, stepTransitionProb_def, coopState_zero, coopState_one,
      Nat.cast_ofNat]
    have hcoeff_nonneg : 0 ≤ (((j + 1 : ℕ) : ℝ) / (N : ℝ)) :=
      div_nonneg (Nat.cast_nonneg _) hNpos.le
    by_cases hjN : j + 1 = N
    · have hzero : N - (j + 1) = 0 := by omega
      simp only [hzero, Nat.cast_zero, zero_div, mul_zero, zero_mul, add_zero]
      refine ⟨le_rfl, ?_⟩
      calc
        (((j + 1 : ℕ) : ℝ) / (N : ℝ)) * (μ / (2 - 1))
          = (((j + 1 : ℕ) : ℝ) / (N : ℝ)) * (1 * (μ / (2 - 1))) := by ring
        _ ≤ (((j + 1 : ℕ) : ℝ) / (N : ℝ)) * (Real.exp s * (μ / (2 - 1))) := by
            refine mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
            exact mul_le_mul_of_nonneg_right (Real.one_le_exp hs) (div_nonneg hμ0.le (by norm_num))
        _ = Real.exp s * ((((j + 1 : ℕ) : ℝ) / (N : ℝ)) * (μ / (2 - 1))) := by ring
    · have h0 : 1 ≤ ((coopState N (j + 1) (by omega)).1 0 : ℕ) := by simp
      have h1 : 1 ≤ ((coopState N (j + 1) (by omega)).1 1 : ℕ) := by simp; omega
      have hdiff1 := instRewardFitness_scaledPD_one_sub_zero hN R₁ P δ
        (coopState N (j + 1) (by omega)) h0 h1
      have hdiff2 := instRewardFitness_scaledPD_one_sub_zero hN R₂ P δ
        (coopState N (j + 1) (by omega)) h0 h1
      have harg :
          β * (f2 (coopState N (j + 1) (by omega)) 0 - f2 (coopState N (j + 1) (by omega)) 1) =
            β * (f1 (coopState N (j + 1) (by omega)) 0 - f1 (coopState N (j + 1) (by omega)) 1) -
              s := by
        dsimp only [f1, f2, s]
        have hdiff1' : f1 (coopState N (j + 1) (by omega)) 0 -
            f1 (coopState N (j + 1) (by omega)) 1 =
            -(((R₁ - P) + (N : ℝ)) / ((N : ℝ) - 1)) + δ := by
          dsimp only [f1]; linarith
        have hdiff2' : f2 (coopState N (j + 1) (by omega)) 0 -
            f2 (coopState N (j + 1) (by omega)) 1 =
            -(((R₂ - P) + (N : ℝ)) / ((N : ℝ) - 1)) + δ := by
          dsimp only [f2]; linarith
        rw [hdiff1', hdiff2']
        field_simp [hN1.ne']
        ring
      have hfermi1 :
          fermiProb β (f1 (coopState N (j + 1) (by omega)) 0)
              (f1 (coopState N (j + 1) (by omega)) 1) ≤
            fermiProb β (f2 (coopState N (j + 1) (by omega)) 0)
              (f2 (coopState N (j + 1) (by omega)) 1) := by
        rw [fermiProb_def, fermiProb_def, harg]
        exact fermiProb_sub_nonneg_ge_self hs
      have hfermi2 :
          fermiProb β (f2 (coopState N (j + 1) (by omega)) 0)
              (f2 (coopState N (j + 1) (by omega)) 1) ≤
            Real.exp s * fermiProb β (f1 (coopState N (j + 1) (by omega)) 0)
              (f1 (coopState N (j + 1) (by omega)) 1) := by
        rw [fermiProb_def, fermiProb_def, harg]
        exact fermiProb_sub_nonneg_le_exp_mul hs
      have hwt : 0 ≤ (1 - μ) * (((N - (j + 1) : ℕ) : ℝ) / (N : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hμ1) (div_nonneg (Nat.cast_nonneg _) hNpos.le)
      constructor
      · gcongr
      · rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ hcoeff_nonneg
        rw [mul_add]
        refine add_le_add ?_ ?_
        · simpa [one_mul] using le_mul_of_one_le_left (div_nonneg hμ0.le (by norm_num))
            (Real.one_le_exp hs)
        · rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left hfermi2 hwt
  have hratio (j : ℕ) (hj : j < N) :
      Real.exp (-2 * s) * twoStrategyStepRatio μ β f1 j ≤ twoStrategyStepRatio μ β f2 j ∧
        twoStrategyStepRatio μ β f2 j ≤ twoStrategyStepRatio μ β f1 j := by
    rw [twoStrategyStepRatio_of_lt _ _ _ hj, twoStrategyStepRatio_of_lt _ _ _ hj]
    have hb1 := twoStrategyBirthRate_pos hμ0 hμ1 β f1 j hj
    have hd1 := twoStrategyDeathRate_pos hμ0 hμ1 β f1 j hj
    have hd2 := twoStrategyDeathRate_pos hμ0 hμ1 β f2 j hj
    obtain ⟨hb_lo, hb_hi⟩ := hbirth j hj
    obtain ⟨hd_lo, hd_hi⟩ := hdeath j hj
    constructor
    · have hexp2 : Real.exp (-2 * s) = Real.exp (-s) * (Real.exp s)⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
      rw [← mul_div_assoc, div_le_div_iff₀ hd1 hd2]
      calc
        Real.exp (-2 * s) * twoStrategyBirthRate μ β f1 j hj *
            twoStrategyDeathRate μ β f2 j hj
          = (Real.exp (-s) * twoStrategyBirthRate μ β f1 j hj) *
              ((Real.exp s)⁻¹ * twoStrategyDeathRate μ β f2 j hj) := by
            rw [hexp2]; ring
        _ ≤ (Real.exp (-s) * twoStrategyBirthRate μ β f1 j hj) *
              ((Real.exp s)⁻¹ * (Real.exp s * twoStrategyDeathRate μ β f1 j hj)) := by
            gcongr
        _ = (Real.exp (-s) * twoStrategyBirthRate μ β f1 j hj) *
              twoStrategyDeathRate μ β f1 j hj := by
            have hne := (Real.exp_pos s).ne'
            field_simp [hne]
        _ ≤ twoStrategyBirthRate μ β f2 j hj * twoStrategyDeathRate μ β f1 j hj := by
            gcongr
    · exact div_le_div₀ hb1.le hb_hi hd1 hd_lo
  let c : ℝ := Real.exp (-2 * (N : ℝ) * β * (R₂ - R₁) / ((N : ℝ) - 1))
  have hc_pos : 0 < c := Real.exp_pos _
  have hw (k : ℕ) (hk : k ≤ N) :
      c * twoStrategyUnnormWeight μ β f1 k ≤ twoStrategyUnnormWeight μ β f2 k ∧
        twoStrategyUnnormWeight μ β f2 k ≤ twoStrategyUnnormWeight μ β f1 k := by
    have hhi : twoStrategyUnnormWeight μ β f2 k ≤ twoStrategyUnnormWeight μ β f1 k := by
      rw [twoStrategyUnnormWeight_def, twoStrategyUnnormWeight_def]
      exact prod_le_prod_nonneg' (Finset.range k) _ _
        (fun j hj ↦ (twoStrategyStepRatio_pos hμ0 hμ1 β f2 j
          (by rw [Finset.mem_range] at hj; omega)).le)
        (fun j hj ↦ (hratio j (by rw [Finset.mem_range] at hj; omega)).2)
    have hlo_k : ∏ j ∈ Finset.range k, (Real.exp (-2 * s) * twoStrategyStepRatio μ β f1 j) ≤
        twoStrategyUnnormWeight μ β f2 k := by
      rw [twoStrategyUnnormWeight_def]
      exact prod_le_prod_nonneg' (Finset.range k) _ _
        (fun j hj ↦ mul_nonneg (Real.exp_pos _).le
          (twoStrategyStepRatio_pos hμ0 hμ1 β f1 j
            (by rw [Finset.mem_range] at hj; omega)).le)
        (fun j hj ↦ (hratio j (by rw [Finset.mem_range] at hj; omega)).1)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Real.exp_nat_mul, ← twoStrategyUnnormWeight_def] at hlo_k
    have hc_le : c ≤ Real.exp ((k : ℝ) * (-2 * s)) := by
      refine Real.exp_le_exp.mpr ?_
      have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      have hmul : (k : ℝ) * s ≤ (N : ℝ) * s := mul_le_mul_of_nonneg_right hkN hs
      have hLHS : -2 * (N : ℝ) * β * (R₂ - R₁) / ((N : ℝ) - 1) = -2 * ((N : ℝ) * s) := by
        dsimp only [s]; ring
      rw [hLHS]
      linarith
    have hw1_nonneg := (twoStrategyUnnormWeight_pos hμ0 hμ1 β f1 k hk).le
    exact ⟨le_trans (mul_le_mul_of_nonneg_right hc_le hw1_nonneg) hlo_k, hhi⟩
  have hnum :
      c * ∑ k ∈ Finset.range (N + 1), (k : ℝ) * twoStrategyUnnormWeight μ β f1 k ≤
        ∑ k ∈ Finset.range (N + 1), (k : ℝ) * twoStrategyUnnormWeight μ β f2 k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hw k hkN).1 (Nat.cast_nonneg k)
  have hden_le : twoStrategyPartitionFn N μ β f2 ≤ twoStrategyPartitionFn N μ β f1 := by
    rw [twoStrategyPartitionFn_def, twoStrategyPartitionFn_def]
    exact Finset.sum_le_sum fun k hk ↦ (hw k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2
  have hZ1 := twoStrategyPartitionFn_pos N hμ0 hμ1 β f1
  have hZ2 := twoStrategyPartitionFn_pos N hμ0 hμ1 β f2
  rw [instRewardCoopFreq_def, instRewardCoopFreq_def]
  rw [strategyFreq_two_eq_sum_weights (by omega : 1 ≤ N) hμ0 hμ1 β f1,
    strategyFreq_two_eq_sum_weights (by omega : 1 ≤ N) hμ0 hμ1 β f2, mul_div_assoc']
  have hsum_nonneg :
      0 ≤ ∑ k ∈ Finset.range (N + 1), (k : ℝ) * twoStrategyUnnormWeight μ β f2 k :=
    Finset.sum_nonneg fun k hk ↦ mul_nonneg (Nat.cast_nonneg k)
      (twoStrategyUnnormWeight_pos hμ0 hμ1 β f2 k
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).le
  exact div_le_div₀ hsum_nonneg hnum (mul_pos hNpos hZ2)
    (mul_le_mul_of_nonneg_left hden_le hNpos.le)

private lemma affine_coop_lt_of_scaledPD_lt {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {β : ℝ} (hβ : 0 ≤ β) {R₁ R₂ : ℝ} (hR : R₁ < R₂) (P δ B : ℝ)
    (hX₂ : 0 ≤ R₂ - P + B)
    (hweak : 2 * (N : ℝ) * β * (R₂ - P + B) / ((N : ℝ) - 1) < 1) :
    (R₁ - P + B) *
        instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₁ (P - 1) (R₁ + 1) P δ <
      (R₂ - P + B) *
        instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₂ (P - 1) (R₂ + 1) P δ := by
  have hN1 := two_le_real_sub_one_pos hN
  let c : ℝ := 2 * (N : ℝ) * β / ((N : ℝ) - 1)
  have hc_nonneg : 0 ≤ c :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) hβ) hN1.le
  let f1 := instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₁ (P - 1) (R₁ + 1) P δ
  let f2 := instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R₂ (P - 1) (R₂ + 1) P δ
  have hf1_pos : 0 < f1 := instRewardCoopFreq_pos (by omega : 1 ≤ N) hμ0 hμ1 β R₁ (P - 1)
    (R₁ + 1) P δ
  have hexp := instRewardCoopFreq_scaledPD_exp_lower_bound hN hμ0 hμ1 hβ hR.le P δ
  have hlin_exp : 1 - c * (R₂ - R₁) ≤
      Real.exp (-2 * (N : ℝ) * β * (R₂ - R₁) / ((N : ℝ) - 1)) := by
    have h1 := Real.add_one_le_exp (-2 * (N : ℝ) * β * (R₂ - R₁) / ((N : ℝ) - 1))
    have h2 : -2 * (N : ℝ) * β * (R₂ - R₁) / ((N : ℝ) - 1) + 1 = 1 - c * (R₂ - R₁) := by
      dsimp only [c]; ring
    linarith
  have hf2_ge : (1 - c * (R₂ - R₁)) * f1 ≤ f2 :=
    le_trans (mul_le_mul_of_nonneg_right hlin_exp hf1_pos.le) hexp
  have hmul : (R₂ - P + B) * ((1 - c * (R₂ - R₁)) * f1) ≤ (R₂ - P + B) * f2 :=
    mul_le_mul_of_nonneg_left hf2_ge hX₂
  have hid : (R₂ - P + B) * ((1 - c * (R₂ - R₁)) * f1) - (R₁ - P + B) * f1 =
      (R₂ - R₁) * (1 - c * (R₂ - P + B)) * f1 := by ring
  have hgap : 0 < 1 - c * (R₂ - P + B) := by
    have : c * (R₂ - P + B) = 2 * (N : ℝ) * β * (R₂ - P + B) / ((N : ℝ) - 1) := by
      dsimp only [c]; ring
    linarith
  have hpos : 0 < (R₂ - R₁) * (1 - c * (R₂ - P + B)) * f1 :=
    mul_pos (mul_pos (sub_pos.mpr hR) hgap) hf1_pos
  linarith

/-- **Weaker-dilemma monotonicity for institutional reward** (Section 3.2, line 364 & Fig. S5):
under efficiency `0 < a` and weak selection `0 ≤ β` satisfying
`2 * N * β * (R₂ - P + δ * (1 - 1 / a)) / (N - 1) < 1` (with `0 ≤ R₂ - P + δ * (1 - 1 / a)`),
increasing `R` at fixed `P` (weakening dilemma strength `R - P`) strictly increases
`instRewardNetWelfare`. -/
theorem instRewardNetWelfare_lt_of_scaledPD_lt {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {β : ℝ} (hβ : 0 ≤ β) {R₁ R₂ : ℝ} (hR : R₁ < R₂) (P δ : ℝ)
    {a : ℝ} (_ha : 0 < a) (hX₂ : 0 ≤ R₂ - P + δ * (1 - 1 / a))
    (hweak : 2 * (N : ℝ) * β * (R₂ - P + δ * (1 - 1 / a)) / ((N : ℝ) - 1) < 1) :
    instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R₁ (P - 1) (R₁ + 1) P δ a <
      instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R₂ (P - 1) (R₂ + 1) P δ a := by
  rw [instRewardNetWelfare_scaledPD_eq hN hμ0 hμ1 β R₁ P δ a,
    instRewardNetWelfare_scaledPD_eq hN hμ0 hμ1 β R₂ P δ a]
  linarith [affine_coop_lt_of_scaledPD_lt hN hμ0 hμ1 hβ hR P δ (δ * (1 - 1 / a)) hX₂ hweak]

/-- **Weaker-dilemma monotonicity for institutional punishment** (Section 3.2, line 364 & Fig. S5):
under efficiency `0 < b` and weak selection `0 ≤ β` satisfying
`2 * N * β * (R₂ - P + δ * (1 + 1 / b)) / (N - 1) < 1` (with `0 ≤ R₂ - P + δ * (1 + 1 / b)`),
increasing `R` at fixed `P` (weakening dilemma strength `R - P`) strictly increases
`instPunishNetWelfare`. -/
theorem instPunishNetWelfare_lt_of_scaledPD_lt {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {β : ℝ} (hβ : 0 ≤ β) {R₁ R₂ : ℝ} (hR : R₁ < R₂) (P δ : ℝ)
    {b : ℝ} (_hb : 0 < b) (hX₂ : 0 ≤ R₂ - P + δ * (1 + 1 / b))
    (hweak : 2 * (N : ℝ) * β * (R₂ - P + δ * (1 + 1 / b)) / ((N : ℝ) - 1) < 1) :
    instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R₁ (P - 1) (R₁ + 1) P δ b <
      instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R₂ (P - 1) (R₂ + 1) P δ b := by
  rw [instPunishNetWelfare_scaledPD_eq hN hμ0 hμ1 β R₁ P δ b,
    instPunishNetWelfare_scaledPD_eq hN hμ0 hμ1 β R₂ P δ b]
  linarith [affine_coop_lt_of_scaledPD_lt hN hμ0 hμ1 hβ hR P δ (δ * (1 + 1 / b)) hX₂ hweak]

/-- **Neutral-drift weaker-dilemma monotonicity for institutional reward** (`β = 0`):
for all `2 ≤ N`, `0 < μ ≤ 1`, `R₁ < R₂`, `P`, `δ`, `0 < a`, net welfare strictly increases by
`(R₂ - R₁) / 2`. -/
theorem instRewardNetWelfare_lt_of_scaledPD_zero_beta {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {R₁ R₂ : ℝ} (hR : R₁ < R₂) (P δ : ℝ) {a : ℝ} (_ha : 0 < a) :
    instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 0 R₁ (P - 1) (R₁ + 1) P δ a <
      instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 0 R₂ (P - 1) (R₂ + 1) P δ a := by
  rw [instRewardNetWelfare_scaledPD_eq hN hμ0 hμ1 0 R₁ P δ a,
    instRewardNetWelfare_scaledPD_eq hN hμ0 hμ1 0 R₂ P δ a]
  have hf1 : instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 0 R₁ (P - 1) (R₁ + 1) P δ = 1 / 2 := by
    rw [instRewardCoopFreq_def]
    simpa using
      strategyFreq_stationaryDist_zero_beta (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1
        (instRewardFitness R₁ (P - 1) (R₁ + 1) P δ) 0
  have hf2 : instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 0 R₂ (P - 1) (R₂ + 1) P δ = 1 / 2 := by
    rw [instRewardCoopFreq_def]
    simpa using
      strategyFreq_stationaryDist_zero_beta (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1
        (instRewardFitness R₂ (P - 1) (R₂ + 1) P δ) 0
  rw [hf1, hf2]
  linarith

/-- **Neutral-drift weaker-dilemma monotonicity for institutional punishment** (`β = 0`):
for all `2 ≤ N`, `0 < μ ≤ 1`, `R₁ < R₂`, `P`, `δ`, `0 < b`, net welfare strictly increases by
`(R₂ - R₁) / 2`. -/
theorem instPunishNetWelfare_lt_of_scaledPD_zero_beta {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) {R₁ R₂ : ℝ} (hR : R₁ < R₂) (P δ : ℝ) {b : ℝ} (_hb : 0 < b) :
    instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 0 R₁ (P - 1) (R₁ + 1) P δ b <
      instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 0 R₂ (P - 1) (R₂ + 1) P δ b := by
  rw [instPunishNetWelfare_scaledPD_eq hN hμ0 hμ1 0 R₁ P δ b,
    instPunishNetWelfare_scaledPD_eq hN hμ0 hμ1 0 R₂ P δ b]
  have hf1 : instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 0 R₁ (P - 1) (R₁ + 1) P δ = 1 / 2 := by
    rw [instRewardCoopFreq_def]
    simpa using
      strategyFreq_stationaryDist_zero_beta (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1
        (instRewardFitness R₁ (P - 1) (R₁ + 1) P δ) 0
  have hf2 : instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 0 R₂ (P - 1) (R₂ + 1) P δ = 1 / 2 := by
    rw [instRewardCoopFreq_def]
    simpa using
      strategyFreq_stationaryDist_zero_beta (by omega : 2 ≤ 2) (by omega : 1 ≤ N) hμ0 hμ1
        (instRewardFitness R₂ (P - 1) (R₂ + 1) P δ) 0
  rw [hf1, hf2]
  linarith

/-- **Figure S5 concrete benchmark monotonicity (institutional reward)**: at the exact Figure 2 /
Figure S5 baseline parameters (`N = 50, μ = 1/1000, β = 1/10, P = 0, δ = 6/5, a = 7/10`),
`instRewardNetWelfare` is strictly increasing for all `1 ≤ R₁ < R₂ ≤ 3`. -/
theorem instRewardNetWelfare_lt_of_scaledPD_figS5 {R₁ R₂ : ℝ} (_hR1 : 1 ≤ R₁) (hR : R₁ < R₂)
    (_hR2 : R₂ ≤ 3) :
    let hN : 1 ≤ 50 := by omega
    let hμ0 : (0 : ℝ) < 1 / 1000 := by norm_num
    let hμ1 : (1 / 1000 : ℝ) ≤ 1 := by norm_num
    instRewardNetWelfare hN hμ0 hμ1 (1 / 10) R₁ (-1) (R₁ + 1) 0 (6 / 5) (7 / 10) <
      instRewardNetWelfare hN hμ0 hμ1 (1 / 10) R₂ (-1) (R₂ + 1) 0 (6 / 5) (7 / 10) := by
  intro hN hμ0 hμ1
  simpa using instRewardNetWelfare_lt_of_scaledPD_lt (by omega : 2 ≤ 50) hμ0 hμ1
    (by norm_num : (0 : ℝ) ≤ 1 / 10) hR 0 (6 / 5) (by norm_num : (0 : ℝ) < 7 / 10)
    (by norm_num at *; linarith) (by norm_num at *; linarith)

/-- **Figure S5 concrete benchmark monotonicity (institutional punishment)**: at the exact
Figure 2 / Figure S5 baseline parameters (`N = 50, μ = 1/1000, β = 1/10, P = 0, δ = 6/5, b = 3`),
`instPunishNetWelfare` is strictly increasing for all `0 < R₁ < R₂ ≤ 3`. -/
theorem instPunishNetWelfare_lt_of_scaledPD_figS5 {R₁ R₂ : ℝ} (_hR1 : 0 < R₁) (hR : R₁ < R₂)
    (_hR2 : R₂ ≤ 3) :
    let hN : 1 ≤ 50 := by omega
    let hμ0 : (0 : ℝ) < 1 / 1000 := by norm_num
    let hμ1 : (1 / 1000 : ℝ) ≤ 1 := by norm_num
    instPunishNetWelfare hN hμ0 hμ1 (1 / 10) R₁ (-1) (R₁ + 1) 0 (6 / 5) 3 <
      instPunishNetWelfare hN hμ0 hμ1 (1 / 10) R₂ (-1) (R₂ + 1) 0 (6 / 5) 3 := by
  intro hN hμ0 hμ1
  simpa using instPunishNetWelfare_lt_of_scaledPD_lt (by omega : 2 ≤ 50) hμ0 hμ1
    (by norm_num : (0 : ℝ) ≤ 1 / 10) hR 0 (6 / 5) (by norm_num : (0 : ℝ) < 3)
    (by norm_num at *; linarith) (by norm_num at *; linarith)

end WeakerDilemmaMonotonicity

section AsymptoticsAndStrongSelectionBoundary

/-- **Asymptotic weaker-dilemma divergence (institutional reward)**: for all `2 ≤ N`, `0 < μ ≤ 1`,
`β, P, δ : ℝ`, `0 < a`, `instRewardNetWelfare` diverges to `+∞` as `R → +∞` in
`scaledPDPayoffMatrix R P`. -/
theorem tendsto_instRewardNetWelfare_scaledPD_atTop {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β P δ : ℝ) {a : ℝ} (_ha : 0 < a) :
    Tendsto (fun R ↦ instRewardNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ a)
      atTop atTop := by
  have hNpos := one_le_real_of_nat' (by omega : 1 ≤ N)
  let c₀ : ℝ := μ / ((N : ℝ) * (μ + 1))
  have hc₀ : 0 < c₀ := div_pos hμ0 (mul_pos hNpos (by linarith))
  let B : ℝ := P - δ * (1 - 1 / a)
  have hlim : Tendsto (fun R : ℝ ↦ P + (R - B) * c₀) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop P
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -B))).atTop_mul_const hc₀)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop B] with R hR
  rw [instRewardNetWelfare_scaledPD_eq hN hμ0 hμ1 β R P δ a]
  have hf := instRewardCoopFreq_ge_floor (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ
  have hcoeff : 0 ≤ R - P + δ * (1 - 1 / a) := by dsimp only [B] at hR; linarith
  have hmul : (R - P + δ * (1 - 1 / a)) * c₀ ≤
      (R - P + δ * (1 - 1 / a)) *
        instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ :=
    mul_le_mul_of_nonneg_left hf hcoeff
  have heq : (R - B) * c₀ = (R - P + δ * (1 - 1 / a)) * c₀ := by dsimp only [B]; ring
  linarith

/-- **Asymptotic weaker-dilemma divergence (institutional punishment)**: for all `2 ≤ N`,
`0 < μ ≤ 1`, `β, P, δ : ℝ`, `0 < b`, `instPunishNetWelfare` diverges to `+∞` as `R → +∞` in
`scaledPDPayoffMatrix R P`. -/
theorem tendsto_instPunishNetWelfare_scaledPD_atTop {N : ℕ} (hN : 2 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β P δ : ℝ) {b : ℝ} (_hb : 0 < b) :
    Tendsto (fun R ↦ instPunishNetWelfare (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ b)
      atTop atTop := by
  have hNpos := one_le_real_of_nat' (by omega : 1 ≤ N)
  let c₀ : ℝ := μ / ((N : ℝ) * (μ + 1))
  have hc₀ : 0 < c₀ := div_pos hμ0 (mul_pos hNpos (by linarith))
  let B : ℝ := P - δ * (1 + 1 / b)
  have hlim : Tendsto (fun R : ℝ ↦ B + (R - B) * c₀) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop B
      ((tendsto_id.atTop_add (tendsto_const_nhds (x := -B))).atTop_mul_const hc₀)
  refine tendsto_atTop_mono' atTop ?_ hlim
  filter_upwards [eventually_ge_atTop B] with R hR
  rw [instPunishNetWelfare_scaledPD_eq hN hμ0 hμ1 β R P δ b]
  have hf := instRewardCoopFreq_ge_floor (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ
  have hcoeff : 0 ≤ R - P + δ * (1 + 1 / b) := by dsimp only [B] at hR; linarith
  have hmul : (R - P + δ * (1 + 1 / b)) * c₀ ≤
      (R - P + δ * (1 + 1 / b)) *
        instRewardCoopFreq (by omega : 1 ≤ N) hμ0 hμ1 β R (P - 1) (R + 1) P δ :=
    mul_le_mul_of_nonneg_left hf hcoeff
  have heq : (R - B) * c₀ = (R - P + δ * (1 + 1 / b)) * c₀ := by dsimp only [B]; ring
  dsimp only [B] at hmul ⊢
  linarith

private lemma instRewardCoopFreq_N2_formula {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (β R P δ : ℝ) :
    let e := Real.exp (β * ((R - P + 2) - δ))
    let w1 := μ / ((1 / 2) * (μ + ((1 - μ) / 2) * (1 + e⁻¹)⁻¹))
    let w2 := w1 * (((1 / 2) * (μ + ((1 - μ) / 2) * (1 + e)⁻¹)) / μ)
    instRewardCoopFreq (by omega : 1 ≤ 2) hμ0 hμ1 β R (P - 1) (R + 1) P δ =
      (w1 + 2 * w2) / (2 * (1 + w1 + w2)) := by
  intro e w1 w2
  have h1 := instRewardFitness_scaledPD_one_sub_zero (by omega : 2 ≤ 2) R P δ
    (coopState 2 1 (by omega)) (by simp) (by simp)
  have hfdiff' : instRewardFitness (N := 2) R (P - 1) (R + 1) P δ (coopState 2 1 (by omega)) 1 -
      instRewardFitness (N := 2) R (P - 1) (R + 1) P δ (coopState 2 1 (by omega)) 0 =
      R - P + 2 - δ := by
    have h10 : ((R - P) + ((2 : ℕ) : ℝ)) / (((2 : ℕ) : ℝ) - 1) - δ = R - P + 2 - δ := by
      norm_num
    linarith
  have hfdiff : instRewardFitness (N := 2) R (P - 1) (R + 1) P δ (coopState 2 1 (by omega)) 0 -
      instRewardFitness (N := 2) R (P - 1) (R + 1) P δ (coopState 2 1 (by omega)) 1 =
      -(R - P + 2 - δ) := by
    linarith
  have hd0 :
      twoStrategyDeathRate μ β (instRewardFitness (N := 2) R (P - 1) (R + 1) P δ) 0 (by omega) =
        (1 / 2) * (μ + ((1 - μ) / 2) * (1 + e⁻¹)⁻¹) := by
    rw [twoStrategyDeathRate_def, stepTransitionProb_def, coopState_zero, coopState_one,
      fermiProb_def, hfdiff]
    have hexp : Real.exp (β * -(R - P + 2 - δ)) = e⁻¹ := by
      dsimp only [e]; rw [mul_neg, Real.exp_neg]
    rw [hexp]
    push_cast
    ring
  have hb0 :
      twoStrategyBirthRate μ β (instRewardFitness (N := 2) R (P - 1) (R + 1) P δ) 0 (by omega) =
        μ := by
    rw [twoStrategyBirthRate_def, stepTransitionProb_def, coopState_zero, coopState_one]
    norm_num
  have hb1 :
      twoStrategyBirthRate μ β (instRewardFitness (N := 2) R (P - 1) (R + 1) P δ) 1 (by omega) =
        (1 / 2) * (μ + ((1 - μ) / 2) * (1 + e)⁻¹) := by
    rw [twoStrategyBirthRate_def, stepTransitionProb_def, coopState_zero, coopState_one,
      fermiProb_def, hfdiff']
    change (((2 - 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) *
        (μ / ((2 : ℝ) - 1) + (1 - μ) * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (1 + e)⁻¹) = _
    push_cast
    ring
  have hd1 :
      twoStrategyDeathRate μ β (instRewardFitness (N := 2) R (P - 1) (R + 1) P δ) 1 (by omega) =
        μ := by
    rw [twoStrategyDeathRate_def, stepTransitionProb_def, coopState_zero, coopState_one]
    norm_num
  have hr0 :
      twoStrategyStepRatio μ β (instRewardFitness (N := 2) R (P - 1) (R + 1) P δ) 0 = w1 := by
    rw [twoStrategyStepRatio_of_lt _ _ _ (by omega), hb0, hd0]
  have hr1 :
      twoStrategyStepRatio μ β (instRewardFitness (N := 2) R (P - 1) (R + 1) P δ) 1 =
        ((1 / 2) * (μ + ((1 - μ) / 2) * (1 + e)⁻¹)) / μ := by
    rw [twoStrategyStepRatio_of_lt _ _ _ (by omega), hb1, hd1]
  rw [instRewardCoopFreq_def]
  rw [strategyFreq_two_eq_sum_weights (by omega : 1 ≤ 2) hμ0 hμ1 β
    (instRewardFitness R (P - 1) (R + 1) P δ)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    twoStrategyUnnormWeight_def, twoStrategyPartitionFn_def, Finset.prod_empty,
    Finset.prod_range_succ, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, Nat.cast_ofNat,
    hr0, hr1]
  rfl

/-- **Strong-selection non-monotonicity witness**: weaker-dilemma monotonicity is genuinely a
weak-selection / asymptotic phenomenon. At `N = 2`, `μ = 1/1000`, `β = 8 * Real.log 2`, `P = 0`,
`δ = 3/2`, `a = b = 2`, increasing `R` from `1/2` to `1` (larger `R - P`) strictly *decreases*
both `instRewardNetWelfare` and `instPunishNetWelfare`. -/
theorem not_global_mono_scaledPD_strong_selection_witness :
    let hN : 1 ≤ 2 := by omega
    let hμ0 : (0 : ℝ) < 1 / 1000 := by norm_num
    let hμ1 : (1 / 1000 : ℝ) ≤ 1 := by norm_num
    let β : ℝ := 8 * Real.log 2
    instRewardNetWelfare hN hμ0 hμ1 β 1 (-1) 2 0 (3 / 2) 2 <
      instRewardNetWelfare hN hμ0 hμ1 β (1 / 2) (-1) (3 / 2) 0 (3 / 2) 2 ∧
    instPunishNetWelfare hN hμ0 hμ1 β 1 (-1) 2 0 (3 / 2) 2 <
      instPunishNetWelfare hN hμ0 hμ1 β (1 / 2) (-1) (3 / 2) 0 (3 / 2) 2 := by
  intro hN hμ0 hμ1 β
  have hexp2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hexp8 : Real.exp (8 * Real.log 2) = 256 := by
    rw [show (8 : ℝ) * Real.log 2 = (8 : ℕ) * Real.log 2 by norm_num, Real.exp_nat_mul, hexp2]
    norm_num
  have hexp12 : Real.exp (12 * Real.log 2) = 4096 := by
    rw [show (12 : ℝ) * Real.log 2 = (12 : ℕ) * Real.log 2 by norm_num, Real.exp_nat_mul, hexp2]
    norm_num
  have hf_half :
      instRewardCoopFreq hN hμ0 hμ1 β (1 / 2) (-1) (3 / 2) 0 (3 / 2) =
        let e : ℝ := 256
        let w1 := (1 / 1000) / ((1 / 2) * (1 / 1000 + ((1 - 1 / 1000) / 2) * (1 + e⁻¹)⁻¹))
        let w2 := w1 * (((1 / 2) * (1 / 1000 + ((1 - 1 / 1000) / 2) * (1 + e)⁻¹)) / (1 / 1000))
        (w1 + 2 * w2) / (2 * (1 + w1 + w2)) := by
    have hf := instRewardCoopFreq_N2_formula hμ0 hμ1 β (1 / 2) 0 (3 / 2)
    have harg : β * (((1 / 2 : ℝ) - 0 + 2) - 3 / 2) = 8 * Real.log 2 := by
      dsimp only [β]; ring
    simp only [show (0 : ℝ) - 1 = -1 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring,
      harg, hexp8] at hf
    exact hf
  have hf_one :
      instRewardCoopFreq hN hμ0 hμ1 β 1 (-1) 2 0 (3 / 2) =
        let e : ℝ := 4096
        let w1 := (1 / 1000) / ((1 / 2) * (1 / 1000 + ((1 - 1 / 1000) / 2) * (1 + e⁻¹)⁻¹))
        let w2 := w1 * (((1 / 2) * (1 / 1000 + ((1 - 1 / 1000) / 2) * (1 + e)⁻¹)) / (1 / 1000))
        (w1 + 2 * w2) / (2 * (1 + w1 + w2)) := by
    have hf := instRewardCoopFreq_N2_formula hμ0 hμ1 β 1 0 (3 / 2)
    have harg : β * (((1 : ℝ) - 0 + 2) - 3 / 2) = 12 * Real.log 2 := by
      dsimp only [β]; ring
    simp only [show (0 : ℝ) - 1 = -1 by ring, show (1 : ℝ) + 1 = 2 by ring, harg, hexp12] at hf
    exact hf
  have hrew_half :
      instRewardNetWelfare hN hμ0 hμ1 β (1 / 2) (-1) (3 / 2) 0 (3 / 2) 2 =
        (5 / 4) * instRewardCoopFreq hN hμ0 hμ1 β (1 / 2) (-1) (3 / 2) 0 (3 / 2) := by
    have h := instRewardNetWelfare_scaledPD_eq (by omega : 2 ≤ 2) hμ0 hμ1 β (1 / 2) 0 (3 / 2) 2
    simp only [show (0 : ℝ) - 1 = -1 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring] at h
    rw [h]; ring
  have hrew_one :
      instRewardNetWelfare hN hμ0 hμ1 β 1 (-1) 2 0 (3 / 2) 2 =
        (7 / 4) * instRewardCoopFreq hN hμ0 hμ1 β 1 (-1) 2 0 (3 / 2) := by
    have h := instRewardNetWelfare_scaledPD_eq (by omega : 2 ≤ 2) hμ0 hμ1 β 1 0 (3 / 2) 2
    simp only [show (0 : ℝ) - 1 = -1 by ring, show (1 : ℝ) + 1 = 2 by ring] at h
    rw [h]; ring
  have hpun_half :
      instPunishNetWelfare hN hμ0 hμ1 β (1 / 2) (-1) (3 / 2) 0 (3 / 2) 2 =
        -9 / 4 + (11 / 4) * instRewardCoopFreq hN hμ0 hμ1 β (1 / 2) (-1) (3 / 2) 0 (3 / 2) := by
    have h := instPunishNetWelfare_scaledPD_eq (by omega : 2 ≤ 2) hμ0 hμ1 β (1 / 2) 0 (3 / 2) 2
    simp only [show (0 : ℝ) - 1 = -1 by ring, show (1 / 2 : ℝ) + 1 = 3 / 2 by ring] at h
    rw [h]; ring
  have hpun_one :
      instPunishNetWelfare hN hμ0 hμ1 β 1 (-1) 2 0 (3 / 2) 2 =
        -9 / 4 + (13 / 4) * instRewardCoopFreq hN hμ0 hμ1 β 1 (-1) 2 0 (3 / 2) := by
    have h := instPunishNetWelfare_scaledPD_eq (by omega : 2 ≤ 2) hμ0 hμ1 β 1 0 (3 / 2) 2
    simp only [show (0 : ℝ) - 1 = -1 by ring, show (1 : ℝ) + 1 = 2 by ring] at h
    rw [h]; ring
  rw [hrew_half, hrew_one, hpun_half, hpun_one, hf_half, hf_one]
  dsimp only
  constructor <;> norm_num

end AsymptoticsAndStrongSelectionBoundary

end Papers.arxiv_2408_05373

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghua Chen, Bowen Yan, Shawn X. Cui,
   "Representing arbitrary ground states of the toric code by a restricted Boltzmann machine",
   arXiv:2407.01451 (v3), https://arxiv.org/abs/2407.01451v3, DOI:
   https://doi.org/10.1103/PhysRevB.111.045101. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01451.VertexScenarioA
public import Papers.arxiv_2407_01451.FaceSolutions

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scenario B Classification and Torus Ground-State Sufficiency

This module completes the analytical classification of `VertexCriteriaSystem` in Section 5 and
Appendix B (Equation (46)) and proves full torus toric code ground-state sufficiency
(`IsToricGroundState`) for all Scenario A, Scenario B, and $b_v$-shifted
$\frac{\pi}{2}\mathbb{Z}$ FRRBM parameter sets in Penghua Chen, Bowen Yan, and Shawn X. Cui,
*Representing arbitrary ground states of the toric code by a restricted Boltzmann machine*
(`arXiv:2407.01451v3`), under standard Lean axioms.

## Main declarations

- `vertexScenarioB_classification`, `vertexCriteriaSystem_of_three_halfPi_perm`,
  `vertexCriteriaSystem_of_three_halfPi`: complete solution of Scenario B (Equation (46)), ruling
  out the $\frac{\pi}{4} \pmod{\frac{\pi}{2}}$ branch for all permutations and proving sufficiency
  when three weights lie in $\frac{\pi}{2}\mathbb{Z}$ with $A \neq 0$.
- `vertexCriteriaSystem_iff`: complete if-and-only-if classification of all solutions to
  `VertexCriteriaSystem w` (Equations (38)–(48)).
- `rescaledVertexParams_isToricGroundState_of_all_halfPi`,
  `rescaledVertexParams_isToricGroundState_of_three_halfPi_bias`,
  `rescaledVertexParams_isToricGroundState_of_vertexCriteriaSystem`: torus ground-state
  sufficiency theorems (`IsToricGroundState Lx Ly (frrbmState ...)`) for arbitrary $L_x, L_y \ge 2$,
  covering Scenario A, Scenario B, and $b = k_b \frac{\pi}{2}$ (including $b = \frac{\pi}{2}$).
-/

namespace Papers.arxiv_2407_01451

open QuantumInformation
open scoped BigOperators

public section

/-! ### Scenario B Complete Classification (Equation (46)) -/

/-- **Complete Classification of Scenario B (Equation (46))**:
Under `VertexCriteriaSystem w` and `IsVertexScenarioB w`, the $\frac{\pi}{4} \pmod{\frac{\pi}{2}}$
branch is ruled out for **every** permutation $\sigma \in S_4$ by Equations (39) and (43) together
with $A \neq 0$, leaving three weights $w_{\sigma(0)}, w_{\sigma(1)}, w_{\sigma(2)} \in
\frac{\pi}{2}\mathbb{Z}$ and the fourth weight $w_{\sigma(3)}$ free subject to $A \neq 0$. -/
theorem vertexScenarioB_classification {w : Fin 4 → ℂ}
    (hCrit : VertexCriteriaSystem w) (hScen : IsVertexScenarioB w) :
    ∃ (σ : Equiv.Perm (Fin 4)) (m0 m1 m2 : ℤ),
      w (σ 0) = (m0 : ℂ) * (Real.pi / 2) ∧
      w (σ 1) = (m1 : ℂ) * (Real.pi / 2) ∧
      w (σ 2) = (m2 : ℂ) * (Real.pi / 2) ∧
      Complex.cos (((m0 + m1 + m2 : ℤ) : ℂ) * (Real.pi / 2) + w (σ 3)) = vertexPhaseA w ∧
      vertexPhaseA w ≠ 0 := by
  rw [vertexCriteriaSystem_def] at hCrit
  rw [isVertexScenarioB_def] at hScen
  obtain ⟨hA, h20, _, _, _, h24, _⟩ := hCrit
  obtain ⟨σ, w_base, m0, m1, m2, hw0, hw1, hw2, hbranch⟩ := hScen
  have hS_perm : w 0 + w 1 + w 2 + w 3 = w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) := by
    rw [← Fin.sum_univ_four w, ← Equiv.sum_comp σ w, Fin.sum_univ_four]
  rcases hbranch with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨σ, k + m0, k + m1, k + m2, ?_, ?_, ?_, ?_, hA⟩
    · rw [hw0]; push_cast; ring
    · rw [hw1]; push_cast; ring
    · rw [hw2]; push_cast; ring
    · rw [vertexPhaseA_def, hS_perm, hw0, hw1, hw2]; push_cast; congr 1; ring
  · exfalso
    set r0 : ℤ := k + m0; set r1 : ℤ := k + m1; set r2 : ℤ := k + m2
    set M : ℤ := r0 + r1 + r2
    have h0' : w (σ 0) = Real.pi / 4 + (r0 : ℂ) * (Real.pi / 2) := by
      rw [hw0]; simp only [r0, Int.cast_add]; ring
    have h1' : w (σ 1) = Real.pi / 4 + (r1 : ℂ) * (Real.pi / 2) := by
      rw [hw1]; simp only [r1, Int.cast_add]; ring
    have h2' : w (σ 2) = Real.pi / 4 + (r2 : ℂ) * (Real.pi / 2) := by
      rw [hw2]; simp only [r2, Int.cast_add]; ring
    set φ : ℂ := Real.pi / 4 + (M : ℂ) * (Real.pi / 2) + w (σ 3)
    let S : ℂ := w 0 + w 1 + w 2 + w 3
    have hS : S = 3 * (Real.pi / 4 : ℂ) + (M : ℂ) * (Real.pi / 2) + w (σ 3) := by
      change w 0 + w 1 + w 2 + w 3 = _
      rw [hS_perm, h0', h1', h2']; simp only [M, Int.cast_add]; ring
    have hc_perm0 : Complex.cos (S - 2 * w (σ 0)) = (-1 : ℂ) ^ r0 * Complex.cos φ := by
      have harg : S - 2 * w (σ 0) = φ + ((-r0 : ℤ) : ℂ) * Real.pi := by
        rw [hS, h0']; simp only [φ]; push_cast; ring
      rw [harg, cos_add_int_mul_pi, neg_one_zpow_neg]
    have hc_perm1 : Complex.cos (S - 2 * w (σ 1)) = (-1 : ℂ) ^ r1 * Complex.cos φ := by
      have harg : S - 2 * w (σ 1) = φ + ((-r1 : ℤ) : ℂ) * Real.pi := by
        rw [hS, h1']; simp only [φ]; push_cast; ring
      rw [harg, cos_add_int_mul_pi, neg_one_zpow_neg]
    have hc_perm2 : Complex.cos (S - 2 * w (σ 2)) = (-1 : ℂ) ^ r2 * Complex.cos φ := by
      have harg : S - 2 * w (σ 2) = φ + ((-r2 : ℤ) : ℂ) * Real.pi := by
        rw [hS, h2']; simp only [φ]; push_cast; ring
      rw [harg, cos_add_int_mul_pi, neg_one_zpow_neg]
    have hc_perm3 : Complex.cos (S - 2 * w (σ 3)) = -((-1 : ℂ) ^ M * Complex.cos φ) := by
      have harg : S - 2 * w (σ 3) = (Real.pi - φ) + (M : ℂ) * Real.pi := by
        rw [hS]; simp only [φ]; ring
      rw [harg, cos_add_int_mul_pi, Complex.cos_pi_sub]; ring
    have hneg_pow : -(Complex.cos φ ^ 4) = (vertexPhaseA w) ^ 4 := by
      have h20' := (vertexFourCosProd_comp_perm w σ).trans h20
      have e0 : -w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) = S - 2 * w (σ 0) := by
        rw [show S = w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) from hS_perm]; ring
      have e1 : w (σ 0) - w (σ 1) + w (σ 2) + w (σ 3) = S - 2 * w (σ 1) := by
        rw [show S = w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) from hS_perm]; ring
      have e2 : w (σ 0) + w (σ 1) - w (σ 2) + w (σ 3) = S - 2 * w (σ 2) := by
        rw [show S = w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) from hS_perm]; ring
      have e3 : w (σ 0) + w (σ 1) + w (σ 2) - w (σ 3) = S - 2 * w (σ 3) := by
        rw [show S = w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) from hS_perm]; ring
      rw [e0, e1, e2, e3, hc_perm0, hc_perm1, hc_perm2, hc_perm3] at h20'
      have hne : (-1 : ℂ) ≠ 0 := by norm_num
      have hsign : (-1 : ℂ) ^ r0 * (-1 : ℂ) ^ r1 * (-1 : ℂ) ^ r2 * (-1 : ℂ) ^ M = 1 := by
        rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
        exact neg_one_zpow_even ⟨M, by simp only [M]⟩
      calc
        -(Complex.cos φ ^ 4)
          = -(Complex.cos φ ^ 4 * 1) := by ring
        _ = -(Complex.cos φ ^ 4 *
              ((-1 : ℂ) ^ r0 * (-1 : ℂ) ^ r1 * (-1 : ℂ) ^ r2 * (-1 : ℂ) ^ M)) := by rw [hsign]
        _ = (-1 : ℂ) ^ r0 * Complex.cos φ * ((-1 : ℂ) ^ r1 * Complex.cos φ) *
              ((-1 : ℂ) ^ r2 * Complex.cos φ) * -((-1 : ℂ) ^ M * Complex.cos φ) := by ring
        _ = (vertexPhaseA w) ^ 4 := h20'
    have hsq_all : ∀ j : Fin 4, Complex.cos (S - 2 * w j) ^ 2 = Complex.cos φ ^ 2 := by
      intro j
      obtain ⟨i, rfl⟩ := σ.surjective j
      have hc_sq (s : ℂ) (hs : Complex.cos (S - 2 * w (σ i)) = s * Complex.cos φ)
          (hs2 : s ^ 2 = 1) : Complex.cos (S - 2 * w (σ i)) ^ 2 = Complex.cos φ ^ 2 := by
        rw [hs, mul_pow, hs2, one_mul]
      have hz2 (r : ℤ) : ((-1 : ℂ) ^ r) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul]; exact neg_one_zpow_even ⟨r, by omega⟩
      have hc_perm3' : Complex.cos (S - 2 * w (σ 3)) = -((-1 : ℂ) ^ M) * Complex.cos φ := by
        rw [hc_perm3]; ring
      fin_cases i
      · exact hc_sq _ hc_perm0 (hz2 r0)
      · exact hc_sq _ hc_perm1 (hz2 r1)
      · exact hc_sq _ hc_perm2 (hz2 r2)
      · exact hc_sq (-((-1 : ℂ) ^ M)) hc_perm3' (by rw [neg_sq]; exact hz2 M)
    have hpos_pow : Complex.cos φ ^ 4 = (vertexPhaseA w) ^ 4 := by
      have e1 : w 0 - w 1 + w 2 + w 3 = S - 2 * w 1 := by simp only [S]; ring
      have e3 : w 0 + w 1 + w 2 - w 3 = S - 2 * w 3 := by simp only [S]; ring
      rw [e1, e3, hsq_all 1, hsq_all 3] at h24
      linear_combination h24
    have hA4_zero : (vertexPhaseA w) ^ 4 = 0 := by
      have h2A4 : 2 * (vertexPhaseA w) ^ 4 = 0 := by linear_combination -hneg_pow - hpos_pow
      exact (mul_eq_zero.mp h2A4).resolve_left (by norm_num)
    exact pow_ne_zero 4 hA hA4_zero

private lemma pair_halfPi_of_three_perm {w : Fin 4 → ℂ} (σ : Equiv.Perm (Fin 4))
    (m0 m1 m2 : ℤ)
    (hw0 : w (σ 0) = (m0 : ℂ) * (Real.pi / 2))
    (hw1 : w (σ 1) = (m1 : ℂ) * (Real.pi / 2))
    (hw2 : w (σ 2) = (m2 : ℂ) * (Real.pi / 2))
    {a b c d : Fin 4} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (∃ k : ℤ, w a + w b = (k : ℂ) * (Real.pi / 2)) ∨
      (∃ k : ℤ, w c + w d = (k : ℂ) * (Real.pi / 2)) := by
  have hval : ∀ j : Fin 4, j ≠ σ 3 → ∃ m : ℤ, w j = (m : ℂ) * (Real.pi / 2) := by
    intro j hj
    have hsymm : σ.symm j ≠ 3 := fun h ↦ hj (σ.symm_apply_eq.mp h)
    rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (σ.symm j) with
      hidx | hidx | hidx | hidx
    · exact ⟨m0, by rw [σ.symm_apply_eq.mp hidx, hw0]⟩
    · exact ⟨m1, by rw [σ.symm_apply_eq.mp hidx, hw1]⟩
    · exact ⟨m2, by rw [σ.symm_apply_eq.mp hidx, hw2]⟩
    · exact absurd hidx hsymm
  by_cases hσ : σ 3 = a ∨ σ 3 = b
  · have hc : σ 3 ≠ c := fun h ↦ by rcases hσ with rfl | rfl <;> contradiction
    have hd : σ 3 ≠ d := fun h ↦ by rcases hσ with rfl | rfl <;> contradiction
    obtain ⟨mc, hwc⟩ := hval c hc.symm
    obtain ⟨md, hwd⟩ := hval d hd.symm
    exact Or.inr ⟨mc + md, by rw [hwc, hwd]; push_cast; ring⟩
  · push Not at hσ
    obtain ⟨ma, hwa⟩ := hval a hσ.1.symm
    obtain ⟨mb, hwb⟩ := hval b hσ.2.symm
    exact Or.inl ⟨ma + mb, by rw [hwa, hwb]; push_cast; ring⟩

/-- Sufficiency of Scenario B for any permutation $\sigma \in S_4$: whenever three weights
$w_{\sigma(0)}, w_{\sigma(1)}, w_{\sigma(2)} \in \frac{\pi}{2}\mathbb{Z}$ and
$A = \cos(\sum w_j) \neq 0$, all seven equations of `VertexCriteriaSystem w` hold. -/
theorem vertexCriteriaSystem_of_three_halfPi_perm {w : Fin 4 → ℂ} (σ : Equiv.Perm (Fin 4))
    (m0 m1 m2 : ℤ)
    (hw0 : w (σ 0) = (m0 : ℂ) * (Real.pi / 2))
    (hw1 : w (σ 1) = (m1 : ℂ) * (Real.pi / 2))
    (hw2 : w (σ 2) = (m2 : ℂ) * (Real.pi / 2))
    (hA : vertexPhaseA w ≠ 0) :
    VertexCriteriaSystem w := by
  let S : ℂ := w 0 + w 1 + w 2 + w 3
  have hS_perm : S = w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) := by
    dsimp only [S]
    rw [← Fin.sum_univ_four w, ← Equiv.sum_comp σ w, Fin.sum_univ_four]
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  have hc_single (i : Fin 4) (mi : ℤ) (hwi : w (σ i) = (mi : ℂ) * (Real.pi / 2)) :
      Complex.cos (S - 2 * w (σ i)) = (-1 : ℂ) ^ mi * vertexPhaseA w := by
    have harg : S = (S - 2 * w (σ i)) + (mi : ℂ) * Real.pi := by rw [hwi]; ring
    calc
      Complex.cos (S - 2 * w (σ i))
        = (-1 : ℂ) ^ mi * ((-1 : ℂ) ^ mi * Complex.cos (S - 2 * w (σ i))) := by
            rw [← mul_assoc, ← zpow_add₀ hne, neg_one_zpow_even ⟨mi, rfl⟩, one_mul]
      _ = (-1 : ℂ) ^ mi * Complex.cos S := by conv_rhs => rw [harg, cos_add_int_mul_pi]
      _ = (-1 : ℂ) ^ mi * vertexPhaseA w := by rw [vertexPhaseA_def]
  have hc0 := hc_single 0 m0 hw0
  have hc1 := hc_single 1 m1 hw1
  have hc2 := hc_single 2 m2 hw2
  have hc3 : Complex.cos (S - 2 * w (σ 3)) = (-1 : ℂ) ^ (m0 + m1 + m2) * vertexPhaseA w := by
    have harg : S - 2 * w (σ 3) = -S + ((m0 + m1 + m2 : ℤ) : ℂ) * Real.pi := by
      rw [hS_perm, hw0, hw1, hw2]; push_cast; ring
    rw [harg, cos_add_int_mul_pi, Complex.cos_neg, ← vertexPhaseA_def]
  have hsq_all : ∀ j : Fin 4, Complex.cos (S - 2 * w j) ^ 2 = (vertexPhaseA w) ^ 2 := by
    intro j
    obtain ⟨i, rfl⟩ := σ.surjective j
    have hs (m : ℤ) (hc : Complex.cos (S - 2 * w (σ i)) = (-1 : ℂ) ^ m * vertexPhaseA w) :
        Complex.cos (S - 2 * w (σ i)) ^ 2 = (vertexPhaseA w) ^ 2 := by
      rw [hc, mul_pow, ← zpow_natCast, ← zpow_mul, neg_one_zpow_even ⟨m, by omega⟩, one_mul]
    fin_cases i
    · exact hs m0 hc0
    · exact hs m1 hc1
    · exact hs m2 hc2
    · exact hs (m0 + m1 + m2) hc3
  have h20 : Complex.cos (-w 0 + w 1 + w 2 + w 3) * Complex.cos (w 0 - w 1 + w 2 + w 3) *
      Complex.cos (w 0 + w 1 - w 2 + w 3) * Complex.cos (w 0 + w 1 + w 2 - w 3) =
      (vertexPhaseA w) ^ 4 := by
    rw [← vertexFourCosProd_comp_perm w σ]
    have e0 : -w (σ 0) + w (σ 1) + w (σ 2) + w (σ 3) = S - 2 * w (σ 0) := by
      rw [hS_perm]; ring
    have e1 : w (σ 0) - w (σ 1) + w (σ 2) + w (σ 3) = S - 2 * w (σ 1) := by
      rw [hS_perm]; ring
    have e2 : w (σ 0) + w (σ 1) - w (σ 2) + w (σ 3) = S - 2 * w (σ 2) := by
      rw [hS_perm]; ring
    have e3 : w (σ 0) + w (σ 1) + w (σ 2) - w (σ 3) = S - 2 * w (σ 3) := by
      rw [hS_perm]; ring
    rw [e0, e1, e2, e3, hc0, hc1, hc2, hc3]
    have hsign : (-1 : ℂ) ^ m0 * (-1 : ℂ) ^ m1 * (-1 : ℂ) ^ m2 * (-1 : ℂ) ^ (m0 + m1 + m2) =
        1 := by
      rw [← zpow_add₀ hne, ← zpow_add₀ hne, ← zpow_add₀ hne]
      exact neg_one_zpow_even ⟨m0 + m1 + m2, by omega⟩
    linear_combination (vertexPhaseA w) ^ 4 * hsign
  rw [vertexCriteriaSystem_def]
  refine ⟨hA, h20, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((squareCondition1_sin_eq_zero w).1).mpr (((squareCondition1_sin_eq_zero w).2).mpr
      (pair_halfPi_of_three_perm σ m0 m1 m2 hw0 hw1 hw2
        (by decide) (by decide) (by decide) (by decide)))
  · exact ((squareCondition2_sin_eq_zero w).1).mpr (((squareCondition2_sin_eq_zero w).2).mpr
      (pair_halfPi_of_three_perm σ m0 m1 m2 hw0 hw1 hw2
        (by decide) (by decide) (by decide) (by decide)))
  · exact ((squareCondition3_sin_eq_zero w).1).mpr (((squareCondition3_sin_eq_zero w).2).mpr
      (pair_halfPi_of_three_perm σ m0 m1 m2 hw0 hw1 hw2
        (by decide) (by decide) (by decide) (by decide)))
  · rw [show w 0 - w 1 + w 2 + w 3 = S - 2 * w 1 by simp only [S]; ring,
      show w 0 + w 1 + w 2 - w 3 = S - 2 * w 3 by simp only [S]; ring, hsq_all 1, hsq_all 3]; ring
  · rw [show -w 0 + w 1 + w 2 + w 3 = S - 2 * w 0 by simp only [S]; ring,
      show w 0 + w 1 - w 2 + w 3 = S - 2 * w 2 by simp only [S]; ring, hsq_all 0, hsq_all 2]; ring

/-- Specialization of `vertexCriteriaSystem_of_three_halfPi_perm` to $\sigma = \mathrm{id}$. -/
theorem vertexCriteriaSystem_of_three_halfPi {w : Fin 4 → ℂ} (m : ℤ)
    (hw0 : w 0 = (m : ℂ) * (Real.pi / 2))
    (hw1 : w 1 = (m : ℂ) * (Real.pi / 2))
    (hw2 : w 2 = (m : ℂ) * (Real.pi / 2))
    (hA : vertexPhaseA w ≠ 0) :
    VertexCriteriaSystem w :=
  vertexCriteriaSystem_of_three_halfPi_perm (Equiv.refl _) m m m hw0 hw1 hw2 hA

/-- **Complete Classification of `VertexCriteriaSystem` (Appendix B, Equations (38)–(48))**:
`VertexCriteriaSystem w` holds if and only if either all four weights lie in
$\frac{\pi}{2}\mathbb{Z}$ with an even sum (Scenario A), or at least three weights lie in
$\frac{\pi}{2}\mathbb{Z}$ with $A = \cos(\sum w_j) \neq 0$ (Scenario B). -/
theorem vertexCriteriaSystem_iff (w : Fin 4 → ℂ) :
    VertexCriteriaSystem w ↔
      (∃ n : Fin 4 → ℤ,
        (∀ j : Fin 4, w j = (n j : ℂ) * (Real.pi / 2)) ∧
        Even (n 0 + n 1 + n 2 + n 3)) ∨
      (∃ (σ : Equiv.Perm (Fin 4)) (m0 m1 m2 : ℤ),
        w (σ 0) = (m0 : ℂ) * (Real.pi / 2) ∧
        w (σ 1) = (m1 : ℂ) * (Real.pi / 2) ∧
        w (σ 2) = (m2 : ℂ) * (Real.pi / 2) ∧
        vertexPhaseA w ≠ 0) := by
  constructor
  · intro hCrit
    rcases vertexCriteria_branch_dichotomy hCrit with hA | hB
    · obtain ⟨_, n, hwn, hev, _⟩ := vertexScenarioA_classification hCrit hA
      exact Or.inl ⟨n, hwn, hev⟩
    · obtain ⟨σ, m0, m1, m2, h0, h1, h2, _, hA⟩ := vertexScenarioB_classification hCrit hB
      exact Or.inr ⟨σ, m0, m1, m2, h0, h1, h2, hA⟩
  · rintro (⟨n, hwn, hev⟩ | ⟨σ, m0, m1, m2, h0, h1, h2, hA⟩)
    · exact vertexCriteriaSystem_of_even_halfPi n hwn hev
    · exact vertexCriteriaSystem_of_three_halfPi_perm σ m0 m1 m2 h0 h1 h2 hA

/-! ### Torus Ground-State Sufficiency for Scenarios A & B and $b_v \in \frac{\pi}{2}\mathbb{Z}$ -/

private def vertexEdgeAt {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) :
    Fin 4 → TorusEdge Lx Ly
  | 0 => vertexEdge1 v
  | 1 => vertexEdge2 v
  | 2 => vertexEdge3 v
  | 3 => vertexEdge4 v

private lemma gammaVertex_rescaled_fin4 (b : ℂ) (w : Fin 4 → ℂ) {Lx Ly : ℕ}
    [NeZero Lx] [NeZero Ly] (v : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    gammaVertex (rescaledVertexParams b w) Lx Ly v S =
      2 * Complex.cos
        (b + ∑ j : Fin 4, w j * (bitSpin (S (edgeEquiv Lx Ly (vertexEdgeAt v j))) : ℂ)) := by
  rw [gammaVertex_def, rescaledVertexParams_bv]
  simp only [rescaledVertexParams_wv, Fin.sum_univ_four, vertexEdgeAt, spinAtC_def, spinAt_def]
  rw [show Complex.I * b + Complex.I * w 0 * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) : ℂ) +
      Complex.I * w 1 * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) : ℂ) +
      Complex.I * w 2 * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) : ℂ) +
      Complex.I * w 3 * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v))) : ℂ) =
      (b + (w 0 * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) : ℂ) +
        w 1 * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) : ℂ) +
        w 2 * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) : ℂ) +
        w 3 * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v))) : ℂ))) * Complex.I by ring,
    Complex.cosh_mul_I]

private lemma prod_gammaVertex_rescaled_singleFlip (b : ℂ) (w : Fin 4 → ℂ) (ε : Fin 4 → ℂ)
    (hsingle : ∀ (k : Fin 4) (s : Fin 4 → Bool),
      Complex.cos
          (b + ∑ j : Fin 4, w j * (bitSpin (if j = k then !s j else s j) : ℂ)) =
        ε k * Complex.cos (b + ∑ j : Fin 4, w j * (bitSpin (s j) : ℂ)))
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (e : TorusEdge Lx Ly) (S : SpinConfig Lx Ly) :
    (∏ v : Fin Lx × Fin Ly, gammaVertex (rescaledVertexParams b w) Lx Ly v (flipEdges {e} S)) =
      (match e with | Sum.inl _ => ε 0 * ε 2 | Sum.inr _ => ε 3 * ε 1) *
        ∏ v : Fin Lx × Fin Ly, gammaVertex (rescaledVertexParams b w) Lx Ly v S := by
  let v1 := torusEdgeEnd1 e
  let v2 := torusEdgeEnd2 e
  have hne : v1 ≠ v2 := torusEdgeEnd_ne hLx hLy e
  let T : Finset (Fin Lx × Fin Ly) := {v1, v2}
  have hout : ∀ v ∈ Finset.univ \ T,
      gammaVertex (rescaledVertexParams b w) Lx Ly v (flipEdges {e} S) =
        gammaVertex (rescaledVertexParams b w) Lx Ly v S := by
    intro v hv
    have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
    have hnot : e ∉ vertexEdges v := by
      rw [mem_vertexEdges_iff_torusEdgeEnd]
      rintro (rfl | rfl)
      · exact hvT (Finset.mem_insert_self v1 _)
      · exact hvT (Finset.mem_insert_of_mem (Finset.mem_singleton_self v2))
    rw [mem_vertexEdges_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨he1, he2, he3, he4⟩
    have hf (e' : TorusEdge Lx Ly) (he' : e ≠ e') :
        flipEdges {e} S (edgeEquiv Lx Ly e') = S (edgeEquiv Lx Ly e') := by
      simp [flipEdges_apply, he'.symm]
    rw [gammaVertex_rescaled_fin4, gammaVertex_rescaled_fin4]
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : flipEdges {e} S (edgeEquiv Lx Ly (vertexEdgeAt v j)) =
        S (edgeEquiv Lx Ly (vertexEdgeAt v j)) := by
      fin_cases j
      · exact hf _ he1
      · exact hf _ he2
      · exact hf _ he3
      · exact hf _ he4
    rw [hj]
  have h_end (v : Fin Lx × Fin Ly) (k : Fin 4)
      (hiff : ∀ j : Fin 4, vertexEdgeAt v j = e ↔ j = k) :
      gammaVertex (rescaledVertexParams b w) Lx Ly v (flipEdges {e} S) =
        ε k * gammaVertex (rescaledVertexParams b w) Lx Ly v S := by
    rw [gammaVertex_rescaled_fin4, gammaVertex_rescaled_fin4]
    have hmatch (j : Fin 4) :
        flipEdges {e} S (edgeEquiv Lx Ly (vertexEdgeAt v j)) =
        if j = k then !(S (edgeEquiv Lx Ly (vertexEdgeAt v j))) else
          S (edgeEquiv Lx Ly (vertexEdgeAt v j)) := by
      rw [flipEdges_apply]
      by_cases hj : j = k
      · subst hj; simp only [Finset.mem_singleton, (hiff j).mpr rfl, ↓reduceIte]
      · have hne' : vertexEdgeAt v j ≠ e := fun h ↦ hj ((hiff j).mp h)
        simp only [Finset.mem_singleton, hne', hj, ↓reduceIte]
    simp_rw [hmatch]
    rw [hsingle k (fun j ↦ S (edgeEquiv Lx Ly (vertexEdgeAt v j)))]
    ring
  rw [← Finset.prod_sdiff (Finset.subset_univ T), ← Finset.prod_sdiff (Finset.subset_univ T),
    Finset.prod_congr rfl hout]
  simp only [T, Finset.prod_pair hne]
  rcases e with ⟨x, y⟩ | ⟨x, y⟩
  · have hv1 : gammaVertex (rescaledVertexParams b w) Lx Ly v1 (flipEdges {Sum.inl (x, y)} S) =
        ε 0 * gammaVertex (rescaledVertexParams b w) Lx Ly v1 S := by
      refine h_end v1 0 fun j ↦ ?_
      fin_cases j <;>
        simp [v1, vertexEdgeAt, vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
          horizEdge_def, vertEdge_def]; omega
    have hv2 : gammaVertex (rescaledVertexParams b w) Lx Ly v2 (flipEdges {Sum.inl (x, y)} S) =
        ε 2 * gammaVertex (rescaledVertexParams b w) Lx Ly v2 S := by
      refine h_end v2 2 fun j ↦ ?_
      fin_cases j <;>
        simp [v2, vertexEdgeAt, vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
          horizEdge_def, vertEdge_def]; omega
    rw [hv1, hv2]; ring
  · have hv1 : gammaVertex (rescaledVertexParams b w) Lx Ly v1 (flipEdges {Sum.inr (x, y)} S) =
        ε 3 * gammaVertex (rescaledVertexParams b w) Lx Ly v1 S := by
      refine h_end v1 3 fun j ↦ ?_
      fin_cases j <;>
        simp [v1, vertexEdgeAt, vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
          horizEdge_def, vertEdge_def]; omega
    have hv2 : gammaVertex (rescaledVertexParams b w) Lx Ly v2 (flipEdges {Sum.inr (x, y)} S) =
        ε 1 * gammaVertex (rescaledVertexParams b w) Lx Ly v2 S := by
      refine h_end v2 1 fun j ↦ ?_
      fin_cases j <;>
        simp [v2, vertexEdgeAt, vertexEdge1_def, vertexEdge2_def, vertexEdge3_def, vertexEdge4_def,
          horizEdge_def, vertEdge_def]; omega
    rw [hv1, hv2]; ring

private lemma flipEdges_insert_vc {Lx Ly : ℕ} (e : TorusEdge Lx Ly) (E₀ : Finset (TorusEdge Lx Ly))
    (he : e ∉ E₀) (S : SpinConfig Lx Ly) :
    flipEdges (insert e E₀) S = flipEdges {e} (flipEdges E₀ S) := by
  ext i
  simp only [flipEdges_apply_idx, Finset.mem_insert, Finset.mem_singleton]
  by_cases h1 : (edgeEquiv Lx Ly).symm i = e
  · simp [h1, he]
  · by_cases h2 : (edgeEquiv Lx Ly).symm i ∈ E₀ <;> simp [h1, h2]

private lemma prod_gammaVertex_rescaled_vertexFlip (b : ℂ) (w : Fin 4 → ℂ) (ε : Fin 4 → ℂ)
    (hpm : ∀ j : Fin 4, ε j = 1 ∨ ε j = -1)
    (hsingle : ∀ (k : Fin 4) (s : Fin 4 → Bool),
      Complex.cos
          (b + ∑ j : Fin 4, w j * (bitSpin (if j = k then !s j else s j) : ℂ)) =
        ε k * Complex.cos (b + ∑ j : Fin 4, w j * (bitSpin (s j) : ℂ)))
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly)
    (v₀ : Fin Lx × Fin Ly) (S : SpinConfig Lx Ly) :
    (∏ v : Fin Lx × Fin Ly, gammaVertex (rescaledVertexParams b w) Lx Ly v (vertexFlip v₀ S)) =
      ∏ v : Fin Lx × Fin Ly, gammaVertex (rescaledVertexParams b w) Lx Ly v S := by
  have hne12 : vertexEdge1 v₀ ≠ vertexEdge2 v₀ := by simp
  have hne13 : vertexEdge1 v₀ ≠ vertexEdge3 v₀ := by
    intro h
    rw [vertexEdge1_def, vertexEdge3_def, horizEdge_def, horizEdge_def,
      Sum.inl.injEq, Prod.mk.injEq] at h
    exact rescaled_fin_one_ne_zero hLx (sub_eq_self.mp h.1.symm)
  have hne14 : vertexEdge1 v₀ ≠ vertexEdge4 v₀ := by simp
  have hne23 : vertexEdge2 v₀ ≠ vertexEdge3 v₀ := by simp
  have hne24 : vertexEdge2 v₀ ≠ vertexEdge4 v₀ := by
    intro h
    rw [vertexEdge2_def, vertexEdge4_def, vertEdge_def, vertEdge_def,
      Sum.inr.injEq, Prod.mk.injEq] at h
    exact rescaled_fin_one_ne_zero hLy (sub_eq_self.mp h.2)
  have hne34 : vertexEdge3 v₀ ≠ vertexEdge4 v₀ := by simp
  have hdecomp : vertexFlip v₀ S =
      flipEdges {vertexEdge1 v₀} (flipEdges {vertexEdge2 v₀}
        (flipEdges {vertexEdge3 v₀} (flipEdges {vertexEdge4 v₀} S))) := by
    rw [vertexFlip_def, vertexEdges_def,
      flipEdges_insert_vc _ _ (by
        simp only [Finset.mem_insert, Finset.mem_singleton, hne12, hne13, hne14, or_self,
          not_false_eq_true]),
      flipEdges_insert_vc _ _ (by
        simp only [Finset.mem_insert, Finset.mem_singleton, hne23, hne24, or_self,
          not_false_eq_true]),
      flipEdges_insert_vc _ _ (by simp only [Finset.mem_singleton, hne34, not_false_eq_true])]
  have h1 : vertexEdge1 v₀ = Sum.inl (v₀.1, v₀.2) := by rw [vertexEdge1_def, horizEdge_def]
  have h2 : vertexEdge2 v₀ = Sum.inr (v₀.1, v₀.2 - 1) := by rw [vertexEdge2_def, vertEdge_def]
  have h3 : vertexEdge3 v₀ = Sum.inl (v₀.1 - 1, v₀.2) := by rw [vertexEdge3_def, horizEdge_def]
  have h4 : vertexEdge4 v₀ = Sum.inr (v₀.1, v₀.2) := by rw [vertexEdge4_def, vertEdge_def]
  rw [hdecomp,
    prod_gammaVertex_rescaled_singleFlip b w ε hsingle hLx hLy (vertexEdge1 v₀), h1,
    prod_gammaVertex_rescaled_singleFlip b w ε hsingle hLx hLy (vertexEdge2 v₀), h2,
    prod_gammaVertex_rescaled_singleFlip b w ε hsingle hLx hLy (vertexEdge3 v₀), h3,
    prod_gammaVertex_rescaled_singleFlip b w ε hsingle hLx hLy (vertexEdge4 v₀), h4]
  have hsq (j : Fin 4) : ε j * ε j = 1 := by
    rcases hpm j with h | h <;> rw [h] <;> norm_num
  calc
    (ε 0 * ε 2) * ((ε 3 * ε 1) * ((ε 0 * ε 2) * ((ε 3 * ε 1) *
        ∏ v, gammaVertex (rescaledVertexParams b w) Lx Ly v S)))
      = (ε 0 * ε 0) * (ε 1 * ε 1) * (ε 2 * ε 2) * (ε 3 * ε 3) *
          ∏ v, gammaVertex (rescaledVertexParams b w) Lx Ly v S := by ring
    _ = ∏ v, gammaVertex (rescaledVertexParams b w) Lx Ly v S := by
        rw [hsq 0, hsq 1, hsq 2, hsq 3]; ring

private lemma cos_flip_single_halfPi (b : ℂ) (w : Fin 4 → ℂ) (s : Fin 4 → Bool) (k : Fin 4)
    (nk : ℤ) (hwk : w k = (nk : ℂ) * (Real.pi / 2)) :
    Complex.cos (b + ∑ j : Fin 4, w j * (bitSpin (if j = k then !s j else s j) : ℂ)) =
      (-1 : ℂ) ^ nk * Complex.cos (b + ∑ j : Fin 4, w j * (bitSpin (s j) : ℂ)) := by
  have hdiff :
      (∑ j : Fin 4, w j * (bitSpin (if j = k then !s j else s j) : ℂ)) -
        (∑ j : Fin 4, w j * (bitSpin (s j) : ℂ)) =
      w k * ((bitSpin (!s k) : ℂ) - (bitSpin (s k) : ℂ)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp [mul_sub]
    · intro j _ hj; simp [hj]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have harg :
      b + ∑ j : Fin 4, w j * (bitSpin (if j = k then !s j else s j) : ℂ) =
        (b + ∑ j : Fin 4, w j * (bitSpin (s j) : ℂ)) +
          ((if s k then nk else -nk : ℤ) : ℂ) * Real.pi := by
    have hstep := eq_add_of_sub_eq hdiff
    have hterm : w k * ((bitSpin (!s k) : ℂ) - (bitSpin (s k) : ℂ)) =
        ((if s k then nk else -nk : ℤ) : ℂ) * Real.pi := by
      rw [hwk]
      cases s k <;> simp [bitSpin_false, bitSpin_true] <;> ring
    rw [hterm] at hstep
    linear_combination hstep
  rw [harg, cos_add_int_mul_pi]
  cases s k
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_zpow_neg]
  · simp only [↓reduceIte]

private lemma isToricGroundState_rescaled_of_singleFlip (b : ℂ) (w : Fin 4 → ℂ) (ε : Fin 4 → ℂ)
    (hpm : ∀ j : Fin 4, ε j = 1 ∨ ε j = -1)
    (hsingle : ∀ (k : Fin 4) (s : Fin 4 → Bool),
      Complex.cos
          (b + ∑ j : Fin 4, w j * (bitSpin (if j = k then !s j else s j) : ℂ)) =
        ε k * Complex.cos (b + ∑ j : Fin 4, w j * (bitSpin (s j) : ℂ)))
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams b w) Lx Ly) := by
  have hface : IsFaceStabilizerParams (rescaledVertexParams b w).bf
      (rescaledVertexParams b w).wf := by
    have hwf : (rescaledVertexParams b w).wf = dengIsotropicParams.wf := by ext j; simp
    rw [rescaledVertexParams_bf, hwf, ← dengIsotropicParams_bf]
    exact dengIsotropicParams_isFaceStabilizerParams
  rw [isToricGroundState_iff]
  refine ⟨?_, fun f ↦ faceOp_frrbmState_eq_self _ Lx Ly hface f⟩
  rw [vertexOp_frrbmState_eq_self_iff]
  intro v₀ S
  have hdeng_single : ∀ (k : Fin 4) (s : Fin 4 → Bool),
      Complex.cos
          ((0 : ℂ) + ∑ j : Fin 4, (Real.pi / 2 : ℂ) *
            (bitSpin (if j = k then !s j else s j) : ℂ)) =
        (-1 : ℂ) * Complex.cos ((0 : ℂ) + ∑ j : Fin 4, (Real.pi / 2 : ℂ) * (bitSpin (s j) : ℂ)) :=
    fun k s ↦ by
      simpa using cos_flip_single_halfPi 0 (fun _ ↦ (Real.pi / 2 : ℂ)) s k 1 (by simp)
  have hdeng_inv :
      (∏ v : Fin Lx × Fin Ly, gammaVertex dengIsotropicParams Lx Ly v (vertexFlip v₀ S)) =
        ∏ v : Fin Lx × Fin Ly, gammaVertex dengIsotropicParams Lx Ly v S := by
    have heq : ∀ S', (∏ v : Fin Lx × Fin Ly, gammaVertex dengIsotropicParams Lx Ly v S') =
        ∏ v : Fin Lx × Fin Ly,
          gammaVertex (rescaledVertexParams 0 (fun _ ↦ (Real.pi / 2 : ℂ))) Lx Ly v S' :=
      fun S' ↦ Finset.prod_congr rfl fun v _ ↦ by
        rw [gammaVertex_def, gammaVertex_def]
        simp only [dengIsotropicParams_bv, dengIsotropicParams_wv, rescaledVertexParams_bv,
          rescaledVertexParams_wv, mul_zero, mul_comm]
    rw [heq, heq]
    exact prod_gammaVertex_rescaled_vertexFlip 0 (fun _ ↦ (Real.pi / 2 : ℂ)) (fun _ ↦ -1)
      (fun _ ↦ Or.inr rfl) hdeng_single hLx hLy v₀ S
  have hdeng_ne : (∏ v : Fin Lx × Fin Ly, gammaVertex dengIsotropicParams Lx Ly v S) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    rw [gammaVertex_def]
    simp only [dengIsotropicParams_bv, dengIsotropicParams_wv, zero_add, spinAtC_def, spinAt_def]
    refine mul_ne_zero (by norm_num) ?_
    rw [show (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) : ℂ) +
        (Real.pi / 2 : ℂ) * Complex.I * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v))) : ℂ) =
        (((Real.pi / 2) * (bitSpin (S (edgeEquiv Lx Ly (vertexEdge1 v))) +
          bitSpin (S (edgeEquiv Lx Ly (vertexEdge2 v))) +
          bitSpin (S (edgeEquiv Lx Ly (vertexEdge3 v))) +
          bitSpin (S (edgeEquiv Lx Ly (vertexEdge4 v)))) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.cosh_mul_I]
    cases S (edgeEquiv Lx Ly (vertexEdge1 v)) <;>
      cases S (edgeEquiv Lx Ly (vertexEdge2 v)) <;>
      cases S (edgeEquiv Lx Ly (vertexEdge3 v)) <;>
      cases S (edgeEquiv Lx Ly (vertexEdge4 v)) <;>
      simp only [bitSpin_false, bitSpin_true] <;> norm_num <;>
      first | done | (ring_nf; rw [mul_comm (Real.pi : ℂ) 2, Complex.cos_two_pi]; norm_num)
  have hdeng_wave :
      frrbmWave dengIsotropicParams Lx Ly (vertexFlip v₀ S) =
        frrbmWave dengIsotropicParams Lx Ly S := by
    have hgs := ((isToricGroundState_iff Lx Ly).mp
      (dengIsotropic_isToricGroundState Lx Ly hLx hLy)).1 v₀
    simpa using congr_arg (fun ψ : QubitSpace (numQubits Lx Ly) ↦ ψ.ofLp S) hgs
  rw [frrbmWave_def, frrbmWave_def] at hdeng_wave
  simp only [dengIsotropicParams_a, zero_mul, Complex.exp_zero, one_mul] at hdeng_wave
  rw [hdeng_inv] at hdeng_wave
  have hface_inv :
      (∏ f : Fin Lx × Fin Ly,
        gammaFace (rescaledVertexParams b w) Lx Ly f (vertexFlip v₀ S)) =
      ∏ f : Fin Lx × Fin Ly, gammaFace (rescaledVertexParams b w) Lx Ly f S := by
    have heqf : ∀ S',
        (∏ f : Fin Lx × Fin Ly, gammaFace (rescaledVertexParams b w) Lx Ly f S') =
        ∏ f : Fin Lx × Fin Ly, gammaFace dengIsotropicParams Lx Ly f S' :=
      fun S' ↦ Finset.prod_congr rfl fun f _ ↦ by rw [gammaFace_def, gammaFace_def]; simp
    rw [heqf, heqf]
    exact mul_left_cancel₀ hdeng_ne hdeng_wave
  rw [frrbmWave_def, frrbmWave_def]
  simp only [rescaledVertexParams_a, zero_mul, Complex.exp_zero, one_mul]
  rw [prod_gammaVertex_rescaled_vertexFlip b w ε hpm hsingle hLx hLy v₀ S, hface_inv]

/-- **Ground-State Sufficiency for All $\frac{\pi}{2}\mathbb{Z}$ Vertex Weights and Arbitrary
Bias $b \in \mathbb{C}$ (Section 5 & Appendix B)**: whenever all four vertex weights satisfy
$w_j = n_j \frac{\pi}{2}$ ($n_j \in \mathbb{Z}$), `frrbmState (rescaledVertexParams b w) Lx Ly`
is an exact 2D toric code ground state on every $L_x \times L_y$ torus ($L_x, L_y \ge 2$), for
**every** bias $b \in \mathbb{C}$ (in particular covering all Scenario A weights and $b = 0$ or
$b = \frac{\pi}{2}$). -/
theorem rescaledVertexParams_isToricGroundState_of_all_halfPi (b : ℂ) {w : Fin 4 → ℂ}
    (n : Fin 4 → ℤ) (hw : ∀ j : Fin 4, w j = (n j : ℂ) * (Real.pi / 2))
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams b w) Lx Ly) :=
  isToricGroundState_rescaled_of_singleFlip b w (fun j ↦ (-1 : ℂ) ^ n j)
    (fun j ↦ neg_one_zpow_eq_one_or_neg_one (n j))
    (fun k s ↦ cos_flip_single_halfPi b w s k (n k) (hw k))
    Lx Ly hLx hLy

private def spinInt (b : Bool) : ℤ := if b then -1 else 1

private lemma spinInt_cast (b : Bool) : (bitSpin b : ℂ) = (spinInt b : ℂ) := by
  cases b <;> simp [spinInt]

/-- **Ground-State Sufficiency for Scenario B with $\frac{\pi}{2}\mathbb{Z}$ Bias
(Section 5 & Appendix B)**: whenever $b = k_b \frac{\pi}{2}$ ($k_b \in \mathbb{Z}$, covering
$b = 0$ and $b = \frac{\pi}{2}$), three vertex weights $w_{\sigma(0)}, w_{\sigma(1)}, w_{\sigma(2)}$
lie in $\frac{\pi}{2}\mathbb{Z}$, and the fourth weight $w_{\sigma(3)} \in \mathbb{C}$ is free,
`frrbmState (rescaledVertexParams b w) Lx Ly` is an exact 2D toric code ground state on every
$L_x \times L_y$ torus ($L_x, L_y \ge 2$). -/
theorem rescaledVertexParams_isToricGroundState_of_three_halfPi_bias {w : Fin 4 → ℂ} (kb : ℤ)
    {b : ℂ} (hb : b = (kb : ℂ) * (Real.pi / 2)) (σ : Equiv.Perm (Fin 4)) (m0 m1 m2 : ℤ)
    (hw0 : w (σ 0) = (m0 : ℂ) * (Real.pi / 2))
    (hw1 : w (σ 1) = (m1 : ℂ) * (Real.pi / 2))
    (hw2 : w (σ 2) = (m2 : ℂ) * (Real.pi / 2))
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams b w) Lx Ly) := by
  let n : Fin 4 → ℤ := fun j ↦ match σ.symm j with
    | 0 => m0 | 1 => m1 | 2 => m2 | 3 => kb + m0 + m1 + m2
  let ε : Fin 4 → ℂ := fun j ↦ (-1 : ℂ) ^ n j
  have hsingle : ∀ (k : Fin 4) (s : Fin 4 → Bool),
      Complex.cos
          (b + ∑ j : Fin 4, w j * (bitSpin (if j = k then !s j else s j) : ℂ)) =
        ε k * Complex.cos (b + ∑ j : Fin 4, w j * (bitSpin (s j) : ℂ)) := by
    intro k s
    by_cases hk : k = σ 3
    · subst hk
      let s' : Fin 4 → Bool := fun j ↦ if j = σ 3 then !s j else s j
      let K : ℤ := kb + m0 * spinInt (s (σ 0)) + m1 * spinInt (s (σ 1)) + m2 * spinInt (s (σ 2))
      have hs_eq (i : Fin 4) (hi : i ≠ 3) : s' (σ i) = s (σ i) := by
        simp [s', hi]
      have hs0 : s' (σ 0) = s (σ 0) := hs_eq 0 (by decide)
      have hs1 : s' (σ 1) = s (σ 1) := hs_eq 1 (by decide)
      have hs2 : s' (σ 2) = s (σ 2) := hs_eq 2 (by decide)
      have hs3 : (bitSpin (s' (σ 3)) : ℂ) = -(bitSpin (s (σ 3)) : ℂ) := by
        simp only [s', ↓reduceIte]; cases s (σ 3) <;> simp
      have harg_s : b + ∑ j : Fin 4, w j * (bitSpin (s j) : ℂ) =
          w (σ 3) * (bitSpin (s (σ 3)) : ℂ) + (K : ℂ) * (Real.pi / 2) := by
        rw [← Equiv.sum_comp σ (fun j ↦ w j * (bitSpin (s j) : ℂ)), Fin.sum_univ_four,
          hb, hw0, hw1, hw2, spinInt_cast (s (σ 0)), spinInt_cast (s (σ 1)),
          spinInt_cast (s (σ 2))]
        simp only [K, Int.cast_add, Int.cast_mul]; ring
      have harg_s' : b + ∑ j : Fin 4, w j * (bitSpin (s' j) : ℂ) =
          -(b + ∑ j : Fin 4, w j * (bitSpin (s j) : ℂ)) + (K : ℂ) * Real.pi := by
        have hL : b + ∑ j : Fin 4, w j * (bitSpin (s' j) : ℂ) =
            -(w (σ 3) * (bitSpin (s (σ 3)) : ℂ)) + (K : ℂ) * (Real.pi / 2) := by
          rw [← Equiv.sum_comp σ (fun j ↦ w j * (bitSpin (s' j) : ℂ)), Fin.sum_univ_four,
            hs0, hs1, hs2, hs3, hb, hw0, hw1, hw2, spinInt_cast (s (σ 0)), spinInt_cast (s (σ 1)),
            spinInt_cast (s (σ 2))]
          simp only [K, Int.cast_add, Int.cast_mul]; ring
        rw [hL, harg_s]; ring
      have hK_pow : (-1 : ℂ) ^ K = ε (σ 3) := by
        have hpar : ∀ b0 : Bool, spinInt b0 = 1 ∨ spinInt b0 = -1 := fun b0 ↦ by
          cases b0 <;> simp [spinInt]
        have hev_diff : Even (K - (kb + m0 + m1 + m2)) := by
          rcases hpar (s (σ 0)) with h0 | h0 <;> rcases hpar (s (σ 1)) with h1 | h1 <;>
            rcases hpar (s (σ 2)) with h2 | h2 <;>
            [refine ⟨0, ?_⟩; refine ⟨-m2, ?_⟩; refine ⟨-m1, ?_⟩; refine ⟨-m1 - m2, ?_⟩;
             refine ⟨-m0, ?_⟩; refine ⟨-m0 - m2, ?_⟩; refine ⟨-m0 - m1, ?_⟩;
             refine ⟨-m0 - m1 - m2, ?_⟩] <;>
            dsimp only [K] <;> rw [h0, h1, h2] <;> omega
        rcases hev_diff with ⟨r, hr⟩
        have hsumK : K = (kb + m0 + m1 + m2) + (r + r) := by omega
        have hn3 : n (σ 3) = kb + m0 + m1 + m2 := by simp [n]
        dsimp only [ε]
        rw [hn3, hsumK, zpow_add₀ (by norm_num), neg_one_zpow_even ⟨r, rfl⟩, mul_one]
      change Complex.cos (b + ∑ j : Fin 4, w j * (bitSpin (s' j) : ℂ)) = _
      rw [harg_s', cos_add_int_mul_pi, Complex.cos_neg, hK_pow]
    · have hsymm : σ.symm k ≠ 3 := fun h ↦ hk (σ.symm_apply_eq.mp h)
      have hwk : w k = (n k : ℂ) * (Real.pi / 2) := by
        rcases (by decide : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) (σ.symm k) with
          hidx | hidx | hidx | hidx
        · have hk0 : k = σ 0 := σ.symm_apply_eq.mp hidx
          rw [hk0, hw0]; simp [n]
        · have hk1 : k = σ 1 := σ.symm_apply_eq.mp hidx
          rw [hk1, hw1]; simp [n]
        · have hk2 : k = σ 2 := σ.symm_apply_eq.mp hidx
          rw [hk2, hw2]; simp [n]
        · exact absurd hidx hsymm
      exact cos_flip_single_halfPi b w s k (n k) hwk
  exact isToricGroundState_rescaled_of_singleFlip b w ε
    (fun j ↦ neg_one_zpow_eq_one_or_neg_one (n j)) hsingle Lx Ly hLx hLy

/-- **Main Classification-to-Ground-State Sufficiency Theorem (Section 5 & Appendix B)**:
every parameter vector `w : Fin 4 → ℂ` solving `VertexCriteriaSystem w` yields an exact
2D toric code ground state `frrbmState (rescaledVertexParams 0 w) Lx Ly` on every
$L_x \times L_y$ torus ($L_x, L_y \ge 2$). -/
theorem rescaledVertexParams_isToricGroundState_of_vertexCriteriaSystem
    {w : Fin 4 → ℂ} (hCrit : VertexCriteriaSystem w)
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    IsToricGroundState Lx Ly (frrbmState (rescaledVertexParams 0 w) Lx Ly) := by
  rcases (vertexCriteriaSystem_iff w).mp hCrit with ⟨n, hwn, _⟩ | ⟨σ, m0, m1, m2, h0, h1, h2, _⟩
  · exact rescaledVertexParams_isToricGroundState_of_all_halfPi 0 n hwn Lx Ly hLx hLy
  · exact rescaledVertexParams_isToricGroundState_of_three_halfPi_bias 0 (by simp)
      σ m0 m1 m2 h0 h1 h2 Lx Ly hLx hLy

end

end Papers.arxiv_2407_01451
